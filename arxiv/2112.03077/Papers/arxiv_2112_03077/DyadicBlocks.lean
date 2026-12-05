module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hajime Kaneko and Thomas Stoll, "Products of integers with few nonzero digits", arXiv:2112.03077,
https://arxiv.org/abs/2112.03077. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_03077.BinaryCarry

import Mathlib.Algebra.BigOperators.Fin

/-!
# Dyadic Blocks and Greedy Interval Partitions (`arXiv:2112.03077`)

Formalization of the first part of Section 6 of Hajime Kaneko and Thomas Stoll,
*Products of integers with few nonzero digits* (`main.tex`,
`arXiv:2112.03077`): natural-indexed bit exponents `aExp`, the off-origin exponent-sum grid
`offOrigin`, three-term dyadic splits, the carry-separation and block-additivity lemmas
(), the greedy block partition `greedyBlocks` with
, and the block-count bound .

## Main declarations

* Natural-indexed `1`-bit exponents `NumberTheory.FewNonzeroDigits.aExp`:
  `aExp_def`, `aExp_of_lt`, `aExp_of_le`, `aExp_lt`, `aExp_le`, `aExp_strictMonoOn`, `aExp_monoOn`,
  `aExp_lt_iff_lt`, `aExp_le_iff_le`, `aExp_zero_of_odd`, `aExp_pos_of_odd`,
  `sum_range_two_pow_aExp`, `eq_one_add_sum_Ico_two_pow_aExp`, `two_pow_aExp_le`,
  `two_pow_aExp_last_le`, `lt_two_pow_one_add_aExp_last`, `le_aExp_last_of_pow_le`.
* Off-origin binary product index set `NumberTheory.FewNonzeroDigits.offOrigin`:
  `offOrigin_def`, `mem_offOrigin`, `card_offOrigin`, `mul_eq_one_add_sum_offOrigin`,
  `one_le_add_aExp_of_mem_offOrigin`, `popcount_one_add_sum_two_pow_of_pos`,
  `popcount_mul_eq_one_add_popcount_sum_offOrigin`.
* Three-term dyadic splitting and separation/additivity lemmas:
  `NumberTheory.FewNonzeroDigits.dyadic_split_three`,
  `NumberTheory.FewNonzeroDigits.exists_eq_sum_three_two_pow_of_popcount_eq_three`,
  `NumberTheory.FewNonzeroDigits.dyadic_split_three_of_popcount_eq_three`,
  `NumberTheory.FewNonzeroDigits.abs_diff_lt_of_subset_offOrigin_popcount_eq_one`,
  `NumberTheory.FewNonzeroDigits.not_same_part_of_abs_diff_ge`,
  `NumberTheory.FewNonzeroDigits.two_le_popcount_sum_of_abs_diff_ge`,
  `NumberTheory.FewNonzeroDigits.one_le_popcount_sum_two_pow`,
  `NumberTheory.FewNonzeroDigits.popcount_union_sum_two_pow_eq_add`,
  `NumberTheory.FewNonzeroDigits.popcount_union_sum_eq_add_of_gap`.
* Greedy block partition `NumberTheory.FewNonzeroDigits.nextBlockStart`,
  `NumberTheory.FewNonzeroDigits.greedyBlocksAux`,
  `NumberTheory.FewNonzeroDigits.greedyBlocks`, and `NumberTheory.FewNonzeroDigits.nextBlockEnd`:
  `nextBlockStart_def`, `nextBlockStart_of_nonempty`, `nextBlockStart_of_empty`,
  `greedyBlocksAux_def`, `greedyBlocksAux_eq_cons`, `greedyBlocksAux_eq_nil_iff`,
  `greedyBlocks_def`, `greedyBlocks_eq_nil_iff`, `greedyBlocks_of_le`, `greedyBlocks_eq_cons_of_lt`,
  `greedyBlocks_nextBlockEnd_eq`, `nextBlockEnd_def`, `nextBlockEnd_of_lt`, `nextBlockEnd_of_le`,
  `greedyBlocks_nonempty`, `greedyBlocks_pos_length`, `greedyBlocks_head`, `greedyBlocks_zero`,
  `greedyBlocks_mem_Ico`, `greedyBlocks_strictMono`, `greedyBlocks_mono`,
  `greedyBlocks_lt_nextBlockEnd`, `greedyBlocks_nextBlockEnd_le`, `greedyBlocks_block_span`,
  `greedyBlocks_gap_gt`, `greedyBlocks_gap_gt_of_lt`, `greedyBlocks_exists_block`,
  `greedyBlocks_block_unique`, `greedyBlocks_existsUnique_block`,
  `greedyBlocks_le_telescoping`, `greedyBlocks_telescoping_le`,
  `greedyBlocks_telescoping_le_zero`.
* Block-count pair restriction:
  `NumberTheory.FewNonzeroDigits.greedyBlocks_length_pair_mem`.

## Source correspondence

* `main.tex` (`arXiv:2112.03077`):
  * Section 6, binary setup and `Ξ = offOrigin ℓ m` —
    `aExp`, `offOrigin`, `mul_eq_one_add_sum_offOrigin`, `dyadic_split_three`,
    `dyadic_split_three_of_popcount_eq_three`
  * Section 6, Lemma — `not_same_part_of_abs_diff_ge`,
    `abs_diff_lt_of_subset_offOrigin_popcount_eq_one`, `two_le_popcount_sum_of_abs_diff_ge`
  * Section 6, Lemma — `popcount_union_sum_two_pow_eq_add`,
    `popcount_union_sum_eq_add_of_gap`
  * Section 6, greedy block partition `κ(a; j)` and Eq. —
    `greedyBlocks`, `nextBlockEnd`, `greedyBlocks_nonempty`, `greedyBlocks_head`,
    `greedyBlocks_pos_length`, `greedyBlocks_mem_Ico`, `greedyBlocks_strictMono`,
    `greedyBlocks_block_span`, `greedyBlocks_gap_gt`, `greedyBlocks_exists_block`,
    `greedyBlocks_telescoping_le`
  * Section 6, Lemma — `greedyBlocks_length_pair_mem`

## Formalization Notes

None.
-/

public section

namespace NumberTheory.FewNonzeroDigits

/-! ### Natural-indexed binary bit exponents -/

/-- The `i`-th `1`-bit exponent of `n : ℕ` in strictly increasing order, returning `0` when
`n.popcount ≤ i`. -/
def aExp (n i : ℕ) : ℕ :=
  if h : i < n.popcount then bitExp n ⟨i, h⟩ else 0

/-- Definitional expansion of `aExp`. -/
theorem aExp_def (n i : ℕ) :
    aExp n i = if h : i < n.popcount then bitExp n ⟨i, h⟩ else 0 := by
  rfl

/-- Evaluation of `aExp n i` when `i < n.popcount`. -/
@[simp]
theorem aExp_of_lt {n i : ℕ} (hi : i < n.popcount) : aExp n i = bitExp n ⟨i, hi⟩ := by
  simp only [aExp_def, hi, ↓reduceDIte]

/-- Evaluation of `aExp n i` when `n.popcount ≤ i`. -/
@[simp]
theorem aExp_of_le {n i : ℕ} (hi : n.popcount ≤ i) : aExp n i = 0 := by
  simp only [aExp_def, Nat.not_lt.mpr hi, ↓reduceDIte]

/-- Strict monotonicity of `aExp n` on indices `< n.popcount`. -/
theorem aExp_lt {n i j : ℕ} (hij : i < j) (hj : j < n.popcount) : aExp n i < aExp n j := by
  have hi : i < n.popcount := hij.trans hj
  rw [aExp_of_lt hi, aExp_of_lt hj, bitExp_lt_iff_lt]
  exact hij

/-- Monotonicity of `aExp n` on indices `< n.popcount`. -/
theorem aExp_le {n i j : ℕ} (hij : i ≤ j) (hj : j < n.popcount) : aExp n i ≤ aExp n j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (aExp_lt hlt hj).le

/-- The map `aExp n` is strictly monotone on `Set.Iio n.popcount`. -/
theorem aExp_strictMonoOn (n : ℕ) : StrictMonoOn (aExp n) (Set.Iio n.popcount) := by
  intro i _ j hj hij
  exact aExp_lt hij hj

/-- The map `aExp n` is monotone on `Set.Iio n.popcount`. -/
theorem aExp_monoOn (n : ℕ) : MonotoneOn (aExp n) (Set.Iio n.popcount) :=
  (aExp_strictMonoOn n).monotoneOn

/-- Strict inequality equivalence for `aExp n` on indices `< n.popcount`. -/
theorem aExp_lt_iff_lt {n i j : ℕ} (hi : i < n.popcount) (hj : j < n.popcount) :
    aExp n i < aExp n j ↔ i < j :=
  (aExp_strictMonoOn n).lt_iff_lt hi hj

/-- Inequality equivalence for `aExp n` on indices `< n.popcount`. -/
theorem aExp_le_iff_le {n i j : ℕ} (hi : i < n.popcount) (hj : j < n.popcount) :
    aExp n i ≤ aExp n j ↔ i ≤ j :=
  (aExp_strictMonoOn n).le_iff_le hi hj

/-- The `0`-th bit exponent of an odd natural number is `0`. -/
theorem aExp_zero_of_odd {n : ℕ} (hn : Odd n) : aExp n 0 = 0 := by
  have hpos : 0 < n.popcount := Nat.popcount_pos_iff.mpr hn.pos
  rw [aExp_of_lt hpos]
  exact bitExp_zero_of_odd hn

/-- Every bit exponent after index `0` in an odd natural number is positive. -/
theorem aExp_pos_of_odd {n i : ℕ} (hn : Odd n) (hi0 : 0 < i) (hi : i < n.popcount) :
    0 < aExp n i := by
  rw [aExp_of_lt hi]
  exact bitExp_pos_of_odd_of_pos hn ⟨i, hi⟩ hi0

/-- Summing `2 ^ aExp n i` over `Finset.range n.popcount` recovers `n`. -/
@[simp]
theorem sum_range_two_pow_aExp (n : ℕ) : ∑ i ∈ Finset.range n.popcount, 2 ^ aExp n i = n := by
  have heq : ∑ i : Fin n.popcount, 2 ^ aExp n i.1 = ∑ i : Fin n.popcount, 2 ^ bitExp n i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aExp_of_lt i.isLt]
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ aExp n i) n.popcount, heq, sum_two_pow_bitExp]

/-- An odd natural number `n` splits as `1 + ∑ i ∈ Finset.Ico 1 n.popcount, 2 ^ aExp n i`. -/
theorem eq_one_add_sum_Ico_two_pow_aExp {n : ℕ} (hn : Odd n) :
    n = 1 + ∑ i ∈ Finset.Ico 1 n.popcount, 2 ^ aExp n i := by
  have hpos : 0 < n.popcount := Nat.popcount_pos_iff.mpr hn.pos
  calc
    n = ∑ i ∈ Finset.range n.popcount, 2 ^ aExp n i := (sum_range_two_pow_aExp n).symm
    _ = ∑ i ∈ Finset.Ico 0 n.popcount, 2 ^ aExp n i := by rw [Nat.Ico_zero_eq_range]
    _ = 2 ^ aExp n 0 + ∑ i ∈ Finset.Ico 1 n.popcount, 2 ^ aExp n i :=
        Finset.sum_eq_sum_Ico_succ_bot hpos (fun i ↦ 2 ^ aExp n i)
    _ = 1 + ∑ i ∈ Finset.Ico 1 n.popcount, 2 ^ aExp n i := by
        rw [aExp_zero_of_odd hn, pow_zero]

/-- For every `i < n.popcount`, `2 ^ aExp n i ≤ n`. -/
theorem two_pow_aExp_le {n i : ℕ} (hi : i < n.popcount) : 2 ^ aExp n i ≤ n := by
  calc
    2 ^ aExp n i ≤ ∑ j ∈ Finset.range n.popcount, 2 ^ aExp n j :=
      Finset.single_le_sum (f := fun j ↦ 2 ^ aExp n j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hi)
    _ = n := sum_range_two_pow_aExp n

/-- Every positive-weight natural number `n` satisfies `2 ^ aExp n (n.popcount - 1) ≤ n`. -/
theorem two_pow_aExp_last_le {n : ℕ} (hn : 0 < n.popcount) :
    2 ^ aExp n (n.popcount - 1) ≤ n :=
  two_pow_aExp_le (Nat.sub_lt hn Nat.one_pos)

/-- Every positive-weight natural number `n` satisfies `n < 2 ^ (1 + aExp n (n.popcount - 1))`. -/
theorem lt_two_pow_one_add_aExp_last {n : ℕ} (hn : 0 < n.popcount) :
    n < 2 ^ (1 + aExp n (n.popcount - 1)) := by
  rw [aExp_of_lt (Nat.sub_lt hn Nat.one_pos)]
  exact lt_two_pow_one_add_bitExp_last hn

/-- If `0 < n.popcount` and `2 ^ K ≤ n`, then `K ≤ aExp n (n.popcount - 1)`. -/
theorem le_aExp_last_of_pow_le {n K : ℕ} (hn : 0 < n.popcount) (hle : 2 ^ K ≤ n) :
    K ≤ aExp n (n.popcount - 1) := by
  have hlt : 2 ^ K < 2 ^ (1 + aExp n (n.popcount - 1)) :=
    lt_of_le_of_lt hle (lt_two_pow_one_add_aExp_last hn)
  have hk : K < 1 + aExp n (n.popcount - 1) :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  omega

/-! ### Off-origin binary product grid -/

/-- The off-origin index grid `{(i, j) | i < ℓ, j < m, (i, j) ≠ (0, 0)}`. -/
def offOrigin (ℓ m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range ℓ ×ˢ Finset.range m).erase (0, 0)

/-- Definitional expansion of `offOrigin`. -/
theorem offOrigin_def (ℓ m : ℕ) :
    offOrigin ℓ m = (Finset.range ℓ ×ˢ Finset.range m).erase (0, 0) := by
  rfl

/-- Membership characterization for `offOrigin`. -/
@[simp, grind =]
theorem mem_offOrigin {ℓ m : ℕ} {u : ℕ × ℕ} :
    u ∈ offOrigin ℓ m ↔ u.1 < ℓ ∧ u.2 < m ∧ u ≠ (0, 0) := by
  rw [offOrigin_def, Finset.mem_erase, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  tauto

/-- Cardinality of `offOrigin ℓ m`. -/
theorem card_offOrigin (ℓ m : ℕ) : (offOrigin ℓ m).card = ℓ * m - 1 := by
  rcases ℓ with _ | ℓ
  · simp [offOrigin_def]
  · rcases m with _ | m
    · simp [offOrigin_def]
    · have hmem : (0, 0) ∈ Finset.range (ℓ + 1) ×ˢ Finset.range (m + 1) := by
        simp
      rw [offOrigin_def, Finset.card_erase_of_mem hmem, Finset.card_product,
        Finset.card_range, Finset.card_range]

/-- Product of two odd integers `a, b` expanded as `1` plus the off-origin binary sum. -/
theorem mul_eq_one_add_sum_offOrigin {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    a * b = 1 + ∑ u ∈ offOrigin a.popcount b.popcount, 2 ^ (aExp a u.1 + aExp b u.2) := by
  have ha0 : 0 < a.popcount := Nat.popcount_pos_iff.mpr ha.pos
  have hb0 : 0 < b.popcount := Nat.popcount_pos_iff.mpr hb.pos
  have hmem0 : (0, 0) ∈ Finset.range a.popcount ×ˢ Finset.range b.popcount := by
    simp [ha0, hb0]
  have hprod :
      a * b = ∑ u ∈ Finset.range a.popcount ×ˢ Finset.range b.popcount,
        2 ^ (aExp a u.1 + aExp b u.2) := by
    calc
      a * b = (∑ i ∈ Finset.range a.popcount, 2 ^ aExp a i) *
          (∑ j ∈ Finset.range b.popcount, 2 ^ aExp b j) := by
            rw [sum_range_two_pow_aExp, sum_range_two_pow_aExp]
      _ = ∑ i ∈ Finset.range a.popcount, ∑ j ∈ Finset.range b.popcount,
          2 ^ (aExp a i + aExp b j) := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add]
      _ = ∑ u ∈ Finset.range a.popcount ×ˢ Finset.range b.popcount,
          2 ^ (aExp a u.1 + aExp b u.2) := by
            rw [← Finset.sum_product']
  rw [hprod, ← Finset.add_sum_erase _ _ hmem0, ← offOrigin_def,
    aExp_zero_of_odd ha, aExp_zero_of_odd hb, pow_zero]

/-- Every off-origin pair `(u.1, u.2)` for odd `a, b` has positive exponent sum
`aExp a u.1 + aExp b u.2`. -/
theorem one_le_add_aExp_of_mem_offOrigin {a b : ℕ} (ha : Odd a) (hb : Odd b) {u : ℕ × ℕ}
    (hu : u ∈ offOrigin a.popcount b.popcount) : 1 ≤ aExp a u.1 + aExp b u.2 := by
  rcases u with ⟨i, j⟩
  rw [mem_offOrigin] at hu
  dsimp only at hu ⊢
  by_cases hi : i = 0
  · subst hi
    have hj0 : 0 < j := by
      by_contra hj
      have hj_eq : j = 0 := by omega
      subst hj_eq
      exact hu.2.2 rfl
    have hpos : 0 < aExp b j := aExp_pos_of_odd hb hj0 hu.2.1
    omega
  · have hi0 : 0 < i := Nat.pos_of_ne_zero hi
    have hpos : 0 < aExp a i := aExp_pos_of_odd ha hi0 hu.1
    omega

/-- Adding `1` to a sum of powers `2 ^ c u` with all `1 ≤ c u` increases its binary Hamming weight
by `1`. -/
theorem popcount_one_add_sum_two_pow_of_pos {ι : Type*} {s : Finset ι} {c : ι → ℕ}
    (hc : ∀ u ∈ s, 1 ≤ c u) :
    (1 + ∑ u ∈ s, 2 ^ c u).popcount = 1 + (∑ u ∈ s, 2 ^ c u).popcount := by
  have hdvd : 2 ∣ ∑ u ∈ s, 2 ^ c u := by
    refine Finset.dvd_sum fun u hu ↦ ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hc u hu)
    rw [hk, pow_succ']
    exact dvd_mul_right 2 _
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, add_comm 1 (2 * k), Nat.popcount_two_mul_add_one, Nat.popcount_two_mul, add_comm]

/-- For odd `a, b`, `(a * b).popcount` equals `1` plus the Hamming weight of the off-origin sum. -/
theorem popcount_mul_eq_one_add_popcount_sum_offOrigin {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    (a * b).popcount =
      1 + (∑ u ∈ offOrigin a.popcount b.popcount, 2 ^ (aExp a u.1 + aExp b u.2)).popcount := by
  rw [mul_eq_one_add_sum_offOrigin ha hb]
  exact popcount_one_add_sum_two_pow_of_pos fun u hu ↦ one_le_add_aExp_of_mem_offOrigin ha hb hu

/-! ### Three-term dyadic splits and separation/additivity lemmas -/

/-- If a sum `∑ u ∈ s, 2 ^ c u` equals `2 ^ x₁ + 2 ^ x₂ + 2 ^ x₃` with `x₁ < x₂ < x₃`, then `s`
partitions into three nonempty pairwise disjoint subsets summing to `2 ^ x₁`, `2 ^ x₂`, and
`2 ^ x₃`. -/
theorem dyadic_split_three {ι : Type*} [DecidableEq ι] {s : Finset ι} (c : ι → ℕ)
    {x₁ x₂ x₃ : ℕ} (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃)
    (hsum : ∑ u ∈ s, 2 ^ c u = 2 ^ x₁ + 2 ^ x₂ + 2 ^ x₃) :
    ∃ s₁ s₂ s₃ : Finset ι,
      s₁ ⊆ s ∧ s₂ ⊆ s ∧ s₃ ⊆ s ∧
      s₁.Nonempty ∧ s₂.Nonempty ∧ s₃.Nonempty ∧
      Disjoint s₁ s₂ ∧ Disjoint s₁ s₃ ∧ Disjoint s₂ s₃ ∧
      s₁ ∪ s₂ ∪ s₃ = s ∧
      ∑ u ∈ s₁, 2 ^ c u = 2 ^ x₁ ∧
      ∑ u ∈ s₂, 2 ^ c u = 2 ^ x₂ ∧
      ∑ u ∈ s₃, 2 ^ c u = 2 ^ x₃ := by
  have hsum₁ : ∑ u ∈ s, 2 ^ c u = 2 ^ x₁ + (2 ^ x₂ + 2 ^ x₃) := by
    rw [hsum, add_assoc]
  have hR₁ : 0 < 2 ^ x₂ + 2 ^ x₃ := Nat.add_pos_left (Nat.two_pow_pos x₂) _
  have hdvd₁ : 2 ^ (x₁ + 1) ∣ 2 ^ x₂ + 2 ^ x₃ :=
    Nat.dvd_add (Nat.pow_dvd_pow 2 hx₁₂) (Nat.pow_dvd_pow 2 (hx₁₂.trans hx₂₃))
  obtain ⟨s₁, hs₁_sub, hs₁_ne, -, hs₁_sum, hrem_sum, -⟩ :=
    exists_greedy_dyadic_split c hR₁ hdvd₁ hsum₁
  have hR₂ : 0 < 2 ^ x₃ := Nat.two_pow_pos x₃
  have hdvd₂ : 2 ^ (x₂ + 1) ∣ 2 ^ x₃ := Nat.pow_dvd_pow 2 hx₂₃
  obtain ⟨s₂, hs₂_sub_rem, hs₂_ne, hs₃_ne, hs₂_sum, hs₃_sum, -⟩ :=
    exists_greedy_dyadic_split c (s := s \ s₁) hR₂ hdvd₂ hrem_sum
  set s₃ := (s \ s₁) \ s₂
  have hs₂_sub : s₂ ⊆ s := hs₂_sub_rem.trans (Finset.sdiff_subset)
  have hs₃_sub : s₃ ⊆ s := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hdisj₁₂ : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact (Finset.mem_sdiff.mp (hs₂_sub_rem hu₂)).2 hu₁
  have hdisj₁₃ : Disjoint s₁ s₃ := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₃
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₃).1).2 hu₁
  have hdisj₂₃ : Disjoint s₂ s₃ := by
    rw [Finset.disjoint_left]
    intro u hu₂ hu₃
    exact (Finset.mem_sdiff.mp hu₃).2 hu₂
  have hunion : s₁ ∪ s₂ ∪ s₃ = s := by
    ext u
    simp only [s₃, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hu | hu) | ⟨⟨hu, _⟩, _⟩)
      · exact hs₁_sub hu
      · exact hs₂_sub hu
      · exact hu
    · intro hu
      by_cases h1 : u ∈ s₁
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : u ∈ s₂
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨⟨hu, h1⟩, h2⟩
  exact ⟨s₁, s₂, s₃, hs₁_sub, hs₂_sub, hs₃_sub, hs₁_ne, hs₂_ne, hs₃_ne,
    hdisj₁₂, hdisj₁₃, hdisj₂₃, hunion, hs₁_sum, hs₂_sum, hs₃_sum⟩

/-- Any natural number of binary Hamming weight `3` decomposes as `2 ^ x₁ + 2 ^ x₂ + 2 ^ x₃` with
`x₁ < x₂ < x₃`. -/
theorem exists_eq_sum_three_two_pow_of_popcount_eq_three {n : ℕ} (hn : n.popcount = 3) :
    ∃ x₁ x₂ x₃ : ℕ, x₁ < x₂ ∧ x₂ < x₃ ∧ n = 2 ^ x₁ + 2 ^ x₂ + 2 ^ x₃ := by
  refine ⟨aExp n 0, aExp n 1, aExp n 2, ?_, ?_, ?_⟩
  · exact aExp_lt (by omega) (by omega)
  · exact aExp_lt (by omega) (by omega)
  · have hsum := sum_range_two_pow_aExp n
    rw [hn, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    exact hsum.symm

/-- If `(∑ u ∈ s, 2 ^ c u).popcount = 3`, then `s` partitions into three nonempty pairwise
disjoint subsets whose partial sums equal `2 ^ x₁`, `2 ^ x₂`, and `2 ^ x₃` for some
`x₁ < x₂ < x₃`. -/
theorem dyadic_split_three_of_popcount_eq_three {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (c : ι → ℕ) (hpop : (∑ u ∈ s, 2 ^ c u).popcount = 3) :
    ∃ s₁ s₂ s₃ : Finset ι, ∃ x₁ x₂ x₃ : ℕ,
      x₁ < x₂ ∧ x₂ < x₃ ∧
      s₁ ⊆ s ∧ s₂ ⊆ s ∧ s₃ ⊆ s ∧
      s₁.Nonempty ∧ s₂.Nonempty ∧ s₃.Nonempty ∧
      Disjoint s₁ s₂ ∧ Disjoint s₁ s₃ ∧ Disjoint s₂ s₃ ∧
      s₁ ∪ s₂ ∪ s₃ = s ∧
      ∑ u ∈ s₁, 2 ^ c u = 2 ^ x₁ ∧
      ∑ u ∈ s₂, 2 ^ c u = 2 ^ x₂ ∧
      ∑ u ∈ s₃, 2 ^ c u = 2 ^ x₃ := by
  obtain ⟨x₁, x₂, x₃, hx₁₂, hx₂₃, hsum⟩ := exists_eq_sum_three_two_pow_of_popcount_eq_three hpop
  obtain ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hne₁, hne₂, hne₃, hd₁₂, hd₁₃, hd₂₃, hun, h1, h2, h3⟩ :=
    dyadic_split_three c hx₁₂ hx₂₃ hsum
  exact ⟨s₁, s₂, s₃, x₁, x₂, x₃, hx₁₂, hx₂₃, hs₁, hs₂, hs₃, hne₁, hne₂, hne₃,
    hd₁₂, hd₁₃, hd₂₃, hun, h1, h2, h3⟩

/-- Any subset `Λ ⊆ offOrigin ℓ m` whose `2 ^ (aExp a u.1 + aExp b u.2)` sum has Hamming weight
`1` satisfies `|(aExp a u.1 + aExp b u.2 : ℤ) - (aExp a v.1 + aExp b v.2 : ℤ)| < ℓ * m` for all
`u, v ∈ Λ`. -/
theorem abs_diff_lt_of_subset_offOrigin_popcount_eq_one
    {a b ℓ m : ℕ} {Λ : Finset (ℕ × ℕ)} (hΛ : Λ ⊆ offOrigin ℓ m)
    (hpop : (∑ u ∈ Λ, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1)
    {u v : ℕ × ℕ} (hu : u ∈ Λ) (hv : v ∈ Λ) :
    |(aExp a u.1 + aExp b u.2 : ℤ) - (aExp a v.1 + aExp b v.2 : ℤ)| < ℓ * m := by
  have hkey := keylemma ⟨u, hu⟩ (fun w : ℕ × ℕ ↦ aExp a w.1 + aExp b w.2) hpop hu hv
  have hcard_le : Λ.card ≤ ℓ * m - 1 := by
    calc
      Λ.card ≤ (offOrigin ℓ m).card := Finset.card_le_card hΛ
      _ = ℓ * m - 1 := card_offOrigin ℓ m
  have hcard_pos : 1 ≤ Λ.card := Finset.card_pos.mpr ⟨u, hu⟩
  have hlm_pos : 2 ≤ ℓ * m := by omega
  have hmax : max (0 : ℤ) (-2 + (Λ.card : ℤ)) < (ℓ * m : ℤ) := by omega
  exact lt_of_le_of_lt (by simpa using hkey) hmax

/-- If `Ξ₁, Ξ₂, Ξ₃ ⊆ offOrigin ℓ m` each have Hamming weight `1` in `2 ^ (aExp a u.1 + aExp b u.2)`,
then any two elements `u, v` with exponent difference at least `ℓ * m` cannot belong to the same
`Ξ_k`. -/
theorem not_same_part_of_abs_diff_ge
    {a b ℓ m : ℕ} {Ξ₁ Ξ₂ Ξ₃ : Finset (ℕ × ℕ)}
    (h₁ : Ξ₁ ⊆ offOrigin ℓ m) (h₂ : Ξ₂ ⊆ offOrigin ℓ m) (h₃ : Ξ₃ ⊆ offOrigin ℓ m)
    (hpop₁ : (∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1)
    (hpop₂ : (∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1)
    (hpop₃ : (∑ u ∈ Ξ₃, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1)
    {u v : ℕ × ℕ}
    (hdiff : (ℓ * m : ℤ) ≤
      |(aExp a u.1 + aExp b u.2 : ℤ) - (aExp a v.1 + aExp b v.2 : ℤ)|) :
    ¬ (u ∈ Ξ₁ ∧ v ∈ Ξ₁) ∧ ¬ (u ∈ Ξ₂ ∧ v ∈ Ξ₂) ∧ ¬ (u ∈ Ξ₃ ∧ v ∈ Ξ₃) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hu, hv⟩
    have hlt := abs_diff_lt_of_subset_offOrigin_popcount_eq_one h₁ hpop₁ hu hv
    omega
  · rintro ⟨hu, hv⟩
    have hlt := abs_diff_lt_of_subset_offOrigin_popcount_eq_one h₂ hpop₂ hu hv
    omega
  · rintro ⟨hu, hv⟩
    have hlt := abs_diff_lt_of_subset_offOrigin_popcount_eq_one h₃ hpop₃ hu hv
    omega

/-- Any subset `S ⊆ offOrigin ℓ m` containing two elements whose exponent difference is at least
`ℓ * m` has binary sum of Hamming weight at least `2`. -/
theorem two_le_popcount_sum_of_abs_diff_ge
    {a b ℓ m : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ offOrigin ℓ m)
    {u v : ℕ × ℕ} (hu : u ∈ S) (hv : v ∈ S)
    (hdiff : (ℓ * m : ℤ) ≤
      |(aExp a u.1 + aExp b u.2 : ℤ) - (aExp a v.1 + aExp b v.2 : ℤ)|) :
    2 ≤ (∑ w ∈ S, 2 ^ (aExp a w.1 + aExp b w.2)).popcount := by
  have hsum_pos : 0 < ∑ w ∈ S, 2 ^ (aExp a w.1 + aExp b w.2) :=
    Finset.sum_pos' (fun _ _ ↦ (Nat.two_pow_pos _).le) ⟨u, hu, Nat.two_pow_pos _⟩
  have hpop_pos : 0 < (∑ w ∈ S, 2 ^ (aExp a w.1 + aExp b w.2)).popcount :=
    Nat.popcount_pos_iff.mpr hsum_pos
  by_contra hlt
  have hpop1 : (∑ w ∈ S, 2 ^ (aExp a w.1 + aExp b w.2)).popcount = 1 := by omega
  have hlt_diff := abs_diff_lt_of_subset_offOrigin_popcount_eq_one hS hpop1 hu hv
  omega

/-- The binary sum of powers of `2` over a nonempty finite set has Hamming weight at least `1`. -/
theorem one_le_popcount_sum_two_pow {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c : ι → ℕ) :
    1 ≤ (∑ u ∈ s, 2 ^ c u).popcount := by
  obtain ⟨u₀, hu₀⟩ := hs
  have hpos : 0 < ∑ u ∈ s, 2 ^ c u :=
    Finset.sum_pos' (fun _ _ ↦ (Nat.two_pow_pos _).le) ⟨u₀, hu₀, Nat.two_pow_pos _⟩
  exact Nat.popcount_pos_iff.mpr hpos

/-- General block-additivity for binary Hamming weight: if `S₂.card < 2 ^ W` and every exponent on
`S₁` exceeds every exponent on `S₂` by at least `W`, then `popcount` splits additively across
`S₁ ∪ S₂`. -/
theorem popcount_union_sum_two_pow_eq_add {ι : Type*} [DecidableEq ι]
    {S₁ S₂ : Finset ι} (c : ι → ℕ) {W : ℕ} (hcard : S₂.card < 2 ^ W)
    (hgap : ∀ u ∈ S₁, ∀ v ∈ S₂, c v + W ≤ c u) :
    (∑ u ∈ S₁ ∪ S₂, 2 ^ c u).popcount =
      (∑ u ∈ S₁, 2 ^ c u).popcount + (∑ u ∈ S₂, 2 ^ c u).popcount := by
  by_cases hS₂ : S₂ = ∅
  · subst hS₂
    simp
  · have hne₂ : S₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS₂
    have hcard_pos : 1 ≤ S₂.card := Finset.card_pos.mpr hne₂
    have hW_pos : 1 ≤ W := by
      by_contra hW0
      have hW_eq : W = 0 := by omega
      rw [hW_eq, pow_zero] at hcard
      omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      have hle := hgap u hu₁ u hu₂
      omega
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
      Finset.mem_image.mp (Finset.max'_mem (S₂.image c) (hne₂.image c))
    set m := c v₀
    have hmax : ∀ v ∈ S₂, c v ≤ m := by
      intro v hv
      rw [hv₀_max]
      exact Finset.le_max' (S₂.image c) (c v) (Finset.mem_image_of_mem c hv)
    have hsum₂_lt : ∑ v ∈ S₂, 2 ^ c v < 2 ^ (m + W) := by
      calc
        ∑ v ∈ S₂, 2 ^ c v ≤ ∑ _v ∈ S₂, 2 ^ m := by
          refine Finset.sum_le_sum fun v hv ↦ Nat.pow_le_pow_right (by omega) (hmax v hv)
        _ = S₂.card * 2 ^ m := by rw [Finset.sum_const, smul_eq_mul]
        _ < 2 ^ W * 2 ^ m := Nat.mul_lt_mul_of_pos_right hcard (Nat.two_pow_pos m)
        _ = 2 ^ (m + W) := by rw [← pow_add, add_comm W m]
    have hdvd₁ : 2 ^ (m + W) ∣ ∑ u ∈ S₁, 2 ^ c u := by
      refine Finset.dvd_sum fun u hu ↦ Nat.pow_dvd_pow 2 ?_
      exact hgap u hu v₀ hv₀_mem
    obtain ⟨Y, hY⟩ := hdvd₁
    rw [Finset.sum_union hdisj, add_comm (∑ u ∈ S₁, 2 ^ c u), hY,
      popcount_add_mul_two_pow_eq hsum₂_lt, Nat.popcount_two_pow_mul, add_comm]

/-- Off-origin block-additivity for binary Hamming weight: if every exponent on `S₁ ⊆ offOrigin ℓ m`
exceeds every exponent on `S₂ ⊆ offOrigin ℓ m` by at least `ℓ * m`, then `popcount` splits
additively across `S₁ ∪ S₂`. -/
theorem popcount_union_sum_eq_add_of_gap
    {a b ℓ m : ℕ} {S₁ S₂ : Finset (ℕ × ℕ)} (hS₂ : S₂ ⊆ offOrigin ℓ m)
    (hgap : ∀ u ∈ S₁, ∀ v ∈ S₂,
      (aExp a v.1 + aExp b v.2) + ℓ * m ≤ aExp a u.1 + aExp b u.2) :
    (∑ u ∈ S₁ ∪ S₂, 2 ^ (aExp a u.1 + aExp b u.2)).popcount =
      (∑ u ∈ S₁, 2 ^ (aExp a u.1 + aExp b u.2)).popcount +
        (∑ u ∈ S₂, 2 ^ (aExp a u.1 + aExp b u.2)).popcount := by
  have hcard : S₂.card < 2 ^ (ℓ * m) := by
    have hle : S₂.card ≤ ℓ * m - 1 := (Finset.card_le_card hS₂).trans (card_offOrigin ℓ m).le
    have hlt_pow : ℓ * m - 1 < 2 ^ (ℓ * m) := by
      rcases eq_zero_or_pos (ℓ * m) with h0 | hpos
      · simp [h0]
      · exact (Nat.sub_lt hpos Nat.one_pos).trans (ℓ * m).lt_two_pow_self
    exact lt_of_le_of_lt hle hlt_pow
  exact popcount_union_sum_two_pow_eq_add (fun u : ℕ × ℕ ↦ aExp a u.1 + aExp b u.2) hcard hgap

/-! ### Greedy dyadic interval partition -/

/-- Least index `i ∈ [start, n)` exceeding `e start + W`, or `n` if no such index exists. -/
@[expose] def nextBlockStart (e : ℕ → ℕ) (n W start : ℕ) : ℕ :=
  let rest := (Finset.Ico start n).filter (fun i ↦ e start + W < e i)
  if h : rest.Nonempty then rest.min' h else n

/-- Definitional expansion of `nextBlockStart`. -/
theorem nextBlockStart_def (e : ℕ → ℕ) (n W start : ℕ) :
    nextBlockStart e n W start =
      let rest := (Finset.Ico start n).filter (fun i ↦ e start + W < e i)
      if h : rest.Nonempty then rest.min' h else n := by
  rfl

/-- Evaluation of `nextBlockStart` when `[start, n)` contains an index with `e start + W < e i`.
-/
theorem nextBlockStart_of_nonempty {e : ℕ → ℕ} {n W start : ℕ}
    (hne : ((Finset.Ico start n).filter (fun i ↦ e start + W < e i)).Nonempty) :
    nextBlockStart e n W start =
      ((Finset.Ico start n).filter (fun i ↦ e start + W < e i)).min' hne := by
  simp only [nextBlockStart_def, hne, ↓reduceDIte]

/-- Evaluation of `nextBlockStart` when no index in `[start, n)` exceeds `e start + W`. -/
theorem nextBlockStart_of_empty {e : ℕ → ℕ} {n W start : ℕ}
    (hemp : (Finset.Ico start n).filter (fun i ↦ e start + W < e i) = ∅) :
    nextBlockStart e n W start = n := by
  have hnot : ¬ ((Finset.Ico start n).filter (fun i ↦ e start + W < e i)).Nonempty := by
    rw [hemp]
    exact Finset.not_nonempty_empty
  simp only [nextBlockStart_def, hnot, ↓reduceDIte]

private theorem lt_nextBlockStart (e : ℕ → ℕ) {n W start : ℕ} (h : start < n) :
    start < nextBlockStart e n W start := by
  rw [nextBlockStart_def]
  dsimp only
  split_ifs with hne
  · have hmem := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_Ico] at hmem
    have hne_s : (Finset.min' _ hne) ≠ start := by
      intro heq
      rw [heq] at hmem
      omega
    omega
  · exact h

private theorem nextBlockStart_le (e : ℕ → ℕ) (n W start : ℕ) :
    nextBlockStart e n W start ≤ n := by
  rw [nextBlockStart_def]
  dsimp only
  split_ifs with hne
  · have hmem := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_Ico] at hmem
    exact hmem.1.2.le
  · exact le_rfl

private theorem le_add_of_lt_nextBlockStart (e : ℕ → ℕ) {n W start i : ℕ}
    (hlo : start ≤ i) (hhi : i < nextBlockStart e n W start) : e i ≤ e start + W := by
  rw [nextBlockStart_def] at hhi
  dsimp only at hhi
  split_ifs at hhi with hne
  · have hmem := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_Ico] at hmem
    have hin : i < n := lt_trans hhi hmem.1.2
    by_contra hgt
    have hi_mem : i ∈ (Finset.Ico start n).filter (fun j ↦ e start + W < e j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hin⟩, Nat.lt_of_not_ge hgt⟩
    have hmin_le := Finset.min'_le _ i hi_mem
    omega
  · by_contra hgt
    have hi_mem : i ∈ (Finset.Ico start n).filter (fun j ↦ e start + W < e j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, Nat.lt_of_not_ge hgt⟩
    exact hne ⟨i, hi_mem⟩

private theorem lt_of_nextBlockStart_lt (e : ℕ → ℕ) {n W start : ℕ}
    (hlt : nextBlockStart e n W start < n) :
    e start + W < e (nextBlockStart e n W start) := by
  by_cases hne : ((Finset.Ico start n).filter (fun i ↦ e start + W < e i)).Nonempty
  · simp only [nextBlockStart_def, hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · simp only [nextBlockStart_def, hne, ↓reduceDIte] at hlt
    omega

/-- Auxiliary greedy block-start list starting at `start` on `[start, n)`. -/
@[expose] def greedyBlocksAux (e : ℕ → ℕ) (n W start : ℕ) : List ℕ :=
  if start < n then
    start :: greedyBlocksAux e n W (nextBlockStart e n W start)
  else
    []
termination_by n - start
decreasing_by
  have hlt : start < nextBlockStart e n W start := lt_nextBlockStart e (by assumption)
  omega

/-- Definitional unfolding of `greedyBlocksAux`. -/
theorem greedyBlocksAux_def (e : ℕ → ℕ) (n W start : ℕ) :
    greedyBlocksAux e n W start =
      if start < n then
        start :: greedyBlocksAux e n W (nextBlockStart e n W start)
      else [] := by
  rw [greedyBlocksAux]

/-- Cons step equation for `greedyBlocksAux` when `start < n`. -/
theorem greedyBlocksAux_eq_cons (e : ℕ → ℕ) {n W start : ℕ} (h : start < n) :
    greedyBlocksAux e n W start = start :: greedyBlocksAux e n W (nextBlockStart e n W start) := by
  rw [greedyBlocksAux_def]
  simp only [h, ↓reduceIte]

/-- Empty characterization for `greedyBlocksAux`. -/
@[simp, grind =]
theorem greedyBlocksAux_eq_nil_iff (e : ℕ → ℕ) (n W start : ℕ) :
    greedyBlocksAux e n W start = [] ↔ n ≤ start := by
  rw [greedyBlocksAux_def]
  split_ifs with h
  · simp [Nat.not_le.mpr h]
  · simp [Nat.not_lt.mp h]

private theorem lt_of_lt_greedyBlocksAux_length {e : ℕ → ℕ} {n W start p : ℕ}
    (hp : p < (greedyBlocksAux e n W start).length) : start < n := by
  by_contra hle
  have heq := (greedyBlocksAux_eq_nil_iff e n W start).mpr (Nat.not_lt.mp hle)
  simp [heq] at hp

private theorem greedyBlocksAux_mem_Ico (e : ℕ → ℕ) (n W : ℕ) :
    ∀ p start (hp : p < (greedyBlocksAux e n W start).length),
      start ≤ (greedyBlocksAux e n W start)[p] ∧ (greedyBlocksAux e n W start)[p] < n := by
  intro p
  induction p with
  | zero =>
    intro start hp
    have hlt := lt_of_lt_greedyBlocksAux_length hp
    have hcons := greedyBlocksAux_eq_cons e (W := W) hlt
    simp only [hcons, List.getElem_cons_zero]
    exact ⟨le_rfl, hlt⟩
  | succ p ih =>
    intro start hp
    have hlt := lt_of_lt_greedyBlocksAux_length hp
    have hcons := greedyBlocksAux_eq_cons e (W := W) hlt
    have hp' : p < (greedyBlocksAux e n W (nextBlockStart e n W start)).length := by
      rw [hcons, List.length_cons] at hp
      omega
    obtain ⟨h1, h2⟩ := ih (nextBlockStart e n W start) hp'
    have hnext := lt_nextBlockStart e (W := W) hlt
    have helem : (greedyBlocksAux e n W start)[p + 1] =
        (greedyBlocksAux e n W (nextBlockStart e n W start))[p] := by
      simp [hcons]
    rw [helem]
    exact ⟨hnext.le.trans h1, h2⟩

private theorem greedyBlocksAux_strictMono (e : ℕ → ℕ) (n W : ℕ) :
    ∀ p q start (hp : p < (greedyBlocksAux e n W start).length)
      (hq : q < (greedyBlocksAux e n W start).length),
      p < q → (greedyBlocksAux e n W start)[p] < (greedyBlocksAux e n W start)[q] := by
  intro p
  induction p with
  | zero =>
    intro q start hp hq hpq
    rcases q with _ | q'
    · omega
    · have hlt := lt_of_lt_greedyBlocksAux_length hp
      have hcons := greedyBlocksAux_eq_cons e (W := W) hlt
      have hq' : q' < (greedyBlocksAux e n W (nextBlockStart e n W start)).length := by
        rw [hcons, List.length_cons] at hq
        omega
      have hmem := (greedyBlocksAux_mem_Ico e n W q' (nextBlockStart e n W start) hq').1
      have hnext := lt_nextBlockStart e (W := W) hlt
      have h0 : (greedyBlocksAux e n W start)[0] = start := by simp [hcons]
      have hq1 : (greedyBlocksAux e n W start)[q' + 1] =
          (greedyBlocksAux e n W (nextBlockStart e n W start))[q'] := by simp [hcons]
      rw [h0, hq1]
      exact lt_of_lt_of_le hnext hmem
  | succ p' ih =>
    intro q start hp hq hpq
    rcases q with _ | q'
    · omega
    · have hlt := lt_of_lt_greedyBlocksAux_length hp
      have hcons := greedyBlocksAux_eq_cons e (W := W) hlt
      have hp' : p' < (greedyBlocksAux e n W (nextBlockStart e n W start)).length := by
        rw [hcons, List.length_cons] at hp
        omega
      have hq' : q' < (greedyBlocksAux e n W (nextBlockStart e n W start)).length := by
        rw [hcons, List.length_cons] at hq
        omega
      have hp1 : (greedyBlocksAux e n W start)[p' + 1] =
          (greedyBlocksAux e n W (nextBlockStart e n W start))[p'] := by simp [hcons]
      have hq1 : (greedyBlocksAux e n W start)[q' + 1] =
          (greedyBlocksAux e n W (nextBlockStart e n W start))[q'] := by simp [hcons]
      rw [hp1, hq1]
      exact ih q' (nextBlockStart e n W start) hp' hq' (by omega)

private theorem greedyBlocksAux_next_eq (e : ℕ → ℕ) (n W : ℕ) :
    ∀ p start (hp : p < (greedyBlocksAux e n W start).length),
      (if h : p + 1 < (greedyBlocksAux e n W start).length then
        (greedyBlocksAux e n W start)[p + 1] else n) =
        nextBlockStart e n W ((greedyBlocksAux e n W start)[p]) := by
  intro p
  induction p with
  | zero =>
    intro start hp
    have hlt := lt_of_lt_greedyBlocksAux_length hp
    have hcons := greedyBlocksAux_eq_cons e (W := W) hlt
    have h0 : (greedyBlocksAux e n W start)[0] = start := by simp [hcons]
    rw [h0]
    by_cases hnxt : nextBlockStart e n W start < n
    · have hcons2 := greedyBlocksAux_eq_cons e (W := W) hnxt
      simp only [hcons, hcons2, List.length_cons, List.getElem_cons_succ, List.getElem_cons_zero]
      split_ifs
      · rfl
      · omega
    · have hnil : greedyBlocksAux e n W (nextBlockStart e n W start) = [] :=
        (greedyBlocksAux_eq_nil_iff e n W _).mpr (Nat.not_lt.mp hnxt)
      have hlen : ¬ (0 + 1 < (greedyBlocksAux e n W start).length) := by
        rw [hcons, hnil]
        simp
      simp only [hlen, ↓reduceDIte]
      have hle := nextBlockStart_le e n W start
      omega
  | succ p' ih =>
    intro start hp
    have hlt := lt_of_lt_greedyBlocksAux_length hp
    have hcons := greedyBlocksAux_eq_cons e (W := W) hlt
    have hp' : p' < (greedyBlocksAux e n W (nextBlockStart e n W start)).length := by
      rw [hcons, List.length_cons] at hp
      omega
    have hih := ih (nextBlockStart e n W start) hp'
    have hlen_iff : p' + 1 + 1 < (greedyBlocksAux e n W start).length ↔
        p' + 1 < (greedyBlocksAux e n W (nextBlockStart e n W start)).length := by
      rw [hcons, List.length_cons]
      omega
    have hp1 : (greedyBlocksAux e n W start)[p' + 1] =
        (greedyBlocksAux e n W (nextBlockStart e n W start))[p'] := by simp [hcons]
    rw [hp1, ← hih]
    by_cases hcond : p' + 1 < (greedyBlocksAux e n W (nextBlockStart e n W start)).length
    · simp only [hcond, ↓reduceDIte]
      split_ifs with hcond'
      · simp only [hcons, List.getElem_cons_succ]
      · exfalso
        exact hcond' (hlen_iff.mpr hcond)
    · have hcond' : ¬ (p' + 1 + 1 < (greedyBlocksAux e n W start).length) := by
        rwa [hlen_iff]
      simp only [hcond', hcond, ↓reduceDIte]

private theorem greedyBlocksAux_exists_block (e : ℕ → ℕ) (n W : ℕ) :
    ∀ k start i, n - start ≤ k → start ≤ i → i < n →
      ∃ p : ℕ, ∃ hp : p < (greedyBlocksAux e n W start).length,
        (greedyBlocksAux e n W start)[p] ≤ i ∧
        i < (if h : p + 1 < (greedyBlocksAux e n W start).length then
          (greedyBlocksAux e n W start)[p + 1] else n) := by
  intro k
  induction k with
  | zero =>
    intro start i hk hsi hin
    omega
  | succ k ih =>
    intro start i hk hsi hin
    have hlt : start < n := lt_of_le_of_lt hsi hin
    have hcons := greedyBlocksAux_eq_cons e (W := W) hlt
    by_cases hnxt : i < nextBlockStart e n W start
    · have hp0 : 0 < (greedyBlocksAux e n W start).length := by
        rw [hcons, List.length_cons]
        omega
      refine ⟨0, hp0, ?_, ?_⟩
      · simpa [hcons] using hsi
      · rw [greedyBlocksAux_next_eq e n W 0 start hp0]
        simpa [hcons] using hnxt
    · have hnext_le : nextBlockStart e n W start ≤ i := Nat.not_lt.mp hnxt
      have hstep := lt_nextBlockStart e (W := W) hlt
      have hk' : n - nextBlockStart e n W start ≤ k := by omega
      obtain ⟨p', hp', hlo', hhi'⟩ := ih (nextBlockStart e n W start) i hk' hnext_le hin
      have hp : p' + 1 < (greedyBlocksAux e n W start).length := by
        rw [hcons, List.length_cons]
        omega
      refine ⟨p' + 1, hp, ?_, ?_⟩
      · simpa [hcons] using hlo'
      · have hlen_iff : p' + 1 + 1 < (greedyBlocksAux e n W start).length ↔
            p' + 1 < (greedyBlocksAux e n W (nextBlockStart e n W start)).length := by
          rw [hcons, List.length_cons]
          omega
        by_cases hcond : p' + 1 < (greedyBlocksAux e n W (nextBlockStart e n W start)).length
        · have hcond' := hlen_iff.mpr hcond
          simp only [hcond', ↓reduceDIte]
          simp only [hcond, ↓reduceDIte] at hhi'
          simpa [hcons] using hhi'
        · have hcond' : ¬ (p' + 1 + 1 < (greedyBlocksAux e n W start).length) := by
            rwa [hlen_iff]
          simp only [hcond', ↓reduceDIte]
          simp only [hcond, ↓reduceDIte] at hhi'
          exact hhi'

/-- Greedy interval-partition starting indices for `e : ℕ → ℕ` on `[1, n)` with block width `W`.
-/
@[expose] def greedyBlocks (e : ℕ → ℕ) (n W : ℕ) : List ℕ :=
  greedyBlocksAux e n W 1

/-- Definitional expansion of `greedyBlocks`. -/
theorem greedyBlocks_def (e : ℕ → ℕ) (n W : ℕ) :
    greedyBlocks e n W = greedyBlocksAux e n W 1 := by
  rfl

/-- Empty characterization for `greedyBlocks`. -/
@[simp, grind =]
theorem greedyBlocks_eq_nil_iff (e : ℕ → ℕ) (n W : ℕ) :
    greedyBlocks e n W = [] ↔ n ≤ 1 := by
  rw [greedyBlocks_def, greedyBlocksAux_eq_nil_iff]

/-- Evaluation of `greedyBlocks` when `n ≤ 1`. -/
theorem greedyBlocks_of_le (e : ℕ → ℕ) {n W : ℕ} (hn : n ≤ 1) : greedyBlocks e n W = [] :=
  (greedyBlocks_eq_nil_iff e n W).mpr hn

/-- First-step cons expansion of `greedyBlocks` when `1 < n`. -/
theorem greedyBlocks_eq_cons_of_lt (e : ℕ → ℕ) {n W : ℕ} (hn : 1 < n) :
    greedyBlocks e n W = 1 :: greedyBlocksAux e n W (nextBlockStart e n W 1) :=
  greedyBlocksAux_eq_cons e hn

/-- Upper endpoint of the `p`-th greedy block `[κ p, nextBlockEnd e n W p)`, equal to `κ (p + 1)`
when `p + 1 < length` and `n` at the last block. -/
@[expose] def nextBlockEnd (e : ℕ → ℕ) (n W p : ℕ) : ℕ :=
  if h : p + 1 < (greedyBlocks e n W).length then (greedyBlocks e n W)[p + 1] else n

/-- Definitional expansion of `nextBlockEnd`. -/
theorem nextBlockEnd_def (e : ℕ → ℕ) (n W p : ℕ) :
    nextBlockEnd e n W p =
      if h : p + 1 < (greedyBlocks e n W).length then (greedyBlocks e n W)[p + 1] else n := by
  rfl

/-- Evaluation of `nextBlockEnd` at non-final blocks. -/
@[simp]
theorem nextBlockEnd_of_lt {e : ℕ → ℕ} {n W p : ℕ} (hp : p + 1 < (greedyBlocks e n W).length) :
    nextBlockEnd e n W p = (greedyBlocks e n W)[p + 1] := by
  simp only [nextBlockEnd_def, hp, ↓reduceDIte]

/-- Evaluation of `nextBlockEnd` at or past the last block. -/
@[simp]
theorem nextBlockEnd_of_le {e : ℕ → ℕ} {n W p : ℕ} (hp : (greedyBlocks e n W).length ≤ p + 1) :
    nextBlockEnd e n W p = n := by
  simp only [nextBlockEnd_def, Nat.not_lt.mpr hp, ↓reduceDIte]

/-- Characterization of `nextBlockEnd` via `nextBlockStart`: for every block index `p`, the upper
endpoint `nextBlockEnd e n W p` equals `nextBlockStart e n W ((greedyBlocks e n W)[p])`. -/
theorem greedyBlocks_nextBlockEnd_eq (e : ℕ → ℕ) {n W p : ℕ}
    (hp : p < (greedyBlocks e n W).length) :
    nextBlockEnd e n W p = nextBlockStart e n W ((greedyBlocks e n W)[p]) := by
  exact greedyBlocksAux_next_eq e n W p 1 hp

/-- For `1 < n`, `greedyBlocks e n W` is nonempty. -/
theorem greedyBlocks_nonempty (e : ℕ → ℕ) {n W : ℕ} (hn : 1 < n) :
    greedyBlocks e n W ≠ [] := by
  rw [greedyBlocks, greedyBlocksAux_eq_cons e hn]
  exact List.cons_ne_nil _ _

/-- For `1 < n`, `(greedyBlocks e n W).length ≥ 1`. -/
theorem greedyBlocks_pos_length (e : ℕ → ℕ) {n W : ℕ} (hn : 1 < n) :
    1 ≤ (greedyBlocks e n W).length :=
  List.length_pos_iff.mpr (greedyBlocks_nonempty e hn)

/-- For `1 < n`, the head of `greedyBlocks e n W` is `1`. -/
theorem greedyBlocks_head (e : ℕ → ℕ) {n W : ℕ} (hn : 1 < n) :
    (greedyBlocks e n W)[0]? = some 1 := by
  rw [greedyBlocks, greedyBlocksAux_eq_cons e hn]
  rfl

/-- For `1 < n`, the `0`-th block start `(greedyBlocks e n W)[0]` equals `1`. -/
theorem greedyBlocks_zero (e : ℕ → ℕ) {n W : ℕ} (hn : 1 < n) :
    (greedyBlocks e n W)[0]'(greedyBlocks_pos_length e hn) = 1 := by
  have h := greedyBlocks_head e (W := W) hn
  rw [List.getElem?_eq_getElem (greedyBlocks_pos_length e hn)] at h
  exact Option.some.inj h

/-- Every block starting index lies in `[1, n)`. -/
theorem greedyBlocks_mem_Ico (e : ℕ → ℕ) {n W p : ℕ} (hp : p < (greedyBlocks e n W).length) :
    1 ≤ (greedyBlocks e n W)[p] ∧ (greedyBlocks e n W)[p] < n :=
  greedyBlocksAux_mem_Ico e n W p 1 hp

/-- Block starting indices of `greedyBlocks e n W` are strictly increasing. -/
theorem greedyBlocks_strictMono (e : ℕ → ℕ) {n W p q : ℕ}
    (hp : p < (greedyBlocks e n W).length) (hq : q < (greedyBlocks e n W).length)
    (hpq : p < q) : (greedyBlocks e n W)[p] < (greedyBlocks e n W)[q] :=
  greedyBlocksAux_strictMono e n W p q 1 hp hq hpq

/-- Block starting indices of `greedyBlocks e n W` are monotone. -/
theorem greedyBlocks_mono (e : ℕ → ℕ) {n W p q : ℕ}
    (hp : p < (greedyBlocks e n W).length) (hq : q < (greedyBlocks e n W).length)
    (hpq : p ≤ q) : (greedyBlocks e n W)[p] ≤ (greedyBlocks e n W)[q] := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · exact (greedyBlocks_strictMono e hp hq hlt).le

/-- Each block `[κ p, nextBlockEnd e n W p)` is nonempty: `κ p < nextBlockEnd e n W p`. -/
theorem greedyBlocks_lt_nextBlockEnd (e : ℕ → ℕ) {n W p : ℕ}
    (hp : p < (greedyBlocks e n W).length) :
    (greedyBlocks e n W)[p] < nextBlockEnd e n W p := by
  by_cases hp1 : p + 1 < (greedyBlocks e n W).length
  · rw [nextBlockEnd_of_lt hp1]
    exact greedyBlocks_strictMono e hp hp1 (Nat.lt_succ_self p)
  · rw [nextBlockEnd_of_le (Nat.not_lt.mp hp1)]
    exact (greedyBlocks_mem_Ico e hp).2

/-- Every block upper endpoint satisfies `nextBlockEnd e n W p ≤ n`. -/
theorem greedyBlocks_nextBlockEnd_le (e : ℕ → ℕ) (n W p : ℕ) :
    nextBlockEnd e n W p ≤ n := by
  by_cases hp1 : p + 1 < (greedyBlocks e n W).length
  · rw [nextBlockEnd_of_lt hp1]
    exact (greedyBlocks_mem_Ico e hp1).2.le
  · rw [nextBlockEnd_of_le (Nat.not_lt.mp hp1)]

/-- Every index `i` in block `p` (`κ p ≤ i < nextBlockEnd e n W p`) satisfies
`e i ≤ e (κ p) + W`. -/
theorem greedyBlocks_block_span (e : ℕ → ℕ) {n W p i : ℕ}
    (hp : p < (greedyBlocks e n W).length) (hlo : (greedyBlocks e n W)[p] ≤ i)
    (hhi : i < nextBlockEnd e n W p) : e i ≤ e ((greedyBlocks e n W)[p]) + W := by
  have hnext := greedyBlocksAux_next_eq e n W p 1 hp
  change nextBlockEnd e n W p = nextBlockStart e n W ((greedyBlocks e n W)[p]) at hnext
  rw [hnext] at hhi
  exact le_add_of_lt_nextBlockStart e hlo hhi

/-- Consecutive greedy blocks satisfy the width-exceedance gap `e (κ p) + W < e (κ (p + 1))`. -/
theorem greedyBlocks_gap_gt (e : ℕ → ℕ) {n W p : ℕ}
    (hp : p + 1 < (greedyBlocks e n W).length) :
    e ((greedyBlocks e n W)[p]) + W < e ((greedyBlocks e n W)[p + 1]) := by
  have hp0 : p < (greedyBlocks e n W).length := Nat.lt_of_succ_lt hp
  have hnext := greedyBlocksAux_next_eq e n W p 1 hp0
  change nextBlockEnd e n W p = nextBlockStart e n W ((greedyBlocks e n W)[p]) at hnext
  rw [nextBlockEnd_of_lt hp] at hnext
  have hlt : nextBlockStart e n W ((greedyBlocks e n W)[p]) < n := by
    rw [← hnext]
    exact (greedyBlocks_mem_Ico e hp).2
  rw [hnext]
  exact lt_of_nextBlockStart_lt e hlt

/-- For a monotone sequence `e` on `[1, n)`, any two block starts with `p < q` satisfy
`e (κ p) + W < e (κ q)`. -/
theorem greedyBlocks_gap_gt_of_lt (e : ℕ → ℕ) {n W p q : ℕ}
    (hq : q < (greedyBlocks e n W).length) (hpq : p < q)
    (he : MonotoneOn e (Set.Ico 1 n)) :
    e ((greedyBlocks e n W)[p]) + W < e ((greedyBlocks e n W)[q]) := by
  have hp1 : p + 1 < (greedyBlocks e n W).length := lt_of_le_of_lt hpq hq
  have hgap := greedyBlocks_gap_gt e hp1
  have hmem1 := greedyBlocks_mem_Ico e hp1
  have hmemq := greedyBlocks_mem_Ico e hq
  have hmono_idx := greedyBlocks_mono e hp1 hq hpq
  have hle : e ((greedyBlocks e n W)[p + 1]) ≤ e ((greedyBlocks e n W)[q]) :=
    he hmem1 hmemq hmono_idx
  exact lt_of_lt_of_le hgap hle

/-- Every index `i ∈ [1, n)` lies in `[κ p, nextBlockEnd e n W p)` for some block `p`. -/
theorem greedyBlocks_exists_block (e : ℕ → ℕ) {n W i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    ∃ p : ℕ, ∃ hp : p < (greedyBlocks e n W).length,
      (greedyBlocks e n W)[p] ≤ i ∧ i < nextBlockEnd e n W p := by
  obtain ⟨p, hp, hlo, hhi⟩ :=
    greedyBlocksAux_exists_block e n W (n - 1) 1 i le_rfl hi1 hin
  exact ⟨p, hp, hlo, hhi⟩

/-- Block membership in `[κ p, nextBlockEnd e n W p)` is unique. -/
theorem greedyBlocks_block_unique (e : ℕ → ℕ) {n W i p q : ℕ}
    (hp : p < (greedyBlocks e n W).length) (hq : q < (greedyBlocks e n W).length)
    (hip : (greedyBlocks e n W)[p] ≤ i ∧ i < nextBlockEnd e n W p)
    (hiq : (greedyBlocks e n W)[q] ≤ i ∧ i < nextBlockEnd e n W q) : p = q := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hpq | hqp
  · have hp1 : p + 1 < (greedyBlocks e n W).length := lt_of_le_of_lt hpq hq
    have hmono := greedyBlocks_mono e hp1 hq hpq
    rw [nextBlockEnd_of_lt hp1] at hip
    omega
  · have hq1 : q + 1 < (greedyBlocks e n W).length := lt_of_le_of_lt hqp hp
    have hmono := greedyBlocks_mono e hq1 hp hqp
    rw [nextBlockEnd_of_lt hq1] at hiq
    omega

/-- Every index `i ∈ [1, n)` lies in `[κ p, nextBlockEnd e n W p)` for a unique `p`. -/
theorem greedyBlocks_existsUnique_block (e : ℕ → ℕ) {n W i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    ∃! p : ℕ, ∃ hp : p < (greedyBlocks e n W).length,
      (greedyBlocks e n W)[p] ≤ i ∧ i < nextBlockEnd e n W p := by
  obtain ⟨p, hp, hip⟩ := greedyBlocks_exists_block e hi1 hin
  exact ⟨p, ⟨hp, hip⟩, fun q ⟨hq, hiq⟩ ↦ greedyBlocks_block_unique e hq hp hiq hip⟩

/-- Telescoping additive upper bound from block `p₀` to `n - 1` when jumps at block boundaries
`p + 1` (`p₀ ≤ p`) satisfy `e (κ (p + 1)) - e (κ (p + 1) - 1) ≤ D`. -/
theorem greedyBlocks_le_telescoping (e : ℕ → ℕ) {n W D p₀ : ℕ}
    (hp₀ : p₀ < (greedyBlocks e n W).length)
    (hjump : ∀ p, p₀ ≤ p → ∀ hp1 : p + 1 < (greedyBlocks e n W).length,
      e ((greedyBlocks e n W)[p + 1]) - e ((greedyBlocks e n W)[p + 1] - 1) ≤ D) :
    e (n - 1) ≤ e ((greedyBlocks e n W)[p₀]) +
      ((greedyBlocks e n W).length - p₀) * W +
      ((greedyBlocks e n W).length - p₀ - 1) * D := by
  have hind : ∀ k p (hp : p < (greedyBlocks e n W).length),
      (greedyBlocks e n W).length - 1 - p = k →
      (∀ q, p ≤ q → ∀ hq1 : q + 1 < (greedyBlocks e n W).length,
        e ((greedyBlocks e n W)[q + 1]) - e ((greedyBlocks e n W)[q + 1] - 1) ≤ D) →
      e (n - 1) ≤ e ((greedyBlocks e n W)[p]) +
        ((greedyBlocks e n W).length - p) * W +
        ((greedyBlocks e n W).length - p - 1) * D := by
    intro k
    induction k with
    | zero =>
      intro p hp hk _
      have hp_last : ¬ (p + 1 < (greedyBlocks e n W).length) := by omega
      have hmem := greedyBlocks_mem_Ico e (W := W) hp
      have hlo : (greedyBlocks e n W)[p] ≤ n - 1 := by omega
      have hhi : n - 1 < nextBlockEnd e n W p := by
        rw [nextBlockEnd_of_le (Nat.not_lt.mp hp_last)]
        omega
      have hspan := greedyBlocks_block_span e hp hlo hhi
      have h1 : (greedyBlocks e n W).length - p = 1 := by omega
      have h2 : (greedyBlocks e n W).length - p - 1 = 0 := by omega
      rw [h2, h1, one_mul, zero_mul, add_zero]
      exact hspan
    | succ k ih =>
      intro p hp hk hjp
      have hp1 : p + 1 < (greedyBlocks e n W).length := by omega
      have hk' : (greedyBlocks e n W).length - 1 - (p + 1) = k := by omega
      have hjp' : ∀ q, p + 1 ≤ q → ∀ hq1 : q + 1 < (greedyBlocks e n W).length,
          e ((greedyBlocks e n W)[q + 1]) - e ((greedyBlocks e n W)[q + 1] - 1) ≤ D :=
        fun q hq hq1 ↦ hjp q (by omega) hq1
      have hih := ih (p + 1) hp1 hk' hjp'
      have hstrict := greedyBlocks_strictMono e (W := W) hp hp1 (Nat.lt_succ_self p)
      have hlo : (greedyBlocks e n W)[p] ≤ (greedyBlocks e n W)[p + 1] - 1 := by omega
      have hhi : (greedyBlocks e n W)[p + 1] - 1 < nextBlockEnd e n W p := by
        rw [nextBlockEnd_of_lt hp1]
        have hpos : 1 ≤ (greedyBlocks e n W)[p + 1] := (greedyBlocks_mem_Ico e hp1).1
        omega
      have hspan := greedyBlocks_block_span e hp hlo hhi
      have hj := hjp p le_rfl hp1
      have hstep : e ((greedyBlocks e n W)[p + 1]) ≤ e ((greedyBlocks e n W)[p]) + W + D := by
        omega
      have hW_eq : (greedyBlocks e n W).length - p =
          ((greedyBlocks e n W).length - (p + 1)) + 1 := by omega
      have hD_eq : (greedyBlocks e n W).length - p - 1 =
          ((greedyBlocks e n W).length - (p + 1) - 1) + 1 := by omega
      calc
        e (n - 1)
            ≤ e ((greedyBlocks e n W)[p + 1]) +
                ((greedyBlocks e n W).length - (p + 1)) * W +
                ((greedyBlocks e n W).length - (p + 1) - 1) * D := hih
        _ ≤ (e ((greedyBlocks e n W)[p]) + W + D) +
                ((greedyBlocks e n W).length - (p + 1)) * W +
                ((greedyBlocks e n W).length - (p + 1) - 1) * D := by omega
        _ = e ((greedyBlocks e n W)[p]) +
                (((greedyBlocks e n W).length - (p + 1)) + 1) * W +
                (((greedyBlocks e n W).length - (p + 1) - 1) + 1) * D := by ring
        _ = e ((greedyBlocks e n W)[p]) +
                ((greedyBlocks e n W).length - p) * W +
                ((greedyBlocks e n W).length - p - 1) * D := by rw [← hW_eq, ← hD_eq]
  exact hind ((greedyBlocks e n W).length - 1 - p₀) p₀ hp₀ rfl hjump

/-- Telescoping difference bound `e (n - 1) - e (κ p₀) ≤ (length - p₀) * W + (length - p₀ - 1) * D`.
-/
theorem greedyBlocks_telescoping_le (e : ℕ → ℕ) {n W D p₀ : ℕ}
    (hp₀ : p₀ < (greedyBlocks e n W).length)
    (hjump : ∀ p, p₀ ≤ p → ∀ hp1 : p + 1 < (greedyBlocks e n W).length,
      e ((greedyBlocks e n W)[p + 1]) - e ((greedyBlocks e n W)[p + 1] - 1) ≤ D) :
    e (n - 1) - e ((greedyBlocks e n W)[p₀]) ≤
      ((greedyBlocks e n W).length - p₀) * W +
      ((greedyBlocks e n W).length - p₀ - 1) * D := by
  have hle := greedyBlocks_le_telescoping e hp₀ hjump
  omega

/-- Full-range telescoping difference bound from `1` to `n - 1`. -/
theorem greedyBlocks_telescoping_le_zero (e : ℕ → ℕ) {n W D : ℕ} (hn : 1 < n)
    (hjump : ∀ p, ∀ hp1 : p + 1 < (greedyBlocks e n W).length,
      e ((greedyBlocks e n W)[p + 1]) - e ((greedyBlocks e n W)[p + 1] - 1) ≤ D) :
    e (n - 1) - e 1 ≤
      (greedyBlocks e n W).length * W + ((greedyBlocks e n W).length - 1) * D := by
  have hpos := greedyBlocks_pos_length e (W := W) hn
  have hle := greedyBlocks_telescoping_le e hpos fun p _ hp1 ↦ hjump p hp1
  rwa [greedyBlocks_zero e hn, Nat.sub_zero] at hle

/-! ### Restriction on block-count pairs -/

private theorem card_le_three_of_chain_gap_offOrigin
    {a b ℓ m k : ℕ} {Ξ₁ Ξ₂ Ξ₃ : Finset (ℕ × ℕ)}
    (h₁ : Ξ₁ ⊆ offOrigin ℓ m) (h₂ : Ξ₂ ⊆ offOrigin ℓ m) (h₃ : Ξ₃ ⊆ offOrigin ℓ m)
    (hcover : Ξ₁ ∪ Ξ₂ ∪ Ξ₃ = offOrigin ℓ m)
    (hpop₁ : (∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1)
    (hpop₂ : (∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1)
    (hpop₃ : (∑ u ∈ Ξ₃, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1)
    (f : Fin k → ℕ × ℕ) (hf_mem : ∀ i, f i ∈ offOrigin ℓ m)
    (hf_gap : ∀ i j : Fin k, i < j →
      aExp a (f i).1 + aExp b (f i).2 + ℓ * m ≤ aExp a (f j).1 + aExp b (f j).2) :
    k ≤ 3 := by
  classical
  let tag : Fin k → Fin 3 := fun i ↦
    if f i ∈ Ξ₁ then 0 else if f i ∈ Ξ₂ then 1 else 2
  have hinj : Function.Injective tag := by
    intro i j hij
    by_contra hne
    have hdiff : (ℓ * m : ℤ) ≤
        |(aExp a (f i).1 + aExp b (f i).2 : ℤ) - (aExp a (f j).1 + aExp b (f j).2 : ℤ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hg := hf_gap i j hlt
        have hneg : (aExp a (f i).1 + aExp b (f i).2 : ℤ) - (aExp a (f j).1 + aExp b (f j).2 : ℤ)
            ≤ -(ℓ * m : ℤ) := by omega
        exact (by omega : (ℓ * m : ℤ) ≤ -((aExp a (f i).1 + aExp b (f i).2 : ℤ) -
          (aExp a (f j).1 + aExp b (f j).2 : ℤ))).trans (neg_le_abs _)
      · have hg := hf_gap j i hgt
        exact (by omega : (ℓ * m : ℤ) ≤ (aExp a (f i).1 + aExp b (f i).2 : ℤ) -
          (aExp a (f j).1 + aExp b (f j).2 : ℤ)).trans (le_abs_self _)
    have hnot := not_same_part_of_abs_diff_ge h₁ h₂ h₃ hpop₁ hpop₂ hpop₃ hdiff
    have hfi : f i ∈ Ξ₁ ∪ Ξ₂ ∪ Ξ₃ := hcover ▸ hf_mem i
    have hfj : f j ∈ Ξ₁ ∪ Ξ₂ ∪ Ξ₃ := hcover ▸ hf_mem j
    simp only [Finset.mem_union] at hfi hfj
    by_cases hi1 : f i ∈ Ξ₁ <;> by_cases hi2 : f i ∈ Ξ₂ <;>
      by_cases hj1 : f j ∈ Ξ₁ <;> by_cases hj2 : f j ∈ Ξ₂ <;>
      simp [tag, hi1, hi2, hj1, hj2] at hij <;> tauto
  have hle := Fintype.card_le_of_injective tag hinj
  simpa using hle

private theorem greedyBlocks_length_bound_of_le
    {a b ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (ha : Odd a) (hb : Odd b)
    (hpa : a.popcount = ℓ) (hpb : b.popcount = m) (hpab : (a * b).popcount = 4)
    (hr : (greedyBlocks (aExp a) ℓ (ℓ * m)).length ≤
      (greedyBlocks (aExp b) m (ℓ * m)).length) :
    ((greedyBlocks (aExp a) ℓ (ℓ * m)).length,
      (greedyBlocks (aExp b) m (ℓ * m)).length) ∈
        ({(1, 1), (1, 2), (1, 3), (2, 2)} : Set (ℕ × ℕ)) := by
  have hpop3 :
      (∑ u ∈ offOrigin ℓ m, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 3 := by
    have h := popcount_mul_eq_one_add_popcount_sum_offOrigin ha hb
    rw [hpa, hpb, hpab] at h
    omega
  obtain ⟨Ξ₁, Ξ₂, Ξ₃, x₁, x₂, x₃, -, -, h₁, h₂, h₃, -, -, -, -, -, -, hcover, hx₁, hx₂, hx₃⟩ :=
    dyadic_split_three_of_popcount_eq_three (fun u : ℕ × ℕ ↦ aExp a u.1 + aExp b u.2) hpop3
  have hpop₁ : (∑ u ∈ Ξ₁, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1 := by
    rw [hx₁, Nat.popcount_two_pow]
  have hpop₂ : (∑ u ∈ Ξ₂, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1 := by
    rw [hx₂, Nat.popcount_two_pow]
  have hpop₃ : (∑ u ∈ Ξ₃, 2 ^ (aExp a u.1 + aExp b u.2)).popcount = 1 := by
    rw [hx₃, Nat.popcount_two_pow]
  set bsA := greedyBlocks (aExp a) ℓ (ℓ * m)
  set bsB := greedyBlocks (aExp b) m (ℓ * m)
  have ha1 : 1 ≤ bsA.length := greedyBlocks_pos_length (aExp a) (by omega)
  have hb_mono : MonotoneOn (aExp b) (Set.Ico 1 m) :=
    fun _ _ _ hj hij ↦ aExp_le hij (by rw [hpb]; exact hj.2)
  have hrb_le : bsB.length ≤ 3 := by
    refine card_le_three_of_chain_gap_offOrigin h₁ h₂ h₃ hcover hpop₁ hpop₂ hpop₃
      (fun q : Fin bsB.length ↦ (0, bsB[q.1])) ?_ ?_
    · intro q
      have hmem := greedyBlocks_mem_Ico (aExp b) q.isLt
      dsimp only [bsB] at hmem ⊢
      rw [mem_offOrigin]
      refine ⟨by omega, hmem.2, fun heq ↦ ?_⟩
      have hq2 := congrArg Prod.snd heq
      omega
    · intro q₁ q₂ hq
      have hgap := greedyBlocks_gap_gt_of_lt (aExp b) q₂.isLt hq hb_mono
      dsimp only [bsB] at hgap ⊢
      rw [aExp_zero_of_odd ha]
      omega
  have hnot_23 : ¬ (2 ≤ bsA.length ∧ bsB.length = 3) := by
    rintro ⟨ha2, hb3⟩
    have ha0 : 0 < bsA.length := by omega
    have ha1' : 1 < bsA.length := by omega
    have hb0 : 0 < bsB.length := by omega
    have hb1 : 1 < bsB.length := by omega
    have hb2 : 2 < bsB.length := by omega
    let g : ℕ → ℕ × ℕ := fun i ↦
      if i = 0 then (bsA[0], bsB[0])
      else if i = 1 then (bsA[0], bsB[1])
      else if i = 2 then (bsA[1], bsB[1])
      else (bsA[1], bsB[2])
    have hg_mem : ∀ i : Fin 4, g i.1 ∈ offOrigin ℓ m := by
      have ha_0 : 1 ≤ bsA[0] ∧ bsA[0] < ℓ := greedyBlocks_mem_Ico (aExp a) ha0
      have ha_1 : 1 ≤ bsA[1] ∧ bsA[1] < ℓ := greedyBlocks_mem_Ico (aExp a) ha1'
      have hb_0 : 1 ≤ bsB[0] ∧ bsB[0] < m := greedyBlocks_mem_Ico (aExp b) hb0
      have hb_1 : 1 ≤ bsB[1] ∧ bsB[1] < m := greedyBlocks_mem_Ico (aExp b) hb1
      have hb_2 : 1 ≤ bsB[2] ∧ bsB[2] < m := greedyBlocks_mem_Ico (aExp b) hb2
      intro i
      rcases i with ⟨i, hi⟩
      interval_cases i <;> dsimp only [g] <;> simp only [ite_true, ite_false, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, mem_offOrigin]
      · exact ⟨ha_0.2, hb_0.2, fun h ↦ by have h1 := congrArg Prod.fst h; omega⟩
      · exact ⟨ha_0.2, hb_1.2, fun h ↦ by have h1 := congrArg Prod.fst h; omega⟩
      · exact ⟨ha_1.2, hb_1.2, fun h ↦ by have h1 := congrArg Prod.fst h; omega⟩
      · exact ⟨ha_1.2, hb_2.2, fun h ↦ by have h1 := congrArg Prod.fst h; omega⟩
    have hg_step0 :
        aExp a bsA[0] + aExp b bsB[0] + ℓ * m ≤ aExp a bsA[0] + aExp b bsB[1] := by
      have hgap := greedyBlocks_gap_gt (aExp b) hb1
      change aExp b bsB[0] + ℓ * m < aExp b bsB[1] at hgap
      omega
    have hg_step1 :
        aExp a bsA[0] + aExp b bsB[1] + ℓ * m ≤ aExp a bsA[1] + aExp b bsB[1] := by
      have hgap := greedyBlocks_gap_gt (aExp a) ha1'
      change aExp a bsA[0] + ℓ * m < aExp a bsA[1] at hgap
      omega
    have hg_step2 :
        aExp a bsA[1] + aExp b bsB[1] + ℓ * m ≤ aExp a bsA[1] + aExp b bsB[2] := by
      have hgap := greedyBlocks_gap_gt (aExp b) hb2
      change aExp b bsB[1] + ℓ * m < aExp b bsB[2] at hgap
      omega
    have hg_gap : ∀ i j : Fin 4, i < j →
        aExp a (g i.1).1 + aExp b (g i.1).2 + ℓ * m ≤
          aExp a (g j.1).1 + aExp b (g j.1).2 := by
      intro i j hij
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      change i < j at hij
      interval_cases i <;> interval_cases j <;>
        (first
          | omega
          | (dsimp only [g]; simp only [ite_true, ite_false, Nat.reduceEqDiff]; omega))
    have h4 : 4 ≤ 3 :=
      card_le_three_of_chain_gap_offOrigin h₁ h₂ h₃ hcover hpop₁ hpop₂ hpop₃
        (fun i : Fin 4 ↦ g i.1) hg_mem hg_gap
    omega
  set ra := bsA.length
  set rb := bsB.length
  have hcases : (ra = 1 ∧ rb = 1) ∨ (ra = 1 ∧ rb = 2) ∨ (ra = 1 ∧ rb = 3) ∨ (ra = 2 ∧ rb = 2) := by
    omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [ra, rb, bsA, bsB, h1, h2]

/-- Restriction on greedy block-count pairs `(r(a), r(b))`: when `3 ≤ ℓ`, `3 ≤ m`, `a, b` are odd
with `a.popcount = ℓ`, `b.popcount = m`, and `(a * b).popcount = 4`, the pair of block counts
lies in `{(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)}`. -/
theorem greedyBlocks_length_pair_mem
    {a b ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (hm : 3 ≤ m) (ha : Odd a) (hb : Odd b)
    (hpa : a.popcount = ℓ) (hpb : b.popcount = m) (hpab : (a * b).popcount = 4) :
    ((greedyBlocks (aExp a) ℓ (ℓ * m)).length,
      (greedyBlocks (aExp b) m (ℓ * m)).length) ∈
        ({(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)} : Set (ℕ × ℕ)) := by
  by_cases hr :
      (greedyBlocks (aExp a) ℓ (ℓ * m)).length ≤ (greedyBlocks (aExp b) m (ℓ * m)).length
  · have hmem := greedyBlocks_length_bound_of_le hℓ ha hb hpa hpb hpab hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem ⊢
    tauto
  · have hr' :
        (greedyBlocks (aExp b) m (m * ℓ)).length ≤ (greedyBlocks (aExp a) ℓ (m * ℓ)).length := by
      rw [Nat.mul_comm m ℓ]
      omega
    have hpba : (b * a).popcount = 4 := by rwa [Nat.mul_comm]
    have hmem := greedyBlocks_length_bound_of_le hm hb ha hpb hpa hpba hr'
    rw [Nat.mul_comm m ℓ] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem ⊢
    tauto

end NumberTheory.FewNonzeroDigits
