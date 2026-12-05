module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauseer, "Proof of
   the Bessenrodt--Ono inequality by Induction", arXiv:2108.00191v1,
   https://arxiv.org/abs/2108.00191, DOI: https://doi.org/10.1007/s40993-021-00301-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DArcais

/-!
# Proof of the Bessenrodt--Ono Inequality for Partition Numbers by Induction

This module formalizes Sections 1 and 2 of Heim and Neuhauser (*Proof of the Bessenrodt--Ono
inequality by Induction*, `arXiv:2108.00191v1`) for the ordinary integer partition function
`p(n) = Fintype.card n.Partition`:

- **Initial partition values**: Exact evaluation of `Fintype.card n.Partition` for `0 ≤ n ≤ 10`
  (`card_partition_zero_to_ten`).
- **Combinatorial double-growth bound**: Strict inequality `p(b + 1) < 2 p(b)` for all `b ≥ 2`
  (`card_succ_lt_two_mul`), proved via injective maps on the parts-containing-`1` and `1`-free
  sectors of `(b + 1).Partition`.
- **Euler-recurrence `L + R` decomposition**: Definitions `partitionLeftSum`, `partitionRightTerm`,
  and `partitionRightSum`, exact identity `card_mul_sub_card_add_eq`, and strict logarithmic lower
  bound `neg_mul_card_mul_one_add_log_lt_partitionLeftSum`.
- **Quartic binomial dominance**: Strict inequality
  `forty_eight_mul_sq_mul_one_add_log_lt_sum_choose` comparing `48 a^2 (1 + log(2 a))` against the
  degree-`4` truncated binomial lower bound for `a ≥ 1093`.
- **Bessenrodt--Ono inequality and boundary sharpness**: Unconditional proof of `card_add_lt_mul`
  for all `a ≥ 2`, `b ≥ 2` with `a + b ≥ 10` by strong induction on `a + b`, together with
  sharpness witnesses `card_mul_eq_card_add_two_seven`, `card_mul_lt_card_add_one_nine`, and
  `exists_bessenrodtOno_partition_witness`.

## Main declarations

- `Papers.arxiv_2108_00191.card_partition_zero_to_ten`: exact values of `p(n)` for `0 ≤ n ≤ 10`.
- `Papers.arxiv_2108_00191.card_succ_lt_two_mul`: strict bound `p(b + 1) < 2 * p(b)` for `2 ≤ b`.
- `Papers.arxiv_2108_00191.partitionLeftSum`, `Papers.arxiv_2108_00191.partitionLeftSum_def`,
  `Papers.arxiv_2108_00191.partitionLeftSum_zero_right`: left recurrence sum `L(a, b)`.
- `Papers.arxiv_2108_00191.partitionRightTerm`,
  `Papers.arxiv_2108_00191.partitionRightTerm_def`,
  `Papers.arxiv_2108_00191.partitionRightTerm_zero_right`: summand `f_k(a, b)` of the right
  recurrence sum.
- `Papers.arxiv_2108_00191.partitionRightSum`, `Papers.arxiv_2108_00191.partitionRightSum_def`,
  `Papers.arxiv_2108_00191.partitionRightSum_zero_left`: right recurrence sum `R(a, b)`.
- `Papers.arxiv_2108_00191.card_mul_sub_card_add_eq`: decomposition
  `p(a) p(b) - p(a + b) = L + R`.
- `Papers.arxiv_2108_00191.neg_mul_card_mul_one_add_log_lt_partitionLeftSum`: strict bound
  `-b p(b) (1 + log(a + b)) < L(a, b)` for `1 ≤ a` and `1 ≤ b`.
- `Papers.arxiv_2108_00191.forty_eight_mul_sq_mul_one_add_log_lt_sum_choose`: quartic binomial
  bound dominating `48 a^2 (1 + log(2 a))` for `1093 ≤ a`.
- `Papers.arxiv_2108_00191.card_add_lt_mul`: the Bessenrodt--Ono inequality `p(a + b) < p(a) p(b)`
  for `2 ≤ a`, `2 ≤ b`, and `10 ≤ a + b`.
- `Papers.arxiv_2108_00191.card_mul_eq_card_add_two_seven`,
  `Papers.arxiv_2108_00191.card_mul_lt_card_add_one_nine`,
  `Papers.arxiv_2108_00191.exists_bessenrodtOno_partition_witness`: boundary sharpness and
  non-vacuity witnesses.

## Source correspondence

Source file: `main.tex` (`arXiv:2108.00191v1`):
- ``: `Papers.arxiv_2108_00191.card_partition_zero_to_ten`.
- Section 1, Bessenrodt--Ono inequality (`p(a) p(b) > p(a + b)`):
  `Papers.arxiv_2108_00191.card_add_lt_mul`,
  `Papers.arxiv_2108_00191.card_mul_eq_card_add_two_seven`,
  `Papers.arxiv_2108_00191.card_mul_lt_card_add_one_nine`,
  `Papers.arxiv_2108_00191.exists_bessenrodtOno_partition_witness`.
- ``, ``, ``, ``, ``:
  `Papers.arxiv_2108_00191.partitionLeftSum`, `Papers.arxiv_2108_00191.partitionRightTerm`,
  `Papers.arxiv_2108_00191.partitionRightSum`,
  `Papers.arxiv_2108_00191.card_mul_sub_card_add_eq`,
  `Papers.arxiv_2108_00191.neg_mul_card_mul_one_add_log_lt_partitionLeftSum`.
- `` (`p(b + 1) < 2 p(b)`): `Papers.arxiv_2108_00191.card_succ_lt_two_mul`.
- ``: `Papers.arxiv_2108_00191.forty_eight_mul_sq_mul_one_add_log_lt_sum_choose`.

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2108_00191

open Nat.Partition

/-! ### Section 1: Initial Partition Values (`0 ≤ n ≤ 10`) -/

private lemma card_partition_eq_compute (n : ℕ) :
    Fintype.card n.Partition = Combinatorics.weightedPartitionCompute (fun _ ↦ 1) n := by
  rw [Combinatorics.weightedPartitionCompute_eq, Combinatorics.weightedPartitionCount_const_one]

/-- Exact values of the ordinary integer partition numbers `p(n) = Fintype.card n.Partition`
for `0 ≤ n ≤ 10`: `1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42`. -/
theorem card_partition_zero_to_ten :
    Fintype.card (Nat.Partition 0) = 1 ∧
      Fintype.card (Nat.Partition 1) = 1 ∧
      Fintype.card (Nat.Partition 2) = 2 ∧
      Fintype.card (Nat.Partition 3) = 3 ∧
      Fintype.card (Nat.Partition 4) = 5 ∧
      Fintype.card (Nat.Partition 5) = 7 ∧
      Fintype.card (Nat.Partition 6) = 11 ∧
      Fintype.card (Nat.Partition 7) = 15 ∧
      Fintype.card (Nat.Partition 8) = 22 ∧
      Fintype.card (Nat.Partition 9) = 30 ∧
      Fintype.card (Nat.Partition 10) = 42 := by
  simp only [card_partition_eq_compute]
  decide

/-! ### Section 2: Combinatorial Double-Growth Bound `p(b + 1) < 2 * p(b)` -/

private lemma min_part_two_le {n : ℕ} (p : (n + 1).Partition) (hno1 : 1 ∉ p.parts)
    (hne : p.parts.toFinset.Nonempty) :
    2 ≤ p.parts.toFinset.min' hne := by
  have hmem : p.parts.toFinset.min' hne ∈ p.parts :=
    Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)
  have hpos := p.parts_pos hmem
  have hne1 : p.parts.toFinset.min' hne ≠ 1 := fun hEq ↦ by
    rw [hEq] at hmem
    exact hno1 hmem
  omega

private lemma parts_toFinset_nonempty_succ {n : ℕ} (p : (n + 1).Partition) :
    p.parts.toFinset.Nonempty := by
  have hne0 : p.parts ≠ 0 := fun h0 ↦ by
    have hsum := p.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne0
  exact ⟨x, Multiset.mem_toFinset.mpr hx⟩

/-- Strict combinatorial double-growth bound on partition numbers: for every integer `b ≥ 2`,
`p(b + 1) < 2 * p(b)`. -/
theorem card_succ_lt_two_mul {b : ℕ} (hb : 2 ≤ b) :
    Fintype.card (b + 1).Partition < 2 * Fintype.card b.Partition := by
  classical
  rcases eq_or_lt_of_le hb with rfl | hb3
  · rw [card_partition_eq_compute, card_partition_eq_compute]
    decide
  · have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (b + 1).Partition)) (fun p ↦ 1 ∈ p.parts)
    rw [Finset.card_univ] at hsplit
    let f₁ : {p : (b + 1).Partition // 1 ∈ p.parts} → b.Partition := fun ⟨p, hp⟩ ↦
      { parts := p.parts.erase 1
        parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx)
        parts_sum := by
          have hsum := p.parts_sum
          rw [← Multiset.cons_erase hp, Multiset.sum_cons] at hsum
          omega }
    have hf₁ : Function.Injective f₁ := by
      rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hEq
      have hparts : p₁.parts.erase 1 = p₂.parts.erase 1 := congrArg Nat.Partition.parts hEq
      apply Subtype.ext
      apply Nat.Partition.ext
      rw [← Multiset.cons_erase hp₁, ← Multiset.cons_erase hp₂, hparts]
    have hcard₁ :
        (Finset.univ.filter (fun p : (b + 1).Partition ↦ 1 ∈ p.parts)).card ≤
          Fintype.card b.Partition := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_le_of_injective f₁ hf₁
    let mOf : {p : (b + 1).Partition // 1 ∉ p.parts} → ℕ :=
      fun ⟨p, _⟩ ↦ p.parts.toFinset.min' (parts_toFinset_nonempty_succ p)
    let f₂ : {p : (b + 1).Partition // 1 ∉ p.parts} → b.Partition := fun u ↦
      { parts := (mOf u - 1) ::ₘ u.1.parts.erase (mOf u)
        parts_pos := fun {x} hx ↦ by
          rcases Multiset.mem_cons.mp hx with rfl | hmem
          · have hm2 : 2 ≤ mOf u := min_part_two_le u.1 u.2 (parts_toFinset_nonempty_succ u.1)
            omega
          · exact u.1.parts_pos (Multiset.mem_of_mem_erase hmem)
        parts_sum := by
          have hm_mem : mOf u ∈ u.1.parts :=
            Multiset.mem_toFinset.mp (Finset.min'_mem _ (parts_toFinset_nonempty_succ u.1))
          have hm2 : 2 ≤ mOf u := min_part_two_le u.1 u.2 (parts_toFinset_nonempty_succ u.1)
          have hsum := u.1.parts_sum
          rw [← Multiset.cons_erase hm_mem, Multiset.sum_cons] at hsum
          rw [Multiset.sum_cons]
          omega }
    have hf₂ : Function.Injective f₂ := by
      intro u₁ u₂ hEq
      have hparts : (mOf u₁ - 1) ::ₘ u₁.1.parts.erase (mOf u₁) =
          (mOf u₂ - 1) ::ₘ u₂.1.parts.erase (mOf u₂) := congrArg Nat.Partition.parts hEq
      have hm₁_2 : 2 ≤ mOf u₁ := min_part_two_le u₁.1 u₁.2 (parts_toFinset_nonempty_succ u₁.1)
      have hm₂_2 : 2 ≤ mOf u₂ := min_part_two_le u₂.1 u₂.2 (parts_toFinset_nonempty_succ u₂.1)
      have hle₁ : mOf u₂ ≤ mOf u₁ := by
        have hmem : mOf u₁ - 1 ∈ (mOf u₂ - 1) ::ₘ u₂.1.parts.erase (mOf u₂) := by
          rw [← hparts]; exact Multiset.mem_cons_self _ _
        rcases Multiset.mem_cons.mp hmem with hEqM | hmemEr
        · omega
        · have hmin := Finset.min'_le u₂.1.parts.toFinset (mOf u₁ - 1)
            (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hmemEr))
          change mOf u₂ ≤ mOf u₁ - 1 at hmin
          omega
      have hle₂ : mOf u₁ ≤ mOf u₂ := by
        have hmem : mOf u₂ - 1 ∈ (mOf u₁ - 1) ::ₘ u₁.1.parts.erase (mOf u₁) := by
          rw [hparts]; exact Multiset.mem_cons_self _ _
        rcases Multiset.mem_cons.mp hmem with hEqM | hmemEr
        · omega
        · have hmin := Finset.min'_le u₁.1.parts.toFinset (mOf u₂ - 1)
            (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hmemEr))
          change mOf u₁ ≤ mOf u₂ - 1 at hmin
          omega
      have hmEq : mOf u₁ = mOf u₂ := le_antisymm hle₂ hle₁
      rw [hmEq] at hparts
      have herase := (Multiset.cons_inj_right _).mp hparts
      have hm₁_mem : mOf u₂ ∈ u₁.1.parts := by
        rw [← hmEq]
        exact Multiset.mem_toFinset.mp (Finset.min'_mem _ (parts_toFinset_nonempty_succ u₁.1))
      have hm₂_mem : mOf u₂ ∈ u₂.1.parts :=
        Multiset.mem_toFinset.mp (Finset.min'_mem _ (parts_toFinset_nonempty_succ u₂.1))
      apply Subtype.ext
      apply Nat.Partition.ext
      rw [← Multiset.cons_erase hm₁_mem, ← Multiset.cons_erase hm₂_mem, herase]
    let ones : b.Partition :=
      { parts := Multiset.replicate b 1
        parts_pos := fun hx ↦ by
          rw [Multiset.mem_replicate] at hx
          omega
        parts_sum := by simp }
    have hnotMem : ones ∉ Set.range f₂ := by
      rintro ⟨u, hu⟩
      have hcnt : Multiset.count 1 (f₂ u).parts = Multiset.count 1 ones.parts :=
        congrArg (Multiset.count 1 ∘ Nat.Partition.parts) hu
      have hcnt_ones : Multiset.count 1 ones.parts = b := Multiset.count_replicate_self 1 b
      have hno1_er : 1 ∉ u.1.parts.erase (mOf u) :=
        fun h ↦ u.2 (Multiset.mem_of_mem_erase h)
      have hcnt_f₂ : Multiset.count 1 (f₂ u).parts ≤ 1 := by
        change Multiset.count 1 ((mOf u - 1) ::ₘ u.1.parts.erase (mOf u)) ≤ 1
        rw [Multiset.count_cons, Multiset.count_eq_zero.mpr hno1_er]
        split_ifs <;> omega
      omega
    have hcard₂ :
        (Finset.univ.filter (fun p : (b + 1).Partition ↦ 1 ∉ p.parts)).card <
          Fintype.card b.Partition := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_lt_of_injective_of_notMem f₂ hf₂ hnotMem
    omega

/-! ### Section 3: Euler-Recurrence `L + R` Decomposition and Left-Sum Estimate -/

/-- Left recurrence sum `L(a, b) = -∑_{k = 1}^b (σ_1(k + a) / (a + b)) * p(b - k)` in the
Heim--Neuhauser decomposition of `p(a) p(b) - p(a + b)`. -/
noncomputable def partitionLeftSum (a b : ℕ) : ℝ :=
  -∑ k ∈ Finset.Icc 1 b,
    (ArithmeticFunction.sigma 1 (k + a) : ℝ) / ((a + b : ℕ) : ℝ) *
      (Fintype.card (b - k).Partition : ℝ)

/-- Definitional unfolding of `partitionLeftSum`. -/
theorem partitionLeftSum_def (a b : ℕ) :
    partitionLeftSum a b =
      -∑ k ∈ Finset.Icc 1 b,
        (ArithmeticFunction.sigma 1 (k + a) : ℝ) / ((a + b : ℕ) : ℝ) *
          (Fintype.card (b - k).Partition : ℝ) := by rfl

/-- At `b = 0`, the left recurrence sum `partitionLeftSum a 0` vanishes. -/
@[simp, grind =]
theorem partitionLeftSum_zero_right (a : ℕ) : partitionLeftSum a 0 = 0 := by
  simp [partitionLeftSum_def]

/-- Individual summand
`f_k(a, b) = (σ_1(k) / a) * p(a - k) * p(b) - (σ_1(k) / (a + b)) * p(a + b - k)` of the right
recurrence sum in the Heim--Neuhauser decomposition. -/
noncomputable def partitionRightTerm (a b k : ℕ) : ℝ :=
  (ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ) *
      (Fintype.card (a - k).Partition : ℝ) * (Fintype.card b.Partition : ℝ) -
    (ArithmeticFunction.sigma 1 k : ℝ) / ((a + b : ℕ) : ℝ) *
      (Fintype.card (a + b - k).Partition : ℝ)

/-- Definitional unfolding of `partitionRightTerm`. -/
theorem partitionRightTerm_def (a b k : ℕ) :
    partitionRightTerm a b k =
      (ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ) *
          (Fintype.card (a - k).Partition : ℝ) * (Fintype.card b.Partition : ℝ) -
        (ArithmeticFunction.sigma 1 k : ℝ) / ((a + b : ℕ) : ℝ) *
          (Fintype.card (a + b - k).Partition : ℝ) := by rfl

/-- At `k = 0`, the right recurrence summand `partitionRightTerm a b 0` vanishes. -/
@[simp, grind =]
theorem partitionRightTerm_zero_right (a b : ℕ) : partitionRightTerm a b 0 = 0 := by
  simp [partitionRightTerm_def]

/-- Right recurrence sum `R(a, b) = ∑_{k = 1}^a f_k(a, b)` in the Heim--Neuhauser decomposition
of `p(a) p(b) - p(a + b)`. -/
noncomputable def partitionRightSum (a b : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 a, partitionRightTerm a b k

/-- Definitional unfolding of `partitionRightSum`. -/
theorem partitionRightSum_def (a b : ℕ) :
    partitionRightSum a b = ∑ k ∈ Finset.Icc 1 a, partitionRightTerm a b k := by rfl

/-- At `a = 0`, the right recurrence sum `partitionRightSum 0 b` vanishes. -/
@[simp, grind =]
theorem partitionRightSum_zero_left (b : ℕ) : partitionRightSum 0 b = 0 := by
  simp [partitionRightSum_def]

/-- Exact Euler-recurrence decomposition `p(a) p(b) - p(a + b) = L(a, b) + R(a, b)` for positive
integers `1 ≤ a` and `1 ≤ b`. -/
theorem card_mul_sub_card_add_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Fintype.card a.Partition : ℝ) * (Fintype.card b.Partition : ℝ) -
        (Fintype.card (a + b).Partition : ℝ) =
      partitionLeftSum a b + partitionRightSum a b := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left ha b)
  have hrec_a : (a : ℝ) * (Fintype.card a.Partition : ℝ) =
      ∑ k ∈ Finset.Icc 1 a,
        (ArithmeticFunction.sigma 1 k : ℝ) * (Fintype.card (a - k).Partition : ℝ) := by
    exact_mod_cast mul_card_eq_sum_Icc_sigma a
  have hrec_ab : ((a + b : ℕ) : ℝ) * (Fintype.card (a + b).Partition : ℝ) =
      ∑ k ∈ Finset.Icc 1 (a + b),
        (ArithmeticFunction.sigma 1 k : ℝ) * (Fintype.card (a + b - k).Partition : ℝ) := by
    exact_mod_cast mul_card_eq_sum_Icc_sigma (a + b)
  have hpa : (Fintype.card a.Partition : ℝ) * (Fintype.card b.Partition : ℝ) =
      ∑ k ∈ Finset.Icc 1 a,
        (ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ) *
          (Fintype.card (a - k).Partition : ℝ) * (Fintype.card b.Partition : ℝ) := by
    have hdiv : (Fintype.card a.Partition : ℝ) =
        (∑ k ∈ Finset.Icc 1 a,
          (ArithmeticFunction.sigma 1 k : ℝ) * (Fintype.card (a - k).Partition : ℝ)) / (a : ℝ) := by
      rw [← hrec_a, mul_div_cancel_left₀ _ ha_pos.ne']
    rw [hdiv, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsplit : Finset.Icc 1 (a + b) = Finset.Icc 1 a ∪ Finset.Icc (a + 1) (a + b) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) (a + b)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hshift :
      (∑ k ∈ Finset.Icc (a + 1) (a + b),
        (ArithmeticFunction.sigma 1 k : ℝ) / ((a + b : ℕ) : ℝ) *
          (Fintype.card (a + b - k).Partition : ℝ)) =
      ∑ k ∈ Finset.Icc 1 b,
        (ArithmeticFunction.sigma 1 (k + a) : ℝ) / ((a + b : ℕ) : ℝ) *
          (Fintype.card (b - k).Partition : ℝ) := by
    refine (Finset.sum_bij (fun k _ ↦ k + a) ?_ ?_ ?_ ?_).symm
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ _ k₂ _ hEq
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨k - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk_ge : 1 ≤ b := hb
      have hsub : a + b - (k + a) = b - k := by omega
      rw [hsub]
  have hpab : (Fintype.card (a + b).Partition : ℝ) =
      (∑ k ∈ Finset.Icc 1 a,
        (ArithmeticFunction.sigma 1 k : ℝ) / ((a + b : ℕ) : ℝ) *
          (Fintype.card (a + b - k).Partition : ℝ)) +
      (∑ k ∈ Finset.Icc 1 b,
        (ArithmeticFunction.sigma 1 (k + a) : ℝ) / ((a + b : ℕ) : ℝ) *
          (Fintype.card (b - k).Partition : ℝ)) := by
    have hdiv : (Fintype.card (a + b).Partition : ℝ) =
        (∑ k ∈ Finset.Icc 1 (a + b),
          (ArithmeticFunction.sigma 1 k : ℝ) *
            (Fintype.card (a + b - k).Partition : ℝ)) / ((a + b : ℕ) : ℝ) := by
      rw [← hrec_ab, mul_div_cancel_left₀ _ hab_pos.ne']
    rw [hdiv, Finset.sum_div,
      show (fun k ↦ (ArithmeticFunction.sigma 1 k : ℝ) *
          (Fintype.card (a + b - k).Partition : ℝ) / ((a + b : ℕ) : ℝ)) =
        (fun k ↦ (ArithmeticFunction.sigma 1 k : ℝ) / ((a + b : ℕ) : ℝ) *
          (Fintype.card (a + b - k).Partition : ℝ)) by ext k; ring,
      hsplit, Finset.sum_union hdisj, hshift]
  rw [hpa, hpab, partitionLeftSum_def, partitionRightSum_def]
  simp only [partitionRightTerm_def, Finset.sum_sub_distrib]
  ring

private lemma card_partition_pos (n : ℕ) : 0 < Fintype.card n.Partition := by
  have h0 : Fintype.card (Nat.Partition 0) = 1 := card_partition_zero_to_ten.1
  have hle : Fintype.card (Nat.Partition 0) ≤ Fintype.card n.Partition :=
    monotone_card (Nat.zero_le n)
  omega

/-- Strict logarithmic lower bound on the left recurrence sum: for `1 ≤ a` and `1 ≤ b`,
`-b * p(b) * (1 + log(a + b)) < partitionLeftSum a b`. -/
theorem neg_mul_card_mul_one_add_log_lt_partitionLeftSum {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    -(b : ℝ) * (Fintype.card b.Partition : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) <
      partitionLeftSum a b := by
  rw [partitionLeftSum_def]
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by
    have : 0 < a + b := by omega
    positivity
  have hlog_ab_nonneg : 0 ≤ Real.log ((a + b : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + b))
  have hne : (Finset.Icc 1 b).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hb⟩⟩
  have hsum_lt :
      (∑ k ∈ Finset.Icc 1 b,
        (ArithmeticFunction.sigma 1 (k + a) : ℝ) / ((a + b : ℕ) : ℝ) *
          (Fintype.card (b - k).Partition : ℝ)) <
      ∑ _k ∈ Finset.Icc 1 b,
        (Fintype.card b.Partition : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hka_gt : 1 < k + a := by omega
    have hsig := ArithmeticFunction.sigma_one_lt_mul_one_add_log hka_gt
    have hka_le : ((k + a : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + a ≤ a + b)
    have hka_pos : (0 : ℝ) < ((k + a : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log ((k + a : ℕ) : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) :=
      Real.log_le_log hka_pos hka_le
    have hlog_ka_nonneg : 0 ≤ Real.log ((k + a : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + a))
    have hmul_le :
        ((k + a : ℕ) : ℝ) * (1 + Real.log ((k + a : ℕ) : ℝ)) ≤
          ((a + b : ℕ) : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) :=
      mul_le_mul hka_le (by linarith) (by linarith) (by positivity)
    have hdiv_lt :
        (ArithmeticFunction.sigma 1 (k + a) : ℝ) / ((a + b : ℕ) : ℝ) <
          1 + Real.log ((a + b : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hab_pos]
      linarith
    have hp_pos : (0 : ℝ) < (Fintype.card (b - k).Partition : ℝ) :=
      Nat.cast_pos.mpr (card_partition_pos (b - k))
    have hp_le : (Fintype.card (b - k).Partition : ℝ) ≤ (Fintype.card b.Partition : ℝ) :=
      Nat.cast_le.mpr (monotone_card (Nat.sub_le b k))
    calc
      (ArithmeticFunction.sigma 1 (k + a) : ℝ) / ((a + b : ℕ) : ℝ) *
          (Fintype.card (b - k).Partition : ℝ)
        < (1 + Real.log ((a + b : ℕ) : ℝ)) * (Fintype.card (b - k).Partition : ℝ) :=
          mul_lt_mul_of_pos_right hdiv_lt hp_pos
      _ ≤ (1 + Real.log ((a + b : ℕ) : ℝ)) * (Fintype.card b.Partition : ℝ) :=
          mul_le_mul_of_nonneg_left hp_le (by linarith)
      _ = (Fintype.card b.Partition : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) := mul_comm _ _
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum_lt
  linarith

/-! ### Section 4: Quartic Binomial Dominance for `a ≥ 1093` -/

private lemma two_thousand_one_hundred_eighty_six_lt_exp :
    (2186 : ℝ) < Real.exp (76899 / 10000) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 76899 / 160000) 7
  have hpow :
      (∑ i ∈ Finset.range 7, ((76899 : ℝ) / 160000) ^ i / (i ! : ℝ)) ^ 16 ≤
        (Real.exp (76899 / 160000)) ^ 16 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ by positivity) hsum 16
  have hexp : (Real.exp (76899 / 160000)) ^ 16 = Real.exp (76899 / 10000) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hnum : (2186 : ℝ) < (∑ i ∈ Finset.range 7, ((76899 : ℝ) / 160000) ^ i / (i ! : ℝ)) ^ 16 := by
    norm_num [Finset.sum_range_succ]
  linarith

private lemma one_add_log_two_thousand_one_hundred_eighty_six_lt :
    1 + Real.log 2186 < 86899 / 10000 := by
  have hlog : Real.log 2186 < 76899 / 10000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact two_thousand_one_hundred_eighty_six_lt_exp
  linarith

private lemma descFactorial_eq_prod_four {m : ℕ} (hm : 3 ≤ m) :
    ((m.choose 0 : ℝ) = 1) ∧
      ((m.choose 1 : ℝ) = (m : ℝ)) ∧
      ((m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2) ∧
      ((m.choose 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6) ∧
      ((m.choose 4 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) / 24) := by
  have hd2 : (2 ! : ℝ) * (m.choose 2 : ℝ) = (m.descFactorial 2 : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m 2).symm
  have hd3 : (3 ! : ℝ) * (m.choose 3 : ℝ) = (m.descFactorial 3 : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m 3).symm
  have hd4 : (4 ! : ℝ) * (m.choose 4 : ℝ) = (m.descFactorial 4 : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m 4).symm
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.cast_mul] at hd2 hd3 hd4
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hd2 hd3 hd4
  rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat] at hd3 hd4
  rw [Nat.cast_sub hm, Nat.cast_ofNat] at hd4
  norm_num [Nat.factorial] at hd2 hd3 hd4
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩ <;> linarith

/-- Quartic binomial lower bound dominating the logarithmic growth bound: for all `a ≥ 1093`,
`48 * a^2 * (1 + log(2 * a)) < ∑ l ∈ Icc 1 5, ((a - 2).choose (l - 1)) / l!`. -/
theorem forty_eight_mul_sq_mul_one_add_log_lt_sum_choose {a : ℕ} (ha : 1093 ≤ a) :
    48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
      ∑ l ∈ Finset.Icc 1 5, ((a - 2).choose (l - 1) : ℝ) / (l ! : ℝ) := by
  have ha_real : (1093 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  set t : ℝ := (a : ℝ) - 1093
  have ht : 0 ≤ t := by linarith
  have ha_eq : (a : ℝ) = t + 1093 := by ring
  have hlog_bound : 1 + Real.log (2 * (a : ℝ)) < 86899 / 10000 + t / 1093 := by
    have hsplit : 2 * (a : ℝ) = 2186 * ((a : ℝ) / 1093) := by ring
    have hquot_pos : 0 < (a : ℝ) / 1093 := by positivity
    have hlog_q : Real.log ((a : ℝ) / 1093) ≤ (a : ℝ) / 1093 - 1 :=
      Real.log_le_sub_one_of_pos hquot_pos
    rw [hsplit, Real.log_mul (by norm_num) hquot_pos.ne']
    have h2186 := one_add_log_two_thousand_one_hundred_eighty_six_lt
    have ht_div : (a : ℝ) / 1093 - 1 = t / 1093 := by rw [ha_eq]; ring
    linarith
  have hm : 3 ≤ a - 2 := by omega
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := descFactorial_eq_prod_four hm
  have hm_cast : ((a - 2 : ℕ) : ℝ) = t + 1091 := by
    rw [Nat.cast_sub (by omega : 2 ≤ a), ha_eq]
    norm_num
    ring
  have hsum_eq :
      (∑ l ∈ Finset.Icc 1 5, ((a - 2).choose (l - 1) : ℝ) / (l ! : ℝ)) =
        1 + (t + 1091) / 2 + (t + 1091) * (t + 1090) / 12 +
          (t + 1091) * (t + 1090) * (t + 1089) / 144 +
          (t + 1091) * (t + 1090) * (t + 1089) * (t + 1088) / 2880 := by
    have hIcc : Finset.Icc 1 5 = insert 1 (insert 2 (insert 3 (insert 4 {5}))) := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.sub_self, Nat.reduceSub]
    rw [hc0, hc1, hc2, hc3, hc4, hm_cast]
    norm_num [Nat.factorial]
    ring
  have hdiff :
      (1 + (t + 1091) / 2 + (t + 1091) * (t + 1090) / 12 +
          (t + 1091) * (t + 1090) * (t + 1089) / 144 +
          (t + 1091) * (t + 1090) * (t + 1089) * (t + 1088) / 2880) -
        48 * (t + 1093) ^ 2 * (86899 / 10000 + t / 1093) =
      291067153 / 15000 + 154229746229 / 180000 * t + 713740903 / 360000 * t ^ 2 +
        2323457 / 1573920 * t ^ 3 + 1 / 2880 * t ^ 4 := by
    ring
  have hpos_poly :
      0 < 291067153 / 15000 + 154229746229 / 180000 * t + 713740903 / 360000 * t ^ 2 +
        2323457 / 1573920 * t ^ 3 + 1 / 2880 * t ^ 4 := by
    positivity
  have hsq_pos : 0 < 48 * (a : ℝ) ^ 2 := by positivity
  have hstep1 :
      48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
        48 * (t + 1093) ^ 2 * (86899 / 10000 + t / 1093) := by
    have hmul := mul_lt_mul_of_pos_left hlog_bound hsq_pos
    rwa [← ha_eq]
  rw [hsum_eq]
  linarith

/-! ### Section 5: Certificate Verification for `n < 128` and Inductive Proof of Bessenrodt--Ono -/

private inductive PTree (α : Type) : Type
  | leaf (v : α)
  | node (l r : PTree α)

private def PTree.getAux {α : Type} : PTree α → ℕ → ℕ → α
  | .leaf v, _, _ => v
  | .node l r, half, i =>
    if Nat.ble half i then r.getAux (half / 2) (i - half)
    else l.getAux (half / 2) i

private def PTree.get128 {α : Type} (t : PTree α) (i : ℕ) : α :=
  t.getAux 64 i

private def n4 (a b c d : ℕ) : PTree ℕ :=
  .node (.node (.leaf a) (.leaf b)) (.node (.leaf c) (.leaf d))

private def n16 (t0 t1 t2 t3 : PTree ℕ) : PTree ℕ :=
  .node (.node t0 t1) (.node t2 t3)

private def sigmaCert : PTree ℕ :=
  .node
    (.node
      (.node
        (n16 (n4 0 1 3 4) (n4 7 6 12 8)
          (n4 15 13 18 12) (n4 28 14 24 24))
        (n16 (n4 31 18 39 20) (n4 42 32 36 24)
          (n4 60 31 42 40) (n4 56 30 72 32)))
      (.node
        (n16 (n4 63 48 54 48) (n4 91 38 60 56)
          (n4 90 42 96 44) (n4 84 78 72 48))
        (n16 (n4 124 57 93 72) (n4 98 54 120 72)
          (n4 120 80 90 60) (n4 168 62 96 104))))
    (.node
      (.node
        (n16 (n4 127 84 144 68) (n4 126 96 144 72)
          (n4 195 74 114 124) (n4 140 96 168 80))
        (n16 (n4 186 121 126 84) (n4 224 108 132 120)
          (n4 180 90 234 112) (n4 168 128 144 120)))
      (.node
        (n16 (n4 252 98 171 156) (n4 217 102 216 104)
          (n4 210 192 162 108) (n4 280 110 216 152))
        (n16 (n4 248 114 240 144) (n4 210 182 180 144)
          (n4 360 133 186 168) (n4 224 156 312 128))))

private def partCert : PTree ℕ :=
  .node
    (.node
      (.node
        (n16 (n4 1 1 2 3) (n4 5 7 11 15)
          (n4 22 30 42 56) (n4 77 101 135 176))
        (n16 (n4 231 297 385 490) (n4 627 792 1002 1255)
          (n4 1575 1958 2436 3010) (n4 3718 4565 5604 6842)))
      (.node
        (n16 (n4 8349 10143 12310 14883)
          (n4 17977 21637 26015 31185)
          (n4 37338 44583 53174 63261)
          (n4 75175 89134 105558 124754))
        (n16 (n4 147273 173525 204226 239943)
          (n4 281589 329931 386155 451276)
          (n4 526823 614154 715220 831820)
          (n4 966467 1121505 1300156 1505499))))
    (.node
      (.node
        (n16 (n4 1741630 2012558 2323520 2679689)
          (n4 3087735 3554345 4087968 4697205)
          (n4 5392783 6185689 7089500 8118264)
          (n4 9289091 10619863 12132164 13848650))
        (n16 (n4 15796476 18004327 20506255 23338469)
          (n4 26543660 30167357 34262962 38887673)
          (n4 44108109 49995925 56634173 64112359)
          (n4 72533807 82010177 92669720 104651419)))
      (.node
        (n16 (n4 118114304 133230930 150198136 169229875)
          (n4 190569292 214481126 241265379 271248950)
          (n4 304801365 342325709 384276336 431149389)
          (n4 483502844 541946240 607163746 679903203))
        (n16 (n4 761002156 851376628 952050665 1064144451)
          (n4 1188908248 1327710076 1482074143 1653668665)
          (n4 1844349560 2056148051 2291320912 2552338241)
          (n4 2841940500 3163127352 3519222692 3913864295))))

private def sumPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, base => f base
  | k + 1, base => sumPow2 f k base + sumPow2 f k (base + 2 ^ k)

private def allPow2 (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, base => p base
  | k + 1, base => allPow2 p k base && allPow2 p k (base + 2 ^ k)

private lemma sumPow2_eq_sum_Ico (f : ℕ → ℕ) :
    ∀ k base, sumPow2 f k base = ∑ i ∈ Finset.Ico base (base + 2 ^ k), f i
  | 0, base => by simp [sumPow2]
  | k + 1, base => by
    rw [sumPow2, sumPow2_eq_sum_Ico f k base, sumPow2_eq_sum_Ico f k (base + 2 ^ k)]
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hsplit : base + 2 ^ (k + 1) = base + 2 ^ k + 2 ^ k := by ring
    rw [hsplit, Finset.sum_Ico_consecutive f (by omega) (by omega)]

private lemma allPow2_eq_true_iff (p : ℕ → Bool) :
    ∀ k base, allPow2 p k base = true ↔ ∀ i, base ≤ i → i < base + 2 ^ k → p i = true
  | 0, base => by
    simp only [allPow2, pow_zero]
    constructor
    · intro h i h1 h2
      obtain rfl : i = base := by omega
      exact h
    · intro h
      exact h base le_rfl (by omega)
  | k + 1, base => by
    simp only [allPow2, Bool.and_eq_true, allPow2_eq_true_iff p k]
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    constructor
    · rintro ⟨h1, h2⟩ i hlo hhi
      by_cases hmid : i < base + 2 ^ k
      · exact h1 i hlo hmid
      · exact h2 i (by omega) (by omega)
    · intro h
      exact ⟨fun i hlo hhi ↦ h i hlo (by omega), fun i hlo hhi ↦ h i (by omega) (by omega)⟩

private def divTerm (n d : ℕ) : ℕ :=
  if Nat.ble 1 d && Nat.ble d n && Nat.beq (n % d) 0 then d else 0

private def checkSigmaOne (n : ℕ) : Bool :=
  if Nat.beq n 0 then Nat.beq (sigmaCert.get128 0) 0
  else Nat.beq (sigmaCert.get128 n) (sumPow2 (divTerm n) 7 0)

private lemma checkSigmaAll : allPow2 checkSigmaOne 7 0 = true := rfl

private lemma sigmaCert_spec {n : ℕ} (hn : n < 128) :
    sigmaCert.get128 n = ArithmeticFunction.sigma 1 n := by
  have hok := (allPow2_eq_true_iff checkSigmaOne 7 0).mp checkSigmaAll n (Nat.zero_le n) hn
  rcases eq_zero_or_pos n with rfl | hpos
  · simp only [checkSigmaOne, Nat.beq_refl, ↓reduceIte, Nat.beq_eq] at hok
    simpa using hok
  · have hne0 : Nat.beq n 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hpos.ne')
    simp only [checkSigmaOne, hne0, Bool.false_eq_true, ↓reduceIte, Nat.beq_eq] at hok
    rw [hok, sumPow2_eq_sum_Ico, zero_add, ArithmeticFunction.sigma_apply]
    have hsub : n.divisors ⊆ Finset.Ico 0 (2 ^ 7) := fun d hd ↦ by
      have hd_le := Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors hd)
      exact Finset.mem_Ico.mpr ⟨Nat.zero_le d, by omega⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_pos := Nat.pos_of_mem_divisors hd
      have hd_dvd := Nat.dvd_of_mem_divisors hd
      have hd_le := Nat.le_of_dvd hpos hd_dvd
      have hb1 : Nat.ble 1 d = true := Nat.ble_eq.mpr hd_pos
      have hb2 : Nat.ble d n = true := Nat.ble_eq.mpr hd_le
      have hb3 : Nat.beq (n % d) 0 = true :=
        Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd_dvd)
      simp [divTerm, hb1, hb2, hb3]
    · intro d _ hd_not
      simp only [divTerm]
      split_ifs with hcond
      · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcond
        exfalso
        exact hd_not (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hcond.2, hpos.ne'⟩)
      · rfl

private def recTerm (n k : ℕ) : ℕ :=
  if Nat.ble 1 k && Nat.ble k n then
    sigmaCert.get128 k * partCert.get128 (n - k)
  else 0

private def checkPartOne (n : ℕ) : Bool :=
  if Nat.beq n 0 then Nat.beq (partCert.get128 0) 1
  else Nat.beq (n * partCert.get128 n) (sumPow2 (recTerm n) 7 0)

private lemma checkPartAll : allPow2 checkPartOne 7 0 = true := rfl

private lemma partCert_spec {n : ℕ} (hn : n < 128) :
    partCert.get128 n = Fintype.card n.Partition := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hok := (allPow2_eq_true_iff checkPartOne 7 0).mp checkPartAll n (Nat.zero_le n) hn
    rcases eq_zero_or_pos n with rfl | hpos
    · simp only [checkPartOne, Nat.beq_refl, ↓reduceIte, Nat.beq_eq] at hok
      rw [hok, card_partition_zero_to_ten.1]
    · have hne0 : Nat.beq n 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hpos.ne')
      simp only [checkPartOne, hne0, Bool.false_eq_true, ↓reduceIte, Nat.beq_eq] at hok
      have hsum : sumPow2 (recTerm n) 7 0 =
          ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 k * Fintype.card (n - k).Partition := by
        rw [sumPow2_eq_sum_Ico, zero_add]
        have hsub : Finset.Icc 1 n ⊆ Finset.Ico 0 (2 ^ 7) := fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          exact Finset.mem_Ico.mpr ⟨Nat.zero_le k, by omega⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hb1 : Nat.ble 1 k = true := Nat.ble_eq.mpr hk.1
          have hb2 : Nat.ble k n = true := Nat.ble_eq.mpr hk.2
          simp only [recTerm, hb1, hb2, Bool.and_self, ↓reduceIte]
          rw [sigmaCert_spec (by omega), ih (n - k) (by omega) (by omega)]
        · intro k _ hk_not
          simp only [recTerm]
          split_ifs with hcond
          · simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
            exfalso
            exact hk_not (Finset.mem_Icc.mpr hcond)
          · rfl
      rw [hsum, ← mul_card_eq_sum_Icc_sigma n] at hok
      exact Nat.eq_of_mul_eq_mul_left hpos hok

private def checkBOPair (a b : ℕ) : Bool :=
  if Nat.ble 2 b && Nat.ble b a && Nat.ble 10 (a + b) then
    Nat.ble (partCert.get128 (a + b) + 1) (partCert.get128 a * partCert.get128 b)
  else true

private lemma checkBOAll :
    allPow2 (fun a ↦ allPow2 (checkBOPair a) 6 0) 6 0 = true := rfl

private lemma card_add_lt_mul_of_lt_sixty_four {a b : ℕ} (ha : a < 64) (hb : 2 ≤ b)
    (hba : b ≤ a) (hab : 10 ≤ a + b) :
    Fintype.card (a + b).Partition < Fintype.card a.Partition * Fintype.card b.Partition := by
  have hrow := (allPow2_eq_true_iff (fun a ↦ allPow2 (checkBOPair a) 6 0) 6 0).mp checkBOAll
    a (Nat.zero_le a) ha
  have hcell := (allPow2_eq_true_iff (checkBOPair a) 6 0).mp hrow b (Nat.zero_le b) (by omega)
  have hb1 : Nat.ble 2 b = true := Nat.ble_eq.mpr hb
  have hb2 : Nat.ble b a = true := Nat.ble_eq.mpr hba
  have hb3 : Nat.ble 10 (a + b) = true := Nat.ble_eq.mpr hab
  simp only [checkBOPair, hb1, hb2, hb3, Bool.and_self, ↓reduceIte, Nat.ble_eq] at hcell
  rw [partCert_spec (by omega), partCert_spec (by omega), partCert_spec (by omega)] at hcell
  omega

private lemma nine_boundary_mul_ge_thirty {b : ℕ} (hb2 : 2 ≤ b) (hb7 : b ≤ 7) :
    Fintype.card (Nat.Partition 9) ≤ Fintype.card (9 - b).Partition * Fintype.card b.Partition := by
  obtain ⟨_, _, hp2, hp3, hp4, hp5, hp6, hp7, _, hp9, _⟩ := card_partition_zero_to_ten
  interval_cases b <;> simp_all

private lemma rightTerm_sub_one_gt {a b : ℕ} (ha : 12 ≤ a) (hb : 2 ≤ b) :
    -((1 / 2 : ℝ) * (b : ℝ) * (Fintype.card b.Partition : ℝ) *
        (1 + Real.log ((a + b : ℕ) : ℝ))) <
      partitionRightTerm a b (a - 1) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hab_gt_a : (a : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : a < a + b)
  have hlog_ab_nonneg : 0 ≤ Real.log ((a + b : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + b))
  rw [partitionRightTerm_def]
  have hsub1 : a - (a - 1) = 1 := by omega
  have hsub2 : a + b - (a - 1) = b + 1 := by omega
  rw [hsub1, hsub2, card_partition_zero_to_ten.2.1, Nat.cast_one]
  have hpb1 : (Fintype.card (b + 1).Partition : ℝ) < 2 * (Fintype.card b.Partition : ℝ) := by
    exact_mod_cast card_succ_lt_two_mul hb
  have hsig_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 (a - 1) : ℝ) :=
    Nat.cast_pos.mpr (ArithmeticFunction.sigma_one_pos (by omega))
  have hsig_lt := ArithmeticFunction.sigma_one_lt_mul_one_add_log (by omega : 1 < a - 1)
  have ha1_lt_a : ((a - 1 : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : a - 1 < a)
  have hlog_le : Real.log ((a - 1 : ℕ) : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) :=
    Real.log_le_log (by
      have : 0 < a - 1 := by omega
      positivity) (by exact_mod_cast (by omega : a - 1 ≤ a + b))
  have hlog_a1_nonneg : 0 ≤ Real.log ((a - 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a - 1))
  have hsig_div_lt :
      (ArithmeticFunction.sigma 1 (a - 1) : ℝ) / (a : ℝ) <
        1 + Real.log ((a + b : ℕ) : ℝ) := by
    rw [div_lt_iff₀ ha_pos]
    nlinarith
  have hpb_pos : (0 : ℝ) < (Fintype.card b.Partition : ℝ) :=
    Nat.cast_pos.mpr (card_partition_pos b)
  have hpb1_pos : (0 : ℝ) < (Fintype.card (b + 1).Partition : ℝ) :=
    Nat.cast_pos.mpr (card_partition_pos (b + 1))
  have hterm_gt :
      -((ArithmeticFunction.sigma 1 (a - 1) : ℝ) / (a : ℝ) * (Fintype.card b.Partition : ℝ)) <
        (ArithmeticFunction.sigma 1 (a - 1) : ℝ) / (a : ℝ) * 1 *
            (Fintype.card b.Partition : ℝ) -
          (ArithmeticFunction.sigma 1 (a - 1) : ℝ) / ((a + b : ℕ) : ℝ) *
            (Fintype.card (b + 1).Partition : ℝ) := by
    have hlt_a :
        (ArithmeticFunction.sigma 1 (a - 1) : ℝ) / ((a + b : ℕ) : ℝ) <
          (ArithmeticFunction.sigma 1 (a - 1) : ℝ) / (a : ℝ) :=
      div_lt_div_of_pos_left hsig_pos ha_pos hab_gt_a
    have h1 :
        (ArithmeticFunction.sigma 1 (a - 1) : ℝ) / ((a + b : ℕ) : ℝ) *
            (Fintype.card (b + 1).Partition : ℝ) <
          (ArithmeticFunction.sigma 1 (a - 1) : ℝ) / (a : ℝ) *
            (2 * (Fintype.card b.Partition : ℝ)) :=
      calc
        (ArithmeticFunction.sigma 1 (a - 1) : ℝ) / ((a + b : ℕ) : ℝ) *
            (Fintype.card (b + 1).Partition : ℝ)
          < (ArithmeticFunction.sigma 1 (a - 1) : ℝ) / (a : ℝ) *
              (Fintype.card (b + 1).Partition : ℝ) :=
            mul_lt_mul_of_pos_right hlt_a hpb1_pos
        _ < (ArithmeticFunction.sigma 1 (a - 1) : ℝ) / (a : ℝ) *
              (2 * (Fintype.card b.Partition : ℝ)) :=
            mul_lt_mul_of_pos_left hpb1 (by positivity)
    linarith
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hstep1 :
      (ArithmeticFunction.sigma 1 (a - 1) : ℝ) / (a : ℝ) * (Fintype.card b.Partition : ℝ) <
        (1 + Real.log ((a + b : ℕ) : ℝ)) * (Fintype.card b.Partition : ℝ) :=
    mul_lt_mul_of_pos_right hsig_div_lt hpb_pos
  have hstep2 :
      (1 + Real.log ((a + b : ℕ) : ℝ)) * (Fintype.card b.Partition : ℝ) ≤
        (1 / 2 : ℝ) * (b : ℝ) * (Fintype.card b.Partition : ℝ) *
          (1 + Real.log ((a + b : ℕ) : ℝ)) := by
    have hprod_nonneg :
        0 ≤ (Fintype.card b.Partition : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) := by positivity
    nlinarith
  linarith

private lemma rightSum_tail_ge {a b : ℕ} (ha : 12 ≤ a) (hb : 2 ≤ b) :
    -((45 / 2 : ℝ) * (b : ℝ) * (Fintype.card b.Partition : ℝ) *
        (1 + Real.log ((a + b : ℕ) : ℝ))) ≤
      ∑ k ∈ Finset.Icc (a - max (9 - b) 1) (a - 2), partitionRightTerm a b k := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by
    have : 0 < a + b := by omega
    positivity
  have hab_gt_a : (a : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : a < a + b)
  have hlog_ab_nonneg : 0 ≤ Real.log ((a + b : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + b))
  have hpb_ge2 : (2 : ℝ) ≤ (Fintype.card b.Partition : ℝ) := by
    have hp2 := card_partition_zero_to_ten.2.2.1
    have hle := monotone_card hb
    exact_mod_cast (hp2 ▸ hle : 2 ≤ Fintype.card b.Partition)
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  set k₀ : ℕ := a - max (9 - b) 1
  by_cases hb8 : 8 ≤ b
  · have hempty : Finset.Icc k₀ (a - 2) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [hempty, Finset.sum_empty]
    have hnonneg :
        0 ≤ (45 / 2 : ℝ) * (b : ℝ) * (Fintype.card b.Partition : ℝ) *
          (1 + Real.log ((a + b : ℕ) : ℝ)) := by
      positivity
    linarith
  · push Not at hb8
    have hins : Finset.Icc k₀ (a - 2) = insert (a + b - 9) (Finset.Icc (a + b - 8) (a - 2)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hfirst_nonneg : 0 ≤ partitionRightTerm a b (a + b - 9) := by
      rw [partitionRightTerm_def]
      have hs1 : a - (a + b - 9) = 9 - b := by omega
      have hs2 : a + b - (a + b - 9) = 9 := by omega
      rw [hs1, hs2]
      have h9 : (Fintype.card (Nat.Partition 9) : ℝ) ≤
          (Fintype.card (9 - b).Partition : ℝ) * (Fintype.card b.Partition : ℝ) := by
        exact_mod_cast nine_boundary_mul_ge_thirty hb (by omega)
      have hsig_nonneg : (0 : ℝ) ≤ (ArithmeticFunction.sigma 1 (a + b - 9) : ℝ) := by positivity
      have h1 : (ArithmeticFunction.sigma 1 (a + b - 9) : ℝ) / ((a + b : ℕ) : ℝ) ≤
          (ArithmeticFunction.sigma 1 (a + b - 9) : ℝ) / (a : ℝ) :=
        div_le_div_of_nonneg_left hsig_nonneg ha_pos hab_gt_a.le
      rw [mul_assoc, sub_nonneg]
      exact mul_le_mul h1 h9 (by positivity) (by positivity)
    have hrest :
        -90 * (1 + Real.log ((a + b : ℕ) : ℝ)) ≤
          ∑ k ∈ Finset.Icc (a + b - 8) (a - 2), partitionRightTerm a b k := by
      have hterm_ge :
          ∀ k ∈ Finset.Icc (a + b - 8) (a - 2),
            -18 * (1 + Real.log ((a + b : ℕ) : ℝ)) ≤ partitionRightTerm a b k := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [partitionRightTerm_def]
        have hp_ak : (2 : ℝ) ≤ (Fintype.card (a - k).Partition : ℝ) := by
          have hp2 := card_partition_zero_to_ten.2.2.1
          have hle := monotone_card (by omega : 2 ≤ a - k)
          exact_mod_cast (hp2 ▸ hle : 2 ≤ Fintype.card (a - k).Partition)
        have hp_abk : (Fintype.card (a + b - k).Partition : ℝ) ≤ 22 := by
          have hp8 := card_partition_zero_to_ten.2.2.2.2.2.2.2.2.1
          have hle := monotone_card (by omega : a + b - k ≤ 8)
          exact_mod_cast (hp8 ▸ hle : Fintype.card (a + b - k).Partition ≤ 22)
        have hsig_nonneg : (0 : ℝ) ≤ (ArithmeticFunction.sigma 1 k : ℝ) := by positivity
        have hsig_le := ArithmeticFunction.sigma_one_le_mul_one_add_log (by omega : 1 ≤ k)
        have hk_le : (k : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ a + b)
        have hlog_k_le : Real.log (k : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) :=
          Real.log_le_log (by
            have : 0 < k := by omega
            positivity) hk_le
        have hlog_k_nonneg : 0 ≤ Real.log (k : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
        have hsig_div_le :
            (ArithmeticFunction.sigma 1 k : ℝ) / ((a + b : ℕ) : ℝ) ≤
              1 + Real.log ((a + b : ℕ) : ℝ) := by
          rw [div_le_iff₀ hab_pos]
          nlinarith
        have h1 : (ArithmeticFunction.sigma 1 k : ℝ) / ((a + b : ℕ) : ℝ) ≤
            (ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ) :=
          div_le_div_of_nonneg_left hsig_nonneg ha_pos hab_gt_a.le
        have hprod4 :
            (4 : ℝ) ≤ (Fintype.card (a - k).Partition : ℝ) * (Fintype.card b.Partition : ℝ) := by
          nlinarith
        have hpos_term :
            4 * ((ArithmeticFunction.sigma 1 k : ℝ) / ((a + b : ℕ) : ℝ)) ≤
              (ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ) *
                (Fintype.card (a - k).Partition : ℝ) * (Fintype.card b.Partition : ℝ) :=
          calc
            4 * ((ArithmeticFunction.sigma 1 k : ℝ) / ((a + b : ℕ) : ℝ))
              ≤ 4 * ((ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (by norm_num)
            _ ≤ ((Fintype.card (a - k).Partition : ℝ) * (Fintype.card b.Partition : ℝ)) *
                  ((ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ)) :=
                mul_le_mul_of_nonneg_right hprod4 (by positivity)
            _ = (ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ) *
                  (Fintype.card (a - k).Partition : ℝ) * (Fintype.card b.Partition : ℝ) := by ring
        have hneg_term :
            (ArithmeticFunction.sigma 1 k : ℝ) / ((a + b : ℕ) : ℝ) *
                (Fintype.card (a + b - k).Partition : ℝ) ≤
              22 * ((ArithmeticFunction.sigma 1 k : ℝ) / ((a + b : ℕ) : ℝ)) := by
          rw [mul_comm 22]
          exact mul_le_mul_of_nonneg_left hp_abk (by positivity)
        linarith
      have hsum_ge := Finset.sum_le_sum hterm_ge
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_ge
      have hcard_le : (((a - 2 + 1 - (a + b - 8) : ℕ) : ℝ)) ≤ 5 := by
        exact_mod_cast (by omega : a - 2 + 1 - (a + b - 8) ≤ 5)
      nlinarith
    have h90_le : (90 : ℝ) ≤ (45 / 2 : ℝ) * (b : ℝ) * (Fintype.card b.Partition : ℝ) := by
      nlinarith
    nlinarith

private lemma rightSum_lower_bound {a b : ℕ} (ha : 12 ≤ a) (hb : 2 ≤ b) (hba : b ≤ a)
    (ih : ∀ a' b', 2 ≤ a' → 2 ≤ b' → 10 ≤ a' + b' → a' + b' < a + b →
      Fintype.card (a' + b').Partition < Fintype.card a'.Partition * Fintype.card b'.Partition) :
    (b : ℝ) / (2 * (a : ℝ) ^ 2) * (Fintype.card (a - 1).Partition : ℝ) *
        (Fintype.card b.Partition : ℝ) -
      23 * (b : ℝ) * (Fintype.card b.Partition : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) <
    partitionRightSum a b := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by
    have : 0 < a + b := by omega
    positivity
  have hab_gt_a : (a : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : a < a + b)
  set k₀ : ℕ := a - max (9 - b) 1
  have hsum_split :
      partitionRightSum a b =
        partitionRightTerm a b 1 +
          (∑ k ∈ Finset.Icc 2 (k₀ - 1), partitionRightTerm a b k) +
          (∑ k ∈ Finset.Icc k₀ (a - 2), partitionRightTerm a b k) +
          partitionRightTerm a b (a - 1) +
          partitionRightTerm a b a := by
    rw [partitionRightSum_def]
    have hs1 : Finset.Icc 1 a = insert 1 (Finset.Icc 2 a) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs2 : Finset.Icc 2 a = Finset.Icc 2 (k₀ - 1) ∪ Finset.Icc k₀ a := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hs3 : Finset.Icc k₀ a = Finset.Icc k₀ (a - 2) ∪ {a - 1, a} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; omega
    have hd1 : Disjoint (Finset.Icc 2 (k₀ - 1)) (Finset.Icc k₀ a) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    have hd2 : Disjoint (Finset.Icc k₀ (a - 2)) {a - 1, a} := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
    rw [hs1, Finset.sum_insert (by simp), hs2, Finset.sum_union hd1,
      hs3, Finset.sum_union hd2, Finset.sum_pair (by omega)]
    ring
  have hR1 :
      (b : ℝ) / (2 * (a : ℝ) ^ 2) * (Fintype.card (a - 1).Partition : ℝ) *
          (Fintype.card b.Partition : ℝ) <
        partitionRightTerm a b 1 := by
    have hih1 : (Fintype.card (a + b - 1).Partition : ℝ) <
        (Fintype.card (a - 1).Partition : ℝ) * (Fintype.card b.Partition : ℝ) := by
      have hsub : a + b - 1 = (a - 1) + b := by omega
      rw [hsub]
      exact_mod_cast ih (a - 1) b (by omega) hb (by omega) (by omega)
    rw [partitionRightTerm_def]
    have hsig1 : (ArithmeticFunction.sigma 1 1 : ℝ) = 1 := by simp
    rw [hsig1]
    have hprod_pos :
        0 < (Fintype.card (a - 1).Partition : ℝ) * (Fintype.card b.Partition : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (card_partition_pos _)) (Nat.cast_pos.mpr (card_partition_pos _))
    have hdiv_lt := mul_lt_mul_of_pos_left hih1 (one_div_pos.mpr hab_pos)
    have hdiff_eq :
        1 / (a : ℝ) - 1 / ((a + b : ℕ) : ℝ) = (b : ℝ) / ((a : ℝ) * ((a + b : ℕ) : ℝ)) := by
      rw [div_sub_div _ _ ha_pos.ne' hab_pos.ne', Nat.cast_add]
      ring
    have hden_le : (a : ℝ) * ((a + b : ℕ) : ℝ) ≤ 2 * (a : ℝ) ^ 2 := by
      have hab2 : ((a + b : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (by omega : a + b ≤ 2 * a)
      nlinarith
    have hfrac_ge : (b : ℝ) / (2 * (a : ℝ) ^ 2) ≤ (b : ℝ) / ((a : ℝ) * ((a + b : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos ha_pos hab_pos) hden_le
    have hstep2 :
        (b : ℝ) / (2 * (a : ℝ) ^ 2) *
            ((Fintype.card (a - 1).Partition : ℝ) * (Fintype.card b.Partition : ℝ)) ≤
          (1 / (a : ℝ) - 1 / ((a + b : ℕ) : ℝ)) *
            ((Fintype.card (a - 1).Partition : ℝ) * (Fintype.card b.Partition : ℝ)) := by
      rw [hdiff_eq]
      exact mul_le_mul_of_nonneg_right hfrac_ge hprod_pos.le
    linarith
  have hR2 : 0 ≤ ∑ k ∈ Finset.Icc 2 (k₀ - 1), partitionRightTerm a b k := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hihk : (Fintype.card (a + b - k).Partition : ℝ) ≤
        (Fintype.card (a - k).Partition : ℝ) * (Fintype.card b.Partition : ℝ) := by
      have hsub : a + b - k = (a - k) + b := by omega
      rw [hsub]
      exact_mod_cast (ih (a - k) b (by omega) hb (by omega) (by omega)).le
    rw [partitionRightTerm_def]
    have hsig_nonneg : (0 : ℝ) ≤ (ArithmeticFunction.sigma 1 k : ℝ) := by positivity
    have h1 : (ArithmeticFunction.sigma 1 k : ℝ) / ((a + b : ℕ) : ℝ) ≤
        (ArithmeticFunction.sigma 1 k : ℝ) / (a : ℝ) :=
      div_le_div_of_nonneg_left hsig_nonneg ha_pos hab_gt_a.le
    rw [mul_assoc, sub_nonneg]
    exact mul_le_mul h1 hihk (by positivity) (by positivity)
  have hR33 : 0 ≤ partitionRightTerm a b a := by
    rw [partitionRightTerm_def, Nat.sub_self, Nat.add_sub_cancel_left,
      card_partition_zero_to_ten.1, Nat.cast_one]
    have hsig_nonneg : (0 : ℝ) ≤ (ArithmeticFunction.sigma 1 a : ℝ) := by positivity
    have hpb_nonneg : (0 : ℝ) ≤ (Fintype.card b.Partition : ℝ) := by positivity
    have h1 : (ArithmeticFunction.sigma 1 a : ℝ) / ((a + b : ℕ) : ℝ) ≤
        (ArithmeticFunction.sigma 1 a : ℝ) / (a : ℝ) :=
      div_le_div_of_nonneg_left hsig_nonneg ha_pos hab_gt_a.le
    nlinarith
  have hR32 := rightTerm_sub_one_gt ha hb
  have hR31 := rightSum_tail_ge ha hb
  rw [hsum_split]
  linarith

private lemma step_bound_lt_card {a a_lo a_hi p_lo : ℕ} {B : ℝ}
    (ha_pos : 0 < a) (halo : a_lo ≤ a - 1) (hahi : a ≤ a_hi) (hB : 0 ≤ B)
    (hlog : 1 + Real.log (2 * (a : ℝ)) < B)
    (hp : Fintype.card (Nat.Partition a_lo) = p_lo)
    (hnum : 48 * (a_hi : ℝ) ^ 2 * B ≤ (p_lo : ℝ)) :
    48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
      (Fintype.card (a - 1).Partition : ℝ) := by
  have ha_le : (a : ℝ) ≤ (a_hi : ℝ) := Nat.cast_le.mpr hahi
  have hsq_le : (a : ℝ) ^ 2 ≤ (a_hi : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le 2
  have h1 : 48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) < 48 * (a_hi : ℝ) ^ 2 * B :=
    calc
      48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ)))
        < 48 * (a : ℝ) ^ 2 * B := mul_lt_mul_of_pos_left hlog (by positivity)
      _ ≤ 48 * (a_hi : ℝ) ^ 2 * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) hB
  have h2 : (p_lo : ℝ) ≤ (Fintype.card (a - 1).Partition : ℝ) := by
    rw [← hp]
    exact Nat.cast_le.mpr (monotone_card halo)
  linarith

private lemma forty_eight_mul_sq_mul_one_add_log_lt_card_pred {a : ℕ} (ha : 64 ≤ a) :
    48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
      (Fintype.card (a - 1).Partition : ℝ) := by
  by_cases ha1093 : 1093 ≤ a
  · exact (forty_eight_mul_sq_mul_one_add_log_lt_sum_choose ha1093).trans_le
      (Polynomial.sum_Icc_choose_div_factorial_le_card_partition (n := a - 1) (by omega) 5)
  · push Not at ha1093
    have hlog9 : ∀ x : ℝ, 0 < x → x ≤ 2184 → 1 + Real.log x < 9 := by
      intro x hx hx_le
      have hexp8 : (2186 : ℝ) < Real.exp 8 :=
        two_thousand_one_hundred_eighty_six_lt_exp.trans
          (Real.exp_lt_exp.mpr (by norm_num))
      have hlt : Real.log x < 8 := (Real.log_lt_iff_lt_exp hx).mpr (by linarith)
      linarith
    by_cases ha72 : a ≤ 72
    · have hexp5 : (144 : ℝ) < Real.exp 5 := by
        have hs := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 5
        have hp : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i ! : ℝ)) ^ 5 ≤ (Real.exp 1) ^ 5 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ by positivity) hs 5
        have he5 : (Real.exp 1) ^ 5 = Real.exp 5 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hn5 : (144 : ℝ) < (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i ! : ℝ)) ^ 5 := by
          norm_num [Finset.sum_range_succ]
        linarith
      have h2a_le : 2 * (a : ℝ) ≤ 144 := by exact_mod_cast (by omega : 2 * a ≤ 144)
      have hlog6 : 1 + Real.log (2 * (a : ℝ)) < 6 := by
        have hlt : Real.log (2 * (a : ℝ)) < 5 :=
          (Real.log_lt_iff_lt_exp (by positivity)).mpr (by linarith)
        linarith
      exact step_bound_lt_card (p_lo := 1505499) (by omega) (by omega : 63 ≤ a - 1) ha72
        (by norm_num) hlog6
        ((partCert_spec (by decide : 63 < 128)).symm.trans rfl) (by norm_num)
    · by_cases ha85 : a ≤ 85
      · have hlog := hlog9 (2 * (a : ℝ)) (by positivity)
          (by exact_mod_cast (by omega : 2 * a ≤ 2184))
        exact step_bound_lt_card (p_lo := 5392783) (by omega) (by omega : 72 ≤ a - 1) ha85
          (by norm_num) hlog
          ((partCert_spec (by decide : 72 < 128)).symm.trans rfl) (by norm_num)
      · by_cases ha170 : a ≤ 170
        · have hlog := hlog9 (2 * (a : ℝ)) (by positivity)
            (by exact_mod_cast (by omega : 2 * a ≤ 2184))
          exact step_bound_lt_card (p_lo := 30167357) (by omega) (by omega : 85 ≤ a - 1) ha170
            (by norm_num) hlog
            ((partCert_spec (by decide : 85 < 128)).symm.trans rfl) (by norm_num)
        · have hlog := hlog9 (2 * (a : ℝ)) (by positivity)
            (by exact_mod_cast (by omega : 2 * a ≤ 2184))
          have hterm8_le :
              ((a - 2).choose 7 : ℝ) / (8 ! : ℝ) ≤ (Fintype.card (a - 1).Partition : ℝ) := by
            have hsum := Polynomial.sum_Icc_choose_div_factorial_le_card_partition
              (n := a - 1) (by omega) 8
            have hmem : (8 : ℕ) ∈ Finset.Icc 1 8 := by decide
            have hsingle := Finset.single_le_sum
              (f := fun k ↦ ((a - 1 - 1).choose (k - 1) : ℝ) / (k ! : ℝ))
              (fun k _ ↦ by positivity) hmem
            have hsub : a - 1 - 1 = a - 2 := by omega
            simpa only [hsub] using hsingle.trans hsum
          have hpow7_le : ((a - 8 : ℕ) : ℝ) ^ 7 ≤ (7 ! : ℝ) * ((a - 2).choose 7 : ℝ) := by
            have hnat : (a - 8) ^ 7 ≤ 7 ! * (a - 2).choose 7 := by
              rw [← Nat.descFactorial_eq_factorial_mul_choose]
              simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one]
              have h1 : a - 8 ≤ a - 2 := by omega
              have h2 : a - 8 ≤ a - 2 - 1 := by omega
              have h3 : a - 8 ≤ a - 2 - 2 := by omega
              have h4 : a - 8 ≤ a - 2 - 3 := by omega
              have h5 : a - 8 ≤ a - 2 - 4 := by omega
              have h6 : a - 8 ≤ a - 2 - 5 := by omega
              have h7 : a - 8 ≤ a - 2 - 6 := by omega
              calc
                (a - 8) ^ 7 =
                    (a - 8) * (a - 8) * (a - 8) * (a - 8) * (a - 8) * (a - 8) * (a - 8) := by ring
                _ ≤ (a - 2 - 6) * ((a - 2 - 5) * ((a - 2 - 4) * ((a - 2 - 3) *
                    ((a - 2 - 2) * ((a - 2 - 1) * (a - 2)))))) := by
                  simpa only [mul_assoc] using Nat.mul_le_mul h7 (Nat.mul_le_mul h6
                    (Nat.mul_le_mul h5 (Nat.mul_le_mul h4 (Nat.mul_le_mul h3
                      (Nat.mul_le_mul h2 h1)))))
            exact_mod_cast hnat
          set u : ℝ := ((a - 8 : ℕ) : ℝ)
          have hu_ge : (163 : ℝ) ≤ u := Nat.cast_le.mpr (by omega : 163 ≤ a - 8)
          have hu_pos : (0 : ℝ) < u := by linarith
          have ha_eq : (a : ℝ) = u + 8 := by
            change (a : ℝ) = ((a - 8 : ℕ) : ℝ) + 8
            rw [Nat.cast_sub (by omega : 8 ≤ a)]
            norm_num
          have hsq_le : (u + 8) ^ 2 ≤ (171 / 163 : ℝ) ^ 2 * u ^ 2 :=
            calc
              (u + 8) ^ 2 ≤ ((171 / 163 : ℝ) * u) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (by linarith) 2
              _ = (171 / 163 : ℝ) ^ 2 * u ^ 2 := by ring
          have hu5 : (163 : ℝ) ^ 5 ≤ u ^ 5 :=
            pow_le_pow_left₀ (by norm_num) hu_ge 5
          have hpoly : 432 * (7 ! : ℝ) * (8 ! : ℝ) * (u + 8) ^ 2 < u ^ 7 := by
            have hcoef : 432 * (7 ! : ℝ) * (8 ! : ℝ) * (171 / 163 : ℝ) ^ 2 < (163 : ℝ) ^ 5 := by
              norm_num [Nat.factorial]
            calc
              432 * (7 ! : ℝ) * (8 ! : ℝ) * (u + 8) ^ 2
                ≤ 432 * (7 ! : ℝ) * (8 ! : ℝ) * ((171 / 163 : ℝ) ^ 2 * u ^ 2) :=
                  mul_le_mul_of_nonneg_left hsq_le (by positivity)
              _ = (432 * (7 ! : ℝ) * (8 ! : ℝ) * (171 / 163 : ℝ) ^ 2) * u ^ 2 := by ring
              _ < (163 : ℝ) ^ 5 * u ^ 2 := mul_lt_mul_of_pos_right hcoef (by positivity)
              _ ≤ u ^ 5 * u ^ 2 := mul_le_mul_of_nonneg_right hu5 (by positivity)
              _ = u ^ 7 := by ring
          have hdiv_lt : 48 * (a : ℝ) ^ 2 * 9 < ((a - 2).choose 7 : ℝ) / (8 ! : ℝ) := by
            rw [ha_eq]
            have h8_pos : (0 : ℝ) < (8 ! : ℝ) := by positivity
            rw [lt_div_iff₀ h8_pos]
            have hmul7 :
                (7 ! : ℝ) * (48 * (u + 8) ^ 2 * 9 * (8 ! : ℝ)) <
                  (7 ! : ℝ) * ((a - 2).choose 7 : ℝ) := by
              linarith
            exact lt_of_mul_lt_mul_left hmul7 (by positivity)
          have hstep1 : 48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) < 48 * (a : ℝ) ^ 2 * 9 :=
            mul_lt_mul_of_pos_left hlog (by positivity)
          linarith

/-- **Bessenrodt--Ono inequality** for integer partition numbers: for all integers `a ≥ 2` and
`b ≥ 2` with `a + b ≥ 10`, `p(a + b) < p(a) * p(b)`. -/
theorem card_add_lt_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : 10 ≤ a + b) :
    Fintype.card (a + b).Partition < Fintype.card a.Partition * Fintype.card b.Partition := by
  suffices hmain : ∀ n a b, a + b = n → 2 ≤ a → 2 ≤ b → 10 ≤ n →
      Fintype.card (a + b).Partition < Fintype.card a.Partition * Fintype.card b.Partition from
    hmain (a + b) a b rfl ha hb hab
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hsum ha hb hab
    wlog hba : b ≤ a generalizing a b
    · rw [add_comm, mul_comm]
      exact this b a (by omega) hb ha (by omega)
    subst hsum
    by_cases ha64 : a < 64
    · exact card_add_lt_mul_of_lt_sixty_four ha64 hb hba hab
    · push Not at ha64
      have hdecomp := card_mul_sub_card_add_eq (a := a) (b := b) (by omega) (by omega)
      have hL := neg_mul_card_mul_one_add_log_lt_partitionLeftSum (a := a) (b := b)
        (by omega) (by omega)
      have hR := rightSum_lower_bound (a := a) (b := b) (by omega) hb hba
        (fun a' b' ha' hb' hab' hlt ↦ ih (a' + b') hlt a' b' rfl ha' hb' hab')
      have hlog_le : Real.log ((a + b : ℕ) : ℝ) ≤ Real.log (2 * (a : ℝ)) :=
        Real.log_le_log (by
          have : 0 < a + b := by omega
          positivity) (by exact_mod_cast (by omega : a + b ≤ 2 * a))
      have hdom := forty_eight_mul_sq_mul_one_add_log_lt_card_pred ha64
      have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have hpb_pos : (0 : ℝ) < (Fintype.card b.Partition : ℝ) :=
        Nat.cast_pos.mpr (card_partition_pos b)
      have hcoef_pos : (0 : ℝ) < (b : ℝ) * (Fintype.card b.Partition : ℝ) / (2 * (a : ℝ) ^ 2) :=
        by positivity
      have hcomb :
          (b : ℝ) * (Fintype.card b.Partition : ℝ) / (2 * (a : ℝ) ^ 2) *
              ((Fintype.card (a - 1).Partition : ℝ) -
                48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ)))) ≤
            ((b : ℝ) / (2 * (a : ℝ) ^ 2) * (Fintype.card (a - 1).Partition : ℝ) *
                (Fintype.card b.Partition : ℝ) -
              24 * (b : ℝ) * (Fintype.card b.Partition : ℝ) *
                (1 + Real.log ((a + b : ℕ) : ℝ))) := by
        have heq :
            (b : ℝ) * (Fintype.card b.Partition : ℝ) / (2 * (a : ℝ) ^ 2) *
                ((Fintype.card (a - 1).Partition : ℝ) -
                  48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ)))) =
              (b : ℝ) / (2 * (a : ℝ) ^ 2) * (Fintype.card (a - 1).Partition : ℝ) *
                  (Fintype.card b.Partition : ℝ) -
                24 * (b : ℝ) * (Fintype.card b.Partition : ℝ) *
                  (1 + Real.log (2 * (a : ℝ))) := by
          field_simp [ha_pos.ne']
          ring
        have hlog_mul :
            24 * (b : ℝ) * (Fintype.card b.Partition : ℝ) *
                (1 + Real.log ((a + b : ℕ) : ℝ)) ≤
              24 * (b : ℝ) * (Fintype.card b.Partition : ℝ) *
                (1 + Real.log (2 * (a : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [heq]
        linarith
      have hpos_prod :
          0 < (b : ℝ) * (Fintype.card b.Partition : ℝ) / (2 * (a : ℝ) ^ 2) *
              ((Fintype.card (a - 1).Partition : ℝ) -
                48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ)))) :=
        mul_pos hcoef_pos (sub_pos.mpr hdom)
      have hreal_gt :
          (0 : ℝ) <
            (Fintype.card a.Partition : ℝ) * (Fintype.card b.Partition : ℝ) -
              (Fintype.card (a + b).Partition : ℝ) := by
        linarith
      exact_mod_cast sub_pos.mp hreal_gt

/-! ### Section 6: Boundary Sharpness and Intended-Domain Witnesses -/

/-- Boundary sharpness of `10 ≤ a + b` in `card_add_lt_mul`: at `(a, b) = (2, 7)` with
`a + b = 9`, `p(2) * p(7) = 2 * 15 = 30 = p(9)`. -/
theorem card_mul_eq_card_add_two_seven :
    Fintype.card (2 : ℕ).Partition * Fintype.card (7 : ℕ).Partition =
      Fintype.card (2 + 7).Partition := by
  obtain ⟨_, _, hp2, _, _, _, _, hp7, _, hp9, _⟩ := card_partition_zero_to_ten
  change Fintype.card (Nat.Partition 2) * Fintype.card (Nat.Partition 7) =
    Fintype.card (Nat.Partition 9)
  rw [hp2, hp7, hp9]

/-- Boundary sharpness of `2 ≤ a` in `card_add_lt_mul`: at `(a, b) = (1, 9)` with `a + b = 10`,
`p(1) * p(9) = 1 * 30 = 30 < 42 = p(10)`. -/
theorem card_mul_lt_card_add_one_nine :
    Fintype.card (1 : ℕ).Partition * Fintype.card (9 : ℕ).Partition <
      Fintype.card (1 + 9).Partition := by
  obtain ⟨_, hp1, _, _, _, _, _, _, _, hp9, hp10⟩ := card_partition_zero_to_ten
  change Fintype.card (Nat.Partition 1) * Fintype.card (Nat.Partition 9) <
    Fintype.card (Nat.Partition 10)
  rw [hp1, hp9, hp10]
  decide

/-- Non-vacuity and boundary-sharpness witness for the Bessenrodt--Ono partition inequality:
strict inequality at `(a, b) = (5, 5)` (`42 < 49`), equality at `(2, 7)` (`a + b = 9`), and
reversed strict inequality at `(1, 9)` (`a = 1`, `a + b = 10`). -/
theorem exists_bessenrodtOno_partition_witness :
    Fintype.card (5 + 5).Partition <
        Fintype.card (5 : ℕ).Partition * Fintype.card (5 : ℕ).Partition ∧
      Fintype.card (2 : ℕ).Partition * Fintype.card (7 : ℕ).Partition =
        Fintype.card (2 + 7).Partition ∧
      Fintype.card (1 : ℕ).Partition * Fintype.card (9 : ℕ).Partition <
        Fintype.card (1 + 9).Partition :=
  ⟨card_add_lt_mul (by decide) (by decide) (by decide),
    card_mul_eq_card_add_two_seven,
    card_mul_lt_card_add_one_nine⟩

end Papers.arxiv_2108_00191
