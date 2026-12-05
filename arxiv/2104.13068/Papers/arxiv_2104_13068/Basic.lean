module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiyun Guo and Yuqin Zhang, "Optimal conditions for (L_1;L_2) to be forcibly bigraphic",
arXiv:2104.13068 (2021), https://arxiv.org/abs/2104.13068. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Bigraphic.Interval

/-!
# Forcibly Bigraphic Degree-Interval Pairs and Edge-Counting Tail Bounds

This module establishes the foundational definitions, upstream theorem recalls, and structural
lemmas for forcibly bigraphic degree-interval pairs
`([a_i, b_i]_{i < m}; [c_j, d_j]_{j < n})` on `SimpleGraph`:

1. **Upstream bigraphic characterizations (`theorem_1_1_gale_ryser`, `theorem_1_2_tripathi`)**:
   direct 1-to-1 recalls of the Gale--Ryser theorem (`SimpleGraph.IsBigraphic`) and the
   Garg--Goel--Tripathi interval-bigraphic theorem (`SimpleGraph.IsIntervalBigraphic`) from
   `PaperLib.Combinatorics.Bigraphic`.
2. **Forcibly bigraphic degree-interval pairs (`IsForciblyBigraphic`)**:
   definition without a priori ordering hypotheses on the bounds (`isForciblyBigraphic_def`,
   `isForciblyBigraphic_iff`), left-right swap symmetry (`isForciblyBigraphic_swap_iff`),
   permutation invariance on both parts (`isForciblyBigraphic_comp_perm_left_iff`,
   `isForciblyBigraphic_comp_perm_right_iff`), interval-shrinking monotonicity
   (`IsForciblyBigraphic.mono`), and vacuous realizability when the lower- and upper-bound sum
   ranges are disjoint (`isForciblyBigraphic_of_sum_lt_left`,
   `isForciblyBigraphic_of_sum_lt_right`).
3. **Discrete intermediate-value realization**:
   constructive existence of a tuple `x : Fin m → ℕ` inside `[u i, v i]` achieving any target sum
   between `∑ i, u i` and `∑ i, v i` (`exists_tuple_between_sum_eq`), yielding a proper pair
   `(p, q)` with equal total sums whenever `∑ i, a i ≤ ∑ j, d j` and `∑ j, c j ≤ ∑ i, b i`
   (`exists_proper_pair_of_sum_le`).
4. **Edge-counting tail bounds**:
   prefix-sum upper bounds on upper bounds `d` and `b` from any bigraphic proper pair `(p, q)`
   (`prefixSum_le_sum_min_add_abs_right_of_isBigraphic`,
   `prefixSum_le_sum_min_add_abs_left_of_isBigraphic`).

## Main declarations

* `Papers.arxiv_2104_13068.theorem_1_1_gale_ryser`,
  `Papers.arxiv_2104_13068.theorem_1_2_tripathi`
* `Papers.arxiv_2104_13068.IsForciblyBigraphic`,
  `Papers.arxiv_2104_13068.isForciblyBigraphic_def`,
  `Papers.arxiv_2104_13068.isForciblyBigraphic_iff`,
  `Papers.arxiv_2104_13068.isForciblyBigraphic_swap_iff`,
  `Papers.arxiv_2104_13068.isForciblyBigraphic_comp_perm_left_iff`,
  `Papers.arxiv_2104_13068.isForciblyBigraphic_comp_perm_right_iff`,
  `Papers.arxiv_2104_13068.IsForciblyBigraphic.mono`,
  `Papers.arxiv_2104_13068.isForciblyBigraphic_of_sum_lt_left`,
  `Papers.arxiv_2104_13068.isForciblyBigraphic_of_sum_lt_right`
* `Papers.arxiv_2104_13068.exists_tuple_between_sum_eq`,
  `Papers.arxiv_2104_13068.exists_proper_pair_of_sum_le`
* `Papers.arxiv_2104_13068.prefixSum_le_sum_min_add_abs_right_of_isBigraphic`,
  `Papers.arxiv_2104_13068.prefixSum_le_sum_min_add_abs_left_of_isBigraphic`

## Source correspondence

Corresponds to the foundational notions and preliminary bounds in
`main.tex` (`arXiv:2104.13068`):
* Theorem 1.1 (Gale--Ryser, lines 66–69): `Papers.arxiv_2104_13068.theorem_1_1_gale_ryser`.
* Theorem 1.2 (Tripathi et al., lines 87–95): `Papers.arxiv_2104_13068.theorem_1_2_tripathi`.
* Definition 1.5 (without ordering assumptions on `b` and `d`, lines 169–176):
  `Papers.arxiv_2104_13068.IsForciblyBigraphic`.
* Proper-pair existence and edge-counting tail bounds underlying inequalities (4) and (5):
  `Papers.arxiv_2104_13068.exists_proper_pair_of_sum_le`,
  `Papers.arxiv_2104_13068.prefixSum_le_sum_min_add_abs_right_of_isBigraphic`,
  `Papers.arxiv_2104_13068.prefixSum_le_sum_min_add_abs_left_of_isBigraphic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_13068

open Finset PaperLib.SimpleGraph

/-! ### 0. Upstream bigraphic characterizations (Theorems 1.1 and 1.2) -/

section UpstreamRecalls

/-- Theorem 1.1 (Gale 1957, Ryser 1957): a pair of degree sequences `(p, q)` with `q` nonincreasing
is bigraphic if and only if `∑ i, p i = ∑ j, q j` and `∑_{j < r} q j ≤ ∑ i, min (p i) r` for all
`1 ≤ r ≤ n`. -/
theorem theorem_1_1_gale_ryser {m n : ℕ} {p : Fin m → ℕ} {q : Fin n → ℕ} (hq : Antitone q) :
    IsBigraphic p q ↔
      (∑ i, p i = ∑ j, q j) ∧
        ∀ r, 1 ≤ r → r ≤ n → TauCeti.prefixSum r q ≤ ∑ i, min (p i) r :=
  PaperLib.SimpleGraph.isBigraphic_iff_forall_Icc_sum_le_sum_min hq

/-- Theorem 1.2 (Garg--Goel--Tripathi 2011): a degree-interval pair `([a_i, b_i]; [c_j, d_j])`
with `a_i ≤ b_i`, `c_j ≤ d_j`, and nonincreasing lower bounds `a` and `c` is interval-bigraphic if
and only if `∑_{j < t} c j ≤ ∑ i, min (b i) t` for all `1 ≤ t ≤ n` and
`∑_{i < s} a i ≤ ∑ j, min (d j) s` for all `1 ≤ s ≤ m`. -/
theorem theorem_1_2_tripathi {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j)
    (ha : Antitone a) (hc : Antitone c) :
    IsIntervalBigraphic a b c d ↔
      (∀ t, 1 ≤ t → t ≤ n → TauCeti.prefixSum t c ≤ ∑ i, min (b i) t) ∧
        (∀ s, 1 ≤ s → s ≤ m → TauCeti.prefixSum s a ≤ ∑ j, min (d j) s) :=
  PaperLib.SimpleGraph.isIntervalBigraphic_iff_forall_Icc_sum_le_sum_min hab hcd ha hc

end UpstreamRecalls

/-! ### 1. Forcibly bigraphic degree-interval pairs -/

section ForciblyBigraphic

/-- A pair of degree-interval sequences `([a_i, b_i]_{i < m}; [c_j, d_j]_{j < n})` with
`a b : Fin m → ℕ` and `c d : Fin n → ℕ` is *forcibly bigraphic* if every pair `(p, q)` of
degree sequences with `a i ≤ p i ≤ b i` for all `i`, `c j ≤ q j ≤ d j` for all `j`, and
`∑ i, p i = ∑ j, q j` is bigraphic. -/
def IsForciblyBigraphic {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) : Prop :=
  ∀ (p : Fin m → ℕ) (q : Fin n → ℕ),
    (∀ i, a i ≤ p i ∧ p i ≤ b i) → (∀ j, c j ≤ q j ∧ q j ≤ d j) →
    ∑ i, p i = ∑ j, q j → IsBigraphic p q

/-- Definitional unfolding lemma for `IsForciblyBigraphic`. -/
lemma isForciblyBigraphic_def {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    IsForciblyBigraphic a b c d ↔
      ∀ (p : Fin m → ℕ) (q : Fin n → ℕ),
        (∀ i, a i ≤ p i ∧ p i ≤ b i) → (∀ j, c j ≤ q j ∧ q j ≤ d j) →
        ∑ i, p i = ∑ j, q j → IsBigraphic p q :=
  Iff.rfl

/-- Characterization of `IsForciblyBigraphic` by universal quantification over balanced pairs. -/
@[grind =]
lemma isForciblyBigraphic_iff {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    IsForciblyBigraphic a b c d ↔
      ∀ (p : Fin m → ℕ) (q : Fin n → ℕ),
        (∀ i, a i ≤ p i ∧ p i ≤ b i) → (∀ j, c j ≤ q j ∧ q j ≤ d j) →
        ∑ i, p i = ∑ j, q j → IsBigraphic p q :=
  Iff.rfl

/-- Swapping the left and right degree-interval pairs preserves forcible bigraphicity. -/
theorem isForciblyBigraphic_swap_iff {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ) :
    IsForciblyBigraphic a b c d ↔ IsForciblyBigraphic c d a b := by
  rw [isForciblyBigraphic_iff, isForciblyBigraphic_iff]
  constructor
  · intro h q p hq hp hsum
    exact (isBigraphic_swap_iff p q).mp (h p q hp hq hsum.symm)
  · intro h p q hp hq hsum
    exact (isBigraphic_swap_iff p q).mpr (h q p hq hp hsum.symm)

/-- Permuting the left degree-interval bounds by a common permutation preserves forcible
bigraphicity. -/
@[simp, grind =]
theorem isForciblyBigraphic_comp_perm_left_iff {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ)
    (σ : Equiv.Perm (Fin m)) :
    IsForciblyBigraphic (a ∘ σ) (b ∘ σ) c d ↔ IsForciblyBigraphic a b c d := by
  rw [isForciblyBigraphic_iff, isForciblyBigraphic_iff]
  constructor
  · intro h p q hp hq hsum
    rw [← isBigraphic_comp_perm_left_iff p q σ]
    refine h (p ∘ σ) q (fun i ↦ hp (σ i)) hq ?_
    simpa [Equiv.sum_comp] using hsum
  · intro h p q hp hq hsum
    rw [← isBigraphic_comp_perm_left_iff p q σ.symm]
    refine h (p ∘ σ.symm) q (fun i ↦ ?_) hq ?_
    · simpa using hp (σ.symm i)
    · simpa [Equiv.sum_comp] using hsum

/-- Permuting the right degree-interval bounds by a common permutation preserves forcible
bigraphicity. -/
@[simp, grind =]
theorem isForciblyBigraphic_comp_perm_right_iff {m n : ℕ} (a b : Fin m → ℕ) (c d : Fin n → ℕ)
    (τ : Equiv.Perm (Fin n)) :
    IsForciblyBigraphic a b (c ∘ τ) (d ∘ τ) ↔ IsForciblyBigraphic a b c d := by
  rw [isForciblyBigraphic_swap_iff, isForciblyBigraphic_comp_perm_left_iff,
    isForciblyBigraphic_swap_iff]

/-- Shrinking the degree intervals (raising lower bounds and lowering upper bounds) preserves
forcible bigraphicity. -/
theorem IsForciblyBigraphic.mono {m n : ℕ} {a a' b b' : Fin m → ℕ} {c c' d d' : Fin n → ℕ}
    (h : IsForciblyBigraphic a b c d)
    (ha : ∀ i, a i ≤ a' i) (hb : ∀ i, b' i ≤ b i)
    (hc : ∀ j, c j ≤ c' j) (hd : ∀ j, d' j ≤ d j) :
    IsForciblyBigraphic a' b' c' d' := by
  rw [isForciblyBigraphic_iff] at h ⊢
  intro p q hp hq hsum
  exact h p q
    (fun i ↦ ⟨(ha i).trans (hp i).1, (hp i).2.trans (hb i)⟩)
    (fun j ↦ ⟨(hc j).trans (hq j).1, (hq j).2.trans (hd j)⟩)
    hsum

/-- If `∑ j, d j < ∑ i, a i`, no pair `(p, q)` in the prescribed intervals can have equal total
sums, so `(a, b; c, d)` is vacuously forcibly bigraphic. -/
theorem isForciblyBigraphic_of_sum_lt_left {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (h : ∑ j, d j < ∑ i, a i) : IsForciblyBigraphic a b c d := by
  rw [isForciblyBigraphic_iff]
  intro p q hp hq hsum
  have ha : ∑ i, a i ≤ ∑ i, p i := sum_le_sum fun i _ ↦ (hp i).1
  have hd : ∑ j, q j ≤ ∑ j, d j := sum_le_sum fun j _ ↦ (hq j).2
  omega

/-- If `∑ i, b i < ∑ j, c j`, no pair `(p, q)` in the prescribed intervals can have equal total
sums, so `(a, b; c, d)` is vacuously forcibly bigraphic. -/
theorem isForciblyBigraphic_of_sum_lt_right {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (h : ∑ i, b i < ∑ j, c j) : IsForciblyBigraphic a b c d :=
  (isForciblyBigraphic_swap_iff a b c d).mpr (isForciblyBigraphic_of_sum_lt_left h)

end ForciblyBigraphic

/-! ### 2. Discrete intermediate-value realization -/

section DiscreteIntermediateValue

private lemma exists_tuple_between_sum_eq_aux :
    ∀ {m : ℕ} {u v : Fin m → ℕ}, (∀ i, u i ≤ v i) →
      ∀ {S : ℕ}, ∑ i, u i ≤ S → S ≤ ∑ i, v i →
        ∃ x : Fin m → ℕ, (∀ i, u i ≤ x i ∧ x i ≤ v i) ∧ ∑ i, x i = S
  | 0, _, _, _, S, hlo, hhi => by
    have hS : S = 0 := by simp at hlo hhi; omega
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp [hS]⟩
  | m + 1, u, v, huv, S, hlo, hhi => by
    let u' : Fin m → ℕ := fun i ↦ u i.succ
    let v' : Fin m → ℕ := fun i ↦ v i.succ
    have huv' : ∀ i, u' i ≤ v' i := fun i ↦ huv i.succ
    let S₀ : ℕ := ∑ i, u' i
    let S₁ : ℕ := ∑ i, v' i
    have hlo' : u 0 + S₀ ≤ S := by simpa [S₀, u', Fin.sum_univ_succ] using hlo
    have hhi' : S ≤ v 0 + S₁ := by simpa [S₁, v', Fin.sum_univ_succ] using hhi
    let x₀ : ℕ := min (v 0) (S - S₀)
    have hx₀ : u 0 ≤ x₀ ∧ x₀ ≤ v 0 := by
      have hu0 : u 0 ≤ v 0 := huv 0
      refine ⟨le_min hu0 (by omega), min_le_left _ _⟩
    have hS'_lo : S₀ ≤ S - x₀ := by
      have hx₀_le : x₀ ≤ S - S₀ := min_le_right _ _
      omega
    have hS'_hi : S - x₀ ≤ S₁ := by
      rcases le_total (v 0) (S - S₀) with hle | hle
      · have hx₀_eq : x₀ = v 0 := min_eq_left hle
        omega
      · have hx₀_eq : x₀ = S - S₀ := min_eq_right hle
        have hS₀₁ : S₀ ≤ S₁ := sum_le_sum fun i _ ↦ huv' i
        omega
    obtain ⟨x', hx'_bounds, hx'_sum⟩ := exists_tuple_between_sum_eq_aux huv' hS'_lo hS'_hi
    refine ⟨Fin.cons x₀ x', fun i ↦ Fin.cases hx₀ hx'_bounds i, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [hx'_sum]
    have hx₀_le_S : x₀ ≤ S := (min_le_right (v 0) (S - S₀)).trans (Nat.sub_le S S₀)
    omega

/-- Discrete intermediate-value realization on `Fin m → ℕ`: given componentwise bounds
`u i ≤ v i` and a target sum `S` with `∑ i, u i ≤ S ≤ ∑ i, v i`, there exists `x : Fin m → ℕ`
satisfying `u i ≤ x i ≤ v i` for all `i` and `∑ i, x i = S`. -/
theorem exists_tuple_between_sum_eq {m : ℕ} {u v : Fin m → ℕ} (huv : ∀ i, u i ≤ v i)
    {S : ℕ} (hlo : ∑ i, u i ≤ S) (hhi : S ≤ ∑ i, v i) :
    ∃ x : Fin m → ℕ, (∀ i, u i ≤ x i ∧ x i ≤ v i) ∧ ∑ i, x i = S :=
  exists_tuple_between_sum_eq_aux huv hlo hhi

/-- Given degree intervals `a i ≤ b i` and `c j ≤ d j` with `∑ i, a i ≤ ∑ j, d j` and
`∑ j, c j ≤ ∑ i, b i`, there exists a pair `(p, q)` inside the intervals with equal total sums
`∑ i, p i = ∑ j, q j`. -/
theorem exists_proper_pair_of_sum_le {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j)
    (had : ∑ i, a i ≤ ∑ j, d j) (hcb : ∑ j, c j ≤ ∑ i, b i) :
    ∃ (p : Fin m → ℕ) (q : Fin n → ℕ),
      (∀ i, a i ≤ p i ∧ p i ≤ b i) ∧ (∀ j, c j ≤ q j ∧ q j ≤ d j) ∧ ∑ i, p i = ∑ j, q j := by
  let S : ℕ := max (∑ i, a i) (∑ j, c j)
  have hSb : S ≤ ∑ i, b i := max_le (sum_le_sum fun i _ ↦ hab i) hcb
  have hSd : S ≤ ∑ j, d j := max_le had (sum_le_sum fun j _ ↦ hcd j)
  obtain ⟨p, hp, hpS⟩ := exists_tuple_between_sum_eq hab (le_max_left _ _) hSb
  obtain ⟨q, hq, hqS⟩ := exists_tuple_between_sum_eq hcd (le_max_right _ _) hSd
  exact ⟨p, q, hp, hq, hpS.trans hqS.symm⟩

end DiscreteIntermediateValue

/-! ### 3. Direct edge-counting tail bounds -/

section EdgeCountingTailBounds

private lemma card_filter_fin_val_lt_le {n : ℕ} (l : ℕ) :
    (univ.filter fun j : Fin n ↦ j.1 < l).card ≤ l := by
  calc (univ.filter fun j : Fin n ↦ j.1 < l).card
      = ((univ.filter fun j : Fin n ↦ j.1 < l).image Fin.val).card :=
        (card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range l).card := card_le_card fun x hx ↦ by
        simp only [mem_image, mem_filter, mem_univ, true_and] at hx
        rcases hx with ⟨j, hj, rfl⟩
        exact mem_range.mpr hj
    _ = l := card_range l

private lemma prefixSum_le_sum_min_add_abs_of_le {m n : ℕ}
    {a p : Fin m → ℕ} {q d : Fin n → ℕ}
    (hap : ∀ i, a i ≤ p i) (hqd : ∀ j, q j ≤ d j)
    (hbig : IsBigraphic p q) (l : ℕ) :
    ((TauCeti.prefixSum l d : ℕ) : ℤ) ≤
      (∑ i, (min (a i) l : ℤ)) + |(∑ j, (d j : ℤ)) - ∑ i, (a i : ℤ)| := by
  obtain ⟨A, hA, rfl, rfl⟩ := (isBigraphic_iff_exists_isZeroOneValued p q).mp hbig
  have hrow_tail (i : Fin m) :
      a i - min (a i) l ≤ ∑ j : Fin n with ¬ j.1 < l, A i j := by
    have hap_i : a i ≤ A.rowSum i := hap i
    have hsplit : A.rowSum i =
        (∑ j : Fin n with j.1 < l, A i j) + ∑ j : Fin n with ¬ j.1 < l, A i j := by
      rw [Matrix.rowSum_apply, sum_filter_add_sum_filter_not]
    have hhead : ∑ j : Fin n with j.1 < l, A i j ≤ l := by
      calc ∑ j : Fin n with j.1 < l, A i j
          ≤ ∑ _j : Fin n with _j.1 < l, 1 :=
            sum_le_sum fun j _ ↦ (Matrix.isZeroOneValued_nat_iff_le_one A).mp hA i j
        _ = (univ.filter fun j : Fin n ↦ j.1 < l).card := by simp
        _ ≤ l := card_filter_fin_val_lt_le l
    omega
  have hsum_rows : ∑ i : Fin m, (a i - min (a i) l) ≤
      ∑ j : Fin n with ¬ j.1 < l, d j := by
    calc ∑ i : Fin m, (a i - min (a i) l)
        ≤ ∑ i : Fin m, ∑ j : Fin n with ¬ j.1 < l, A i j := sum_le_sum fun i _ ↦ hrow_tail i
      _ = ∑ j : Fin n with ¬ j.1 < l, ∑ i : Fin m, A i j := Finset.sum_comm
      _ = ∑ j : Fin n with ¬ j.1 < l, A.colSum j :=
          sum_congr rfl fun j _ ↦ (Matrix.colSum_apply A j).symm
      _ ≤ ∑ j : Fin n with ¬ j.1 < l, d j := sum_le_sum fun j _ ↦ hqd j
  have ha_eq : ∑ i : Fin m, (a i - min (a i) l) + ∑ i : Fin m, min (a i) l = ∑ i : Fin m, a i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (min_le_left (a i) l)
  have hd_eq : (TauCeti.prefixSum l d : ℕ) + ∑ j : Fin n with ¬ j.1 < l, d j =
      ∑ j : Fin n, d j := by
    rw [TauCeti.prefixSum_def, sum_filter_add_sum_filter_not]
  have hnat : ∑ i : Fin m, a i + TauCeti.prefixSum l d ≤
      ∑ i : Fin m, min (a i) l + ∑ j : Fin n, d j := by
    omega
  have hint : (∑ i : Fin m, (a i : ℤ)) + ((TauCeti.prefixSum l d : ℕ) : ℤ) ≤
      (∑ i : Fin m, (min (a i) l : ℤ)) + ∑ j : Fin n, (d j : ℤ) := by
    exact_mod_cast hnat
  have habs := le_abs_self ((∑ j : Fin n, (d j : ℤ)) - ∑ i : Fin m, (a i : ℤ))
  linarith

/-- Direct edge-counting tail bound on the right part: for any bigraphic pair `(p, q)` lying in
the degree intervals `([a_i, b_i]; [c_j, d_j])` and any prefix length `l`, the `l`-th prefix sum
of `d` is bounded by `∑ i, min (a i) l + |∑ j, d j - ∑ i, a i|`. -/
theorem prefixSum_le_sum_min_add_abs_right_of_isBigraphic {m n : ℕ}
    {a b p : Fin m → ℕ} {c d q : Fin n → ℕ}
    (hp : ∀ i, a i ≤ p i ∧ p i ≤ b i) (hq : ∀ j, c j ≤ q j ∧ q j ≤ d j)
    (hbig : IsBigraphic p q) (l : ℕ) :
    ((TauCeti.prefixSum l d : ℕ) : ℤ) ≤
      (∑ i, (min (a i) l : ℤ)) + |(∑ j, (d j : ℤ)) - ∑ i, (a i : ℤ)| :=
  prefixSum_le_sum_min_add_abs_of_le (fun i ↦ (hp i).1) (fun j ↦ (hq j).2) hbig l

/-- Direct edge-counting tail bound on the left part: for any bigraphic pair `(p, q)` lying in
the degree intervals `([a_i, b_i]; [c_j, d_j])` and any prefix length `k`, the `k`-th prefix sum
of `b` is bounded by `∑ j, min (c j) k + |∑ i, b i - ∑ j, c j|`. -/
theorem prefixSum_le_sum_min_add_abs_left_of_isBigraphic {m n : ℕ}
    {a b p : Fin m → ℕ} {c d q : Fin n → ℕ}
    (hp : ∀ i, a i ≤ p i ∧ p i ≤ b i) (hq : ∀ j, c j ≤ q j ∧ q j ≤ d j)
    (hbig : IsBigraphic p q) (k : ℕ) :
    ((TauCeti.prefixSum k b : ℕ) : ℤ) ≤
      (∑ j, (min (c j) k : ℤ)) + |(∑ i, (b i : ℤ)) - ∑ j, (c j : ℤ)| :=
  prefixSum_le_sum_min_add_abs_right_of_isBigraphic hq hp ((isBigraphic_swap_iff p q).mp hbig) k

end EdgeCountingTailBounds

end Papers.arxiv_2104_13068
