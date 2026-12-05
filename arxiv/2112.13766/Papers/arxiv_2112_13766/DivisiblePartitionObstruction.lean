module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besfort Shala, "The Probabilistic Zeta
   Function of a Finite Lattice", arXiv:2112.13766, https://arxiv.org/abs/2112.13766, DOI:
   https://doi.org/10.1216/rmj.2024.54.1511. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2112_13766.CosetLike
public import Papers.arxiv_2112_13766.DivisiblePartition
public import Papers.arxiv_2112_13766.ProbabilisticZeta

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_13766.Prelims

/-!
# $d$-Divisible Partition Lattices: Obstructions to Strong Coset-Likeness

Formalization of the divisibility reduction, $d = 2$ classification, and general PNT
obstruction in Section 5.2 of Besfort Shala, *"The Probabilistic Zeta Function of a Finite
Lattice"* (Rocky Mountain J. Math. 54 (5), 1511–1526, 2024; `arXiv:2112.13766`):

1. **Divisibility reduction** (`paper.tex:277–279`): `DivisiblePartitionDivisibilityCond`,
   `DivisiblePartitionDivisibilityQuestion`, `divisibleFinpartitionOfBlockSizes`, and
   `stronglyCosetLike_divisiblePartition_iff_divisibilityCond`.
2. **Central binomial non-divisibility and $d = 2$ classification** (`paper.tex:285–303`):
   `not_choose_two_mul_dvd_four_mul` via Nagura's theorem (`nagura_exists_prime`) and explicit
   witness primes, yielding `stronglyCosetLike_divisiblePartition_two_iff`.
3. **General obstruction for $d \ge 2$ and remark** (`paper.tex:307–317`):
   `exists_not_stronglyCosetLike_divisiblePartition` via `exists_prime_between_mul_one_add`,
   refuting `DivisiblePartitionDivisibilityQuestion d`
   (`not_divisiblePartitionDivisibilityQuestion`), together with the singleton-block divisibility
   remark (`dvd_prod_Ico_consecutive`, `card_joinIrredsBelow_singletonBlock_dvd`).

## Main declarations

- `DivisiblePartitionDivisibilityCond`, `DivisiblePartitionDivisibilityQuestion`,
  `divisibleFinpartitionOfBlockSizes`, `card_joinIrredsBelow_ofBlockSizes`,
  `stronglyCosetLike_divisiblePartition_iff_divisibilityCond`,
  `forall_stronglyCosetLike_divisiblePartition_iff`
- `not_choose_two_mul_dvd_four_mul`, `twoBlockDivisiblePartition`,
  `card_joinIrredsBelow_twoBlockDivisiblePartition`, `stronglyCosetLike_divisiblePartition_two_iff`
- `exists_not_stronglyCosetLike_divisiblePartition`,
  `not_divisiblePartitionDivisibilityQuestion`, `dvd_prod_Ico_consecutive`,
  `card_joinIrredsBelow_singletonBlock_dvd`
- `card_joinIrreds_divisiblePartition_two_three`, `card_joinIrreds_divisiblePartition_two_four`,
  `stronglyCosetLike_divisiblePartition_two_three`, `stronglyCosetLike_divisiblePartition_two_five`,
  `not_stronglyCosetLike_divisiblePartition_two_four`

## Source correspondence

- `paper.tex`, Section 5.2 (`lines 277–318`):
  - Question & reduction (`paper.tex:277–279`): `DivisiblePartitionDivisibilityCond`,
    `DivisiblePartitionDivisibilityQuestion`,
    `stronglyCosetLike_divisiblePartition_iff_divisibilityCond`
  - Lemma (`paper.tex:285–291`): `not_choose_two_mul_dvd_four_mul`
  - Proposition (`paper.tex:295–303`): `stronglyCosetLike_divisiblePartition_two_iff`
  - Theorem (`paper.tex:307–315`):
    `exists_not_stronglyCosetLike_divisiblePartition`,
    `not_divisiblePartitionDivisibilityQuestion`
  - Remark (`paper.tex:317`): `dvd_prod_Ico_consecutive`,
    `card_joinIrredsBelow_singletonBlock_dvd`

## Formalization Notes

- At `paper.tex:312`, the proof of Theorem  writes `N = 4` for `d = 2` while
  citing the preceding proposition; since `DivisiblePartition 2 5` is strongly coset-like
  (`stronglyCosetLike_divisiblePartition_two_five`), the sharp threshold for `d = 2` is `N = 6`
  (Case-1 repair in `exists_not_stronglyCosetLike_divisiblePartition`).
-/

namespace Papers.arxiv_2112_13766

open Finset
open scoped Papers.arxiv_2112_13766

public section

/-! ### 1. Divisibility Reduction (`paper.tex:277–279`) -/

section DivisibilityReduction

/-- Divisibility condition characterizing strong coset-likeness of `DivisiblePartition d n`
for fixed `d, n` (`paper.tex:277–279`). -/
@[expose]
def DivisiblePartitionDivisibilityCond (d n : ℕ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → k ≤ n → ∀ (p : Fin k → ℕ), (∀ i, 1 ≤ p i) → (∑ i, p i) = n →
    (∏ i, (d * p i).factorial / (p i).factorial) ∣ (d * n).factorial / n.factorial

/-- Definitional unfolding of `DivisiblePartitionDivisibilityCond`. -/
theorem divisiblePartitionDivisibilityCond_def (d n : ℕ) :
    DivisiblePartitionDivisibilityCond d n =
      (∀ (k : ℕ), 1 ≤ k → k ≤ n → ∀ (p : Fin k → ℕ), (∀ i, 1 ≤ p i) → (∑ i, p i) = n →
        (∏ i, (d * p i).factorial / (p i).factorial) ∣ (d * n).factorial / n.factorial) := by
  rfl

/-- The divisibility question of Section 5.2 (`paper.tex:279`) for a fixed `d : ℕ`:
whether the block-factorial divisibility condition holds for every positive integer `n ≥ 1`. -/
@[expose]
def DivisiblePartitionDivisibilityQuestion (d : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → DivisiblePartitionDivisibilityCond d n

/-- Definitional unfolding of `DivisiblePartitionDivisibilityQuestion`. -/
theorem divisiblePartitionDivisibilityQuestion_def (d : ℕ) :
    DivisiblePartitionDivisibilityQuestion d =
      (∀ n : ℕ, 1 ≤ n → DivisiblePartitionDivisibilityCond d n) := by
  rfl

private lemma divisible_block_prod_dvd_iff {d k n : ℕ} (hd : 1 ≤ d) (p : Fin k → ℕ)
    (hsum : ∑ i, p i = n) :
    (∏ i, (d * p i).factorial / (d.factorial ^ p i * (p i).factorial)) ∣
        (d * n).factorial / (d.factorial ^ n * n.factorial) ↔
      (∏ i, (d * p i).factorial / (p i).factorial) ∣ (d * n).factorial / n.factorial := by
  have hd_pos : 0 < d.factorial ^ n := pow_pos (Nat.factorial_pos d) n
  have hpi_dvd (i : Fin k) :
      ((d * p i).factorial / (d.factorial ^ p i * (p i).factorial)) * d.factorial ^ p i =
        (d * p i).factorial / (p i).factorial := by
    refine Nat.eq_div_of_mul_eq_left (Nat.factorial_pos (p i)).ne' ?_
    rw [mul_assoc, Nat.div_mul_cancel (factorial_pow_mul_factorial_dvd_mul hd (p i))]
  have hLHS :
      (∏ i, (d * p i).factorial / (d.factorial ^ p i * (p i).factorial)) * d.factorial ^ n =
        ∏ i, (d * p i).factorial / (p i).factorial := by
    rw [← hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hpi_dvd i
  have hRHS :
      ((d * n).factorial / (d.factorial ^ n * n.factorial)) * d.factorial ^ n =
        (d * n).factorial / n.factorial := by
    refine Nat.eq_div_of_mul_eq_left (Nat.factorial_pos n).ne' ?_
    rw [mul_assoc, Nat.div_mul_cancel (factorial_pow_mul_factorial_dvd_mul hd n)]
  rw [← Nat.mul_dvd_mul_iff_right hd_pos, hLHS, hRHS]

private lemma prefixSum_add_le_total {k : ℕ} (w : Fin k → ℕ) (i : Fin k) :
    (∑ j ∈ Finset.univ.filter (· < i), w j) + w i ≤ ∑ j : Fin k, w j := by
  have hi_mem : i ∉ Finset.univ.filter (· < i) := by simp
  rw [add_comm, ← Finset.sum_insert hi_mem]
  exact Finset.sum_le_sum_of_subset (fun _ _ ↦ Finset.mem_univ _)

private lemma prefixSum_add_le_prefixSum_of_lt {k : ℕ} (w : Fin k → ℕ) {i j : Fin k}
    (hij : i < j) :
    (∑ t ∈ Finset.univ.filter (· < i), w t) + w i ≤
      ∑ t ∈ Finset.univ.filter (· < j), w t := by
  have hi_mem : i ∉ Finset.univ.filter (· < i) := by simp
  rw [add_comm, ← Finset.sum_insert hi_mem]
  refine Finset.sum_le_sum_of_subset fun t ht ↦ ?_
  rw [Finset.mem_insert, Finset.mem_filter] at ht
  rw [Finset.mem_filter]
  rcases ht with rfl | ht'
  · exact ⟨Finset.mem_univ _, hij⟩
  · exact ⟨Finset.mem_univ _, ht'.2.trans hij⟩

private def blockSlice (d n : ℕ) {k : ℕ} (p : Fin k → ℕ) (i : Fin k) : Finset (Fin (d * n)) :=
  let pref := ∑ j ∈ Finset.univ.filter (· < i), d * p j
  Finset.univ.filter (fun x ↦ pref ≤ x.1 ∧ x.1 < pref + d * p i)

private lemma card_blockSlice {d n : ℕ} {k : ℕ} (p : Fin k → ℕ) (hsum : ∑ i, p i = n)
    (i : Fin k) : #(blockSlice d n p i) = d * p i := by
  let pref := ∑ j ∈ Finset.univ.filter (· < i), d * p j
  have hle : pref + d * p i ≤ d * n := by
    calc pref + d * p i ≤ ∑ j : Fin k, d * p j := prefixSum_add_le_total (fun j ↦ d * p j) i
      _ = d * ∑ j : Fin k, p j := (Finset.mul_sum _ _ _).symm
      _ = d * n := by rw [hsum]
  have hbij : #(blockSlice d n p i) = #(Finset.Ico pref (pref + d * p i)) := by
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun _ hx ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
    have hm' := Finset.mem_Ico.mp hm
    exact ⟨⟨m, lt_of_lt_of_le hm'.2 hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
  rw [hbij, Nat.card_Ico, Nat.add_sub_cancel_left]

private lemma disjoint_blockSlice {d n : ℕ} {k : ℕ} (p : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (blockSlice d n p i) (blockSlice d n p j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hi := (Finset.mem_filter.mp hxi).2
  have hj := (Finset.mem_filter.mp hxj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle := prefixSum_add_le_prefixSum_of_lt (fun t ↦ d * p t) hlt; omega
  · have hle := prefixSum_add_le_prefixSum_of_lt (fun t ↦ d * p t) hgt; omega

private lemma blockSlice_injective {d n : ℕ} (hd : 1 ≤ d) {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hsum : ∑ i, p i = n) :
    Function.Injective (blockSlice d n p) := fun i j hij ↦ by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (by rw [card_blockSlice p hsum i]; exact Nat.mul_pos hd (hp i))
  by_contra hne_ij
  exact Finset.disjoint_left.mp (disjoint_blockSlice p hne_ij) hx (hij ▸ hx)

/-- Construct a `DivisibleFinpartition d n` whose block sizes are `d * p i` for `i : Fin k`
given `∑ i, p i = n` and `∀ i, 1 ≤ p i`. -/
def divisibleFinpartitionOfBlockSizes (d n : ℕ) (hd : 1 ≤ d) {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hsum : ∑ i, p i = n) : DivisibleFinpartition d n where
  val := Finpartition.ofExistsUnique (Finset.univ.image (blockSlice d n p))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun x _ ↦ by
      have hex : ∃ i : Fin k, x ∈ blockSlice d n p i := by
        by_contra hnone
        push Not at hnone
        have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
            (blockSlice d n p) := fun i _ j _ hne ↦ disjoint_blockSlice p hne
        have hsub : (Finset.univ : Finset (Fin k)).biUnion (blockSlice d n p) ⊆
            Finset.univ.erase x :=
          Finset.biUnion_subset.mpr fun i _ y hy ↦
            Finset.mem_erase.mpr ⟨fun hxy ↦ hnone i (hxy ▸ hy), Finset.mem_univ _⟩
        have hcard_bi : #((Finset.univ : Finset (Fin k)).biUnion (blockSlice d n p)) = d * n := by
          rw [Finset.card_biUnion hdisj]
          simp_rw [card_blockSlice p hsum]
          rw [← Finset.mul_sum, hsum]
        have hcard_le := Finset.card_le_card hsub
        have hx_lt := x.isLt
        rw [hcard_bi, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
          Fintype.card_fin] at hcard_le
        omega
      obtain ⟨i, hi⟩ := hex
      refine ⟨blockSlice d n p i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩, ?_⟩
      rintro B ⟨hB_img, hxB⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hB_img
      by_contra hne
      exact Finset.disjoint_left.mp
        (disjoint_blockSlice p (fun h ↦ hne (congrArg (blockSlice d n p) h))) hxB hi)
    (fun h ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      have hpos : 0 < #(blockSlice d n p i) := by
        rw [card_blockSlice p hsum i]; exact Nat.mul_pos hd (hp i)
      rw [hi, Finset.card_empty] at hpos
      exact lt_irrefl 0 hpos)
  dvd_card := fun B hB ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB
    rw [card_blockSlice p hsum i]
    exact dvd_mul_right d (p i)

/-- Block cardinalities of `divisibleFinpartitionOfBlockSizes` are `d * p i` (`i : Fin k`),
giving the exact `joinIrredsBelow` cardinality. -/
theorem card_joinIrredsBelow_ofBlockSizes {d n : ℕ} (hd : 2 ≤ d) {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hsum : ∑ i, p i = n) :
    #(joinIrredsBelow (DivisiblePartition d n)
        (divisibleFinpartitionOfBlockSizes d n (by omega) p hp hsum : DivisiblePartition d n)) =
      ∏ i, (d * p i).factorial / (d.factorial ^ p i * (p i).factorial) := by
  let P := divisibleFinpartitionOfBlockSizes d n (by omega) p hp hsum
  rw [card_joinIrredsBelow_divisiblePartition hd P]
  change ∏ B ∈ Finset.univ.image (blockSlice d n p), _ = _
  rw [Finset.prod_image (fun i _ j _ h ↦ blockSlice_injective (by omega) p hp hsum h)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [card_blockSlice p hsum i, Nat.mul_div_cancel_left (p i) (by omega)]

/-- Reduction of strong coset-likeness of `DivisiblePartition d n` (`2 ≤ d`, `1 ≤ n`) to the
block-factorial divisibility condition (`paper.tex:277–279`). -/
theorem stronglyCosetLike_divisiblePartition_iff_divisibilityCond {d n : ℕ} (hd : 2 ≤ d)
    (hn : 1 ≤ n) :
    StronglyCosetLike (DivisiblePartition d n) ↔ DivisiblePartitionDivisibilityCond d n := by
  rw [stronglyCosetLike_iff]
  refine ⟨fun h k hk1 hkn p hp hsum ↦ ?_, fun h x hx ↦ ?_⟩
  · let P := divisibleFinpartitionOfBlockSizes d n (by omega) p hp hsum
    have hdiv := h (P : DivisiblePartition d n) WithBot.coe_ne_bot
    rw [card_joinIrredsBelow_ofBlockSizes hd p hp hsum,
      card_joinIrreds_divisiblePartition hd n] at hdiv
    exact (divisible_block_prod_dvd_iff (by omega) p hsum).mp hdiv
  · obtain ⟨P, rfl⟩ := DivisiblePartition.eq_coe_of_ne_bot hx
    have hparts_ne : P.val.parts.Nonempty := P.val.parts_nonempty
      (Finset.Nonempty.ne_empty ⟨⟨0, Nat.mul_pos (by omega) hn⟩, Finset.mem_univ _⟩)
    let k := #P.val.parts
    let e := P.val.parts.equivFin
    let p : Fin k → ℕ := fun i ↦ #(e.symm i).1 / d
    have hp_ge : ∀ i : Fin k, 1 ≤ p i := fun i ↦ Nat.div_pos
      (Nat.le_of_dvd (P.val.nonempty_of_mem_parts (e.symm i).2).card_pos
        (P.dvd_card _ (e.symm i).2)) (by omega)
    have hsum : ∑ i : Fin k, p i = n := by
      have hmul : d * ∑ i : Fin k, p i = d * n := by
        rw [Finset.mul_sum]
        have h1 : ∑ i : Fin k, d * p i = ∑ i : Fin k, #(e.symm i).1 :=
          Finset.sum_congr rfl fun i _ ↦ Nat.mul_div_cancel' (P.dvd_card _ (e.symm i).2)
        rw [h1,
          Fintype.sum_equiv e.symm (fun i ↦ #(e.symm i).1) (fun B ↦ #B.1) fun _ ↦ rfl,
          Finset.sum_coe_sort P.val.parts, P.val.sum_card_parts, Finset.card_univ,
          Fintype.card_fin]
      exact Nat.mul_left_cancel (by omega : 0 < d) hmul
    have hkn : k ≤ n := by
      calc k = ∑ _ : Fin k, 1 := by simp
        _ ≤ ∑ i : Fin k, p i := Finset.sum_le_sum fun i _ ↦ hp_ge i
        _ = n := hsum
    have hcond := h k hparts_ne.card_pos hkn p hp_ge hsum
    rw [← divisible_block_prod_dvd_iff (by omega) p hsum] at hcond
    rw [card_joinIrredsBelow_divisiblePartition hd P, card_joinIrreds_divisiblePartition hd n]
    have hprod_eq :
        ∏ B ∈ P.val.parts, (#B).factorial / (d.factorial ^ (#B / d) * (#B / d).factorial) =
          ∏ i : Fin k, (d * p i).factorial / (d.factorial ^ p i * (p i).factorial) := by
      rw [← Finset.prod_coe_sort P.val.parts]
      refine (Fintype.prod_equiv e.symm
        (fun i ↦ (d * p i).factorial / (d.factorial ^ p i * (p i).factorial))
        (fun B ↦ (#B.1).factorial / (d.factorial ^ (#B.1 / d) * (#B.1 / d).factorial))
        fun i ↦ ?_).symm
      have heq : d * p i = #(e.symm i).1 := Nat.mul_div_cancel' (P.dvd_card _ (e.symm i).2)
      dsimp only [p]
      rw [heq]
    rwa [hprod_eq]

/-- Characterization of when `DivisiblePartition d n` is strongly coset-like for all `n ≥ 1`
(`paper.tex:277–279`). -/
theorem forall_stronglyCosetLike_divisiblePartition_iff {d : ℕ} (hd : 2 ≤ d) :
    (∀ n : ℕ, 1 ≤ n → StronglyCosetLike (DivisiblePartition d n)) ↔
      DivisiblePartitionDivisibilityQuestion d :=
  forall₂_congr fun _ hn ↦ stronglyCosetLike_divisiblePartition_iff_divisibilityCond hd hn

end DivisibilityReduction

/-! ### 2. Non-Divisibility Lemma and $d = 2$ Classification (`paper.tex:285–303`) -/

section CaseTwoClassification

private lemma not_choose_two_mul_dvd_four_mul_of_prime {m : ℕ} (p : ℕ) (hp : p.Prime)
    (hm : 2 ≤ m) (hmp : m < p) (hpm : p < 2 * m) (h43 : 4 * m < 3 * p) :
    ¬ (2 * m).choose m ∣ (4 * m).choose (2 * m) := by
  have hp_dvd : p ∣ (2 * m).choose m := hp.dvd_choose (by omega) (by omega) (by omega)
  have hfac_zero : ((4 * m).choose (2 * m)).factorization p = 0 := by
    rw [show 4 * m = 2 * (2 * m) by ring, ← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) (by omega)
      (by omega)
  have hpos : (4 * m).choose (2 * m) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hp_ndvd : ¬ p ∣ (4 * m).choose (2 * m) := fun hdvd ↦ by
    rw [← pow_one p] at hdvd
    have h1 := (hp.pow_dvd_iff_le_factorization hpos).mp hdvd
    omega
  exact fun h ↦ hp_ndvd (dvd_trans hp_dvd h)

/-- Central binomial non-divisibility lemma (`paper.tex:285–291`): for every `m ≥ 2`,
`(2 * m).choose m` does not divide `(4 * m).choose (2 * m)`. -/
theorem not_choose_two_mul_dvd_four_mul (m : ℕ) (hm : 2 ≤ m) :
    ¬ (2 * m).choose m ∣ (4 * m).choose (2 * m) := by
  by_cases hm15 : 15 ≤ m
  · obtain ⟨p, hp, hlo, hhi⟩ := nagura_exists_prime ((5 * m) / 3) (by omega)
    exact not_choose_two_mul_dvd_four_mul_of_prime p hp hm (by omega) (by omega) (by omega)
  · let p : ℕ → ℕ := fun m ↦
      if m = 2 then 3 else if m = 3 then 5 else if m ≤ 5 then 7 else
      if m ≤ 7 then 11 else if m ≤ 9 then 13 else if m ≤ 11 then 17 else 19
    have hp : (p m).Prime := by interval_cases m <;> dsimp [p] <;> norm_num
    have h1 : m < p m := by interval_cases m <;> dsimp [p] <;> omega
    have h2 : p m < 2 * m := by interval_cases m <;> dsimp [p] <;> omega
    have h3 : 4 * m < 3 * p m := by interval_cases m <;> dsimp [p] <;> omega
    exact not_choose_two_mul_dvd_four_mul_of_prime (p m) hp hm h1 h2 h3

/-- Two-block $d$-divisible partition of `Fin (d * n)` with block sizes `d * a` and
`d * (n - a)` (`paper.tex:283, 302, 312, 314, 317`). -/
def twoBlockDivisiblePartition (d n a : ℕ) (hd : 1 ≤ d) (ha : 1 ≤ a) (han : a < n) :
    DivisibleFinpartition d n :=
  divisibleFinpartitionOfBlockSizes d n hd (fun i : Fin 2 ↦ if i = 0 then a else n - a)
    (fun i ↦ by fin_cases i <;> simp <;> omega)
    (by rw [Fin.sum_univ_two]; simp; omega)

/-- Exact `joinIrredsBelow` cardinality of `twoBlockDivisiblePartition` for `2 ≤ d`. -/
theorem card_joinIrredsBelow_twoBlockDivisiblePartition {d n a : ℕ} (hd : 2 ≤ d)
    (ha : 1 ≤ a) (han : a < n) :
    #(joinIrredsBelow (DivisiblePartition d n)
        (twoBlockDivisiblePartition d n a (by omega) ha han : DivisiblePartition d n)) =
      ((d * a).factorial / (d.factorial ^ a * a.factorial)) *
        ((d * (n - a)).factorial / (d.factorial ^ (n - a) * (n - a).factorial)) := by
  dsimp only [twoBlockDivisiblePartition]
  rw [card_joinIrredsBelow_ofBlockSizes hd, Fin.prod_univ_two]
  simp

private lemma two_block_div_dvd_iff_mul_choose {d a b : ℕ} (hd : 1 ≤ d) :
    ((d * a).factorial / (d.factorial ^ a * a.factorial)) *
        ((d * b).factorial / (d.factorial ^ b * b.factorial)) ∣
        ((d * (a + b)).factorial / (d.factorial ^ (a + b) * (a + b).factorial)) ↔
      (a + b).choose a * ((d * a).factorial * (d * b).factorial) ∣ (d * (a + b)).factorial := by
  let p : Fin 2 → ℕ := ![a, b]
  have h1 := divisible_block_prod_dvd_iff hd p (by rw [Fin.sum_univ_two])
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, p] at h1
  rw [h1]
  have ha_dvd : a.factorial ∣ (d * a).factorial := Nat.factorial_dvd_factorial (by nlinarith)
  have hb_dvd : b.factorial ∣ (d * b).factorial := Nat.factorial_dvd_factorial (by nlinarith)
  have hab_dvd : (a + b).factorial ∣ (d * (a + b)).factorial :=
    Nat.factorial_dvd_factorial (by nlinarith)
  have hch := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega)
  rw [Nat.add_sub_cancel_left] at hch
  have hLHS :
      (((d * a).factorial / a.factorial) * ((d * b).factorial / b.factorial)) *
        (a + b).factorial =
        (a + b).choose a * ((d * a).factorial * (d * b).factorial) := by
    calc (((d * a).factorial / a.factorial) * ((d * b).factorial / b.factorial)) *
          (a + b).factorial
        = (((d * a).factorial / a.factorial) * ((d * b).factorial / b.factorial)) *
            ((a + b).choose a * a.factorial * b.factorial) := by rw [hch]
      _ = (a + b).choose a *
            (((d * a).factorial / a.factorial * a.factorial) *
              ((d * b).factorial / b.factorial * b.factorial)) := by ring
      _ = (a + b).choose a * ((d * a).factorial * (d * b).factorial) := by
          rw [Nat.div_mul_cancel ha_dvd, Nat.div_mul_cancel hb_dvd]
  rw [← Nat.mul_dvd_mul_iff_right (Nat.factorial_pos (a + b)), hLHS, Nat.div_mul_cancel hab_dvd]

private lemma two_block_even_dvd_iff {d m : ℕ} (hd : 1 ≤ d) :
    ((d * m).factorial / (d.factorial ^ m * m.factorial)) *
        ((d * m).factorial / (d.factorial ^ m * m.factorial)) ∣
        ((d * (2 * m)).factorial / (d.factorial ^ (2 * m) * (2 * m).factorial)) ↔
      (2 * m).choose m ∣ (2 * d * m).choose (d * m) := by
  rw [show 2 * m = m + m by ring, two_block_div_dvd_iff_mul_choose hd]
  have hch := Nat.choose_mul_factorial_mul_factorial
    (Nat.mul_le_mul_left d (by omega : m ≤ m + m))
  rw [← Nat.mul_sub_left_distrib, show m + m - m = m by omega, mul_assoc] at hch
  have hpos : 0 < (d * m).factorial * (d * m).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  rw [← hch, Nat.mul_dvd_mul_iff_right hpos, show d * (m + m) = 2 * d * m by ring,
    show m + m = 2 * m by ring]

private lemma factorial_mul_prod_Icc (a r : ℕ) :
    a.factorial * ∏ s ∈ Finset.Icc 1 r, (a + s) = (a + r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ r + 1), ← mul_assoc, ih,
      ← add_assoc, Nat.factorial_succ]
    ring

private lemma two_block_odd_dvd_iff {d m : ℕ} (hd : 1 ≤ d) :
    ((d * m).factorial / (d.factorial ^ m * m.factorial)) *
        ((d * (m + 1)).factorial / (d.factorial ^ (m + 1) * (m + 1).factorial)) ∣
        ((d * (2 * m + 1)).factorial / (d.factorial ^ (2 * m + 1) * (2 * m + 1).factorial)) ↔
      (2 * m).choose m * ∏ s ∈ Finset.Icc 1 (d - 1), (d * m + s) ∣
        (2 * d * m).choose (d * m) * ∏ s ∈ Finset.Icc 1 (d - 1), (2 * d * m + s) := by
  rw [show 2 * m + 1 = m + (m + 1) by ring, two_block_div_dvd_iff_mul_choose hd]
  have hch_m : (m + (m + 1)).choose m * (m + 1) = (2 * m + 1) * (2 * m).choose m := by
    have h1 := Nat.add_one_mul_choose_eq (2 * m) m
    have h2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      have hsym := Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)
      rw [show 2 * m + 1 - (m + 1) = m by omega] at hsym
      exact hsym.symm
    rw [show m + (m + 1) = 2 * m + 1 by ring, ← h2, ← h1]
  have hfac_step (a : ℕ) : (a + d).factorial =
      (a + d) * a.factorial * ∏ s ∈ Finset.Icc 1 (d - 1), (a + s) := by
    have h := factorial_mul_prod_Icc a d
    rw [show d = (d - 1) + 1 by omega, Finset.prod_Icc_succ_top (by omega : 1 ≤ (d - 1) + 1),
      show d - 1 + 1 = d by omega] at h
    rw [← h]; ring
  have hfac1 : (d * (m + 1)).factorial =
      d * (m + 1) * (d * m).factorial * ∏ s ∈ Finset.Icc 1 (d - 1), (d * m + s) := by
    simpa [show d * m + d = d * (m + 1) by ring] using hfac_step (d * m)
  have hfac2 : (d * (m + (m + 1))).factorial =
      d * (2 * m + 1) * (2 * d * m).factorial * ∏ s ∈ Finset.Icc 1 (d - 1), (2 * d * m + s) := by
    have h := hfac_step (2 * d * m)
    rw [show 2 * d * m + d = d * (2 * m + 1) by ring] at h
    rwa [show m + (m + 1) = 2 * m + 1 by ring]
  have hch_d : (2 * d * m).choose (d * m) * ((d * m).factorial * (d * m).factorial) =
      (2 * d * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show d * m ≤ 2 * d * m by nlinarith)
    rw [show 2 * d * m - d * m = d * m by
      rw [show 2 * d * m = d * m + d * m by ring, Nat.add_sub_cancel], mul_assoc] at h
    exact h
  let C : ℕ := d * (2 * m + 1) * ((d * m).factorial * (d * m).factorial)
  have hC_pos : 0 < C :=
    Nat.mul_pos (Nat.mul_pos hd (by omega))
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hLHS : (m + (m + 1)).choose m * ((d * m).factorial * (d * (m + 1)).factorial) =
      C * ((2 * m).choose m * ∏ s ∈ Finset.Icc 1 (d - 1), (d * m + s)) := by
    rw [hfac1]
    calc (m + (m + 1)).choose m * ((d * m).factorial *
          (d * (m + 1) * (d * m).factorial * ∏ s ∈ Finset.Icc 1 (d - 1), (d * m + s)))
        = ((m + (m + 1)).choose m * (m + 1)) * (d * ((d * m).factorial * (d * m).factorial)) *
            ∏ s ∈ Finset.Icc 1 (d - 1), (d * m + s) := by ring
      _ = ((2 * m + 1) * (2 * m).choose m) * (d * ((d * m).factorial * (d * m).factorial)) *
            ∏ s ∈ Finset.Icc 1 (d - 1), (d * m + s) := by rw [hch_m]
      _ = C * ((2 * m).choose m * ∏ s ∈ Finset.Icc 1 (d - 1), (d * m + s)) := by dsimp [C]; ring
  have hRHS : (d * (m + (m + 1))).factorial =
      C * ((2 * d * m).choose (d * m) * ∏ s ∈ Finset.Icc 1 (d - 1), (2 * d * m + s)) := by
    rw [hfac2, ← hch_d]; dsimp [C]; ring
  rw [hLHS, hRHS, Nat.mul_dvd_mul_iff_left hC_pos]

private lemma not_dvd_of_between_mul {k a p : ℕ} (hlo : k * p < a) (hhi : a < (k + 1) * p) :
    ¬ p ∣ a := by
  rintro ⟨r, rfl⟩
  rcases lt_trichotomy r k with hlt | rfl | hgt
  · have := Nat.mul_le_mul_left p hlt.le; rw [mul_comm p k] at this; omega
  · rw [mul_comm] at hlo; omega
  · have := Nat.mul_le_mul_left p hgt; rw [mul_comm p (k + 1)] at this; omega

private lemma not_odd_two_dvd_of_prime {m : ℕ} (p : ℕ) (hp : p.Prime)
    (hm : 3 ≤ m) (hmp : m < p) (hpm : p < 2 * m) (h43 : 4 * m < 3 * p)
    (hndvd : ¬ p ∣ 4 * m + 1) :
    ¬ (2 * m + 1) * (2 * m).choose m ∣ (4 * m + 1) * (4 * m).choose (2 * m) := by
  have hp_dvd : p ∣ (2 * m + 1) * (2 * m).choose m :=
    dvd_mul_of_dvd_right (hp.dvd_choose (by omega) (by omega) (by omega)) _
  have hfac_zero : ((4 * m).choose (2 * m)).factorization p = 0 := by
    rw [show 4 * m = 2 * (2 * m) by ring, ← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) (by omega)
      (by omega)
  have hpos : (4 * m).choose (2 * m) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hp_ndvd_ch : ¬ p ∣ (4 * m).choose (2 * m) := fun hdvd ↦ by
    rw [← pow_one p] at hdvd
    have h1 := (hp.pow_dvd_iff_le_factorization hpos).mp hdvd
    omega
  exact fun h ↦ ((hp.dvd_mul.mp (dvd_trans hp_dvd h)).elim hndvd hp_ndvd_ch)

private lemma not_odd_two_dvd (m : ℕ) (hm : 3 ≤ m) :
    ¬ (2 * m + 1) * (2 * m).choose m ∣ (4 * m + 1) * (4 * m).choose (2 * m) := by
  by_cases hm15 : 15 ≤ m
  · obtain ⟨p, hp, hlo, hhi⟩ := nagura_exists_prime ((5 * m) / 3) (by omega)
    exact not_odd_two_dvd_of_prime p hp hm (by omega) (by omega) (by omega)
      (not_dvd_of_between_mul (k := 2) (by omega) (by omega))
  · by_cases hm5 : m = 5
    · subst hm5; decide
    · let p : ℕ → ℕ := fun m ↦
        if m = 3 then 5 else if m = 4 then 7 else if m ≤ 7 then 11 else
        if m ≤ 9 then 13 else if m ≤ 12 then 17 else if m = 13 then 19 else 23
      have hp : (p m).Prime := by interval_cases m <;> dsimp [p] <;> norm_num
      have h1 : m < p m := by interval_cases m <;> dsimp [p] <;> omega
      have h2 : p m < 2 * m := by interval_cases m <;> dsimp [p] <;> omega
      have h3 : 4 * m < 3 * p m := by interval_cases m <;> dsimp [p] <;> omega
      have h4 : 2 * p m < 4 * m + 1 := by interval_cases m <;> dsimp [p] <;> omega
      have h5 : 4 * m + 1 < 3 * p m := by interval_cases m <;> dsimp [p] <;> omega
      exact not_odd_two_dvd_of_prime (p m) hp hm h1 h2 h3
        (not_dvd_of_between_mul (k := 2) h4 h5)

private lemma erase_empty_of_mem_sum_eq {k n : ℕ} {p : Fin k → ℕ} (hp : ∀ i, 1 ≤ p i)
    (hsum : ∑ i, p i = n) {i₀ : Fin k} (hi₀ : p i₀ = n) :
    Finset.univ.erase i₀ = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ by
  have hne := (Finset.mem_erase.mp hj).1
  have hle := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
  have hle_j := Finset.single_le_sum (fun t _ ↦ Nat.zero_le (p t)) hj
  have := hp j
  omega

private lemma prod_dvd_two_pow_three_pow_of_le_two {ι : Type*} (s : Finset ι) {p : ι → ℕ}
    {M : ℕ} (hp1 : ∀ i ∈ s, 1 ≤ p i) (hp2 : ∀ i ∈ s, p i ≤ 2) {bound : ℕ}
    (hb : 2 * (∑ i ∈ s, (p i - 1)) ≤ ∑ i ∈ s, p i)
    (hle : 2 * bound + 1 ≥ ∑ i ∈ s, p i) (hbound : 2 ^ (∑ i ∈ s, p i) * 3 ^ bound ∣ M) :
    (∏ i ∈ s, (2 * p i).factorial / (p i).factorial) ∣ M := by
  have hterm : ∀ i ∈ s, (2 * p i).factorial / (p i).factorial = 2 ^ p i * 3 ^ (p i - 1) := by
    intro i hi
    have h1 := hp1 i hi
    have h2 := hp2 i hi
    interval_cases p i <;> decide
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum]
  refine dvd_trans (Nat.mul_dvd_mul dvd_rfl
    (pow_dvd_pow 3 (by omega : ∑ i ∈ s, (p i - 1) ≤ bound))) hbound

private lemma stronglyCosetLike_divisiblePartition_two_small {n : ℕ} (hn : n < 4 ∨ n = 5) :
    StronglyCosetLike (DivisiblePartition 2 n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [stronglyCosetLike_iff]
    intro x hx
    obtain ⟨P, rfl⟩ := DivisiblePartition.eq_coe_of_ne_bot hx
    have hP_top : P = ⊤ := by
      refine DivisibleFinpartition.ext (Finpartition.ext ?_)
      have hemp : (Finset.univ : Finset (Fin (2 * 0))) = ∅ := by simp
      rw [Finpartition.parts_eq_empty_iff.mpr hemp, Finpartition.parts_eq_empty_iff.mpr hemp]
    subst hP_top
    change #(joinIrredsBelow (DivisiblePartition 2 0) ⊤) ∣ _
    rw [joinIrredsBelow_top]
  rw [stronglyCosetLike_divisiblePartition_iff_divisibilityCond (by decide) hn_pos]
  intro k hk1 hkn p hp hsum
  have hp_le : ∀ i, p i ≤ n := fun i ↦ by
    have h1 := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (p j)) (Finset.mem_univ i)
    omega
  by_cases htop : ∃ i₀ : Fin k, p i₀ = n
  · obtain ⟨i₀, hi₀⟩ := htop
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      erase_empty_of_mem_sum_eq hp hsum hi₀, Finset.prod_empty, mul_one, hi₀]
  · have h_le_two_case : (∀ i, p i ≤ 2) →
        (∏ i, (2 * p i).factorial / (p i).factorial) ∣ (2 * n).factorial / n.factorial := by
      intro hp2
      have hhb : 2 * (∑ i, (p i - 1)) ≤ ∑ i, p i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ by have := hp i; have := hp2 i; omega
      rcases hn with hn4 | rfl
      · interval_cases n
        · exact absurd ⟨⟨0, hk1⟩, by have := hp_le ⟨0, hk1⟩; have := hp ⟨0, hk1⟩; omega⟩ htop
        · exact prod_dvd_two_pow_three_pow_of_le_two Finset.univ (fun i _ ↦ hp i)
            (fun i _ ↦ hp2 i) (bound := 1) hhb (by rw [hsum]; decide) (by rw [hsum]; decide)
        · exact prod_dvd_two_pow_three_pow_of_le_two Finset.univ (fun i _ ↦ hp i)
            (fun i _ ↦ hp2 i) (bound := 1) hhb (by rw [hsum]) (by rw [hsum]; decide)
      · exact prod_dvd_two_pow_three_pow_of_le_two Finset.univ (fun i _ ↦ hp i)
          (fun i _ ↦ hp2 i) (bound := 2) hhb (by rw [hsum]) (by rw [hsum]; decide)
    rcases hn with hn4 | rfl
    · refine h_le_two_case fun i ↦ ?_
      have h1 := hp_le i
      have h2 : p i ≠ n := fun h ↦ htop ⟨i, h⟩
      omega
    · by_cases h4 : ∃ i₀ : Fin k, p i₀ = 4
      · obtain ⟨i₀, hi₀⟩ := h4
        have hsum_r : ∑ j ∈ Finset.univ.erase i₀, p j = 1 := by
          have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀); omega
        have hne_r : (Finset.univ.erase i₀).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_r; omega
        obtain ⟨j₀, hj₀⟩ := hne_r
        have hpj₀ : p j₀ = 1 := by
          have := Finset.single_le_sum (fun t _ ↦ Nat.zero_le (p t)) hj₀
          have := hp j₀; omega
        have hrest2 : (Finset.univ.erase i₀).erase j₀ = ∅ :=
          Finset.eq_empty_of_forall_notMem fun t ht ↦ by
            have := Finset.add_sum_erase (Finset.univ.erase i₀) p hj₀
            have := Finset.single_le_sum (fun u _ ↦ Nat.zero_le (p u)) ht
            have := hp t; omega
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hj₀,
          hrest2, Finset.prod_empty, mul_one, hi₀, hpj₀]
        decide
      · by_cases h3 : ∃ i₀ : Fin k, p i₀ = 3
        · obtain ⟨i₀, hi₀⟩ := h3
          have hsum_r : ∑ j ∈ Finset.univ.erase i₀, p j = 2 := by
            have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀); omega
          have hp2_r : ∀ j ∈ Finset.univ.erase i₀, p j ≤ 2 := fun j hj ↦ by
            have := Finset.single_le_sum (fun t _ ↦ Nat.zero_le (p t)) hj; omega
          have hhb : 2 * (∑ j ∈ Finset.univ.erase i₀, (p j - 1)) ≤
              ∑ j ∈ Finset.univ.erase i₀, p j := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun j hj ↦ by have := hp j; have := hp2_r j hj; omega
          have hrest_dvd : (∏ j ∈ Finset.univ.erase i₀,
              (2 * p j).factorial / (p j).factorial) ∣ 12 :=
            prod_dvd_two_pow_three_pow_of_le_two (Finset.univ.erase i₀) (fun j _ ↦ hp j)
              hp2_r (bound := 1) hhb (by rw [hsum_r]; decide) (by rw [hsum_r]; decide)
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
          exact dvd_trans (Nat.mul_dvd_mul dvd_rfl hrest_dvd) (by decide)
        · refine h_le_two_case fun i ↦ ?_
          have h1 := hp_le i
          have h5 : p i ≠ 5 := fun h ↦ htop ⟨i, h⟩
          have h4' : p i ≠ 4 := fun h ↦ h4 ⟨i, h⟩
          have h3' : p i ≠ 3 := fun h ↦ h3 ⟨i, h⟩
          omega

/-- Complete classification of strongly coset-like $2$-divisible partition lattices
(`paper.tex:295–303`): `DivisiblePartition 2 n` is strongly coset-like if and only if
`n < 4 ∨ n = 5`. -/
theorem stronglyCosetLike_divisiblePartition_two_iff (n : ℕ) :
    StronglyCosetLike (DivisiblePartition 2 n) ↔ n < 4 ∨ n = 5 := by
  refine ⟨fun h ↦ ?_, stronglyCosetLike_divisiblePartition_two_small⟩
  rw [stronglyCosetLike_iff] at h
  by_contra hneg
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 2 ≤ m := by omega
    let P := twoBlockDivisiblePartition 2 (m + m) m (by decide) (by omega) (by omega)
    have hdiv := h (P : DivisiblePartition 2 (m + m)) WithBot.coe_ne_bot
    rw [card_joinIrredsBelow_twoBlockDivisiblePartition (by decide) (by omega) (by omega),
      card_joinIrreds_divisiblePartition (by decide) (m + m),
      show m + m - m = m by omega, ← show 2 * m = m + m by ring,
      two_block_even_dvd_iff (d := 2) (by decide), show 2 * 2 * m = 4 * m by ring] at hdiv
    exact not_choose_two_mul_dvd_four_mul m hm hdiv
  · have hm : 3 ≤ m := by omega
    let P := twoBlockDivisiblePartition 2 (2 * m + 1) m (by decide) (by omega) (by omega)
    have hdiv := h (P : DivisiblePartition 2 (2 * m + 1)) WithBot.coe_ne_bot
    rw [card_joinIrredsBelow_twoBlockDivisiblePartition (by decide) (by omega) (by omega),
      card_joinIrreds_divisiblePartition (by decide) (2 * m + 1),
      show 2 * m + 1 - m = m + 1 by omega, two_block_odd_dvd_iff (d := 2) (by decide)] at hdiv
    simp only [Nat.reduceSub, Finset.Icc_self, Finset.prod_singleton,
      show 2 * 2 * m = 4 * m by ring] at hdiv
    rw [mul_comm ((2 * m).choose m), mul_comm ((4 * m).choose (2 * m))] at hdiv
    exact not_odd_two_dvd m hm hdiv

end CaseTwoClassification

/-! ### 3. General Obstruction for $d \ge 2$ and Remark (`paper.tex:307–317`) -/

section GeneralObstruction

private lemma not_dvd_choose_of_short_interval_prime {d m p δ : ℕ}
    (hp : p.Prime) (hp2 : 2 * d * m < p ^ 2)
    (hdm_lo : δ * p < d * m) (h2dm_hi : 2 * d * m < (2 * δ + 1) * p) :
    ¬ p ∣ (2 * d * m).choose (d * m) := by
  have h2dm_pos : 0 < 2 * d * m := by
    have hδp : 0 ≤ δ * p := Nat.zero_le _
    nlinarith
  have hdm_pos : 0 < d * m := by omega
  have hlog2 : Nat.log p (2 * d * m) < 2 := Nat.log_lt_of_lt_pow h2dm_pos.ne' hp2
  have hlog1 : Nat.log p (d * m) < 2 :=
    Nat.log_lt_of_lt_pow hdm_pos.ne' (lt_of_le_of_lt (by nlinarith) hp2)
  have hfac2 : (2 * d * m).factorial.factorization p = (2 * d * m) / p := by
    rw [Nat.factorization_factorial hp hlog2, show Finset.Ico 1 2 = {1} by decide,
      Finset.sum_singleton, pow_one]
  have hfac1 : (d * m).factorial.factorization p = (d * m) / p := by
    rw [Nat.factorization_factorial hp hlog1, show Finset.Ico 1 2 = {1} by decide,
      Finset.sum_singleton, pow_one]
  have hq1 : (d * m) / p = δ := by
    refine Nat.div_eq_of_lt_le hdm_lo.le ?_
    nlinarith [hp.pos]
  have hq2 : (2 * d * m) / p = 2 * δ :=
    Nat.div_eq_of_lt_le (by linarith) h2dm_hi
  have hch_eq := Nat.choose_mul_factorial_mul_factorial (show d * m ≤ 2 * d * m by nlinarith)
  rw [show 2 * d * m - d * m = d * m by
    rw [show 2 * d * m = d * m + d * m by ring, Nat.add_sub_cancel], mul_assoc] at hch_eq
  have hch_ne : (2 * d * m).choose (d * m) ≠ 0 := (Nat.choose_pos (by nlinarith)).ne'
  have hfac_sum := congrArg (fun x ↦ x.factorization p) hch_eq
  rw [Nat.factorization_mul hch_ne
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)),
    Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.coe_add, Pi.add_apply, hfac1, hfac2, hq1, hq2] at hfac_sum
  have hch_zero : ((2 * d * m).choose (d * m)).factorization p = 0 := by omega
  intro hdvd
  rw [← pow_one p] at hdvd
  have h1 := (hp.pow_dvd_iff_le_factorization hch_ne).mp hdvd
  omega

/-- General non-coset-likeness theorem (`paper.tex:307–315`): for every
`d ≥ 2`, there exists `N` such that `DivisiblePartition d n` is not strongly coset-like for any
`n ≥ N`. -/
theorem exists_not_stronglyCosetLike_divisiblePartition (d : ℕ) (hd : 2 ≤ d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ StronglyCosetLike (DivisiblePartition d n) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · refine ⟨6, fun n hn h ↦ ?_⟩
    rcases (stronglyCosetLike_divisiblePartition_two_iff n).mp h with hlt | rfl <;> omega
  · let δ : ℕ := if Even d then d / 2 else (d + 1) / 2
    have hδ_ge : 2 ≤ δ := by
      dsimp [δ]; split_ifs with he
      · obtain ⟨k, rfl⟩ := he; omega
      · omega
    have h2δ_lo : d ≤ 2 * δ := by
      dsimp [δ]; split_ifs with he
      · obtain ⟨k, rfl⟩ := he; omega
      · omega
    have h2δ_hi : 2 * δ ≤ d + 1 := by
      dsimp [δ]; split_ifs with he
      · obtain ⟨k, rfl⟩ := he; omega
      · omega
    have h2δ_lt_2d : 2 * δ + 2 ≤ 2 * d := by omega
    let ε : ℝ := 1 / (4 * (δ : ℝ))
    obtain ⟨X₀, -, hPNT⟩ := exists_prime_between_mul_one_add (by positivity : 0 < ε)
    let M : ℕ := max (2 * d + 1) (Nat.ceil X₀)
    refine ⟨2 * M, fun n hn hSCL ↦ ?_⟩
    rw [stronglyCosetLike_iff] at hSCL
    let m : ℕ := n / 2
    have hm_ge_M : M ≤ m := by omega
    have hm_2d : 2 * d < m := by have := le_max_left (2 * d + 1) (Nat.ceil X₀); omega
    have hm_X₀ : X₀ ≤ (m : ℝ) := by
      have hceil : X₀ ≤ (Nat.ceil X₀ : ℝ) := Nat.le_ceil X₀
      have hle : (Nat.ceil X₀ : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (le_max_right (2 * d + 1) (Nat.ceil X₀)).trans hm_ge_M
      exact hceil.trans hle
    let x : ℝ := (2 * (d : ℝ) * (m : ℝ)) / (2 * (δ : ℝ) + 1 / 2)
    have hden_pos : (0 : ℝ) < 2 * (δ : ℝ) + 1 / 2 := by positivity
    have hx_ge_m : (m : ℝ) ≤ x := by
      have h1 : (2 * δ + 2 : ℝ) ≤ 2 * d := by exact_mod_cast h2δ_lt_2d
      dsimp only [x]
      rw [le_div_iff₀ hden_pos]
      nlinarith
    obtain ⟨p, hp, hxp_lo, hxp_hi⟩ := hPNT x (hm_X₀.trans hx_ge_m)
    have hx_one_add : (1 + ε) * x = ((d : ℝ) * (m : ℝ)) / (δ : ℝ) := by
      have hδ_ne : (δ : ℝ) ≠ 0 := by positivity
      have hden_ne : (2 * (δ : ℝ) + 1 / 2) ≠ 0 := hden_pos.ne'
      dsimp only [ε, x]; field_simp; ring
    rw [hx_one_add] at hxp_hi
    have hmp : m < p := by exact_mod_cast lt_of_le_of_lt hx_ge_m hxp_lo
    have hpm : p < 2 * m := by
      have hδ_pos' : (0 : ℝ) < (δ : ℝ) := by positivity
      have h1 : ((d : ℝ) * (m : ℝ)) / (δ : ℝ) ≤ 2 * (m : ℝ) := by
        rw [div_le_iff₀ hδ_pos']
        have : (d : ℝ) ≤ 2 * (δ : ℝ) := by exact_mod_cast h2δ_lo
        nlinarith
      exact_mod_cast lt_of_lt_of_le hxp_hi h1
    have hp2 : 2 * d * m < p ^ 2 := by nlinarith
    have hdm_lo : δ * p < d * m := by
      have hδ_pos' : (0 : ℝ) < (δ : ℝ) := by positivity
      have h1 : (p : ℝ) * (δ : ℝ) < (d : ℝ) * (m : ℝ) := (lt_div_iff₀ hδ_pos').mp hxp_hi
      exact_mod_cast (by linarith : (δ : ℝ) * p < (d : ℝ) * m)
    have h2dm_real : 2 * (d : ℝ) * (m : ℝ) < (2 * (δ : ℝ) + 1 / 2) * (p : ℝ) := by
      dsimp only [x] at hxp_lo
      linarith [(div_lt_iff₀ hden_pos).mp hxp_lo]
    have h2dm_hi : 2 * d * m < (2 * δ + 1) * p := by
      have : 2 * (d : ℝ) * (m : ℝ) < (2 * (δ : ℝ) + 1) * (p : ℝ) := by
        nlinarith [show (0 : ℝ) < p from Nat.cast_pos.mpr hp.pos]
      exact_mod_cast this
    have hp_dvd_m : p ∣ (2 * m).choose m := hp.dvd_choose (by omega) (by omega) (by omega)
    have hp_ndvd_dm : ¬ p ∣ (2 * d * m).choose (d * m) :=
      not_dvd_choose_of_short_interval_prime hp hp2 hdm_lo h2dm_hi
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have hn_eq : n = 2 * m := by omega
      rw [hn_eq] at hSCL
      let P := twoBlockDivisiblePartition d (2 * m) m (by omega) (by omega) (by omega)
      have hdiv := hSCL (P : DivisiblePartition d (2 * m)) WithBot.coe_ne_bot
      rw [card_joinIrredsBelow_twoBlockDivisiblePartition (by omega) (by omega) (by omega),
        card_joinIrreds_divisiblePartition (by omega) (2 * m),
        show 2 * m - m = m by omega, two_block_even_dvd_iff (by omega)] at hdiv
      exact hp_ndvd_dm (dvd_trans hp_dvd_m hdiv)
    · have hn_eq : n = 2 * m + 1 := by omega
      rw [hn_eq] at hSCL
      let P := twoBlockDivisiblePartition d (2 * m + 1) m (by omega) (by omega) (by omega)
      have hdiv := hSCL (P : DivisiblePartition d (2 * m + 1)) WithBot.coe_ne_bot
      rw [card_joinIrredsBelow_twoBlockDivisiblePartition (by omega) (by omega) (by omega),
        card_joinIrreds_divisiblePartition (by omega) (2 * m + 1),
        show 2 * m + 1 - m = m + 1 by omega, two_block_odd_dvd_iff (by omega)] at hdiv
      have hp_ndvd_prod : ¬ p ∣ ∏ s ∈ Finset.Icc 1 (d - 1), (2 * d * m + s) := by
        refine Finset.prod_induction (fun s ↦ 2 * d * m + s) (fun x ↦ ¬ p ∣ x)
          (fun _ _ ha hb h ↦ (hp.dvd_mul.mp h).elim ha hb) hp.not_dvd_one fun s hs ↦ ?_
        have hs' := Finset.mem_Icc.mp hs
        have h2dp : 2 * (d : ℝ) < (p : ℝ) := by exact_mod_cast lt_trans hm_2d hmp
        have hs_hi : 2 * d * m + s < (2 * δ + 1) * p := by
          have : (2 * (d : ℝ) * m + (s : ℝ)) < (2 * (δ : ℝ) + 1) * p := by
            have hs_le : (s : ℝ) ≤ d := by exact_mod_cast (by omega : s ≤ d)
            linarith
          exact_mod_cast this
        exact not_dvd_of_between_mul (k := 2 * δ) (by nlinarith : 2 * δ * p < 2 * d * m + s)
          hs_hi
      have hp_ndvd_rhs : ¬ p ∣ (2 * d * m).choose (d * m) *
          ∏ s ∈ Finset.Icc 1 (d - 1), (2 * d * m + s) := fun hdvd ↦
        (hp.dvd_mul.mp hdvd).elim hp_ndvd_dm hp_ndvd_prod
      exact hp_ndvd_rhs (dvd_trans (dvd_mul_of_dvd_left hp_dvd_m _) hdiv)

/-- Negative answer to the divisibility question of Section 5.2 (`paper.tex:279, 307–315`):
for every `d ≥ 2`, `DivisiblePartitionDivisibilityQuestion d` is false. -/
theorem not_divisiblePartitionDivisibilityQuestion (d : ℕ) (hd : 2 ≤ d) :
    ¬ DivisiblePartitionDivisibilityQuestion d := by
  intro hQ
  obtain ⟨N, hN⟩ := exists_not_stronglyCosetLike_divisiblePartition d hd
  let n := max N 1
  have hSCL := (stronglyCosetLike_divisiblePartition_iff_divisibilityCond hd
    (le_max_right N 1)).mpr (hQ n (le_max_right N 1))
  exact hN n (le_max_left N 1) hSCL

private lemma prod_Ico_sub_mul_factorial (M : ℕ) :
    ∀ r : ℕ, 1 ≤ r → r ≤ M →
      (M - r).factorial * ∏ s ∈ Finset.Ico 1 r, (M - s) = (M - 1).factorial
  | 0, hr, _ => by omega
  | 1, _, _ => by simp
  | r + 2, _, hrM => by
    have ih := prod_Ico_sub_mul_factorial M (r + 1) (by omega) (by omega)
    calc (M - (r + 2)).factorial * ∏ s ∈ Finset.Ico 1 (r + 2), (M - s)
        = (M - (r + 2)).factorial *
            ((∏ s ∈ Finset.Ico 1 (r + 1), (M - s)) * (M - (r + 1))) := by
          rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ r + 1)]
      _ = ((M - (r + 2) + 1) * (M - (r + 2)).factorial) *
            ∏ s ∈ Finset.Ico 1 (r + 1), (M - s) := by
          rw [show M - (r + 2) + 1 = M - (r + 1) by omega]; ring
      _ = (M - (r + 1)).factorial * ∏ s ∈ Finset.Ico 1 (r + 1), (M - s) := by
          rw [show M - (r + 1) = M - (r + 2) + 1 by omega, Nat.factorial_succ]
      _ = (M - 1).factorial := ih

/-- Remark (`paper.tex:317`): `(d - 1)!` divides the product of the `d - 1` consecutive integers
`∏ s ∈ Finset.Ico 1 d, (d * n - s)`. -/
theorem dvd_prod_Ico_consecutive (d n : ℕ) :
    (d - 1).factorial ∣ ∏ s ∈ Finset.Ico 1 d, (d * n - s) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd2
    · simp
    · exact dvd_trans (dvd_zero _) (Finset.dvd_prod_of_mem _ (Finset.mem_Ico.mpr ⟨le_rfl, hd2⟩))
  · have hdn : d ≤ d * n := Nat.le_mul_of_pos_right d hn
    have hprod := prod_Ico_sub_mul_factorial (d * n) d hd hdn
    have hch := Nat.choose_mul_factorial_mul_factorial (show d - 1 ≤ d * n - 1 by omega)
    rw [show d * n - 1 - (d - 1) = d * n - d by omega] at hch
    rw [← hch, mul_comm (_ * _) _,
      Nat.mul_left_cancel_iff (Nat.factorial_pos (d * n - d))] at hprod
    exact ⟨(d * n - 1).choose (d - 1), by rw [hprod, mul_comm]⟩

/-- Remark (`paper.tex:317`): for `2 ≤ d` and `2 ≤ n`, the singleton-block coatom `P₀'` with
block sizes `d` and `d * (n - 1)` satisfies `|J_{P₀'}| ∣ |J|`. -/
theorem card_joinIrredsBelow_singletonBlock_dvd {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    #(joinIrredsBelow (DivisiblePartition d n)
        (twoBlockDivisiblePartition d n 1 (by omega) le_rfl (by omega) :
          DivisiblePartition d n)) ∣ #(joinIrreds (DivisiblePartition d n)) := by
  have h_iff := two_block_div_dvd_iff_mul_choose (d := d) (a := 1) (b := n - 1) (by omega)
  rw [show 1 + (n - 1) = n by omega] at h_iff
  rw [card_joinIrredsBelow_twoBlockDivisiblePartition hd le_rfl (by omega),
    card_joinIrreds_divisiblePartition hd n, h_iff, Nat.choose_one_right, mul_one]
  have hd_fac : d.factorial = d * (d - 1).factorial := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.factorial_succ, show d - 1 + 1 = d by omega]
  have hdn_pos : 1 ≤ d * n := by nlinarith
  have hdn_fac : (d * n).factorial =
      d * n * (d * (n - 1)).factorial * ∏ s ∈ Finset.Ico 1 d, (d * n - s) := by
    have h := prod_Ico_sub_mul_factorial (d * n) d (by omega) (Nat.le_mul_of_pos_right d (by omega))
    rw [show d * n - d = d * (n - 1) by rw [Nat.mul_sub_left_distrib, mul_one]] at h
    conv_lhs =>
      rw [show d * n = (d * n - 1) + 1 by omega, Nat.factorial_succ,
        show d * n - 1 + 1 = d * n by omega, ← h]
    ring
  rw [hd_fac, hdn_fac]
  calc n * (d * (d - 1).factorial * (d * (n - 1)).factorial)
      = (d * n * (d * (n - 1)).factorial) * (d - 1).factorial := by ring
    _ ∣ (d * n * (d * (n - 1)).factorial) * ∏ s ∈ Finset.Ico 1 d, (d * n - s) :=
        Nat.mul_dvd_mul_left _ (dvd_prod_Ico_consecutive d n)

end GeneralObstruction

/-! ### 4. Concrete Non-Vacuity Witnesses (`DivisiblePartition 2 3`, `2 4`, and `2 5`) -/

section NonVacuityWitnesses

/-- Concrete join-irreducible cardinality witness: `|J(Π_6^2)| = 15`. -/
theorem card_joinIrreds_divisiblePartition_two_three :
    #(joinIrreds (DivisiblePartition 2 3)) = 15 := by
  rw [card_joinIrreds_divisiblePartition (by decide) 3]
  decide

/-- Concrete join-irreducible cardinality witness: `|J(Π_8^2)| = 105`. -/
theorem card_joinIrreds_divisiblePartition_two_four :
    #(joinIrreds (DivisiblePartition 2 4)) = 105 := by
  rw [card_joinIrreds_divisiblePartition (by decide) 4]
  decide

/-- Concrete positive witness: `DivisiblePartition 2 3` is strongly coset-like. -/
theorem stronglyCosetLike_divisiblePartition_two_three :
    StronglyCosetLike (DivisiblePartition 2 3) :=
  (stronglyCosetLike_divisiblePartition_two_iff 3).mpr (Or.inl (by decide))

/-- Concrete positive witness: `DivisiblePartition 2 5` is strongly coset-like, refuting the
`N = 4` threshold remark in `paper.tex:312` (`N = 6` is sharp). -/
theorem stronglyCosetLike_divisiblePartition_two_five :
    StronglyCosetLike (DivisiblePartition 2 5) :=
  (stronglyCosetLike_divisiblePartition_two_iff 5).mpr (Or.inr rfl)

/-- Concrete negative witness: `DivisiblePartition 2 4` is not strongly coset-like. -/
theorem not_stronglyCosetLike_divisiblePartition_two_four :
    ¬ StronglyCosetLike (DivisiblePartition 2 4) :=
  mt (stronglyCosetLike_divisiblePartition_two_iff 4).mp (by decide)

end NonVacuityWitnesses

end

end Papers.arxiv_2112_13766
