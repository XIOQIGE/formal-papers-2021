module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaya Lakein, Anne Larsen, "A Proof of
   Merca's Conjectures on Sums of Odd Divisor Functions", arXiv:2107.07637,
   https://arxiv.org/abs/2107.07637. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2107_07637.Defs

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Instances.Discrete

/-!
# Necessity Proofs for Merca's Conjectures (`arxiv-2107.07637`)

Formalization of the necessity directions for the three congruence conjectures in Kaya Lakein
and Anne Larsen, *A Proof of Merca's Conjectures on Sums of Odd Divisor Functions*
(`arXiv:2107.07637`), together with the $m = 1$ counterexamples to the unrestricted
positive-integer reading of congruences (3) and (4). All results are proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2107_07637.dvd_six_of_holdsCongruenceTwo`,
  `Papers.arxiv_2107_07637.holdsCongruenceTwo_mem_of_two_le`,
  `Papers.arxiv_2107_07637.holdsCongruenceTwo_mem`,
  `Papers.arxiv_2107_07637.holdsCongruenceTwo_one`:
  necessity of $m \in \{2, 3, 6\}$ for $m \ge 2$ in Congruence (3) via $n = 3$, plus the
  trivial $m = 1$ instance.
* `Papers.arxiv_2107_07637.dvd_four_of_holdsCongruenceThree`,
  `Papers.arxiv_2107_07637.holdsCongruenceThree_mem_of_two_le`,
  `Papers.arxiv_2107_07637.holdsCongruenceThree_mem`,
  `Papers.arxiv_2107_07637.holdsCongruenceThree_one`:
  necessity of $m \in \{2, 4\}$ for $m \ge 2$ in Congruence (4) via $n = 3$, plus the
  trivial $m = 1$ instance.
* `Papers.arxiv_2107_07637.repFinsetA`, `Papers.arxiv_2107_07637.repFinsetB`,
  `Papers.arxiv_2107_07637.repCountA`, `Papers.arxiv_2107_07637.repCountB`:
  representation sets $A_m(n)$ and $B_m(n)$ and their cardinalities $a_m(n), b_m(n)$.
* `Papers.arxiv_2107_07637.sigOddSeriesModTwo`,
  `Papers.arxiv_2107_07637.sqPlusDoubleSqSeriesModTwo`,
  `Papers.arxiv_2107_07637.sigOddSeriesModTwo_eq`,
  `Papers.arxiv_2107_07637.tsum_sigOdd_sub_genPolygonal_modEq_two_repCount`:
  mod-2 power series identity in $(\mathbb{Z}/2\mathbb{Z})\llbracket X\rrbracket$ and the
  convolution parity congruence $\sum_k \sigma_{\mathrm{odd}}(n - P_m(k)) \equiv a_m(n) + b_m(n)$.
* `Papers.arxiv_2107_07637.not_holdsCongruenceOne_zero`,
  `Papers.arxiv_2107_07637.not_holdsCongruenceOne_of_seven_le`,
  `Papers.arxiv_2107_07637.not_holdsCongruenceOne_three`,
  `Papers.arxiv_2107_07637.not_holdsCongruenceOne_four`,
  `Papers.arxiv_2107_07637.holdsCongruenceOne_mem`:
  necessity of $m \in \{5, 6\}$ in Congruence (2).

## Source correspondence

* `main.tex` (`arXiv:2107.07637`):
  * Proof of (ii), lines 178–182: `three_ne_genPolygonal_five`,
    `tsum_sigOdd_three_sub_genPolygonal_five`, `dvd_six_of_holdsCongruenceTwo`,
    `holdsCongruenceTwo_mem_of_two_le`.
  * Proof of (iii), lines 184–188: `tsum_signed_sigOdd_three_sub_genPolygonal_five`,
    `dvd_four_of_holdsCongruenceThree`, `holdsCongruenceThree_mem_of_two_le`.
  * Proof of (i), lines 190–225: `sigOddSeriesModTwo_eq`,
    `tsum_sigOdd_sub_genPolygonal_modEq_two_repCount`, `not_holdsCongruenceOne_of_seven_le`,
    `not_holdsCongruenceOne_three`, `not_holdsCongruenceOne_four`, `holdsCongruenceOne_mem`.
-/

public section

namespace Papers.arxiv_2107_07637

open PaperLib

/-! ### Necessity for `HoldsCongruenceTwo` -/

/-- $3$ is not a generalized pentagonal number $P_5(j)$ for any $j \in \mathbb{Z}$. -/
theorem three_ne_genPolygonal_five (j : ℤ) : (3 : ℤ) ≠ Nat.genPolygonal 5 j := by
  intro hj
  have h2 := Nat.two_mul_genPolygonal 5 j
  rw [← hj] at h2
  push_cast at h2
  by_cases hle : j ≤ -2
  · nlinarith
  · by_cases hge : 3 ≤ j
    · nlinarith
    · have hjlo : -1 ≤ j := by omega
      have hjhi : j ≤ 2 := by omega
      interval_cases j <;> omega

private lemma four_le_genPolygonal_five_of_not_mem {k : ℤ}
    (hk : k ∉ ({-1, 0, 1} : Finset ℤ)) : (4 : ℤ) ≤ Nat.genPolygonal 5 k := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have h2 := Nat.two_mul_genPolygonal 5 k
  push_cast at h2
  have hcases : k ≤ -2 ∨ 2 ≤ k := by omega
  rcases hcases with hle | hge <;> nlinarith

/-- Evaluation $\sum_{k=-\infty}^{\infty} \sigma_{\mathrm{odd}}(3 - P_5(k)) = 6$. -/
theorem tsum_sigOdd_three_sub_genPolygonal_five :
    (∑' k : ℤ, sigOdd ((3 : ℤ) - Nat.genPolygonal 5 k)) = 6 := by
  have h3 : (3 : ℤ) = ((3 : ℕ) : ℤ) := rfl
  rw [h3, tsum_sigOdd_sub_genPolygonal_eq_sum (by decide : 3 ≤ 5) 3]
  simp only [Nat.cast_ofNat]
  have hsub : ({-1, 0, 1} : Finset ℤ) ⊆ Finset.Icc (-((3 : ℤ) + 5)) ((3 : ℤ) + 5) := by
    decide
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [Nat.genPolygonal_neg_one, Nat.genPolygonal_zero, Nat.genPolygonal_one]
    norm_num [sigOdd_one, sigOdd_three, sigOdd_two]
  · intro k _ hk
    exact sigOdd_of_nonpos (by linarith [four_le_genPolygonal_five_of_not_mem hk])

/-- Any modulus $m$ satisfying `HoldsCongruenceTwo m` must divide $6$. -/
theorem dvd_six_of_holdsCongruenceTwo {m : ℕ} (hm : HoldsCongruenceTwo m) : m ∣ 6 := by
  rw [holdsCongruenceTwo_iff] at hm
  have h3 := (hm 3 (by decide)).2.2 (fun ⟨j, hj⟩ ↦ three_ne_genPolygonal_five j hj)
  simp only [Nat.cast_ofNat] at h3
  rw [tsum_sigOdd_three_sub_genPolygonal_five] at h3
  exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp h3)

/-- For $m \ge 2$, `HoldsCongruenceTwo m` implies $m \in \{2, 3, 6\}$. -/
theorem holdsCongruenceTwo_mem_of_two_le {m : ℕ} (hm2 : 2 ≤ m) (hm : HoldsCongruenceTwo m) :
    m = 2 ∨ m = 3 ∨ m = 6 := by
  have hdvd := dvd_six_of_holdsCongruenceTwo hm
  have hm6 : m ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases m <;> simp_all

/-- Every $m \in \mathbb{N}$ satisfying `HoldsCongruenceTwo m` lies in $\{1, 2, 3, 6\}$. -/
theorem holdsCongruenceTwo_mem {m : ℕ} (hm : HoldsCongruenceTwo m) :
    m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 := by
  have hdvd := dvd_six_of_holdsCongruenceTwo hm
  have hm6 : m ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases m <;> simp_all

/-- `HoldsCongruenceTwo 1` holds trivially because every integer congruence holds modulo $1$. -/
theorem holdsCongruenceTwo_one : HoldsCongruenceTwo 1 := by
  rw [holdsCongruenceTwo_iff]
  intro n _
  refine ⟨summable_sigOdd_sub_genPolygonal (by decide : 3 ≤ 5) n, ?_, ?_⟩
  · intro _
    rw [Nat.cast_one]
    exact Int.modEq_one
  · intro _
    rw [Nat.cast_one]
    exact Int.modEq_one

/-! ### Necessity for `HoldsCongruenceThree` -/

/-- Evaluation
$\sum_{k=-\infty}^{\infty} (-1)^{P_3(-k)} \sigma_{\mathrm{odd}}(3 - P_5(k)) = 4$. -/
theorem tsum_signed_sigOdd_three_sub_genPolygonal_five :
    (∑' k : ℤ,
      (Int.negOnePow (Nat.genPolygonal 3 (-k)) : ℤ) *
        sigOdd ((3 : ℤ) - Nat.genPolygonal 5 k)) = 4 := by
  have h3 : (3 : ℤ) = ((3 : ℕ) : ℤ) := rfl
  rw [h3, tsum_signed_sigOdd_sub_genPolygonal_five_eq_sum 3]
  simp only [Nat.cast_ofNat]
  have hsub : ({-1, 0, 1} : Finset ℤ) ⊆ Finset.Icc (-((3 : ℤ) + 5)) ((3 : ℤ) + 5) := by
    decide
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [Nat.genPolygonal_neg_one, Nat.genPolygonal_zero, Nat.genPolygonal_one]
    have hp1 : Nat.genPolygonal 3 (-(-1 : ℤ)) = 1 := by
      rw [neg_neg, Nat.genPolygonal_one]
    have hp0 : Nat.genPolygonal 3 (-0) = 0 := by
      rw [neg_zero, Nat.genPolygonal_zero]
    have hpm1 : Nat.genPolygonal 3 (-1) = 0 := by
      rw [Nat.genPolygonal_neg_one]
      norm_num
    rw [hp1, hp0, hpm1]
    norm_num [sigOdd_one, sigOdd_three, sigOdd_two]
  · intro k _ hk
    rw [sigOdd_of_nonpos (by linarith [four_le_genPolygonal_five_of_not_mem hk]), mul_zero]

/-- Any modulus $m$ satisfying `HoldsCongruenceThree m` must divide $4$. -/
theorem dvd_four_of_holdsCongruenceThree {m : ℕ} (hm : HoldsCongruenceThree m) : m ∣ 4 := by
  rw [holdsCongruenceThree_iff] at hm
  have h3 := (hm 3 (by decide)).2.2 (fun ⟨j, hj⟩ ↦ three_ne_genPolygonal_five j hj)
  simp only [Nat.cast_ofNat] at h3
  rw [tsum_signed_sigOdd_three_sub_genPolygonal_five] at h3
  exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp h3)

/-- For $m \ge 2$, `HoldsCongruenceThree m` implies $m \in \{2, 4\}$. -/
theorem holdsCongruenceThree_mem_of_two_le {m : ℕ} (hm2 : 2 ≤ m) (hm : HoldsCongruenceThree m) :
    m = 2 ∨ m = 4 := by
  have hdvd := dvd_four_of_holdsCongruenceThree hm
  have hm4 : m ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases m <;> simp_all

/-- Every $m \in \mathbb{N}$ satisfying `HoldsCongruenceThree m` lies in $\{1, 2, 4\}$. -/
theorem holdsCongruenceThree_mem {m : ℕ} (hm : HoldsCongruenceThree m) :
    m = 1 ∨ m = 2 ∨ m = 4 := by
  have hdvd := dvd_four_of_holdsCongruenceThree hm
  have hm4 : m ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases m <;> simp_all

/-- `HoldsCongruenceThree 1` holds trivially because every integer congruence holds modulo $1$. -/
theorem holdsCongruenceThree_one : HoldsCongruenceThree 1 := by
  rw [holdsCongruenceThree_iff]
  intro n _
  refine ⟨summable_signed_sigOdd_sub_genPolygonal_five n, ?_, ?_⟩
  · intro _ _
    rw [Nat.cast_one]
    exact Int.modEq_one
  · intro _
    rw [Nat.cast_one]
    exact Int.modEq_one

/-! ### Necessity for `HoldsCongruenceOne` -/

/-- For $m = 0$ and $n \ge 1$, the series
$\sum_{k=-\infty}^{\infty} \sigma_{\mathrm{odd}}(n - P_0(k))$ diverges. -/
theorem not_summable_sigOdd_sub_genPolygonal_zero {n : ℕ} (hn : 0 < n) :
    ¬ Summable (fun k : ℤ ↦ sigOdd ((n : ℤ) - Nat.genPolygonal 0 k)) := by
  intro hsum
  have hfin : {k : ℤ | sigOdd ((n : ℤ) - Nat.genPolygonal 0 k) ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp <| hsum.tendsto_cofinite_zero <|
      (isOpen_discrete ({0} : Set ℤ)).mem_nhds (Set.mem_singleton 0)
  have hsub : Set.Ici (2 : ℤ) ⊆ {k : ℤ | sigOdd ((n : ℤ) - Nat.genPolygonal 0 k) ≠ 0} := by
    intro k hk
    simp only [Set.mem_Ici] at hk
    have h2p := Nat.two_mul_genPolygonal 0 k
    push_cast at h2p
    have hpnonpos : Nat.genPolygonal 0 k ≤ 0 := by nlinarith
    have hpos : 0 < sigOdd ((n : ℤ) - Nat.genPolygonal 0 k) :=
      sigOdd_pos_iff.mpr (by omega)
    exact hpos.ne'
  exact Set.Ici_infinite (2 : ℤ) (hfin.subset hsub)

/-- `HoldsCongruenceOne 0` fails because the defining series diverges. -/
theorem not_holdsCongruenceOne_zero : ¬ HoldsCongruenceOne 0 := by
  intro h
  rw [holdsCongruenceOne_iff] at h
  exact not_summable_sigOdd_sub_genPolygonal_zero Nat.one_pos (h 1 Nat.one_pos).1

/-- Finite representation set
$A_m(n) = \{(\ell, k) \in \mathbb{Z}^+ \times \mathbb{Z} : \ell^2 + P_m(k) = n\}$
bounded via $|\ell| \le n$ and $|k| \le n + m$. -/
def repFinsetA (m n : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m)).filter
    fun p ↦ (p.1 : ℤ) ^ 2 + Nat.genPolygonal m p.2 = (n : ℤ)

/-- Defining formula for `repFinsetA`. -/
theorem repFinsetA_def (m n : ℕ) :
    repFinsetA m n =
      (Finset.Icc 1 n ×ˢ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m)).filter
        fun p ↦ (p.1 : ℤ) ^ 2 + Nat.genPolygonal m p.2 = (n : ℤ) := (rfl)

/-- Finite representation set
$B_m(n) = \{(\ell, k) \in \mathbb{Z}^+ \times \mathbb{Z} : 2\ell^2 + P_m(k) = n\}$
bounded via $|\ell| \le n$ and $|k| \le n + m$. -/
def repFinsetB (m n : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m)).filter
    fun p ↦ 2 * (p.1 : ℤ) ^ 2 + Nat.genPolygonal m p.2 = (n : ℤ)

/-- Defining formula for `repFinsetB`. -/
theorem repFinsetB_def (m n : ℕ) :
    repFinsetB m n =
      (Finset.Icc 1 n ×ˢ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m)).filter
        fun p ↦ 2 * (p.1 : ℤ) ^ 2 + Nat.genPolygonal m p.2 = (n : ℤ) := (rfl)

/-- Cardinality $a_m(n) = |A_m(n)|$. -/
def repCountA (m n : ℕ) : ℕ := (repFinsetA m n).card

/-- Defining formula for `repCountA`. -/
theorem repCountA_def (m n : ℕ) : repCountA m n = (repFinsetA m n).card := (rfl)

/-- Cardinality $b_m(n) = |B_m(n)|$. -/
def repCountB (m n : ℕ) : ℕ := (repFinsetB m n).card

/-- Defining formula for `repCountB`. -/
theorem repCountB_def (m n : ℕ) : repCountB m n = (repFinsetB m n).card := (rfl)

private lemma mem_Icc_of_genPolygonal_le {m : ℕ} (hm : 3 ≤ m) {n : ℕ} {k : ℤ}
    (hk : Nat.genPolygonal m k ≤ (n : ℤ)) :
    k ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m) := by
  rw [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · by_contra hlt
    exact absurd (genPolygonal_gt_of_lt_neg_of_ge_three hm n (not_le.mp hlt)) (not_lt.mpr hk)
  · by_contra hlt
    exact absurd (genPolygonal_gt_of_gt_of_ge_three hm n (not_le.mp hlt)) (not_lt.mpr hk)

/-- Membership characterization for `repFinsetA` when $m \ge 3$. -/
@[simp, grind =]
theorem mem_repFinsetA {m : ℕ} (hm : 3 ≤ m) {n : ℕ} {p : ℕ × ℤ} :
    p ∈ repFinsetA m n ↔ 1 ≤ p.1 ∧ (p.1 : ℤ) ^ 2 + Nat.genPolygonal m p.2 = (n : ℤ) := by
  rw [repFinsetA_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hl1, _⟩, _⟩, heq⟩; exact ⟨hl1, heq⟩
  · rintro ⟨hl1, heq⟩
    have hnonneg : 0 ≤ Nat.genPolygonal m p.2 := Nat.genPolygonal_nonneg hm p.2
    have hsq : p.1 ^ 2 ≤ n := by nlinarith
    exact ⟨⟨⟨hl1, le_trans (by nlinarith) hsq⟩,
      mem_Icc_of_genPolygonal_le hm (by nlinarith)⟩, heq⟩

/-- Membership characterization for `repFinsetB` when $m \ge 3$. -/
@[simp, grind =]
theorem mem_repFinsetB {m : ℕ} (hm : 3 ≤ m) {n : ℕ} {p : ℕ × ℤ} :
    p ∈ repFinsetB m n ↔ 1 ≤ p.1 ∧ 2 * (p.1 : ℤ) ^ 2 + Nat.genPolygonal m p.2 = (n : ℤ) := by
  rw [repFinsetB_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hl1, _⟩, _⟩, heq⟩; exact ⟨hl1, heq⟩
  · rintro ⟨hl1, heq⟩
    have hnonneg : 0 ≤ Nat.genPolygonal m p.2 := Nat.genPolygonal_nonneg hm p.2
    have hsq : 2 * p.1 ^ 2 ≤ n := by nlinarith
    exact ⟨⟨⟨hl1, le_trans (by nlinarith) hsq⟩,
      mem_Icc_of_genPolygonal_le hm (by nlinarith)⟩, heq⟩

/-- The formal power series $\sum_{n=1}^\infty \sigma_{\mathrm{odd}}(n) q^n$ over
$\mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def sigOddSeriesModTwo : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦ (sigOdd (n : ℤ) : ZMod 2)

/-- Defining formula for `sigOddSeriesModTwo`. -/
theorem sigOddSeriesModTwo_def :
    sigOddSeriesModTwo = PowerSeries.mk fun n ↦ (sigOdd (n : ℤ) : ZMod 2) := (rfl)

/-- Coefficient evaluation for `sigOddSeriesModTwo`. -/
@[simp, grind =]
theorem coeff_sigOddSeriesModTwo (n : ℕ) :
    PowerSeries.coeff n sigOddSeriesModTwo = (sigOdd (n : ℤ) : ZMod 2) := by
  rw [sigOddSeriesModTwo_def, PowerSeries.coeff_mk]

/-- The formal power series $\sum_{n=1}^\infty q^{n^2} + \sum_{n=1}^\infty q^{2n^2}$ over
$\mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def sqPlusDoubleSqSeriesModTwo : PowerSeries (ZMod 2) :=
  (PowerSeries.mk fun n ↦ if ∃ l ≤ n, 0 < l ∧ n = l ^ 2 then (1 : ZMod 2) else 0) +
    (PowerSeries.mk fun n ↦ if ∃ l ≤ n, 0 < l ∧ n = 2 * l ^ 2 then (1 : ZMod 2) else 0)

/-- Defining formula for `sqPlusDoubleSqSeriesModTwo`. -/
theorem sqPlusDoubleSqSeriesModTwo_def :
    sqPlusDoubleSqSeriesModTwo =
      (PowerSeries.mk fun n ↦ if ∃ l ≤ n, 0 < l ∧ n = l ^ 2 then (1 : ZMod 2) else 0) +
        (PowerSeries.mk fun n ↦
          if ∃ l ≤ n, 0 < l ∧ n = 2 * l ^ 2 then (1 : ZMod 2) else 0) := (rfl)

/-- Coefficient evaluation for `sqPlusDoubleSqSeriesModTwo`. -/
@[simp, grind =]
theorem coeff_sqPlusDoubleSqSeriesModTwo (n : ℕ) :
    PowerSeries.coeff n sqPlusDoubleSqSeriesModTwo =
      (if ∃ l ≤ n, 0 < l ∧ n = l ^ 2 then (1 : ZMod 2) else 0) +
        (if ∃ l ≤ n, 0 < l ∧ n = 2 * l ^ 2 then (1 : ZMod 2) else 0) := by
  rw [sqPlusDoubleSqSeriesModTwo_def, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

private lemma sq_ne_two_mul_sq : ∀ a b : ℕ, 0 < a → a ^ 2 ≠ 2 * b ^ 2 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha heq
    have ha_even : Even a := by
      have hsq : Even (a ^ 2) := ⟨b ^ 2, by linarith⟩
      exact (Nat.even_pow.mp hsq).1
    obtain ⟨a', rfl⟩ := ha_even
    have hb_even : Even b := by
      have hsq : Even (b ^ 2) := ⟨a' ^ 2, by linarith⟩
      exact (Nat.even_pow.mp hsq).1
    obtain ⟨b', rfl⟩ := hb_even
    have ha'0 : 0 < a' := by omega
    exact ih a' (by omega) b' ha'0 (by linarith)

private lemma zmod_two_intCast_eq_one_iff (x : ℤ) : (x : ZMod 2) = 1 ↔ Odd x := by
  rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff, Int.ModEq, Int.odd_iff]
  norm_num

private lemma zmod_two_intCast_eq_zero_iff (x : ℤ) : (x : ZMod 2) = 0 ↔ Even x := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat, even_iff_two_dvd]

/-- The mod-2 formal power series identity
$\sum_{n=1}^\infty \sigma_{\mathrm{odd}}(n) q^n \equiv
\sum_{n=1}^\infty q^{n^2} + \sum_{n=1}^\infty q^{2n^2} \pmod 2$. -/
theorem sigOddSeriesModTwo_eq : sigOddSeriesModTwo = sqPlusDoubleSqSeriesModTwo := by
  ext n
  rw [coeff_sigOddSeriesModTwo, coeff_sqPlusDoubleSqSeriesModTwo]
  cases n with
  | zero =>
    rw [Nat.cast_zero, sigOdd_zero, Int.cast_zero]
    have h1 : ¬ ∃ l ≤ 0, 0 < l ∧ 0 = l ^ 2 := by rintro ⟨l, hl0, hlpos, _⟩; omega
    have h2 : ¬ ∃ l ≤ 0, 0 < l ∧ 0 = 2 * l ^ 2 := by rintro ⟨l, hl0, hlpos, _⟩; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)), add_zero]
  | succ k =>
    set n := k + 1
    have hn_pos : (0 : ℤ) < (n : ℤ) := by positivity
    rcases Int.even_or_odd (sigOdd (n : ℤ)) with hev | hodd
    · have hlhs : (sigOdd (n : ℤ) : ZMod 2) = 0 := (zmod_two_intCast_eq_zero_iff _).mpr hev
      have hnodd : ¬ Odd (sigOdd (n : ℤ)) := Int.not_odd_iff_even.mpr hev
      rw [odd_sigOdd_iff] at hnodd
      have h1 : ¬ ∃ l ≤ n, 0 < l ∧ n = l ^ 2 := by
        rintro ⟨l, _, hl, heq⟩
        exact hnodd ⟨hn_pos, l, hl, Or.inl (by exact_mod_cast heq)⟩
      have h2 : ¬ ∃ l ≤ n, 0 < l ∧ n = 2 * l ^ 2 := by
        rintro ⟨l, _, hl, heq⟩
        exact hnodd ⟨hn_pos, l, hl, Or.inr (by exact_mod_cast heq)⟩
      rw [hlhs, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)), add_zero]
    · have hlhs : (sigOdd (n : ℤ) : ZMod 2) = 1 := (zmod_two_intCast_eq_one_iff _).mpr hodd
      obtain ⟨_, l, hl, hsq | h2sq⟩ := (odd_sigOdd_iff (n : ℤ)).mp hodd
      · have hn1 : n = l ^ 2 := by exact_mod_cast hsq
        have h1 : ∃ l ≤ n, 0 < l ∧ n = l ^ 2 := ⟨l, by nlinarith, hl, hn1⟩
        have h2 : ¬ ∃ l' ≤ n, 0 < l' ∧ n = 2 * l' ^ 2 := by
          rintro ⟨l', _, _, heq⟩
          rw [hn1] at heq
          exact sq_ne_two_mul_sq l l' hl heq
        rw [hlhs, ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)), add_zero]
      · have hn2 : n = 2 * l ^ 2 := by exact_mod_cast h2sq
        have h2 : ∃ l ≤ n, 0 < l ∧ n = 2 * l ^ 2 := ⟨l, by nlinarith, hl, hn2⟩
        have h1 : ¬ ∃ l' ≤ n, 0 < l' ∧ n = l' ^ 2 := by
          rintro ⟨l', _, hl', heq⟩
          rw [heq] at hn2
          exact sq_ne_two_mul_sq l' l hl' hn2
        rw [hlhs, ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)), zero_add]

/-- The formal generating series $\sum_{k=-\infty}^{\infty} q^{P_m(k)}$ over
$\mathbb{Z}/2\mathbb{Z}$ for $m \ge 3$. -/
noncomputable def polygonalSeriesModTwo (m : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m),
      if Nat.genPolygonal m k = (n : ℤ) then (1 : ZMod 2) else 0

/-- Defining formula for `polygonalSeriesModTwo`. -/
theorem polygonalSeriesModTwo_def (m : ℕ) :
    polygonalSeriesModTwo m = PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m),
        if Nat.genPolygonal m k = (n : ℤ) then (1 : ZMod 2) else 0 := (rfl)

/-- Coefficient evaluation for `polygonalSeriesModTwo`. -/
@[simp, grind =]
theorem coeff_polygonalSeriesModTwo (m n : ℕ) :
    PowerSeries.coeff n (polygonalSeriesModTwo m) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m),
        if Nat.genPolygonal m k = (n : ℤ) then (1 : ZMod 2) else 0 := by
  rw [polygonalSeriesModTwo_def, PowerSeries.coeff_mk]

private lemma sum_Icc_genPolygonal_eq {m : ℕ} (hm : 3 ≤ m) {j n : ℕ} (hjn : j ≤ n) :
    (∑ k ∈ Finset.Icc (-((j : ℤ) + m)) ((j : ℤ) + m),
      if Nat.genPolygonal m k = (j : ℤ) then (1 : ZMod 2) else 0) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m),
        if Nat.genPolygonal m k = (j : ℤ) then (1 : ZMod 2) else 0 := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_
  intro k _ hk
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have hgt : (j : ℤ) < Nat.genPolygonal m k := by
    rcases hk with hlt | hgt
    · exact genPolygonal_gt_of_lt_neg_of_ge_three hm j hlt
    · exact genPolygonal_gt_of_gt_of_ge_three hm j hgt
  exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt.ne' h))

private lemma coeff_sigOddSeriesModTwo_mul_polygonal {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    PowerSeries.coeff n (sigOddSeriesModTwo * polygonalSeriesModTwo m) =
      ((∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal m k) : ℤ) : ZMod 2) := by
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 sigOddSeriesModTwo *
          PowerSeries.coeff p.2 (polygonalSeriesModTwo m) =
        (sigOdd (p.1 : ℤ) : ZMod 2) *
          ∑ k ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m),
            if Nat.genPolygonal m k = (p.2 : ℤ) then (1 : ZMod 2) else 0 := by
    intro p hp
    have hp2 : p.2 ≤ n := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [coeff_sigOddSeriesModTwo, coeff_polygonalSeriesModTwo, sum_Icc_genPolygonal_eq hm hp2]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m),
      (∑ p ∈ Finset.antidiagonal n,
        (sigOdd (p.1 : ℤ) : ZMod 2) *
          if Nat.genPolygonal m k = (p.2 : ℤ) then (1 : ZMod 2) else 0) =
        (sigOdd ((n : ℤ) - Nat.genPolygonal m k) : ZMod 2) := by
    intro k _
    by_cases hle : Nat.genPolygonal m k ≤ (n : ℤ)
    · have h0 : 0 ≤ Nat.genPolygonal m k := Nat.genPolygonal_nonneg hm k
      set b : ℕ := (Nat.genPolygonal m k).toNat
      have hb_eq : (b : ℤ) = Nat.genPolygonal m k := Int.toNat_of_nonneg h0
      have hb_le : b ≤ n := by omega
      let p₀ : ℕ × ℕ := (n - b, b)
      have hp₀_mem : p₀ ∈ Finset.antidiagonal n := by
        rw [Finset.mem_antidiagonal]
        change (n - b) + b = n
        omega
      rw [Finset.sum_eq_single p₀]
      · have hcond : Nat.genPolygonal m k = (p₀.2 : ℤ) := hb_eq.symm
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), mul_one]
        have hcast : (p₀.1 : ℤ) = (n : ℤ) - Nat.genPolygonal m k := by
          change ((n - b : ℕ) : ℤ) = (n : ℤ) - Nat.genPolygonal m k
          omega
        rw [hcast]
      · intro p hp hpne
        rw [Finset.mem_antidiagonal] at hp
        have hne : Nat.genPolygonal m k ≠ (p.2 : ℤ) := by
          intro heq
          apply hpne
          ext
          · change p.1 = n - b; omega
          · change p.2 = b; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), mul_zero]
      · intro habs
        exact False.elim (habs hp₀_mem)
    · have hlt : (n : ℤ) < Nat.genPolygonal m k := not_le.mp hle
      have hzero : sigOdd ((n : ℤ) - Nat.genPolygonal m k) = 0 := sigOdd_of_nonpos (by omega)
      rw [hzero, Int.cast_zero]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      have hne : Nat.genPolygonal m k ≠ (p.2 : ℤ) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), mul_zero]
  rw [Finset.sum_congr rfl hinner, tsum_sigOdd_sub_genPolygonal_eq_sum hm n, Int.cast_sum]

private lemma sum_Icc_eq_indicator {c n j : ℕ} (hc : 0 < c) (hj : j ≤ n) :
    (∑ l ∈ Finset.Icc 1 n, if j = c * l ^ 2 then (1 : ZMod 2) else 0) =
      if ∃ l ≤ j, 0 < l ∧ j = c * l ^ 2 then (1 : ZMod 2) else 0 := by
  by_cases h : ∃ l ≤ j, 0 < l ∧ j = c * l ^ 2
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]
    obtain ⟨l₀, _, hl₀_pos, heq⟩ := h
    have hl₀_mem : l₀ ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      have hle : l₀ ≤ c * l₀ ^ 2 := by nlinarith
      exact ⟨hl₀_pos, le_trans hle (heq ▸ hj)⟩
    rw [Finset.sum_eq_single l₀]
    · exact ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn heq))
    · intro l _ hlne
      have hne : j ≠ c * l ^ 2 := by
        intro h'
        have hsq : l₀ ^ 2 = l ^ 2 := by nlinarith
        exact hlne (by nlinarith)
      exact ite_eq_right_iff.mpr (fun hp ↦ False.elim (hne hp))
    · intro habs
      exact False.elim (habs hl₀_mem)
  · rw [ite_eq_right_iff.mpr (fun hp ↦ False.elim (h hp))]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hne : j ≠ c * l ^ 2 := by
      intro h'
      have hle : l ≤ c * l ^ 2 := by nlinarith
      exact h ⟨l, h' ▸ hle, hl.1, h'⟩
    exact ite_eq_right_iff.mpr (fun hp ↦ False.elim (hne hp))

private lemma coeff_indicatorSeries_mul_polygonal {m c : ℕ} (hm : 3 ≤ m) (hc : 0 < c) (n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.mk fun j ↦
            if ∃ l ≤ j, 0 < l ∧ j = c * l ^ 2 then (1 : ZMod 2) else 0) *
          polygonalSeriesModTwo m) =
      (((Finset.Icc 1 n ×ˢ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m)).filter
        fun p ↦ (c : ℤ) * (p.1 : ℤ) ^ 2 + Nat.genPolygonal m p.2 = (n : ℤ)).card : ZMod 2) := by
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1
          (PowerSeries.mk fun j ↦
            if ∃ l ≤ j, 0 < l ∧ j = c * l ^ 2 then (1 : ZMod 2) else 0) *
          PowerSeries.coeff p.2 (polygonalSeriesModTwo m) =
        (∑ l ∈ Finset.Icc 1 n, if p.1 = c * l ^ 2 then (1 : ZMod 2) else 0) *
          ∑ k ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m),
            if Nat.genPolygonal m k = (p.2 : ℤ) then (1 : ZMod 2) else 0 := by
    intro p hp
    have hp1 : p.1 ≤ n := by have := Finset.mem_antidiagonal.mp hp; omega
    have hp2 : p.2 ≤ n := by have := Finset.mem_antidiagonal.mp hp; omega
    rw [PowerSeries.coeff_mk, coeff_polygonalSeriesModTwo, sum_Icc_genPolygonal_eq hm hp2,
      sum_Icc_eq_indicator hc hp1]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ x ∈ Finset.Icc 1 n,
        ∑ p ∈ Finset.antidiagonal n,
          ∑ y ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m),
            (if p.1 = c * x ^ 2 then (1 : ZMod 2) else 0) *
              if Nat.genPolygonal m y = (p.2 : ℤ) then (1 : ZMod 2) else 0) =
        ∑ x ∈ Finset.Icc 1 n,
          ∑ y ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m),
            ∑ p ∈ Finset.antidiagonal n,
              (if p.1 = c * x ^ 2 then (1 : ZMod 2) else 0) *
                if Nat.genPolygonal m y = (p.2 : ℤ) then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  have hpair : ∀ l ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m),
      (∑ p ∈ Finset.antidiagonal n,
        (if p.1 = c * l ^ 2 then (1 : ZMod 2) else 0) *
          if Nat.genPolygonal m k = (p.2 : ℤ) then (1 : ZMod 2) else 0) =
        if (c : ℤ) * (l : ℤ) ^ 2 + Nat.genPolygonal m k = (n : ℤ) then (1 : ZMod 2) else 0 := by
    intro l _ k _
    by_cases heq : (c : ℤ) * (l : ℤ) ^ 2 + Nat.genPolygonal m k = (n : ℤ)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn heq))]
      have h0 : 0 ≤ Nat.genPolygonal m k := Nat.genPolygonal_nonneg hm k
      let p₀ : ℕ × ℕ := (c * l ^ 2, (Nat.genPolygonal m k).toNat)
      have hp₀_mem : p₀ ∈ Finset.antidiagonal n := by
        rw [Finset.mem_antidiagonal]
        have hcast : ((c * l ^ 2 : ℕ) : ℤ) = (c : ℤ) * (l : ℤ) ^ 2 := by push_cast; rfl
        have htoNat : ((Nat.genPolygonal m k).toNat : ℤ) = Nat.genPolygonal m k :=
          Int.toNat_of_nonneg h0
        change c * l ^ 2 + (Nat.genPolygonal m k).toNat = n
        omega
      rw [Finset.sum_eq_single p₀]
      · have h1 : p₀.1 = c * l ^ 2 := rfl
        have h2 : Nat.genPolygonal m k = (p₀.2 : ℤ) := (Int.toNat_of_nonneg h0).symm
        rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h1)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h2)), mul_one]
      · intro p hp hpne
        rw [Finset.mem_antidiagonal] at hp
        by_cases h1 : p.1 = c * l ^ 2
        · have h2 : Nat.genPolygonal m k ≠ (p.2 : ℤ) := by
            intro heq2
            apply hpne
            have htoNat : ((Nat.genPolygonal m k).toNat : ℤ) = Nat.genPolygonal m k :=
              Int.toNat_of_nonneg h0
            ext
            · change p.1 = c * l ^ 2; exact h1
            · change p.2 = (Nat.genPolygonal m k).toNat; omega
          rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (h2 hn)), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (h1 hn)), zero_mul]
      · intro habs
        exact False.elim (habs hp₀_mem)
    · rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (heq hn))]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : p.1 = c * l ^ 2
      · have h2 : Nat.genPolygonal m k ≠ (p.2 : ℤ) := by
          intro heq2
          apply heq
          have h1z : (p.1 : ℤ) = (c : ℤ) * (l : ℤ) ^ 2 := by exact_mod_cast h1
          omega
        rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (h2 hn)), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun hn ↦ False.elim (h1 hn)), zero_mul]
  have hcongr :
      (∑ l ∈ Finset.Icc 1 n,
        ∑ k ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m),
          ∑ p ∈ Finset.antidiagonal n,
            (if p.1 = c * l ^ 2 then (1 : ZMod 2) else 0) *
              if Nat.genPolygonal m k = (p.2 : ℤ) then (1 : ZMod 2) else 0) =
        ∑ l ∈ Finset.Icc 1 n,
          ∑ k ∈ Finset.Icc (-((n : ℤ) + m)) ((n : ℤ) + m),
            if (c : ℤ) * (l : ℤ) ^ 2 + Nat.genPolygonal m k = (n : ℤ) then (1 : ZMod 2)
            else 0 :=
    Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun k hk ↦ hpair l hl k hk
  rw [hcongr, ← Finset.sum_product']
  simp only [Finset.sum_boole]

/-- Generating-function parity congruence for $m \ge 3$ and $n \in \mathbb{N}$:
$\sum_{k=-\infty}^{\infty} \sigma_{\mathrm{odd}}(n - P_m(k)) \equiv a_m(n) + b_m(n) \pmod 2$. -/
theorem tsum_sigOdd_sub_genPolygonal_modEq_two_repCount {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    (∑' k : ℤ, sigOdd ((n : ℤ) - Nat.genPolygonal m k)) ≡
      (repCountA m n + repCountB m n : ℤ) [ZMOD 2] := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff]
  have hprod :
      PowerSeries.coeff n (sigOddSeriesModTwo * polygonalSeriesModTwo m) =
        PowerSeries.coeff n (sqPlusDoubleSqSeriesModTwo * polygonalSeriesModTwo m) := by
    rw [sigOddSeriesModTwo_eq]
  rw [coeff_sigOddSeriesModTwo_mul_polygonal hm n] at hprod
  rw [sqPlusDoubleSqSeriesModTwo_def, add_mul, map_add] at hprod
  have hA := coeff_indicatorSeries_mul_polygonal hm (by decide : 0 < 1) n
  have hB := coeff_indicatorSeries_mul_polygonal hm (by decide : 0 < 2) n
  simp only [Nat.cast_one, one_mul] at hA
  rw [← repFinsetA_def, ← repCountA_def] at hA
  simp only [Nat.cast_ofNat] at hB
  rw [← repFinsetB_def, ← repCountB_def] at hB
  rw [hA, hB] at hprod
  refine hprod.trans ?_
  push_cast
  rfl

/-- For $m \ge 7$ and $k \ge 2$, $P_m(k) \ge m$. -/
theorem seven_le_genPolygonal_of_two_le {m : ℕ} (hm : 7 ≤ m) {k : ℤ} (hk : 2 ≤ k) :
    (m : ℤ) ≤ Nat.genPolygonal m k :=
  Nat.le_genPolygonal_of_ne_mem (by omega : 3 < m) (by omega) (by omega) (by omega)

/-- For $m \ge 4$ and $k \le -1$, $P_m(k) \ge m - 3$. -/
theorem sub_three_le_genPolygonal_of_le_neg_one {m : ℕ} (hm : 4 ≤ m) {k : ℤ} (hk : k ≤ -1) :
    (m : ℤ) - 3 ≤ Nat.genPolygonal m k :=
  Nat.sub_three_le_genPolygonal_of_ne_zero_of_ne_one hm (by omega) (by omega)

/-- For $m \ge 7$ and $k \notin \{0, 1\}$, $P_m(k) > 3$. -/
theorem three_lt_genPolygonal_of_ne_zero_of_ne_one {m : ℕ} (hm : 7 ≤ m) {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) : 3 < Nat.genPolygonal m k := by
  rcases (by omega : k ≤ -1 ∨ 2 ≤ k) with hneg | hpos
  · have := sub_three_le_genPolygonal_of_le_neg_one (by omega : 4 ≤ m) hneg
    omega
  · have := seven_le_genPolygonal_of_two_le hm hpos
    omega

/-- For $m \ge 7$, $3$ is not a generalized $m$-gonal number $P_m(j)$. -/
theorem three_ne_genPolygonal_of_seven_le {m : ℕ} (hm : 7 ≤ m) (j : ℤ) :
    (3 : ℤ) ≠ Nat.genPolygonal m j := by
  by_cases hj0 : j = 0
  · subst hj0; rw [Nat.genPolygonal_zero]; decide
  · by_cases hj1 : j = 1
    · subst hj1; rw [Nat.genPolygonal_one]; decide
    · exact (three_lt_genPolygonal_of_ne_zero_of_ne_one hm hj0 hj1).ne

/-- For $m \ge 7$, $A_m(3) = \emptyset$. -/
theorem repFinsetA_three_of_seven_le {m : ℕ} (hm : 7 ≤ m) : repFinsetA m 3 = ∅ := by
  ext ⟨l, k⟩
  rw [mem_repFinsetA (by omega : 3 ≤ m)]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hl1 heq
  norm_num at heq
  have hnonneg : 0 ≤ Nat.genPolygonal m k := Nat.genPolygonal_nonneg (by omega : 3 ≤ m) k
  have hsq : (l : ℤ) ^ 2 ≤ 3 := by linarith
  have hl2 : (l : ℤ) < 2 := by nlinarith
  have hl_eq : l = 1 := by omega
  subst hl_eq
  have hpk : Nat.genPolygonal m k = 2 := by norm_num at heq; linarith
  by_cases hk0 : k = 0
  · subst hk0; rw [Nat.genPolygonal_zero] at hpk; omega
  · by_cases hk1 : k = 1
    · subst hk1; rw [Nat.genPolygonal_one] at hpk; omega
    · exact absurd (three_lt_genPolygonal_of_ne_zero_of_ne_one hm hk0 hk1) (by omega)

/-- For $m \ge 7$, $B_m(3) = \{(1, 1)\}$. -/
theorem repFinsetB_three_of_seven_le {m : ℕ} (hm : 7 ≤ m) : repFinsetB m 3 = {(1, 1)} := by
  ext ⟨l, k⟩
  rw [mem_repFinsetB (by omega : 3 ≤ m), Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨hl1, heq⟩
    norm_num at heq
    have hnonneg : 0 ≤ Nat.genPolygonal m k := Nat.genPolygonal_nonneg (by omega : 3 ≤ m) k
    have hsq : 2 * (l : ℤ) ^ 2 ≤ 3 := by linarith
    have hl2 : (l : ℤ) < 2 := by nlinarith
    have hl_eq : l = 1 := by omega
    subst hl_eq
    have hpk : Nat.genPolygonal m k = 1 := by norm_num at heq; linarith
    by_cases hk0 : k = 0
    · subst hk0; rw [Nat.genPolygonal_zero] at hpk; omega
    · by_cases hk1 : k = 1
      · exact ⟨rfl, hk1⟩
      · exact False.elim
          (absurd (three_lt_genPolygonal_of_ne_zero_of_ne_one hm hk0 hk1) (by omega))
  · rintro ⟨rfl, rfl⟩
    refine ⟨le_rfl, ?_⟩
    rw [Nat.genPolygonal_one]
    norm_num

/-- `HoldsCongruenceOne m` fails for every $m \ge 7$. -/
theorem not_holdsCongruenceOne_of_seven_le {m : ℕ} (hm : 7 ≤ m) : ¬ HoldsCongruenceOne m := by
  intro h
  rw [holdsCongruenceOne_iff] at h
  have h3 := (h 3 (by decide)).2.2 (fun ⟨j, hj⟩ ↦ three_ne_genPolygonal_of_seven_le hm j hj)
  have hmod := tsum_sigOdd_sub_genPolygonal_modEq_two_repCount (by omega : 3 ≤ m) 3
  rw [repCountA_def, repFinsetA_three_of_seven_le hm, Finset.card_empty] at hmod
  rw [repCountB_def, repFinsetB_three_of_seven_le hm, Finset.card_singleton] at hmod
  have hcontra : (1 : ℤ) ≡ 0 [ZMOD 2] := hmod.symm.trans h3
  exact absurd hcontra (by decide)

/-- $3 = P_3(2)$ is a generalized triangular number. -/
theorem three_eq_genPolygonal_three : (3 : ℤ) = Nat.genPolygonal 3 2 := by
  rw [Nat.genPolygonal_two]
  norm_num

/-- For $m = 3$, $A_3(3) = \emptyset$. -/
theorem repFinsetA_three_three : repFinsetA 3 3 = ∅ := by
  ext ⟨l, k⟩
  rw [mem_repFinsetA (by decide : 3 ≤ 3)]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hl1 heq
  norm_num at heq
  have hnonneg : 0 ≤ Nat.genPolygonal 3 k := Nat.genPolygonal_nonneg (by decide : 3 ≤ 3) k
  have hsq : (l : ℤ) ^ 2 ≤ 3 := by linarith
  have hl2 : (l : ℤ) < 2 := by nlinarith
  have hl_eq : l = 1 := by omega
  subst hl_eq
  have h2 := Nat.two_mul_genPolygonal 3 k
  push_cast at h2
  have hmul : k * (k + 1) = 4 := by norm_num at heq; nlinarith
  by_cases hle : k ≤ -3
  · have : 0 ≤ (-3 - k) * (-2 - k) := mul_nonneg (by omega) (by omega)
    nlinarith
  · by_cases hge : 2 ≤ k
    · have : 0 ≤ (k - 2) * (k + 3) := mul_nonneg (by omega) (by omega)
      nlinarith
    · have hklo : -2 ≤ k := by omega
      have hkhi : k ≤ 1 := by omega
      interval_cases k <;> omega

/-- For $m = 3$, $B_3(3) = \{(1, -2), (1, 1)\}$. -/
theorem repFinsetB_three_three : repFinsetB 3 3 = {(1, -2), (1, 1)} := by
  ext ⟨l, k⟩
  rw [mem_repFinsetB (by decide : 3 ≤ 3), Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
    Prod.ext_iff]
  constructor
  · rintro ⟨hl1, heq⟩
    norm_num at heq
    have hnonneg : 0 ≤ Nat.genPolygonal 3 k := Nat.genPolygonal_nonneg (by decide : 3 ≤ 3) k
    have hsq : 2 * (l : ℤ) ^ 2 ≤ 3 := by linarith
    have hl2 : (l : ℤ) < 2 := by nlinarith
    have hl_eq : l = 1 := by omega
    subst hl_eq
    have h2 := Nat.two_mul_genPolygonal 3 k
    push_cast at h2
    have hmul : k * (k + 1) = 2 := by norm_num at heq; nlinarith
    by_cases hle : k ≤ -3
    · have : 0 ≤ (-3 - k) * (-2 - k) := mul_nonneg (by omega) (by omega)
      nlinarith
    · by_cases hge : 2 ≤ k
      · have : 0 ≤ (k - 2) * (k + 3) := mul_nonneg (by omega) (by omega)
        nlinarith
      · have hklo : -2 ≤ k := by omega
        have hkhi : k ≤ 1 := by omega
        interval_cases k <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨le_rfl, ?_⟩
      rw [Nat.genPolygonal_neg_two]
      norm_num
    · refine ⟨le_rfl, ?_⟩
      rw [Nat.genPolygonal_one]
      norm_num

/-- `HoldsCongruenceOne 3` fails. -/
theorem not_holdsCongruenceOne_three : ¬ HoldsCongruenceOne 3 := by
  intro h
  rw [holdsCongruenceOne_iff] at h
  have h3 := (h 3 (by decide)).2.1 ⟨2, three_eq_genPolygonal_three⟩
  have hmod := tsum_sigOdd_sub_genPolygonal_modEq_two_repCount (by decide : 3 ≤ 3) 3
  rw [repCountA_def, repFinsetA_three_three, Finset.card_empty] at hmod
  rw [repCountB_def, repFinsetB_three_three, Finset.card_pair (by decide)] at hmod
  have hcontra : (2 : ℤ) ≡ 3 [ZMOD 2] := hmod.symm.trans h3
  exact absurd hcontra (by decide)

/-- $4 = P_4(2)$ is a square generalized polygonal number. -/
theorem four_eq_genPolygonal_four : (4 : ℤ) = Nat.genPolygonal 4 2 := by
  rw [Nat.genPolygonal_two]
  norm_num

private lemma abs_le_one_of_sq_lt_four {k : ℤ} (hk : k ^ 2 < 4) : -1 ≤ k ∧ k ≤ 1 := by
  rcases (by omega : k ≤ -2 ∨ (-1 ≤ k ∧ k ≤ 1) ∨ 2 ≤ k) with h | h | h
  · exact absurd hk (by nlinarith)
  · exact h
  · exact absurd hk (by nlinarith)

/-- For $m = 4$, $A_4(4) = \{(2, 0)\}$. -/
theorem repFinsetA_four_four : repFinsetA 4 4 = {(2, 0)} := by
  ext ⟨l, k⟩
  rw [mem_repFinsetA (by decide : 3 ≤ 4), Nat.genPolygonal_four_eq, Finset.mem_singleton,
    Prod.ext_iff]
  constructor
  · rintro ⟨hl1, heq⟩
    norm_num at heq
    have hsq : (l : ℤ) ^ 2 ≤ 4 := by nlinarith [sq_nonneg k]
    have hl2 : l ≤ 2 := by have : (l : ℤ) ≤ 2 := (by nlinarith); omega
    interval_cases l
    · have hk2 : k ^ 2 = 3 := by norm_num at heq; linarith
      obtain ⟨hklo, hkhi⟩ := abs_le_one_of_sq_lt_four (by linarith)
      interval_cases k <;> omega
    · norm_num at heq
      exact ⟨rfl, heq⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- For $m = 4$, $B_4(4) = \emptyset$. -/
theorem repFinsetB_four_four : repFinsetB 4 4 = ∅ := by
  ext ⟨l, k⟩
  rw [mem_repFinsetB (by decide : 3 ≤ 4), Nat.genPolygonal_four_eq]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hl1 heq
  norm_num at heq
  have hsq : 2 * (l : ℤ) ^ 2 ≤ 4 := by nlinarith [sq_nonneg k]
  have hl_eq : l = 1 := by have : (l : ℤ) < 2 := (by nlinarith); omega
  subst hl_eq
  have hk2 : k ^ 2 = 2 := by norm_num at heq; linarith
  obtain ⟨hklo, hkhi⟩ := abs_le_one_of_sq_lt_four (by linarith)
  interval_cases k <;> omega

/-- `HoldsCongruenceOne 4` fails. -/
theorem not_holdsCongruenceOne_four : ¬ HoldsCongruenceOne 4 := by
  intro h
  rw [holdsCongruenceOne_iff] at h
  have h4 := (h 4 (by decide)).2.1 ⟨2, four_eq_genPolygonal_four⟩
  have hmod := tsum_sigOdd_sub_genPolygonal_modEq_two_repCount (by decide : 3 ≤ 4) 4
  rw [repCountA_def, repFinsetA_four_four, Finset.card_singleton] at hmod
  rw [repCountB_def, repFinsetB_four_four, Finset.card_empty] at hmod
  have hcontra : (1 : ℤ) ≡ 4 [ZMOD 2] := hmod.symm.trans h4
  exact absurd hcontra (by decide)

/-- Combined necessity for `HoldsCongruenceOne`: if `HoldsCongruenceOne m` holds for
$m \in \mathbb{N}$, then $m = 5$ or $m = 6$. -/
theorem holdsCongruenceOne_mem {m : ℕ} (hm : HoldsCongruenceOne m) : m = 5 ∨ m = 6 := by
  rcases lt_or_ge m 7 with hm7 | hm7
  · interval_cases m
    · exact False.elim (not_holdsCongruenceOne_zero hm)
    · exact False.elim (not_holdsCongruenceOne_one hm)
    · exact False.elim (not_holdsCongruenceOne_two hm)
    · exact False.elim (not_holdsCongruenceOne_three hm)
    · exact False.elim (not_holdsCongruenceOne_four hm)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact False.elim (not_holdsCongruenceOne_of_seven_le hm7 hm)

end Papers.arxiv_2107_07637
