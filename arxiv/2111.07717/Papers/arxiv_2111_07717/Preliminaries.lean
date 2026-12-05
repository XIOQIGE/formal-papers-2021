module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Dolžan, "The Metric Dimension of the
   Zero-Divisor Graph of a Matrix Semiring", arXiv:2111.07717 (v1),
   https://arxiv.org/abs/2111.07717. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.AntiringMatrix
public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Preliminaries on Zero-Divisor Graphs, Metric Resolving Sets, and Antiring Matrices

This module formalizes the preliminary definitions and foundational lemmas for studying the metric
dimension of the zero-divisor graph of a matrix semiring over an entire zero-sum-free semiring
(antiring), under standard Lean axioms.

It covers two-sided zero-divisors and the undirected zero-divisor graph $\Gamma(S)$ of an arbitrary
monoid with zero $S$, connectedness and the universal diameter bound
$\mathrm{diam}(\Gamma(S)) \le 3$ of Dolžan and Oblak, metric representation vectors and the twin
resolving lemma of Hernando, Mora, Pelayo, Seara, and Wood, elementary matrix units $E_{ij}$
together with zero-row and zero-column index sets, the row-and-column characterization of matrix
zero-divisors over entire antirings, and the rectangular inclusion-exclusion count of matrices with
no zero row and no zero column.

## Main declarations

* `Papers.arxiv_2111_07717.zeroDivisors`, `Papers.arxiv_2111_07717.nonZeroZeroDivisors`,
  `Papers.arxiv_2111_07717.zeroDivisorsFinset`,
  `Papers.arxiv_2111_07717.nonZeroZeroDivisorsFinset`,
  `Papers.arxiv_2111_07717.zeroDivisorGraph`: two-sided zero-divisors $Z(S)$, nonzero
  zero-divisors $Z(S) \setminus \{0\}$, their finite-set counterparts on `[Fintype S]`, and the
  undirected zero-divisor graph $\Gamma(S)$.
* `Papers.arxiv_2111_07717.edist_zeroDivisorGraph_le_three`,
  `Papers.arxiv_2111_07717.preconnected_zeroDivisorGraph`,
  `Papers.arxiv_2111_07717.connected_zeroDivisorGraph`,
  `Papers.arxiv_2111_07717.dist_zeroDivisorGraph_le_three`,
  `Papers.arxiv_2111_07717.ediam_zeroDivisorGraph_le_three`,
  `Papers.arxiv_2111_07717.diam_zeroDivisorGraph_le_three`: connectedness and diameter at most $3$
  of $\Gamma(S)$ for any monoid with zero $S$.
* `Papers.arxiv_2111_07717.metricRep`,
  `Papers.arxiv_2111_07717.isMetricGenerator_range_iff_injective_metricRep`,
  `Papers.arxiv_2111_07717.isTwin_iff_neighborSet_or_closedNeighborSet`,
  `Papers.arxiv_2111_07717.mem_or_mem_of_isTwin_of_isMetricGenerator`,
  `Papers.arxiv_2111_07717.card_sdiff_le_one_of_pairwise_isTwin`,
  `Papers.arxiv_2111_07717.card_sub_one_le_card_inter_of_pairwise_isTwin`: metric representation
  vectors $r(v \mid W)$, neighborhood characterization of twins, and twin membership constraints for
  metric generators.
* `Papers.arxiv_2111_07717.stdMatrix`, `Papers.arxiv_2111_07717.zeroRows`,
  `Papers.arxiv_2111_07717.zeroCols`, `Papers.arxiv_2111_07717.matrix_mul_eq_zero_iff`,
  `Papers.arxiv_2111_07717.mem_zeroDivisors_matrix_iff`,
  `Papers.arxiv_2111_07717.mem_nonZeroZeroDivisors_matrix_iff`,
  `Papers.arxiv_2111_07717.connected_zeroDivisorGraph_matrix`: elementary matrix units $E_{ij}$,
  zero-row and zero-column support complements, and the characterization of zero-divisor matrices
  over entire zero-sum-free semirings.
* `Papers.arxiv_2111_07717.noZeroRowColFinset`,
  `Papers.arxiv_2111_07717.card_noZeroRowColFinset_int`: the finset of $r \times c$ matrices with
  no zero row and no zero column, and its alternating inclusion-exclusion cardinality formula.

## Source correspondence

* Section 1 (`main.tex`, lines 107–119):
  metric representation $r(v \mid W)$ (`metricRep`), resolving sets (`SimpleGraph.IsMetricGenerator`
  via `isMetricGenerator_range_iff_injective_metricRep`), metric bases and metric dimension
  (`SimpleGraph.IsMetricBasis`, `SimpleGraph.metricDim`), and entire zero-sum-free semirings
  (`[Semiring S] [NoZeroDivisors S] [IsZeroSumFree S]`, `BoolSemifield`).
* Section 2 (`main.tex`, lines 134–169):
  * Zero-divisors $Z(S)$ and $\Gamma(S)$ (lines 134–142): `zeroDivisors`, `nonZeroZeroDivisors`,
    `zeroDivisorGraph`.
  * Dolžan–Oblak diameter bound $\mathrm{diam}(\Gamma(S)) \le 3$ (cited as Theorem 1 of
    Dolžan–Oblak, lines 187 and 310): `edist_zeroDivisorGraph_le_three`,
    `connected_zeroDivisorGraph`, `diam_zeroDivisorGraph_le_three`.
  * Definition 2.1 (lines 148–151): `SimpleGraph.neighborSet`, `SimpleGraph.closedNeighborSet`,
    `isTwin_iff_neighborSet_or_closedNeighborSet`.
  * Lemma 2.2 (``, lines 159–161): `mem_or_mem_of_isTwin_of_isMetricGenerator`,
    `mem_or_mem_of_isTwin_of_dist_ne`, `card_sdiff_le_one_of_pairwise_isTwin`,
    `card_sub_one_le_card_inter_of_pairwise_isTwin`.
  * Matrix notation $M_n(S)$ and $E_{ij}$ (lines 165–169): `stdMatrix`, `zeroRows`, `zeroCols`,
    `matrix_mul_eq_zero_iff`, `mem_zeroDivisors_matrix_iff`, `noZeroRowColFinset`,
    `card_noZeroRowColFinset_int`.

## Formalization Notes

None in Sections 1–2.
-/

@[expose] public section

namespace Papers.arxiv_2111_07717

/-! ### 1. Two-sided zero-divisors and the zero-divisor graph -/

section ZeroDivisorGraph

/-- The set $Z(S)$ of two-sided (left or right) zero-divisors of a monoid with zero $S$, consisting
of all $x \in S$ for which there exists $y \neq 0$ with $x y = 0$ or $y x = 0$. -/
def zeroDivisors (S : Type*) [MonoidWithZero S] : Set S :=
  {x : S | ∃ y : S, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0)}

/-- Definitional expansion of `zeroDivisors`. -/
theorem zeroDivisors_def (S : Type*) [MonoidWithZero S] :
    zeroDivisors S = {x : S | ∃ y : S, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0)} :=
  rfl

/-- Membership in `zeroDivisors S` holds if and only if some nonzero element annihilates `x` on the
left or on the right. -/
@[simp, grind =]
theorem mem_zeroDivisors_iff {S : Type*} [MonoidWithZero S] {x : S} :
    x ∈ zeroDivisors S ↔ ∃ y : S, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0) :=
  Iff.rfl

/-- In a nontrivial monoid with zero, `0` is a zero-divisor. -/
theorem zero_mem_zeroDivisors (S : Type*) [MonoidWithZero S] [Nontrivial S] :
    (0 : S) ∈ zeroDivisors S :=
  ⟨1, one_ne_zero, Or.inl (zero_mul 1)⟩

/-- The set $Z(S) \setminus \{0\}$ of nonzero zero-divisors of a monoid with zero $S$, which serves
as the vertex type of the zero-divisor graph $\Gamma(S)$. -/
def nonZeroZeroDivisors (S : Type*) [MonoidWithZero S] : Set S :=
  zeroDivisors S \ {0}

/-- Definitional expansion of `nonZeroZeroDivisors`. -/
theorem nonZeroZeroDivisors_def (S : Type*) [MonoidWithZero S] :
    nonZeroZeroDivisors S = zeroDivisors S \ {0} :=
  rfl

/-- An element belongs to `nonZeroZeroDivisors S` if and only if it is nonzero and annihilated on
the left or on the right by some nonzero element. -/
@[simp, grind =]
theorem mem_nonZeroZeroDivisors_iff {S : Type*} [MonoidWithZero S] {x : S} :
    x ∈ nonZeroZeroDivisors S ↔ x ≠ 0 ∧ ∃ y : S, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0) := by
  rw [nonZeroZeroDivisors_def, Set.mem_sdiff, mem_zeroDivisors_iff, Set.mem_singleton_iff, and_comm]

/-- Every vertex in `nonZeroZeroDivisors S` is nonzero in `S`. -/
@[simp]
theorem coe_ne_zero {S : Type*} [MonoidWithZero S] (u : nonZeroZeroDivisors S) : (u : S) ≠ 0 :=
  (mem_nonZeroZeroDivisors_iff.mp u.2).1

/-- The underlying element of any vertex in `nonZeroZeroDivisors S` belongs to `zeroDivisors S`. -/
theorem coe_mem_zeroDivisors {S : Type*} [MonoidWithZero S] (u : nonZeroZeroDivisors S) :
    (u : S) ∈ zeroDivisors S :=
  mem_zeroDivisors_iff.mpr (mem_nonZeroZeroDivisors_iff.mp u.2).2

/-- Helper constructing membership in `nonZeroZeroDivisors S` from `x ≠ 0` and a nonzero left or
right annihilator. -/
theorem mk_mem_nonZeroZeroDivisors {S : Type*} [MonoidWithZero S] {x y : S} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x * y = 0 ∨ y * x = 0) : x ∈ nonZeroZeroDivisors S :=
  mem_nonZeroZeroDivisors_iff.mpr ⟨hx, y, hy, hxy⟩

/-- The finite set of zero-divisors $Z(S)$ of a finite monoid with zero $S$. -/
noncomputable def zeroDivisorsFinset (S : Type*) [MonoidWithZero S] [Fintype S] : Finset S := by
  classical exact Finset.univ.filter fun x ↦ x ∈ zeroDivisors S

/-- Definitional characterization of `zeroDivisorsFinset`. -/
theorem zeroDivisorsFinset_def (S : Type*) [MonoidWithZero S] [Fintype S] :
    zeroDivisorsFinset S = (by classical exact Finset.univ.filter fun x ↦ x ∈ zeroDivisors S) :=
  rfl

/-- Membership in `zeroDivisorsFinset S` agrees with membership in `zeroDivisors S`. -/
@[simp, grind =]
theorem mem_zeroDivisorsFinset {S : Type*} [MonoidWithZero S] [Fintype S] {x : S} :
    x ∈ zeroDivisorsFinset S ↔ ∃ y : S, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0) := by
  classical simp [zeroDivisorsFinset]

/-- Coercing `zeroDivisorsFinset S` to `Set S` recovers `zeroDivisors S`. -/
@[simp]
theorem coe_zeroDivisorsFinset (S : Type*) [MonoidWithZero S] [Fintype S] :
    (zeroDivisorsFinset S : Set S) = zeroDivisors S := by
  ext x
  simp

/-- The finite set $Z(S) \setminus \{0\}$ of nonzero zero-divisors of a finite monoid with zero
$S$. -/
noncomputable def nonZeroZeroDivisorsFinset (S : Type*) [MonoidWithZero S] [Fintype S] :
    Finset S := by
  classical exact Finset.univ.filter fun x ↦ x ∈ nonZeroZeroDivisors S

/-- Definitional characterization of `nonZeroZeroDivisorsFinset`. -/
theorem nonZeroZeroDivisorsFinset_def (S : Type*) [MonoidWithZero S] [Fintype S] :
    nonZeroZeroDivisorsFinset S =
      (by classical exact Finset.univ.filter fun x ↦ x ∈ nonZeroZeroDivisors S) :=
  rfl

/-- Membership in `nonZeroZeroDivisorsFinset S` agrees with membership in
`nonZeroZeroDivisors S`. -/
@[simp, grind =]
theorem mem_nonZeroZeroDivisorsFinset {S : Type*} [MonoidWithZero S] [Fintype S] {x : S} :
    x ∈ nonZeroZeroDivisorsFinset S ↔
      x ≠ 0 ∧ ∃ y : S, y ≠ 0 ∧ (x * y = 0 ∨ y * x = 0) := by
  classical simp [nonZeroZeroDivisorsFinset]

/-- Coercing `nonZeroZeroDivisorsFinset S` to `Set S` recovers `nonZeroZeroDivisors S`. -/
@[simp]
theorem coe_nonZeroZeroDivisorsFinset (S : Type*) [MonoidWithZero S] [Fintype S] :
    (nonZeroZeroDivisorsFinset S : Set S) = nonZeroZeroDivisors S := by
  ext x
  simp

/-- Over a finite nontrivial monoid with zero, $|Z(S)| = |Z(S) \setminus \{0\}| + 1$. -/
theorem card_zeroDivisorsFinset_eq_card_nonZeroZeroDivisorsFinset_add_one (S : Type*)
    [MonoidWithZero S] [Fintype S] [Nontrivial S] :
    (zeroDivisorsFinset S).card = (nonZeroZeroDivisorsFinset S).card + 1 := by
  classical
  have hmem : (0 : S) ∈ zeroDivisorsFinset S := by
    simpa [coe_zeroDivisorsFinset] using zero_mem_zeroDivisors S
  have herase : (zeroDivisorsFinset S).erase 0 = nonZeroZeroDivisorsFinset S := by
    ext x
    simp
  rw [← Finset.card_erase_add_one hmem, herase]

/-- `Nat.card` of `zeroDivisors S` equals the cardinality of `zeroDivisorsFinset S`. -/
theorem natCard_zeroDivisors_eq_card_zeroDivisorsFinset (S : Type*) [MonoidWithZero S]
    [Fintype S] : Nat.card (zeroDivisors S) = (zeroDivisorsFinset S).card := by
  rw [← coe_zeroDivisorsFinset S, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- `Nat.card` of `nonZeroZeroDivisors S` equals the cardinality of `nonZeroZeroDivisorsFinset S`.
-/
theorem natCard_nonZeroZeroDivisors_eq_card_nonZeroZeroDivisorsFinset (S : Type*)
    [MonoidWithZero S] [Fintype S] :
    Nat.card (nonZeroZeroDivisors S) = (nonZeroZeroDivisorsFinset S).card := by
  rw [← coe_nonZeroZeroDivisorsFinset S, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The undirected zero-divisor graph $\Gamma(S)$ on the nonzero zero-divisors
$Z(S) \setminus \{0\}$ of a monoid with zero $S$, where distinct vertices $u \neq v$ are adjacent
if and only if $u v = 0$ or $v u = 0$. -/
def zeroDivisorGraph (S : Type*) [MonoidWithZero S] : SimpleGraph (nonZeroZeroDivisors S) where
  Adj u v := u ≠ v ∧ ((u : S) * (v : S) = 0 ∨ (v : S) * (u : S) = 0)
  symm := ⟨fun _ _ ⟨hne, hmul⟩ ↦ ⟨hne.symm, hmul.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `zeroDivisorGraph`. -/
theorem zeroDivisorGraph_def (S : Type*) [MonoidWithZero S] :
    zeroDivisorGraph S =
      { Adj := fun u v ↦ u ≠ v ∧ ((u : S) * (v : S) = 0 ∨ (v : S) * (u : S) = 0)
        symm := ⟨fun _ _ ⟨hne, hmul⟩ ↦ ⟨hne.symm, hmul.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  rfl

/-- Adjacency in `zeroDivisorGraph S` holds if and only if the vertices are distinct and multiply to
zero in at least one order. -/
@[simp, grind =]
theorem zeroDivisorGraph_adj {S : Type*} [MonoidWithZero S] {u v : nonZeroZeroDivisors S} :
    (zeroDivisorGraph S).Adj u v ↔
      u ≠ v ∧ ((u : S) * (v : S) = 0 ∨ (v : S) * (u : S) = 0) :=
  Iff.rfl

end ZeroDivisorGraph

/-! ### 2. Connectedness and universal diameter bound `≤ 3` -/

section ConnectedAndDiam

private lemma edist_le_one_of_mul_eq_zero {S : Type*} [MonoidWithZero S]
    {u v : nonZeroZeroDivisors S} (h : (u : S) * (v : S) = 0 ∨ (v : S) * (u : S) = 0) :
    (zeroDivisorGraph S).edist u v ≤ 1 := by
  rcases eq_or_ne u v with rfl | hne
  · simp
  · exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl ⟨hne, h⟩)

private lemma edist_le_two_via {S : Type*} [MonoidWithZero S] {u w v : nonZeroZeroDivisors S}
    (huw : (u : S) * (w : S) = 0 ∨ (w : S) * (u : S) = 0)
    (hwv : (w : S) * (v : S) = 0 ∨ (v : S) * (w : S) = 0) :
    (zeroDivisorGraph S).edist u v ≤ 2 := by
  calc
    (zeroDivisorGraph S).edist u v
      ≤ (zeroDivisorGraph S).edist u w + (zeroDivisorGraph S).edist w v :=
      SimpleGraph.edist_triangle
    _ ≤ 1 + 1 := add_le_add (edist_le_one_of_mul_eq_zero huw) (edist_le_one_of_mul_eq_zero hwv)
    _ = 2 := one_add_one_eq_two

private lemma edist_le_three_via {S : Type*} [MonoidWithZero S]
    {u x y v : nonZeroZeroDivisors S}
    (hux : (u : S) * (x : S) = 0 ∨ (x : S) * (u : S) = 0)
    (hxy : (x : S) * (y : S) = 0 ∨ (y : S) * (x : S) = 0)
    (hyv : (y : S) * (v : S) = 0 ∨ (v : S) * (y : S) = 0) :
    (zeroDivisorGraph S).edist u v ≤ 3 := by
  calc
    (zeroDivisorGraph S).edist u v
      ≤ (zeroDivisorGraph S).edist u x + (zeroDivisorGraph S).edist x v :=
      SimpleGraph.edist_triangle
    _ ≤ 1 + 2 := add_le_add (edist_le_one_of_mul_eq_zero hux) (edist_le_two_via hxy hyv)
    _ = 3 := by norm_num

/-- **Dolžan–Oblak diameter bound**: in the zero-divisor graph $\Gamma(S)$ of any monoid with zero
$S$, every pair of vertices has extended distance at most $3$. -/
theorem edist_zeroDivisorGraph_le_three {S : Type*} [MonoidWithZero S]
    (u v : nonZeroZeroDivisors S) :
    (zeroDivisorGraph S).edist u v ≤ 3 := by
  obtain ⟨hu0, a, ha0, hua⟩ := mem_nonZeroZeroDivisors_iff.mp u.2
  obtain ⟨hv0, b, hb0, hvb⟩ := mem_nonZeroZeroDivisors_iff.mp v.2
  let a' : nonZeroZeroDivisors S := ⟨a, mk_mem_nonZeroZeroDivisors ha0 hu0 hua.symm⟩
  let b' : nonZeroZeroDivisors S := ⟨b, mk_mem_nonZeroZeroDivisors hb0 hv0 hvb.symm⟩
  rcases hua with hua | hau <;> rcases hvb with hvb | hbv
  · -- Case `u * a = 0` and `v * b = 0`
    rcases eq_or_ne (a * (v : S)) 0 with hav | hav
    · exact (edist_le_two_via (w := a') (Or.inl hua) (Or.inl hav)).trans (by norm_num)
    · have huav : (u : S) * (a * (v : S)) = 0 := by rw [← mul_assoc, hua, zero_mul]
      have havb : (a * (v : S)) * b = 0 := by rw [mul_assoc, hvb, mul_zero]
      let w : nonZeroZeroDivisors S :=
        ⟨a * (v : S), mk_mem_nonZeroZeroDivisors hav hu0 (Or.inr huav)⟩
      exact edist_le_three_via (x := w) (y := b') (Or.inl huav) (Or.inl havb) (Or.inr hvb)
  · -- Case `u * a = 0` and `b * v = 0`
    rcases eq_or_ne (a * b) 0 with hab | hab
    · exact edist_le_three_via (x := a') (y := b') (Or.inl hua) (Or.inl hab) (Or.inl hbv)
    · have huab : (u : S) * (a * b) = 0 := by rw [← mul_assoc, hua, zero_mul]
      have habv : (a * b) * (v : S) = 0 := by rw [mul_assoc, hbv, mul_zero]
      let w : nonZeroZeroDivisors S := ⟨a * b, mk_mem_nonZeroZeroDivisors hab hu0 (Or.inr huab)⟩
      exact (edist_le_two_via (w := w) (Or.inl huab) (Or.inl habv)).trans (by norm_num)
  · -- Case `a * u = 0` and `v * b = 0`
    rcases eq_or_ne (b * a) 0 with hba | hba
    · exact edist_le_three_via (x := a') (y := b') (Or.inr hau) (Or.inr hba) (Or.inr hvb)
    · have hbau : (b * a) * (u : S) = 0 := by rw [mul_assoc, hau, mul_zero]
      have hvba : (v : S) * (b * a) = 0 := by rw [← mul_assoc, hvb, zero_mul]
      let w : nonZeroZeroDivisors S := ⟨b * a, mk_mem_nonZeroZeroDivisors hba hu0 (Or.inl hbau)⟩
      exact (edist_le_two_via (w := w) (Or.inr hbau) (Or.inr hvba)).trans (by norm_num)
  · -- Case `a * u = 0` and `b * v = 0`
    rcases eq_or_ne ((v : S) * a) 0 with hva | hva
    · exact (edist_le_two_via (w := a') (Or.inr hau) (Or.inr hva)).trans (by norm_num)
    · have hvau : ((v : S) * a) * (u : S) = 0 := by rw [mul_assoc, hau, mul_zero]
      have hbva : b * ((v : S) * a) = 0 := by rw [← mul_assoc, hbv, zero_mul]
      let w : nonZeroZeroDivisors S :=
        ⟨(v : S) * a, mk_mem_nonZeroZeroDivisors hva hu0 (Or.inl hvau)⟩
      exact edist_le_three_via (x := w) (y := b') (Or.inr hvau) (Or.inr hbva) (Or.inl hbv)

/-- The zero-divisor graph $\Gamma(S)$ of any monoid with zero $S$ is preconnected. -/
theorem preconnected_zeroDivisorGraph (S : Type*) [MonoidWithZero S] :
    (zeroDivisorGraph S).Preconnected := fun u v ↦
  SimpleGraph.edist_ne_top_iff_reachable.mp <|
    ne_top_of_le_ne_top (by decide : (3 : ℕ∞) ≠ ⊤) (edist_zeroDivisorGraph_le_three u v)

/-- Whenever $S$ possesses at least one nonzero zero-divisor, $\Gamma(S)$ is connected. -/
theorem connected_zeroDivisorGraph {S : Type*} [MonoidWithZero S]
    [Nonempty (nonZeroZeroDivisors S)] : (zeroDivisorGraph S).Connected :=
  ⟨preconnected_zeroDivisorGraph S⟩

/-- In the zero-divisor graph $\Gamma(S)$ of any monoid with zero $S$, the shortest-path distance
between any two vertices is at most $3$. -/
theorem dist_zeroDivisorGraph_le_three {S : Type*} [MonoidWithZero S]
    (u v : nonZeroZeroDivisors S) :
    (zeroDivisorGraph S).dist u v ≤ 3 :=
  ENat.toNat_le_of_le_natCast (edist_zeroDivisorGraph_le_three u v)

/-- The extended diameter of $\Gamma(S)$ is at most $3$ for any monoid with zero $S$. -/
theorem ediam_zeroDivisorGraph_le_three (S : Type*) [MonoidWithZero S] :
    (zeroDivisorGraph S).ediam ≤ 3 :=
  SimpleGraph.ediam_le_of_edist_le edist_zeroDivisorGraph_le_three

/-- The diameter of $\Gamma(S)$ is at most $3$ for any monoid with zero $S$. -/
theorem diam_zeroDivisorGraph_le_three (S : Type*) [MonoidWithZero S] :
    (zeroDivisorGraph S).diam ≤ 3 :=
  ENat.toNat_le_of_le_natCast (ediam_zeroDivisorGraph_le_three S)

end ConnectedAndDiam

/-! ### 3. Metric representations, neighborhoods, and twin resolving constraints -/

section MetricAndTwins

/-- The *metric representation* $r(v \mid W) = (d(v, w_1), \dots, d(v, w_k))$ of a vertex `v` with
respect to an ordered tuple `w : Fin k → V` of vertices in a simple graph `G`. -/
noncomputable def metricRep {V : Type*} (G : SimpleGraph V) {k : ℕ} (w : Fin k → V) (v : V) :
    Fin k → ℕ :=
  fun i ↦ G.dist v (w i)

/-- Definitional expansion of `metricRep`. -/
theorem metricRep_def {V : Type*} (G : SimpleGraph V) {k : ℕ} (w : Fin k → V) (v : V) :
    metricRep G w v = fun i ↦ G.dist v (w i) :=
  rfl

/-- Coordinatewise evaluation of `metricRep`. -/
@[simp, grind =]
theorem metricRep_apply {V : Type*} (G : SimpleGraph V) {k : ℕ} (w : Fin k → V) (v : V)
    (i : Fin k) : metricRep G w v i = G.dist v (w i) :=
  rfl

/-- On a connected graph `G`, the range of an ordered tuple `w : Fin k → V` is a metric generator
(resolving set) if and only if the metric representation map `metricRep G w` is injective. -/
theorem isMetricGenerator_range_iff_injective_metricRep {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (w : Fin k → V) :
    G.IsMetricGenerator (Set.range w) ↔ Function.Injective (metricRep G w) := by
  rw [hconn.isMetricGenerator_iff_dist]
  constructor
  · intro hgen x y hrep
    by_contra hxy
    obtain ⟨z, ⟨i, rfl⟩, hdist⟩ := hgen hxy
    have hi : G.dist x (w i) = G.dist y (w i) := congrFun hrep i
    rw [SimpleGraph.dist_comm (u := w i) (v := x),
      SimpleGraph.dist_comm (u := w i) (v := y)] at hdist
    exact hdist hi
  · intro hinj x y hxy
    have hne : metricRep G w x ≠ metricRep G w y := hinj.ne hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨w i, ⟨i, rfl⟩, ?_⟩
    rwa [SimpleGraph.dist_comm (u := w i) (v := x), SimpleGraph.dist_comm (u := w i) (v := y)]

/-- Two vertices `u` and `v` of a simple graph `G` are twins if and only if they are distinct and
share either the same open neighborhood $N(u) = N(v)$ or the same closed neighborhood
$N[u] = N[v]$. -/
theorem isTwin_iff_neighborSet_or_closedNeighborSet {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.IsTwin u v ↔
      u ≠ v ∧ (G.neighborSet u = G.neighborSet v ∨ G.closedNeighborSet u = G.closedNeighborSet v) :=
  by
  rw [SimpleGraph.isTwin_def, SimpleGraph.isFalseTwin_def, SimpleGraph.isTrueTwin_def,
    ← and_or_left]

/-- If `u` and `v` are twins in a simple graph `G` and `W` is a metric generator (resolving set) for
`G`, then `u ∈ W` or `v ∈ W`. -/
theorem mem_or_mem_of_isTwin_of_isMetricGenerator {V : Type*} {G : SimpleGraph V} {u v : V}
    {W : Set V} (ht : G.IsTwin u v) (hW : G.IsMetricGenerator W) : u ∈ W ∨ v ∈ W := by
  obtain ⟨z, hzW, hzuv⟩ := hW.inter_pair_nonempty_of_isTwin ht
  rcases hzuv with rfl | rfl
  · exact Or.inl hzW
  · exact Or.inr hzW

/-- Connected `dist`-formulation of the twin resolving lemma: if `u` and `v` are twins in a
connected graph `G` and `W` distinguishes all pairs of distinct vertices by natural-number distance,
then `u ∈ W` or `v ∈ W`. -/
theorem mem_or_mem_of_isTwin_of_dist_ne {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {W : Set V} (ht : G.IsTwin u v)
    (hW : ∀ x y : V, x ≠ y → ∃ w ∈ W, G.dist x w ≠ G.dist y w) : u ∈ W ∨ v ∈ W := by
  refine mem_or_mem_of_isTwin_of_isMetricGenerator ht (hconn.isMetricGenerator_iff_dist W |>.mpr ?_)
  intro x y hxy
  obtain ⟨w, hwW, hdist⟩ := hW x y hxy
  exact ⟨w, hwW, by rwa [SimpleGraph.dist_comm (u := w) (v := x),
    SimpleGraph.dist_comm (u := w) (v := y)]⟩

/-- For any finite set `T` of pairwise twin vertices and any metric generator `W`, at most one
element of `T` lies outside `W`. -/
theorem card_sdiff_le_one_of_pairwise_isTwin {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {T W : Finset V} (hT : (T : Set V).Pairwise G.IsTwin)
    (hW : G.IsMetricGenerator (W : Set V)) : (T \ W).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  by_contra hab
  obtain ⟨haT, haW⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbT, hbW⟩ := Finset.mem_sdiff.mp hb
  rcases mem_or_mem_of_isTwin_of_isMetricGenerator (hT haT hbT hab) hW with haW' | hbW'
  · exact haW haW'
  · exact hbW hbW'

/-- Every finite metric generator `W` intersects any finite pairwise-twin set `T` in at least
`T.card - 1` vertices. -/
theorem card_sub_one_le_card_inter_of_pairwise_isTwin {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {T W : Finset V} (hT : (T : Set V).Pairwise G.IsTwin)
    (hW : G.IsMetricGenerator (W : Set V)) : T.card - 1 ≤ (T ∩ W).card := by
  have hsdiff := card_sdiff_le_one_of_pairwise_isTwin hT hW
  have hpart := Finset.card_sdiff_add_card_inter T W
  omega

end MetricAndTwins

/-! ### 4. Elementary matrix units, zero rows/columns, and antiring matrix zero-divisors -/

section AntiringMatrices

/-- The elementary matrix unit $E_{ij} \in M_n(S)$ having `1` at entry `(i, j)` and `0`
elsewhere. -/
noncomputable def stdMatrix {n : ℕ} (S : Type*) [Zero S] [One S] (i j : Fin n) :
    Matrix (Fin n) (Fin n) S := by
  classical exact Matrix.single i j 1

/-- Definitional expansion of `stdMatrix` in terms of `Matrix.single`. -/
theorem stdMatrix_def {n : ℕ} (S : Type*) [Zero S] [One S] (i j : Fin n) :
    stdMatrix S i j = (by classical exact Matrix.single i j 1) :=
  rfl

/-- Entrywise evaluation of `stdMatrix S i j`. -/
@[simp, grind =]
theorem stdMatrix_apply {n : ℕ} (S : Type*) [Zero S] [One S] (i j r c : Fin n) :
    stdMatrix S i j r c = if i = r ∧ j = c then 1 else 0 := by
  classical simp [stdMatrix, Matrix.single_apply]

/-- Over a nontrivial `MulZeroOneClass`, every elementary matrix unit $E_{ij}$ is nonzero. -/
theorem stdMatrix_ne_zero {n : ℕ} {S : Type*} [MulZeroOneClass S] [Nontrivial S] (i j : Fin n) :
    stdMatrix S i j ≠ 0 := fun h ↦ by
  have hij : stdMatrix S i j i j = 0 := congr_fun₂ h i j
  rw [stdMatrix_apply, ite_eq_left (And.intro rfl rfl)] at hij
  exact one_ne_zero hij

/-- Entrywise evaluation of left multiplication by an elementary matrix unit $E_{ij} B$. -/
@[simp, grind =]
theorem stdMatrix_mul_apply {n : ℕ} {S : Type*} [Semiring S] (i j : Fin n)
    (B : Matrix (Fin n) (Fin n) S) (r c : Fin n) :
    (stdMatrix S i j * B) r c = if r = i then B j c else 0 := by
  rcases eq_or_ne r i with rfl | hne
  · simp [stdMatrix_def]
  · simp [stdMatrix_def, hne]

/-- Entrywise evaluation of right multiplication by an elementary matrix unit $A E_{ij}$. -/
@[simp, grind =]
theorem mul_stdMatrix_apply {n : ℕ} {S : Type*} [Semiring S] (A : Matrix (Fin n) (Fin n) S)
    (i j r c : Fin n) :
    (A * stdMatrix S i j) r c = if c = j then A r i else 0 := by
  rcases eq_or_ne c j with rfl | hne
  · simp [stdMatrix_def]
  · simp [stdMatrix_def, hne]

/-- The finset of row indices `i : Fin m` whose row in `A` is identically zero. -/
noncomputable def zeroRows {m n : ℕ} {S : Type*} [Zero S] (A : Matrix (Fin m) (Fin n) S) :
    Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ ∀ j : Fin n, A i j = 0

/-- Definitional characterization of `zeroRows`. -/
theorem zeroRows_def {m n : ℕ} {S : Type*} [Zero S] (A : Matrix (Fin m) (Fin n) S) :
    zeroRows A = (by classical exact Finset.univ.filter fun i ↦ ∀ j : Fin n, A i j = 0) :=
  rfl

/-- Row `i` belongs to `zeroRows A` if and only if `A i j = 0` for all `j`. -/
@[simp, grind =]
theorem mem_zeroRows_iff {m n : ℕ} {S : Type*} [Zero S] {A : Matrix (Fin m) (Fin n) S}
    {i : Fin m} : i ∈ zeroRows A ↔ ∀ j : Fin n, A i j = 0 := by
  classical simp [zeroRows]

/-- The finset of column indices `j : Fin n` whose column in `A` is identically zero. -/
noncomputable def zeroCols {m n : ℕ} {S : Type*} [Zero S] (A : Matrix (Fin m) (Fin n) S) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun j ↦ ∀ i : Fin m, A i j = 0

/-- Definitional characterization of `zeroCols`. -/
theorem zeroCols_def {m n : ℕ} {S : Type*} [Zero S] (A : Matrix (Fin m) (Fin n) S) :
    zeroCols A = (by classical exact Finset.univ.filter fun j ↦ ∀ i : Fin m, A i j = 0) :=
  rfl

/-- Column `j` belongs to `zeroCols A` if and only if `A i j = 0` for all `i`. -/
@[simp, grind =]
theorem mem_zeroCols_iff {m n : ℕ} {S : Type*} [Zero S] {A : Matrix (Fin m) (Fin n) S}
    {j : Fin n} : j ∈ zeroCols A ↔ ∀ i : Fin m, A i j = 0 := by
  classical simp [zeroCols]

/-- Every row of the zero matrix is a zero row. -/
@[simp]
theorem zeroRows_zero {m n : ℕ} (S : Type*) [Zero S] :
    zeroRows (0 : Matrix (Fin m) (Fin n) S) = Finset.univ := by
  ext i
  simp

/-- Every column of the zero matrix is a zero column. -/
@[simp]
theorem zeroCols_zero {m n : ℕ} (S : Type*) [Zero S] :
    zeroCols (0 : Matrix (Fin m) (Fin n) S) = Finset.univ := by
  ext j
  simp

/-- All rows of `A` are zero if and only if `A = 0`. -/
@[simp]
theorem zeroRows_eq_univ_iff {m n : ℕ} {S : Type*} [Zero S] {A : Matrix (Fin m) (Fin n) S} :
    zeroRows A = Finset.univ ↔ A = 0 := by
  rw [Finset.ext_iff, ← Matrix.ext_iff]
  simp

/-- All columns of `A` are zero if and only if `A = 0`. -/
@[simp]
theorem zeroCols_eq_univ_iff {m n : ℕ} {S : Type*} [Zero S] {A : Matrix (Fin m) (Fin n) S} :
    zeroCols A = Finset.univ ↔ A = 0 := by
  rw [Finset.ext_iff, ← Matrix.ext_iff]
  simp only [mem_zeroCols_iff, Finset.mem_univ, iff_true, Matrix.zero_apply]
  exact forall_comm

/-- `zeroRows A` is a strict subset of `Finset.univ` if and only if `A ≠ 0`. -/
theorem zeroRows_ssubset_univ_iff {m n : ℕ} {S : Type*} [Zero S] {A : Matrix (Fin m) (Fin n) S} :
    zeroRows A ⊂ Finset.univ ↔ A ≠ 0 := by
  rw [Finset.ssubset_iff_subset_ne, and_iff_right (Finset.subset_univ _), Ne, zeroRows_eq_univ_iff]

/-- `zeroCols A` is a strict subset of `Finset.univ` if and only if `A ≠ 0`. -/
theorem zeroCols_ssubset_univ_iff {m n : ℕ} {S : Type*} [Zero S] {A : Matrix (Fin m) (Fin n) S} :
    zeroCols A ⊂ Finset.univ ↔ A ≠ 0 := by
  rw [Finset.ssubset_iff_subset_ne, and_iff_right (Finset.subset_univ _), Ne, zeroCols_eq_univ_iff]

/-- Over a nontrivial `MulZeroOneClass`, the zero rows of $E_{ij}$ are all rows except `i`. -/
@[simp]
theorem zeroRows_stdMatrix {n : ℕ} (S : Type*) [MulZeroOneClass S] [Nontrivial S] (i j : Fin n) :
    zeroRows (stdMatrix S i j) = Finset.univ.erase i := by
  ext r
  simp only [mem_zeroRows_iff, stdMatrix_apply, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro h rfl
    have hij := h j
    rw [ite_eq_left (And.intro rfl rfl)] at hij
    exact one_ne_zero hij
  · intro hri c
    exact ite_eq_right_iff.mpr fun ⟨hir, _⟩ ↦ absurd hir.symm hri

/-- Over a nontrivial `MulZeroOneClass`, the zero columns of $E_{ij}$ are all columns except
`j`. -/
@[simp]
theorem zeroCols_stdMatrix {n : ℕ} (S : Type*) [MulZeroOneClass S] [Nontrivial S] (i j : Fin n) :
    zeroCols (stdMatrix S i j) = Finset.univ.erase j := by
  ext c
  simp only [mem_zeroCols_iff, stdMatrix_apply, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro h rfl
    have hij := h i
    rw [ite_eq_left (And.intro rfl rfl)] at hij
    exact one_ne_zero hij
  · intro hcj r
    exact ite_eq_right_iff.mpr fun ⟨_, hjc⟩ ↦ absurd hjc.symm hcj

/-- Over an entire zero-sum-free semiring `S`, a matrix product `A * B` vanishes if and only if
every nonzero column index of `A` is a zero row index of `B`. -/
theorem matrix_mul_eq_zero_iff {l m n : ℕ} {S : Type*} [Semiring S] [NoZeroDivisors S]
    [IsZeroSumFree S] (A : Matrix (Fin l) (Fin m) S) (B : Matrix (Fin m) (Fin n) S) :
    A * B = 0 ↔ Finset.univ \ zeroCols A ⊆ zeroRows B := by
  rw [← Matrix.ext_iff, Finset.subset_iff]
  simp only [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_zero_iff_of_isZeroSumFree,
    Finset.mem_univ, forall_true_left, mul_eq_zero, Finset.mem_sdiff, mem_zeroCols_iff,
    mem_zeroRows_iff, true_and, not_forall]
  exact ⟨fun h k ⟨i, hi⟩ j ↦ (h i j k).resolve_left hi,
    fun h i j k ↦ or_iff_not_imp_left.mpr fun hik ↦ h ⟨i, hik⟩ j⟩

/-- Left multiplication by $E_{ij}$ annihilates `B` if and only if row `j` of `B` is zero. -/
@[simp]
theorem stdMatrix_mul_eq_zero_iff {n : ℕ} {S : Type*} [Semiring S] (i j : Fin n)
    (B : Matrix (Fin n) (Fin n) S) : stdMatrix S i j * B = 0 ↔ j ∈ zeroRows B := by
  rw [← Matrix.ext_iff, mem_zeroRows_iff]
  constructor
  · intro h c
    simpa using h i c
  · intro hj r c
    rw [stdMatrix_mul_apply]
    split_ifs
    · exact hj c
    · rfl

/-- Right multiplication by $E_{ij}$ annihilates `A` if and only if column `i` of `A` is zero. -/
@[simp]
theorem mul_stdMatrix_eq_zero_iff {n : ℕ} {S : Type*} [Semiring S]
    (A : Matrix (Fin n) (Fin n) S) (i j : Fin n) : A * stdMatrix S i j = 0 ↔ i ∈ zeroCols A := by
  rw [← Matrix.ext_iff, mem_zeroCols_iff]
  constructor
  · intro h r
    simpa using h r j
  · intro hi r c
    rw [mul_stdMatrix_apply]
    split_ifs
    · exact hi r
    · rfl

/-- Over a nontrivial entire zero-sum-free semiring `S` with `1 ≤ n`, a matrix `A ∈ M_n(S)` is a
two-sided zero-divisor if and only if `A` has at least one zero row or at least one zero column. -/
theorem mem_zeroDivisors_matrix_iff {n : ℕ} {S : Type*} [Semiring S] [NoZeroDivisors S]
    [IsZeroSumFree S] [Nontrivial S] (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) S) :
    A ∈ zeroDivisors (Matrix (Fin n) (Fin n) S) ↔
      (zeroRows A).Nonempty ∨ (zeroCols A).Nonempty := by
  constructor
  · rintro ⟨B, hB0, hAB | hBA⟩
    · obtain ⟨k, hk⟩ := (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mp
        (zeroRows_ssubset_univ_iff.mpr hB0)
      have hkA : k ∈ zeroCols A := by
        by_contra hkA
        exact hk.2 (matrix_mul_eq_zero_iff A B |>.mp hAB (Finset.mem_sdiff.mpr ⟨hk.1, hkA⟩))
      exact Or.inr ⟨k, hkA⟩
    · obtain ⟨k, hk⟩ := (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mp
        (zeroCols_ssubset_univ_iff.mpr hB0)
      have hkA : k ∈ zeroRows A := by
        by_contra hkA
        have hsub := matrix_mul_eq_zero_iff B A |>.mp hBA (Finset.mem_sdiff.mpr ⟨hk.1, hk.2⟩)
        exact hkA hsub
      exact Or.inl ⟨k, hkA⟩
  · have i₀ : Fin n := ⟨0, hn⟩
    rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨stdMatrix S i₀ i, stdMatrix_ne_zero i₀ i,
        Or.inr ((stdMatrix_mul_eq_zero_iff i₀ i A).mpr hi)⟩
    · exact ⟨stdMatrix S j i₀, stdMatrix_ne_zero j i₀,
        Or.inl ((mul_stdMatrix_eq_zero_iff A j i₀).mpr hj)⟩

/-- Over a nontrivial entire zero-sum-free semiring `S`, a matrix `A ∈ M_n(S)` is a nonzero
zero-divisor if and only if `A ≠ 0` and `A` has at least one zero row or at least one zero
column. -/
theorem mem_nonZeroZeroDivisors_matrix_iff {n : ℕ} {S : Type*} [Semiring S] [NoZeroDivisors S]
    [IsZeroSumFree S] [Nontrivial S] (A : Matrix (Fin n) (Fin n) S) :
    A ∈ nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S) ↔
      A ≠ 0 ∧ ((zeroRows A).Nonempty ∨ (zeroCols A).Nonempty) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA0 : A = 0 := Subsingleton.elim A 0
    simp [hA0]
  · rw [nonZeroZeroDivisors_def, Set.mem_sdiff, Set.mem_singleton_iff,
      mem_zeroDivisors_matrix_iff hn, and_comm]

/-- For `2 ≤ n` and any nontrivial entire zero-sum-free semiring `S`, the vertex set
`nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)` is nonempty. -/
theorem nonempty_nonZeroZeroDivisors_matrix {n : ℕ} {S : Type*} [Semiring S] [NoZeroDivisors S]
    [IsZeroSumFree S] [Nontrivial S] (hn : 2 ≤ n) :
    Nonempty (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by simp [i₀, i₁]
  refine ⟨⟨stdMatrix S i₀ i₀, (mem_nonZeroZeroDivisors_matrix_iff _).mpr ⟨stdMatrix_ne_zero i₀ i₀,
    Or.inl ⟨i₁, ?_⟩⟩⟩⟩
  rw [zeroRows_stdMatrix]
  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩

/-- For `2 ≤ n` and any nontrivial entire zero-sum-free semiring `S`, the matrix zero-divisor graph
$\Gamma(M_n(S))$ is connected. -/
theorem connected_zeroDivisorGraph_matrix {n : ℕ} {S : Type*} [Semiring S] [NoZeroDivisors S]
    [IsZeroSumFree S] [Nontrivial S] (hn : 2 ≤ n) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).Connected := by
  have := nonempty_nonZeroZeroDivisors_matrix (S := S) hn
  exact connected_zeroDivisorGraph

end AntiringMatrices

/-! ### 5. Rectangular inclusion-exclusion for matrices with no zero row or column -/

section InclusionExclusion

/-- The finset of $r \times c$ matrices over a finite type `S` with `0` that have no zero row and no
zero column. -/
noncomputable def noZeroRowColFinset (r c : ℕ) (S : Type*) [Zero S] [Fintype S] :
    Finset (Matrix (Fin r) (Fin c) S) := by
  classical exact Finset.univ.filter fun A ↦ zeroRows A = ∅ ∧ zeroCols A = ∅

/-- Definitional characterization of `noZeroRowColFinset`. -/
theorem noZeroRowColFinset_def (r c : ℕ) (S : Type*) [Zero S] [Fintype S] :
    noZeroRowColFinset r c S =
      (by classical exact Finset.univ.filter fun A ↦ zeroRows A = ∅ ∧ zeroCols A = ∅) :=
  rfl

/-- Membership in `noZeroRowColFinset r c S` holds if and only if both `zeroRows A` and `zeroCols A`
are empty. -/
@[simp, grind =]
theorem mem_noZeroRowColFinset_iff {r c : ℕ} {S : Type*} [Zero S] [Fintype S]
    {A : Matrix (Fin r) (Fin c) S} :
    A ∈ noZeroRowColFinset r c S ↔ zeroRows A = ∅ ∧ zeroCols A = ∅ := by
  classical simp [noZeroRowColFinset]

private lemma card_row_nonzero_outside {c : ℕ} {S : Type*} [Zero S] [Fintype S] [DecidableEq S]
    (t : Finset (Fin c)) :
    ((Finset.univ.filter fun v : Fin c → S ↦
        (∀ j ∈ t, v j = 0) ∧ ¬ ∀ j : Fin c, v j = 0).card : ℤ) =
      (Fintype.card S : ℤ) ^ (c - t.card) - 1 := by
  let U : Finset (Fin c → S) :=
    Fintype.piFinset fun j : Fin c ↦ if j ∈ t then ({0} : Finset S) else Finset.univ
  have hU_mem : ∀ v : Fin c → S, v ∈ U ↔ ∀ j ∈ t, v j = 0 := fun v ↦ by
    rw [Fintype.mem_piFinset]
    refine ⟨fun hv j hj ↦ ?_, fun hv j ↦ ?_⟩
    · simpa [hj] using hv j
    · by_cases hj : j ∈ t
      · simp [hj, hv j hj]
      · simp [hj]
  have h0_mem : (0 : Fin c → S) ∈ U := (hU_mem 0).mpr fun _ _ ↦ rfl
  have hfilt_eq :
      (Finset.univ.filter fun v : Fin c → S ↦ (∀ j ∈ t, v j = 0) ∧ ¬ ∀ j : Fin c, v j = 0) =
        U.erase 0 := by
    ext v
    have hv0 : (∀ j : Fin c, v j = 0) ↔ v = 0 := by
      simp [funext_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hU_mem, hv0,
      and_comm]
  have hU_card : U.card = Fintype.card S ^ (c - t.card) := by
    rw [Fintype.card_piFinset]
    have hsplit := Finset.prod_bij (s := t) (t := t) (fun j _ ↦ j) (fun _ hj ↦ hj)
      (fun _ _ _ _ h ↦ h) (fun j hj ↦ ⟨j, hj, rfl⟩)
      (fun j hj ↦ by simp [hj] : ∀ j ∈ t,
        (if j ∈ t then ({0} : Finset S) else Finset.univ).card = 1)
    have hprod_compl :
        (∏ j ∈ Finset.univ \ t, (if j ∈ t then ({0} : Finset S) else Finset.univ).card) =
          Fintype.card S ^ (c - t.card) := by
      have hcongr :
          (∏ j ∈ Finset.univ \ t, (if j ∈ t then ({0} : Finset S) else Finset.univ).card) =
            ∏ _j ∈ Finset.univ \ t, Fintype.card S :=
        Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
      rw [hcongr, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ t),
        Finset.card_univ, Fintype.card_fin]
    rw [← Finset.prod_sdiff (Finset.subset_univ t), hprod_compl, hsplit, Finset.prod_const_one,
      mul_one]
  rw [hfilt_eq]
  have herase : ((U.erase 0).card : ℤ) + 1 = ((Fintype.card S : ℤ) ^ (c - t.card)) := by
    have hnat : (U.erase 0).card + 1 = Fintype.card S ^ (c - t.card) :=
      (Finset.card_erase_add_one h0_mem).trans hU_card
    exact_mod_cast hnat
  linarith

/-- **Rectangular inclusion-exclusion**: for any `r, c : ℕ` and any finite type `S` with `0`, the
number of $r \times c$ matrices over `S` having no zero row and no zero column equals
$$\sum_{k=0}^{c} (-1)^k \binom{c}{k} \bigl(|S|^{c - k} - 1\bigr)^r.$$ -/
theorem card_noZeroRowColFinset_int (r c : ℕ) (S : Type*) [Zero S] [Fintype S] :
    ((noZeroRowColFinset r c S).card : ℤ) =
      ∑ k ∈ Finset.range (c + 1),
        (-1 : ℤ) ^ k * (c.choose k : ℤ) * ((Fintype.card S : ℤ) ^ (c - k) - 1) ^ r := by
  classical
  let α := {A : Matrix (Fin r) (Fin c) S // zeroRows A = ∅}
  let S_col : Fin c → Finset α := fun j ↦ Finset.univ.filter fun A : α ↦ j ∈ zeroCols A.1
  have hbij_noZero :
      (noZeroRowColFinset r c S).card =
        ((Finset.univ : Finset (Fin c)).inf fun j ↦ (S_col j)ᶜ).card := by
    refine Finset.card_bij (fun A hA ↦ ⟨A, (mem_noZeroRowColFinset_iff.mp hA).1⟩) ?_ ?_ ?_
    · intro A hA
      obtain ⟨_, hc⟩ := mem_noZeroRowColFinset_iff.mp hA
      rw [Finset.mem_inf]
      intro j _
      rw [Finset.mem_compl]
      intro hj
      simp only [S_col, Finset.mem_filter, Finset.mem_univ, true_and, hc] at hj
      exact Finset.notMem_empty j hj
    · intro A₁ _ A₂ _ hEq
      exact congrArg Subtype.val hEq
    · intro A hA
      refine ⟨A.1, mem_noZeroRowColFinset_iff.mpr ⟨A.2, ?_⟩, rfl⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hmem := Finset.mem_inf.mp hA j (Finset.mem_univ j)
      exact Finset.mem_compl.mp hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hj⟩)
  rw [hbij_noZero, Finset.inclusion_exclusion_card_inf_compl]
  have hinf_card : ∀ t : Finset (Fin c),
      ((t.inf S_col).card : ℤ) = ((Fintype.card S : ℤ) ^ (c - t.card) - 1) ^ r := by
    intro t
    let rowSet : Finset (Fin c → S) :=
      Finset.univ.filter fun v : Fin c → S ↦ (∀ j ∈ t, v j = 0) ∧ ¬ ∀ j : Fin c, v j = 0
    have hcard_eq : (t.inf S_col).card = (Fintype.piFinset fun _ : Fin r ↦ rowSet).card := by
      refine Finset.card_bij (fun A _ i j ↦ A.1 i j) ?_ ?_ ?_
      · intro A hA
        rw [Fintype.mem_piFinset]
        intro i
        have hi_nz : ¬ ∀ j : Fin c, A.1 i j = 0 := by
          have hzr := A.2
          rw [Finset.eq_empty_iff_forall_notMem] at hzr
          simpa [mem_zeroRows_iff] using hzr i
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun j hj ↦ ?_, hi_nz⟩⟩
        have hjA := Finset.mem_inf.mp hA j hj
        simp only [S_col, Finset.mem_filter, Finset.mem_univ, true_and, mem_zeroCols_iff] at hjA
        exact hjA i
      · intro A₁ _ A₂ _ hEq
        ext i j
        exact congr_fun₂ hEq i j
      · intro f hf
        have hf' : ∀ i : Fin r, (∀ j ∈ t, f i j = 0) ∧ ¬ ∀ j : Fin c, f i j = 0 := fun i ↦
          (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2
        have hzr : zeroRows (Matrix.of f) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i
          simpa [mem_zeroRows_iff] using (hf' i).2
        refine ⟨⟨Matrix.of f, hzr⟩, ?_, rfl⟩
        rw [Finset.mem_inf]
        intro j hj
        simp only [S_col, Finset.mem_filter, Finset.mem_univ, true_and, mem_zeroCols_iff,
          Matrix.of_apply]
        exact fun i ↦ (hf' i).1 j hj
    rw [hcard_eq, Fintype.card_piFinset_const, Nat.cast_pow, card_row_nonzero_outside t]
  calc
    (∑ t ∈ (Finset.univ : Finset (Fin c)).powerset, (-1 : ℤ) ^ t.card * ((t.inf S_col).card : ℤ))
      = ∑ t ∈ (Finset.univ : Finset (Fin c)).powerset,
          (-1 : ℤ) ^ t.card * ((Fintype.card S : ℤ) ^ (c - t.card) - 1) ^ r :=
      Finset.sum_congr rfl fun t _ ↦ by rw [hinf_card t]
    _ = ∑ k ∈ Finset.range ((Finset.univ : Finset (Fin c)).card + 1),
          ∑ t ∈ (Finset.univ : Finset (Fin c)).powersetCard k,
            (-1 : ℤ) ^ t.card * ((Fintype.card S : ℤ) ^ (c - t.card) - 1) ^ r :=
      Finset.sum_powerset _ _
    _ = ∑ k ∈ Finset.range (c + 1),
          (-1 : ℤ) ^ k * (c.choose k : ℤ) * ((Fintype.card S : ℤ) ^ (c - k) - 1) ^ r := by
      rw [Finset.card_univ, Fintype.card_fin]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_powersetCard k Finset.univ
        (fun m ↦ (-1 : ℤ) ^ m * ((Fintype.card S : ℤ) ^ (c - m) - 1) ^ r)]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end InclusionExclusion

end Papers.arxiv_2111_07717
