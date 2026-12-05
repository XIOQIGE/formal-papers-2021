module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Hadrien Mélot, Sébastien
   Bonte, Gauvain Devillez, Pierre Hauweele, "Upper bounds on the average number of colors in
   the non-equivalent colorings of a graph", arXiv:2105.01120v1,
   https://arxiv.org/abs/2105.01120, DOI: https://doi.org/10.1007/s00373-023-02637-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01120.Basic

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.DisjointUnion
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families

/-!
# Complete-Graph Addition Sums and Four-Cycle Decomposition (`arXiv:2105.01120v1`)

Step recurrences and polynomial-weighted graphical Bell and graphical two-Bell summation formulas
for disjoint unions with small complete graphs (`K₁`, `K₂`, `K₃`, `K₃ ⊕g K₁`) and the `4`-cycle
(`cycleGraph 4`), from Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, and Pierre
Hauweele, *Upper bounds on the average number of colors in the non-equivalent colorings of a
graph* (`arXiv:2105.01120v1`).

## Main declarations

- **Complete-graph step recurrence and `K₁` sums**:
  `colorPartitionCount_sum_top_eq_zero_of_lt`, `colorPartitionCount_sum_top_succ`,
  `graphicalBell_sum_top_one`, `graphicalTwoBell_sum_top_one`.
- **Specializations of the `K_r` addition identity and polynomial sums for `K₂` and `K₃`**:
  `colorPartitionCount_sum_top_eq_sum_range`, `colorPartitionCount_sum_complete_two`,
  `colorPartitionCount_sum_complete_three`, `graphicalBell_sum_complete_two_range`,
  `graphicalTwoBell_sum_complete_two_range`, `graphicalBell_sum_complete_three_range`,
  `graphicalTwoBell_sum_complete_three_range`, `graphicalBell_sum_complete_two`,
  `graphicalTwoBell_sum_complete_two`, `graphicalBell_sum_complete_three`,
  `graphicalTwoBell_sum_complete_three`.
- **Polynomial sums for `G ⊕g K₃ ⊕g K₁`**:
  `graphicalBell_sum_complete_three_one_range`, `graphicalTwoBell_sum_complete_three_one_range`,
  `graphicalBell_sum_complete_three_one`, `graphicalTwoBell_sum_complete_three_one`.
- **Decomposition of `G ⊕g C₄` via `K₃ ⊕g K₁`, `K₃`, and `K₂`**:
  `colorPartitionCount_sum_cycleGraph_four_add`, `colorPartitionCount_sum_cycleGraph_four`,
  `graphicalBell_sum_cycleGraph_four_add`, `graphicalBell_sum_cycleGraph_four`,
  `graphicalTwoBell_sum_cycleGraph_four_add`, `graphicalTwoBell_sum_cycleGraph_four`,
  and `completeGraphSums_witness`.

## Source correspondence

Corresponds to `avcolUB.tex` (`arXiv:2105.01120v1`):

- Section 4 (`\eqref{eq_addingKr}`, lines 721–724): `colorPartitionCount_sum_top_eq_sum_range`,
  `colorPartitionCount_sum_complete_two`, `colorPartitionCount_sum_complete_three`.
- Section 4 (Lemma 4.6, ``, lines 706–736):
  `graphicalBell_sum_complete_two`, `graphicalTwoBell_sum_complete_two`,
  `graphicalBell_sum_complete_three`, `graphicalTwoBell_sum_complete_three` (and `*_range` forms).
- Section 4 (Lemma 4.7, ``, lines 754–797):
  `graphicalBell_sum_complete_three_one`, `graphicalTwoBell_sum_complete_three_one` (and `*_range`
  forms).
- Section 4 (`C₄` decomposition inside Theorem 4.8, lines 846–858):
  `colorPartitionCount_sum_cycleGraph_four_add`, `colorPartitionCount_sum_cycleGraph_four`,
  `graphicalBell_sum_cycleGraph_four_add`, `graphicalBell_sum_cycleGraph_four`,
  `graphicalTwoBell_sum_cycleGraph_four_add`, `graphicalTwoBell_sum_cycleGraph_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01120

open SimpleGraph
open scoped Nat

section StepRecurrenceAndHelpers

private lemma finset_Ico_succ_eq_Icc (n : ℕ) : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
  ext x; simp

private lemma sum_range_succ_eq_sum_range {M : Type*} [AddCommMonoid M] {n : ℕ} {f : ℕ → M}
    (h0 : f 0 = 0) (hlast : f (n + 1) = 0) :
    ∑ k ∈ Finset.range (n + 1), f (k + 1) = ∑ k ∈ Finset.range (n + 1), f k := by
  have h1 : (∑ k ∈ Finset.range (n + 1), f (k + 1)) + f 0 =
      (∑ k ∈ Finset.range (n + 1), f k) + f (n + 1) := by
    rw [← Finset.sum_range_succ' f (n + 1), Finset.sum_range_succ]
  rw [h0, hlast, add_zero, add_zero] at h1
  exact h1

private lemma sum_range_mul_colorPartitionCount_eq_Icc {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (w : ℕ → ℕ) :
    ∑ k ∈ Finset.range (Nat.card V + 1), w k * G.colorPartitionCount k =
      ∑ k ∈ Finset.Icc 1 (Nat.card V), w k * G.colorPartitionCount k := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
    G.colorPartitionCount_zero_of_nonempty, mul_zero, zero_add]
  simp only [Nat.succ_eq_add_one, zero_add, finset_Ico_succ_eq_Icc]

private def sumTopZeroIso {V : Type*} (G : SimpleGraph V) :
    G ⊕g (⊤ : SimpleGraph (Fin 0)) ≃g G where
  toEquiv := Equiv.sumEmpty V (Fin 0)
  map_rel_iff' := by
    rintro (a | i) (b | j); exacts [by simp, Fin.elim0 j, Fin.elim0 i, Fin.elim0 i]

/-- For `m < r`, `G ⊕g (⊤ : SimpleGraph (Fin r))` has no `m`-color partitions:
`S(G ⊕g K_r, m) = 0`. -/
theorem colorPartitionCount_sum_top_eq_zero_of_lt {V : Type*} [Finite V]
    (G : SimpleGraph V) {r m : ℕ} (hmr : m < r) :
    (G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount m = 0 := by
  rw [colorPartitionCount_sum_top_eq_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Nat.choose_eq_zero_of_lt (by omega : m - i < r - i), zero_mul, zero_mul, zero_mul]

/-- Step recurrence for adding one vertex to a complete summand:
`S(G ⊕g K_{r+1}, k + 1) = (k + 1 - r) * S(G ⊕g K_r, k + 1) + S(G ⊕g K_r, k)`. -/
theorem colorPartitionCount_sum_top_succ {V : Type*} [Finite V]
    (G : SimpleGraph V) (r k : ℕ) :
    (G ⊕g (⊤ : SimpleGraph (Fin (r + 1)))).colorPartitionCount (k + 1) =
      (k + 1 - r) * (G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount (k + 1) +
        (G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount k := by
  rcases lt_or_ge k r with hkr | hrk
  · rw [colorPartitionCount_sum_top_eq_zero_of_lt G (by omega : k + 1 < r + 1),
      colorPartitionCount_sum_top_eq_zero_of_lt G hkr, show k + 1 - r = 0 by omega,
      zero_mul, zero_add]
  · have hterm : ∀ m d i : ℕ,
        Nat.choose (m - i) (d - i) * Nat.choose d i * (d - i)! *
            G.colorPartitionCount (m - i) =
          (m - i).descFactorial (d - i) * Nat.choose d i * G.colorPartitionCount (m - i) :=
      fun m d i ↦ by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    rw [colorPartitionCount_sum_top_eq_sum G (r + 1) (k + 1),
      colorPartitionCount_sum_top_eq_sum G r (k + 1),
      colorPartitionCount_sum_top_eq_sum G r k,
      min_eq_left (by omega : r + 1 ≤ k + 1), min_eq_left (by omega : r ≤ k + 1),
      min_eq_left hrk]
    simp_rw [hterm]
    rw [Finset.sum_range_succ' _ (r + 1)]
    have hsplit :
        ∑ j ∈ Finset.range (r + 1),
            (k + 1 - (j + 1)).descFactorial (r + 1 - (j + 1)) *
              Nat.choose (r + 1) (j + 1) * G.colorPartitionCount (k + 1 - (j + 1)) =
          (∑ j ∈ Finset.range (r + 1),
              (k - j).descFactorial (r - j) * Nat.choose r j *
                G.colorPartitionCount (k - j)) +
            ∑ j ∈ Finset.range (r + 1),
              (k - j).descFactorial (r - j) * Nat.choose r (j + 1) *
                G.colorPartitionCount (k - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ]
      ring
    rw [hsplit]
    have hdrop :
        (∑ j ∈ Finset.range (r + 1),
            (k - j).descFactorial (r - j) * Nat.choose r (j + 1) *
              G.colorPartitionCount (k - j)) +
          ((k + 1 - 0).descFactorial (r + 1 - 0) * Nat.choose (r + 1) 0 *
            G.colorPartitionCount (k + 1 - 0)) =
        ∑ i ∈ Finset.range (r + 1),
          (k + 1 - i).descFactorial (r + 1 - i) * Nat.choose r i *
            G.colorPartitionCount (k + 1 - i) := by
      rw [Finset.sum_range_succ _ r, Nat.choose_succ_self, mul_zero, zero_mul, add_zero]
      conv_rhs => rw [Finset.sum_range_succ' _ r]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
      · simp
    have hfactor :
        ∑ i ∈ Finset.range (r + 1),
            (k + 1 - i).descFactorial (r + 1 - i) * Nat.choose r i *
              G.colorPartitionCount (k + 1 - i) =
          (k + 1 - r) * ∑ i ∈ Finset.range (r + 1),
            (k + 1 - i).descFactorial (r - i) * Nat.choose r i *
              G.colorPartitionCount (k + 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [show r + 1 - i = (r - i) + 1 by omega, Nat.descFactorial_succ,
        show k + 1 - i - (r - i) = k + 1 - r by omega]
      ring
    linarith [hdrop, hfactor]

private lemma sum_weighted_sum_top_succ {V : Type*} [Finite V] (G : SimpleGraph V) (r : ℕ)
    (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (Nat.card V + (r + 1) + 1),
        f k * ((G ⊕g (⊤ : SimpleGraph (Fin (r + 1)))).colorPartitionCount k : ℤ) =
      ∑ k ∈ Finset.range (Nat.card V + r + 1),
        (((k : ℤ) - (r : ℤ)) * f k + f (k + 1)) *
          ((G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount k : ℤ) := by
  let N := Nat.card V + r + 1
  have hS0_succ : ((G ⊕g (⊤ : SimpleGraph (Fin (r + 1)))).colorPartitionCount 0 : ℤ) = 0 := by
    have : Nonempty (V ⊕ Fin (r + 1)) := ⟨Sum.inr 0⟩
    simp [SimpleGraph.colorPartitionCount_zero_of_nonempty]
  have hS0_r : ((0 : ℤ) - (r : ℤ)) * f 0 *
      ((G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount 0 : ℤ) = 0 := by
    cases r with
    | zero => simp
    | succ r' =>
      have : Nonempty (V ⊕ Fin (r' + 1)) := ⟨Sum.inr 0⟩
      simp [SimpleGraph.colorPartitionCount_zero_of_nonempty]
  have hSN : ((G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount N : ℤ) = 0 := by
    have hlt : Nat.card (V ⊕ Fin r) < N := by
      rw [Nat.card_sum, Nat.card_fin]; dsimp only [N]; omega
    simp [SimpleGraph.colorPartitionCount_eq_zero_of_lt hlt]
  have hN_eq : Nat.card V + (r + 1) + 1 = N + 1 := by dsimp only [N]; omega
  rw [hN_eq, Finset.sum_range_succ' _ N, hS0_succ, mul_zero, add_zero]
  have hstep :
      ∑ k ∈ Finset.range N, f (k + 1) *
          ((G ⊕g (⊤ : SimpleGraph (Fin (r + 1)))).colorPartitionCount (k + 1) : ℤ) =
        ∑ k ∈ Finset.range N, f (k + 1) * ((k + 1 : ℤ) - (r : ℤ)) *
            ((G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount (k + 1) : ℤ) +
          ∑ k ∈ Finset.range N, f (k + 1) *
            ((G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount k : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrec := colorPartitionCount_sum_top_succ G r k
    have hterm : ((k + 1 - r : ℕ) : ℤ) *
          ((G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount (k + 1) : ℤ) =
        ((k + 1 : ℤ) - (r : ℤ)) *
          ((G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount (k + 1) : ℤ) := by
      rcases lt_or_ge (k + 1) r with hlt | hle
      · simp [colorPartitionCount_sum_top_eq_zero_of_lt G hlt]
      · rw [Int.ofNat_sub hle]; push_cast; rfl
    have hz : ((G ⊕g (⊤ : SimpleGraph (Fin (r + 1)))).colorPartitionCount (k + 1) : ℤ) =
        ((k + 1 : ℤ) - (r : ℤ)) *
          ((G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount (k + 1) : ℤ) +
          ((G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount k : ℤ) := by
      have hz' := congrArg (Nat.cast (R := ℤ)) hrec
      push_cast at hz'
      simpa [hterm] using hz'
    rw [hz]; ring
  have hshift1 :
      ∑ k ∈ Finset.range N, f (k + 1) * ((k + 1 : ℤ) - (r : ℤ)) *
          ((G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount (k + 1) : ℤ) =
        ∑ m ∈ Finset.range N, ((m : ℤ) - (r : ℤ)) * f m *
          ((G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount m : ℤ) := by
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by dsimp only [N]; omega⟩
    rw [hM, ← sum_range_succ_eq_sum_range (n := M)
      (f := fun m ↦ ((m : ℤ) - (r : ℤ)) * f m *
        ((G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount m : ℤ))
      (by simpa [mul_assoc] using hS0_r) (by rw [← hM, hSN, mul_zero])]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hstep, hshift1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma sum_weighted_sum_top_zero {V : Type*} [Finite V] (G : SimpleGraph V) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (Nat.card V + 0 + 1),
        f k * ((G ⊕g (⊤ : SimpleGraph (Fin 0))).colorPartitionCount k : ℤ) =
      ∑ k ∈ Finset.range (Nat.card V + 1), f k * (G.colorPartitionCount k : ℤ) :=
  Finset.sum_congr rfl fun k _ ↦ by rw [(sumTopZeroIso G).colorPartitionCount_eq k]

private lemma sum_weighted_sum_top_two {V : Type*} [Finite V] (G : SimpleGraph V) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (Nat.card V + 2 + 1),
        f k * ((G ⊕g (⊤ : SimpleGraph (Fin 2))).colorPartitionCount k : ℤ) =
      ∑ k ∈ Finset.range (Nat.card V + 1),
        (((k : ℤ) ^ 2 - (k : ℤ)) * f k + 2 * (k : ℤ) * f (k + 1) + f (k + 2)) *
          (G.colorPartitionCount k : ℤ) := by
  rw [show Nat.card V + 2 + 1 = Nat.card V + (1 + 1) + 1 by rfl,
    sum_weighted_sum_top_succ G 1, sum_weighted_sum_top_succ G 0, sum_weighted_sum_top_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

private lemma sum_weighted_sum_top_three {V : Type*} [Finite V] (G : SimpleGraph V) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (Nat.card V + 3 + 1),
        f k * ((G ⊕g (⊤ : SimpleGraph (Fin 3))).colorPartitionCount k : ℤ) =
      ∑ k ∈ Finset.range (Nat.card V + 1),
        ((k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) * f k +
            3 * ((k : ℤ) ^ 2 - (k : ℤ)) * f (k + 1) +
            3 * (k : ℤ) * f (k + 2) + f (k + 3)) *
          (G.colorPartitionCount k : ℤ) := by
  rw [show Nat.card V + 3 + 1 = Nat.card V + (2 + 1) + 1 by rfl,
    sum_weighted_sum_top_succ G 2, sum_weighted_sum_top_succ G 1,
    sum_weighted_sum_top_succ G 0, sum_weighted_sum_top_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

/-- Graphical Bell number of `G ⊕g (⊤ : SimpleGraph (Fin 1))`:
`B(G ⊕g K₁) = T(G) + B(G)`. -/
theorem graphicalBell_sum_top_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell = G.graphicalTwoBell + G.graphicalBell := by
  rw [SimpleGraph.graphicalBell_sum_unique, add_comm]

/-- Graphical two-Bell number of `G ⊕g (⊤ : SimpleGraph (Fin 1))`:
`T(G ⊕g K₁) = ∑ k ∈ range (Nat.card V + 1), (k ^ 2 + k + 1) * S(G, k)`. -/
theorem graphicalTwoBell_sum_top_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell =
      ∑ k ∈ Finset.range (Nat.card V + 1), (k ^ 2 + k + 1) * G.colorPartitionCount k := by
  zify
  rw [SimpleGraph.graphicalTwoBell_eq_sum_mul_colorPartitionCount, Nat.card_sum, Nat.card_fin,
    Nat.cast_sum]
  simpa [Nat.cast_mul] using
    (sum_weighted_sum_top_succ G 0 (fun k ↦ (k : ℤ))).trans <|
      (sum_weighted_sum_top_zero G _).trans <|
        Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

end StepRecurrenceAndHelpers

section CompleteTwoAndThreeSums

variable {V : Type*}

/-- Nonempty-graph `Finset.range (r + 1)` form of `colorPartitionCount_sum_top_eq_sum`:
`S(G ⊕g K_r, k) =`
`∑ i ∈ range (r + 1), choose (k - i) (r - i) * choose r i * (r - i)! * S(G, k - i)`. -/
theorem colorPartitionCount_sum_top_eq_sum_range [Finite V] [Nonempty V]
    (G : SimpleGraph V) (r k : ℕ) :
    (G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount k =
      ∑ i ∈ Finset.range (r + 1),
        Nat.choose (k - i) (r - i) * Nat.choose r i * (r - i)! *
          G.colorPartitionCount (k - i) := by
  rw [colorPartitionCount_sum_top_eq_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left r k)))
    fun i hi hni ↦ ?_
  rw [Finset.mem_range] at hi hni
  have hki : k - i = 0 := by omega
  rw [hki, G.colorPartitionCount_zero_of_nonempty, mul_zero]

/-- Explicit `r = 2` specialization of `colorPartitionCount_sum_top_eq_sum_range` for a nonempty
finite graph `G`:
`S(G ⊕g K₂, k) = k * (k - 1) * S(G, k) + 2 * (k - 1) * S(G, k - 1) + S(G, k - 2)`. -/
theorem colorPartitionCount_sum_complete_two [Finite V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    (G ⊕g (⊤ : SimpleGraph (Fin 2))).colorPartitionCount k =
      k * (k - 1) * G.colorPartitionCount k +
        2 * (k - 1) * G.colorPartitionCount (k - 1) + G.colorPartitionCount (k - 2) := by
  rw [colorPartitionCount_sum_top_eq_sum_range G 2 k, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : Nat.choose (k - 0) (2 - 0) * Nat.choose 2 0 * (2 - 0)! = k * (k - 1) := by
    calc Nat.choose (k - 0) (2 - 0) * Nat.choose 2 0 * (2 - 0)!
        = 2! * Nat.choose k 2 := by simp [Nat.choose_zero_right]; ring
      _ = k.descFactorial 2 := (Nat.descFactorial_eq_factorial_mul_choose k 2).symm
      _ = k * (k - 1) := by rw [Nat.descFactorial_succ, Nat.descFactorial_one]; ring
  have h1 : Nat.choose (k - 1) (2 - 1) * Nat.choose 2 1 * (2 - 1)! = 2 * (k - 1) := by
    simp [Nat.choose_one_right]; ring
  have h2 : Nat.choose (k - 2) (2 - 2) * Nat.choose 2 2 * (2 - 2)! = 1 := by simp
  rw [h0, h1, h2, Nat.sub_zero, one_mul]

/-- Explicit `r = 3` specialization of `colorPartitionCount_sum_top_eq_sum_range` for a nonempty
finite graph `G`:
`S(G ⊕g K₃, k) = k * (k - 1) * (k - 2) * S(G, k) + 3 * (k - 1) * (k - 2) * S(G, k - 1) +`
`3 * (k - 2) * S(G, k - 2) + S(G, k - 3)`. -/
theorem colorPartitionCount_sum_complete_three [Finite V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    (G ⊕g (⊤ : SimpleGraph (Fin 3))).colorPartitionCount k =
      k * (k - 1) * (k - 2) * G.colorPartitionCount k +
        3 * (k - 1) * (k - 2) * G.colorPartitionCount (k - 1) +
        3 * (k - 2) * G.colorPartitionCount (k - 2) + G.colorPartitionCount (k - 3) := by
  rw [colorPartitionCount_sum_top_eq_sum_range G 3 k, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : Nat.choose (k - 0) (3 - 0) * Nat.choose 3 0 * (3 - 0)! =
      k * (k - 1) * (k - 2) := by
    calc Nat.choose (k - 0) (3 - 0) * Nat.choose 3 0 * (3 - 0)!
        = 3! * Nat.choose k 3 := by simp [Nat.choose_zero_right]; ring
      _ = k.descFactorial 3 := (Nat.descFactorial_eq_factorial_mul_choose k 3).symm
      _ = k * (k - 1) * (k - 2) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]; ring
  have h1 : Nat.choose (k - 1) (3 - 1) * Nat.choose 3 1 * (3 - 1)! =
      3 * (k - 1) * (k - 2) := by
    calc Nat.choose (k - 1) (3 - 1) * Nat.choose 3 1 * (3 - 1)!
        = 3 * (2! * Nat.choose (k - 1) 2) := by
          rw [show 3 - 1 = 2 by rfl, show Nat.choose 3 1 = 3 by decide]; ring
      _ = 3 * (k - 1).descFactorial 2 := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = 3 * (k - 1) * (k - 2) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one, show k - 1 - 1 = k - 2 by omega]; ring
  have h2 : Nat.choose (k - 2) (3 - 2) * Nat.choose 3 2 * (3 - 2)! = 3 * (k - 2) := by
    rw [show 3 - 2 = 1 by rfl, Nat.choose_one_right, show Nat.choose 3 2 = 3 by decide,
      Nat.factorial_one]
    ring
  have h3 : Nat.choose (k - 3) (3 - 3) * Nat.choose 3 3 * (3 - 3)! = 1 := by simp
  rw [h0, h1, h2, h3, Nat.sub_zero, one_mul]

/-- `Finset.range (Nat.card V + 1)` form of `B(G ⊕g K₂)` (valid even if `V` is empty):
`(G ⊕g K₂).graphicalBell = ∑ k ∈ range (Nat.card V + 1), (k ^ 2 + k + 1) * S(G, k)`. -/
theorem graphicalBell_sum_complete_two_range [Finite V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalBell =
      ∑ k ∈ Finset.range (Nat.card V + 1), (k ^ 2 + k + 1) * G.colorPartitionCount k := by
  zify
  rw [SimpleGraph.graphicalBell_eq_sum_colorPartitionCount, Nat.card_sum, Nat.card_fin,
    Nat.cast_sum]
  simpa using (sum_weighted_sum_top_two G (fun _ ↦ 1)).trans <|
    Finset.sum_congr rfl fun k _ ↦ by ring

/-- `Finset.range (Nat.card V + 1)` form of `T(G ⊕g K₂)` (valid even if `V` is empty):
`(G ⊕g K₂).graphicalTwoBell =`
`∑ k ∈ range (Nat.card V + 1), (k ^ 3 + k ^ 2 + 3 * k + 2) * S(G, k)`. -/
theorem graphicalTwoBell_sum_complete_two_range [Finite V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalTwoBell =
      ∑ k ∈ Finset.range (Nat.card V + 1),
        (k ^ 3 + k ^ 2 + 3 * k + 2) * G.colorPartitionCount k := by
  zify
  rw [SimpleGraph.graphicalTwoBell_eq_sum_mul_colorPartitionCount, Nat.card_sum, Nat.card_fin,
    Nat.cast_sum]
  simpa [Nat.cast_mul] using (sum_weighted_sum_top_two G (fun k ↦ (k : ℤ))).trans <|
    Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

/-- `Finset.range (Nat.card V + 1)` form of `B(G ⊕g K₃)` (valid even if `V` is empty):
`(G ⊕g K₃).graphicalBell = ∑ k ∈ range (Nat.card V + 1), (k ^ 3 + 2 * k + 1) * S(G, k)`. -/
theorem graphicalBell_sum_complete_three_range [Finite V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalBell =
      ∑ k ∈ Finset.range (Nat.card V + 1), (k ^ 3 + 2 * k + 1) * G.colorPartitionCount k := by
  zify
  rw [SimpleGraph.graphicalBell_eq_sum_colorPartitionCount, Nat.card_sum, Nat.card_fin,
    Nat.cast_sum]
  simpa using (sum_weighted_sum_top_three G (fun _ ↦ 1)).trans <|
    Finset.sum_congr rfl fun k _ ↦ by ring

/-- `Finset.range (Nat.card V + 1)` form of `T(G ⊕g K₃)` (valid even if `V` is empty):
`(G ⊕g K₃).graphicalTwoBell =`
`∑ k ∈ range (Nat.card V + 1), (k ^ 4 + 5 * k ^ 2 + 4 * k + 3) * S(G, k)`. -/
theorem graphicalTwoBell_sum_complete_three_range [Finite V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalTwoBell =
      ∑ k ∈ Finset.range (Nat.card V + 1),
        (k ^ 4 + 5 * k ^ 2 + 4 * k + 3) * G.colorPartitionCount k := by
  zify
  rw [SimpleGraph.graphicalTwoBell_eq_sum_mul_colorPartitionCount, Nat.card_sum, Nat.card_fin,
    Nat.cast_sum]
  simpa [Nat.cast_mul] using (sum_weighted_sum_top_three G (fun k ↦ (k : ℤ))).trans <|
    Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

/-- Graphical Bell number of `G ⊕g (⊤ : SimpleGraph (Fin 2))` for a nonempty finite graph `G`:
`B(G ⊕g K₂) = ∑ k ∈ Icc 1 (Nat.card V), (k ^ 2 + k + 1) * S(G, k)`. -/
theorem graphicalBell_sum_complete_two [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalBell =
      ∑ k ∈ Finset.Icc 1 (Nat.card V), (k ^ 2 + k + 1) * G.colorPartitionCount k := by
  rw [graphicalBell_sum_complete_two_range, sum_range_mul_colorPartitionCount_eq_Icc]

/-- Graphical two-Bell number of `G ⊕g (⊤ : SimpleGraph (Fin 2))` for a nonempty finite graph `G`:
`T(G ⊕g K₂) = ∑ k ∈ Icc 1 (Nat.card V), (k ^ 3 + k ^ 2 + 3 * k + 2) * S(G, k)`. -/
theorem graphicalTwoBell_sum_complete_two [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalTwoBell =
      ∑ k ∈ Finset.Icc 1 (Nat.card V),
        (k ^ 3 + k ^ 2 + 3 * k + 2) * G.colorPartitionCount k := by
  rw [graphicalTwoBell_sum_complete_two_range, sum_range_mul_colorPartitionCount_eq_Icc]

/-- Graphical Bell number of `G ⊕g (⊤ : SimpleGraph (Fin 3))` for a nonempty finite graph `G`:
`B(G ⊕g K₃) = ∑ k ∈ Icc 1 (Nat.card V), (k ^ 3 + 2 * k + 1) * S(G, k)`. -/
theorem graphicalBell_sum_complete_three [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalBell =
      ∑ k ∈ Finset.Icc 1 (Nat.card V), (k ^ 3 + 2 * k + 1) * G.colorPartitionCount k := by
  rw [graphicalBell_sum_complete_three_range, sum_range_mul_colorPartitionCount_eq_Icc]

/-- Graphical two-Bell number of `G ⊕g (⊤ : SimpleGraph (Fin 3))` for a nonempty finite graph `G`:
`T(G ⊕g K₃) = ∑ k ∈ Icc 1 (Nat.card V), (k ^ 4 + 5 * k ^ 2 + 4 * k + 3) * S(G, k)`. -/
theorem graphicalTwoBell_sum_complete_three [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalTwoBell =
      ∑ k ∈ Finset.Icc 1 (Nat.card V),
        (k ^ 4 + 5 * k ^ 2 + 4 * k + 3) * G.colorPartitionCount k := by
  rw [graphicalTwoBell_sum_complete_three_range, sum_range_mul_colorPartitionCount_eq_Icc]

end CompleteTwoAndThreeSums

section CompleteThreeOneSums

variable {V : Type*}

/-- `Finset.range (Nat.card V + 1)` form of `B(G ⊕g K₃ ⊕g K₁)` (valid even if `V` is empty):
`(G ⊕g K₃ ⊕g K₁).graphicalBell =`
`∑ k ∈ range (Nat.card V + 1), (k ^ 4 + k ^ 3 + 5 * k ^ 2 + 6 * k + 4) * S(G, k)`. -/
theorem graphicalBell_sum_complete_three_one_range [Finite V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell =
      ∑ k ∈ Finset.range (Nat.card V + 1),
        (k ^ 4 + k ^ 3 + 5 * k ^ 2 + 6 * k + 4) * G.colorPartitionCount k := by
  rw [graphicalBell_sum_top_one, graphicalTwoBell_sum_complete_three_range,
    graphicalBell_sum_complete_three_range, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- `Finset.range (Nat.card V + 1)` form of `T(G ⊕g K₃ ⊕g K₁)` (valid even if `V` is empty):
`(G ⊕g K₃ ⊕g K₁).graphicalTwoBell =`
`∑ k ∈ range (Nat.card V + 1),`
`(k ^ 5 + k ^ 4 + 9 * k ^ 3 + 15 * k ^ 2 + 21 * k + 13) * S(G, k)`. -/
theorem graphicalTwoBell_sum_complete_three_one_range [Finite V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell =
      ∑ k ∈ Finset.range (Nat.card V + 1),
        (k ^ 5 + k ^ 4 + 9 * k ^ 3 + 15 * k ^ 2 + 21 * k + 13) * G.colorPartitionCount k := by
  zify
  rw [graphicalTwoBell_sum_top_one (G ⊕g (⊤ : SimpleGraph (Fin 3))),
    Nat.card_sum, Nat.card_fin, Nat.cast_sum]
  have h0 : ∑ k ∈ Finset.range (Nat.card V + 3 + 1),
        (((k ^ 2 + k + 1) * (G ⊕g (⊤ : SimpleGraph (Fin 3))).colorPartitionCount k : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (Nat.card V + 3 + 1),
        ((k : ℤ) ^ 2 + (k : ℤ) + 1) *
          ((G ⊕g (⊤ : SimpleGraph (Fin 3))).colorPartitionCount k : ℤ) := by
    simp [Nat.cast_mul]
  rw [h0, sum_weighted_sum_top_three]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- Graphical Bell number of `G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))` for a
nonempty finite graph `G`:
`B(G ⊕g K₃ ⊕g K₁) = ∑ k ∈ Icc 1 (Nat.card V), (k ^ 4 + k ^ 3 + 5 * k ^ 2 + 6 * k + 4) * S(G, k)`.
-/
theorem graphicalBell_sum_complete_three_one [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell =
      ∑ k ∈ Finset.Icc 1 (Nat.card V),
        (k ^ 4 + k ^ 3 + 5 * k ^ 2 + 6 * k + 4) * G.colorPartitionCount k := by
  rw [graphicalBell_sum_complete_three_one_range, sum_range_mul_colorPartitionCount_eq_Icc]

/-- Graphical two-Bell number of `G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))` for
a nonempty finite graph `G`:
`T(G ⊕g K₃ ⊕g K₁) =`
`∑ k ∈ Icc 1 (Nat.card V), (k ^ 5 + k ^ 4 + 9 * k ^ 3 + 15 * k ^ 2 + 21 * k + 13) * S(G, k)`. -/
theorem graphicalTwoBell_sum_complete_three_one [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell =
      ∑ k ∈ Finset.Icc 1 (Nat.card V),
        (k ^ 5 + k ^ 4 + 9 * k ^ 3 + 15 * k ^ 2 + 21 * k + 13) * G.colorPartitionCount k := by
  rw [graphicalTwoBell_sum_complete_three_one_range, sum_range_mul_colorPartitionCount_eq_Icc]

end CompleteThreeOneSums

section CycleFourDecomposition

variable {V : Type*}

private lemma colorPartitionCount_cycleGraph_four (k : ℕ) :
    (cycleGraph 4).colorPartitionCount k =
      if k = 2 then 1 else if k = 3 then 2 else if k = 4 then 1 else 0 := by
  rcases k with _ | _ | _ | _ | _ | k
  · rw [SimpleGraph.colorPartitionCount_zero_of_nonempty]; rfl
  · rw [SimpleGraph.colorPartitionCount_cycleGraph_of_four_le (by decide) 1,
      SimpleGraph.colorPartitionCount_pathGraph (by decide) 1,
      show (4 - 1 : ℕ) = 3 by rfl, cycleGraph_three_eq_top,
      SimpleGraph.colorPartitionCount_top, Nat.card_fin]; decide
  · rw [SimpleGraph.colorPartitionCount_cycleGraph_of_four_le (by decide) 2,
      SimpleGraph.colorPartitionCount_pathGraph (by decide) 2,
      show (4 - 1 : ℕ) = 3 by rfl, cycleGraph_three_eq_top,
      SimpleGraph.colorPartitionCount_top, Nat.card_fin]; decide
  · rw [SimpleGraph.colorPartitionCount_cycleGraph_of_four_le (by decide) 3,
      SimpleGraph.colorPartitionCount_pathGraph (by decide) 3,
      show (4 - 1 : ℕ) = 3 by rfl, cycleGraph_three_eq_top,
      SimpleGraph.colorPartitionCount_top, Nat.card_fin]; decide
  · rw [SimpleGraph.colorPartitionCount_cycleGraph_of_four_le (by decide) 4,
      SimpleGraph.colorPartitionCount_pathGraph (by decide) 4,
      show (4 - 1 : ℕ) = 3 by rfl, cycleGraph_three_eq_top,
      SimpleGraph.colorPartitionCount_top, Nat.card_fin]; decide
  · rw [SimpleGraph.colorPartitionCount_eq_zero_of_lt (by rw [Nat.card_fin]; omega)]
    simp

private lemma colorPartitionCount_top_fin_three_sum_one (k : ℕ) :
    ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).colorPartitionCount k =
      if k = 3 then 3 else if k = 4 then 1 else 0 := by
  rcases k with _ | k
  · have : Nonempty (Fin 3 ⊕ Fin 1) := ⟨Sum.inl 0⟩
    rw [SimpleGraph.colorPartitionCount_zero_of_nonempty]; rfl
  · have hrec := colorPartitionCount_sum_top_succ (⊤ : SimpleGraph (Fin 3)) 0 k
    rw [(sumTopZeroIso (⊤ : SimpleGraph (Fin 3))).colorPartitionCount_eq (k + 1),
      (sumTopZeroIso (⊤ : SimpleGraph (Fin 3))).colorPartitionCount_eq k,
      SimpleGraph.colorPartitionCount_top, SimpleGraph.colorPartitionCount_top,
      Nat.card_fin, Nat.sub_zero] at hrec
    rcases k with _ | _ | _ | _ | k <;> simp_all

/-- Additive `S`-count decomposition of `G ⊕g cycleGraph 4`:
`S(G ⊕g C₄, k) + S(G ⊕g K₃, k) = S(G ⊕g K₃ ⊕g K₁, k) + S(G ⊕g K₂, k)`. -/
theorem colorPartitionCount_sum_cycleGraph_four_add [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (G ⊕g cycleGraph 4).colorPartitionCount k +
        (G ⊕g (⊤ : SimpleGraph (Fin 3))).colorPartitionCount k =
      (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).colorPartitionCount k +
        (G ⊕g (⊤ : SimpleGraph (Fin 2))).colorPartitionCount k := by
  have hC4 := SimpleGraph.colorPartitionCount_sum_eq_sum_colorPartitionCount_sum_top
    G (cycleGraph 4) k
  have hK3K1 := SimpleGraph.colorPartitionCount_sum_eq_sum_colorPartitionCount_sum_top G
    ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))) k
  rw [Nat.card_fin] at hC4
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at hK3K1
  rw [(Iso.sumAssoc (G := G) (H := (⊤ : SimpleGraph (Fin 3)))
      (I := (⊤ : SimpleGraph (Fin 1)))).colorPartitionCount_eq k, hC4, hK3K1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    colorPartitionCount_cycleGraph_four, colorPartitionCount_top_fin_three_sum_one]
  norm_num
  ring

/-- Subtractive `S`-count decomposition of `G ⊕g cycleGraph 4`:
`S(G ⊕g C₄, k) = S(G ⊕g K₃ ⊕g K₁, k) - S(G ⊕g K₃, k) + S(G ⊕g K₂, k)`. -/
theorem colorPartitionCount_sum_cycleGraph_four [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (G ⊕g cycleGraph 4).colorPartitionCount k =
      (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).colorPartitionCount k -
        (G ⊕g (⊤ : SimpleGraph (Fin 3))).colorPartitionCount k +
        (G ⊕g (⊤ : SimpleGraph (Fin 2))).colorPartitionCount k := by
  have hadd := colorPartitionCount_sum_cycleGraph_four_add G k
  have hle : (G ⊕g (⊤ : SimpleGraph (Fin 3))).colorPartitionCount k ≤
      (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).colorPartitionCount k := by
    rcases k with _ | m
    · have : Nonempty (V ⊕ Fin 3) := ⟨Sum.inr 0⟩
      rw [SimpleGraph.colorPartitionCount_zero_of_nonempty]
      exact Nat.zero_le _
    · rw [SimpleGraph.colorPartitionCount_sum_unique_succ (G ⊕g (⊤ : SimpleGraph (Fin 3)))
        (⊤ : SimpleGraph (Fin 1)) m]
      have h1 : 1 * (G ⊕g (⊤ : SimpleGraph (Fin 3))).colorPartitionCount (m + 1) ≤
          (m + 1) * (G ⊕g (⊤ : SimpleGraph (Fin 3))).colorPartitionCount (m + 1) :=
        Nat.mul_le_mul_right _ (Nat.succ_pos m)
      omega
  omega

/-- Additive graphical Bell decomposition of `G ⊕g cycleGraph 4`:
`B(G ⊕g C₄) + B(G ⊕g K₃) = B(G ⊕g K₃ ⊕g K₁) + B(G ⊕g K₂)`. -/
theorem graphicalBell_sum_cycleGraph_four_add [Finite V] (G : SimpleGraph V) :
    (G ⊕g cycleGraph 4).graphicalBell + (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalBell =
      (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell +
        (G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalBell := by
  have hC4 := SimpleGraph.graphicalBell_sum_eq_sum_colorPartitionCount_mul_graphicalBell_sum_top
    G (cycleGraph 4)
  have hK3K1 := SimpleGraph.graphicalBell_sum_eq_sum_colorPartitionCount_mul_graphicalBell_sum_top
    G ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1)))
  rw [Nat.card_fin] at hC4
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at hK3K1
  rw [(Iso.sumAssoc (G := G) (H := (⊤ : SimpleGraph (Fin 3)))
      (I := (⊤ : SimpleGraph (Fin 1)))).graphicalBell_eq, hC4, hK3K1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    colorPartitionCount_cycleGraph_four, colorPartitionCount_top_fin_three_sum_one]
  norm_num
  ring

/-- Subtractive graphical Bell decomposition of `G ⊕g cycleGraph 4`:
`B(G ⊕g C₄) = B(G ⊕g K₃ ⊕g K₁) - B(G ⊕g K₃) + B(G ⊕g K₂)`. -/
theorem graphicalBell_sum_cycleGraph_four [Finite V] (G : SimpleGraph V) :
    (G ⊕g cycleGraph 4).graphicalBell =
      (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell -
        (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalBell +
        (G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalBell := by
  have hadd := graphicalBell_sum_cycleGraph_four_add G
  have hle : (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalBell ≤
      (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalBell := by
    rw [graphicalBell_sum_top_one (G ⊕g (⊤ : SimpleGraph (Fin 3)))]
    exact Nat.le_add_left _ _
  omega

/-- Additive graphical two-Bell decomposition of `G ⊕g cycleGraph 4`:
`T(G ⊕g C₄) + T(G ⊕g K₃) = T(G ⊕g K₃ ⊕g K₁) + T(G ⊕g K₂)`. -/
theorem graphicalTwoBell_sum_cycleGraph_four_add [Finite V] (G : SimpleGraph V) :
    (G ⊕g cycleGraph 4).graphicalTwoBell + (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalTwoBell =
      (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell +
        (G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalTwoBell := by
  have hC4 :=
    SimpleGraph.graphicalTwoBell_sum_eq_sum_colorPartitionCount_mul_graphicalTwoBell_sum_top
      G (cycleGraph 4)
  have hK3K1 :=
    SimpleGraph.graphicalTwoBell_sum_eq_sum_colorPartitionCount_mul_graphicalTwoBell_sum_top
      G ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1)))
  rw [Nat.card_fin] at hC4
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at hK3K1
  rw [(Iso.sumAssoc (G := G) (H := (⊤ : SimpleGraph (Fin 3)))
      (I := (⊤ : SimpleGraph (Fin 1)))).graphicalTwoBell_eq, hC4, hK3K1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    colorPartitionCount_cycleGraph_four, colorPartitionCount_top_fin_three_sum_one]
  norm_num
  ring

/-- Subtractive graphical two-Bell decomposition of `G ⊕g cycleGraph 4`:
`T(G ⊕g C₄) = T(G ⊕g K₃ ⊕g K₁) - T(G ⊕g K₃) + T(G ⊕g K₂)`. -/
theorem graphicalTwoBell_sum_cycleGraph_four [Finite V] (G : SimpleGraph V) :
    (G ⊕g cycleGraph 4).graphicalTwoBell =
      (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell -
        (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalTwoBell +
        (G ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalTwoBell := by
  have hadd := graphicalTwoBell_sum_cycleGraph_four_add G
  have hle : (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalTwoBell ≤
      (G ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell := by
    rw [graphicalTwoBell_sum_top_one (G ⊕g (⊤ : SimpleGraph (Fin 3))),
      (G ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalTwoBell_eq_sum_mul_colorPartitionCount]
    refine Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ ?_
    nlinarith
  omega

end CycleFourDecomposition

section Witness

/-- Concrete non-vacuity witness on `pathGraph 3`: verifies `Nonempty (Fin 3)` and exact graphical
Bell and graphical two-Bell evaluations on `P₃ ⊕g K₂`, `P₃ ⊕g K₃`, `P₃ ⊕g K₃ ⊕g K₁`, and
`P₃ ⊕g C₄`. -/
theorem completeGraphSums_witness :
    Nonempty (Fin 3) ∧
      (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalBell = 20 ∧
      (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalTwoBell = 67 ∧
      (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalBell = 47 ∧
      (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalTwoBell = 188 ∧
      (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g
        (⊤ : SimpleGraph (Fin 1))).graphicalBell = 235 ∧
      (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g
        (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell = 1013 ∧
      (pathGraph 3 ⊕g cycleGraph 4).graphicalBell = 208 ∧
      (pathGraph 3 ⊕g cycleGraph 4).graphicalTwoBell = 892 := by
  have hp : ∀ w : ℕ → ℕ, ∑ k ∈ Finset.Icc 1 (Nat.card (Fin 3)),
      w k * (pathGraph 3).colorPartitionCount k = w 2 + w 3 := fun w ↦ by
    rw [Nat.card_fin, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      SimpleGraph.colorPartitionCount_pathGraph (by decide : 1 ≤ 3)]
    have h2 : (3 - 1 : ℕ).stirlingSecond (2 - 1) = 1 := by decide
    have h3 : (3 - 1 : ℕ).stirlingSecond (3 - 1) = 1 := by decide
    simp [h2, h3]
  have hB2 : (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalBell = 20 := by
    rw [graphicalBell_sum_complete_two, hp]; decide
  have hT2 : (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 2))).graphicalTwoBell = 67 := by
    rw [graphicalTwoBell_sum_complete_two, hp]; decide
  have hB3 : (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalBell = 47 := by
    rw [graphicalBell_sum_complete_three, hp]; decide
  have hT3 : (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 3))).graphicalTwoBell = 188 := by
    rw [graphicalTwoBell_sum_complete_three, hp]; decide
  have hB31 : (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g
      (⊤ : SimpleGraph (Fin 1))).graphicalBell = 235 := by
    rw [graphicalBell_sum_complete_three_one, hp]; decide
  have hT31 : (pathGraph 3 ⊕g (⊤ : SimpleGraph (Fin 3)) ⊕g
      (⊤ : SimpleGraph (Fin 1))).graphicalTwoBell = 1013 := by
    rw [graphicalTwoBell_sum_complete_three_one, hp]; decide
  refine ⟨⟨0⟩, hB2, hT2, hB3, hT3, hB31, hT31, ?_, ?_⟩
  · rw [graphicalBell_sum_cycleGraph_four, hB31, hB3, hB2]
  · rw [graphicalTwoBell_sum_cycleGraph_four, hT31, hT3, hT2]

end Witness

end Papers.arxiv_2105_01120
