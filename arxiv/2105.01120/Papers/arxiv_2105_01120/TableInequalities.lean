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
public import Papers.arxiv_2105_01120.CycleRecurrences
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Complements
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.DisjointUnion
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Dobinski
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Exact Color-Partition Tables, Eleven Comparison Inequalities, and Counterexample
(`arXiv:2105.01120v1`)

Exact `colorPartitionCount` lookup tables for cycles and small disjoint unions of cycles and
cliques, the eleven strict `avgColorCount` comparison inequalities over arbitrary finite graphs, and
the order-`10`, maximum-degree-`3` counterexample comparing `2 K₄ ⊕g K₂` against `(C₆)ᶜ ⊕g K₄`,
from Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, and Pierre Hauweele,
*Upper bounds on the average number of colors in the non-equivalent colorings of a graph*
(`arXiv:2105.01120v1`).

## Main declarations

- **Exact `colorPartitionCount` list tables**:
  `colorPartitionCount_cycleGraph_three`, `colorPartitionCount_cycleGraph_four_list`,
  `colorPartitionCount_cycleGraph_five`, `colorPartitionCount_cycleGraph_six`,
  `colorPartitionCount_cycleGraph_seven`, `colorPartitionCount_cycleGraph_eight`,
  `colorPartitionCount_cycleGraph_nine`, `colorPartitionCount_C3_sum_K2`,
  `colorPartitionCount_C4_sum_K1`, `colorPartitionCount_C3_sum_C3`, `colorPartitionCount_two_C3`,
  `colorPartitionCount_C4_sum_K2`, `colorPartitionCount_C5_sum_K1`,
  `colorPartitionCount_C3_sum_C4`, `colorPartitionCount_C5_sum_K2`,
  `colorPartitionCount_C3_sum_C5`, `colorPartitionCount_C4_sum_C4`, `colorPartitionCount_two_C4`,
  `colorPartitionCount_three_C3`, `colorPartitionCount_C3_sum_C6`, `colorPartitionCount_C4_sum_C5`,
  `colorPartitionCount_two_C3_sum_C4`, `colorPartitionCount_C5_sum_C5`,
  `colorPartitionCount_two_C5`.
- **Eleven strict disjoint-union inequalities**:
  `avgColorCount_sum_C6_lt_two_C3`, `avgColorCount_sum_C6_lt_C3_C3`,
  `avgColorCount_sum_C7_lt_C3_C4`, `avgColorCount_sum_C8_lt_C3_C5`,
  `avgColorCount_sum_C3_K2_lt_C5`, `avgColorCount_sum_C4_K2_lt_two_C3`,
  `avgColorCount_sum_C5_K2_lt_C3_C4`, `avgColorCount_sum_C4_K1_lt_C5`,
  `avgColorCount_sum_C5_K1_lt_two_C3`, `avgColorCount_sum_two_C4_lt_C3_C5`,
  `avgColorCount_sum_C4_C5_lt_three_C3`, `avgColorCount_sum_two_C5_lt_two_C3_C4`,
  `eleven_inequalities`.
- **Order-`10`, maximum-degree-`3` counterexample**:
  `colorPartitionCount_compl_cycleGraph_six`, `avgColorCount_compl_cycleGraph_six_sum_K4`,
  `avgColorCount_two_K4_sum_K2`, `order_and_maxDegree_compl_cycleGraph_six_sum_K4`,
  `order_and_maxDegree_two_K4_sum_K2`, `concluding_counterexample_order_ten_maxDegree_three`,
  and `tableInequalities_witness`.

## Source correspondence

Corresponds to `avcolUB.tex` (`arXiv:2105.01120v1`):

- Section 3, Table 1 (``, lines 301–327): the 19 exact `colorPartitionCount`
  list-lookup theorems from `colorPartitionCount_C3_sum_K2` through `colorPartitionCount_two_C5`.
- Section 3, Lemma 3.5 (``, lines 329–350):
  `avgColorCount_sum_C6_lt_two_C3` through `avgColorCount_sum_two_C5_lt_two_C3_C4` and
  `eleven_inequalities`.
- Section 5 (`Concluding remarks`, lines 954–955):
  `colorPartitionCount_compl_cycleGraph_six`, `avgColorCount_compl_cycleGraph_six_sum_K4`,
  `avgColorCount_two_K4_sum_K2`, `order_and_maxDegree_compl_cycleGraph_six_sum_K4`,
  `order_and_maxDegree_two_K4_sum_K2`, `concluding_counterexample_order_ten_maxDegree_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01120

open SimpleGraph
open scoped Nat

section TableOne

private lemma list_getD_eq_zero_of_length_le {L : List ℕ} {k : ℕ} (hk : L.length ≤ k) :
    L.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, Option.getD_none]

private lemma colorPartitionCount_cycleGraph_step {n : ℕ} (hn : 3 ≤ n) (L L' : List ℕ)
    (hL : ∀ k, (cycleGraph n).colorPartitionCount k = L.getD k 0)
    (hLen : L'.length ≤ n + 2)
    (h0 : L'.getD 0 0 = 0) (h1 : L'.getD 1 0 = 0)
    (h2 : L'.getD 2 0 = if Even (n + 1) then 1 else 0)
    (hrec : ∀ k ∈ Finset.Icc 3 (n + 1),
      (k - 1) * L.getD k 0 + L.getD (k - 1) 0 = L'.getD k 0) :
    ∀ k, (cycleGraph (n + 1)).colorPartitionCount k = L'.getD k 0 := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0; rw [SimpleGraph.colorPartitionCount_zero_of_nonempty, h0]
  · by_cases hk1 : k = 1
    · subst hk1; rw [colorPartitionCount_cycleGraph_one (by omega), h1]
    · by_cases hk2 : k = 2
      · subst hk2; rw [colorPartitionCount_cycleGraph_two (by omega), h2]
      · by_cases hkN : k ≤ n + 1
        · rw [cycleGraph_colorPartitionCount_succ (by omega) (by omega),
            Nat.add_sub_cancel, hL k, hL (k - 1)]
          exact hrec k (Finset.mem_Icc.2 ⟨by omega, hkN⟩)
        · have hkgt : Nat.card (Fin (n + 1)) < k := by rw [Nat.card_fin]; omega
          rw [(cycleGraph (n + 1)).colorPartitionCount_eq_zero_of_lt hkgt,
            list_getD_eq_zero_of_length_le (by omega)]

private lemma colorPartitionCount_sum_top_list {V : Type*} [Finite V] (G : SimpleGraph V)
    (nV r : ℕ) (hV : Nat.card V = nV) (LG L' : List ℕ)
    (hG : ∀ k, G.colorPartitionCount k = LG.getD k 0)
    (hLen : L'.length ≤ nV + r + 1)
    (hcheck : ∀ k ∈ Finset.range (nV + r + 1),
      (∑ i ∈ Finset.range (min r k + 1),
        Nat.choose (k - i) (r - i) * Nat.choose r i * (r - i)! *
          LG.getD (k - i) 0) = L'.getD k 0) :
    ∀ k, (G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount k = L'.getD k 0 := by
  intro k
  by_cases hk : k < nV + r + 1
  · rw [colorPartitionCount_sum_top_eq_sum]
    simp_rw [hG]
    exact hcheck k (Finset.mem_range.2 hk)
  · have hkgt : Nat.card (V ⊕ Fin r) < k := by rw [Nat.card_sum, Nat.card_fin, hV]; omega
    rw [(G ⊕g (⊤ : SimpleGraph (Fin r))).colorPartitionCount_eq_zero_of_lt hkgt,
      list_getD_eq_zero_of_length_le (by omega)]

private lemma colorPartitionCount_sum_list {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (nV nW : ℕ)
    (hV : Nat.card V = nV) (hW : Nat.card W = nW) (LG LH L' : List ℕ)
    (hG : ∀ k, G.colorPartitionCount k = LG.getD k 0)
    (hH : ∀ k, H.colorPartitionCount k = LH.getD k 0)
    (hLen : L'.length ≤ nV + nW + 1)
    (hcheck : ∀ k ∈ Finset.range (nV + nW + 1),
      (∑ j ∈ Finset.range (nW + 1), LH.getD j 0 *
        ∑ i ∈ Finset.range (min j k + 1),
          Nat.choose (k - i) (j - i) * Nat.choose j i * (j - i)! *
            LG.getD (k - i) 0) = L'.getD k 0) :
    ∀ k, (G ⊕g H).colorPartitionCount k = L'.getD k 0 := by
  intro k
  by_cases hk : k < nV + nW + 1
  · rw [SimpleGraph.colorPartitionCount_sum_eq_sum_colorPartitionCount_sum_top, hW]
    simp_rw [hH, colorPartitionCount_sum_top_eq_sum, hG]
    exact hcheck k (Finset.mem_range.2 hk)
  · have hkgt : Nat.card (V ⊕ W) < k := by rw [Nat.card_sum, hV, hW]; omega
    rw [(G ⊕g H).colorPartitionCount_eq_zero_of_lt hkgt,
      list_getD_eq_zero_of_length_le (by omega)]

/-- Exact `k`-color partition count for `C₃`. -/
theorem colorPartitionCount_cycleGraph_three (k : ℕ) :
    (cycleGraph 3).colorPartitionCount k = [0, 0, 0, 1].getD k 0 := by
  rw [cycleGraph_three_eq_top, SimpleGraph.colorPartitionCount_top, Nat.card_fin]
  rcases k with _ | _ | _ | _ | k <;> simp

/-- List-lookup form of the exact `k`-color partition count for `C₄`. -/
theorem colorPartitionCount_cycleGraph_four_list (k : ℕ) :
    (cycleGraph 4).colorPartitionCount k = [0, 0, 1, 2, 1].getD k 0 := by
  rw [colorPartitionCount_cycleGraph_four]
  rcases k with _ | _ | _ | _ | _ | k <;> simp

/-- Exact `k`-color partition count for `C₅`. -/
theorem colorPartitionCount_cycleGraph_five (k : ℕ) :
    (cycleGraph 5).colorPartitionCount k = [0, 0, 0, 5, 5, 1].getD k 0 :=
  colorPartitionCount_cycleGraph_step (n := 4) (by decide) [0, 0, 1, 2, 1] _
    colorPartitionCount_cycleGraph_four_list (by decide) rfl rfl (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₆`. -/
theorem colorPartitionCount_cycleGraph_six (k : ℕ) :
    (cycleGraph 6).colorPartitionCount k = [0, 0, 1, 10, 20, 9, 1].getD k 0 :=
  colorPartitionCount_cycleGraph_step (n := 5) (by decide) [0, 0, 0, 5, 5, 1] _
    colorPartitionCount_cycleGraph_five (by decide) rfl rfl (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₇`. -/
theorem colorPartitionCount_cycleGraph_seven (k : ℕ) :
    (cycleGraph 7).colorPartitionCount k = [0, 0, 0, 21, 70, 56, 14, 1].getD k 0 :=
  colorPartitionCount_cycleGraph_step (n := 6) (by decide) [0, 0, 1, 10, 20, 9, 1] _
    colorPartitionCount_cycleGraph_six (by decide) rfl rfl (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₈`. -/
theorem colorPartitionCount_cycleGraph_eight (k : ℕ) :
    (cycleGraph 8).colorPartitionCount k = [0, 0, 1, 42, 231, 294, 126, 20, 1].getD k 0 :=
  colorPartitionCount_cycleGraph_step (n := 7) (by decide) [0, 0, 0, 21, 70, 56, 14, 1] _
    colorPartitionCount_cycleGraph_seven (by decide) rfl rfl (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₉`. -/
theorem colorPartitionCount_cycleGraph_nine (k : ℕ) :
    (cycleGraph 9).colorPartitionCount k =
      [0, 0, 0, 85, 735, 1407, 924, 246, 27, 1].getD k 0 :=
  colorPartitionCount_cycleGraph_step (n := 8) (by decide) [0, 0, 1, 42, 231, 294, 126, 20, 1] _
    colorPartitionCount_cycleGraph_eight (by decide) rfl rfl (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₃ ⊕g K₂`. -/
theorem colorPartitionCount_C3_sum_K2 (k : ℕ) :
    (cycleGraph 3 ⊕g (⊤ : SimpleGraph (Fin 2))).colorPartitionCount k =
      [0, 0, 0, 6, 6, 1].getD k 0 :=
  colorPartitionCount_sum_top_list (cycleGraph 3) 3 2 (Nat.card_fin 3) [0, 0, 0, 1] _
    colorPartitionCount_cycleGraph_three (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₄ ⊕g K₁`. -/
theorem colorPartitionCount_C4_sum_K1 (k : ℕ) :
    (cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 1))).colorPartitionCount k =
      [0, 0, 2, 7, 6, 1].getD k 0 :=
  colorPartitionCount_sum_top_list (cycleGraph 4) 4 1 (Nat.card_fin 4) [0, 0, 1, 2, 1] _
    colorPartitionCount_cycleGraph_four_list (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₃ ⊕g C₃`. -/
theorem colorPartitionCount_C3_sum_C3 (k : ℕ) :
    (cycleGraph 3 ⊕g cycleGraph 3).colorPartitionCount k = [0, 0, 0, 6, 18, 9, 1].getD k 0 :=
  colorPartitionCount_sum_list (cycleGraph 3) (cycleGraph 3) 3 3 (Nat.card_fin 3)
    (Nat.card_fin 3) [0, 0, 0, 1] [0, 0, 0, 1] _
    colorPartitionCount_cycleGraph_three colorPartitionCount_cycleGraph_three
    (by decide) (by decide) k

/-- Exact `k`-color partition count for `2C₃`. -/
theorem colorPartitionCount_two_C3 (k : ℕ) :
    (replicateGraph 2 (cycleGraph 3)).colorPartitionCount k =
      [0, 0, 0, 6, 18, 9, 1].getD k 0 := by
  rw [(replicateGraphTwoIso (cycleGraph 3)).colorPartitionCount_eq]
  exact colorPartitionCount_C3_sum_C3 k

/-- Exact `k`-color partition count for `C₄ ⊕g K₂`. -/
theorem colorPartitionCount_C4_sum_K2 (k : ℕ) :
    (cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2))).colorPartitionCount k =
      [0, 0, 2, 16, 25, 10, 1].getD k 0 :=
  colorPartitionCount_sum_top_list (cycleGraph 4) 4 2 (Nat.card_fin 4) [0, 0, 1, 2, 1] _
    colorPartitionCount_cycleGraph_four_list (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₅ ⊕g K₁`. -/
theorem colorPartitionCount_C5_sum_K1 (k : ℕ) :
    (cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 1))).colorPartitionCount k =
      [0, 0, 0, 15, 25, 10, 1].getD k 0 :=
  colorPartitionCount_sum_top_list (cycleGraph 5) 5 1 (Nat.card_fin 5) [0, 0, 0, 5, 5, 1] _
    colorPartitionCount_cycleGraph_five (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₃ ⊕g C₄`. -/
theorem colorPartitionCount_C3_sum_C4 (k : ℕ) :
    (cycleGraph 3 ⊕g cycleGraph 4).colorPartitionCount k =
      [0, 0, 0, 18, 66, 55, 14, 1].getD k 0 :=
  colorPartitionCount_sum_list (cycleGraph 3) (cycleGraph 4) 3 4 (Nat.card_fin 3)
    (Nat.card_fin 4) [0, 0, 0, 1] [0, 0, 1, 2, 1] _
    colorPartitionCount_cycleGraph_three colorPartitionCount_cycleGraph_four_list
    (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₅ ⊕g K₂`. -/
theorem colorPartitionCount_C5_sum_K2 (k : ℕ) :
    (cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 2))).colorPartitionCount k =
      [0, 0, 0, 30, 90, 65, 15, 1].getD k 0 :=
  colorPartitionCount_sum_top_list (cycleGraph 5) 5 2 (Nat.card_fin 5) [0, 0, 0, 5, 5, 1] _
    colorPartitionCount_cycleGraph_five (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₃ ⊕g C₅`. -/
theorem colorPartitionCount_C3_sum_C5 (k : ℕ) :
    (cycleGraph 3 ⊕g cycleGraph 5).colorPartitionCount k =
      [0, 0, 0, 30, 210, 285, 125, 20, 1].getD k 0 :=
  colorPartitionCount_sum_list (cycleGraph 3) (cycleGraph 5) 3 5 (Nat.card_fin 3)
    (Nat.card_fin 5) [0, 0, 0, 1] [0, 0, 0, 5, 5, 1] _
    colorPartitionCount_cycleGraph_three colorPartitionCount_cycleGraph_five
    (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₄ ⊕g C₄`. -/
theorem colorPartitionCount_C4_sum_C4 (k : ℕ) :
    (cycleGraph 4 ⊕g cycleGraph 4).colorPartitionCount k =
      [0, 0, 2, 52, 241, 296, 126, 20, 1].getD k 0 :=
  colorPartitionCount_sum_list (cycleGraph 4) (cycleGraph 4) 4 4 (Nat.card_fin 4)
    (Nat.card_fin 4) [0, 0, 1, 2, 1] [0, 0, 1, 2, 1] _
    colorPartitionCount_cycleGraph_four_list colorPartitionCount_cycleGraph_four_list
    (by decide) (by decide) k

/-- Exact `k`-color partition count for `2C₄`. -/
theorem colorPartitionCount_two_C4 (k : ℕ) :
    (replicateGraph 2 (cycleGraph 4)).colorPartitionCount k =
      [0, 0, 2, 52, 241, 296, 126, 20, 1].getD k 0 := by
  rw [(replicateGraphTwoIso (cycleGraph 4)).colorPartitionCount_eq]
  exact colorPartitionCount_C4_sum_C4 k

/-- Exact `k`-color partition count for `3C₃`. -/
theorem colorPartitionCount_three_C3 (k : ℕ) :
    (replicateGraph 3 (cycleGraph 3)).colorPartitionCount k =
      [0, 0, 0, 36, 540, 1242, 882, 243, 27, 1].getD k 0 := by
  rw [(replicateGraphSuccIso 2 (cycleGraph 3)).colorPartitionCount_eq]
  exact colorPartitionCount_sum_list (replicateGraph 2 (cycleGraph 3)) (cycleGraph 3) 6 3
    (by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]) (Nat.card_fin 3)
    [0, 0, 0, 6, 18, 9, 1] [0, 0, 0, 1] _
    colorPartitionCount_two_C3 colorPartitionCount_cycleGraph_three
    (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₃ ⊕g C₆`. -/
theorem colorPartitionCount_C3_sum_C6 (k : ℕ) :
    (cycleGraph 3 ⊕g cycleGraph 6).colorPartitionCount k =
      [0, 0, 0, 66, 666, 1351, 910, 245, 27, 1].getD k 0 :=
  colorPartitionCount_sum_list (cycleGraph 3) (cycleGraph 6) 3 6 (Nat.card_fin 3)
    (Nat.card_fin 6) [0, 0, 0, 1] [0, 0, 1, 10, 20, 9, 1] _
    colorPartitionCount_cycleGraph_three colorPartitionCount_cycleGraph_six
    (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₄ ⊕g C₅`. -/
theorem colorPartitionCount_C4_sum_C5 (k : ℕ) :
    (cycleGraph 4 ⊕g cycleGraph 5).colorPartitionCount k =
      [0, 0, 0, 90, 750, 1415, 925, 246, 27, 1].getD k 0 :=
  colorPartitionCount_sum_list (cycleGraph 4) (cycleGraph 5) 4 5 (Nat.card_fin 4)
    (Nat.card_fin 5) [0, 0, 1, 2, 1] [0, 0, 0, 5, 5, 1] _
    colorPartitionCount_cycleGraph_four_list colorPartitionCount_cycleGraph_five
    (by decide) (by decide) k

/-- Exact `k`-color partition count for `2C₃ ⊕g C₄`. -/
theorem colorPartitionCount_two_C3_sum_C4 (k : ℕ) :
    (replicateGraph 2 (cycleGraph 3) ⊕g cycleGraph 4).colorPartitionCount k =
      [0, 0, 0, 108, 1908, 5838, 5790, 2361, 433, 35, 1].getD k 0 :=
  colorPartitionCount_sum_list (replicateGraph 2 (cycleGraph 3)) (cycleGraph 4) 6 4
    (by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]) (Nat.card_fin 4)
    [0, 0, 0, 6, 18, 9, 1] [0, 0, 1, 2, 1] _
    colorPartitionCount_two_C3 colorPartitionCount_cycleGraph_four_list
    (by decide) (by decide) k

/-- Exact `k`-color partition count for `C₅ ⊕g C₅`. -/
theorem colorPartitionCount_C5_sum_C5 (k : ℕ) :
    (cycleGraph 5 ⊕g cycleGraph 5).colorPartitionCount k =
      [0, 0, 0, 150, 2250, 6345, 6025, 2400, 435, 35, 1].getD k 0 :=
  colorPartitionCount_sum_list (cycleGraph 5) (cycleGraph 5) 5 5 (Nat.card_fin 5)
    (Nat.card_fin 5) [0, 0, 0, 5, 5, 1] [0, 0, 0, 5, 5, 1] _
    colorPartitionCount_cycleGraph_five colorPartitionCount_cycleGraph_five
    (by decide) (by decide) k

/-- Exact `k`-color partition count for `2C₅`. -/
theorem colorPartitionCount_two_C5 (k : ℕ) :
    (replicateGraph 2 (cycleGraph 5)).colorPartitionCount k =
      [0, 0, 0, 150, 2250, 6345, 6025, 2400, 435, 35, 1].getD k 0 := by
  rw [(replicateGraphTwoIso (cycleGraph 5)).colorPartitionCount_eq]
  exact colorPartitionCount_C5_sum_C5 k

end TableOne

section ElevenInequalities

private lemma avgColorCount_sum_lt_of_list {V W₁ W₂ : Type*} [Finite V] [Finite W₁] [Finite W₂]
    (G : SimpleGraph V) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (L₁ L₂ : List ℕ) (N : ℕ)
    (h1 : ∀ k, H₁.colorPartitionCount k = L₁.getD k 0)
    (h2 : ∀ k, H₂.colorPartitionCount k = L₂.getD k 0)
    (hL1 : L₁.length ≤ N + 1) (hL2 : L₂.length ≤ N + 1)
    (hle : ∀ p ∈ (Finset.range (N + 1)).sigma (fun k ↦ Finset.range k),
      L₂.getD p.1 0 * L₁.getD p.2 0 ≤ L₁.getD p.1 0 * L₂.getD p.2 0)
    (k' k : ℕ) (hkk' : k' < k)
    (hlt : L₂.getD k 0 * L₁.getD k' 0 < L₁.getD k 0 * L₂.getD k' 0) :
    (G ⊕g H₂).avgColorCount < (G ⊕g H₁).avgColorCount := by
  refine avgColorCount_sum_lt_of_cross_mul G ?_ ⟨k', k, hkk', by simpa [h1, h2] using hlt⟩
  intro a b hab
  rw [h1 a, h1 b, h2 a, h2 b]
  by_cases hb : b < N + 1
  · exact hle ⟨b, a⟩ (Finset.mem_sigma.2 ⟨Finset.mem_range.2 hb, Finset.mem_range.2 hab⟩)
  · rw [list_getD_eq_zero_of_length_le (by omega : L₁.length ≤ b),
      list_getD_eq_zero_of_length_le (by omega : L₂.length ≤ b), zero_mul, zero_mul]

/-- For every finite graph `G`, `A(G ⊕g C₆) < A(G ⊕g 2C₃)`. -/
theorem avgColorCount_sum_C6_lt_two_C3 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g cycleGraph 6).avgColorCount < (G ⊕g replicateGraph 2 (cycleGraph 3)).avgColorCount :=
  avgColorCount_sum_lt_of_list G [0, 0, 0, 6, 18, 9, 1] [0, 0, 1, 10, 20, 9, 1] 6
    colorPartitionCount_two_C3 colorPartitionCount_cycleGraph_six
    (by decide) (by decide) (by decide) 2 3 (by decide) (by decide)

/-- Sum-form variant: for every finite graph `G`, `A(G ⊕g C₆) < A(G ⊕g (C₃ ⊕g C₃))`. -/
theorem avgColorCount_sum_C6_lt_C3_C3 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g cycleGraph 6).avgColorCount < (G ⊕g (cycleGraph 3 ⊕g cycleGraph 3)).avgColorCount := by
  rw [← (Iso.sumCongr Iso.refl (replicateGraphTwoIso (cycleGraph 3))).avgColorCount_eq]
  exact avgColorCount_sum_C6_lt_two_C3 G

/-- For every finite graph `G`, `A(G ⊕g C₇) < A(G ⊕g (C₃ ⊕g C₄))`. -/
theorem avgColorCount_sum_C7_lt_C3_C4 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g cycleGraph 7).avgColorCount < (G ⊕g (cycleGraph 3 ⊕g cycleGraph 4)).avgColorCount :=
  avgColorCount_sum_lt_of_list G [0, 0, 0, 18, 66, 55, 14, 1] [0, 0, 0, 21, 70, 56, 14, 1] 7
    colorPartitionCount_C3_sum_C4 colorPartitionCount_cycleGraph_seven
    (by decide) (by decide) (by decide) 3 4 (by decide) (by decide)

/-- For every finite graph `G`, `A(G ⊕g C₈) < A(G ⊕g (C₃ ⊕g C₅))`. -/
theorem avgColorCount_sum_C8_lt_C3_C5 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g cycleGraph 8).avgColorCount < (G ⊕g (cycleGraph 3 ⊕g cycleGraph 5)).avgColorCount :=
  avgColorCount_sum_lt_of_list G [0, 0, 0, 30, 210, 285, 125, 20, 1]
    [0, 0, 1, 42, 231, 294, 126, 20, 1] 8
    colorPartitionCount_C3_sum_C5 colorPartitionCount_cycleGraph_eight
    (by decide) (by decide) (by decide) 2 3 (by decide) (by decide)

/-- For every finite graph `G`, `A(G ⊕g (C₃ ⊕g K₂)) < A(G ⊕g C₅)`. -/
theorem avgColorCount_sum_C3_K2_lt_C5 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g (cycleGraph 3 ⊕g (⊤ : SimpleGraph (Fin 2)))).avgColorCount <
      (G ⊕g cycleGraph 5).avgColorCount :=
  avgColorCount_sum_lt_of_list G [0, 0, 0, 5, 5, 1] [0, 0, 0, 6, 6, 1] 5
    colorPartitionCount_cycleGraph_five colorPartitionCount_C3_sum_K2
    (by decide) (by decide) (by decide) 3 5 (by decide) (by decide)

/-- For every finite graph `G`, `A(G ⊕g (C₄ ⊕g K₂)) < A(G ⊕g 2C₃)`. -/
theorem avgColorCount_sum_C4_K2_lt_two_C3 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g (cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2)))).avgColorCount <
      (G ⊕g replicateGraph 2 (cycleGraph 3)).avgColorCount :=
  avgColorCount_sum_lt_of_list G [0, 0, 0, 6, 18, 9, 1] [0, 0, 2, 16, 25, 10, 1] 6
    colorPartitionCount_two_C3 colorPartitionCount_C4_sum_K2
    (by decide) (by decide) (by decide) 2 3 (by decide) (by decide)

/-- For every finite graph `G`, `A(G ⊕g (C₅ ⊕g K₂)) < A(G ⊕g (C₃ ⊕g C₄))`. -/
theorem avgColorCount_sum_C5_K2_lt_C3_C4 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g (cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 2)))).avgColorCount <
      (G ⊕g (cycleGraph 3 ⊕g cycleGraph 4)).avgColorCount :=
  avgColorCount_sum_lt_of_list G [0, 0, 0, 18, 66, 55, 14, 1] [0, 0, 0, 30, 90, 65, 15, 1] 7
    colorPartitionCount_C3_sum_C4 colorPartitionCount_C5_sum_K2
    (by decide) (by decide) (by decide) 3 4 (by decide) (by decide)

/-- For every finite graph `G`, `A(G ⊕g (C₄ ⊕g K₁)) < A(G ⊕g C₅)`. -/
theorem avgColorCount_sum_C4_K1_lt_C5 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g (cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 1)))).avgColorCount <
      (G ⊕g cycleGraph 5).avgColorCount :=
  avgColorCount_sum_lt_of_list G [0, 0, 0, 5, 5, 1] [0, 0, 2, 7, 6, 1] 5
    colorPartitionCount_cycleGraph_five colorPartitionCount_C4_sum_K1
    (by decide) (by decide) (by decide) 2 3 (by decide) (by decide)

/-- For every finite graph `G`, `A(G ⊕g (C₅ ⊕g K₁)) < A(G ⊕g 2C₃)`. -/
theorem avgColorCount_sum_C5_K1_lt_two_C3 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g (cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 1)))).avgColorCount <
      (G ⊕g replicateGraph 2 (cycleGraph 3)).avgColorCount :=
  avgColorCount_sum_lt_of_list G [0, 0, 0, 6, 18, 9, 1] [0, 0, 0, 15, 25, 10, 1] 6
    colorPartitionCount_two_C3 colorPartitionCount_C5_sum_K1
    (by decide) (by decide) (by decide) 3 4 (by decide) (by decide)

/-- For every finite graph `G`, `A(G ⊕g 2C₄) < A(G ⊕g (C₃ ⊕g C₅))`. -/
theorem avgColorCount_sum_two_C4_lt_C3_C5 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g replicateGraph 2 (cycleGraph 4)).avgColorCount <
      (G ⊕g (cycleGraph 3 ⊕g cycleGraph 5)).avgColorCount :=
  avgColorCount_sum_lt_of_list G [0, 0, 0, 30, 210, 285, 125, 20, 1]
    [0, 0, 2, 52, 241, 296, 126, 20, 1] 8
    colorPartitionCount_C3_sum_C5 colorPartitionCount_two_C4
    (by decide) (by decide) (by decide) 2 3 (by decide) (by decide)

/-- For every finite graph `G`, `A(G ⊕g (C₄ ⊕g C₅)) < A(G ⊕g 3C₃)`. -/
theorem avgColorCount_sum_C4_C5_lt_three_C3 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g (cycleGraph 4 ⊕g cycleGraph 5)).avgColorCount <
      (G ⊕g replicateGraph 3 (cycleGraph 3)).avgColorCount :=
  avgColorCount_sum_lt_of_list G [0, 0, 0, 36, 540, 1242, 882, 243, 27, 1]
    [0, 0, 0, 90, 750, 1415, 925, 246, 27, 1] 9
    colorPartitionCount_three_C3 colorPartitionCount_C4_sum_C5
    (by decide) (by decide) (by decide) 3 4 (by decide) (by decide)

/-- For every finite graph `G`, `A(G ⊕g 2C₅) < A(G ⊕g (2C₃ ⊕g C₄))`. -/
theorem avgColorCount_sum_two_C5_lt_two_C3_C4 {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g replicateGraph 2 (cycleGraph 5)).avgColorCount <
      (G ⊕g (replicateGraph 2 (cycleGraph 3) ⊕g cycleGraph 4)).avgColorCount :=
  avgColorCount_sum_lt_of_list G [0, 0, 0, 108, 1908, 5838, 5790, 2361, 433, 35, 1]
    [0, 0, 0, 150, 2250, 6345, 6025, 2400, 435, 35, 1] 10
    colorPartitionCount_two_C3_sum_C4 colorPartitionCount_two_C5
    (by decide) (by decide) (by decide) 3 4 (by decide) (by decide)

/-- Combined eleven strict `avgColorCount` inequalities for disjoint sums over any finite simple
graph `G`. -/
theorem eleven_inequalities {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G ⊕g cycleGraph 6).avgColorCount < (G ⊕g replicateGraph 2 (cycleGraph 3)).avgColorCount ∧
    (G ⊕g cycleGraph 7).avgColorCount < (G ⊕g (cycleGraph 3 ⊕g cycleGraph 4)).avgColorCount ∧
    (G ⊕g cycleGraph 8).avgColorCount < (G ⊕g (cycleGraph 3 ⊕g cycleGraph 5)).avgColorCount ∧
    (G ⊕g (cycleGraph 3 ⊕g (⊤ : SimpleGraph (Fin 2)))).avgColorCount <
      (G ⊕g cycleGraph 5).avgColorCount ∧
    (G ⊕g (cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2)))).avgColorCount <
      (G ⊕g replicateGraph 2 (cycleGraph 3)).avgColorCount ∧
    (G ⊕g (cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 2)))).avgColorCount <
      (G ⊕g (cycleGraph 3 ⊕g cycleGraph 4)).avgColorCount ∧
    (G ⊕g (cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 1)))).avgColorCount <
      (G ⊕g cycleGraph 5).avgColorCount ∧
    (G ⊕g (cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 1)))).avgColorCount <
      (G ⊕g replicateGraph 2 (cycleGraph 3)).avgColorCount ∧
    (G ⊕g replicateGraph 2 (cycleGraph 4)).avgColorCount <
      (G ⊕g (cycleGraph 3 ⊕g cycleGraph 5)).avgColorCount ∧
    (G ⊕g (cycleGraph 4 ⊕g cycleGraph 5)).avgColorCount <
      (G ⊕g replicateGraph 3 (cycleGraph 3)).avgColorCount ∧
    (G ⊕g replicateGraph 2 (cycleGraph 5)).avgColorCount <
      (G ⊕g (replicateGraph 2 (cycleGraph 3) ⊕g cycleGraph 4)).avgColorCount :=
  ⟨avgColorCount_sum_C6_lt_two_C3 G, avgColorCount_sum_C7_lt_C3_C4 G,
    avgColorCount_sum_C8_lt_C3_C5 G, avgColorCount_sum_C3_K2_lt_C5 G,
    avgColorCount_sum_C4_K2_lt_two_C3 G, avgColorCount_sum_C5_K2_lt_C3_C4 G,
    avgColorCount_sum_C4_K1_lt_C5 G, avgColorCount_sum_C5_K1_lt_two_C3 G,
    avgColorCount_sum_two_C4_lt_C3_C5 G, avgColorCount_sum_C4_C5_lt_three_C3 G,
    avgColorCount_sum_two_C5_lt_two_C3_C4 G⟩

end ElevenInequalities

section ConcludingCounterexample

private abbrev TriTriple : Type :=
  { t : Fin 3 × Fin 3 × Fin 3 // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 }

private abbrev PrismThreeColoring : Type :=
  { p : TriTriple × TriTriple //
    p.1.1.1 ≠ p.2.1.2.1 ∧ p.2.1.1 ≠ p.1.1.2.2 ∧ p.1.1.2.1 ≠ p.2.1.2.2 }

private lemma not_colorable_two_compl_cycleGraph_six : ¬ (cycleGraph 6)ᶜ.Colorable 2 := by
  rintro ⟨c⟩
  have h02 : c 0 ≠ c 2 := c.valid (by decide : (cycleGraph 6)ᶜ.Adj 0 2)
  have h04 : c 0 ≠ c 4 := c.valid (by decide : (cycleGraph 6)ᶜ.Adj 0 4)
  have h24 : c 2 ≠ c 4 := c.valid (by decide : (cycleGraph 6)ᶜ.Adj 2 4)
  generalize c 0 = a, c 2 = b, c 4 = d at h02 h04 h24
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp at h02 h04 h24

private lemma compl_cycleGraph_six_adj_iff (u v : Fin 6) :
    (cycleGraph 6)ᶜ.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨ (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
      (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> decide

private def complCycleSixColoringThreeEquiv :
    (cycleGraph 6)ᶜ.Coloring (Fin 3) ≃ PrismThreeColoring where
  toFun c :=
    ⟨(⟨(c 0, c 2, c 4), c.valid (by decide), c.valid (by decide), c.valid (by decide)⟩,
      ⟨(c 1, c 3, c 5), c.valid (by decide), c.valid (by decide), c.valid (by decide)⟩),
      c.valid (by decide), c.valid (by decide), c.valid (by decide)⟩
  invFun p :=
    Coloring.mk
      (fun u ↦ match u with
        | 0 => p.1.1.1.1
        | 1 => p.1.2.1.1
        | 2 => p.1.1.1.2.1
        | 3 => p.1.2.1.2.1
        | 4 => p.1.1.1.2.2
        | 5 => p.1.2.1.2.2)
      (by
        intro u v hadj
        rcases p with ⟨⟨⟨⟨a0, a2, a4⟩, h02, h04, h24⟩, ⟨⟨a1, a3, a5⟩, h13, h15, h35⟩⟩,
          h03, h14, h25⟩
        rw [compl_cycleGraph_six_adj_iff] at hadj
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h02
        · exact h02.symm
        · exact h04
        · exact h04.symm
        · exact h24
        · exact h24.symm
        · exact h13
        · exact h13.symm
        · exact h15
        · exact h15.symm
        · exact h35
        · exact h35.symm
        · exact h03
        · exact h03.symm
        · exact h14
        · exact h14.symm
        · exact h25
        · exact h25.symm)
  left_inv c := by
    ext u
    fin_cases u <;> rfl
  right_inv p := by
    rcases p with ⟨⟨⟨⟨_, _, _⟩, _⟩, ⟨⟨_, _, _⟩, _⟩⟩, _⟩
    rfl

private lemma card_coloring_three_compl_cycleGraph_six :
    Nat.card ((cycleGraph 6)ᶜ.Coloring (Fin 3)) = 12 := by
  rw [Nat.card_congr complCycleSixColoringThreeEquiv, Nat.card_eq_fintype_card]
  decide

/-- Exact `k`-color partition counts for `(cycleGraph 6)ᶜ`:
`[0, 0, 0, 2, 9, 6, 1]`. -/
theorem colorPartitionCount_compl_cycleGraph_six (k : ℕ) :
    (cycleGraph 6)ᶜ.colorPartitionCount k = [0, 0, 0, 2, 9, 6, 1].getD k 0 := by
  have h0 : (cycleGraph 6)ᶜ.colorPartitionCount 0 = 0 :=
    SimpleGraph.colorPartitionCount_zero_of_nonempty
  have h1 : (cycleGraph 6)ᶜ.colorPartitionCount 1 = 0 :=
    SimpleGraph.colorPartitionCount_eq_zero_of_not_colorable fun hc ↦
      not_colorable_two_compl_cycleGraph_six (hc.mono (by decide))
  have h2 : (cycleGraph 6)ᶜ.colorPartitionCount 2 = 0 :=
    SimpleGraph.colorPartitionCount_eq_zero_of_not_colorable not_colorable_two_compl_cycleGraph_six
  have h6 : (cycleGraph 6)ᶜ.colorPartitionCount 6 = 1 := by
    simpa [Nat.card_fin] using (cycleGraph 6)ᶜ.colorPartitionCount_card_self
  have hcol3 := SimpleGraph.card_coloring_fin_eq_sum_colorPartitionCount_mul_descFactorial
    (cycleGraph 6)ᶜ 3
  rw [card_coloring_three_compl_cycleGraph_six, Nat.card_fin] at hcol3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h6, zero_mul,
    show Nat.descFactorial 3 3 = 6 by decide, show Nat.descFactorial 3 4 = 0 by decide,
    show Nat.descFactorial 3 5 = 0 by decide, show Nat.descFactorial 3 6 = 0 by decide,
    mul_zero, add_zero] at hcol3
  have h3 : (cycleGraph 6)ᶜ.colorPartitionCount 3 = 2 := by omega
  have hB : (cycleGraph 6)ᶜ.graphicalBell = 18 := by
    rw [SimpleGraph.graphicalBell_compl_cycleGraph (by decide)]; decide
  have hT : (cycleGraph 6)ᶜ.graphicalTwoBell = 78 := by
    rw [SimpleGraph.graphicalTwoBell_compl_cycleGraph (by decide)]; decide
  have hBsum := (cycleGraph 6)ᶜ.graphicalBell_eq_sum_colorPartitionCount
  have hTsum := (cycleGraph 6)ᶜ.graphicalTwoBell_eq_sum_mul_colorPartitionCount
  rw [hB, Nat.card_fin] at hBsum
  rw [hT, Nat.card_fin] at hTsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h6,
    mul_zero, mul_one] at hBsum hTsum
  have h4 : (cycleGraph 6)ᶜ.colorPartitionCount 4 = 9 := by omega
  have h5 : (cycleGraph 6)ᶜ.colorPartitionCount 5 = 6 := by omega
  rcases eq_or_ne k 0 with rfl | hk0; · exact h0
  rcases eq_or_ne k 1 with rfl | hk1; · exact h1
  rcases eq_or_ne k 2 with rfl | hk2; · exact h2
  rcases eq_or_ne k 3 with rfl | hk3; · exact h3
  rcases eq_or_ne k 4 with rfl | hk4; · exact h4
  rcases eq_or_ne k 5 with rfl | hk5; · exact h5
  rcases eq_or_ne k 6 with rfl | hk6; · exact h6
  have hlt : Nat.card (Fin 6) < k := by rw [Nat.card_fin]; omega
  rw [(cycleGraph 6)ᶜ.colorPartitionCount_eq_zero_of_lt hlt,
    list_getD_eq_zero_of_length_le (by change 7 ≤ k; omega)]

private lemma avgColorCount_eq_of_list {V : Type*} [Finite V] (G : SimpleGraph V)
    (nV B T : ℕ) (hV : Nat.card V = nV) (L : List ℕ)
    (hG : ∀ k, G.colorPartitionCount k = L.getD k 0)
    (hB : ∑ k ∈ Finset.range (nV + 1), L.getD k 0 = B)
    (hT : ∑ k ∈ Finset.range (nV + 1), k * L.getD k 0 = T) :
    G.avgColorCount = (T : ℚ) / (B : ℚ) := by
  have hGB : G.graphicalBell = B := by
    rw [SimpleGraph.graphicalBell_eq_sum_colorPartitionCount, hV]
    simp_rw [hG]
    exact hB
  have hGT : G.graphicalTwoBell = T := by
    rw [SimpleGraph.graphicalTwoBell_eq_sum_mul_colorPartitionCount, hV]
    simp_rw [hG]
    exact hT
  rw [SimpleGraph.avgColorCount_def, hGB, hGT]

private lemma colorPartitionCount_compl_cycleGraph_six_sum_K4 (k : ℕ) :
    ((cycleGraph 6)ᶜ ⊕g (⊤ : SimpleGraph (Fin 4))).colorPartitionCount k =
      [0, 0, 0, 0, 264, 1656, 2472, 1346, 309, 30, 1].getD k 0 :=
  colorPartitionCount_sum_top_list (cycleGraph 6)ᶜ 6 4 (Nat.card_fin 6)
    [0, 0, 0, 2, 9, 6, 1] _ colorPartitionCount_compl_cycleGraph_six (by decide) (by decide) k

private lemma colorPartitionCount_K4 (k : ℕ) :
    (⊤ : SimpleGraph (Fin 4)).colorPartitionCount k = [0, 0, 0, 0, 1].getD k 0 := by
  rw [SimpleGraph.colorPartitionCount_top, Nat.card_fin]
  rcases k with _ | _ | _ | _ | _ | k <;> simp

private lemma colorPartitionCount_two_K4 (k : ℕ) :
    (replicateGraph 2 (⊤ : SimpleGraph (Fin 4))).colorPartitionCount k =
      [0, 0, 0, 0, 24, 96, 72, 16, 1].getD k 0 := by
  rw [(replicateGraphTwoIso (⊤ : SimpleGraph (Fin 4))).colorPartitionCount_eq]
  exact colorPartitionCount_sum_top_list (⊤ : SimpleGraph (Fin 4)) 4 4 (Nat.card_fin 4)
    [0, 0, 0, 0, 1] _ colorPartitionCount_K4 (by decide) (by decide) k

private lemma colorPartitionCount_two_K4_sum_K2 (k : ℕ) :
    (replicateGraph 2 (⊤ : SimpleGraph (Fin 4)) ⊕g
      (⊤ : SimpleGraph (Fin 2))).colorPartitionCount k =
      [0, 0, 0, 0, 288, 2112, 3144, 1632, 352, 32, 1].getD k 0 :=
  colorPartitionCount_sum_top_list (replicateGraph 2 (⊤ : SimpleGraph (Fin 4))) 8 2
    (by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin])
    [0, 0, 0, 0, 24, 96, 72, 16, 1] _ colorPartitionCount_two_K4 (by decide) (by decide) k

/-- Exact average color count `A((C₆)ᶜ ⊕g K₄) = 36342 / 6078`. -/
theorem avgColorCount_compl_cycleGraph_six_sum_K4 :
    ((cycleGraph 6)ᶜ ⊕g (⊤ : SimpleGraph (Fin 4))).avgColorCount = 36342 / 6078 :=
  avgColorCount_eq_of_list ((cycleGraph 6)ᶜ ⊕g (⊤ : SimpleGraph (Fin 4))) 10 6078 36342
    (by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin])
    [0, 0, 0, 0, 264, 1656, 2472, 1346, 309, 30, 1]
    colorPartitionCount_compl_cycleGraph_six_sum_K4 (by decide) (by decide)

/-- Exact average color count `A(2 K₄ ⊕g K₂) = 45114 / 7561`. -/
theorem avgColorCount_two_K4_sum_K2 :
    (replicateGraph 2 (⊤ : SimpleGraph (Fin 4)) ⊕g
      (⊤ : SimpleGraph (Fin 2))).avgColorCount = 45114 / 7561 :=
  avgColorCount_eq_of_list
    (replicateGraph 2 (⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 2))) 10 7561 45114
    (by rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin])
    [0, 0, 0, 0, 288, 2112, 3144, 1632, 352, 32, 1]
    colorPartitionCount_two_K4_sum_K2 (by decide) (by decide)

/-- `(C₆)ᶜ ⊕g K₄` has order `10` and maximum degree `3`. -/
theorem order_and_maxDegree_compl_cycleGraph_six_sum_K4 :
    Nat.card (Fin 6 ⊕ Fin 4) = 10 ∧
      ((cycleGraph 6)ᶜ ⊕g (⊤ : SimpleGraph (Fin 4))).maxDegree = 3 := by
  refine ⟨by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin], ?_⟩
  rw [maxDegree_sum]
  decide

/-- `2 K₄ ⊕g K₂` has order `10` and maximum degree `3`. -/
theorem order_and_maxDegree_two_K4_sum_K2 :
    Nat.card ((Fin 2 × Fin 4) ⊕ Fin 2) = 10 ∧
      (replicateGraph 2 (⊤ : SimpleGraph (Fin 4)) ⊕g
        (⊤ : SimpleGraph (Fin 2))).maxDegree = 3 := by
  refine ⟨by rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin], ?_⟩
  rw [maxDegree_sum, maxDegree_replicateGraph (by decide)]
  decide

/-- Among graphs of order `10` and maximum degree `3`, `2 K₄ ⊕g K₂` has strictly smaller average
color count than `(C₆)ᶜ ⊕g K₄`: `A(2 K₄ ⊕g K₂) < A((C₆)ᶜ ⊕g K₄)`. -/
theorem concluding_counterexample_order_ten_maxDegree_three :
    (replicateGraph 2 (⊤ : SimpleGraph (Fin 4)) ⊕g
      (⊤ : SimpleGraph (Fin 2))).avgColorCount <
      ((cycleGraph 6)ᶜ ⊕g (⊤ : SimpleGraph (Fin 4))).avgColorCount := by
  rw [avgColorCount_two_K4_sum_K2, avgColorCount_compl_cycleGraph_six_sum_K4]
  norm_num

end ConcludingCounterexample

section Witness

/-- Concrete non-vacuity witness for `eleven_inequalities` and the order-`10`, maximum-degree-`3`
counterexample `(C₆)ᶜ ⊕g K₄`. -/
theorem tableInequalities_witness :
    Nontrivial (Fin 6 ⊕ Fin 4) ∧
      ((⊤ : SimpleGraph (Fin 1)) ⊕g cycleGraph 6).avgColorCount <
        ((⊤ : SimpleGraph (Fin 1)) ⊕g replicateGraph 2 (cycleGraph 3)).avgColorCount ∧
      ((cycleGraph 6)ᶜ ⊕g (⊤ : SimpleGraph (Fin 4))).maxDegree = 3 ∧
      (replicateGraph 2 (⊤ : SimpleGraph (Fin 4)) ⊕g
        (⊤ : SimpleGraph (Fin 2))).maxDegree = 3 ∧
      (replicateGraph 2 (⊤ : SimpleGraph (Fin 4)) ⊕g
        (⊤ : SimpleGraph (Fin 2))).avgColorCount <
        ((cycleGraph 6)ᶜ ⊕g (⊤ : SimpleGraph (Fin 4))).avgColorCount :=
  ⟨⟨Sum.inl 0, Sum.inr 0, by decide⟩,
    (eleven_inequalities (⊤ : SimpleGraph (Fin 1))).1,
    order_and_maxDegree_compl_cycleGraph_six_sum_K4.2,
    order_and_maxDegree_two_K4_sum_K2.2,
    concluding_counterexample_order_ten_maxDegree_three⟩

end Witness

end Papers.arxiv_2105_01120
