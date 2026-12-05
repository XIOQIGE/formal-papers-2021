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

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.TailTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycle-Splitting Dominance for Average Color Count (`arXiv:2105.01120v1`)

Cross-product determinant analysis and cycle-splitting strict dominance
`A(G ⊕g C_n) < A(G ⊕g (C_{n-3} ⊕g C_3))` for all `6 ≤ n` and every finite simple graph `G`,
from Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, and Pierre Hauweele,
*Upper bounds on the average number of colors in the non-equivalent colorings of a graph*
(`arXiv:2105.01120v1`).

## Main declarations

- **Cross-product determinant**: `cycleReduceDiff`, `cycleReduceDiff_def`.
- **Cycle-splitting dominance**: `avgColorCount_sum_cycleGraph_lt_sub_three_add_three` and
  `cycleReduction_witness`.

## Source correspondence

Corresponds to `avcolUB.tex` (`arXiv:2105.01120v1`):

- Section 4, Lemma 4.5 (``, lines 563–695):
  `cycleReduceDiff`, `cycleReduceDiff_def`,
  `avgColorCount_sum_cycleGraph_lt_sub_three_add_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01120

open SimpleGraph
open scoped Nat

section CycleReduction

private def sumFinZeroRightIso {V : Type*} (G : SimpleGraph V) :
    G ⊕g (⊥ : SimpleGraph (Fin 0)) ≃g G where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv := by rintro (x | i); exacts [rfl, Fin.elim0 i]
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    rintro (x | i) (y | j) <;>
      first | exact Fin.elim0 i | exact Fin.elim0 j | (simp; rfl)

private lemma colorPartitionCount_cycleGraph_add_pred {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    (cycleGraph (m + 1)).colorPartitionCount k + (cycleGraph m).colorPartitionCount k =
      (pathGraph (m + 1)).colorPartitionCount k := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  have h := SimpleGraph.colorPartitionCount_cycleGraph_add_four_sum r (⊥ : SimpleGraph (Fin 0)) k
  rwa [(sumFinZeroRightIso _).colorPartitionCount_eq,
    (sumFinZeroRightIso _).colorPartitionCount_eq,
    (sumFinZeroRightIso _).colorPartitionCount_eq] at h

private lemma colorPartitionCount_pathGraph_eq_tailTriangleGraph_add {n : ℕ} (hn : 3 ≤ n)
    (k : ℕ) :
    (pathGraph n).colorPartitionCount k =
      (tailTriangleGraph n).colorPartitionCount k +
        (pathGraph (n - 1)).colorPartitionCount k := by
  have h := SimpleGraph.colorPartitionCount_pathGraph_sum_eq_tailTriangleGraph_add hn
    (⊥ : SimpleGraph (Fin 0)) k
  rwa [(sumFinZeroRightIso _).colorPartitionCount_eq,
    (sumFinZeroRightIso _).colorPartitionCount_eq,
    (sumFinZeroRightIso _).colorPartitionCount_eq] at h

private lemma colorPartitionCount_sum_triangle_lt {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : k < 3) :
    (G ⊕g cycleGraph 3).colorPartitionCount k = 0 := by
  rw [cycleGraph_three_eq_top, colorPartitionCount_sum_top_eq_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  simp [Nat.choose_eq_zero_of_lt (by omega : k - i < 3 - i)]

private def cycleCountFun : ℕ → ℕ → ℕ
  | 0, _ | 1, _ | 2, _ => 0
  | 3, k => if k = 3 then 1 else 0
  | m + 4, k =>
    if k < 2 then 0
    else if k = 2 then if Even (m + 4) then 1 else 0
    else (k - 1) * cycleCountFun (m + 3) k + cycleCountFun (m + 3) (k - 1)

private lemma colorPartitionCount_cycleGraph_eq_fun {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (cycleGraph n).colorPartitionCount k = cycleCountFun n k := by
  induction n, hn using Nat.le_induction generalizing k with
  | base => rw [cycleGraph_three_eq_top, SimpleGraph.colorPartitionCount_top, Nat.card_fin]; rfl
  | succ m hm ih =>
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
    rw [show r + 3 + 1 = r + 4 by rfl]
    change (cycleGraph (r + 4)).colorPartitionCount k =
      if k < 2 then 0 else if k = 2 then if Even (r + 4) then 1 else 0
      else (k - 1) * cycleCountFun (r + 3) k + cycleCountFun (r + 3) (k - 1)
    rcases lt_trichotomy k 2 with hk2 | rfl | hk2
    · rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
      · simp [SimpleGraph.colorPartitionCount_zero_of_nonempty]
      · simp [colorPartitionCount_cycleGraph_one (by omega : 3 ≤ r + 4)]
    · simp [colorPartitionCount_cycleGraph_two (by omega : 3 ≤ r + 4)]
    · have hk_not_lt : ¬ k < 2 := by omega
      have hk_ne_two : k ≠ 2 := by omega
      simp only [hk_not_lt, ↓reduceIte, hk_ne_two]
      rw [cycleGraph_colorPartitionCount_succ (by omega : 4 ≤ r + 4) (by omega),
        show r + 4 - 1 = r + 3 by omega, ih k, ih (k - 1)]

private def sumTriangleCountFun (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (min 3 k + 1),
    Nat.choose (k - i) (3 - i) * Nat.choose 3 i * (3 - i)! * cycleCountFun (n - 3) (k - i)

private lemma colorPartitionCount_sum_triangle_eq_fun {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    (cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount k = sumTriangleCountFun n k := by
  rw [cycleGraph_three_eq_top, colorPartitionCount_sum_top_eq_sum, sumTriangleCountFun]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [colorPartitionCount_cycleGraph_eq_fun (by omega : 3 ≤ n - 3)]

private lemma neg_one_pow_bounds (n : ℕ) : -1 ≤ (-1 : ℤ) ^ n ∧ (-1 : ℤ) ^ n ≤ 1 := by
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hev.neg_one_pow]; decide
  · rw [hodd.neg_one_pow]; decide

/-- Cross-product determinant comparing `C_{n-3} ⊕g C_3` and `C_n` at color counts `(k, k')`:
`f_n(k, k') = S(C_{n-3} ⊕g C_3, k) * S(C_n, k') - S(C_n, k) * S(C_{n-3} ⊕g C_3, k')`. -/
noncomputable def cycleReduceDiff (n k k' : ℕ) : ℤ :=
  ((cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount k : ℤ) *
      (cycleGraph n).colorPartitionCount k' -
    ((cycleGraph n).colorPartitionCount k : ℤ) *
      (cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount k'

/-- Definitional expansion of `cycleReduceDiff`. -/
theorem cycleReduceDiff_def (n k k' : ℕ) :
    cycleReduceDiff n k k' =
      ((cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount k : ℤ) *
          (cycleGraph n).colorPartitionCount k' -
        ((cycleGraph n).colorPartitionCount k : ℤ) *
          (cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount k' :=
  by rfl

private lemma cycleReduceDiff_nonneg_of_small {n : ℕ} (hn : n = 6 ∨ n = 7 ∨ n = 8)
    {k' k : ℕ} (hkk' : k' < k) : 0 ≤ cycleReduceDiff n k k' := by
  rcases lt_or_ge n k with hnk | hkn
  · have hz1 : (cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount k = 0 :=
      (cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount_eq_zero_of_lt
        (by rw [Nat.card_sum]; simp; omega)
    have hz2 : (cycleGraph n).colorPartitionCount k = 0 :=
      (cycleGraph n).colorPartitionCount_eq_zero_of_lt (by rw [Nat.card_fin]; omega)
    rw [cycleReduceDiff_def, hz1, hz2]; simp
  · rw [cycleReduceDiff_def, colorPartitionCount_sum_triangle_eq_fun (by omega),
      colorPartitionCount_cycleGraph_eq_fun (by omega),
      colorPartitionCount_cycleGraph_eq_fun (by omega),
      colorPartitionCount_sum_triangle_eq_fun (by omega)]
    have hdec : ∀ (a : Fin 3) (j' j : Fin 9), j'.val < j.val →
        (sumTriangleCountFun (a.val + 6) j.val : ℤ) * (cycleCountFun (a.val + 6) j'.val : ℤ) -
          (cycleCountFun (a.val + 6) j.val : ℤ) *
            (sumTriangleCountFun (a.val + 6) j'.val : ℤ) ≥ 0 := by decide
    rcases hn with rfl | rfl | rfl
    · exact hdec ⟨0, by decide⟩ ⟨k', by omega⟩ ⟨k, by omega⟩ hkk'
    · exact hdec ⟨1, by decide⟩ ⟨k', by omega⟩ ⟨k, by omega⟩ hkk'
    · exact hdec ⟨2, by decide⟩ ⟨k', by omega⟩ ⟨k, by omega⟩ hkk'

private lemma cycleReduceDiff_self (n k : ℕ) : cycleReduceDiff n k k = 0 := by
  rw [cycleReduceDiff_def]; ring

private lemma cycleReduceDiff_gt {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : n < k) (k' : ℕ) :
    cycleReduceDiff n k k' = 0 := by
  have hz1 : (cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount k = 0 :=
    (cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount_eq_zero_of_lt
      (by rw [Nat.card_sum]; simp; omega)
  have hz2 : (cycleGraph n).colorPartitionCount k = 0 :=
    (cycleGraph n).colorPartitionCount_eq_zero_of_lt (by rw [Nat.card_fin]; omega)
  rw [cycleReduceDiff_def, hz1, hz2]; simp

private lemma cycleReduceDiff_le_two (n k : ℕ) {k' : ℕ} (hk' : k' ≤ 2) :
    0 ≤ cycleReduceDiff n k k' := by
  rw [cycleReduceDiff_def, colorPartitionCount_sum_triangle_lt _ (by omega : k' < 3)]
  simp only [Nat.cast_zero, mul_zero, sub_zero]; positivity

private lemma cycleReduceDiff_even_self_two {n : ℕ} (hn : 6 ≤ n) (hev : Even n) :
    cycleReduceDiff n n 2 = 1 := by
  have hs1 := (cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount_card_self
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin, show n - 3 + 3 = n by omega] at hs1
  have hs2 : (cycleGraph n).colorPartitionCount n = 1 := by
    simpa [Nat.card_fin] using (cycleGraph n).colorPartitionCount_card_self
  have h2 : (cycleGraph n).colorPartitionCount 2 = 1 := by
    rw [colorPartitionCount_cycleGraph_two (by omega)]; simp [hev]
  rw [cycleReduceDiff_def, hs1, hs2, h2, colorPartitionCount_sum_triangle_lt _ (by decide)]
  norm_num

private lemma cycleReduceDiff_odd_self_three {n : ℕ} (hn : 9 ≤ n) (hodd : Odd n) :
    0 < cycleReduceDiff n n 3 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r + 9 := by rcases hodd with ⟨m, rfl⟩; exact ⟨m - 4, by omega⟩
  induction r with
  | zero =>
    change 0 < cycleReduceDiff 9 9 3
    rw [cycleReduceDiff_def, colorPartitionCount_sum_triangle_eq_fun (by decide),
      colorPartitionCount_cycleGraph_eq_fun (by decide),
      colorPartitionCount_cycleGraph_eq_fun (by decide),
      colorPartitionCount_sum_triangle_eq_fun (by decide)]; decide
  | succ r ih =>
    have hodd_m : Odd (2 * r + 9) := ⟨r + 4, by omega⟩
    have hih := ih (by omega) hodd_m
    let m := 2 * r + 9
    have hs_card : ∀ a, 3 ≤ a →
        (cycleGraph (a - 3) ⊕g cycleGraph 3).colorPartitionCount a = 1 := fun a ha ↦ by
      have hc := (cycleGraph (a - 3) ⊕g cycleGraph 3).colorPartitionCount_card_self
      rwa [Nat.card_sum, Nat.card_fin, Nat.card_fin, show a - 3 + 3 = a by omega] at hc
    have hc_card : ∀ a, (cycleGraph a).colorPartitionCount a = 1 := fun a ↦ by
      simpa [Nat.card_fin] using (cycleGraph a).colorPartitionCount_card_self
    have hC_step2 := cycleGraph_colorPartitionCount_succ (n := m + 2) (k := 3)
      (by omega) (le_refl 3)
    have hC_step1 := cycleGraph_colorPartitionCount_succ (n := m + 1) (k := 3)
      (by omega) (le_refl 3)
    rw [show m + 2 - 1 = m + 1 by omega, show (3 : ℕ) - 1 = 2 by rfl] at hC_step2
    rw [Nat.add_sub_cancel, show (3 : ℕ) - 1 = 2 by rfl] at hC_step1
    have hC2_1 : (cycleGraph (m + 1)).colorPartitionCount 2 = 1 := by
      rw [colorPartitionCount_cycleGraph_two (by omega)]
      have hev1 : Even (m + 1) := ⟨r + 5, by dsimp only [m]; omega⟩
      simp [hev1]
    have hC2_0 : (cycleGraph m).colorPartitionCount 2 = 0 := by
      rw [colorPartitionCount_cycleGraph_two (by omega)]
      have hnev : ¬ Even m := Nat.not_even_iff_odd.2 hodd_m
      simp [hnev]
    have hT_step2 := cycleGraph_sum_triangle_colorPartitionCount_rec (n := m + 2) (by omega) 3
    have hT_step1 := cycleGraph_sum_triangle_colorPartitionCount_rec (n := m + 1) (by omega) 3
    rw [show m + 2 - 3 = m - 1 by omega, show m + 2 - 4 = m - 2 by omega,
      Odd.neg_one_pow ⟨r + 5, by dsimp only [m]; omega⟩] at hT_step2
    rw [show m + 1 - 3 = m - 2 by omega, show m + 1 - 4 = m - 3 by omega,
      Even.neg_one_pow ⟨r + 5, by dsimp only [m]; omega⟩] at hT_step1
    simp only [show (3 : ℕ) - 1 = 2 by rfl, true_or, ↓reduceIte,
      colorPartitionCount_sum_triangle_lt _ (by decide : 2 < 3), Nat.cast_zero, add_zero]
      at hT_step2 hT_step1
    have hdiff_m : cycleReduceDiff m m 3 = ((cycleGraph m).colorPartitionCount 3 : ℤ) -
        ((cycleGraph (m - 3) ⊕g cycleGraph 3).colorPartitionCount 3 : ℤ) := by
      rw [cycleReduceDiff_def, hs_card m (by omega), hc_card m]; norm_num
    have hdiff_m2 : cycleReduceDiff (m + 2) (m + 2) 3 =
        ((cycleGraph (m + 2)).colorPartitionCount 3 : ℤ) -
          ((cycleGraph (m - 1) ⊕g cycleGraph 3).colorPartitionCount 3 : ℤ) := by
      rw [cycleReduceDiff_def, hs_card (m + 2) (by omega), hc_card (m + 2),
        show m + 2 - 3 = m - 1 by omega]; norm_num
    change 0 < cycleReduceDiff (m + 2) (m + 2) 3
    rw [hdiff_m2, hC_step2, hC_step1, hC2_1, hC2_0]
    push_cast at hT_step2 hT_step1 ⊢; linarith

private lemma cycleGraph_eq_tailTriangleGraph_add_sub_two {n k : ℕ} (hn : 5 ≤ n) :
    (cycleGraph n).colorPartitionCount k =
      (tailTriangleGraph n).colorPartitionCount k +
        (cycleGraph (n - 2)).colorPartitionCount k := by
  have h1 := colorPartitionCount_cycleGraph_add_pred (m := n - 1) (by omega) k
  have h2 := colorPartitionCount_cycleGraph_add_pred (m := n - 2) (by omega) k
  have h3 := colorPartitionCount_pathGraph_eq_tailTriangleGraph_add (n := n) (by omega) k
  rw [show n - 1 + 1 = n by omega] at h1; rw [show n - 2 + 1 = n - 1 by omega] at h2; omega

private lemma cycleReduceDiff_ge_pred_formula {n k k' : ℕ} (hn : 6 ≤ n) (hk : n - 1 ≤ k) :
    cycleReduceDiff n k k' =
      ((cycleGraph n).colorPartitionCount k : ℤ) *
        (((cycleGraph (n - 2)).colorPartitionCount k' : ℤ) +
          (-1 : ℤ) ^ n * (if k' = 3 then 2 else if k' = 4 then 1 else 0)) := by
  have hCk : (cycleGraph n).colorPartitionCount k =
      (tailTriangleGraph n).colorPartitionCount k := by
    rw [cycleGraph_eq_tailTriangleGraph_add_sub_two (by omega),
      (cycleGraph (n - 2)).colorPartitionCount_eq_zero_of_lt (by rw [Nat.card_fin]; omega)]
    omega
  have hTk := cycleGraph_sum_triangle_eq_tailTriangleGraph hn k
  have hk34 : k ≠ 3 ∧ k ≠ 4 := by omega
  simp only [hk34.1, hk34.2, ↓reduceIte, mul_zero, sub_zero] at hTk
  have hTk_nat : (cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount k =
      (cycleGraph n).colorPartitionCount k := by rw [← hCk] at hTk; exact_mod_cast hTk
  have hCk' := cycleGraph_eq_tailTriangleGraph_add_sub_two (n := n) (k := k') (by omega)
  have hTk' := cycleGraph_sum_triangle_eq_tailTriangleGraph hn k'
  rw [cycleReduceDiff_def, hTk_nat]; zify at hCk'; rw [hCk', hTk']; ring

private lemma cycleReduceDiff_ge_pred_nonneg {n k k' : ℕ} (hn : 9 ≤ n) (hk : n - 1 ≤ k) :
    0 ≤ cycleReduceDiff n k k' := by
  rw [cycleReduceDiff_ge_pred_formula (by omega) hk]
  refine mul_nonneg (Int.natCast_nonneg _) ?_
  have hpow := (neg_one_pow_bounds n).1
  by_cases hk3 : k' = 3
  · subst hk3
    have h3 : (2 : ℤ) ≤ (cycleGraph (n - 2)).colorPartitionCount 3 := by
      exact_mod_cast colorPartitionCount_cycleGraph_three_ge_two (by omega : 4 ≤ n - 2)
    simp only [↓reduceIte]; linarith
  · by_cases hk4 : k' = 4
    · subst hk4
      have h4 : (1 : ℤ) ≤ (cycleGraph (n - 2)).colorPartitionCount 4 := by
        exact_mod_cast colorPartitionCount_cycleGraph_pos (by omega : 3 ≤ n - 2)
          (by decide : 3 ≤ 4) (by omega : 4 ≤ n - 2)
      simp only [hk3, ↓reduceIte, mul_one]; linarith
    · simp [hk3, hk4]

private lemma cycleGraph_seven_le_ge_twentyOne {m j : ℕ} (hm : 7 ≤ m)
    (hj : j ∈ ({3, 4, 5} : Finset ℕ)) :
    21 ≤ (cycleGraph m).colorPartitionCount j := by
  induction m, hm using Nat.le_induction generalizing j with
  | base =>
    rw [colorPartitionCount_cycleGraph_eq_fun (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> decide
  | succ r hr ih =>
    have hj3 : 3 ≤ j := by simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega
    have hsucc := cycleGraph_colorPartitionCount_succ (n := r + 1) (k := j) (by omega) hj3
    rw [Nat.add_sub_cancel] at hsucc
    have hih := ih hj
    obtain ⟨d, rfl⟩ : ∃ d, j = d + 3 := ⟨j - 3, by omega⟩
    simp only [show d + 3 - 1 = d + 2 by omega] at hsucc; rw [hsucc]; nlinarith

private lemma cycleReduceDiff_pred_ge_seven {n k' : ℕ} (hn : 10 ≤ n)
    (hk' : k' ∈ ({3, 4, 5} : Finset ℕ)) :
    7 * ((cycleGraph (n - 1)).colorPartitionCount (n - 2) : ℤ) ≤
      cycleReduceDiff (n - 1) (n - 2) k' := by
  rw [cycleReduceDiff_ge_pred_formula (n := n - 1) (k := n - 2) (k' := k')
    (by omega) (by omega), mul_comm 7]
  refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
  have h21 : (21 : ℤ) ≤ (cycleGraph (n - 1 - 2)).colorPartitionCount k' := by
    exact_mod_cast cycleGraph_seven_le_ge_twentyOne (by omega : 7 ≤ n - 1 - 2) hk'
  have hpow := (neg_one_pow_bounds (n - 1)).1; split_ifs <;> linarith

private lemma cycleReduceDiff_rec {n k k' : ℕ} (hn : 10 ≤ n) (hk' : 3 ≤ k') (hkk' : k' < k) :
    cycleReduceDiff n k k' =
      ((k : ℤ) - 1) * ((k' : ℤ) - 1) * cycleReduceDiff (n - 1) k k' +
        ((k' : ℤ) - 1) * cycleReduceDiff (n - 1) (k - 1) k' +
        ((k : ℤ) - 1) * cycleReduceDiff (n - 1) k (k' - 1) +
        cycleReduceDiff (n - 1) (k - 1) (k' - 1) +
        ((-1 : ℤ) ^ n * (if k' = 3 ∨ k' = 4 then 6 else if k' = 5 then 1 else 0) *
            ((cycleGraph n).colorPartitionCount k : ℤ) -
          (-1 : ℤ) ^ n * (if k = 3 ∨ k = 4 then 6 else if k = 5 then 1 else 0) *
            ((cycleGraph n).colorPartitionCount k' : ℤ)) := by
  have hCk := cycleGraph_colorPartitionCount_succ (n := n) (k := k) (by omega) (by omega)
  have hCk' := cycleGraph_colorPartitionCount_succ (n := n) (k := k') (by omega) hk'
  have hTk := cycleGraph_sum_triangle_colorPartitionCount_rec (n := n) (by omega) k
  have hTk' := cycleGraph_sum_triangle_colorPartitionCount_rec (n := n) (by omega) k'
  rw [cycleReduceDiff_def, cycleReduceDiff_def, cycleReduceDiff_def, cycleReduceDiff_def,
    cycleReduceDiff_def, show n - 1 - 3 = n - 4 by omega, hTk, hTk']
  zify [show 1 ≤ k by omega, show 1 ≤ k' by omega] at hCk hCk'; rw [hCk, hCk']; ring

private lemma cycleReduceDiff_g_ge_neg_six {n k k' : ℕ} (hn : 9 ≤ n)
    (hk' : k' ∈ ({3, 4, 5} : Finset ℕ)) (hkk' : k' < k) :
    -6 * ((cycleGraph n).colorPartitionCount k : ℤ) ≤
      (-1 : ℤ) ^ n * (if k' = 3 ∨ k' = 4 then 6 else if k' = 5 then 1 else 0) *
          ((cycleGraph n).colorPartitionCount k : ℤ) -
        (-1 : ℤ) ^ n * (if k = 3 ∨ k = 4 then 6 else if k = 5 then 1 else 0) *
          ((cycleGraph n).colorPartitionCount k' : ℤ) := by
  have ⟨hpow_ge, hpow_le⟩ := neg_one_pow_bounds n
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
  rcases le_or_gt 6 k with hk6 | hk6
  · have hdk : ¬ (k = 3 ∨ k = 4) ∧ k ≠ 5 := by omega
    simp only [hdk.1, hdk.2, ↓reduceIte, mul_zero, zero_mul, sub_zero]
    split_ifs <;> nlinarith [Int.natCast_nonneg ((cycleGraph n).colorPartitionCount k)]
  · have hlt34 : (cycleGraph n).colorPartitionCount 3 <
        (cycleGraph n).colorPartitionCount 4 :=
      cycleGraph_colorPartitionCount_lt_succ_of_le (n := n) (k := 4) hn (by decide)
    have hlt45 : (cycleGraph n).colorPartitionCount 4 <
        (cycleGraph n).colorPartitionCount 5 :=
      cycleGraph_colorPartitionCount_lt_succ_of_le (n := n) (k := 5) hn (by decide)
    rcases show k = 4 ∨ k = 5 by omega with rfl | rfl
    · obtain rfl : k' = 3 := by omega
      simp only [true_or, or_true, ↓reduceIte]; nlinarith
    · have hle_k' : (cycleGraph n).colorPartitionCount k' ≤
          (cycleGraph n).colorPartitionCount 5 := by rcases hk' with rfl | rfl | rfl <;> omega
      simp only [show ¬ (5 = 3 ∨ 5 = 4) by decide, ↓reduceIte]
      split_ifs <;> nlinarith [Int.natCast_nonneg ((cycleGraph n).colorPartitionCount 5)]

private lemma cycleReduceDiff_mid_step_four_five {m k k' : ℕ} (hm : 9 ≤ m)
    (hk' : 4 ≤ k') (hk'5 : k' ≤ 5) (hkk' : k' < k) (hk : k ≤ m - 1)
    (hprev : ∀ {a b : ℕ}, b < a → a ≤ m - 1 →
      (b ∈ ({3, 4, 5} : Finset ℕ) →
        7 * ((cycleGraph m).colorPartitionCount a : ℤ) ≤ cycleReduceDiff m a b) ∧
      0 ≤ cycleReduceDiff m a b) :
    7 * ((cycleGraph (m + 1)).colorPartitionCount k : ℤ) ≤ cycleReduceDiff (m + 1) k k' := by
  have hrec := cycleReduceDiff_rec (n := m + 1) (k := k) (k' := k') (by omega) (by omega) hkk'
  have hC := cycleGraph_colorPartitionCount_succ (n := m + 1) (k := k) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hrec hC
  have hk345 : k' ∈ ({3, 4, 5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hk1_mem : k' - 1 ∈ ({3, 4, 5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hg6 := cycleReduceDiff_g_ge_neg_six (n := m + 1) (by omega) hk345 hkk'
  have hf00 := (hprev hkk' hk).1 hk345
  have hf01 := (hprev (by omega : k' - 1 < k) hk).1 hk1_mem
  have hf11 := (hprev (by omega : k' - 1 < k - 1) (by omega)).1 hk1_mem
  have hk1_nn : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
  have hk'1_nn : (0 : ℤ) ≤ (k' : ℤ) - 1 := by omega
  rcases lt_or_ge (k' + 1) k with hk_ge2 | hk_eq1
  · have hf10 := (hprev (by omega : k' < k - 1) (by omega)).1 hk345
    have hm1 := mul_le_mul_of_nonneg_left hf00 (mul_nonneg hk1_nn hk'1_nn)
    have hm2 := mul_le_mul_of_nonneg_left hf10 hk'1_nn
    have hm3 := mul_le_mul_of_nonneg_left hf01 hk1_nn
    zify [show 1 ≤ k by omega] at hC
    have hk'4_z : (4 : ℤ) ≤ k' := by exact_mod_cast hk'
    rw [hrec]; nlinarith [Int.natCast_nonneg ((cycleGraph (m + 1)).colorPartitionCount k)]
  · obtain rfl : k = k' + 1 := by omega
    have hf10 : cycleReduceDiff m k' k' = 0 := cycleReduceDiff_self m k'
    have h3pred := three_mul_cycleGraph_pred_lt (n := m + 1) (k := k' + 1) (by omega) (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at h3pred
    rw [Nat.add_sub_cancel] at hrec hf11 hC; zify at h3pred hC
    have hm1 := mul_le_mul_of_nonneg_left hf00 (mul_nonneg (by omega : (0 : ℤ) ≤ k') hk'1_nn)
    have hm3 := mul_le_mul_of_nonneg_left hf01 (by omega : (0 : ℤ) ≤ k')
    rw [hf10, mul_zero, add_zero] at hrec
    have hrec' : cycleReduceDiff (m + 1) (k' + 1) k' =
        (k' : ℤ) * ((k' : ℤ) - 1) * cycleReduceDiff m (k' + 1) k' +
          (k' : ℤ) * cycleReduceDiff m (k' + 1) (k' - 1) + cycleReduceDiff m k' (k' - 1) +
          ((-1 : ℤ) ^ (m + 1) * (if k' = 3 ∨ k' = 4 then 6 else if k' = 5 then 1 else 0) *
              ((cycleGraph (m + 1)).colorPartitionCount (k' + 1) : ℤ) -
            (-1 : ℤ) ^ (m + 1) *
              (if k' + 1 = 3 ∨ k' + 1 = 4 then 6 else if k' + 1 = 5 then 1 else 0) *
              ((cycleGraph (m + 1)).colorPartitionCount k' : ℤ)) := by
      rw [hrec]; push_cast; ring
    have hk'4_z : (4 : ℤ) ≤ k' := by exact_mod_cast hk'
    have hstep : (7 * (k' : ℤ) - 6) *
          ((cycleGraph (m + 1)).colorPartitionCount (k' + 1) : ℤ) -
        7 * ((k' : ℤ) - 1) * ((cycleGraph m).colorPartitionCount k' : ℤ) ≤
        cycleReduceDiff (m + 1) (k' + 1) k' := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3pred.le hk'1_nn,
      Int.natCast_nonneg ((cycleGraph (m + 1)).colorPartitionCount (k' + 1))]

private lemma cycleReduceDiff_mid_step_three {m k : ℕ} (hm : 9 ≤ m)
    (hk3 : 3 < k) (hk : k ≤ m - 1)
    (hprev : ∀ {a b : ℕ}, b < a → a ≤ m - 1 →
      (b ∈ ({3, 4, 5} : Finset ℕ) →
        7 * ((cycleGraph m).colorPartitionCount a : ℤ) ≤ cycleReduceDiff m a b) ∧
      0 ≤ cycleReduceDiff m a b) :
    7 * ((cycleGraph (m + 1)).colorPartitionCount k : ℤ) ≤ cycleReduceDiff (m + 1) k 3 := by
  have hrec := cycleReduceDiff_rec (n := m + 1) (k := k) (k' := 3) (by omega) (le_refl 3) hk3
  have hC := cycleGraph_colorPartitionCount_succ (n := m + 1) (k := k) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hrec hC
  have h3mem : (3 : ℕ) ∈ ({3, 4, 5} : Finset ℕ) := by decide
  have hf00 := (hprev hk3 hk).1 h3mem
  have hf01 : 0 ≤ cycleReduceDiff m k 2 := (hprev (by omega) hk).2
  have hf11 : 0 ≤ cycleReduceDiff m (k - 1) 2 := (hprev (by omega) (by omega)).2
  rcases eq_or_lt_of_le (by omega : 4 ≤ k) with rfl | hk5
  · have hf10 : cycleReduceDiff m 3 3 = 0 := cycleReduceDiff_self m 3
    have hlt34 : (cycleGraph (m + 1)).colorPartitionCount 3 <
        (cycleGraph (m + 1)).colorPartitionCount 4 :=
      cycleGraph_colorPartitionCount_lt_succ_of_le (n := m + 1) (k := 4) (by omega) (by decide)
    have h8lt := eight_mul_cycleGraph_three_lt_four (n := m + 1) (by omega)
    have hC3 := cycleGraph_colorPartitionCount_succ (n := m + 1) (k := 3) (by omega) (le_refl 3)
    rw [Nat.add_sub_cancel, show (3 : ℕ) - 1 = 2 by rfl] at hC3
    have hC3_le : (cycleGraph m).colorPartitionCount 3 ≤
        (cycleGraph (m + 1)).colorPartitionCount 3 := by omega
    rw [hrec]
    simp only [show (4 : ℕ) - 1 = 3 by rfl, show (3 : ℕ) - 1 = 2 by rfl,
      true_or, or_true, ↓reduceIte] at hC hf01 hf11 ⊢
    rw [hf10]
    have ⟨hpow_ge, hpow_le⟩ := neg_one_pow_bounds (m + 1)
    zify at hC hlt34 h8lt hC3_le; push_cast
    have hg43 : -6 * (((cycleGraph (m + 1)).colorPartitionCount 4 : ℤ) -
          ((cycleGraph (m + 1)).colorPartitionCount 3 : ℤ)) ≤
        (-1 : ℤ) ^ (m + 1) * 6 * ((cycleGraph (m + 1)).colorPartitionCount 4 : ℤ) -
          (-1 : ℤ) ^ (m + 1) * 6 * ((cycleGraph (m + 1)).colorPartitionCount 3 : ℤ) := by
      nlinarith
    linarith
  · have hg6 := cycleReduceDiff_g_ge_neg_six (n := m + 1) (by omega) h3mem hk3
    have hf10 := (hprev (by omega : 3 < k - 1) (by omega)).1 h3mem
    have hk1_nn : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hm1 := mul_le_mul_of_nonneg_left hf00 (show (0 : ℤ) ≤ ((k : ℤ) - 1) * (3 - 1) by nlinarith)
    have hm3 := mul_le_mul_of_nonneg_left hf01 hk1_nn
    rw [hrec]; simp only [show (3 : ℕ) - 1 = 2 by rfl] at hrec ⊢
    zify [show 1 ≤ k by omega] at hC; push_cast at hm1 hm3 hg6 ⊢
    nlinarith [Int.natCast_nonneg ((cycleGraph (m + 1)).colorPartitionCount k)]

private lemma cycleReduceDiff_mid_bound {n k k' : ℕ} (hn : 9 ≤ n) (hk' : 3 ≤ k')
    (hkk' : k' < k) (hk : k ≤ n - 2) :
    if 6 ≤ k' then 0 ≤ cycleReduceDiff n k k'
    else 7 * ((cycleGraph n).colorPartitionCount k : ℤ) ≤ cycleReduceDiff n k k' := by
  induction n, hn using Nat.le_induction generalizing k k' with
  | base =>
    rw [cycleReduceDiff_def, colorPartitionCount_sum_triangle_eq_fun (by decide),
      colorPartitionCount_cycleGraph_eq_fun (by decide),
      colorPartitionCount_cycleGraph_eq_fun (by decide),
      colorPartitionCount_sum_triangle_eq_fun (by decide)]
    have hdec : ∀ j' j : Fin 8, 3 ≤ j'.val → j'.val < j.val →
        if 6 ≤ j'.val then
          0 ≤ (sumTriangleCountFun 9 j.val : ℤ) * (cycleCountFun 9 j'.val : ℤ) -
            (cycleCountFun 9 j.val : ℤ) * (sumTriangleCountFun 9 j'.val : ℤ)
        else
          7 * (cycleCountFun 9 j.val : ℤ) ≤
            (sumTriangleCountFun 9 j.val : ℤ) * (cycleCountFun 9 j'.val : ℤ) -
              (cycleCountFun 9 j.val : ℤ) * (sumTriangleCountFun 9 j'.val : ℤ) := by decide
    exact hdec ⟨k', by omega⟩ ⟨k, by omega⟩ hk' hkk'
  | succ m hm ih =>
    have hkm1 : k ≤ m - 1 := by omega
    have hprev : ∀ {a b : ℕ}, b < a → a ≤ m - 1 →
        (b ∈ ({3, 4, 5} : Finset ℕ) →
          7 * ((cycleGraph m).colorPartitionCount a : ℤ) ≤ cycleReduceDiff m a b) ∧
        0 ≤ cycleReduceDiff m a b := by
      intro a b hba ham
      rcases lt_or_ge b 3 with hb3 | hb3
      · refine ⟨fun hmem ↦ ?_, cycleReduceDiff_le_two m a (by omega)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
      · rcases eq_or_lt_of_le ham with rfl | ham2
        · refine ⟨fun hmem ↦ ?_,
            cycleReduceDiff_ge_pred_nonneg hm (le_refl (m - 1))⟩
          have hp := cycleReduceDiff_pred_ge_seven (n := m + 1) (by omega) hmem
          rwa [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega] at hp
        · have hih := ih hb3 hba (by omega)
          split_ifs at hih with hb6
          · refine ⟨fun hmem ↦ ?_, hih⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
          · exact ⟨fun _ ↦ hih,
              by linarith [Int.natCast_nonneg ((cycleGraph m).colorPartitionCount a)]⟩
    split_ifs with hk6
    · have hrec := cycleReduceDiff_rec (n := m + 1) (k := k) (k' := k') (by omega) hk' hkk'
      rw [Nat.add_sub_cancel] at hrec
      have h00 : 0 ≤ cycleReduceDiff m k k' := (hprev hkk' hkm1).2
      have h10 : 0 ≤ cycleReduceDiff m (k - 1) k' := by
        rcases eq_or_lt_of_le (by omega : k' ≤ k - 1) with heq | hlt
        · rw [← heq, cycleReduceDiff_self]
        · exact (hprev hlt (by omega)).2
      have h01 : 0 ≤ cycleReduceDiff m k (k' - 1) := (hprev (by omega) hkm1).2
      have h11 : 0 ≤ cycleReduceDiff m (k - 1) (k' - 1) := (hprev (by omega) (by omega)).2
      have hdk : ¬ (k = 3 ∨ k = 4) ∧ k ≠ 5 := by omega
      have hdk' : ¬ (k' = 3 ∨ k' = 4) ∧ k' ≠ 5 := by omega
      simp only [hdk.1, hdk.2, hdk'.1, hdk'.2, ↓reduceIte, mul_zero, zero_mul,
        sub_zero, add_zero] at hrec
      rw [hrec]
      have hk1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
      have hk'1 : (0 : ℤ) ≤ (k' : ℤ) - 1 := by omega
      exact add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg hk1 hk'1) h00) (mul_nonneg hk'1 h10)) (mul_nonneg hk1 h01)) h11
    · rcases le_or_gt 4 k' with hk'4 | hk'3
      · exact cycleReduceDiff_mid_step_four_five hm hk'4 (by omega) hkk' hkm1 hprev
      · obtain rfl : k' = 3 := by omega
        exact cycleReduceDiff_mid_step_three hm hkk' hkm1 hprev

/-- For every finite graph `G` and `6 ≤ n`, replacing a `cycleGraph n` summand with
`cycleGraph (n - 3) ⊕g cycleGraph 3` strictly increases `avgColorCount`:
`(G ⊕g cycleGraph n).avgColorCount < (G ⊕g (cycleGraph (n - 3) ⊕g cycleGraph 3)).avgColorCount`. -/
theorem avgColorCount_sum_cycleGraph_lt_sub_three_add_three {V : Type*} [Finite V]
    (G : SimpleGraph V) {n : ℕ} (hn : 6 ≤ n) :
    (G ⊕g cycleGraph n).avgColorCount <
      (G ⊕g (cycleGraph (n - 3) ⊕g cycleGraph 3)).avgColorCount := by
  refine avgColorCount_sum_lt_of_cross_mul G (fun k' k hkk' ↦ ?_) ?_
  · have hdiff : 0 ≤ cycleReduceDiff n k k' := by
      rcases lt_or_ge n 9 with hn9 | hn9
      · exact cycleReduceDiff_nonneg_of_small (by omega) hkk'
      · rcases le_or_gt k' 2 with hk'2 | hk'3
        · exact cycleReduceDiff_le_two n k hk'2
        · rcases lt_or_ge n k with hnk | hkn
          · rw [cycleReduceDiff_gt (by omega) hnk]
          · rcases le_or_gt (n - 1) k with hkn1 | hkn2
            · exact cycleReduceDiff_ge_pred_nonneg hn9 hkn1
            · have hmid := cycleReduceDiff_mid_bound hn9 hk'3 hkk' (by omega)
              split_ifs at hmid
              · exact hmid
              · linarith [Int.natCast_nonneg ((cycleGraph n).colorPartitionCount k)]
    rw [cycleReduceDiff_def] at hdiff
    exact_mod_cast sub_nonneg.1 hdiff
  · rcases Nat.even_or_odd n with hev | hodd
    · refine ⟨2, n, by omega, ?_⟩
      have hpos := cycleReduceDiff_even_self_two hn hev
      rw [cycleReduceDiff_def] at hpos
      have hlt : (0 : ℤ) <
          ((cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount n : ℤ) *
            (cycleGraph n).colorPartitionCount 2 -
          ((cycleGraph n).colorPartitionCount n : ℤ) *
            (cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount 2 := by rw [hpos]; decide
      exact_mod_cast sub_pos.1 hlt
    · rcases lt_or_ge n 9 with hn9 | hn9
      · obtain ⟨r, hr⟩ := hodd; obtain rfl : n = 7 := by omega
        refine ⟨3, 7, by decide, ?_⟩
        rw [colorPartitionCount_sum_triangle_eq_fun (by decide),
          colorPartitionCount_cycleGraph_eq_fun (by decide),
          colorPartitionCount_cycleGraph_eq_fun (by decide),
          colorPartitionCount_sum_triangle_eq_fun (by decide)]; decide
      · refine ⟨3, n, by omega, ?_⟩
        have hpos := cycleReduceDiff_odd_self_three hn9 hodd
        rw [cycleReduceDiff_def] at hpos
        exact_mod_cast sub_pos.1 hpos

end CycleReduction

section Witness

/-- Concrete non-vacuity witness for `cycleReduceDiff` and cycle-splitting dominance on `C_6`
and `K_1 ⊕g C_9`. -/
theorem cycleReduction_witness :
    Nontrivial (Fin 6) ∧ Nontrivial (Fin 9) ∧
      cycleReduceDiff 9 9 3 = 19 ∧
      ((⊥ : SimpleGraph Empty) ⊕g cycleGraph 6).avgColorCount <
        ((⊥ : SimpleGraph Empty) ⊕g (cycleGraph 3 ⊕g cycleGraph 3)).avgColorCount ∧
      ((⊤ : SimpleGraph (Fin 1)) ⊕g cycleGraph 9).avgColorCount <
        ((⊤ : SimpleGraph (Fin 1)) ⊕g (cycleGraph 6 ⊕g cycleGraph 3)).avgColorCount := by
  have hd : cycleReduceDiff 9 9 3 = 19 := by
    rw [cycleReduceDiff_def, colorPartitionCount_sum_triangle_eq_fun (by decide),
      colorPartitionCount_cycleGraph_eq_fun (by decide),
      colorPartitionCount_cycleGraph_eq_fun (by decide),
      colorPartitionCount_sum_triangle_eq_fun (by decide)]
    decide
  exact ⟨inferInstance, inferInstance, hd,
    avgColorCount_sum_cycleGraph_lt_sub_three_add_three (⊥ : SimpleGraph Empty) (le_refl 6),
    avgColorCount_sum_cycleGraph_lt_sub_three_add_three (⊤ : SimpleGraph (Fin 1)) (by decide)⟩

end Witness

end Papers.arxiv_2105_01120
