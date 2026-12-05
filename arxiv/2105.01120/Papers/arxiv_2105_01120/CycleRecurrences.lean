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

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.TailTriangle
public import Papers.arxiv_2105_01120.Basic

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Cycle Recurrences, Tail-Triangle Reductions, and Cycle Monotonicity (`arXiv:2105.01120v1`)

Cycle color-partition recurrences, disjoint-triangle recurrences, tail-triangle (`Q_n`) comparisons,
and small-color monotonicity inequalities for cycles from Alain Hertz, Hadrien Mélot, Sébastien
Bonte, Gauvain Devillez, and Pierre Hauweele, *Upper bounds on the average number of colors in the
non-equivalent colorings of a graph* (`arXiv:2105.01120v1`).

## Main declarations

- **Base cycle partition counts and positivity**:
  `colorPartitionCount_cycleGraph_one`, `colorPartitionCount_cycleGraph_two`,
  `colorPartitionCount_cycleGraph_four`, `colorPartitionCount_cycleGraph_three_ge_two`,
  `colorPartitionCount_cycleGraph_three_ge_five`, `colorPartitionCount_cycleGraph_pos`.
- **Cycle recurrence**: `cycleGraph_colorPartitionCount_succ`.
- **Cycle-plus-triangle recurrence**: `cycleGraph_sum_triangle_colorPartitionCount_rec`
  (proved for all `k : ℕ`, generalizing `k ≤ n`).
- **Tail-triangle (`Q_n`) evaluations and comparison**:
  `colorPartitionCount_tailTriangleGraph_six`, `colorPartitionCount_tailTriangleGraph_six_values`,
  `cycleGraph_sum_triangle_eq_tailTriangleGraph` (proved for all `k : ℕ`, generalizing `k ≤ n`).
- **Cycle monotonicity inequalities (`9 ≤ n`)**:
  `cycleGraph_colorPartitionCount_lt_succ_of_le`, `three_mul_cycleGraph_pred_lt`,
  `eight_mul_cycleGraph_three_lt_four`, and `cycleRecurrences_witness`.

## Source correspondence

Corresponds to `avcolUB.tex` (`arXiv:2105.01120v1`):

- Section 3, Lemma 3.6 (``, lines 368–394):
  `cycleGraph_colorPartitionCount_succ`.
- Section 3, Lemma 3.7 (``, lines 396–428):
  `cycleGraph_sum_triangle_colorPartitionCount_rec`.
- Section 3, Lemma 3.8 (``, lines 430–464):
  `colorPartitionCount_tailTriangleGraph_six`, `colorPartitionCount_tailTriangleGraph_six_values`,
  `cycleGraph_sum_triangle_eq_tailTriangleGraph`.
- Section 3, Lemma 3.9 (``, lines 468–500):
  `cycleGraph_colorPartitionCount_lt_succ_of_le`, `three_mul_cycleGraph_pred_lt`,
  `eight_mul_cycleGraph_three_lt_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01120

open SimpleGraph
open scoped Nat

section Recurrences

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

/-- No cycle of order `3 ≤ n` is `1`-colorable: `S(C_n, 1) = 0`. -/
theorem colorPartitionCount_cycleGraph_one {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).colorPartitionCount 1 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsub : pathGraph (m + 3) ≤ cycleGraph (m + 3) := by
    rw [← SimpleGraph.deleteEdges_cycleGraph_zero_last m]
    exact deleteEdges_le _
  have hle := SimpleGraph.colorPartitionCount_le_of_le hsub 1
  rw [SimpleGraph.colorPartitionCount_pathGraph (by omega) 1] at hle
  simp only [one_ne_zero, ↓reduceIte, show m + 3 - 1 = m + 2 by omega, Nat.sub_self,
    Nat.stirlingSecond_succ_zero] at hle
  omega

/-- For `3 ≤ n`, `S(C_n, 2)` is `1` when `n` is even and `0` when `n` is odd. -/
theorem colorPartitionCount_cycleGraph_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).colorPartitionCount 2 = if Even n then 1 else 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [cycleGraph_three_eq_top, SimpleGraph.colorPartitionCount_top, Nat.card_fin]
    decide
  | succ m hm ih =>
    have hadd := colorPartitionCount_cycleGraph_add_pred hm 2
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
    rw [SimpleGraph.colorPartitionCount_pathGraph (by omega) 2] at hadd
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show r + 3 + 1 - 1 = r + 2 + 1 by omega,
      show (2 : ℕ) - 1 = 1 by rfl, Nat.stirlingSecond_one_right] at hadd
    rw [ih] at hadd
    rcases Nat.even_or_odd (r + 3) with hev | hodd
    · have hnev : ¬ Even (r + 3 + 1) := by simpa [Nat.even_add_one] using hev
      simp only [hev, ↓reduceIte, hnev] at hadd ⊢
      omega
    · have hnev : ¬ Even (r + 3) := Nat.not_even_iff_odd.2 hodd
      have hev1 : Even (r + 3 + 1) := by simpa [Nat.even_add_one] using hnev
      simp only [hnev, ↓reduceIte, hev1] at hadd ⊢
      omega

/-- Exact `k`-color partition counts of `cycleGraph 4`:
`S(C_4, 2) = 1`, `S(C_4, 3) = 2`, `S(C_4, 4) = 1`, and `0` otherwise. -/
theorem colorPartitionCount_cycleGraph_four (k : ℕ) :
    (cycleGraph 4).colorPartitionCount k =
      if k = 2 then 1 else if k = 3 then 2 else if k = 4 then 1 else 0 := by
  rcases lt_or_ge 4 k with hk | hk
  · have hlt : Nat.card (Fin 4) < k := by rw [Nat.card_fin]; exact hk
    rw [(cycleGraph 4).colorPartitionCount_eq_zero_of_lt hlt]
    split_ifs <;> omega
  · rw [SimpleGraph.colorPartitionCount_cycleGraph_of_four_le (le_refl 4) k,
      SimpleGraph.colorPartitionCount_pathGraph (by decide) k,
      show (4 : ℕ) - 1 = 3 by rfl, cycleGraph_three_eq_top,
      SimpleGraph.colorPartitionCount_top, Nat.card_fin]
    rcases k with _ | _ | _ | _ | _ | k <;> first | decide | omega

private lemma colorPartitionCount_pathGraph_step {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (pathGraph (m + 1)).colorPartitionCount k =
      (k - 1) * (pathGraph m).colorPartitionCount k +
        (pathGraph m).colorPartitionCount (k - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [SimpleGraph.colorPartitionCount_pathGraph (by omega) 1,
      SimpleGraph.colorPartitionCount_pathGraph (by omega) 1,
      SimpleGraph.colorPartitionCount_pathGraph (by omega) 0]
    simp [Nat.stirlingSecond_succ_zero]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [SimpleGraph.colorPartitionCount_pathGraph (by omega) (j + 2),
      SimpleGraph.colorPartitionCount_pathGraph (by omega) (j + 2),
      SimpleGraph.colorPartitionCount_pathGraph (by omega) (j + 2 - 1)]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show j + 2 - 1 = j + 1 by omega, one_ne_zero, Nat.add_sub_cancel,
      show r + 1 + 1 - 1 = r + 1 by omega, show r + 1 - 1 = r by omega]
    rw [Nat.stirlingSecond_succ_succ, add_comm]

/-- Cycle recurrence for `4 ≤ n` and `3 ≤ k`:
`S(C_n, k) = (k - 1) * S(C_{n-1}, k) + S(C_{n-1}, k - 1)`. -/
theorem cycleGraph_colorPartitionCount_succ {n k : ℕ} (hn : 4 ≤ n) (hk : 3 ≤ k) :
    (cycleGraph n).colorPartitionCount k =
      (k - 1) * (cycleGraph (n - 1)).colorPartitionCount k +
        (cycleGraph (n - 1)).colorPartitionCount (k - 1) := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    rw [colorPartitionCount_cycleGraph_four k, show (4 : ℕ) - 1 = 3 by rfl,
      cycleGraph_three_eq_top, SimpleGraph.colorPartitionCount_top,
      SimpleGraph.colorPartitionCount_top, Nat.card_fin]
    rcases eq_or_ne k 3 with rfl | hk3
    · decide
    · rcases eq_or_ne k 4 with rfl | hk4
      · decide
      · split_ifs <;> omega
  | succ m hm ih =>
    rw [Nat.add_sub_cancel]
    have hC1 := colorPartitionCount_cycleGraph_add_pred (by omega : 3 ≤ m) k
    have hC2 := colorPartitionCount_cycleGraph_add_pred (m := m - 1) (by omega) k
    have hC3 := colorPartitionCount_cycleGraph_add_pred (m := m - 1) (by omega) (k - 1)
    rw [show m - 1 + 1 = m by omega] at hC2 hC3
    have hP := colorPartitionCount_pathGraph_step (m := m) (k := k) (by omega) (by omega)
    have hih := ih hk
    have hlin : (cycleGraph (m + 1)).colorPartitionCount k + (cycleGraph m).colorPartitionCount k =
        ((k - 1) * (cycleGraph m).colorPartitionCount k +
          (cycleGraph m).colorPartitionCount (k - 1)) +
          (cycleGraph m).colorPartitionCount k := by
      calc
        (cycleGraph (m + 1)).colorPartitionCount k + (cycleGraph m).colorPartitionCount k
            = (pathGraph (m + 1)).colorPartitionCount k := hC1
        _ = (k - 1) * (pathGraph m).colorPartitionCount k +
              (pathGraph m).colorPartitionCount (k - 1) := hP
        _ = (k - 1) * ((cycleGraph m).colorPartitionCount k +
              (cycleGraph (m - 1)).colorPartitionCount k) +
              ((cycleGraph m).colorPartitionCount (k - 1) +
                (cycleGraph (m - 1)).colorPartitionCount (k - 1)) := by rw [← hC2, ← hC3]
        _ = ((k - 1) * (cycleGraph m).colorPartitionCount k +
              (cycleGraph m).colorPartitionCount (k - 1)) +
              ((k - 1) * (cycleGraph (m - 1)).colorPartitionCount k +
                (cycleGraph (m - 1)).colorPartitionCount (k - 1)) := by ring
        _ = ((k - 1) * (cycleGraph m).colorPartitionCount k +
              (cycleGraph m).colorPartitionCount (k - 1)) +
              (cycleGraph m).colorPartitionCount k := by rw [← hih]
    omega

/-- For `4 ≤ n`, `2 ≤ S(C_n, 3)`. -/
theorem colorPartitionCount_cycleGraph_three_ge_two {n : ℕ} (hn : 4 ≤ n) :
    2 ≤ (cycleGraph n).colorPartitionCount 3 := by
  induction n, hn using Nat.le_induction with
  | base => rw [colorPartitionCount_cycleGraph_four]; decide
  | succ m hm ih =>
    have h := cycleGraph_colorPartitionCount_succ (n := m + 1) (k := 3) (by omega) (le_refl 3)
    rw [Nat.add_sub_cancel] at h
    omega

/-- For `5 ≤ n`, `5 ≤ S(C_n, 3)`. -/
theorem colorPartitionCount_cycleGraph_three_ge_five {n : ℕ} (hn : 5 ≤ n) :
    5 ≤ (cycleGraph n).colorPartitionCount 3 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [cycleGraph_colorPartitionCount_succ (by decide) (le_refl 3),
      show (5 : ℕ) - 1 = 4 by rfl, colorPartitionCount_cycleGraph_four,
      colorPartitionCount_cycleGraph_four]
    decide
  | succ m hm ih =>
    have h := cycleGraph_colorPartitionCount_succ (n := m + 1) (k := 3) (by omega) (le_refl 3)
    rw [Nat.add_sub_cancel] at h
    omega

/-- Every cycle of order `3 ≤ n` has `0 < S(C_n, k)` for `3 ≤ k ≤ n`. -/
theorem colorPartitionCount_cycleGraph_pos {n k : ℕ} (hn : 3 ≤ n) (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    0 < (cycleGraph n).colorPartitionCount k := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    obtain rfl : k = 3 := by omega
    rw [cycleGraph_three_eq_top, SimpleGraph.colorPartitionCount_top, Nat.card_fin]
    decide
  | succ m hm ih =>
    rw [cycleGraph_colorPartitionCount_succ (by omega) hk3, Nat.add_sub_cancel]
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · have hpos := ih (k := m) (by omega) (le_refl m)
      rw [Nat.add_sub_cancel]
      omega
    · have hpos := ih (k := k) hk3 (Nat.lt_succ_iff.1 hlt)
      have hk1 : 2 ≤ k - 1 := by omega
      nlinarith

private lemma colorPartitionCount_sum_triangle_lt {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : k < 3) :
    (G ⊕g cycleGraph 3).colorPartitionCount k = 0 := by
  rw [cycleGraph_three_eq_top, colorPartitionCount_sum_top_eq_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  simp [Nat.choose_eq_zero_of_lt (by omega : k - i < 3 - i)]

private lemma colorPartitionCount_sum_triangle_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) :
    (G ⊕g cycleGraph 3).colorPartitionCount k =
      k * (k - 1) * (k - 2) * G.colorPartitionCount k +
        3 * (k - 1) * (k - 2) * G.colorPartitionCount (k - 1) +
        3 * (k - 2) * G.colorPartitionCount (k - 2) +
        G.colorPartitionCount (k - 3) := by
  rw [cycleGraph_three_eq_top, colorPartitionCount_sum_top_eq_sum, min_eq_left hk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : Nat.choose k 3 * Nat.choose 3 0 * 3! = k * (k - 1) * (k - 2) := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose k 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at hd
    simp only [Nat.choose_zero_right, mul_one]
    rw [mul_comm _ 3!, ← hd]
    ring
  have h1 : Nat.choose (k - 1) 2 * Nat.choose 3 1 * 2! = 3 * (k - 1) * (k - 2) := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose (k - 1) 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one] at hd
    have hc : Nat.choose 3 1 = 3 := by decide
    rw [hc]
    calc
      Nat.choose (k - 1) 2 * 3 * 2! = 3 * (2! * Nat.choose (k - 1) 2) := by ring
      _ = 3 * ((k - 1 - 1) * (k - 1)) := by rw [← hd]
      _ = 3 * (k - 1) * (k - 2) := by rw [show k - 1 - 1 = k - 2 by omega]; ring
  have h2 : Nat.choose (k - 2) 1 * Nat.choose 3 2 * 1! = 3 * (k - 2) := by
    have hc : Nat.choose 3 2 = 3 := by decide
    rw [Nat.choose_one_right, hc, Nat.factorial_one, mul_one, mul_comm]
  have h3 : Nat.choose (k - 3) 0 * Nat.choose 3 3 * 0! = 1 := by simp
  rw [Nat.sub_zero, show (3 - 0 : ℕ) = 3 by rfl, show (3 - 1 : ℕ) = 2 by rfl,
    show (3 - 2 : ℕ) = 1 by rfl, show (3 - 3 : ℕ) = 0 by rfl, h0, h1, h2, h3, one_mul]

private lemma int_cycleGraph_two_sub {m : ℕ} (hm : 3 ≤ m) :
    ((cycleGraph (m + 1)).colorPartitionCount 2 : ℤ) -
      ((cycleGraph m).colorPartitionCount 2 : ℤ) = -(-1 : ℤ) ^ m := by
  rw [colorPartitionCount_cycleGraph_two (by omega), colorPartitionCount_cycleGraph_two hm]
  rcases Nat.even_or_odd m with hm_ev | hm_odd
  · have hm1 : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm_ev
    simp [hm_ev, hm1, hm_ev.neg_one_pow]
  · have hm_nev : ¬ Even m := Nat.not_even_iff_odd.2 hm_odd
    have hm1 : Even (m + 1) := by simpa [Nat.even_add_one] using hm_nev
    simp [hm_nev, hm1, hm_odd.neg_one_pow]

/-- Signed recurrence for `S(C_{n-3} ⊕g C_3, k)` when `7 ≤ n` and for all `k : ℕ`
(generalizing `k ≤ n` since all terms vanish for `k > n`):
`S(C_{n-3} ⊕g C_3, k) = (k - 1) * S(C_{n-4} ⊕g C_3, k) + S(C_{n-4} ⊕g C_3, k - 1) - (-1)^n δ_k`,
where `δ_3 = δ_4 = 6`, `δ_5 = 1`, and `δ_k = 0` otherwise. -/
theorem cycleGraph_sum_triangle_colorPartitionCount_rec {n : ℕ} (hn : 7 ≤ n) (k : ℕ) :
    ((cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount k : ℤ) =
      ((k : ℤ) - 1) * ((cycleGraph (n - 4) ⊕g cycleGraph 3).colorPartitionCount k : ℤ) +
        ((cycleGraph (n - 4) ⊕g cycleGraph 3).colorPartitionCount (k - 1) : ℤ) -
        (-1 : ℤ) ^ n * (if k = 3 ∨ k = 4 then 6 else if k = 5 then 1 else 0) := by
  have hne4 : Nonempty (Fin (n - 4)) := ⟨⟨0, by omega⟩⟩
  have hne3 : Nonempty (Fin (n - 3)) := ⟨⟨0, by omega⟩⟩
  have hne_sum4 : Nonempty (Fin (n - 4) ⊕ Fin 3) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hne_sum3 : Nonempty (Fin (n - 3) ⊕ Fin 3) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hpow : (-1 : ℤ) ^ (n - 4) = (-1 : ℤ) ^ n := by
    conv_rhs => rw [show n = (n - 4) + 4 by omega, pow_add]; norm_num
  have h2diff : ((cycleGraph (n - 3)).colorPartitionCount 2 : ℤ) -
      ((cycleGraph (n - 4)).colorPartitionCount 2 : ℤ) = -(-1 : ℤ) ^ n := by
    rw [show n - 3 = (n - 4) + 1 by omega, int_cycleGraph_two_sub (by omega), hpow]
  have hrec : ∀ j, 3 ≤ j → (cycleGraph (n - 3)).colorPartitionCount j =
      (j - 1) * (cycleGraph (n - 4)).colorPartitionCount j +
        (cycleGraph (n - 4)).colorPartitionCount (j - 1) := fun j hj ↦ by
    have h := cycleGraph_colorPartitionCount_succ (n := n - 3) (k := j) (by omega) hj
    rwa [show n - 3 - 1 = n - 4 by omega] at h
  rcases lt_or_ge k 3 with hk3 | hk3
  · have hiff : ¬ (k = 3 ∨ k = 4) ∧ k ≠ 5 := by omega
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [SimpleGraph.colorPartitionCount_zero_of_nonempty]
    · rw [colorPartitionCount_sum_triangle_lt _ hk3, colorPartitionCount_sum_triangle_lt _ hk3,
        colorPartitionCount_sum_triangle_lt _ (by omega : k - 1 < 3)]
      simp [hiff.1, hiff.2]
  · have hA := colorPartitionCount_sum_triangle_ge (cycleGraph (n - 3)) hk3
    have hB := colorPartitionCount_sum_triangle_ge (cycleGraph (n - 4)) hk3
    have ha0 : (cycleGraph (n - 3)).colorPartitionCount 0 = 0 :=
      SimpleGraph.colorPartitionCount_zero_of_nonempty
    have ha1 : (cycleGraph (n - 3)).colorPartitionCount 1 = 0 :=
      colorPartitionCount_cycleGraph_one (by omega)
    have hb0 : (cycleGraph (n - 4)).colorPartitionCount 0 = 0 :=
      SimpleGraph.colorPartitionCount_zero_of_nonempty
    have hb1 : (cycleGraph (n - 4)).colorPartitionCount 1 = 0 :=
      colorPartitionCount_cycleGraph_one (by omega)
    rcases lt_trichotomy k 4 with hk3' | rfl | hk4
    · obtain rfl : k = 3 := by omega
      have hB2 := colorPartitionCount_sum_triangle_lt (cycleGraph (n - 4)) (by decide : 2 < 3)
      have ha3 := hrec 3 (le_refl 3); zify at hA hB ha3
      simp only [show (3 : ℕ) - 1 = 2 by rfl, show (3 : ℕ) - 2 = 1 by rfl,
        show (3 : ℕ) - 3 = 0 by rfl] at hA hB ha3 hB2 ⊢
      rw [ha1, ha0] at hA; rw [hb1, hb0] at hB; rw [hA, hB, hB2, ha3]
      simp only [true_or, ↓reduceIte]; push_cast; linarith
    · have hB3 := colorPartitionCount_sum_triangle_ge (cycleGraph (n - 4)) (le_refl 3)
      have ha4 := hrec 4 (by decide); have ha3 := hrec 3 (le_refl 3); zify at hA hB hB3 ha4 ha3
      simp only [show (4 : ℕ) - 1 = 3 by rfl, show (4 : ℕ) - 2 = 2 by rfl,
        show (4 : ℕ) - 3 = 1 by rfl, show (3 : ℕ) - 3 = 0 by rfl] at hA hB hB3 ha4 ha3 ⊢
      rw [ha1] at hA; rw [hb1] at hB; rw [hb1, hb0] at hB3; rw [hA, hB, hB3, ha4, ha3]
      simp only [or_true, ↓reduceIte]; push_cast; linarith
    · rcases eq_or_lt_of_le (by omega : 5 ≤ k) with rfl | hk6
      · have hB4 := colorPartitionCount_sum_triangle_ge (cycleGraph (n - 4)) (by decide : 3 ≤ 4)
        have ha5 := hrec 5 (by decide); have ha4 := hrec 4 (by decide)
        have ha3 := hrec 3 (le_refl 3); zify at hA hB hB4 ha5 ha4 ha3
        simp only [show (5 : ℕ) - 1 = 4 by rfl, show (5 : ℕ) - 2 = 3 by rfl,
          show (5 : ℕ) - 3 = 2 by rfl, show (4 : ℕ) - 3 = 1 by rfl] at hA hB hB4 ha5 ha4 ha3 ⊢
        rw [hb1] at hB4; rw [hA, hB, hB4, ha5, ha4, ha3]
        simp only [↓reduceIte, show ¬ (5 = 3 ∨ 5 = 4) by decide]; push_cast; linarith
      · have hB1 :=
          colorPartitionCount_sum_triangle_ge (cycleGraph (n - 4)) (by omega : 3 ≤ k - 1)
        have ha0' := hrec k (by omega); have ha1' := hrec (k - 1) (by omega)
        have ha2' := hrec (k - 2) (by omega); have ha3' := hrec (k - 3) (by omega)
        rw [show k - 1 - 1 = k - 2 by omega, show k - 1 - 2 = k - 3 by omega,
          show k - 1 - 3 = k - 4 by omega] at hB1
        rw [show k - 1 - 1 = k - 2 by omega] at ha1'
        rw [show k - 2 - 1 = k - 3 by omega] at ha2'
        rw [show k - 3 - 1 = k - 4 by omega] at ha3'
        have hiff : ¬ (k = 3 ∨ k = 4) ∧ k ≠ 5 := by omega
        simp only [hiff.1, hiff.2, ↓reduceIte, mul_zero, sub_zero]
        zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega,
          show 4 ≤ k by omega] at hA hB hB1 ha0' ha1' ha2' ha3' ⊢
        rw [hA, hB, hB1, ha0', ha1', ha2', ha3']; ring

private lemma colorPartitionCount_pathGraph_sum_triangle_add {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (pathGraph m ⊕g cycleGraph 3).colorPartitionCount k +
      (pathGraph (m + 1)).colorPartitionCount k =
        (pathGraph (m + 3)).colorPartitionCount k := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  rcases lt_or_ge k 3 with hk3 | hk3
  · rw [colorPartitionCount_sum_triangle_lt _ hk3, zero_add]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [SimpleGraph.colorPartitionCount_zero_of_nonempty]
    · rcases eq_or_ne k 1 with rfl | hk1
      · rw [SimpleGraph.colorPartitionCount_pathGraph (by omega) 1,
          SimpleGraph.colorPartitionCount_pathGraph (by omega) 1]
        simp [Nat.stirlingSecond_succ_zero]
      · obtain rfl : k = 2 := by omega
        rw [SimpleGraph.colorPartitionCount_pathGraph (by omega) 2,
          SimpleGraph.colorPartitionCount_pathGraph (by omega) 2]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show (2 : ℕ) - 1 = 1 by rfl,
          show r + 2 + 1 - 1 = r + 1 + 1 by omega, show r + 2 + 3 - 1 = r + 3 + 1 by omega,
          Nat.stirlingSecond_one_right]
  · have hT := colorPartitionCount_sum_triangle_ge (pathGraph (r + 2)) hk3
    have hP3 := colorPartitionCount_pathGraph_step (m := r + 4) (k := k) (by omega) (by omega)
    have hP2a := colorPartitionCount_pathGraph_step (m := r + 3) (k := k) (by omega) (by omega)
    have hP2b := colorPartitionCount_pathGraph_step (m := r + 3) (k := k - 1)
      (by omega) (by omega)
    have hP1a := colorPartitionCount_pathGraph_step (m := r + 2) (k := k) (by omega) (by omega)
    have hP1b := colorPartitionCount_pathGraph_step (m := r + 2) (k := k - 1)
      (by omega) (by omega)
    have hP1c := colorPartitionCount_pathGraph_step (m := r + 2) (k := k - 2)
      (by omega) (by omega)
    rw [show k - 1 - 1 = k - 2 by omega] at hP2b hP1b
    rw [show k - 2 - 1 = k - 3 by omega] at hP1c
    zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega]
      at hT hP3 hP2a hP2b hP1a hP1b hP1c ⊢
    rw [show r + 2 + 3 = r + 4 + 1 by omega, hP3, show r + 4 = r + 3 + 1 by omega, hP2a, hP2b,
      hT, show r + 3 = r + 2 + 1 by omega, hP1a, hP1b, hP1c]
    ring

private lemma colorPartitionCount_cycleGraph_sum_triangle_add_pred {m : ℕ} (hm : 3 ≤ m)
    (k : ℕ) :
    (cycleGraph (m + 1) ⊕g cycleGraph 3).colorPartitionCount k +
      (cycleGraph m ⊕g cycleGraph 3).colorPartitionCount k =
        (tailTriangleGraph (m + 4)).colorPartitionCount k +
          (tailTriangleGraph (m + 3)).colorPartitionCount k := by
  have hQ4 := colorPartitionCount_pathGraph_eq_tailTriangleGraph_add (n := m + 4) (by omega) k
  have hQ3 := colorPartitionCount_pathGraph_eq_tailTriangleGraph_add (n := m + 3) (by omega) k
  have hP := colorPartitionCount_pathGraph_sum_triangle_add (m := m + 1) (by omega) k
  rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 3 = m + 4 by omega] at hP
  rw [show m + 4 - 1 = m + 3 by omega] at hQ4; rw [show m + 3 - 1 = m + 2 by omega] at hQ3
  have hC : (cycleGraph (m + 1) ⊕g cycleGraph 3).colorPartitionCount k +
      (cycleGraph m ⊕g cycleGraph 3).colorPartitionCount k =
        (pathGraph (m + 1) ⊕g cycleGraph 3).colorPartitionCount k := by
    rcases lt_or_ge k 3 with hk3 | hk3
    · rw [colorPartitionCount_sum_triangle_lt _ hk3, colorPartitionCount_sum_triangle_lt _ hk3,
        colorPartitionCount_sum_triangle_lt _ hk3]
    · rw [colorPartitionCount_sum_triangle_ge _ hk3, colorPartitionCount_sum_triangle_ge _ hk3,
        colorPartitionCount_sum_triangle_ge _ hk3,
        ← colorPartitionCount_cycleGraph_add_pred hm k,
        ← colorPartitionCount_cycleGraph_add_pred hm (k - 1),
        ← colorPartitionCount_cycleGraph_add_pred hm (k - 2),
        ← colorPartitionCount_cycleGraph_add_pred hm (k - 3)]
      ring
  omega

/-- Exact `k`-color partition counts of `tailTriangleGraph 6` (`Q_6`):
`S(Q_6, 3) = 8`, `S(Q_6, 4) = 19`, `S(Q_6, 5) = 9`, `S(Q_6, 6) = 1`, and `0` otherwise. -/
theorem colorPartitionCount_tailTriangleGraph_six (k : ℕ) :
    (tailTriangleGraph 6).colorPartitionCount k =
      if k = 3 then 8 else if k = 4 then 19 else if k = 5 then 9 else if k = 6 then 1 else 0 := by
  have hstep : ∀ j, Nat.stirlingSecond 5 j =
      (tailTriangleGraph 6).colorPartitionCount (j + 1) + Nat.stirlingSecond 4 j := fun j ↦ by
    have hQ := colorPartitionCount_pathGraph_eq_tailTriangleGraph_add (n := 6) (by decide) (j + 1)
    rw [SimpleGraph.colorPartitionCount_pathGraph (by decide) (j + 1),
      show (6 : ℕ) - 1 = 5 by rfl,
      SimpleGraph.colorPartitionCount_pathGraph (by decide) (j + 1)] at hQ
    simpa using hQ
  have hsolve : ∀ (j a b c : ℕ), j + 1 = k →
      Nat.stirlingSecond 5 j = a ∧ Nat.stirlingSecond 4 j = b → a = c + b →
      (tailTriangleGraph 6).colorPartitionCount k = c := by
    rintro j a b c rfl ⟨ha, hb⟩ hab; have h := hstep j; rw [ha, hb] at h; omega
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [SimpleGraph.colorPartitionCount_zero_of_nonempty]; decide
  · rcases eq_or_ne k 1 with rfl | hk1
    · exact hsolve 0 0 0 0 rfl (by decide) rfl
    · rcases eq_or_ne k 2 with rfl | hk2
      · exact hsolve 1 1 1 0 rfl (by decide) rfl
      · rcases eq_or_ne k 3 with rfl | hk3
        · exact hsolve 2 15 7 8 rfl (by decide) rfl
        · rcases eq_or_ne k 4 with rfl | hk4
          · exact hsolve 3 25 6 19 rfl (by decide) rfl
          · rcases eq_or_ne k 5 with rfl | hk5
            · exact hsolve 4 10 1 9 rfl (by decide) rfl
            · rcases eq_or_ne k 6 with rfl | hk6
              · exact hsolve 5 1 0 1 rfl (by decide) rfl
              · have hlt : Nat.card (Fin 6) < k := by rw [Nat.card_fin]; omega
                rw [(tailTriangleGraph 6).colorPartitionCount_eq_zero_of_lt hlt]
                simp [hk3, hk4, hk5, hk6]

/-- Exact values of `(tailTriangleGraph 6).colorPartitionCount k` for `k = 2, 3, 4, 5, 6`:
`0, 8, 19, 9, 1`. -/
theorem colorPartitionCount_tailTriangleGraph_six_values :
    (tailTriangleGraph 6).colorPartitionCount 2 = 0 ∧
      (tailTriangleGraph 6).colorPartitionCount 3 = 8 ∧
      (tailTriangleGraph 6).colorPartitionCount 4 = 19 ∧
      (tailTriangleGraph 6).colorPartitionCount 5 = 9 ∧
      (tailTriangleGraph 6).colorPartitionCount 6 = 1 := by
  simp [colorPartitionCount_tailTriangleGraph_six]

/-- Comparison between `C_{n-3} ⊕g C_3` and `tailTriangleGraph n` (`Q_n`) for `6 ≤ n` and all
`k : ℕ` (generalizing `k ≤ n` since all terms vanish for `k > n`):
`S(C_{n-3} ⊕g C_3, k) = S(Q_n, k) - (-1)^n ρ_k`, where `ρ_3 = 2`, `ρ_4 = 1`, and `0` otherwise. -/
theorem cycleGraph_sum_triangle_eq_tailTriangleGraph {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    ((cycleGraph (n - 3) ⊕g cycleGraph 3).colorPartitionCount k : ℤ) =
      ((tailTriangleGraph n).colorPartitionCount k : ℤ) -
        (-1 : ℤ) ^ n * (if k = 3 then 2 else if k = 4 then 1 else 0) := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    rw [show (6 : ℕ) - 3 = 3 by rfl]
    rcases lt_or_ge 6 k with hgt | hle
    · have hlt1 : Nat.card (Fin 3 ⊕ Fin 3) < k := by
        rw [Nat.card_sum, Nat.card_fin]; omega
      have hlt2 : Nat.card (Fin 6) < k := by rw [Nat.card_fin]; omega
      rw [(cycleGraph 3 ⊕g cycleGraph 3).colorPartitionCount_eq_zero_of_lt hlt1,
        (tailTriangleGraph 6).colorPartitionCount_eq_zero_of_lt hlt2]
      have hk34 : k ≠ 3 ∧ k ≠ 4 := by omega
      simp [hk34.1, hk34.2]
    · have hc3 : ∀ j, (cycleGraph 3).colorPartitionCount j = if j = 3 then 1 else 0 := fun j ↦ by
        rw [cycleGraph_three_eq_top, SimpleGraph.colorPartitionCount_top, Nat.card_fin]
      rcases lt_or_ge k 3 with hk3 | hk3
      · rw [colorPartitionCount_sum_triangle_lt _ hk3, colorPartitionCount_tailTriangleGraph_six]
        rcases eq_or_ne k 0 with rfl | hk0 <;>
          [skip; rcases eq_or_ne k 1 with rfl | hk1 <;> [skip; obtain rfl : k = 2 := by omega]] <;>
          simp
      · have hge := colorPartitionCount_sum_triangle_ge (cycleGraph 3) hk3
        simp only [hc3] at hge; rw [hge, colorPartitionCount_tailTriangleGraph_six]
        rcases eq_or_ne k 3 with rfl | hk3'
        · norm_num
        · rcases eq_or_ne k 4 with rfl | hk4'
          · norm_num
          · rcases eq_or_ne k 5 with rfl | hk5'
            · norm_num
            · obtain rfl : k = 6 := by omega
              norm_num
  | succ m hm ih =>
    have hih := ih k
    have hadd := colorPartitionCount_cycleGraph_sum_triangle_add_pred (m := m - 3) (by omega) k
    rw [show m - 3 + 1 = m + 1 - 3 by omega, show m - 3 + 4 = m + 1 by omega,
      show m - 3 + 3 = m by omega] at hadd
    zify at hadd; rw [pow_succ]; linarith

end Recurrences

section Monotonicity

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

private lemma cycleGraph_colorPartitionCount_lt_succ_of_eight_le {n k : ℕ} (hn : 8 ≤ n)
    (hk : k ∈ ({3, 4, 5} : Finset ℕ)) :
    (cycleGraph n).colorPartitionCount (k - 1) < (cycleGraph n).colorPartitionCount k := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    rw [colorPartitionCount_cycleGraph_eq_fun (by decide),
      colorPartitionCount_cycleGraph_eq_fun (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> decide
  | succ m hm ih =>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | hk45
    · have h2 : (cycleGraph (m + 1)).colorPartitionCount 2 ≤ 1 := by
        rw [colorPartitionCount_cycleGraph_two (by omega)]; split_ifs <;> decide
      have h3 := colorPartitionCount_cycleGraph_three_ge_five (n := m + 1) (by omega)
      rw [show (3 : ℕ) - 1 = 2 by rfl]; omega
    · have ih1 := ih (k := k) (by simp [hk45])
      have ih2 := ih (k := k - 1) (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      have hsucc1 := cycleGraph_colorPartitionCount_succ (n := m + 1) (k := k)
        (by omega) (by omega)
      have hsucc2 := cycleGraph_colorPartitionCount_succ (n := m + 1) (k := k - 1)
        (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hsucc1 hsucc2
      rw [show k - 1 - 1 = k - 2 by omega] at ih2 hsucc2
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      simp only [show j + 4 - 1 = j + 3 by omega, show j + 4 - 2 = j + 2 by omega]
        at ih1 ih2 hsucc1 hsucc2 ⊢
      rw [hsucc1, hsucc2]; nlinarith

/-- For `9 ≤ n` and `k ∈ {3, 4, 5}`, `S(C_n, k - 1) < S(C_n, k)`. -/
theorem cycleGraph_colorPartitionCount_lt_succ_of_le {n k : ℕ} (hn : 9 ≤ n)
    (hk : k ∈ ({3, 4, 5} : Finset ℕ)) :
    (cycleGraph n).colorPartitionCount (k - 1) < (cycleGraph n).colorPartitionCount k :=
  cycleGraph_colorPartitionCount_lt_succ_of_eight_le (by omega) hk

/-- For `9 ≤ n` and `k ∈ {3, 4, 5, 6}`, `3 * S(C_{n-1}, k - 1) < S(C_n, k)`. -/
theorem three_mul_cycleGraph_pred_lt {n k : ℕ} (hn : 9 ≤ n)
    (hk : k ∈ ({3, 4, 5, 6} : Finset ℕ)) :
    3 * (cycleGraph (n - 1)).colorPartitionCount (k - 1) <
      (cycleGraph n).colorPartitionCount k := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    rw [show (9 : ℕ) - 1 = 8 by rfl, colorPartitionCount_cycleGraph_eq_fun (by decide),
      colorPartitionCount_cycleGraph_eq_fun (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> decide
  | succ m hm ih =>
    rw [Nat.add_sub_cancel]; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | hk456
    · have h2 : (cycleGraph m).colorPartitionCount 2 ≤ 1 := by
        rw [colorPartitionCount_cycleGraph_two (by omega)]; split_ifs <;> decide
      have h3 := colorPartitionCount_cycleGraph_three_ge_five (n := m + 1) (by omega)
      rw [show (3 : ℕ) - 1 = 2 by rfl]; omega
    · have hlt_m2 : (cycleGraph (m - 1)).colorPartitionCount (k - 2) <
          (cycleGraph (m - 1)).colorPartitionCount (k - 1) := by
        simpa [show k - 1 - 1 = k - 2 by omega] using
          cycleGraph_colorPartitionCount_lt_succ_of_eight_le (n := m - 1) (k := k - 1)
            (by omega) (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      have hsucc_m := cycleGraph_colorPartitionCount_succ (n := m) (k := k - 1)
        (by omega) (by omega)
      rw [show k - 1 - 1 = k - 2 by omega] at hsucc_m
      have hlt_mul : (cycleGraph m).colorPartitionCount (k - 1) <
          (k - 1) * (cycleGraph (m - 1)).colorPartitionCount (k - 1) := by
        rw [hsucc_m]; obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
        simp only [show j + 4 - 1 = j + 3 by omega, show j + 4 - 2 = j + 2 by omega] at hlt_m2 ⊢
        nlinarith
      have hih := ih (k := k) (by simp [hk456])
      have hsucc_m1 := cycleGraph_colorPartitionCount_succ (n := m + 1) (k := k)
        (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hsucc_m1
      have hk1 : 3 ≤ k - 1 := by omega
      nlinarith

/-- For `9 ≤ n`, `8 * S(C_n, 3) < S(C_n, 4)`. -/
theorem eight_mul_cycleGraph_three_lt_four {n : ℕ} (hn : 9 ≤ n) :
    8 * (cycleGraph n).colorPartitionCount 3 < (cycleGraph n).colorPartitionCount 4 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [colorPartitionCount_cycleGraph_eq_fun (by decide),
      colorPartitionCount_cycleGraph_eq_fun (by decide)]
    decide
  | succ m hm ih =>
    have h4 := cycleGraph_colorPartitionCount_succ (n := m + 1) (k := 4) (by omega) (by decide)
    have h3 := cycleGraph_colorPartitionCount_succ (n := m + 1) (k := 3) (by omega) (by decide)
    rw [Nat.add_sub_cancel, show (4 : ℕ) - 1 = 3 by rfl] at h4
    rw [Nat.add_sub_cancel, show (3 : ℕ) - 1 = 2 by rfl] at h3
    have h2 : (cycleGraph m).colorPartitionCount 2 ≤ 1 := by
      rw [colorPartitionCount_cycleGraph_two (by omega)]; split_ifs <;> decide
    have h3ge := colorPartitionCount_cycleGraph_three_ge_five (n := m) (by omega)
    omega

end Monotonicity

section Witness

/-- Concrete non-vacuity witness for cycle recurrences, `tailTriangleGraph 6`, and `C_9`
monotonicity inequalities. -/
theorem cycleRecurrences_witness :
    Nontrivial (Fin 6) ∧ Nontrivial (Fin 9) ∧
      (tailTriangleGraph 6).colorPartitionCount 3 = 8 ∧
      (tailTriangleGraph 6).colorPartitionCount 4 = 19 ∧
      ((cycleGraph 3 ⊕g cycleGraph 3).colorPartitionCount 3 : ℤ) = 6 ∧
      (cycleGraph 9).colorPartitionCount 3 = 85 ∧
      (cycleGraph 9).colorPartitionCount 4 = 735 ∧
      8 * (cycleGraph 9).colorPartitionCount 3 < (cycleGraph 9).colorPartitionCount 4 := by
  have hQ3 : (tailTriangleGraph 6).colorPartitionCount 3 = 8 :=
    colorPartitionCount_tailTriangleGraph_six_values.2.1
  have hQ4 : (tailTriangleGraph 6).colorPartitionCount 4 = 19 :=
    colorPartitionCount_tailTriangleGraph_six_values.2.2.1
  have hT3 : ((cycleGraph 3 ⊕g cycleGraph 3).colorPartitionCount 3 : ℤ) = 6 := by
    have h := cycleGraph_sum_triangle_eq_tailTriangleGraph (le_refl 6) 3
    rw [show (6 : ℕ) - 3 = 3 by rfl, hQ3] at h
    norm_num at h
    exact h
  have hC9_3 : (cycleGraph 9).colorPartitionCount 3 = 85 := by
    rw [colorPartitionCount_cycleGraph_eq_fun (by decide)]; decide
  have hC9_4 : (cycleGraph 9).colorPartitionCount 4 = 735 := by
    rw [colorPartitionCount_cycleGraph_eq_fun (by decide)]; decide
  exact ⟨inferInstance, inferInstance, hQ3, hQ4, hT3, hC9_3, hC9_4,
    eight_mul_cycleGraph_three_lt_four (le_refl 9)⟩

end Witness

end Papers.arxiv_2105_01120
