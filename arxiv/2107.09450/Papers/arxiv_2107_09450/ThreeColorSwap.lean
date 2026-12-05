module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Teeradej Kittipassorn and Boonpipop Sirirojrattana, "Monochromatic Edges in Complete Multipartite
Hypergraphs", arXiv:2107.09450v1 (2021-07-20), https://arxiv.org/abs/2107.09450. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2107_09450.Binomial
public import Papers.arxiv_2107_09450.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Color Swap Inequalities, Total Swaps, and Canonical Reduction

This module formalizes the two-vertex swap, total-swap, monochromatic-class recoloring, quadruple
conditions, and canonical-form reduction machinery for 3-colorings of balanced complete $k$-partite
$(r + 1)$-uniform hypergraphs.

## Main declarations

- **Arithmetic swap & total-swap inequalities**: `threeColorSwapDiff`, `threeColorSwapDiff_def`,
  `threeColor_swap_step_le`, `threeColor_swap_reverse_le`, `threeColor_swap_create_mono_lt`,
  `threeColorTotalSwapDiff`, `threeColorTotalSwapDiff_def`,
  `threeColorTotalSwapDiff_eq_choose_sub`, `threeColor_totalSwap_le`, `threeColor_totalSwap_lt`.
- **Hypergraph-coloring swap & total-swap lemmas**:
  `swap_monochromaticEdgeCount_eq_threeColorSwapDiff`, `lemma_ten_threeColor_swap_step_le`,
  `lemma_eleven_threeColor_swap_reverse_le`, `exists_totalSwap_coloring`,
  `lemma_twelve_threeColor_totalSwap_le`, `lemma_twelve_threeColor_totalSwap_lt`,
  `quadruple_condition_of_isMin`, `quadruple_condition_counterexample`,
  `recolor_monoClass_monochromaticEdgeCount_sub`.
- **Pairwise-disjoint canonical-form reduction**: `NoTwoCommonColors`, `noTwoCommonColors_def`,
  `exists_noTwoCommonColors_le`.

## Source correspondence

Formalizes the first half of Section 5 (`\label{sec:thm:3}`, lines 819–927 and 956–968) of Teeradej
Kittipassorn and Boonpipop Sirirojrattana, *Monochromatic Edges in Complete Multipartite
Hypergraphs*, `arXiv:2107.09450v1` (`main.tex`):
- Swap formula & monochromatic-class creation (lines 826–835):
  `swap_monochromaticEdgeCount_eq_threeColorSwapDiff`, `threeColor_swap_create_mono_lt`.
- Lemma 10 (line 837): `threeColor_swap_step_le`, `lemma_ten_threeColor_swap_step_le`.
- Lemma 11 (line 848): `threeColor_swap_reverse_le`, `lemma_eleven_threeColor_swap_reverse_le`.
- Canonical-form reduction (lines 859–883): `NoTwoCommonColors`, `exists_noTwoCommonColors_le`.
- Total-swap formula, Lemma 12, and quadruple conditions (lines 892–920):
  `threeColorTotalSwapDiff_eq_choose_sub`, `threeColor_totalSwap_le`, `threeColor_totalSwap_lt`,
  `exists_totalSwap_coloring`, `lemma_twelve_threeColor_totalSwap_le`,
  `lemma_twelve_threeColor_totalSwap_lt`, `quadruple_condition_of_isMin`,
  `quadruple_condition_counterexample`.

## Formalization Notes

1. **Second quadruple condition (`main.tex`, lines 916–920 and 976)**: For a minimizing
   `3`-coloring `c` with `r_i ≠ 0`, `b_i ≠ 0`, `r_{i'} = 0`, `b_{i'} ≠ 0`, and
   `r_i + b_i = n ≥ r + 1`, line 919 asserts that `r_i ≥ b_{i'}` implies `r_i ≥ b_i + b_{i'}`.
   When `r_{i'} = 0`, total-swapping the `b_{i'}` vertices from `i'` into `i` only decreases
   `monochromaticEdgeCount` strictly when `r + 1 ≤ b_i + b_{i'}` (by Lemma 12's equality condition
   at line 913). On `balancedCompleteMultipartite 5 4 4` (`k = 5`, `n = 4`, `r = 3`), the `F₃`
   coloring with per-class counts `(4, 0, 0)`, `(0, 4, 0)`, `(0, 0, 4)`, `(2, 2, 0)`, `(0, 1, 3)`
   achieves the global minimum `82` of `monochromaticEdgeCount` and satisfies `b₄ = 1 ≤ 2 = r₃`,
   yet `b₃ + b₄ = 3 > 2 = r₃` (`quadruple_condition_counterexample`). The sharp condition adds
   `r + 1 ≤ b_i + b_{i'}` (`quadruple_condition_of_isMin`).
-/

@[expose] public section

namespace Papers.arxiv_2107_09450

open TauCeti.UniformHypergraph
open scoped Finset

/-! ## Single-Swap and Total-Swap Arithmetic Inequalities -/

section SwapArithmetic

/-- Change in monochromatic edge count of an `(r + 1)`-uniform complete multipartite hypergraph when
moving one vertex of the first color from class `i` (counts `ri, bi`) to class `i'` (counts
`rip, bip`) and one vertex of the second color from `i'` to `i`. -/
def threeColorSwapDiff (r ri bi rip bip : ℕ) : ℤ :=
  (((ri - 1).choose r : ℤ) + ((bip - 1).choose r : ℤ)) - ((bi.choose r : ℤ) + (rip.choose r : ℤ))

/-- Definitional unfolding of `threeColorSwapDiff`. -/
theorem threeColorSwapDiff_def (r ri bi rip bip : ℕ) :
    threeColorSwapDiff r ri bi rip bip =
      (((ri - 1).choose r : ℤ) + ((bip - 1).choose r : ℤ)) -
        ((bi.choose r : ℤ) + (rip.choose r : ℤ)) :=
  rfl

/-- Arithmetic form of Lemma 10: if a two-vertex swap does not increase the monochromatic edge
count, then another swap in the same direction also does not increase it. -/
theorem threeColor_swap_step_le {r ri bi rip bip : ℕ}
    (hle : threeColorSwapDiff r ri bi rip bip ≤ 0) :
    threeColorSwapDiff r (ri - 1) (bi + 1) (rip + 1) (bip - 1) ≤ 0 := by
  rw [threeColorSwapDiff_def] at hle ⊢
  have h1 : ((ri - 1 - 1).choose r : ℤ) ≤ ((ri - 1).choose r : ℤ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose r (by omega))
  have h2 : ((bip - 1 - 1).choose r : ℤ) ≤ ((bip - 1).choose r : ℤ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose r (by omega))
  have h3 : (bi.choose r : ℤ) ≤ ((bi + 1).choose r : ℤ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose r (Nat.le_succ bi))
  have h4 : (rip.choose r : ℤ) ≤ ((rip + 1).choose r : ℤ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose r (Nat.le_succ rip))
  linarith

/-- Arithmetic form of Lemma 11: if swapping in one direction has non-negative difference, then
swapping in the reverse direction has non-positive difference. -/
theorem threeColor_swap_reverse_le {r ri bi rip bip : ℕ}
    (hge : 0 ≤ threeColorSwapDiff r ri bi rip bip) :
    threeColorSwapDiff r bi ri bip rip ≤ 0 := by
  rw [threeColorSwapDiff_def] at hge ⊢
  have h1 : ((bi - 1).choose r : ℤ) ≤ (bi.choose r : ℤ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose r (Nat.sub_le bi 1))
  have h2 : ((rip - 1).choose r : ℤ) ≤ (rip.choose r : ℤ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose r (Nat.sub_le rip 1))
  have h3 : ((ri - 1).choose r : ℤ) ≤ (ri.choose r : ℤ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose r (Nat.sub_le ri 1))
  have h4 : ((bip - 1).choose r : ℤ) ≤ (bip.choose r : ℤ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose r (Nat.sub_le bip 1))
  linarith

/-- A single swap that turns a class with `(n - 1, 1)` counts into a monochromatic class strictly
decreases the monochromatic edge count when `2 ≤ r`, `r + 1 ≤ n`, `1 ≤ ri < n`, and `1 ≤ bi`. -/
theorem threeColor_swap_create_mono_lt {r n ri bi rip bip : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n)
    (hri : 1 ≤ ri) (hrilt : ri < n) (hbi : 1 ≤ bi) (hrip : rip = n - 1) (hbip : bip = 1) :
    threeColorSwapDiff r ri bi rip bip < 0 := by
  rw [threeColorSwapDiff_def, hrip, hbip]
  have h0 : ((1 - 1).choose r : ℤ) = 0 := by
    simp [Nat.choose_eq_zero_of_lt (by omega : 0 < r)]
  have hlt : ((ri - 1).choose r : ℤ) < ((n - 1).choose r : ℤ) :=
    Nat.cast_lt.mpr (choose_lt_choose_of_lt (by omega) (by omega) (by omega))
  have hbi_ge : (Nat.choose 1 r : ℤ) ≤ (bi.choose r : ℤ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose r hbi)
  have h1r : (Nat.choose 1 r : ℤ) = 0 := by
    simp [Nat.choose_eq_zero_of_lt (by omega : 1 < r)]
  linarith

private lemma threeColor_swap_create_mono_left_lt {r n ri bi rip bip : ℕ} (hr : 2 ≤ r)
    (hn : r + 1 ≤ n) (hri : ri = 1) (hbi : bi = n - 1) (hrip : 1 ≤ rip) (hbip : 1 ≤ bip)
    (hbiplt : bip < n) :
    threeColorSwapDiff r ri bi rip bip < 0 := by
  have h := threeColor_swap_create_mono_lt hr hn hbip hbiplt hrip hbi hri
  simpa [threeColorSwapDiff_def, add_comm] using h

/-- Cumulative change in monochromatic edge count of an `(r + 1)`-uniform balanced complete
multipartite hypergraph when moving all `ri` vertices of the first color from class `i` to `i'` and
`ri` vertices of the second color from `i'` to `i`. -/
def threeColorTotalSwapDiff (r ri bi rip bip : ℕ) : ℤ :=
  ∑ t ∈ Finset.range ri,
    ((((ri - 1 - t).choose r : ℤ) + ((bip - 1 - t).choose r : ℤ)) -
      (((bi + t).choose r : ℤ) + ((rip + t).choose r : ℤ)))

/-- Definitional unfolding of `threeColorTotalSwapDiff`. -/
theorem threeColorTotalSwapDiff_def (r ri bi rip bip : ℕ) :
    threeColorTotalSwapDiff r ri bi rip bip =
      ∑ t ∈ Finset.range ri,
        ((((ri - 1 - t).choose r : ℤ) + ((bip - 1 - t).choose r : ℤ)) -
          (((bi + t).choose r : ℤ) + ((rip + t).choose r : ℤ))) :=
  rfl

private lemma sum_range_reflect_eq (f : ℕ → ℤ) (k : ℕ) :
    ∑ t ∈ Finset.range k, f (k - 1 - t) = ∑ t ∈ Finset.range k, f t :=
  Finset.sum_bij (fun t _ ↦ k - 1 - t)
    (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
    (fun t₁ ht₁ t₂ ht₂ h ↦ by
      have := Finset.mem_range.mp ht₁; have := Finset.mem_range.mp ht₂; omega)
    (fun t ht ↦ ⟨k - 1 - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega),
      by have := Finset.mem_range.mp ht; omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_choose_range_add (m k r : ℕ) :
    ∑ t ∈ Finset.range k, ((m + t).choose r : ℤ) =
      ((m + k).choose (r + 1) : ℤ) - (m.choose (r + 1) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← add_assoc, Nat.choose_succ_succ (m + k) r]
    push_cast; ring

private lemma sum_choose_range_rev (m k r : ℕ) (hkm : k ≤ m) :
    ∑ t ∈ Finset.range k, ((m - 1 - t).choose r : ℤ) =
      (m.choose (r + 1) : ℤ) - ((m - k).choose (r + 1) : ℤ) := by
  have hrev : ∑ t ∈ Finset.range k, ((m - 1 - t).choose r : ℤ) =
      ∑ t ∈ Finset.range k, (((m - k) + t).choose r : ℤ) := by
    rw [← sum_range_reflect_eq (fun t ↦ (((m - k) + t).choose r : ℤ)) k]
    exact Finset.sum_congr rfl fun t ht ↦ by
      have := Finset.mem_range.mp ht; congr 2; omega
  rw [hrev, sum_choose_range_add, Nat.sub_add_cancel hkm]

/-- Exact binomial telescoping identity for `threeColorTotalSwapDiff` when `ri ≤ bip`: it equals
the difference between old and new `(r + 1)`-binomial sums across the two affected classes. -/
theorem threeColorTotalSwapDiff_eq_choose_sub {r ri bi rip bip : ℕ} (h : ri ≤ bip) :
    threeColorTotalSwapDiff r ri bi rip bip =
      ((ri.choose (r + 1) : ℤ) + (bip.choose (r + 1) : ℤ) +
        (bi.choose (r + 1) : ℤ) + (rip.choose (r + 1) : ℤ)) -
      (((bip - ri).choose (r + 1) : ℤ) + ((bi + ri).choose (r + 1) : ℤ) +
        ((rip + ri).choose (r + 1) : ℤ)) := by
  rw [threeColorTotalSwapDiff_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_choose_range_rev ri ri r le_rfl, sum_choose_range_rev bip ri r h,
    sum_choose_range_add bi ri r, sum_choose_range_add rip ri r, Nat.sub_self,
    Nat.choose_zero_succ]
  push_cast; ring

private lemma multiSwap_sum_eq_choose_sub {r m ri bi rip bip : ℕ} (hm1 : m ≤ ri) (hm2 : m ≤ bip) :
    ∑ t ∈ Finset.range m, threeColorSwapDiff r (ri - t) (bi + t) (rip + t) (bip - t) =
      ((ri.choose (r + 1) : ℤ) + (bip.choose (r + 1) : ℤ) +
        (bi.choose (r + 1) : ℤ) + (rip.choose (r + 1) : ℤ)) -
      (((ri - m).choose (r + 1) : ℤ) + ((bip - m).choose (r + 1) : ℤ) +
        ((bi + m).choose (r + 1) : ℤ) + ((rip + m).choose (r + 1) : ℤ)) := by
  have hrw : ∑ t ∈ Finset.range m, threeColorSwapDiff r (ri - t) (bi + t) (rip + t) (bip - t) =
      ∑ t ∈ Finset.range m, ((((ri - 1 - t).choose r : ℤ) + ((bip - 1 - t).choose r : ℤ)) -
        (((bi + t).choose r : ℤ) + ((rip + t).choose r : ℤ))) :=
    Finset.sum_congr rfl fun t _ ↦ by
      simp only [threeColorSwapDiff_def]
      rw [show ri - t - 1 = ri - 1 - t by omega, show bip - t - 1 = bip - 1 - t by omega]
  rw [hrw]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_choose_range_rev ri m r hm1, sum_choose_range_rev bip m r hm2,
    sum_choose_range_add bi m r, sum_choose_range_add rip m r]
  ring

private lemma totalSwap_rev_rewrites {r ri bip : ℕ} (h : ri ≤ bip) :
    (∑ t ∈ Finset.range ri, ((ri - 1 - t).choose r : ℤ) =
      ∑ t ∈ Finset.range ri, (t.choose r : ℤ)) ∧
    (∑ t ∈ Finset.range ri, ((bip - 1 - t).choose r : ℤ) =
      ∑ t ∈ Finset.range ri, (((bip - ri) + t).choose r : ℤ)) := by
  refine ⟨sum_range_reflect_eq (fun t ↦ (t.choose r : ℤ)) ri, ?_⟩
  rw [← sum_range_reflect_eq (fun t ↦ (((bip - ri) + t).choose r : ℤ)) ri]
  exact Finset.sum_congr rfl fun t ht ↦ by have := Finset.mem_range.mp ht; congr 2; omega

private lemma totalSwap_split_le_first {r ri bi rip bip : ℕ} (hri_bip : ri ≤ bip)
    (hlt : bip < ri + bi) :
    threeColorTotalSwapDiff r ri bi rip bip ≤ 0 := by
  rw [threeColorTotalSwapDiff_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  obtain ⟨h1_eq, h2_eq⟩ := totalSwap_rev_rewrites (r := r) hri_bip
  rw [h1_eq, h2_eq]
  have h1 : ∑ t ∈ Finset.range ri, (t.choose r : ℤ) ≤
      ∑ t ∈ Finset.range ri, ((rip + t).choose r : ℤ) :=
    Finset.sum_le_sum fun t _ ↦ Nat.cast_le.mpr (Nat.choose_le_choose r (by omega))
  have h2 : ∑ t ∈ Finset.range ri, (((bip - ri) + t).choose r : ℤ) ≤
      ∑ t ∈ Finset.range ri, ((bi + t).choose r : ℤ) :=
    Finset.sum_le_sum fun t _ ↦ Nat.cast_le.mpr (Nat.choose_le_choose r (by omega))
  linarith

private lemma totalSwap_split_lt_first {r ri bi rip bip : ℕ} (hr : 1 ≤ r) (hri : 1 ≤ ri)
    (hri_bip : ri ≤ bip) (hlt : bip < ri + bi) (hbig : r + 1 ≤ ri + bi ∨ r + 1 ≤ ri + rip) :
    threeColorTotalSwapDiff r ri bi rip bip < 0 := by
  rw [threeColorTotalSwapDiff_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  obtain ⟨h1_eq, h2_eq⟩ := totalSwap_rev_rewrites (r := r) hri_bip
  rw [h1_eq, h2_eq]
  have h1_le : ∑ t ∈ Finset.range ri, (t.choose r : ℤ) ≤
      ∑ t ∈ Finset.range ri, ((rip + t).choose r : ℤ) :=
    Finset.sum_le_sum fun t _ ↦ Nat.cast_le.mpr (Nat.choose_le_choose r (by omega))
  have h2_le : ∑ t ∈ Finset.range ri, (((bip - ri) + t).choose r : ℤ) ≤
      ∑ t ∈ Finset.range ri, ((bi + t).choose r : ℤ) :=
    Finset.sum_le_sum fun t _ ↦ Nat.cast_le.mpr (Nat.choose_le_choose r (by omega))
  have h2_lt : r + 1 ≤ ri + bi →
      ∑ t ∈ Finset.range ri, (((bip - ri) + t).choose r : ℤ) <
        ∑ t ∈ Finset.range ri, ((bi + t).choose r : ℤ) := fun hbi_big ↦
    Finset.sum_lt_sum (fun t _ ↦ Nat.cast_le.mpr (Nat.choose_le_choose r (by omega)))
      ⟨ri - 1, Finset.mem_range.mpr (by omega),
        Nat.cast_lt.mpr (choose_lt_choose_of_lt hr (by omega) (by omega))⟩
  rcases hbig with hbi_big | hrip_big
  · have := h2_lt hbi_big; linarith
  · rcases Nat.eq_zero_or_pos rip with rfl | hrip_pos
    · have := h2_lt (by omega); linarith
    · have h1_lt : ∑ t ∈ Finset.range ri, (t.choose r : ℤ) <
          ∑ t ∈ Finset.range ri, ((rip + t).choose r : ℤ) :=
        Finset.sum_lt_sum (fun t _ ↦ Nat.cast_le.mpr (Nat.choose_le_choose r (by omega)))
          ⟨ri - 1, Finset.mem_range.mpr (by omega),
            Nat.cast_lt.mpr (choose_lt_choose_of_lt hr (by omega) (by omega))⟩
      linarith

private lemma threeColorTotalSwapDiff_comm_middle (r ri bi rip bip : ℕ) :
    threeColorTotalSwapDiff r ri bi rip bip = threeColorTotalSwapDiff r ri rip bi bip := by
  simp only [threeColorTotalSwapDiff_def]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Arithmetic form of Lemma 12: if `ri ≤ bip` and `bip < ri + bi` or `bip < ri + rip`, then moving
all `ri` vertices of the first color from class `i` to `i'` and `ri` vertices of the second color
from `i'` to `i` does not increase the monochromatic edge count. -/
theorem threeColor_totalSwap_le {r ri bi rip bip : ℕ} (hri_bip : ri ≤ bip)
    (hcond : bip < ri + bi ∨ bip < ri + rip) :
    threeColorTotalSwapDiff r ri bi rip bip ≤ 0 := by
  rcases hcond with h1 | h2
  · exact totalSwap_split_le_first hri_bip h1
  · rw [threeColorTotalSwapDiff_comm_middle]
    exact totalSwap_split_le_first hri_bip h2

/-- Strict total-swap inequality: under `1 ≤ r`, `1 ≤ ri ≤ bip`, `bip < ri + bi ∨ bip < ri + rip`,
and `r + 1 ≤ ri + bi ∨ r + 1 ≤ ri + rip`, the total swap strictly decreases the monochromatic edge
count. -/
theorem threeColor_totalSwap_lt {r ri bi rip bip : ℕ} (hr : 1 ≤ r) (hri : 1 ≤ ri)
    (hri_bip : ri ≤ bip) (hcond : bip < ri + bi ∨ bip < ri + rip)
    (hbig : r + 1 ≤ ri + bi ∨ r + 1 ≤ ri + rip) :
    threeColorTotalSwapDiff r ri bi rip bip < 0 := by
  rcases hcond with h1 | h2
  · exact totalSwap_split_lt_first hr hri hri_bip h1 hbig
  · rw [threeColorTotalSwapDiff_comm_middle]
    exact totalSwap_split_lt_first hr hri hri_bip h2 hbig.symm

end SwapArithmetic

/-! ## Hypergraph-Coloring Formulations of Lemmas 10, 11, 12, and Class Recoloring -/

section HypergraphSwapLemmas

private lemma fin3_exists_third_color {α β : Fin 3} (hαβ : α ≠ β) :
    ∃ δ : Fin 3, δ ≠ α ∧ δ ≠ β ∧ ∀ γ : Fin 3, γ = α ∨ γ = β ∨ γ = δ :=
  (show ∀ a b : Fin 3, a ≠ b →
      ∃ d : Fin 3, d ≠ a ∧ d ≠ b ∧ ∀ g : Fin 3, g = a ∨ g = b ∨ g = d by decide) α β hαβ

private lemma fin3_sum_three_colors {M : Type*} [AddCommMonoid M] {α β δ : Fin 3}
    (hαβ : α ≠ β) (hαδ : α ≠ δ) (hβδ : β ≠ δ) (f : Fin 3 → M) :
    ∑ γ : Fin 3, f γ = f α + f β + f δ := by
  have hset : (Finset.univ : Finset (Fin 3)) = {α, β, δ} := by
    have h := (show ∀ g a b d : Fin 3, a ≠ b → a ≠ d → b ≠ d →
        g = a ∨ g = b ∨ g = d by decide)
    ext γ; simp [h γ α β δ hαβ hαδ hβδ]
  rw [hset, Finset.sum_insert (by simp [hαβ, hαδ]), Finset.sum_insert (by simp [hβδ]),
    Finset.sum_singleton, add_assoc]

/-- Swapping `u` and `v` in distinct classes with distinct colors changes `monochromaticEdgeCount`
on `completeMultipartite (r + 1) cls` by `threeColorSwapDiff`. -/
theorem swap_monochromaticEdgeCount_eq_threeColorSwapDiff {V ι C : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] [DecidableEq ι] [DecidableEq C] {r : ℕ}
    (cls : V → ι) (c : V → C) (u v : V) (hcls : cls u ≠ cls v) (hc : c u ≠ c v) :
    (monochromaticEdgeCount (completeMultipartite (r + 1) cls)
        (Function.update (Function.update c u (c v)) v (c u)) : ℤ) -
      (monochromaticEdgeCount (completeMultipartite (r + 1) cls) c : ℤ) =
      threeColorSwapDiff r
        (colorClassCount cls c (c u) (cls u)) (colorClassCount cls c (c v) (cls u))
        (colorClassCount cls c (c u) (cls v)) (colorClassCount cls c (c v) (cls v)) := by
  rw [swap_monochromaticEdgeCount_sub cls c u v hcls hc, threeColorSwapDiff_def]
  ring

/-- Hypergraph-coloring formulation of Lemma 10: if swapping `u` (`α → β`) and `v` (`β → α`) in
distinct classes does not increase `monochromaticEdgeCount`, then swapping another pair `(u', v')`
of the same colors in the same classes also does not increase `monochromaticEdgeCount`. -/
theorem lemma_ten_threeColor_swap_step_le {V ι C : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [DecidableEq C] {r : ℕ}
    (cls : V → ι) (c : V → C) {u u' v v' : V} {α β : C}
    (huu' : cls u = cls u') (hvv' : cls v = cls v') (hcls : cls u ≠ cls v)
    (hne_u : u ≠ u') (hne_v : v ≠ v') (hαβ : α ≠ β)
    (hu : c u = α) (hu' : c u' = α) (hv : c v = β) (hv' : c v' = β)
    (hle : monochromaticEdgeCount (completeMultipartite (r + 1) cls)
        (Function.update (Function.update c u β) v α) ≤
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c) :
    let c' := Function.update (Function.update c u β) v α
    monochromaticEdgeCount (completeMultipartite (r + 1) cls)
        (Function.update (Function.update c' u' β) v' α) ≤
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' := by
  intro c'
  have hu'v : u' ≠ v := fun h ↦ hcls (huu'.trans (congrArg cls h))
  have hv'u : v' ≠ u := fun h ↦ hcls ((congrArg cls h.symm).trans hvv'.symm)
  have hc'u' : c' u' = α := by
    simp [c', Function.update_of_ne hu'v, Function.update_of_ne hne_u.symm, hu']
  have hc'v' : c' v' = β := by
    simp [c', Function.update_of_ne hne_v.symm, Function.update_of_ne hv'u, hv']
  have hd1 := swap_monochromaticEdgeCount_eq_threeColorSwapDiff (r := r) cls c u v hcls
    (by rw [hu, hv]; exact hαβ)
  rw [hu, hv] at hd1
  have hd2 := swap_monochromaticEdgeCount_eq_threeColorSwapDiff (r := r) cls c' u' v'
    (by rw [← huu', ← hvv']; exact hcls) (by rw [hc'u', hc'v']; exact hαβ)
  rw [hc'u', hc'v', ← huu', ← hvv'] at hd2
  have hv_upd : Function.update c u β v = β := by
    rw [Function.update_of_ne (fun h ↦ hcls (congrArg cls h.symm)), hv]
  have h1 : colorClassCount cls c' α (cls u) = colorClassCount cls c α (cls u) - 1 := by
    simp [c', colorClassCount_update, hcls.symm, hu, hv_upd, hαβ]
  have h2 : colorClassCount cls c' β (cls u) = colorClassCount cls c β (cls u) + 1 := by
    simp [c', colorClassCount_update, hcls.symm, hu, hv_upd, hαβ.symm]
  have h3 : colorClassCount cls c' α (cls v) = colorClassCount cls c α (cls v) + 1 := by
    simp [c', colorClassCount_update, hcls, hu, hv_upd, hαβ]
  have h4 : colorClassCount cls c' β (cls v) = colorClassCount cls c β (cls v) - 1 := by
    simp [c', colorClassCount_update, hcls, hu, hv_upd, hαβ.symm]
  rw [h1, h2, h3, h4] at hd2
  have hstep := threeColor_swap_step_le (r := r)
    (ri := colorClassCount cls c α (cls u)) (bi := colorClassCount cls c β (cls u))
    (rip := colorClassCount cls c α (cls v)) (bip := colorClassCount cls c β (cls v)) (by omega)
  omega

/-- Hypergraph-coloring formulation of Lemma 11: if swapping `u` (`α → β`) with `v` (`β → α`) in
distinct classes does not decrease `monochromaticEdgeCount`, then swapping `u'` (`β → α`) with `v'`
(`α → β`) in those classes does not increase `monochromaticEdgeCount`. -/
theorem lemma_eleven_threeColor_swap_reverse_le {V ι C : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [DecidableEq C] {r : ℕ}
    (cls : V → ι) (c : V → C) {u u' v v' : V} {α β : C}
    (huu' : cls u = cls u') (hvv' : cls v = cls v') (hcls : cls u ≠ cls v) (hαβ : α ≠ β)
    (hu : c u = α) (hu' : c u' = β) (hv : c v = β) (hv' : c v' = α)
    (hge : monochromaticEdgeCount (completeMultipartite (r + 1) cls) c ≤
      monochromaticEdgeCount (completeMultipartite (r + 1) cls)
        (Function.update (Function.update c u β) v α)) :
    monochromaticEdgeCount (completeMultipartite (r + 1) cls)
        (Function.update (Function.update c u' α) v' β) ≤
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c := by
  have hd1 := swap_monochromaticEdgeCount_eq_threeColorSwapDiff (r := r) cls c u v hcls
    (by rw [hu, hv]; exact hαβ)
  rw [hu, hv] at hd1
  have hd2 := swap_monochromaticEdgeCount_eq_threeColorSwapDiff (r := r) cls c u' v'
    (by rw [← huu', ← hvv']; exact hcls) (by rw [hu', hv']; exact hαβ.symm)
  rw [hu', hv', ← huu', ← hvv'] at hd2
  have hrev := threeColor_swap_reverse_le (r := r)
    (ri := colorClassCount cls c α (cls u)) (bi := colorClassCount cls c β (cls u))
    (rip := colorClassCount cls c α (cls v)) (bip := colorClassCount cls c β (cls v)) (by omega)
  omega

/-- Realizes `m` two-vertex swaps of colors `α ≠ β` between classes `i ≠ i'` (`m ≤ c(α, i)` and
`m ≤ c(β, i')`) as a genuine 3-coloring `c' : V → Fin 3` preserving all global color counts and
changing `monochromaticEdgeCount` by the cumulative swap sum. -/
private lemma exists_multiSwap_coloring {V : Type*} {k : ℕ} [Fintype V] (cls : V → Fin k)
    (c : V → Fin 3) {i i' : Fin k} (hii' : i ≠ i') {α β : Fin 3} (hαβ : α ≠ β) {m : ℕ}
    (hm1 : m ≤ colorClassCount cls c α i) (hm2 : m ≤ colorClassCount cls c β i') :
    ∃ c' : V → Fin 3,
      (∀ γ : Fin 3, colorCount c' γ = colorCount c γ) ∧
      (∀ γ : Fin 3, ∀ j : Fin k,
        colorClassCount cls c' γ j =
          if j = i then
            if γ = α then colorClassCount cls c α i - m
            else if γ = β then colorClassCount cls c β i + m
            else colorClassCount cls c γ i
          else if j = i' then
            if γ = α then colorClassCount cls c α i' + m
            else if γ = β then colorClassCount cls c β i' - m
            else colorClassCount cls c γ i'
          else colorClassCount cls c γ j) ∧
      (∀ r : ℕ,
        (monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' : ℤ) -
          (monochromaticEdgeCount (completeMultipartite (r + 1) cls) c : ℤ) =
        ∑ t ∈ Finset.range m,
          threeColorSwapDiff r
            (colorClassCount cls c α i - t) (colorClassCount cls c β i + t)
            (colorClassCount cls c α i' + t) (colorClassCount cls c β i' - t)) := by
  obtain ⟨δ, hδα, hδβ, _⟩ := fin3_exists_third_color hαβ
  let a : Fin 3 → Fin k → ℕ := fun γ j ↦
    if j = i then
      if γ = α then colorClassCount cls c α i - m
      else if γ = β then colorClassCount cls c β i + m
      else colorClassCount cls c γ i
    else if j = i' then
      if γ = α then colorClassCount cls c α i' + m
      else if γ = β then colorClassCount cls c β i' - m
      else colorClassCount cls c γ i'
    else colorClassCount cls c γ j
  have ha_cls : ∀ j : Fin k, ∑ γ : Fin 3, a γ j = classSize cls j := fun j ↦ by
    rw [← sum_colorClassCount_over_colors cls c j,
      fin3_sum_three_colors hαβ hδα.symm hδβ.symm (fun γ ↦ a γ j),
      fin3_sum_three_colors hαβ hδα.symm hδβ.symm (fun γ ↦ colorClassCount cls c γ j)]
    by_cases hji : j = i
    · subst hji; simp only [a, ↓reduceIte, hαβ.symm, hδα, hδβ]; omega
    · by_cases hji' : j = i'
      · subst hji'; simp only [a, hji, ↓reduceIte, hαβ.symm, hδα, hδβ]; omega
      · simp only [a, hji, hji', ↓reduceIte]
  obtain ⟨c', hc'⟩ := exists_coloring_of_colorClassCount cls a ha_cls
  have hcol : ∀ γ : Fin 3, colorCount c' γ = colorCount c γ := fun γ ↦ by
    rw [← sum_colorClassCount_over_classes cls c' γ, ← sum_colorClassCount_over_classes cls c γ]
    simp only [hc']
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hii'.symm, Finset.mem_univ i'⟩),
      ← Finset.add_sum_erase _ (fun j ↦ colorClassCount cls c γ j) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ colorClassCount cls c γ j)
        (Finset.mem_erase.mpr ⟨hii'.symm, Finset.mem_univ i'⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase i', a γ j =
        ∑ j ∈ (Finset.univ.erase i).erase i', colorClassCount cls c γ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp only [Finset.mem_erase] at hj; simp [a, hj.1, hj.2.1]
    rw [hrest]
    by_cases hγα : γ = α
    · subst hγα; simp only [a, ↓reduceIte, hii'.symm]; omega
    · by_cases hγβ : γ = β
      · subst hγβ; simp only [a, ↓reduceIte, hii'.symm, hαβ.symm]; omega
      · simp only [a, ↓reduceIte, hii'.symm, hγα, hγβ]
  refine ⟨c', hcol, hc', fun r ↦ ?_⟩
  rw [monochromaticEdgeCount_completeMultipartite_int (Nat.succ_pos r) cls c',
    monochromaticEdgeCount_completeMultipartite_int (Nat.succ_pos r) cls c]
  simp only [hcol]
  have hdiff_color : ∀ γ : Fin 3,
      ∑ j : Fin k, ((colorClassCount cls c γ j).choose (r + 1) : ℤ) -
        ∑ j : Fin k, ((colorClassCount cls c' γ j).choose (r + 1) : ℤ) =
      (((colorClassCount cls c γ i).choose (r + 1) : ℤ) +
        ((colorClassCount cls c γ i').choose (r + 1) : ℤ)) -
      (((a γ i).choose (r + 1) : ℤ) + ((a γ i').choose (r + 1) : ℤ)) := fun γ ↦ by
    simp only [hc']
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hii'.symm, Finset.mem_univ i'⟩),
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_erase] at hj; simp [a, hj.1, hj.2.1]]
    ring
  have htot : (∑ γ : Fin 3, (((colorCount c γ).choose (r + 1) : ℤ) -
        ∑ j : Fin k, ((colorClassCount cls c' γ j).choose (r + 1) : ℤ))) -
      (∑ γ : Fin 3, (((colorCount c γ).choose (r + 1) : ℤ) -
        ∑ j : Fin k, ((colorClassCount cls c γ j).choose (r + 1) : ℤ))) =
      ∑ γ : Fin 3, (∑ j : Fin k, ((colorClassCount cls c γ j).choose (r + 1) : ℤ) -
        ∑ j : Fin k, ((colorClassCount cls c' γ j).choose (r + 1) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htot, fin3_sum_three_colors hαβ hδα.symm hδβ.symm, hdiff_color α, hdiff_color β,
    hdiff_color δ]
  simp only [a, ↓reduceIte, hii'.symm, hαβ.symm, hδα, hδβ]
  rw [multiSwap_sum_eq_choose_sub hm1 hm2]
  ring

/-- Realizes a total swap of all `colorClassCount cls c α i` vertices of color `α` in class `i`
with the same number of vertices of color `β` in class `i'` (`i ≠ i'`, `α ≠ β`), changing
`monochromaticEdgeCount` by `threeColorTotalSwapDiff`. -/
theorem exists_totalSwap_coloring {V : Type*} {k : ℕ} [Fintype V] (cls : V → Fin k)
    (c : V → Fin 3) {i i' : Fin k} (hii' : i ≠ i') {α β : Fin 3} (hαβ : α ≠ β)
    (hri_bip : colorClassCount cls c α i ≤ colorClassCount cls c β i') :
    ∃ c' : V → Fin 3,
      (∀ γ : Fin 3, colorCount c' γ = colorCount c γ) ∧
      colorClassCount cls c' α i = 0 ∧
      colorClassCount cls c' β i = colorClassCount cls c β i + colorClassCount cls c α i ∧
      colorClassCount cls c' α i' = colorClassCount cls c α i' + colorClassCount cls c α i ∧
      colorClassCount cls c' β i' = colorClassCount cls c β i' - colorClassCount cls c α i ∧
      (∀ j : Fin k, j ≠ i → j ≠ i' → ∀ γ : Fin 3,
        colorClassCount cls c' γ j = colorClassCount cls c γ j) ∧
      (∀ r : ℕ,
        (monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' : ℤ) -
          (monochromaticEdgeCount (completeMultipartite (r + 1) cls) c : ℤ) =
        threeColorTotalSwapDiff r
          (colorClassCount cls c α i) (colorClassCount cls c β i)
          (colorClassCount cls c α i') (colorClassCount cls c β i')) := by
  obtain ⟨c', hcol, hcnt, hdiff⟩ := exists_multiSwap_coloring cls c hii' hαβ le_rfl hri_bip
  refine ⟨c', hcol, ?_, ?_, ?_, ?_, ?_, fun r ↦ ?_⟩
  · simp [hcnt α i]
  · simp [hcnt β i, hαβ.symm]
  · simp [hcnt α i', hii'.symm]
  · simp [hcnt β i', hii'.symm, hαβ.symm]
  · intro j hji hji' γ; simp [hcnt γ j, hji, hji']
  · rw [hdiff r, multiSwap_sum_eq_choose_sub le_rfl hri_bip,
      threeColorTotalSwapDiff_eq_choose_sub hri_bip]
    simp [Nat.choose_zero_succ]

/-- Hypergraph-coloring formulation of Lemma 12 (non-strict): under `1 ≤ r_i ≤ b_{i'}` and
`b_{i'} < r_i + b_i ∨ b_{i'} < r_i + r_{i'}`, total swapping produces a 3-coloring with the same
global color counts and at most as many monochromatic edges. -/
theorem lemma_twelve_threeColor_totalSwap_le {V : Type*} {k r : ℕ} [Fintype V]
    (cls : V → Fin k) (c : V → Fin 3) {i i' : Fin k} (hii' : i ≠ i') {α β : Fin 3} (hαβ : α ≠ β)
    (hri_bip : colorClassCount cls c α i ≤ colorClassCount cls c β i')
    (hcond : colorClassCount cls c β i' <
        colorClassCount cls c α i + colorClassCount cls c β i ∨
      colorClassCount cls c β i' <
        colorClassCount cls c α i + colorClassCount cls c α i') :
    ∃ c' : V → Fin 3,
      (∀ γ : Fin 3, colorCount c' γ = colorCount c γ) ∧
      colorClassCount cls c' α i = 0 ∧
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' ≤
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c := by
  obtain ⟨c', hcol, h0, _, _, _, _, hdiff⟩ := exists_totalSwap_coloring cls c hii' hαβ hri_bip
  have hle := threeColor_totalSwap_le (r := r) hri_bip hcond
  have hd := hdiff r
  exact ⟨c', hcol, h0, by omega⟩

/-- Hypergraph-coloring formulation of Lemma 12 (strict): under `1 ≤ r`, `1 ≤ r_i ≤ b_{i'}`,
`b_{i'} < r_i + b_i ∨ b_{i'} < r_i + r_{i'}`, and `r + 1 ≤ r_i + b_i ∨ r + 1 ≤ r_i + r_{i'}`,
total swapping strictly reduces `monochromaticEdgeCount`. -/
theorem lemma_twelve_threeColor_totalSwap_lt {V : Type*} {k r : ℕ} [Fintype V]
    (hr : 1 ≤ r) (cls : V → Fin k) (c : V → Fin 3) {i i' : Fin k} (hii' : i ≠ i')
    {α β : Fin 3} (hαβ : α ≠ β) (hri : 1 ≤ colorClassCount cls c α i)
    (hri_bip : colorClassCount cls c α i ≤ colorClassCount cls c β i')
    (hcond : colorClassCount cls c β i' <
        colorClassCount cls c α i + colorClassCount cls c β i ∨
      colorClassCount cls c β i' <
        colorClassCount cls c α i + colorClassCount cls c α i')
    (hbig : r + 1 ≤ colorClassCount cls c α i + colorClassCount cls c β i ∨
      r + 1 ≤ colorClassCount cls c α i + colorClassCount cls c α i') :
    ∃ c' : V → Fin 3,
      (∀ γ : Fin 3, colorCount c' γ = colorCount c γ) ∧
      colorClassCount cls c' α i = 0 ∧
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' <
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c := by
  obtain ⟨c', hcol, h0, _, _, _, _, hdiff⟩ := exists_totalSwap_coloring cls c hii' hαβ hri_bip
  have hlt := threeColor_totalSwap_lt hr hri hri_bip hcond hbig
  have hd := hdiff r
  exact ⟨c', hcol, h0, by omega⟩

/-- Quadruple condition for minimizing 3-colorings: on two distinct classes `i ≠ i'` and distinct
colors `α ≠ β` with `r_i + b_i = n ≥ r + 1`, `r_i ≥ 1`, and `b_{i'} ≥ 1`, any global minimizer
satisfies `(r_i ≤ b_{i'} → r_i + b_i ≤ b_{i'})` and
`(b_{i'} ≤ r_i → r + 1 ≤ b_i + b_{i'} → b_i + b_{i'} ≤ r_i)`. -/
theorem quadruple_condition_of_isMin {V : Type*} {k n r : ℕ} [Fintype V]
    (hr : 1 ≤ r) (hn : r + 1 ≤ n) (cls : V → Fin k) (c : V → Fin 3)
    (hmin : ∀ c' : V → Fin 3,
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c ≤
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c')
    {i i' : Fin k} (hii' : i ≠ i') {α β : Fin 3} (hαβ : α ≠ β)
    (hri : 1 ≤ colorClassCount cls c α i)
    (hsum : colorClassCount cls c α i + colorClassCount cls c β i = n)
    (hbip : 1 ≤ colorClassCount cls c β i') :
    (colorClassCount cls c α i ≤ colorClassCount cls c β i' →
      colorClassCount cls c α i + colorClassCount cls c β i ≤ colorClassCount cls c β i') ∧
    (colorClassCount cls c β i' ≤ colorClassCount cls c α i →
      r + 1 ≤ colorClassCount cls c β i + colorClassCount cls c β i' →
      colorClassCount cls c β i + colorClassCount cls c β i' ≤ colorClassCount cls c α i) := by
  refine ⟨fun hle ↦ by_contra fun hlt ↦ ?_, fun hle hbig ↦ by_contra fun hlt ↦ ?_⟩
  · obtain ⟨c', _, _, hltM⟩ := lemma_twelve_threeColor_totalSwap_lt hr cls c hii' hαβ hri hle
      (Or.inl (by omega)) (Or.inl (by omega))
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hltM (hmin c'))
  · obtain ⟨c', _, _, hltM⟩ := lemma_twelve_threeColor_totalSwap_lt hr cls c hii'.symm hαβ.symm
      hbip hle (Or.inr (by omega)) (Or.inr (by omega))
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hltM (hmin c'))

/-- Exact monochromatic-edge difference when recoloring an entire monochromatic `μ`-class `i_m` of
size `n` into color `ν` (`μ ≠ ν`). -/
theorem recolor_monoClass_monochromaticEdgeCount_sub {V : Type*} {k n r : ℕ} [Fintype V]
    (cls : V → Fin k) (c : V → Fin 3) {i_m : Fin k} {μ ν : Fin 3}
    (hμν : μ ≠ ν) (hsize : classSize cls i_m = n) (hmono : colorClassCount cls c μ i_m = n) :
    let c' : V → Fin 3 := fun v ↦ if cls v = i_m then ν else c v
    (∀ γ : Fin 3, ∀ j : Fin k,
      colorClassCount cls c' γ j =
        if j = i_m then (if γ = ν then n else 0) else colorClassCount cls c γ j) ∧
    (monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' : ℤ) -
      (monochromaticEdgeCount (completeMultipartite (r + 1) cls) c : ℤ) =
      ((((colorCount c μ - n).choose (r + 1) : ℤ) +
        ((colorCount c ν + n).choose (r + 1) : ℤ)) -
      (((colorCount c μ).choose (r + 1) : ℤ) + ((colorCount c ν).choose (r + 1) : ℤ))) := by
  intro c'
  obtain ⟨δ, hδμ, hδν, _⟩ := fin3_exists_third_color hμν
  have hc_im : ∀ γ : Fin 3, colorClassCount cls c γ i_m = if γ = μ then n else 0 := fun γ ↦ by
    by_cases hγ : γ = μ
    · subst hγ; simp [hmono]
    · simp only [hγ, ↓reduceIte]
      have hsum := sum_colorClassCount_over_colors cls c i_m
      rw [hsize, ← Finset.add_sum_erase _ _ (Finset.mem_univ μ),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hγ, Finset.mem_univ γ⟩), hmono] at hsum
      omega
  have hc'_cnt : ∀ γ : Fin 3, ∀ j : Fin k,
      colorClassCount cls c' γ j =
        if j = i_m then (if γ = ν then n else 0) else colorClassCount cls c γ j := fun γ j ↦ by
    by_cases hj : j = i_m
    · subst hj
      by_cases hγ : γ = ν
      · subst hγ
        simp only [↓reduceIte, colorClassCount_def, c', ← hsize, classSize_def]
        refine congrArg Finset.card ?_
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
      · simp only [↓reduceIte, hγ, colorClassCount_def, c', Finset.card_eq_zero,
          Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
        rintro v ⟨hv, hcv⟩; simp only [hv, ↓reduceIte] at hcv; exact hγ hcv.symm
    · simp only [hj, ↓reduceIte, colorClassCount_def, c']
      refine congrArg Finset.card ?_
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hv, hc⟩ ↦ ⟨hv, by simpa [hv, hj] using hc⟩,
        fun ⟨hv, hc⟩ ↦ ⟨hv, by simpa [hv, hj] using hc⟩⟩
  have hc'_col : ∀ γ : Fin 3, colorCount c' γ =
      if γ = μ then colorCount c μ - n
      else if γ = ν then colorCount c ν + n
      else colorCount c γ := fun γ ↦ by
    have heq_c : colorCount c γ =
        colorClassCount cls c γ i_m +
          ∑ j ∈ Finset.univ.erase i_m, colorClassCount cls c γ j := by
      rw [← sum_colorClassCount_over_classes cls c γ,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i_m)]
    have heq_c' : colorCount c' γ =
        colorClassCount cls c' γ i_m +
          ∑ j ∈ Finset.univ.erase i_m, colorClassCount cls c' γ j := by
      rw [← sum_colorClassCount_over_classes cls c' γ,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i_m)]
    have hrest : ∑ j ∈ Finset.univ.erase i_m, colorClassCount cls c' γ j =
        ∑ j ∈ Finset.univ.erase i_m, colorClassCount cls c γ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [hc'_cnt, (Finset.mem_erase.mp hj).1]
    rw [heq_c', hrest, hc'_cnt γ i_m]
    by_cases h1 : γ = μ
    · subst h1
      rw [hc_im γ] at heq_c
      simp only [↓reduceIte, hμν] at heq_c ⊢
      omega
    · by_cases h2 : γ = ν
      · subst h2
        rw [hc_im γ] at heq_c
        simp only [h1, ↓reduceIte] at heq_c ⊢
        omega
      · rw [hc_im γ] at heq_c
        simp only [h1, h2, ↓reduceIte] at heq_c ⊢
        omega
  refine ⟨hc'_cnt, ?_⟩
  rw [monochromaticEdgeCount_completeMultipartite_int (Nat.succ_pos r) cls c',
    monochromaticEdgeCount_completeMultipartite_int (Nat.succ_pos r) cls c]
  have hsum_cls : ∑ γ : Fin 3, ∑ j : Fin k, ((colorClassCount cls c' γ j).choose (r + 1) : ℤ) =
      ∑ γ : Fin 3, ∑ j : Fin k, ((colorClassCount cls c γ j).choose (r + 1) : ℤ) := by
    have hswap : ∀ g : V → Fin 3,
        ∑ γ : Fin 3, ∑ j : Fin k, ((colorClassCount cls g γ j).choose (r + 1) : ℤ) =
        ∑ j : Fin k, ∑ γ : Fin 3, ((colorClassCount cls g γ j).choose (r + 1) : ℤ) :=
      fun _ ↦ Finset.sum_comm
    rw [hswap c', hswap c]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i_m
    · subst hj
      rw [fin3_sum_three_colors hμν hδμ.symm hδν.symm,
        fin3_sum_three_colors hμν hδμ.symm hδν.symm
          (fun γ ↦ ((colorClassCount cls c γ j).choose (r + 1) : ℤ))]
      simp only [hc'_cnt _ j, hc_im, ↓reduceIte, hμν, hμν.symm, hδμ, hδν]; ring
    · exact Finset.sum_congr rfl fun γ _ ↦ by simp [hc'_cnt, hj]
  have htot : (∑ γ : Fin 3, (((colorCount c' γ).choose (r + 1) : ℤ) -
        ∑ j : Fin k, ((colorClassCount cls c' γ j).choose (r + 1) : ℤ))) -
      (∑ γ : Fin 3, (((colorCount c γ).choose (r + 1) : ℤ) -
        ∑ j : Fin k, ((colorClassCount cls c γ j).choose (r + 1) : ℤ))) =
      (∑ γ : Fin 3, ((colorCount c' γ).choose (r + 1) : ℤ)) -
        (∑ γ : Fin 3, ((colorCount c γ).choose (r + 1) : ℤ)) := by
    simp only [Finset.sum_sub_distrib, hsum_cls]; ring
  rw [htot, fin3_sum_three_colors hμν hδμ.symm hδν.symm,
    fin3_sum_three_colors hμν hδμ.symm hδν.symm (fun γ ↦ ((colorCount c γ).choose (r + 1) : ℤ))]
  simp only [hc'_col, ↓reduceIte, hμν.symm, hδμ, hδν]; ring

end HypergraphSwapLemmas

/-! ## Pairwise-Disjoint Canonical-Form Reduction -/

section CanonicalReduction

/-- A 3-coloring `c` satisfies `NoTwoCommonColors cls c` if any two distinct vertex classes have at
most one color in common (equivalently, no two distinct classes both contain two distinct colors).
This characterizes the canonical forms $F_1, F_2, F_3, F_4, F_5$. -/
def NoTwoCommonColors {V : Type*} {k : ℕ} [Fintype V] (cls : V → Fin k) (c : V → Fin 3) : Prop :=
  ∀ i i' : Fin k, i ≠ i' → ∀ α β : Fin 3, α ≠ β →
    ¬(1 ≤ colorClassCount cls c α i ∧ 1 ≤ colorClassCount cls c β i ∧
      1 ≤ colorClassCount cls c α i' ∧ 1 ≤ colorClassCount cls c β i')

/-- Definitional unfolding of `NoTwoCommonColors`. -/
theorem noTwoCommonColors_def {V : Type*} {k : ℕ} [Fintype V] (cls : V → Fin k) (c : V → Fin 3) :
    NoTwoCommonColors cls c ↔
      ∀ i i' : Fin k, i ≠ i' → ∀ α β : Fin 3, α ≠ β →
        ¬(1 ≤ colorClassCount cls c α i ∧ 1 ≤ colorClassCount cls c β i ∧
          1 ≤ colorClassCount cls c α i' ∧ 1 ≤ colorClassCount cls c β i') :=
  Iff.rfl

private def supportCard {V : Type*} {k : ℕ} [Fintype V] (cls : V → Fin k) (c : V → Fin 3) : ℕ :=
  #(Finset.univ.filter (fun p : Fin k × Fin 3 ↦ 1 ≤ colorClassCount cls c p.2 p.1))

private noncomputable def polyCount {V : Type*} {k : ℕ}
    (cls : V → Fin k) (c : V → Fin 3) : ℕ := by
  classical exact #(Finset.univ.filter (fun i : Fin k ↦ IsPolychromaticClass cls c i))

private lemma swap_step_iter_le {r ri bi rip bip : ℕ}
    (h0 : threeColorSwapDiff r ri bi rip bip ≤ 0) :
    ∀ t : ℕ,
      threeColorSwapDiff r (ri - t) (bi + t) (rip + t) (bip - t) ≤ 0 := by
  intro t; induction t with
  | zero => simpa using h0
  | succ t ih =>
    have h := threeColor_swap_step_le ih
    simpa [Nat.sub_sub, add_assoc] using h

private lemma not_isMonochromaticClass_of_two_pos {V : Type*} {k : ℕ} [Fintype V]
    (cls : V → Fin k) (c : V → Fin 3) {i : Fin k} {α β : Fin 3} (hαβ : α ≠ β)
    (hα : 1 ≤ colorClassCount cls c α i) (hβ : 1 ≤ colorClassCount cls c β i) :
    ¬ IsMonochromaticClass cls c i := fun hm ↦
  hαβ ((isMonochromaticClass_iff_atMostOnePos cls c i).mp hm α β hα hβ)

private lemma one_step_reduce_support {V : Type*} {k n r : ℕ} [Fintype V]
    (hr : 2 ≤ r) (hn : r + 1 ≤ n) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    (c : V → Fin 3) (hnot : ¬ NoTwoCommonColors cls c) :
    ∃ c' : V → Fin 3,
      (∀ γ : Fin 3, colorCount c' γ = colorCount c γ) ∧
      supportCard cls c' < supportCard cls c ∧
      polyCount cls c' ≤ polyCount cls c ∧
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' ≤
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c ∧
      (polyCount cls c' < polyCount cls c →
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' <
          monochromaticEdgeCount (completeMultipartite (r + 1) cls) c) := by
  classical
  rw [noTwoCommonColors_def] at hnot
  push Not at hnot
  obtain ⟨i, i', hii', α₀, β₀, hαβ₀, h1₀, h2₀, h3₀, h4₀⟩ := hnot
  have hex_dir : ∃ α β : Fin 3, α ≠ β ∧
      1 ≤ colorClassCount cls c α i ∧ 1 ≤ colorClassCount cls c β i ∧
      1 ≤ colorClassCount cls c α i' ∧ 1 ≤ colorClassCount cls c β i' ∧
      threeColorSwapDiff r (colorClassCount cls c α i) (colorClassCount cls c β i)
        (colorClassCount cls c α i') (colorClassCount cls c β i') ≤ 0 := by
    rcases le_total
      (threeColorSwapDiff r (colorClassCount cls c α₀ i) (colorClassCount cls c β₀ i)
        (colorClassCount cls c α₀ i') (colorClassCount cls c β₀ i')) 0 with hle | hge
    · exact ⟨α₀, β₀, hαβ₀, h1₀, h2₀, h3₀, h4₀, hle⟩
    · exact ⟨β₀, α₀, hαβ₀.symm, h2₀, h1₀, h4₀, h3₀, threeColor_swap_reverse_le hge⟩
  obtain ⟨α, β, hαβ, hri, hbi, hrip, hbip, hstep0⟩ := hex_dir
  obtain ⟨δ, hδα, hδβ, h3col⟩ := fin3_exists_third_color hαβ
  set ri := colorClassCount cls c α i
  set bi := colorClassCount cls c β i
  set rip := colorClassCount cls c α i'
  set bip := colorClassCount cls c β i'
  let m := min ri bip
  have hm_pos : 1 ≤ m := le_min hri hbip
  have hm_ri : m ≤ ri := min_le_left _ _
  have hm_bip : m ≤ bip := min_le_right _ _
  obtain ⟨c', hcol, hcnt, hdiff⟩ := exists_multiSwap_coloring cls c hii' hαβ hm_ri hm_bip
  have hsupp_sub :
      Finset.univ.filter (fun p : Fin k × Fin 3 ↦ 1 ≤ colorClassCount cls c' p.2 p.1) ⊂
        Finset.univ.filter (fun p : Fin k × Fin 3 ↦ 1 ≤ colorClassCount cls c p.2 p.1) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun ⟨j, γ⟩ hp ↦ ?_, fun hEq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hcnt γ j] at hp
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte] at hp
        rcases h3col γ with rfl | rfl | rfl
        · exact hri
        · exact hbi
        · simpa [hδα, hδβ] using hp
      · by_cases hji' : j = i'
        · subst hji'; simp only [hji, ↓reduceIte] at hp
          rcases h3col γ with rfl | rfl | rfl
          · exact hrip
          · exact hbip
          · simpa [hδα, hδβ] using hp
        · simpa [hji, hji'] using hp
    · rcases min_choice ri bip with hm_eq | hm_eq
      · have hmem : (i, α) ∈ Finset.univ.filter
            (fun p : Fin k × Fin 3 ↦ 1 ≤ colorClassCount cls c p.2 p.1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hri
        rw [← hEq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcnt α i, ↓reduceIte] at hmem
        change 1 ≤ ri - m at hmem; omega
      · have hmem : (i', β) ∈ Finset.univ.filter
            (fun p : Fin k × Fin 3 ↦ 1 ≤ colorClassCount cls c p.2 p.1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hbip
        rw [← hEq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcnt β i', hii'.symm,
          hαβ.symm, ↓reduceIte] at hmem
        change 1 ≤ bip - m at hmem; omega
  have hmono_other : ∀ j : Fin k, j ≠ i → j ≠ i' →
      (IsMonochromaticClass cls c' j ↔ IsMonochromaticClass cls c j) := fun j hji hji' ↦ by
    simp only [isMonochromaticClass_iff_atMostOnePos]
    have hj_eq : ∀ γ, colorClassCount cls c' γ j = colorClassCount cls c γ j := fun γ ↦ by
      simp [hcnt γ j, hji, hji']
    simp [hj_eq]
  have hpoly_sub : Finset.univ.filter (fun j : Fin k ↦ IsPolychromaticClass cls c' j) ⊆
      Finset.univ.filter (fun j : Fin k ↦ IsPolychromaticClass cls c j) := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPolychromaticClass_def] at hj ⊢
    by_cases hji : j = i
    · subst hji; exact not_isMonochromaticClass_of_two_pos cls c hαβ hri hbi
    · by_cases hji' : j = i'
      · subst hji'; exact not_isMonochromaticClass_of_two_pos cls c hαβ hrip hbip
      · exact fun hm ↦ hj ((hmono_other j hji hji').mpr hm)
  have hpoly_eq : ∀ g : V → Fin 3,
      polyCount cls g = #(Finset.univ.filter (fun j : Fin k ↦ IsPolychromaticClass cls g j)) := by
    intro g; simp [polyCount]
  have hsum_le : ∑ t ∈ Finset.range m,
      threeColorSwapDiff r (ri - t) (bi + t) (rip + t) (bip - t) ≤ 0 :=
    Finset.sum_nonpos fun t _ ↦ swap_step_iter_le hstep0 t
  have hsum_i := sum_colorClassCount_over_colors cls c i
  rw [hbal i, fin3_sum_three_colors hαβ hδα.symm hδβ.symm] at hsum_i
  have hsum_i' := sum_colorClassCount_over_colors cls c i'
  rw [hbal i', fin3_sum_three_colors hαβ hδα.symm hδβ.symm] at hsum_i'
  refine ⟨c', hcol, Finset.card_lt_card hsupp_sub, ?_, ?_, fun hplt ↦ ?_⟩
  · rw [hpoly_eq c', hpoly_eq c]; exact Finset.card_le_card hpoly_sub
  · have hd := hdiff r; change _ - _ = ∑ t ∈ Finset.range m,
      threeColorSwapDiff r (ri - t) (bi + t) (rip + t) (bip - t) at hd; omega
  · have hne_set : Finset.univ.filter (fun j : Fin k ↦ IsPolychromaticClass cls c' j) ≠
        Finset.univ.filter (fun j : Fin k ↦ IsPolychromaticClass cls c j) := fun hEq ↦ by
      rw [hpoly_eq c', hpoly_eq c, hEq] at hplt; exact Nat.lt_irrefl _ hplt
    have hss : Finset.univ.filter (fun j : Fin k ↦ IsPolychromaticClass cls c' j) ⊂
        Finset.univ.filter (fun j : Fin k ↦ IsPolychromaticClass cls c j) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hpoly_sub, hne_set⟩
    obtain ⟨j₀, hj₀_c, hj₀_nc'⟩ := Finset.exists_of_ssubset hss
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPolychromaticClass_def,
      not_not] at hj₀_c hj₀_nc'
    have hj₀_cases : j₀ = i ∨ j₀ = i' := by
      by_contra hneither; push Not at hneither
      exact hj₀_c ((hmono_other j₀ hneither.1 hneither.2).mp hj₀_nc')
    have hlast_lt : threeColorSwapDiff r (ri - (m - 1)) (bi + (m - 1))
        (rip + (m - 1)) (bip - (m - 1)) < 0 := by
      rcases hj₀_cases with rfl | rfl
      · have hβ_pos : 0 < colorClassCount cls c' β j₀ := by
          simp only [hcnt β j₀, ↓reduceIte, hαβ.symm]; omega
        have hα_zero : ri - m = 0 := by
          by_contra hpos
          exact hαβ ((isMonochromaticClass_iff_atMostOnePos cls c' j₀).mp hj₀_nc' α β
            (by simp only [hcnt α j₀, ↓reduceIte]; change 0 < ri - m; omega) hβ_pos)
        have hδ_zero : colorClassCount cls c δ j₀ = 0 := by
          by_contra hpos
          exact hδβ ((isMonochromaticClass_iff_atMostOnePos cls c' j₀).mp hj₀_nc' δ β
            (by simp only [hcnt δ j₀, ↓reduceIte, hδα, hδβ]; omega) hβ_pos)
        have hm_eq_ri : m = ri := by omega
        have hri_bi : ri + bi = n := by change ri + bi + _ = n at hsum_i; omega
        exact threeColor_swap_create_mono_left_lt hr hn (by omega) (by omega) (by omega)
          (by omega) (by change rip + bip + _ = n at hsum_i'; omega)
      · have hα_pos : 0 < colorClassCount cls c' α j₀ := by
          simp only [hcnt α j₀, hii'.symm, ↓reduceIte]; omega
        have hβ_zero : bip - m = 0 := by
          by_contra hpos
          exact hαβ.symm ((isMonochromaticClass_iff_atMostOnePos cls c' j₀).mp hj₀_nc' β α
            (by simp only [hcnt β j₀, hii'.symm, hαβ.symm, ↓reduceIte]; change 0 < bip - m; omega)
            hα_pos)
        have hδ_zero : colorClassCount cls c δ j₀ = 0 := by
          by_contra hpos
          exact hδα ((isMonochromaticClass_iff_atMostOnePos cls c' j₀).mp hj₀_nc' δ α
            (by simp only [hcnt δ j₀, hii'.symm, hδα, hδβ, ↓reduceIte]; omega) hα_pos)
        have hm_eq_bip : m = bip := by omega
        have hrip_bip : rip + bip = n := by change rip + bip + _ = n at hsum_i'; omega
        exact threeColor_swap_create_mono_lt hr hn (by omega)
          (by change ri + bi + _ = n at hsum_i; omega) (by omega) (by omega) (by omega)
    have hsum_lt : ∑ t ∈ Finset.range m,
        threeColorSwapDiff r (ri - t) (bi + t) (rip + t) (bip - t) < 0 := by
      have h0_lt : ∑ t ∈ Finset.range m,
          threeColorSwapDiff r (ri - t) (bi + t) (rip + t) (bip - t) <
          ∑ _t ∈ Finset.range m, (0 : ℤ) :=
        Finset.sum_lt_sum (fun t _ ↦ swap_step_iter_le hstep0 t)
          ⟨m - 1, Finset.mem_range.mpr (by omega), hlast_lt⟩
      simpa using h0_lt
    have hd := hdiff r; change _ - _ = ∑ t ∈ Finset.range m,
      threeColorSwapDiff r (ri - t) (bi + t) (rip + t) (bip - t) at hd; omega

private lemma exists_noTwoCommonColors_aux {V : Type*} {k n r : ℕ} [Fintype V]
    (hr : 2 ≤ r) (hn : r + 1 ≤ n) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n) :
    ∀ S : ℕ, ∀ c : V → Fin 3, supportCard cls c ≤ S →
      ∃ c' : V → Fin 3,
        NoTwoCommonColors cls c' ∧
        (∀ γ : Fin 3, colorCount c' γ = colorCount c γ) ∧
        polyCount cls c' ≤ polyCount cls c ∧
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' ≤
          monochromaticEdgeCount (completeMultipartite (r + 1) cls) c ∧
        (polyCount cls c' < polyCount cls c →
          monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' <
            monochromaticEdgeCount (completeMultipartite (r + 1) cls) c) := by
  classical
  intro S; induction S with
  | zero =>
    intro c hS
    by_cases hok : NoTwoCommonColors cls c
    · exact ⟨c, hok, fun _ ↦ rfl, le_rfl, le_rfl, fun h ↦ absurd h (Nat.lt_irrefl _)⟩
    · obtain ⟨c₁, _, hlt, _, _, _⟩ := one_step_reduce_support hr hn cls hbal c hok
      omega
  | succ S ih =>
    intro c hS
    by_cases hok : NoTwoCommonColors cls c
    · exact ⟨c, hok, fun _ ↦ rfl, le_rfl, le_rfl, fun h ↦ absurd h (Nat.lt_irrefl _)⟩
    · obtain ⟨c₁, hcol₁, hsupp₁, hpoly₁, hM₁, hstrict₁⟩ :=
        one_step_reduce_support hr hn cls hbal c hok
      obtain ⟨c₂, hok₂, hcol₂, hpoly₂, hM₂, hstrict₂⟩ := ih c₁ (by omega)
      refine ⟨c₂, hok₂, fun γ ↦ (hcol₂ γ).trans (hcol₁ γ), le_trans hpoly₂ hpoly₁,
        le_trans hM₂ hM₁, fun hplt ↦ ?_⟩
      rcases lt_or_eq_of_le hpoly₂ with hlt₂ | heq₂
      · exact lt_of_lt_of_le (hstrict₂ hlt₂) hM₁
      · exact lt_of_le_of_lt hM₂ (hstrict₁ (by omega))

/-- Every 3-coloring `c` of a balanced complete `k`-partite `(r + 1)`-uniform hypergraph (`2 ≤ r`,
`r + 1 ≤ n`) can be reduced via swaps to a canonical coloring `c'` satisfying
`NoTwoCommonColors cls c'` with the same global color counts and at most as many monochromatic
edges; moreover, if `¬ NoTwoCommonColors cls c` and `c'` has at most one polychromatic class, the
monochromatic edge count strictly decreases. -/
theorem exists_noTwoCommonColors_le {V : Type*} {k n r : ℕ} [Fintype V]
    (hr : 2 ≤ r) (hn : r + 1 ≤ n) (cls : V → Fin k) (hbal : ∀ i, classSize cls i = n)
    (c : V → Fin 3) :
    ∃ c' : V → Fin 3,
      NoTwoCommonColors cls c' ∧
      (∀ γ : Fin 3, colorCount c' γ = colorCount c γ) ∧
      monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' ≤
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c ∧
      (¬ NoTwoCommonColors cls c →
        (∃ i₀ : Fin k, ∀ j : Fin k, j ≠ i₀ → IsMonochromaticClass cls c' j) →
        monochromaticEdgeCount (completeMultipartite (r + 1) cls) c' <
          monochromaticEdgeCount (completeMultipartite (r + 1) cls) c) := by
  classical
  obtain ⟨c', hok, hcol, _, hM, hstrict⟩ :=
    exists_noTwoCommonColors_aux hr hn cls hbal (supportCard cls c) c le_rfl
  have hpoly_eq : ∀ g : V → Fin 3,
      polyCount cls g = #(Finset.univ.filter (fun j : Fin k ↦ IsPolychromaticClass cls g j)) := by
    intro g; simp [polyCount]
  refine ⟨c', hok, hcol, hM, fun hnot ⟨i₀, hmono'⟩ ↦ hstrict ?_⟩
  have hle1 : polyCount cls c' ≤ 1 := by
    rw [hpoly_eq c']
    have hsub : Finset.univ.filter (fun j : Fin k ↦ IsPolychromaticClass cls c' j) ⊆ {i₀} :=
      fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPolychromaticClass_def] at hj
        exact Finset.mem_singleton.mpr (by_contra fun hne ↦ hj (hmono' j hne))
    exact le_trans (Finset.card_le_card hsub) (Finset.card_singleton i₀).le
  have hge2 : 2 ≤ polyCount cls c := by
    rw [hpoly_eq c]
    rw [noTwoCommonColors_def] at hnot; push Not at hnot
    obtain ⟨i, i', hii', α, β, hαβ, h1, h2, h3, h4⟩ := hnot
    refine Finset.one_lt_card.mpr ⟨i, ?_, i', ?_, hii'⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPolychromaticClass_def]
      exact not_isMonochromaticClass_of_two_pos cls c hαβ h1 h2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPolychromaticClass_def]
      exact not_isMonochromaticClass_of_two_pos cls c hαβ h3 h4
  omega

/-- Counterexample on `balancedCompleteMultipartite 5 4 4` (`k = 5 ≥ 3`, `n = 4 ≥ r + 1 = 4` with
`r = 3 ≥ 2`) showing that in the second quadruple condition (`b_{i'} ≤ r_i → b_i + b_{i'} ≤ r_i`),
the hypothesis `r + 1 ≤ b_i + b_{i'}` cannot be omitted: the `NoTwoCommonColors` coloring with
per-class counts `(4, 0, 0)`, `(0, 4, 0)`, `(0, 0, 4)`, `(2, 2, 0)`, `(0, 1, 3)` achieves the
global minimum `82` of `monochromaticEdgeCount`, satisfies `r₃ = 2 ≥ 1`, `b₃ = 2 ≥ 1`,
`r₃ + b₃ = 4`, `r₄ = 0`, `b₄ = 1 ≥ 1`, and `b₄ ≤ r₃`, yet `b₃ + b₄ = 3 > 2 = r₃`. -/
theorem quadruple_condition_counterexample :
    2 ≤ 3 ∧ 3 + 1 ≤ 4 ∧ 3 ≤ 5 ∧
    ∃ c : Fin 5 × Fin 4 → Fin 3,
      NoTwoCommonColors Prod.fst c ∧
      monochromaticEdgeCount (balancedCompleteMultipartite 5 4 4) c = 82 ∧
      (∀ c' : Fin 5 × Fin 4 → Fin 3,
        monochromaticEdgeCount (balancedCompleteMultipartite 5 4 4) c ≤
          monochromaticEdgeCount (balancedCompleteMultipartite 5 4 4) c') ∧
      1 ≤ colorClassCount Prod.fst c 0 3 ∧
      1 ≤ colorClassCount Prod.fst c 1 3 ∧
      colorClassCount Prod.fst c 0 3 + colorClassCount Prod.fst c 1 3 = 4 ∧
      colorClassCount Prod.fst c 0 4 = 0 ∧
      1 ≤ colorClassCount Prod.fst c 1 4 ∧
      colorClassCount Prod.fst c 1 4 ≤ colorClassCount Prod.fst c 0 3 ∧
      ¬(colorClassCount Prod.fst c 1 3 + colorClassCount Prod.fst c 1 4 ≤
        colorClassCount Prod.fst c 0 3) := by
  let c : Fin 5 × Fin 4 → Fin 3 := fun p ↦
    match p.1.val with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => if p.2.val < 2 then 0 else 1
    | _ => if p.2.val < 1 then 1 else 2
  have hmc : monochromaticEdgeCount (balancedCompleteMultipartite 5 4 4) c = 82 := by
    rw [monochromaticEdgeCount_balanced_three (by decide : 1 ≤ 4)]
    have hc0 : colorCount c 0 = 6 := by decide
    have hc1 : colorCount c 1 = 7 := by decide
    have hc2 : colorCount c 2 = 7 := by decide
    rw [hc0, hc1, hc2]
    decide
  have hno : NoTwoCommonColors Prod.fst c := by
    rw [noTwoCommonColors_def]
    decide
  have hmin : ∀ c' : Fin 5 × Fin 4 → Fin 3,
      monochromaticEdgeCount (balancedCompleteMultipartite 5 4 4) c ≤
        monochromaticEdgeCount (balancedCompleteMultipartite 5 4 4) c' := by
    intro c'
    rw [hmc, monochromaticEdgeCount_balanced_three (by decide : 1 ≤ 4)]
    have h4 : ∀ x : Fin 5, 4 * x.val.choose 4 ≤ x.val := by decide
    have hdiv : ∀ γ : Fin 3,
        ∑ i : Fin 5, (colorClassCount Prod.fst c' γ i).choose 4 ≤ colorCount c' γ / 4 := by
      intro γ
      have hmul : 4 * ∑ i : Fin 5, (colorClassCount Prod.fst c' γ i).choose 4 ≤
          ∑ i : Fin 5, colorClassCount Prod.fst c' γ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle := colorClassCount_le_classSize Prod.fst c' γ i
        rw [classSize_prod_fst 5 4 i] at hle
        exact h4 ⟨colorClassCount Prod.fst c' γ i, by omega⟩
      rw [sum_colorClassCount_over_classes Prod.fst c' γ] at hmul
      omega
    have htot : colorCount c' 0 + colorCount c' 1 + colorCount c' 2 = 20 := by
      have hs := sum_colorCount_eq_card c'
      rw [Fin.sum_univ_three, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hs
      omega
    have htri : ∀ a b : Fin 21, a.val + b.val ≤ 20 →
        82 ≤ (a.val.choose 4 - a.val / 4) + (b.val.choose 4 - b.val / 4) +
          ((20 - a.val - b.val).choose 4 - (20 - a.val - b.val) / 4) := by
      decide
    have h0 := hdiv 0; have h1 := hdiv 1; have h2 := hdiv 2
    have hc2_eq : colorCount c' 2 = 20 - colorCount c' 0 - colorCount c' 1 := by omega
    have hb := htri ⟨colorCount c' 0, by omega⟩ ⟨colorCount c' 1, by omega⟩
      (show colorCount c' 0 + colorCount c' 1 ≤ 20 by omega)
    dsimp only at hb
    rw [← hc2_eq] at hb
    omega
  exact ⟨by decide, by decide, by decide, c, hno, hmc, hmin, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

end CanonicalReduction

end Papers.arxiv_2107_09450
