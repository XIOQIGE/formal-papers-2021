module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Teeradej Kittipassorn and Boonpipop Sirirojrattana, "Monochromatic Edges in Complete Multipartite
Hypergraphs", arXiv:2107.09450v1 (2021-07-20), https://arxiv.org/abs/2107.09450. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2107_09450.Defs

import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_2107_09450.Binomial

/-!
# Extremal `2`-Colorings of Unbalanced Complete Tripartite `3`-Uniform Hypergraphs

Complete classification of `2`-colorings minimizing the number of monochromatic edges in an
unbalanced complete tripartite `3`-uniform hypergraph with class sizes $1 \le n_1 \le n_2 \le n_3$
and $n_3 \ge 3$, together with the two-vertex swap lemmas, exact threshold analysis, concrete
specializations, and counterexamples to statement discrepancies in the source theorem.

## Main declarations

- **Cubic identity & swap lemmas**: `tripartiteObj`,
  `two_mul_monochromaticEdgeCount_tripartite_int`, `tripartiteSwapDiff`,
  `swap_monochromaticEdgeCount_eq_tripartiteSwapDiff`, `tripartite_swap_step_lt`,
  `tripartite_swap_reverse_lt`, `lemma_eight_swap_step_lt`, `lemma_nine_swap_reverse_lt`.
- **Threshold quantities**: `thm2Num`, `thm2Den`, `thm2Threshold`, `thm2RedCount`,
  `thm2Num_eq_pos_form`, `thm2Den_eq`, `thm2_delta_F8`, `thm2Threshold_le_half`, `thm2RedCount_le`,
  `thm2RedCount_succ_le`.
- **Repaired extremal classification**: `IsThm2TargetCounts`, `IsThm2Extremal`,
  `isThm2Extremal_iff_exists_coloringEquiv`, `theorem_two_isMin_iff`,
  `theorem_two_tripartite_isMin_iff`, `theorem_two_two_n_n_succ`.
- **Statement discrepancy counterexamples**: `thm2_erratum_negative_count`,
  `thm2_erratum_nonuniqueness`, `thm2_erratum_class_perm`.

## Source correspondence

Formalizes Theorem 2 (`\label{thm:2}`, lines 107–113) and Section 4 (`\label{sec:thm:2}`,
lines 294–802) of Teeradej Kittipassorn and Boonpipop Sirirojrattana, *Monochromatic Edges in
Complete Multipartite Hypergraphs*, `arXiv:2107.09450v1`
(`main.tex`):
- Lemma 8 (line 307): `tripartite_swap_step_lt`, `lemma_eight_swap_step_lt`.
- Lemma 9 (line 320): `tripartite_swap_reverse_lt`, `lemma_nine_swap_reverse_lt`.
- Theorem 2 (`\label{thm:2}`, lines 107–113): repaired and formalized in full generality as
  `theorem_two_isMin_iff` and `theorem_two_tripartite_isMin_iff`, with the `(2, n, n + 1)`
  two-minimizer family in `theorem_two_two_n_n_succ`.

## Formalization Notes

1. **Negative red-vertex count in Part 1**: For $n_1 + n_2 > n_3$, the source statement prescribes
   $X' - n_3$ red vertices in the first class, where
   $X' = \lceil (N^2 - 3N - n_1^2 - 2n_1 n_3 + 3n_1 + 4n_3) / (2(N - n_1)) \rceil$. This quantity
   can be strictly negative; at $(n_1, n_2, n_3) = (9, 10, 18)$ one has $X' - n_3 = -1$, while the
   actual unique minimizer has $0$ red vertices in the first class and $765$ monochromatic edges
   (`thm2_erratum_negative_count`). The repaired count is $\max(0, X' - n_3)$ (`thm2RedCount`).
2. **Non-uniqueness beyond $(2, n, n + 1)$**: The source statement asserts uniqueness up to color
   permutation except when $(n_1, n_2, n_3) = (2, n, n + 1)$. Whenever $2(N - n_1)$ divides the
   numerator of $X'$ and $X' \ge n_3$, the first difference along the $F_8$ family vanishes at
   $x_1 = X' - n_3$, so both $x_1 = X' - n_3$ and $x_1 = X' - n_3 + 1$ minimize the monochromatic
   edge count. At $(n_1, n_2, n_3) = (7, 10, 15)$ both $(0, 0, 15)$ and $(1, 0, 15)$ achieve the
   minimum $525$ and are not equivalent even under permutations of colors and classes
   (`thm2_erratum_nonuniqueness`).
3. **Class permutations when two class sizes coincide**: The source statement asserts uniqueness
   "up to a permutation of colors", omitting permutations of equal-sized classes on genuinely
   unbalanced triples such as $(3, 3, 4)$ ($3 = n_1 = n_2 < n_3 = 4$). At $(3, 3, 4)$, the
   minimizing colorings with red counts $(1, 0, 4)$ and $(0, 1, 4)$ both achieve the minimum $15$
   and are equivalent via swapping the first two classes, yet are not color-equivalent and do not
   share per-class color counts under any color permutation (`thm2_erratum_class_perm`).
-/

@[expose] public section

namespace Papers.arxiv_2107_09450

open TauCeti.UniformHypergraph

/-! ### Tripartite Objective and Cubic Monochromatic-Edge Identity -/

/-- The monochromatic-edge count of a `2`-coloring of a complete tripartite `3`-uniform hypergraph
with class sizes `(n₁, n₂, n₃)` and color-`0` class counts `(x₁, x₂, x₃)`. -/
def tripartiteObj (n₁ n₂ n₃ x₁ x₂ x₃ : ℕ) : ℕ :=
  ((x₁ + x₂ + x₃).choose 3 - (x₁.choose 3 + x₂.choose 3 + x₃.choose 3)) +
  ((n₁ + n₂ + n₃ - (x₁ + x₂ + x₃)).choose 3 -
    ((n₁ - x₁).choose 3 + (n₂ - x₂).choose 3 + (n₃ - x₃).choose 3))

theorem tripartiteObj_def (n₁ n₂ n₃ x₁ x₂ x₃ : ℕ) :
    tripartiteObj n₁ n₂ n₃ x₁ x₂ x₃ =
      ((x₁ + x₂ + x₃).choose 3 - (x₁.choose 3 + x₂.choose 3 + x₃.choose 3)) +
      ((n₁ + n₂ + n₃ - (x₁ + x₂ + x₃)).choose 3 -
        ((n₁ - x₁).choose 3 + (n₂ - x₂).choose 3 + (n₃ - x₃).choose 3)) := rfl

private def tripartitePoly (n₁ n₂ n₃ x₁ x₂ x₃ : ℕ) : ℤ :=
  (x₁ : ℤ) * ((n₁ : ℤ) - (x₁ : ℤ)) * ((n₁ : ℤ) - 2) +
  (x₂ : ℤ) * ((n₂ : ℤ) - (x₂ : ℤ)) * ((n₂ : ℤ) - 2) +
  (x₃ : ℤ) * ((n₃ : ℤ) - (x₃ : ℤ)) * ((n₃ : ℤ) - 2) -
  ((x₁ : ℤ) + (x₂ : ℤ) + (x₃ : ℤ)) *
    (((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)) - ((x₁ : ℤ) + (x₂ : ℤ) + (x₃ : ℤ))) *
    (((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)) - 2)

private lemma choose_three_sum_le (a b c : ℕ) :
    a.choose 3 + b.choose 3 + c.choose 3 ≤ (a + b + c).choose 3 := by
  simpa [Fin.sum_univ_three] using
    sum_choose_le_choose_sum (Finset.univ : Finset (Fin 3)) ![a, b, c] (by decide : 1 ≤ 3)

private lemma two_mul_tripartiteObj_int {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ}
    (hx₁ : x₁ ≤ n₁) (hx₂ : x₂ ≤ n₂) (hx₃ : x₃ ≤ n₃) :
    2 * (tripartiteObj n₁ n₂ n₃ x₁ x₂ x₃ : ℤ) =
      2 * (((n₁ + n₂ + n₃).choose 3 : ℤ) - (n₁.choose 3 : ℤ) - (n₂.choose 3 : ℤ) -
        (n₃.choose 3 : ℤ)) + tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ := by
  have hle1 := choose_three_sum_le x₁ x₂ x₃
  have hle2 : (n₁ - x₁).choose 3 + (n₂ - x₂).choose 3 + (n₃ - x₃).choose 3 ≤
      (n₁ + n₂ + n₃ - (x₁ + x₂ + x₃)).choose 3 := by
    rw [show n₁ + n₂ + n₃ - (x₁ + x₂ + x₃) = (n₁ - x₁) + (n₂ - x₂) + (n₃ - x₃) by omega]
    exact choose_three_sum_le (n₁ - x₁) (n₂ - x₂) (n₃ - x₃)
  have hN := two_mul_choose_three_sub_eq_int (n := n₁ + n₂ + n₃) (t := x₁ + x₂ + x₃) (by omega)
  have h1 := two_mul_choose_three_sub_eq_int hx₁
  have h2 := two_mul_choose_three_sub_eq_int hx₂
  have h3 := two_mul_choose_three_sub_eq_int hx₃
  have hcast : (tripartiteObj n₁ n₂ n₃ x₁ x₂ x₃ : ℤ) =
      (((x₁ + x₂ + x₃).choose 3 : ℤ) - (x₁.choose 3 : ℤ) - (x₂.choose 3 : ℤ) - (x₃.choose 3 : ℤ)) +
      (((n₁ + n₂ + n₃ - (x₁ + x₂ + x₃)).choose 3 : ℤ) - ((n₁ - x₁).choose 3 : ℤ) -
        ((n₂ - x₂).choose 3 : ℤ) - ((n₃ - x₃).choose 3 : ℤ)) := by
    rw [tripartiteObj_def]; push_cast [hle1, hle2]; ring
  rw [show ((n₁ + n₂ + n₃ - (x₁ + x₂ + x₃) : ℕ) : ℤ) =
      ((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)) - ((x₁ : ℤ) + (x₂ : ℤ) + (x₃ : ℤ)) by omega] at hN
  rw [show ((n₁ - x₁ : ℕ) : ℤ) = (n₁ : ℤ) - (x₁ : ℤ) by omega] at h1
  rw [show ((n₂ - x₂ : ℕ) : ℤ) = (n₂ : ℤ) - (x₂ : ℤ) by omega] at h2
  rw [show ((n₃ - x₃ : ℕ) : ℤ) = (n₃ : ℤ) - (x₃ : ℤ) by omega] at h3
  push_cast at hN; rw [hcast, tripartitePoly]; linarith

private lemma monochromaticEdgeCount_eq_tripartiteObj {V : Type*} [Fintype V] {n₁ n₂ n₃ : ℕ}
    (cls : V → Fin 3) (hc0 : classSize cls 0 = n₁) (hc1 : classSize cls 1 = n₂)
    (hc2 : classSize cls 2 = n₃) (c : V → Fin 2) :
    monochromaticEdgeCount (completeMultipartite 3 cls) c =
      tripartiteObj n₁ n₂ n₃ (colorClassCount cls c 0 0) (colorClassCount cls c 0 1)
        (colorClassCount cls c 0 2) := by
  have hcard : Fintype.card V = n₁ + n₂ + n₃ := by
    have h := sum_classSize_eq_card cls; rw [Fin.sum_univ_three, hc0, hc1, hc2] at h; exact h.symm
  have hX : colorCount c 0 =
      colorClassCount cls c 0 0 + colorClassCount cls c 0 1 + colorClassCount cls c 0 2 := by
    have h := sum_colorClassCount_over_classes cls c 0; rw [Fin.sum_univ_three] at h; exact h.symm
  rw [monochromaticEdgeCount_completeMultipartite_two (by decide : 1 ≤ 3) cls c,
    colorCount_fin2_one, hcard, hX, Fin.sum_univ_three, Fin.sum_univ_three, tripartiteObj_def]
  simp only [colorClassCount_fin2_one, hc0, hc1, hc2]

/-- Exact integer cubic identity for the monochromatic edge count of a `2`-coloring `c` of a
complete tripartite `3`-uniform hypergraph with class sizes `(n₁, n₂, n₃)`. -/
theorem two_mul_monochromaticEdgeCount_tripartite_int {V : Type*} [Fintype V] {n₁ n₂ n₃ : ℕ}
    (cls : V → Fin 3) (hc0 : classSize cls 0 = n₁) (hc1 : classSize cls 1 = n₂)
    (hc2 : classSize cls 2 = n₃) (c : V → Fin 2) :
    let x₀ := colorClassCount cls c 0 0
    let x₁ := colorClassCount cls c 0 1
    let x₂ := colorClassCount cls c 0 2
    let X : ℤ := (x₀ : ℤ) + (x₁ : ℤ) + (x₂ : ℤ)
    let N : ℤ := (n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)
    2 * (monochromaticEdgeCount (completeMultipartite 3 cls) c : ℤ) =
      2 * (((n₁ + n₂ + n₃).choose 3 : ℤ) - (n₁.choose 3 : ℤ) - (n₂.choose 3 : ℤ) -
        (n₃.choose 3 : ℤ)) -
      X * (N - X) * (N - 2) +
      (x₀ : ℤ) * ((n₁ : ℤ) - (x₀ : ℤ)) * ((n₁ : ℤ) - 2) +
      (x₁ : ℤ) * ((n₂ : ℤ) - (x₁ : ℤ)) * ((n₂ : ℤ) - 2) +
      (x₂ : ℤ) * ((n₃ : ℤ) - (x₂ : ℤ)) * ((n₃ : ℤ) - 2) := by
  rw [monochromaticEdgeCount_eq_tripartiteObj cls hc0 hc1 hc2 c,
    two_mul_tripartiteObj_int (hc0 ▸ colorClassCount_le_classSize cls c 0 0)
      (hc1 ▸ colorClassCount_le_classSize cls c 0 1)
      (hc2 ▸ colorClassCount_le_classSize cls c 0 2), tripartitePoly]
  ring

/-! ### Two-Vertex Swap Difference and Swap Monotonicity Lemmas -/

/-- Change in the number of monochromatic edges of a complete tripartite `3`-uniform hypergraph
when a color-`1` vertex in a class of size `nᵢ` (with `xᵢ` color-`0` vertices) is recolored to `0`
and a color-`0` vertex in a class of size `nⱼ` (with `xⱼ` color-`0` vertices) turns `1`. -/
def tripartiteSwapDiff (nᵢ nⱼ xᵢ xⱼ : ℕ) : ℤ :=
  (((xⱼ - 1).choose 2 : ℤ) + ((nᵢ - xᵢ - 1).choose 2 : ℤ)) -
  ((xᵢ.choose 2 : ℤ) + ((nⱼ - xⱼ).choose 2 : ℤ))

theorem tripartiteSwapDiff_def (nᵢ nⱼ xᵢ xⱼ : ℕ) :
    tripartiteSwapDiff nᵢ nⱼ xᵢ xⱼ =
      (((xⱼ - 1).choose 2 : ℤ) + ((nᵢ - xᵢ - 1).choose 2 : ℤ)) -
      ((xᵢ.choose 2 : ℤ) + ((nⱼ - xⱼ).choose 2 : ℤ)) := rfl

private lemma two_mul_choose_two_int (m : ℕ) :
    2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith

private lemma two_mul_tripartiteSwapDiff {nᵢ nⱼ xᵢ xⱼ : ℕ}
    (hxi : xᵢ + 1 ≤ nᵢ) (hxj1 : 1 ≤ xⱼ) (hxj : xⱼ ≤ nⱼ) :
    2 * tripartiteSwapDiff nᵢ nⱼ xᵢ xⱼ =
      ((nᵢ : ℤ) - 2 * (xᵢ : ℤ) - 1) * ((nᵢ : ℤ) - 2) +
      (2 * (xⱼ : ℤ) - (nⱼ : ℤ) - 1) * ((nⱼ : ℤ) - 2) := by
  rw [tripartiteSwapDiff_def]
  have h1 := two_mul_choose_two_int (xⱼ - 1)
  have h2 := two_mul_choose_two_int (nᵢ - xᵢ - 1)
  have h3 := two_mul_choose_two_int xᵢ
  have h4 := two_mul_choose_two_int (nⱼ - xⱼ)
  rw [show ((xⱼ - 1 : ℕ) : ℤ) = (xⱼ : ℤ) - 1 by omega] at h1
  rw [show ((nᵢ - xᵢ - 1 : ℕ) : ℤ) = (nᵢ : ℤ) - (xᵢ : ℤ) - 1 by omega] at h2
  rw [show ((nⱼ - xⱼ : ℕ) : ℤ) = (nⱼ : ℤ) - (xⱼ : ℤ) by omega] at h4
  linarith

/-- Swapping a color-`1` vertex `u` and a color-`0` vertex `v` in distinct classes of a complete
tripartite `3`-uniform hypergraph changes `monochromaticEdgeCount` by `tripartiteSwapDiff`. -/
theorem swap_monochromaticEdgeCount_eq_tripartiteSwapDiff {V : Type*} [Fintype V] [DecidableEq V]
    (cls : V → Fin 3) (c : V → Fin 2) (u v : V) (hcls : cls u ≠ cls v)
    (hu : c u = 1) (hv : c v = 0) :
    (monochromaticEdgeCount (completeMultipartite 3 cls)
        (Function.update (Function.update c u (c v)) v (c u)) : ℤ) -
      (monochromaticEdgeCount (completeMultipartite 3 cls) c : ℤ) =
      tripartiteSwapDiff (classSize cls (cls u)) (classSize cls (cls v))
        (colorClassCount cls c 0 (cls u)) (colorClassCount cls c 0 (cls v)) := by
  rw [swap_monochromaticEdgeCount_sub (r := 2) cls c u v hcls (by rw [hu, hv]; decide), hu, hv,
    colorClassCount_fin2_one, colorClassCount_fin2_one, tripartiteSwapDiff_def]
  ring

/-- If a two-vertex swap between classes of sizes `nᵢ, nⱼ ≥ 3` does not increase the monochromatic
edge count, then performing a second swap in the same direction strictly decreases it. -/
theorem tripartite_swap_step_lt {nᵢ nⱼ xᵢ xⱼ : ℕ} (hni : 3 ≤ nᵢ) (hnj : 3 ≤ nⱼ)
    (hxi : xᵢ + 1 < nᵢ) (hxj2 : 2 ≤ xⱼ) (hxj : xⱼ ≤ nⱼ)
    (hstep : tripartiteSwapDiff nᵢ nⱼ xᵢ xⱼ ≤ 0) :
    tripartiteSwapDiff nᵢ nⱼ (xᵢ + 1) (xⱼ - 1) < 0 := by
  have h0 := two_mul_tripartiteSwapDiff (by omega : xᵢ + 1 ≤ nᵢ) (by omega : 1 ≤ xⱼ) hxj
  have h1 := two_mul_tripartiteSwapDiff (by omega : (xᵢ + 1) + 1 ≤ nᵢ) (by omega : 1 ≤ xⱼ - 1)
    (by omega : xⱼ - 1 ≤ nⱼ)
  rw [show ((xⱼ - 1 : ℕ) : ℤ) = (xⱼ : ℤ) - 1 by omega] at h1; push_cast at h1
  have hni' : (3 : ℤ) ≤ nᵢ := by exact_mod_cast hni
  have hnj' : (3 : ℤ) ≤ nⱼ := by exact_mod_cast hnj
  linarith

/-- If swapping a color-`1` vertex in class `i` with a color-`0` vertex in class `j` (both of size
at least `3` and polychromatic) does not decrease the monochromatic edge count, then the reverse
swap strictly decreases it. -/
theorem tripartite_swap_reverse_lt {nᵢ nⱼ xᵢ xⱼ : ℕ} (hni : 3 ≤ nᵢ) (hnj : 3 ≤ nⱼ)
    (hxi1 : 1 ≤ xᵢ) (hxi : xᵢ < nᵢ) (hxj1 : 1 ≤ xⱼ) (hxj : xⱼ < nⱼ)
    (hstep : 0 ≤ tripartiteSwapDiff nᵢ nⱼ xᵢ xⱼ) :
    tripartiteSwapDiff nⱼ nᵢ xⱼ xᵢ < 0 := by
  have h1 := two_mul_tripartiteSwapDiff (by omega : xᵢ + 1 ≤ nᵢ) hxj1 (by omega : xⱼ ≤ nⱼ)
  have h2 := two_mul_tripartiteSwapDiff (by omega : xⱼ + 1 ≤ nⱼ) hxi1 (by omega : xᵢ ≤ nᵢ)
  have hni' : (3 : ℤ) ≤ nᵢ := by exact_mod_cast hni
  have hnj' : (3 : ℤ) ≤ nⱼ := by exact_mod_cast hnj
  linarith

/-- Hypergraph-coloring formulation of Lemma 8: if swapping a color-`1` vertex `u` and a color-`0`
vertex `v` in distinct classes of sizes at least `3` does not increase `monochromaticEdgeCount`,
then swapping a second pair `(u', v')` in the same classes and direction strictly decreases it. -/
theorem lemma_eight_swap_step_lt {V : Type*} [Fintype V] [DecidableEq V]
    (cls : V → Fin 3) (c : V → Fin 2) {u u' v v' : V}
    (huu' : cls u = cls u') (hvv' : cls v = cls v') (hcls : cls u ≠ cls v)
    (hne_u : u ≠ u') (hne_v : v ≠ v')
    (hni : 3 ≤ classSize cls (cls u)) (hnj : 3 ≤ classSize cls (cls v))
    (hu : c u = 1) (hu' : c u' = 1) (hv : c v = 0) (hv' : c v' = 0)
    (hle : monochromaticEdgeCount (completeMultipartite 3 cls)
        (Function.update (Function.update c u 0) v 1) ≤
      monochromaticEdgeCount (completeMultipartite 3 cls) c) :
    let c' := Function.update (Function.update c u 0) v 1
    monochromaticEdgeCount (completeMultipartite 3 cls)
        (Function.update (Function.update c' u' 0) v' 1) <
      monochromaticEdgeCount (completeMultipartite 3 cls) c' := by
  intro c'
  have hu'v : u' ≠ v := fun h ↦ hcls (huu'.trans (congrArg cls h))
  have hv'u : v' ≠ u := fun h ↦ hcls ((congrArg cls h.symm).trans hvv'.symm)
  have hc'u' : c' u' = 1 := by
    simp [c', Function.update_of_ne hu'v, Function.update_of_ne hne_u.symm, hu']
  have hc'v' : c' v' = 0 := by
    simp [c', Function.update_of_ne hne_v.symm, Function.update_of_ne hv'u, hv']
  have h2u : 2 ≤ colorClassCount cls c 1 (cls u) := by
    rw [colorClassCount_def]
    exact Finset.one_lt_card.mpr ⟨u, by simp [hu], u', by simp [huu'.symm, hu'], hne_u⟩
  have h2v : 2 ≤ colorClassCount cls c 0 (cls v) := by
    rw [colorClassCount_def]
    exact Finset.one_lt_card.mpr ⟨v, by simp [hv], v', by simp [hvv'.symm, hv'], hne_v⟩
  have hxi : colorClassCount cls c 0 (cls u) + 1 < classSize cls (cls u) := by
    rw [colorClassCount_fin2_one] at h2u
    have := colorClassCount_le_classSize cls c 0 (cls u); omega
  have hxj : colorClassCount cls c 0 (cls v) ≤ classSize cls (cls v) :=
    colorClassCount_le_classSize cls c 0 (cls v)
  have hd1 := swap_monochromaticEdgeCount_eq_tripartiteSwapDiff cls c u v hcls hu hv
  rw [hv, hu] at hd1
  have hstep : tripartiteSwapDiff (classSize cls (cls u)) (classSize cls (cls v))
      (colorClassCount cls c 0 (cls u)) (colorClassCount cls c 0 (cls v)) ≤ 0 := by omega
  have hd2 := swap_monochromaticEdgeCount_eq_tripartiteSwapDiff cls c' u' v'
    (by rw [← huu', ← hvv']; exact hcls) hc'u' hc'v'
  rw [hc'v', hc'u', ← huu', ← hvv'] at hd2
  have hcnt_u : colorClassCount cls c' 0 (cls u) = colorClassCount cls c 0 (cls u) + 1 := by
    simp [c', colorClassCount_update, hcls.symm, hu]
  have hcnt_v : colorClassCount cls c' 0 (cls v) = colorClassCount cls c 0 (cls v) - 1 := by
    have hv_upd : Function.update c u 0 v = 0 := by
      rw [Function.update_of_ne (fun h ↦ hcls (congrArg cls h.symm)), hv]
    simp [c', colorClassCount_update, hcls, hv_upd]
  rw [hcnt_u, hcnt_v] at hd2
  have hlt := tripartite_swap_step_lt hni hnj hxi h2v hxj hstep
  omega

/-- Hypergraph-coloring formulation of Lemma 9: if two distinct classes of sizes at least `3` are
both polychromatic and swapping `u` (`1 → 0`) with `v` (`0 → 1`) does not decrease
`monochromaticEdgeCount`, then the reverse swap of `v'` (`1 → 0`) with `u'` (`0 → 1`) strictly
decreases `monochromaticEdgeCount`. -/
theorem lemma_nine_swap_reverse_lt {V : Type*} [Fintype V] [DecidableEq V]
    (cls : V → Fin 3) (c : V → Fin 2) {u u' v v' : V}
    (huu' : cls u = cls u') (hvv' : cls v = cls v') (hcls : cls u ≠ cls v)
    (hni : 3 ≤ classSize cls (cls u)) (hnj : 3 ≤ classSize cls (cls v))
    (hu : c u = 1) (hu' : c u' = 0) (hv : c v = 0) (hv' : c v' = 1)
    (hge : monochromaticEdgeCount (completeMultipartite 3 cls) c ≤
      monochromaticEdgeCount (completeMultipartite 3 cls)
        (Function.update (Function.update c u 0) v 1)) :
    monochromaticEdgeCount (completeMultipartite 3 cls)
        (Function.update (Function.update c v' 0) u' 1) <
      monochromaticEdgeCount (completeMultipartite 3 cls) c := by
  have hxi1 : 1 ≤ colorClassCount cls c 0 (cls u) := by
    simpa [← huu', hu'] using one_le_colorClassCount_self cls c u'
  have hxi_one : 1 ≤ colorClassCount cls c 1 (cls u) := by
    simpa [hu] using one_le_colorClassCount_self cls c u
  have hxj1 : 1 ≤ colorClassCount cls c 0 (cls v) := by
    simpa [hv] using one_le_colorClassCount_self cls c v
  have hxj_one : 1 ≤ colorClassCount cls c 1 (cls v) := by
    simpa [← hvv', hv'] using one_le_colorClassCount_self cls c v'
  rw [colorClassCount_fin2_one] at hxi_one hxj_one
  have hxi_le := colorClassCount_le_classSize cls c 0 (cls u)
  have hxj_le := colorClassCount_le_classSize cls c 0 (cls v)
  have hd1 := swap_monochromaticEdgeCount_eq_tripartiteSwapDiff cls c u v hcls hu hv
  rw [hv, hu] at hd1
  have hd2 := swap_monochromaticEdgeCount_eq_tripartiteSwapDiff cls c v' u'
    (by rw [← huu', ← hvv']; exact hcls.symm) hv' hu'
  rw [hu', hv', ← hvv', ← huu'] at hd2
  have hlt := tripartite_swap_reverse_lt hni hnj hxi1 (by omega) hxj1 (by omega) (by omega)
  omega

/-! ### Exact Threshold Quantities and First Differences Along `F₈` -/

/-- Numerator $N^2 - 3N - n_1^2 - 2 n_1 n_3 + 3 n_1 + 4 n_3$ of the threshold expression in the
`n₁ + n₂ > n₃` regime, where $N = n_1 + n_2 + n_3$. -/
def thm2Num (n₁ n₂ n₃ : ℕ) : ℤ :=
  let N : ℤ := (n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)
  N ^ 2 - 3 * N - (n₁ : ℤ) ^ 2 - 2 * (n₁ : ℤ) * (n₃ : ℤ) + 3 * (n₁ : ℤ) + 4 * (n₃ : ℤ)

theorem thm2Num_def (n₁ n₂ n₃ : ℕ) :
    thm2Num n₁ n₂ n₃ =
      ((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)) ^ 2 - 3 * ((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)) -
      (n₁ : ℤ) ^ 2 - 2 * (n₁ : ℤ) * (n₃ : ℤ) + 3 * (n₁ : ℤ) + 4 * (n₃ : ℤ) := rfl

/-- Denominator $2(N - n_1)$ of the threshold expression in the `n₁ + n₂ > n₃` regime, where
$N = n_1 + n_2 + n_3$. -/
def thm2Den (n₁ n₂ n₃ : ℕ) : ℤ :=
  2 * (((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)) - (n₁ : ℤ))

theorem thm2Den_def (n₁ n₂ n₃ : ℕ) :
    thm2Den n₁ n₂ n₃ = 2 * (((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)) - (n₁ : ℤ)) := rfl

/-- Exact threshold integer $X' = \lceil \mathrm{thm2Num}(n_1, n_2, n_3) /
\mathrm{thm2Den}(n_1, n_2, n_3) \rceil$ in the `n₁ + n₂ > n₃` regime. -/
def thm2Threshold (n₁ n₂ n₃ : ℕ) : ℤ :=
  ⌈(thm2Num n₁ n₂ n₃ : ℚ) / (thm2Den n₁ n₂ n₃ : ℚ)⌉

theorem thm2Threshold_def (n₁ n₂ n₃ : ℕ) :
    thm2Threshold n₁ n₂ n₃ = ⌈(thm2Num n₁ n₂ n₃ : ℚ) / (thm2Den n₁ n₂ n₃ : ℚ)⌉ := rfl

/-- Clamped color-`0` vertex count $\max(0, X' - n_3)$ in the first class for an extremal coloring
in the `n₁ + n₂ > n₃` regime. -/
def thm2RedCount (n₁ n₂ n₃ : ℕ) : ℕ :=
  (max 0 (thm2Threshold n₁ n₂ n₃ - (n₃ : ℤ))).toNat

theorem thm2RedCount_def (n₁ n₂ n₃ : ℕ) :
    thm2RedCount n₁ n₂ n₃ = (max 0 (thm2Threshold n₁ n₂ n₃ - (n₃ : ℤ))).toNat := rfl

/-- Manifestly nonnegative reformulation of `thm2Num` for `1 ≤ n₁ ≤ n₂ ≤ n₃`. -/
theorem thm2Num_eq_pos_form (n₁ n₂ n₃ : ℕ) :
    thm2Num n₁ n₂ n₃ =
      (n₃ : ℤ) ^ 2 + 2 * (n₂ : ℤ) * (n₃ : ℤ) + (n₃ : ℤ) +
        (n₂ : ℤ) * (2 * (n₁ : ℤ) + (n₂ : ℤ) - 3) := by rw [thm2Num_def]; ring

/-- Simplified form `2 * (n₂ + n₃)` of `thm2Den`. -/
theorem thm2Den_eq (n₁ n₂ n₃ : ℕ) :
    thm2Den n₁ n₂ n₃ = 2 * ((n₂ : ℤ) + (n₃ : ℤ)) := by rw [thm2Den_def]; ring

private lemma thm2_poly_delta_F8 (n₁ n₂ n₃ x₁ : ℕ) :
    tripartitePoly n₁ n₂ n₃ (x₁ + 1) 0 n₃ - tripartitePoly n₁ n₂ n₃ x₁ 0 n₃ =
      2 * ((n₂ : ℤ) + (n₃ : ℤ)) * ((n₃ : ℤ) + (x₁ : ℤ)) - thm2Num n₁ n₂ n₃ := by
  rw [tripartitePoly, tripartitePoly, thm2Num_def]; push_cast; ring

/-- Exact integer first difference of `2 * tripartiteObj` along the `F₈` family `(x₁, 0, n₃)`. -/
theorem thm2_delta_F8 {n₁ n₂ n₃ x₁ : ℕ} (hx₁ : x₁ < n₁) :
    2 * ((tripartiteObj n₁ n₂ n₃ (x₁ + 1) 0 n₃ : ℤ) - (tripartiteObj n₁ n₂ n₃ x₁ 0 n₃ : ℤ)) =
      2 * ((n₂ : ℤ) + (n₃ : ℤ)) * ((n₃ : ℤ) + (x₁ : ℤ)) - thm2Num n₁ n₂ n₃ := by
  have h0 := two_mul_tripartiteObj_int (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
    (le_of_lt hx₁) (Nat.zero_le n₂) (le_refl n₃)
  have h1 := two_mul_tripartiteObj_int (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
    (Nat.succ_le_of_lt hx₁) (Nat.zero_le n₂) (le_refl n₃)
  linarith [thm2_poly_delta_F8 n₁ n₂ n₃ x₁]

private lemma thm2Den_pos {n₁ n₂ n₃ : ℕ} (h3 : 1 ≤ n₃) : 0 < thm2Den n₁ n₂ n₃ := by
  rw [thm2Den_eq]; omega

private lemma thm2Threshold_spec {n₁ n₂ n₃ : ℕ} (h3 : 1 ≤ n₃) :
    thm2Num n₁ n₂ n₃ ≤ thm2Den n₁ n₂ n₃ * thm2Threshold n₁ n₂ n₃ ∧
    thm2Den n₁ n₂ n₃ * (thm2Threshold n₁ n₂ n₃ - 1) < thm2Num n₁ n₂ n₃ := by
  have hden : (0 : ℚ) < (thm2Den n₁ n₂ n₃ : ℚ) := by
    exact_mod_cast thm2Den_pos (n₁ := n₁) (n₂ := n₂) h3
  have hle : (thm2Num n₁ n₂ n₃ : ℚ) / (thm2Den n₁ n₂ n₃ : ℚ) ≤ (thm2Threshold n₁ n₂ n₃ : ℚ) := by
    rw [thm2Threshold_def]; exact Int.le_ceil _
  have h1 : (thm2Num n₁ n₂ n₃ : ℚ) ≤ (thm2Den n₁ n₂ n₃ : ℚ) * (thm2Threshold n₁ n₂ n₃ : ℚ) := by
    have := (div_le_iff₀ hden).mp hle; linarith
  have h2 : (thm2Den n₁ n₂ n₃ : ℚ) * ((thm2Threshold n₁ n₂ n₃ - 1 : ℤ) : ℚ) <
      (thm2Num n₁ n₂ n₃ : ℚ) := by
    have hlt : ((thm2Threshold n₁ n₂ n₃ - 1 : ℤ) : ℚ) <
        (thm2Num n₁ n₂ n₃ : ℚ) / (thm2Den n₁ n₂ n₃ : ℚ) :=
      Int.lt_ceil.mp (by rw [← thm2Threshold_def]; omega)
    have := (lt_div_iff₀ hden).mp hlt; linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma thm2Threshold_le_iff {n₁ n₂ n₃ : ℕ} (h3 : 1 ≤ n₃) (k : ℤ) :
    thm2Threshold n₁ n₂ n₃ ≤ k ↔ thm2Num n₁ n₂ n₃ ≤ thm2Den n₁ n₂ n₃ * k := by
  have hden : (0 : ℚ) < (thm2Den n₁ n₂ n₃ : ℚ) := by
    exact_mod_cast thm2Den_pos (n₁ := n₁) (n₂ := n₂) h3
  rw [thm2Threshold_def, Int.ceil_le, div_le_iff₀ hden, mul_comm]; exact_mod_cast Iff.rfl

/-- In the `n₁ + n₂ > n₃` regime with `1 ≤ n₁ ≤ n₂ ≤ n₃`, the threshold `thm2Threshold n₁ n₂ n₃`
is at most `(n₁ + n₂ + n₃) / 2`. -/
theorem thm2Threshold_le_half {n₁ n₂ n₃ : ℕ}
    (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) (htypeB : n₃ < n₁ + n₂) :
    thm2Threshold n₁ n₂ n₃ ≤ ((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)) / 2 := by
  rw [thm2Threshold_le_iff (by omega : 1 ≤ n₃), thm2Den_eq]
  have hid : (((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)) - 1) * ((n₂ : ℤ) + (n₃ : ℤ)) - thm2Num n₁ n₂ n₃ =
      ((n₁ : ℤ) - 2) * ((n₃ : ℤ) - (n₂ : ℤ)) := by rw [thm2Num_def]; ring
  have hprod : 0 ≤ ((n₁ : ℤ) - 2) * ((n₃ : ℤ) - (n₂ : ℤ)) := by
    rcases (by omega : n₁ = 1 ∨ 2 ≤ n₁) with rfl | h1ge2
    · have : n₂ = n₃ := by omega
      subst this; simp
    · exact mul_nonneg (by omega) (by omega)
  have hhalf : ((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)) - 1 ≤
      2 * (((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ)) / 2) := by omega
  nlinarith

/-- In the `n₁ + n₂ > n₃` regime with `1 ≤ n₁ ≤ n₂ ≤ n₃`, the clamped first-class count plus `1`
does not exceed `n₁`. -/
theorem thm2RedCount_succ_le {n₁ n₂ n₃ : ℕ}
    (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) (htypeB : n₃ < n₁ + n₂) :
    thm2RedCount n₁ n₂ n₃ + 1 ≤ n₁ := by
  have := thm2Threshold_le_half h1 h12 h23 htypeB; rw [thm2RedCount_def]; omega

/-- In the `n₁ + n₂ > n₃` regime with `1 ≤ n₁ ≤ n₂ ≤ n₃`, `thm2RedCount n₁ n₂ n₃ ≤ n₁`. -/
theorem thm2RedCount_le {n₁ n₂ n₃ : ℕ}
    (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) (htypeB : n₃ < n₁ + n₂) :
    thm2RedCount n₁ n₂ n₃ ≤ n₁ :=
  le_trans (Nat.le_succ _) (thm2RedCount_succ_le h1 h12 h23 htypeB)

/-! ### Target Counts, Extremality Predicate, and Numeric Classification -/

/-- Exact repaired target tuple of color-`0` class counts `(x₁, x₂, x₃)` for an extremal
`2`-coloring of a complete tripartite `3`-uniform hypergraph with class sizes `(n₁, n₂, n₃)`. -/
def IsThm2TargetCounts (n₁ n₂ n₃ x₁ x₂ x₃ : ℕ) : Prop :=
  if n₁ + n₂ ≤ n₃ then x₁ = n₁ ∧ x₂ = n₂ ∧ x₃ = 0
  else x₂ = 0 ∧ x₃ = n₃ ∧ (x₁ = thm2RedCount n₁ n₂ n₃ ∨
    (thm2Den n₁ n₂ n₃ ∣ thm2Num n₁ n₂ n₃ ∧ (n₃ : ℤ) ≤ thm2Threshold n₁ n₂ n₃ ∧
      x₁ = thm2RedCount n₁ n₂ n₃ + 1))

theorem isThm2TargetCounts_def (n₁ n₂ n₃ x₁ x₂ x₃ : ℕ) :
    IsThm2TargetCounts n₁ n₂ n₃ x₁ x₂ x₃ ↔
      if n₁ + n₂ ≤ n₃ then x₁ = n₁ ∧ x₂ = n₂ ∧ x₃ = 0
      else x₂ = 0 ∧ x₃ = n₃ ∧ (x₁ = thm2RedCount n₁ n₂ n₃ ∨
        (thm2Den n₁ n₂ n₃ ∣ thm2Num n₁ n₂ n₃ ∧ (n₃ : ℤ) ≤ thm2Threshold n₁ n₂ n₃ ∧
          x₁ = thm2RedCount n₁ n₂ n₃ + 1)) := Iff.rfl

@[grind =]
theorem isThm2TargetCounts_iff (n₁ n₂ n₃ x₁ x₂ x₃ : ℕ) :
    IsThm2TargetCounts n₁ n₂ n₃ x₁ x₂ x₃ ↔
      if n₁ + n₂ ≤ n₃ then x₁ = n₁ ∧ x₂ = n₂ ∧ x₃ = 0
      else x₂ = 0 ∧ x₃ = n₃ ∧ (x₁ = thm2RedCount n₁ n₂ n₃ ∨
        (thm2Den n₁ n₂ n₃ ∣ thm2Num n₁ n₂ n₃ ∧ (n₃ : ℤ) ≤ thm2Threshold n₁ n₂ n₃ ∧
          x₁ = thm2RedCount n₁ n₂ n₃ + 1)) := Iff.rfl

/-- A `2`-coloring `c` of `(V, cls)` is *extremal* for the unbalanced complete tripartite
`3`-uniform hypergraph with class sizes `(n₁, n₂, n₃)` if after a permutation of colors and a
class-size-preserving permutation of classes its color-`0` class counts satisfy
`IsThm2TargetCounts n₁ n₂ n₃`. -/
def IsThm2Extremal {V : Type*} [Fintype V] (cls : V → Fin 3) (n₁ n₂ n₃ : ℕ)
    (c : V → Fin 2) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 2)) (π : Equiv.Perm (Fin 3)),
    (∀ i : Fin 3, classSize cls (π i) = classSize cls i) ∧
    IsThm2TargetCounts n₁ n₂ n₃ (colorClassCount cls c (σ 0) (π 0))
      (colorClassCount cls c (σ 0) (π 1)) (colorClassCount cls c (σ 0) (π 2))

theorem isThm2Extremal_def {V : Type*} [Fintype V] (cls : V → Fin 3) (n₁ n₂ n₃ : ℕ)
    (c : V → Fin 2) :
    IsThm2Extremal cls n₁ n₂ n₃ c ↔
      ∃ (σ : Equiv.Perm (Fin 2)) (π : Equiv.Perm (Fin 3)),
        (∀ i : Fin 3, classSize cls (π i) = classSize cls i) ∧
        IsThm2TargetCounts n₁ n₂ n₃ (colorClassCount cls c (σ 0) (π 0))
          (colorClassCount cls c (σ 0) (π 1)) (colorClassCount cls c (σ 0) (π 2)) := Iff.rfl

@[grind =]
theorem isThm2Extremal_iff {V : Type*} [Fintype V] (cls : V → Fin 3) (n₁ n₂ n₃ : ℕ)
    (c : V → Fin 2) :
    IsThm2Extremal cls n₁ n₂ n₃ c ↔
      ∃ (σ : Equiv.Perm (Fin 2)) (π : Equiv.Perm (Fin 3)),
        (∀ i : Fin 3, classSize cls (π i) = classSize cls i) ∧
        IsThm2TargetCounts n₁ n₂ n₃ (colorClassCount cls c (σ 0) (π 0))
          (colorClassCount cls c (σ 0) (π 1)) (colorClassCount cls c (σ 0) (π 2)) := Iff.rfl

/-- Equivalence characterization of `IsThm2Extremal`: `c` is extremal iff it is `ColoringEquiv` to
a coloring whose color-`0` class counts satisfy `IsThm2TargetCounts n₁ n₂ n₃`. -/
theorem isThm2Extremal_iff_exists_coloringEquiv {V : Type*} [Fintype V] {n₁ n₂ n₃ : ℕ}
    (cls : V → Fin 3) (c : V → Fin 2) :
    IsThm2Extremal cls n₁ n₂ n₃ c ↔
      ∃ c' : V → Fin 2, ColoringEquiv cls c c' ∧
        IsThm2TargetCounts n₁ n₂ n₃ (colorClassCount cls c' 0 0)
          (colorClassCount cls c' 0 1) (colorClassCount cls c' 0 2) := by
  constructor
  · rintro ⟨σ, π, hsz, htgt⟩
    let a : Fin 2 → Fin 3 → ℕ := fun γ i ↦ colorClassCount cls c (σ γ) (π i)
    have ha : ∀ i : Fin 3, ∑ γ : Fin 2, a γ i = classSize cls i := fun i ↦ by
      rw [show (∑ γ : Fin 2, a γ i) = ∑ γ : Fin 2, colorClassCount cls c (σ γ) (π i) from rfl,
        Equiv.sum_comp σ (fun γ ↦ colorClassCount cls c γ (π i)),
        sum_colorClassCount_over_colors, hsz i]
    obtain ⟨c', hc'⟩ := exists_coloring_of_colorClassCount cls a ha
    refine ⟨c', ?_, by simpa [a, hc'] using htgt⟩
    rw [coloringEquiv_iff_exists_perm_counts]
    exact ⟨σ.symm, π.symm, fun γ i ↦ by rw [hc' (σ.symm γ) (π.symm i)]; simp [a]⟩
  · rintro ⟨c', heq, htgt⟩
    rw [coloringEquiv_iff_exists_perm_counts] at heq
    obtain ⟨σ, π, hcnt⟩ := heq
    refine ⟨σ.symm, π.symm, fun i ↦ ?_, ?_⟩
    · rw [← sum_colorClassCount_over_colors cls c (π.symm i),
        ← sum_colorClassCount_over_colors cls c' i,
        (Equiv.sum_comp σ (fun γ ↦ colorClassCount cls c' γ i)).symm]
      exact Finset.sum_congr rfl fun γ _ ↦ by simpa using (hcnt γ (π.symm i)).symm
    · have h0 := hcnt (σ.symm 0) (π.symm 0); have h1 := hcnt (σ.symm 0) (π.symm 1)
      have h2 := hcnt (σ.symm 0) (π.symm 2)
      simp only [Equiv.apply_symm_apply] at h0 h1 h2; rw [← h0, ← h1, ← h2]; exact htgt

private def IsExtremalCounts (n₁ n₂ n₃ x₁ x₂ x₃ : ℕ) : Prop :=
  ∃ (b : Bool) (π : Equiv.Perm (Fin 3)),
    (∀ i : Fin 3, (![n₁, n₂, n₃] : Fin 3 → ℕ) (π i) = (![n₁, n₂, n₃] : Fin 3 → ℕ) i) ∧
    let f : Fin 3 → ℕ := fun i ↦
      if b then (![n₁, n₂, n₃] : Fin 3 → ℕ) (π i) - (![x₁, x₂, x₃] : Fin 3 → ℕ) (π i)
      else (![x₁, x₂, x₃] : Fin 3 → ℕ) (π i)
    IsThm2TargetCounts n₁ n₂ n₃ (f 0) (f 1) (f 2)

private lemma isExtremalCounts_of_target {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ}
    (h : IsThm2TargetCounts n₁ n₂ n₃ x₁ x₂ x₃) : IsExtremalCounts n₁ n₂ n₃ x₁ x₂ x₃ :=
  ⟨false, Equiv.refl (Fin 3), fun _ ↦ rfl, by simpa using h⟩

private lemma isExtremalCounts_symm {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ}
    (hx₁ : x₁ ≤ n₁) (hx₂ : x₂ ≤ n₂) (hx₃ : x₃ ≤ n₃)
    (h : IsExtremalCounts n₁ n₂ n₃ (n₁ - x₁) (n₂ - x₂) (n₃ - x₃)) :
    IsExtremalCounts n₁ n₂ n₃ x₁ x₂ x₃ := by
  obtain ⟨b, π, hsz, htgt⟩ := h
  refine ⟨!b, π, hsz, ?_⟩
  have hsub : ∀ i : Fin 3, (![n₁ - x₁, n₂ - x₂, n₃ - x₃] : Fin 3 → ℕ) i =
      (![n₁, n₂, n₃] : Fin 3 → ℕ) i - (![x₁, x₂, x₃] : Fin 3 → ℕ) i :=
    fun i ↦ by fin_cases i <;> simp
  have hle : ∀ i : Fin 3, (![x₁, x₂, x₃] : Fin 3 → ℕ) i ≤ (![n₁, n₂, n₃] : Fin 3 → ℕ) i :=
    fun i ↦ by fin_cases i <;> simpa
  have heq : ∀ i : Fin 3,
      (if !b then (![n₁, n₂, n₃] : Fin 3 → ℕ) (π i) - (![x₁, x₂, x₃] : Fin 3 → ℕ) (π i)
        else (![x₁, x₂, x₃] : Fin 3 → ℕ) (π i)) =
      (if b then (![n₁, n₂, n₃] : Fin 3 → ℕ) (π i) -
          (![n₁ - x₁, n₂ - x₂, n₃ - x₃] : Fin 3 → ℕ) (π i)
        else (![n₁ - x₁, n₂ - x₂, n₃ - x₃] : Fin 3 → ℕ) (π i)) := fun i ↦ by
    rw [hsub (π i)]; have := hle (π i)
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
  simpa only [heq 0, heq 1, heq 2] using htgt

private lemma isExtremalCounts_perm {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ} (τ : Equiv.Perm (Fin 3))
    (hτ : ∀ i : Fin 3, (![n₁, n₂, n₃] : Fin 3 → ℕ) (τ i) = (![n₁, n₂, n₃] : Fin 3 → ℕ) i)
    (h : IsExtremalCounts n₁ n₂ n₃ ((![x₁, x₂, x₃] : Fin 3 → ℕ) (τ 0))
      ((![x₁, x₂, x₃] : Fin 3 → ℕ) (τ 1)) ((![x₁, x₂, x₃] : Fin 3 → ℕ) (τ 2))) :
    IsExtremalCounts n₁ n₂ n₃ x₁ x₂ x₃ := by
  obtain ⟨b, π, hsz, htgt⟩ := h
  refine ⟨b, π.trans τ, fun i ↦ by simp [hτ, hsz], ?_⟩
  have heval : ∀ i : Fin 3, (![(![x₁, x₂, x₃] : Fin 3 → ℕ) (τ 0),
      (![x₁, x₂, x₃] : Fin 3 → ℕ) (τ 1), (![x₁, x₂, x₃] : Fin 3 → ℕ) (τ 2)] : Fin 3 → ℕ) i =
      (![x₁, x₂, x₃] : Fin 3 → ℕ) (τ i) := fun i ↦ by fin_cases i <;> rfl
  simpa only [Equiv.trans_apply, heval, hτ] using htgt

private lemma tripartitePoly_symm {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ}
    (hx₁ : x₁ ≤ n₁) (hx₂ : x₂ ≤ n₂) (hx₃ : x₃ ≤ n₃) :
    tripartitePoly n₁ n₂ n₃ (n₁ - x₁) (n₂ - x₂) (n₃ - x₃) =
      tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ := by
  rw [tripartitePoly, tripartitePoly, show ((n₁ - x₁ : ℕ) : ℤ) = (n₁ : ℤ) - (x₁ : ℤ) by omega,
    show ((n₂ - x₂ : ℕ) : ℤ) = (n₂ : ℤ) - (x₂ : ℤ) by omega,
    show ((n₃ - x₃ : ℕ) : ℤ) = (n₃ : ℤ) - (x₃ : ℤ) by omega]; ring

private lemma tripartitePoly_perm {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ} (π : Equiv.Perm (Fin 3))
    (hπ : ∀ i : Fin 3, (![n₁, n₂, n₃] : Fin 3 → ℕ) (π i) = (![n₁, n₂, n₃] : Fin 3 → ℕ) i) :
    tripartitePoly n₁ n₂ n₃ ((![x₁, x₂, x₃] : Fin 3 → ℕ) (π 0))
      ((![x₁, x₂, x₃] : Fin 3 → ℕ) (π 1)) ((![x₁, x₂, x₃] : Fin 3 → ℕ) (π 2)) =
    tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ := by
  let ns : Fin 3 → ℕ := ![n₁, n₂, n₃]; let xs : Fin 3 → ℕ := ![x₁, x₂, x₃]
  have hsumX : (xs (π 0) : ℤ) + (xs (π 1) : ℤ) + (xs (π 2) : ℤ) =
      (x₁ : ℤ) + (x₂ : ℤ) + (x₃ : ℤ) := by
    simpa [Fin.sum_univ_three, xs] using Equiv.sum_comp π (fun i : Fin 3 ↦ (xs i : ℤ))
  have hsumG :
      (xs (π 0) : ℤ) * ((n₁ : ℤ) - (xs (π 0) : ℤ)) * ((n₁ : ℤ) - 2) +
      (xs (π 1) : ℤ) * ((n₂ : ℤ) - (xs (π 1) : ℤ)) * ((n₂ : ℤ) - 2) +
      (xs (π 2) : ℤ) * ((n₃ : ℤ) - (xs (π 2) : ℤ)) * ((n₃ : ℤ) - 2) =
      (x₁ : ℤ) * ((n₁ : ℤ) - (x₁ : ℤ)) * ((n₁ : ℤ) - 2) +
      (x₂ : ℤ) * ((n₂ : ℤ) - (x₂ : ℤ)) * ((n₂ : ℤ) - 2) +
      (x₃ : ℤ) * ((n₃ : ℤ) - (x₃ : ℤ)) * ((n₃ : ℤ) - 2) := by
    simpa [Fin.sum_univ_three, xs, ns, hπ 0, hπ 1, hπ 2] using Equiv.sum_comp π
      (fun i : Fin 3 ↦ (xs i : ℤ) * ((ns i : ℤ) - (xs i : ℤ)) * ((ns i : ℤ) - 2))
  rw [tripartitePoly, tripartitePoly, hsumX, hsumG]

private lemma quad_term_nonneg {n x : ℕ} (hn : 1 ≤ n) (hx : x ≤ n) :
    0 ≤ (x : ℤ) * ((n : ℤ) - (x : ℤ)) * ((n : ℤ) - 2) := by
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp
  · exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)

private lemma tripartitePoly_typeA {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ}
    (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) (h3 : 3 ≤ n₃) (htypeA : n₁ + n₂ ≤ n₃)
    (hx₁ : x₁ ≤ n₁) (hx₂ : x₂ ≤ n₂) (hx₃ : x₃ ≤ n₃) :
    tripartitePoly n₁ n₂ n₃ n₁ n₂ 0 ≤ tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ ∧
    (tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ = tripartitePoly n₁ n₂ n₃ n₁ n₂ 0 ↔
      (x₁ = n₁ ∧ x₂ = n₂ ∧ x₃ = 0) ∨ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = n₃)) := by
  have hq1 := quad_term_nonneg h1 hx₁; have hq2 := quad_term_nonneg h2 hx₂
  set a : ℤ := (x₁ : ℤ) + (x₂ : ℤ); set b : ℤ := (n₁ : ℤ) + (n₂ : ℤ) - a
  set y₃ : ℤ := (n₃ : ℤ) - (x₃ : ℤ); set u : ℤ := y₃ - a; set v : ℤ := (x₃ : ℤ) - b
  set Δ : ℤ := (x₃ : ℤ) * y₃ * ((n₃ : ℤ) - 2) - u * v * (a + b + (n₃ : ℤ) - 2)
  have hdiff : tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ - tripartitePoly n₁ n₂ n₃ n₁ n₂ 0 =
      (x₁ : ℤ) * ((n₁ : ℤ) - (x₁ : ℤ)) * ((n₁ : ℤ) - 2) +
      (x₂ : ℤ) * ((n₂ : ℤ) - (x₂ : ℤ)) * ((n₂ : ℤ) - 2) + Δ := by
    rw [tripartitePoly, tripartitePoly]; simp only [Δ, a, b, y₃, u, v]; ring
  have hΔ : 0 ≤ Δ ∧ (Δ = 0 → (x₁ = n₁ ∧ x₂ = n₂ ∧ x₃ = 0) ∨ (x₁ = 0 ∧ x₂ = 0 ∧ x₃ = n₃)) := by
    by_cases huv : 0 ≤ u ∧ 0 ≤ v
    · have hid2 : Δ = a * b * ((n₃ : ℤ) - 2) + b * u * (a + b + u - 2) +
          a * v * (a + b + v - 2) := by simp only [Δ, a, b, y₃, u, v]; ring
      have t1 : 0 ≤ a * b * ((n₃ : ℤ) - 2) :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      have t2 : 0 ≤ b * u * (a + b + u - 2) := mul_nonneg (mul_nonneg (by omega) huv.1) (by omega)
      have t3 : 0 ≤ a * v * (a + b + v - 2) := mul_nonneg (mul_nonneg (by omega) huv.2) (by omega)
      refine ⟨by linarith, fun h0 ↦ ?_⟩
      rcases mul_eq_zero.mp ((mul_eq_zero.mp (by linarith :
          a * b * ((n₃ : ℤ) - 2) = 0)).resolve_right (by omega)) with ha0 | hb0
      · right; have : u = 0 := by
          by_contra hne; linarith [mul_pos (mul_pos (by omega : 0 < b) (by omega : 0 < u))
            (by omega : 0 < a + b + u - 2)]
        omega
      · left; have : v = 0 := by
          by_contra hne; linarith [mul_pos (mul_pos (by omega : 0 < a) (by omega : 0 < v))
            (by omega : 0 < a + b + v - 2)]
        omega
    · have huv_le : u * v ≤ 0 := by
        rcases le_or_gt 0 u with hu | hu
        · exact mul_nonpos_of_nonneg_of_nonpos hu (by omega)
        · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      have t1 : 0 ≤ (x₃ : ℤ) * y₃ * ((n₃ : ℤ) - 2) :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      have t2 : 0 ≤ -(u * v) * (a + b + (n₃ : ℤ) - 2) := mul_nonneg (by omega) (by omega)
      refine ⟨by simp only [Δ]; linarith, fun h0 ↦ ?_⟩; exfalso
      have ht1 : (x₃ : ℤ) * y₃ = 0 := (mul_eq_zero.mp (by simp only [Δ] at h0; linarith :
        (x₃ : ℤ) * y₃ * ((n₃ : ℤ) - 2) = 0)).resolve_right (by omega)
      have ht2 : u * v = 0 := by
        linarith [(mul_eq_zero.mp (by simp only [Δ] at h0; linarith :
          -(u * v) * (a + b + (n₃ : ℤ) - 2) = 0)).resolve_right (by omega)]
      rcases mul_eq_zero.mp ht2 with _ | _ <;> rcases mul_eq_zero.mp ht1 with _ | _ <;> omega
  refine ⟨by linarith, ⟨fun heq ↦ hΔ.2 (by linarith), ?_⟩⟩
  rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  · rfl
  · rw [tripartitePoly, tripartitePoly]; ring

private lemma tripartitePoly_F8_min {n₁ n₂ n₃ x₁ : ℕ} (h3 : 3 ≤ n₃) :
    tripartitePoly n₁ n₂ n₃ (thm2RedCount n₁ n₂ n₃) 0 n₃ ≤ tripartitePoly n₁ n₂ n₃ x₁ 0 n₃ ∧
    (tripartitePoly n₁ n₂ n₃ x₁ 0 n₃ = tripartitePoly n₁ n₂ n₃ (thm2RedCount n₁ n₂ n₃) 0 n₃ ↔
      x₁ = thm2RedCount n₁ n₂ n₃ ∨
        (thm2Den n₁ n₂ n₃ ∣ thm2Num n₁ n₂ n₃ ∧ (n₃ : ℤ) ≤ thm2Threshold n₁ n₂ n₃ ∧
          x₁ = thm2RedCount n₁ n₂ n₃ + 1)) := by
  set r := thm2RedCount n₁ n₂ n₃
  have hr_eq : (n₃ : ℤ) + (r : ℤ) = max (n₃ : ℤ) (thm2Threshold n₁ n₂ n₃) := by
    simp only [r, thm2RedCount_def]; omega
  have hspec := thm2Threshold_spec (n₁ := n₁) (n₂ := n₂) (by omega : 1 ≤ n₃)
  have hden_eq := thm2Den_eq n₁ n₂ n₃
  have hden_pos := thm2Den_pos (n₁ := n₁) (n₂ := n₂) (by omega : 1 ≤ n₃)
  have hdiff : tripartitePoly n₁ n₂ n₃ x₁ 0 n₃ - tripartitePoly n₁ n₂ n₃ r 0 n₃ =
      ((x₁ : ℤ) - (r : ℤ)) * (((n₂ : ℤ) + (n₃ : ℤ)) *
        ((x₁ : ℤ) + (r : ℤ) + 2 * (n₃ : ℤ) - 1) - thm2Num n₁ n₂ n₃) := by
    rw [tripartitePoly, tripartitePoly, thm2Num_def]; ring
  have hdiv_iff : thm2Den n₁ n₂ n₃ ∣ thm2Num n₁ n₂ n₃ ↔
      thm2Num n₁ n₂ n₃ = thm2Den n₁ n₂ n₃ * thm2Threshold n₁ n₂ n₃ :=
    ⟨fun ⟨k, hk⟩ ↦ by
      have : thm2Threshold n₁ n₂ n₃ - 1 < k := by nlinarith
      have : k ≤ thm2Threshold n₁ n₂ n₃ := by nlinarith
      rw [hk, show k = thm2Threshold n₁ n₂ n₃ by omega],
     fun h ↦ ⟨thm2Threshold n₁ n₂ n₃, h⟩⟩
  rcases lt_trichotomy x₁ r with hlt | rfl | hgt
  · have hX'gt : (n₃ : ℤ) + (r : ℤ) = thm2Threshold n₁ n₂ n₃ := by omega
    have hbr : ((n₂ : ℤ) + (n₃ : ℤ)) * ((x₁ : ℤ) + (r : ℤ) + 2 * (n₃ : ℤ) - 1) -
        thm2Num n₁ n₂ n₃ < 0 := by nlinarith
    have hlt' : tripartitePoly n₁ n₂ n₃ r 0 n₃ < tripartitePoly n₁ n₂ n₃ x₁ 0 n₃ := by
      linarith [mul_pos_of_neg_of_neg (by omega : (x₁ : ℤ) - (r : ℤ) < 0) hbr]
    exact ⟨le_of_lt hlt', ⟨fun h ↦ by linarith, by rintro (h | ⟨_, _, h⟩) <;> omega⟩⟩
  · exact ⟨le_refl _, ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩⟩
  · rcases (by omega : x₁ = r + 1 ∨ r + 1 < x₁) with rfl | hgt2
    · have hstep : tripartitePoly n₁ n₂ n₃ (r + 1) 0 n₃ - tripartitePoly n₁ n₂ n₃ r 0 n₃ =
          thm2Den n₁ n₂ n₃ * max (n₃ : ℤ) (thm2Threshold n₁ n₂ n₃) - thm2Num n₁ n₂ n₃ := by
        rw [thm2_poly_delta_F8, ← hr_eq, hden_eq]
      have hge : 0 ≤ tripartitePoly n₁ n₂ n₃ (r + 1) 0 n₃ - tripartitePoly n₁ n₂ n₃ r 0 n₃ := by
        rw [hstep]; nlinarith [le_max_right (n₃ : ℤ) (thm2Threshold n₁ n₂ n₃)]
      refine ⟨by linarith, ⟨fun heq ↦ Or.inr ?_, ?_⟩⟩
      · have hzero : thm2Den n₁ n₂ n₃ * max (n₃ : ℤ) (thm2Threshold n₁ n₂ n₃) =
            thm2Num n₁ n₂ n₃ := by linarith
        have hn3_le : (n₃ : ℤ) ≤ thm2Threshold n₁ n₂ n₃ := by
          by_contra hlt'
          rw [show max (n₃ : ℤ) (thm2Threshold n₁ n₂ n₃) = (n₃ : ℤ) by omega] at hzero; nlinarith
        rw [show max (n₃ : ℤ) (thm2Threshold n₁ n₂ n₃) = thm2Threshold n₁ n₂ n₃ by omega] at hzero
        exact ⟨hdiv_iff.mpr hzero.symm, hn3_le, rfl⟩
      · rintro (h | ⟨hdiv, hn3_le, _⟩)
        · omega
        · have hnum := hdiv_iff.mp hdiv
          rw [show max (n₃ : ℤ) (thm2Threshold n₁ n₂ n₃) = thm2Threshold n₁ n₂ n₃ by omega] at hstep
          linarith
    · have hbr : 0 < ((n₂ : ℤ) + (n₃ : ℤ)) * ((x₁ : ℤ) + (r : ℤ) + 2 * (n₃ : ℤ) - 1) -
          thm2Num n₁ n₂ n₃ := by nlinarith [le_max_right (n₃ : ℤ) (thm2Threshold n₁ n₂ n₃)]
      have hlt' : tripartitePoly n₁ n₂ n₃ r 0 n₃ < tripartitePoly n₁ n₂ n₃ x₁ 0 n₃ := by
        linarith [mul_pos (by omega : 0 < (x₁ : ℤ) - (r : ℤ)) hbr]
      exact ⟨le_of_lt hlt', ⟨fun h ↦ by linarith, by rintro (h | ⟨_, _, h⟩) <;> omega⟩⟩

private lemma tripartitePoly_pair_contra {nᵢ nⱼ nₖ xᵢ xⱼ xₖ : ℕ}
    (hsum : 5 ≤ nᵢ + nⱼ) (hi : 0 < xᵢ ∧ xᵢ < nᵢ) (hj : 0 < xⱼ ∧ xⱼ < nⱼ)
    (ha : tripartitePoly nᵢ nⱼ nₖ xᵢ xⱼ xₖ ≤ tripartitePoly nᵢ nⱼ nₖ (xᵢ + 1) (xⱼ - 1) xₖ)
    (hb : tripartitePoly nᵢ nⱼ nₖ xᵢ xⱼ xₖ ≤ tripartitePoly nᵢ nⱼ nₖ (xᵢ - 1) (xⱼ + 1) xₖ) :
    False := by
  rw [tripartitePoly, tripartitePoly] at ha hb
  rw [show ((xⱼ - 1 : ℕ) : ℤ) = (xⱼ : ℤ) - 1 by omega] at ha
  rw [show ((xᵢ - 1 : ℕ) : ℤ) = (xᵢ : ℤ) - 1 by omega] at hb
  push_cast at ha hb; linarith

private lemma tripartitePoly_two_poly_not_min {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ}
    (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) (h3 : 3 ≤ n₃) (htypeB : n₃ < n₁ + n₂)
    (hx₁ : x₁ ≤ n₁) (hx₂ : x₂ ≤ n₂) (hx₃ : x₃ ≤ n₃)
    (hXge : n₃ ≤ x₁ + x₂ + x₃) (hXle : 2 * (x₁ + x₂ + x₃) ≤ n₁ + n₂ + n₃)
    (hmin : ∀ y₁ y₂ y₃ : ℕ, y₁ ≤ n₁ → y₂ ≤ n₂ → y₃ ≤ n₃ →
      tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ ≤ tripartitePoly n₁ n₂ n₃ y₁ y₂ y₃) :
    (x₂ = 0 ∨ x₂ = n₂) ∧ (x₃ = 0 ∨ x₃ = n₃) ∨
    (x₁ = 0 ∨ x₁ = n₁) ∧ (x₃ = 0 ∨ x₃ = n₃) ∨
    (x₁ = 0 ∨ x₁ = n₁) ∧ (x₂ = 0 ∨ x₂ = n₂) := by
  have h13 : ¬((0 < x₁ ∧ x₁ < n₁) ∧ (0 < x₃ ∧ x₃ < n₃)) := fun ⟨h1', h3'⟩ ↦
    tripartitePoly_pair_contra (nₖ := n₂) (xₖ := x₂) (by omega) h1' h3'
      (by have := hmin (x₁ + 1) x₂ (x₃ - 1) (by omega) hx₂ (by omega)
          rw [tripartitePoly, tripartitePoly] at this ⊢; linarith)
      (by have := hmin (x₁ - 1) x₂ (x₃ + 1) (by omega) hx₂ (by omega)
          rw [tripartitePoly, tripartitePoly] at this ⊢; linarith)
  have h23' : ¬((0 < x₂ ∧ x₂ < n₂) ∧ (0 < x₃ ∧ x₃ < n₃)) := fun ⟨h2', h3'⟩ ↦
    tripartitePoly_pair_contra (nₖ := n₁) (xₖ := x₁) (by omega) h2' h3'
      (by have := hmin x₁ (x₂ + 1) (x₃ - 1) hx₁ (by omega) (by omega)
          rw [tripartitePoly, tripartitePoly] at this ⊢; linarith)
      (by have := hmin x₁ (x₂ - 1) (x₃ + 1) hx₁ (by omega) (by omega)
          rw [tripartitePoly, tripartitePoly] at this ⊢; linarith)
  have h12' : ¬((0 < x₁ ∧ x₁ < n₁) ∧ (0 < x₂ ∧ x₂ < n₂)) := fun ⟨h1', h2'⟩ ↦ by
    by_cases hn2 : 3 ≤ n₂
    · exact tripartitePoly_pair_contra (by omega) h1' h2'
        (hmin (x₁ + 1) (x₂ - 1) x₃ (by omega) (by omega) hx₃)
        (hmin (x₁ - 1) (x₂ + 1) x₃ (by omega) (by omega) hx₃)
    · exact h13 ⟨h1', ⟨by omega, by omega⟩⟩
  by_cases p1 : x₁ = 0 ∨ x₁ = n₁
  · by_cases p2 : x₂ = 0 ∨ x₂ = n₂
    · exact Or.inr (Or.inr ⟨p1, p2⟩)
    · by_cases p3 : x₃ = 0 ∨ x₃ = n₃
      · exact Or.inr (Or.inl ⟨p1, p3⟩)
      · exact absurd ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ h23'
  · by_cases p2 : x₂ = 0 ∨ x₂ = n₂
    · by_cases p3 : x₃ = 0 ∨ x₃ = n₃
      · exact Or.inl ⟨p2, p3⟩
      · exact absurd ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ h13
    · exact absurd ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ h12'

private lemma isExtremalCounts_swap01 {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ} (heq : n₁ = n₂)
    (h : IsExtremalCounts n₁ n₂ n₃ x₂ x₁ x₃) : IsExtremalCounts n₁ n₂ n₃ x₁ x₂ x₃ := by
  have hs : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  exact isExtremalCounts_perm (Equiv.swap 0 1) (fun i ↦ by fin_cases i <;> simp [hs, heq])
    (by simpa [hs] using h)

private lemma isExtremalCounts_swap12 {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ} (heq : n₂ = n₃)
    (h : IsExtremalCounts n₁ n₂ n₃ x₁ x₃ x₂) : IsExtremalCounts n₁ n₂ n₃ x₁ x₂ x₃ := by
  have hs : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  exact isExtremalCounts_perm (Equiv.swap 1 2) (fun i ↦ by fin_cases i <;> simp [hs, heq])
    (by simpa [hs] using h)

private lemma isExtremalCounts_swap02 {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ} (heq : n₁ = n₃)
    (h : IsExtremalCounts n₁ n₂ n₃ x₃ x₂ x₁) : IsExtremalCounts n₁ n₂ n₃ x₁ x₂ x₃ := by
  have hs : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  exact isExtremalCounts_perm (Equiv.swap 0 2) (fun i ↦ by fin_cases i <;> simp [hs, heq])
    (by simpa [hs] using h)

private lemma tripartitePoly_swap01 {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ} (heq : n₁ = n₂) :
    tripartitePoly n₁ n₂ n₃ x₂ x₁ x₃ = tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ := by
  subst heq; rw [tripartitePoly, tripartitePoly]; ring

private lemma tripartitePoly_swap12 {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ} (heq : n₂ = n₃) :
    tripartitePoly n₁ n₂ n₃ x₁ x₃ x₂ = tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ := by
  subst heq; rw [tripartitePoly, tripartitePoly]; ring

private lemma tripartitePoly_swap02 {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ} (heq : n₁ = n₃) :
    tripartitePoly n₁ n₂ n₃ x₃ x₂ x₁ = tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ := by
  subst heq; rw [tripartitePoly, tripartitePoly]; ring

private lemma typeB_F8_target {n₁ n₂ n₃ x₁ x₂ x₃ z₁ : ℕ}
    (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) (h3 : 3 ≤ n₃) (htypeB : n₃ < n₁ + n₂)
    (hmin : ∀ y₁ y₂ y₃ : ℕ, y₁ ≤ n₁ → y₂ ≤ n₂ → y₃ ≤ n₃ →
      tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ ≤ tripartitePoly n₁ n₂ n₃ y₁ y₂ y₃)
    (heq : tripartitePoly n₁ n₂ n₃ z₁ 0 n₃ = tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃) :
    IsThm2TargetCounts n₁ n₂ n₃ z₁ 0 n₃ := by
  have hle := hmin (thm2RedCount n₁ n₂ n₃) 0 n₃
    (thm2RedCount_le h1 h12 h23 htypeB) (Nat.zero_le _) (le_refl _)
  have hf8 := tripartitePoly_F8_min (n₁ := n₁) (n₂ := n₂) (x₁ := z₁) h3
  have hnotA : ¬(n₁ + n₂ ≤ n₃) := by omega
  rw [isThm2TargetCounts_iff]; simp only [hnotA, ↓reduceIte, true_and]
  exact hf8.2.mp (by linarith)

private lemma typeB_F6_isExtremal {n₁ n₂ n₃ y₁ : ℕ}
    (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) (h3 : 3 ≤ n₃) (htypeB : n₃ < n₁ + n₂)
    (hy₁ : y₁ ≤ n₁) (hmin : ∀ z₁ z₂ z₃ : ℕ, z₁ ≤ n₁ → z₂ ≤ n₂ → z₃ ≤ n₃ →
      tripartitePoly n₁ n₂ n₃ y₁ n₂ 0 ≤ tripartitePoly n₁ n₂ n₃ z₁ z₂ z₃) :
    IsExtremalCounts n₁ n₂ n₃ y₁ n₂ 0 := by
  refine isExtremalCounts_symm hy₁ (le_refl n₂) (Nat.zero_le n₃) (isExtremalCounts_of_target ?_)
  have hsym := tripartitePoly_symm (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
    hy₁ (le_refl n₂) (Nat.zero_le n₃)
  simpa [Nat.sub_self, Nat.sub_zero] using typeB_F8_target h1 h12 h23 h3 htypeB hmin
    (by simpa [Nat.sub_self, Nat.sub_zero] using hsym)

private lemma eq_zero_or_of_mul3_le {a b c d : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : d = a * b * c) (hle : d ≤ 0) : a = 0 ∨ b = 0 := by
  have hge : 0 ≤ a * b * c := mul_nonneg (mul_nonneg ha hb) (le_of_lt hc)
  exact mul_eq_zero.mp ((mul_eq_zero.mp (by linarith : a * b * c = 0)).resolve_right (by omega))

private lemma typeB_min_isExtremalCounts_of_half {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ}
    (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) (h3 : 3 ≤ n₃) (htypeB : n₃ < n₁ + n₂)
    (hx₁ : x₁ ≤ n₁) (hx₂ : x₂ ≤ n₂) (hx₃ : x₃ ≤ n₃)
    (hXle : 2 * (x₁ + x₂ + x₃) ≤ n₁ + n₂ + n₃)
    (hmin : ∀ y₁ y₂ y₃ : ℕ, y₁ ≤ n₁ → y₂ ≤ n₂ → y₃ ≤ n₃ →
      tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ ≤ tripartitePoly n₁ n₂ n₃ y₁ y₂ y₃) :
    IsExtremalCounts n₁ n₂ n₃ x₁ x₂ x₃ := by
  have hXge : n₃ ≤ x₁ + x₂ + x₃ := by
    by_contra hlt
    have h0 := hmin 0 0 n₃ (Nat.zero_le _) (Nat.zero_le _) (le_refl _)
    have hq1 := quad_term_nonneg h1 hx₁; have hq2 := quad_term_nonneg (by omega : 1 ≤ n₂) hx₂
    have hq3 := quad_term_nonneg (by omega : 1 ≤ n₃) hx₃
    have hdiff : tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ - tripartitePoly n₁ n₂ n₃ 0 0 n₃ =
        (x₁ : ℤ) * ((n₁ : ℤ) - (x₁ : ℤ)) * ((n₁ : ℤ) - 2) +
        (x₂ : ℤ) * ((n₂ : ℤ) - (x₂ : ℤ)) * ((n₂ : ℤ) - 2) +
        (x₃ : ℤ) * ((n₃ : ℤ) - (x₃ : ℤ)) * ((n₃ : ℤ) - 2) +
        ((n₃ : ℤ) - ((x₁ : ℤ) + (x₂ : ℤ) + (x₃ : ℤ))) *
          ((n₁ : ℤ) + (n₂ : ℤ) - ((x₁ : ℤ) + (x₂ : ℤ) + (x₃ : ℤ))) *
          ((n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ) - 2) := by rw [tripartitePoly, tripartitePoly]; ring
    linarith [mul_pos (mul_pos (by omega : 0 < (n₃ : ℤ) - ((x₁ : ℤ) + (x₂ : ℤ) + (x₃ : ℤ)))
      (by omega : 0 < (n₁ : ℤ) + (n₂ : ℤ) - ((x₁ : ℤ) + (x₂ : ℤ) + (x₃ : ℤ))))
      (by omega : 0 < (n₁ : ℤ) + (n₂ : ℤ) + (n₃ : ℤ) - 2)]
  rcases tripartitePoly_two_poly_not_min h1 h12 h23 h3 htypeB hx₁ hx₂ hx₃ hXge hXle hmin with
    ⟨h2 | h2, h3' | h3'⟩ | ⟨h1' | h1', h3' | h3'⟩ | ⟨h1' | h1', h2 | h2⟩
  · subst x₂; subst x₃
    have h13 : n₁ = n₃ := by omega
    have : x₁ = n₁ := by omega
    subst x₁; refine isExtremalCounts_swap02 h13 (isExtremalCounts_of_target ?_)
    simpa only [h13] using typeB_F8_target h1 h12 h23 h3 htypeB hmin
      (by simpa [h13] using tripartitePoly_swap02 (n₂ := n₂) (x₁ := n₁) (x₂ := 0) (x₃ := 0) h13)
  · subst x₂; subst x₃
    exact isExtremalCounts_of_target (typeB_F8_target h1 h12 h23 h3 htypeB hmin rfl)
  · subst x₂; subst x₃
    exact typeB_F6_isExtremal h1 h12 h23 h3 htypeB hx₁ hmin
  · omega
  · subst x₁; subst x₃
    have h23' : n₂ = n₃ := by omega
    have : x₂ = n₂ := by omega
    subst x₂; refine isExtremalCounts_swap12 h23' (isExtremalCounts_of_target ?_)
    simpa only [h23'] using typeB_F8_target h1 h12 h23 h3 htypeB hmin
      (by simpa [h23'] using tripartitePoly_swap12 (n₁ := n₁) (x₁ := 0) (x₂ := n₂) (x₃ := 0) h23')
  · subst x₁; subst x₃
    have hle8 := hmin x₂ 0 n₃ (by omega) (Nat.zero_le _) (le_refl _)
    rcases eq_zero_or_of_mul3_le (by omega) (by omega) (by omega)
      (by rw [tripartitePoly, tripartitePoly]; ring :
        tripartitePoly n₁ n₂ n₃ 0 x₂ n₃ - tripartitePoly n₁ n₂ n₃ x₂ 0 n₃ =
          (x₂ : ℤ) * ((n₂ : ℤ) - (n₁ : ℤ)) * ((n₁ : ℤ) + (n₂ : ℤ) - (x₂ : ℤ) - 2)) (by linarith)
      with hx20 | hn12
    · have : x₂ = 0 := by omega
      subst x₂; exact isExtremalCounts_of_target (typeB_F8_target h1 h12 h23 h3 htypeB hmin rfl)
    · have h12' : n₁ = n₂ := by omega
      exact isExtremalCounts_swap01 h12' (isExtremalCounts_of_target
        (typeB_F8_target h1 h12 h23 h3 htypeB hmin (tripartitePoly_swap01 h12')))
  · subst x₁; subst x₃
    have hle6 := hmin (n₁ + x₂ - n₂) n₂ 0 (by omega) (le_refl _) (Nat.zero_le _)
    have hc : ((n₁ + x₂ - n₂ : ℕ) : ℤ) = (n₁ : ℤ) + (x₂ : ℤ) - (n₂ : ℤ) := by omega
    have h12' : n₁ = n₂ := by
      rcases eq_zero_or_of_mul3_le (by omega) (by omega) (by omega)
        (by rw [tripartitePoly, tripartitePoly, hc]; ring :
          tripartitePoly n₁ n₂ n₃ n₁ x₂ 0 - tripartitePoly n₁ n₂ n₃ (n₁ + x₂ - n₂) n₂ 0 =
            ((n₂ : ℤ) - (x₂ : ℤ)) * ((n₂ : ℤ) - (n₁ : ℤ)) * ((n₁ : ℤ) + (x₂ : ℤ) - 2))
        (by linarith) with _ | _ <;> omega
    refine isExtremalCounts_swap01 h12' ?_
    simpa only [h12'] using typeB_F6_isExtremal h1 h12 h23 h3 htypeB (y₁ := x₂) (by omega)
      fun z₁ z₂ z₃ hz₁ hz₂ hz₃ ↦ by
        rw [show tripartitePoly n₁ n₂ n₃ x₂ n₂ 0 = tripartitePoly n₁ n₂ n₃ n₁ x₂ 0 by
          simpa [h12'] using tripartitePoly_swap01 (n₃ := n₃) (x₁ := n₁) (x₂ := x₂) (x₃ := 0) h12']
        exact hmin z₁ z₂ z₃ hz₁ hz₂ hz₃
  · omega
  · subst x₁; subst x₂
    have : x₃ = n₃ := by omega
    subst x₃; exact isExtremalCounts_of_target (typeB_F8_target h1 h12 h23 h3 htypeB hmin rfl)
  · subst x₁; subst x₂
    have hle6 := hmin x₃ n₂ 0 (by omega) (le_refl _) (Nat.zero_le _)
    rcases eq_zero_or_of_mul3_le (by omega) (by omega) (by omega)
      (by rw [tripartitePoly, tripartitePoly]; ring :
        tripartitePoly n₁ n₂ n₃ 0 n₂ x₃ - tripartitePoly n₁ n₂ n₃ x₃ n₂ 0 =
          (x₃ : ℤ) * ((n₃ : ℤ) - (n₁ : ℤ)) * ((n₁ : ℤ) + (n₃ : ℤ) - (x₃ : ℤ) - 2)) (by linarith)
      with hx30 | hn13
    · have : x₃ = 0 := by omega
      subst x₃; have h23' : n₂ = n₃ := by omega
      refine isExtremalCounts_swap12 h23' (isExtremalCounts_of_target ?_)
      simpa only [h23'] using typeB_F8_target h1 h12 h23 h3 htypeB hmin
        (by simpa [h23'] using tripartitePoly_swap12 (n₁ := n₁) (x₁ := 0) (x₂ := n₂) (x₃ := 0) h23')
    · have h13' : n₁ = n₃ := by omega
      refine isExtremalCounts_swap02 h13' (typeB_F6_isExtremal h1 h12 h23 h3 htypeB (by omega) ?_)
      intro z₁ z₂ z₃ hz₁ hz₂ hz₃; rw [tripartitePoly_swap02 h13']; exact hmin z₁ z₂ z₃ hz₁ hz₂ hz₃
  · subst x₁; subst x₂
    have hle4 := hmin n₁ x₃ 0 (le_refl _) (by omega) (Nat.zero_le _)
    have hle6 := hmin (n₁ + x₃ - n₂) n₂ 0 (by omega) (le_refl _) (Nat.zero_le _)
    have hc : ((n₁ + x₃ - n₂ : ℕ) : ℤ) = (n₁ : ℤ) + (x₃ : ℤ) - (n₂ : ℤ) := by omega
    have hdiff54 : tripartitePoly n₁ n₂ n₃ n₁ 0 x₃ - tripartitePoly n₁ n₂ n₃ n₁ x₃ 0 =
        (x₃ : ℤ) * ((n₃ : ℤ) - (n₂ : ℤ)) * ((n₂ : ℤ) + (n₃ : ℤ) - (x₃ : ℤ) - 2) := by
      rw [tripartitePoly, tripartitePoly]; ring
    have h23' : n₂ = n₃ := by
      rcases eq_zero_or_of_mul3_le (by omega) (by omega) (by omega) hdiff54 (by linarith)
        with _ | _ <;> omega
    have h12' : n₁ = n₂ := by
      have hge54 : 0 ≤ (x₃ : ℤ) * ((n₃ : ℤ) - (n₂ : ℤ)) * ((n₂ : ℤ) + (n₃ : ℤ) - (x₃ : ℤ) - 2) :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      rcases eq_zero_or_of_mul3_le (by omega) (by omega) (by omega)
        (by rw [tripartitePoly, tripartitePoly, hc]; ring :
          tripartitePoly n₁ n₂ n₃ n₁ x₃ 0 - tripartitePoly n₁ n₂ n₃ (n₁ + x₃ - n₂) n₂ 0 =
            ((n₂ : ℤ) - (x₃ : ℤ)) * ((n₂ : ℤ) - (n₁ : ℤ)) * ((n₁ : ℤ) + (x₃ : ℤ) - 2))
        (by linarith) with _ | _ <;> omega
    have h13' : n₁ = n₃ := h12'.trans h23'
    refine isExtremalCounts_swap02 h13' (isExtremalCounts_of_target ?_)
    simpa only [h13'] using typeB_F8_target h1 h12 h23 h3 htypeB hmin
      (by simpa [h13'] using tripartitePoly_swap02 (n₂ := n₂) (x₁ := n₁) (x₂ := 0) (x₃ := x₃) h13')
  · omega

private lemma tripartitePoly_isExtremalCounts_eq {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ}
    (h3 : 3 ≤ n₃) (hx₁ : x₁ ≤ n₁) (hx₂ : x₂ ≤ n₂) (hx₃ : x₃ ≤ n₃)
    (hext : IsExtremalCounts n₁ n₂ n₃ x₁ x₂ x₃) :
    tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ =
      if n₁ + n₂ ≤ n₃ then tripartitePoly n₁ n₂ n₃ n₁ n₂ 0
      else tripartitePoly n₁ n₂ n₃ (thm2RedCount n₁ n₂ n₃) 0 n₃ := by
  obtain ⟨b, π, hsz, htgt⟩ := hext
  let ns : Fin 3 → ℕ := ![n₁, n₂, n₃]; let xs : Fin 3 → ℕ := ![x₁, x₂, x₃]
  let f : Fin 3 → ℕ := fun i ↦ if b then ns (π i) - xs (π i) else xs (π i)
  have hfeq : tripartitePoly n₁ n₂ n₃ (f 0) (f 1) (f 2) = tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ := by
    have hperm := tripartitePoly_perm (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (x₁ := x₁) (x₂ := x₂)
      (x₃ := x₃) π hsz
    cases b
    · simpa [f, xs] using hperm
    · have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      have hle : ∀ i : Fin 3, xs (π i) ≤ ns (π i) := fun i ↦ by
        rcases hfin3 (π i) with hi | hi | hi <;> simp [xs, ns, hi, hx₁, hx₂, hx₃]
      have hsym := tripartitePoly_symm (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)
        (x₁ := xs (π 0)) (x₂ := xs (π 1)) (x₃ := xs (π 2)) (by simpa [ns, hsz 0] using hle 0)
        (by simpa [ns, hsz 1] using hle 1) (by simpa [ns, hsz 2] using hle 2)
      rw [show f 0 = n₁ - xs (π 0) by simp [f, ns, hsz 0],
        show f 1 = n₂ - xs (π 1) by simp [f, ns, hsz 1],
        show f 2 = n₃ - xs (π 2) by simp [f, ns, hsz 2]]
      exact hsym.trans hperm
  rw [← hfeq]
  have htgt' : IsThm2TargetCounts n₁ n₂ n₃ (f 0) (f 1) (f 2) := htgt
  rw [isThm2TargetCounts_iff] at htgt'
  split_ifs with hA
  · simp only [hA, ↓reduceIte] at htgt'; rw [htgt'.1, htgt'.2.1, htgt'.2.2]
  · simp only [hA, ↓reduceIte] at htgt'; rw [htgt'.1, htgt'.2.1]
    exact (tripartitePoly_F8_min (n₁ := n₁) (n₂ := n₂) (x₁ := f 0) h3).2.mpr htgt'.2.2

private lemma tripartitePoly_isMin_iff {n₁ n₂ n₃ x₁ x₂ x₃ : ℕ}
    (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) (h3 : 3 ≤ n₃)
    (hx₁ : x₁ ≤ n₁) (hx₂ : x₂ ≤ n₂) (hx₃ : x₃ ≤ n₃) :
    (∀ y₁ y₂ y₃ : ℕ, y₁ ≤ n₁ → y₂ ≤ n₂ → y₃ ≤ n₃ →
      tripartitePoly n₁ n₂ n₃ x₁ x₂ x₃ ≤ tripartitePoly n₁ n₂ n₃ y₁ y₂ y₃) ↔
    IsExtremalCounts n₁ n₂ n₃ x₁ x₂ x₃ := by
  by_cases hA : n₁ + n₂ ≤ n₃
  · have htypeA := fun (y₁ y₂ y₃ : ℕ) (hy₁ : y₁ ≤ n₁) (hy₂ : y₂ ≤ n₂) (hy₃ : y₃ ≤ n₃) ↦
      tripartitePoly_typeA h1 (by omega : 1 ≤ n₂) h3 hA hy₁ hy₂ hy₃
    constructor
    · intro hmin
      have heq := le_antisymm (hmin n₁ n₂ 0 (le_refl _) (le_refl _) (Nat.zero_le _))
        (htypeA x₁ x₂ x₃ hx₁ hx₂ hx₃).1
      rcases (htypeA x₁ x₂ x₃ hx₁ hx₂ hx₃).2.mp heq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact isExtremalCounts_of_target (by rw [isThm2TargetCounts_iff]; simp [hA])
      · refine isExtremalCounts_symm (Nat.zero_le _) (Nat.zero_le _) (le_refl _)
          (isExtremalCounts_of_target (by rw [isThm2TargetCounts_iff]; simp [hA]))
    · intro hext y₁ y₂ y₃ hy₁ hy₂ hy₃
      have hval := tripartitePoly_isExtremalCounts_eq h3 hx₁ hx₂ hx₃ hext
      simp only [hA, ↓reduceIte] at hval; rw [hval]; exact (htypeA y₁ y₂ y₃ hy₁ hy₂ hy₃).1
  · have htypeB : n₃ < n₁ + n₂ := by omega
    have hmin_imp : ∀ a₁ a₂ a₃ : ℕ, a₁ ≤ n₁ → a₂ ≤ n₂ → a₃ ≤ n₃ →
        (∀ y₁ y₂ y₃ : ℕ, y₁ ≤ n₁ → y₂ ≤ n₂ → y₃ ≤ n₃ →
          tripartitePoly n₁ n₂ n₃ a₁ a₂ a₃ ≤ tripartitePoly n₁ n₂ n₃ y₁ y₂ y₃) →
        IsExtremalCounts n₁ n₂ n₃ a₁ a₂ a₃ := fun a₁ a₂ a₃ ha₁ ha₂ ha₃ hmin ↦ by
      by_cases hhalf : 2 * (a₁ + a₂ + a₃) ≤ n₁ + n₂ + n₃
      · exact typeB_min_isExtremalCounts_of_half h1 h12 h23 h3 htypeB ha₁ ha₂ ha₃ hhalf hmin
      · refine isExtremalCounts_symm ha₁ ha₂ ha₃
          (typeB_min_isExtremalCounts_of_half h1 h12 h23 h3 htypeB
            (by omega) (by omega) (by omega) (by omega) fun y₁ y₂ y₃ hy₁ hy₂ hy₃ ↦ ?_)
        rw [tripartitePoly_symm ha₁ ha₂ ha₃]; exact hmin y₁ y₂ y₃ hy₁ hy₂ hy₃
    refine ⟨hmin_imp x₁ x₂ x₃ hx₁ hx₂ hx₃, fun hext y₁ y₂ y₃ hy₁ hy₂ hy₃ ↦ ?_⟩
    obtain ⟨⟨m₁, m₂, m₃⟩, _, hm_min⟩ :=
      (Finset.univ : Finset (Fin (n₁ + 1) × Fin (n₂ + 1) × Fin (n₃ + 1))).exists_min_image
        (fun p ↦ tripartitePoly n₁ n₂ n₃ p.1.1 p.2.1.1 p.2.2.1)
        ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩), Finset.mem_univ _⟩
    have hm_all : ∀ z₁ z₂ z₃ : ℕ, z₁ ≤ n₁ → z₂ ≤ n₂ → z₃ ≤ n₃ →
        tripartitePoly n₁ n₂ n₃ m₁.1 m₂.1 m₃.1 ≤ tripartitePoly n₁ n₂ n₃ z₁ z₂ z₃ :=
      fun z₁ z₂ z₃ hz₁ hz₂ hz₃ ↦ hm_min (⟨z₁, by omega⟩, ⟨z₂, by omega⟩, ⟨z₃, by omega⟩)
        (Finset.mem_univ _)
    have hx_val := tripartitePoly_isExtremalCounts_eq h3 hx₁ hx₂ hx₃ hext
    have hm_val := tripartitePoly_isExtremalCounts_eq h3 (by omega : m₁.1 ≤ n₁)
      (by omega : m₂.1 ≤ n₂) (by omega : m₃.1 ≤ n₃)
      (hmin_imp m₁.1 m₂.1 m₃.1 (by omega) (by omega) (by omega) hm_all)
    simp only [hA, ↓reduceIte] at hx_val hm_val; rw [hx_val, ← hm_val]
    exact hm_all y₁ y₂ y₃ hy₁ hy₂ hy₃

/-! ### Main Classification Theorems -/

private lemma isThm2Extremal_iff_isExtremalCounts {V : Type*} [Fintype V] {n₁ n₂ n₃ : ℕ}
    (cls : V → Fin 3) (hc0 : classSize cls 0 = n₁) (hc1 : classSize cls 1 = n₂)
    (hc2 : classSize cls 2 = n₃) (c : V → Fin 2) :
    IsThm2Extremal cls n₁ n₂ n₃ c ↔
      IsExtremalCounts n₁ n₂ n₃ (colorClassCount cls c 0 0) (colorClassCount cls c 0 1)
        (colorClassCount cls c 0 2) := by
  have hfin2 : ∀ γ : Fin 2, γ = 0 ∨ γ = 1 := by decide
  have hns : ∀ i : Fin 3, classSize cls i = (![n₁, n₂, n₃] : Fin 3 → ℕ) i :=
    fun i ↦ by fin_cases i <;> simp [hc0, hc1, hc2]
  have hxs : ∀ i : Fin 3, colorClassCount cls c 0 i =
      (![colorClassCount cls c 0 0, colorClassCount cls c 0 1,
        colorClassCount cls c 0 2] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> rfl
  constructor
  · rintro ⟨σ, π, hsz, htgt⟩
    rcases hfin2 (σ 0) with h0 | h0
    · exact ⟨false, π, fun i ↦ by simpa only [← hns] using hsz i,
        by simpa only [Bool.false_eq_true, ↓reduceIte, ← hxs, h0] using htgt⟩
    · refine ⟨true, π, fun i ↦ by simpa only [← hns] using hsz i, ?_⟩
      have h1 : ∀ i : Fin 3, (![n₁, n₂, n₃] : Fin 3 → ℕ) (π i) -
          (![colorClassCount cls c 0 0, colorClassCount cls c 0 1,
            colorClassCount cls c 0 2] : Fin 3 → ℕ) (π i) = colorClassCount cls c (σ 0) (π i) :=
        fun i ↦ by rw [← hns, ← hxs, h0, colorClassCount_fin2_one]
      simpa only [↓reduceIte, h1] using htgt
  · rintro ⟨b, π, hsz, htgt⟩
    cases b
    · exact ⟨Equiv.refl (Fin 2), π, fun i ↦ by simpa only [hns] using hsz i,
        by simpa only [Equiv.refl_apply, Bool.false_eq_true, ↓reduceIte, ← hxs] using htgt⟩
    · refine ⟨Equiv.swap (0 : Fin 2) 1, π, fun i ↦ by simpa only [hns] using hsz i, ?_⟩
      have h1 : ∀ i : Fin 3, colorClassCount cls c (Equiv.swap (0 : Fin 2) 1 0) (π i) =
          (![n₁, n₂, n₃] : Fin 3 → ℕ) (π i) - (![colorClassCount cls c 0 0,
            colorClassCount cls c 0 1, colorClassCount cls c 0 2] : Fin 3 → ℕ) (π i) :=
        fun i ↦ by simp [← hns, ← hxs, colorClassCount_fin2_one]
      simpa only [↓reduceIte, h1] using htgt

/-- Repaired classification of minimizing `2`-colorings of any complete tripartite `3`-uniform
hypergraph with class sizes `1 ≤ n₁ ≤ n₂ ≤ n₃` and `3 ≤ n₃`: a coloring `c` minimizes
`monochromaticEdgeCount` if and only if `IsThm2Extremal cls n₁ n₂ n₃ c`. -/
theorem theorem_two_isMin_iff {V : Type*} [Fintype V] {n₁ n₂ n₃ : ℕ}
    (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) (h3 : 3 ≤ n₃)
    (cls : V → Fin 3) (hc0 : classSize cls 0 = n₁) (hc1 : classSize cls 1 = n₂)
    (hc2 : classSize cls 2 = n₃) (c : V → Fin 2) :
    (∀ c' : V → Fin 2, monochromaticEdgeCount (completeMultipartite 3 cls) c ≤
      monochromaticEdgeCount (completeMultipartite 3 cls) c') ↔
    IsThm2Extremal cls n₁ n₂ n₃ c := by
  have hx0 : colorClassCount cls c 0 0 ≤ n₁ := hc0 ▸ colorClassCount_le_classSize cls c 0 0
  have hx1 : colorClassCount cls c 0 1 ≤ n₂ := hc1 ▸ colorClassCount_le_classSize cls c 0 1
  have hx2 : colorClassCount cls c 0 2 ≤ n₃ := hc2 ▸ colorClassCount_le_classSize cls c 0 2
  rw [isThm2Extremal_iff_isExtremalCounts cls hc0 hc1 hc2 c,
    ← tripartitePoly_isMin_iff h1 h12 h23 h3 hx0 hx1 hx2]
  constructor
  · intro hmin y₁ y₂ y₃ hy₁ hy₂ hy₃
    let a : Fin 2 → Fin 3 → ℕ := fun γ i ↦
      if γ = 0 then (![y₁, y₂, y₃] : Fin 3 → ℕ) i
      else classSize cls i - (![y₁, y₂, y₃] : Fin 3 → ℕ) i
    have ha : ∀ i : Fin 3, ∑ γ : Fin 2, a γ i = classSize cls i := fun i ↦ by
      rw [Fin.sum_univ_two]; fin_cases i <;> simp [a, hc0, hc1, hc2] <;> omega
    obtain ⟨c', hc'⟩ := exists_coloring_of_colorClassCount cls a ha
    have hZ : 2 * (monochromaticEdgeCount (completeMultipartite 3 cls) c : ℤ) ≤
        2 * (monochromaticEdgeCount (completeMultipartite 3 cls) c' : ℤ) := by
      have := hmin c'; omega
    rw [monochromaticEdgeCount_eq_tripartiteObj cls hc0 hc1 hc2 c,
      monochromaticEdgeCount_eq_tripartiteObj cls hc0 hc1 hc2 c', hc' 0 0, hc' 0 1, hc' 0 2] at hZ
    simp only [a, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hZ
    rw [two_mul_tripartiteObj_int hx0 hx1 hx2, two_mul_tripartiteObj_int hy₁ hy₂ hy₃] at hZ
    linarith
  · intro hmin c'
    have hy0 : colorClassCount cls c' 0 0 ≤ n₁ := hc0 ▸ colorClassCount_le_classSize cls c' 0 0
    have hy1 : colorClassCount cls c' 0 1 ≤ n₂ := hc1 ▸ colorClassCount_le_classSize cls c' 0 1
    have hy2 : colorClassCount cls c' 0 2 ≤ n₃ := hc2 ▸ colorClassCount_le_classSize cls c' 0 2
    have h1' := two_mul_tripartiteObj_int hx0 hx1 hx2
    have h2' := two_mul_tripartiteObj_int hy0 hy1 hy2
    have := hmin _ _ _ hy0 hy1 hy2
    rw [monochromaticEdgeCount_eq_tripartiteObj cls hc0 hc1 hc2 c,
      monochromaticEdgeCount_eq_tripartiteObj cls hc0 hc1 hc2 c']; omega

/-- Concrete specialization of `theorem_two_isMin_iff` to
`completeMultipartiteOfSizes ![n₁, n₂, n₃] 3`. -/
theorem theorem_two_tripartite_isMin_iff {n₁ n₂ n₃ : ℕ}
    (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) (h3 : 3 ≤ n₃)
    (c : ((i : Fin 3) × Fin ((![n₁, n₂, n₃] : Fin 3 → ℕ) i)) → Fin 2) :
    (∀ c' : ((i : Fin 3) × Fin ((![n₁, n₂, n₃] : Fin 3 → ℕ) i)) → Fin 2,
      monochromaticEdgeCount (completeMultipartiteOfSizes ![n₁, n₂, n₃] 3) c ≤
        monochromaticEdgeCount (completeMultipartiteOfSizes ![n₁, n₂, n₃] 3) c') ↔
    IsThm2Extremal Sigma.fst n₁ n₂ n₃ c := by
  rw [completeMultipartiteOfSizes_def]
  exact theorem_two_isMin_iff h1 h12 h23 h3 Sigma.fst (classSize_sigma_fst ![n₁, n₂, n₃] 0)
    (classSize_sigma_fst ![n₁, n₂, n₃] 1) (classSize_sigma_fst ![n₁, n₂, n₃] 2) c

/-- In the `(2, n, n + 1)` family (`2 ≤ n`), `thm2Den` divides `thm2Num` with exact threshold
`n + 1`, so both `(0, 0, n + 1)` and `(1, 0, n + 1)` are target minimizing count tuples. -/
theorem theorem_two_two_n_n_succ {n : ℕ} (hn : 2 ≤ n) :
    thm2Den 2 n (n + 1) ∣ thm2Num 2 n (n + 1) ∧ thm2Threshold 2 n (n + 1) = (n : ℤ) + 1 ∧
    thm2RedCount 2 n (n + 1) = 0 ∧ IsThm2TargetCounts 2 n (n + 1) 0 0 (n + 1) ∧
    IsThm2TargetCounts 2 n (n + 1) 1 0 (n + 1) := by
  have hnum : thm2Num 2 n (n + 1) = thm2Den 2 n (n + 1) * ((n : ℤ) + 1) := by
    rw [thm2Num_def, thm2Den_def]; push_cast; ring
  have hdiv : thm2Den 2 n (n + 1) ∣ thm2Num 2 n (n + 1) := ⟨(n : ℤ) + 1, hnum⟩
  have hthr : thm2Threshold 2 n (n + 1) = (n : ℤ) + 1 := by
    have := thm2Den_pos (n₁ := 2) (n₂ := n) (by omega : 1 ≤ n + 1)
    have := thm2Threshold_spec (n₁ := 2) (n₂ := n) (by omega : 1 ≤ n + 1); nlinarith
  have hred : thm2RedCount 2 n (n + 1) = 0 := by rw [thm2RedCount_def, hthr]; push_cast; simp
  have hnotA : ¬(2 + n ≤ n + 1) := by omega
  exact ⟨hdiv, hthr, hred, by rw [isThm2TargetCounts_iff]; simp [hnotA, hred],
    by rw [isThm2TargetCounts_iff]; simp [hnotA, hred, hthr, hdiv]⟩

/-! ### Counterexamples to Statement Discrepancies in the Source Theorem -/

private def mkCol (n₁ n₂ n₃ k₁ k₂ k₃ : ℕ) :
    ((i : Fin 3) × Fin ((![n₁, n₂, n₃] : Fin 3 → ℕ) i)) → Fin 2 :=
  fun v ↦ if v.2.1 < (![k₁, k₂, k₃] : Fin 3 → ℕ) v.1 then 0 else 1

private lemma count_mkCol {n₁ n₂ n₃ k₁ k₂ k₃ : ℕ}
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hk₃ : k₃ ≤ n₃) (i : Fin 3) :
    colorClassCount Sigma.fst (mkCol n₁ n₂ n₃ k₁ k₂ k₃) 0 i = (![k₁, k₂, k₃] : Fin 3 → ℕ) i := by
  have hki : (![k₁, k₂, k₃] : Fin 3 → ℕ) i ≤ (![n₁, n₂, n₃] : Fin 3 → ℕ) i := by
    fin_cases i <;> simpa
  rw [colorClassCount_def]
  refine (Finset.card_bij (s := (Finset.univ : Finset (Fin ((![k₁, k₂, k₃] : Fin 3 → ℕ) i))))
    (fun j _ ↦ ⟨i, ⟨j.1, lt_of_lt_of_le j.2 hki⟩⟩) (fun j _ ↦ by simp [mkCol, j.2])
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using h)) ?_).symm.trans (Finset.card_fin _)
  rintro ⟨i', j⟩ hv; rw [Finset.mem_filter] at hv; rcases hv with ⟨_, hi', hcv⟩
  dsimp only at hi'; subst hi'
  have hjlt : j.1 < (![k₁, k₂, k₃] : Fin 3 → ℕ) i' := by
    by_contra hge; simp [mkCol, hge] at hcv
  exact ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, rfl⟩

private lemma colorCount_mkCol {n₁ n₂ n₃ k₁ k₂ k₃ : ℕ}
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hk₃ : k₃ ≤ n₃) :
    colorCount (mkCol n₁ n₂ n₃ k₁ k₂ k₃) 0 = k₁ + k₂ + k₃ := by
  rw [← sum_colorClassCount_over_classes Sigma.fst, Fin.sum_univ_three,
    count_mkCol hk₁ hk₂ hk₃ 0, count_mkCol hk₁ hk₂ hk₃ 1, count_mkCol hk₁ hk₂ hk₃ 2]; rfl

private lemma edges_mkCol {n₁ n₂ n₃ k₁ k₂ k₃ : ℕ}
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hk₃ : k₃ ≤ n₃) :
    monochromaticEdgeCount (completeMultipartiteOfSizes ![n₁, n₂, n₃] 3)
      (mkCol n₁ n₂ n₃ k₁ k₂ k₃) = tripartiteObj n₁ n₂ n₃ k₁ k₂ k₃ := by
  rw [completeMultipartiteOfSizes_def,
    monochromaticEdgeCount_eq_tripartiteObj Sigma.fst (classSize_sigma_fst ![n₁, n₂, n₃] 0)
      (classSize_sigma_fst ![n₁, n₂, n₃] 1) (classSize_sigma_fst ![n₁, n₂, n₃] 2),
    count_mkCol hk₁ hk₂ hk₃ 0, count_mkCol hk₁ hk₂ hk₃ 1, count_mkCol hk₁ hk₂ hk₃ 2]; rfl

private lemma isMin_mkCol {n₁ n₂ n₃ k₁ k₂ k₃ : ℕ}
    (h1 : 1 ≤ n₁) (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) (h3 : 3 ≤ n₃)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hk₃ : k₃ ≤ n₃)
    (htgt : IsThm2TargetCounts n₁ n₂ n₃ k₁ k₂ k₃) :
    ∀ c' : ((i : Fin 3) × Fin ((![n₁, n₂, n₃] : Fin 3 → ℕ) i)) → Fin 2,
      monochromaticEdgeCount (completeMultipartiteOfSizes ![n₁, n₂, n₃] 3)
        (mkCol n₁ n₂ n₃ k₁ k₂ k₃) ≤
      monochromaticEdgeCount (completeMultipartiteOfSizes ![n₁, n₂, n₃] 3) c' := by
  rw [theorem_two_tripartite_isMin_iff h1 h12 h23 h3]
  refine ⟨Equiv.refl (Fin 2), Equiv.refl (Fin 3), fun _ ↦ rfl, ?_⟩
  simpa [count_mkCol hk₁ hk₂ hk₃] using htgt

private lemma thm2Threshold_eq_of_mul {n₁ n₂ n₃ : ℕ} {q : ℤ} (h3 : 1 ≤ n₃)
    (hmul : thm2Num n₁ n₂ n₃ = thm2Den n₁ n₂ n₃ * q) : thm2Threshold n₁ n₂ n₃ = q := by
  have hden := thm2Den_pos (n₁ := n₁) (n₂ := n₂) h3
  have hspec := thm2Threshold_spec (n₁ := n₁) (n₂ := n₂) h3; nlinarith

/-- Counterexample showing that the unclamped threshold difference `thm2Threshold n₁ n₂ n₃ - n₃`
can be strictly negative in the `n₁ + n₂ > n₃` regime: at `(9, 10, 18)` it equals `-1`, while
`thm2RedCount 9 10 18 = 0` gives the unique (up to `ColoringEquiv`) minimizing coloring `(0, 0, 18)`
with `765` monochromatic edges. -/
theorem thm2_erratum_negative_count :
    3 ≤ 9 ∧ 9 < 10 ∧ 10 < 18 ∧ 18 < 9 + 10 ∧
    thm2Threshold 9 10 18 - (18 : ℤ) = -1 ∧ thm2RedCount 9 10 18 = 0 ∧
    ∃ c₀ : ((i : Fin 3) × Fin ((![9, 10, 18] : Fin 3 → ℕ) i)) → Fin 2,
      colorClassCount Sigma.fst c₀ 0 0 = 0 ∧ colorClassCount Sigma.fst c₀ 0 1 = 0 ∧
      colorClassCount Sigma.fst c₀ 0 2 = 18 ∧
      monochromaticEdgeCount (completeMultipartiteOfSizes ![9, 10, 18] 3) c₀ = 765 ∧
      (∀ c' : ((i : Fin 3) × Fin ((![9, 10, 18] : Fin 3 → ℕ) i)) → Fin 2,
        monochromaticEdgeCount (completeMultipartiteOfSizes ![9, 10, 18] 3) c₀ ≤
          monochromaticEdgeCount (completeMultipartiteOfSizes ![9, 10, 18] 3) c') ∧
      (∀ c' : ((i : Fin 3) × Fin ((![9, 10, 18] : Fin 3 → ℕ) i)) → Fin 2,
        (∀ c'' : ((i : Fin 3) × Fin ((![9, 10, 18] : Fin 3 → ℕ) i)) → Fin 2,
          monochromaticEdgeCount (completeMultipartiteOfSizes ![9, 10, 18] 3) c' ≤
            monochromaticEdgeCount (completeMultipartiteOfSizes ![9, 10, 18] 3) c'') →
        ColoringEquiv Sigma.fst c' c₀) := by
  have hthr : thm2Threshold 9 10 18 = 17 :=
    thm2Threshold_eq_of_mul (by decide) (by rw [thm2Num_def, thm2Den_def]; decide)
  have hred : thm2RedCount 9 10 18 = 0 := by rw [thm2RedCount_def, hthr]; decide
  let c₀ := mkCol 9 10 18 0 0 18
  have h0 : colorClassCount Sigma.fst c₀ 0 0 = 0 :=
    count_mkCol (by decide) (by decide) (by decide) 0
  have h1 : colorClassCount Sigma.fst c₀ 0 1 = 0 :=
    count_mkCol (by decide) (by decide) (by decide) 1
  have h2 : colorClassCount Sigma.fst c₀ 0 2 = 18 :=
    count_mkCol (by decide) (by decide) (by decide) 2
  refine ⟨by decide, by decide, by decide, by decide, by omega, hred, c₀, h0, h1, h2,
    by rw [edges_mkCol (by decide) (by decide) (by decide)]; decide,
    isMin_mkCol (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [isThm2TargetCounts_iff]; simp [hred]), ?_⟩
  intro c' hc'
  rw [theorem_two_tripartite_isMin_iff (by decide) (by decide) (by decide) (by decide),
    isThm2Extremal_iff_exists_coloringEquiv] at hc'
  obtain ⟨c'', heq'', htgt⟩ := hc'
  rw [isThm2TargetCounts_iff] at htgt
  simp only [show ¬(9 + 10 ≤ 18) by decide, ↓reduceIte, hred, hthr] at htgt
  have hx0 : colorClassCount Sigma.fst c'' 0 0 = 0 := by omega
  refine heq''.trans ((coloringEquiv_iff_exists_perm_counts Sigma.fst c'' c₀).mpr
    ⟨Equiv.refl (Fin 2), Equiv.refl (Fin 3), fun γ i ↦ ?_⟩)
  have hfin2 : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  rcases hfin2 γ with rfl | rfl
  · fin_cases i <;> simp [h0, h1, h2, hx0, htgt.1, htgt.2.1]
  · simp only [Equiv.refl_apply, colorClassCount_fin2_one]
    fin_cases i <;> simp [h0, h1, h2, hx0, htgt.1, htgt.2.1]

/-- Counterexample showing non-uniqueness beyond the `(2, n, n + 1)` family: at `(7, 10, 15)`
(where `3 ≤ 7 < 10 < 15` and `7 + 10 > 15`), colorings with red counts `(0, 0, 15)` and `(1, 0, 15)`
both achieve the global minimum `525` of `monochromaticEdgeCount`, yet are not `ColoringEquiv`. -/
theorem thm2_erratum_nonuniqueness :
    3 ≤ 7 ∧ 7 < 10 ∧ 10 < 15 ∧ 15 < 7 + 10 ∧
    ∃ c₁ c₂ : ((i : Fin 3) × Fin ((![7, 10, 15] : Fin 3 → ℕ) i)) → Fin 2,
      colorClassCount Sigma.fst c₁ 0 0 = 0 ∧ colorClassCount Sigma.fst c₁ 0 1 = 0 ∧
      colorClassCount Sigma.fst c₁ 0 2 = 15 ∧ colorClassCount Sigma.fst c₂ 0 0 = 1 ∧
      colorClassCount Sigma.fst c₂ 0 1 = 0 ∧ colorClassCount Sigma.fst c₂ 0 2 = 15 ∧
      monochromaticEdgeCount (completeMultipartiteOfSizes ![7, 10, 15] 3) c₁ = 525 ∧
      monochromaticEdgeCount (completeMultipartiteOfSizes ![7, 10, 15] 3) c₂ = 525 ∧
      (∀ c' : ((i : Fin 3) × Fin ((![7, 10, 15] : Fin 3 → ℕ) i)) → Fin 2,
        monochromaticEdgeCount (completeMultipartiteOfSizes ![7, 10, 15] 3) c₁ ≤
          monochromaticEdgeCount (completeMultipartiteOfSizes ![7, 10, 15] 3) c') ∧
      (∀ c' : ((i : Fin 3) × Fin ((![7, 10, 15] : Fin 3 → ℕ) i)) → Fin 2,
        monochromaticEdgeCount (completeMultipartiteOfSizes ![7, 10, 15] 3) c₂ ≤
          monochromaticEdgeCount (completeMultipartiteOfSizes ![7, 10, 15] 3) c') ∧
      ¬ ColoringEquiv Sigma.fst c₁ c₂ := by
  have hnum : thm2Num 7 10 15 = thm2Den 7 10 15 * 15 := by rw [thm2Num_def, thm2Den_def]; decide
  have hdiv : thm2Den 7 10 15 ∣ thm2Num 7 10 15 := ⟨15, hnum⟩
  have hthr : thm2Threshold 7 10 15 = 15 := thm2Threshold_eq_of_mul (by decide) hnum
  have hred : thm2RedCount 7 10 15 = 0 := by rw [thm2RedCount_def, hthr]; decide
  let c₁ := mkCol 7 10 15 0 0 15; let c₂ := mkCol 7 10 15 1 0 15
  refine ⟨by decide, by decide, by decide, by decide, c₁, c₂,
    count_mkCol (by decide) (by decide) (by decide) 0,
    count_mkCol (by decide) (by decide) (by decide) 1,
    count_mkCol (by decide) (by decide) (by decide) 2,
    count_mkCol (by decide) (by decide) (by decide) 0,
    count_mkCol (by decide) (by decide) (by decide) 1,
    count_mkCol (by decide) (by decide) (by decide) 2,
    by rw [edges_mkCol (by decide) (by decide) (by decide)]; decide,
    by rw [edges_mkCol (by decide) (by decide) (by decide)]; decide,
    isMin_mkCol (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [isThm2TargetCounts_iff]; simp [hred]),
    isMin_mkCol (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [isThm2TargetCounts_iff]; simp [hred, hthr, hdiv]), ?_⟩
  rw [coloringEquiv_iff_exists_perm_counts]; rintro ⟨σ, π, hcnt⟩
  have hsum : ∑ i : Fin 3, colorClassCount Sigma.fst c₂ (σ 0) (π i) =
      ∑ i : Fin 3, colorClassCount Sigma.fst c₁ 0 i := Finset.sum_congr rfl fun i _ ↦ hcnt 0 i
  rw [Equiv.sum_comp π (fun i ↦ colorClassCount Sigma.fst c₂ (σ 0) i),
    sum_colorClassCount_over_classes, sum_colorClassCount_over_classes] at hsum
  have hc1 : colorCount c₁ 0 = 15 := colorCount_mkCol (by decide) (by decide) (by decide)
  have hc20 : colorCount c₂ 0 = 16 := colorCount_mkCol (by decide) (by decide) (by decide)
  have hc21 : colorCount c₂ 1 = 16 := by
    have : Fintype.card ((i : Fin 3) × Fin ((![7, 10, 15] : Fin 3 → ℕ) i)) = 32 := by
      simp [Fintype.card_sigma, Fin.sum_univ_three]
    have := colorCount_fin2_add c₂; omega
  have hfin2 : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  rcases hfin2 (σ 0) with hσ | hσ <;> rw [hσ] at hsum <;> omega

/-- Counterexample showing that class permutations are needed on genuinely unbalanced triples when
two class sizes coincide: at `(3, 3, 4)` (`3 = n₁ = n₂ < n₃ = 4`, `4 < 3 + 3`), the minimizing
colorings with red counts `(1, 0, 4)` and `(0, 1, 4)` both achieve the global minimum `15` of
`monochromaticEdgeCount`, yet are neither `ColorEquiv` nor related in per-class counts by any color
permutation alone. -/
theorem thm2_erratum_class_perm :
    3 ≤ 3 ∧ 3 ≤ 3 ∧ 3 < 4 ∧ 4 < 3 + 3 ∧
    ∃ c₁ c₂ : ((i : Fin 3) × Fin ((![3, 3, 4] : Fin 3 → ℕ) i)) → Fin 2,
      colorClassCount Sigma.fst c₁ 0 0 = 1 ∧ colorClassCount Sigma.fst c₁ 0 1 = 0 ∧
      colorClassCount Sigma.fst c₁ 0 2 = 4 ∧ colorClassCount Sigma.fst c₂ 0 0 = 0 ∧
      colorClassCount Sigma.fst c₂ 0 1 = 1 ∧ colorClassCount Sigma.fst c₂ 0 2 = 4 ∧
      monochromaticEdgeCount (completeMultipartiteOfSizes ![3, 3, 4] 3) c₁ = 15 ∧
      monochromaticEdgeCount (completeMultipartiteOfSizes ![3, 3, 4] 3) c₂ = 15 ∧
      (∀ c' : ((i : Fin 3) × Fin ((![3, 3, 4] : Fin 3 → ℕ) i)) → Fin 2,
        monochromaticEdgeCount (completeMultipartiteOfSizes ![3, 3, 4] 3) c₁ ≤
          monochromaticEdgeCount (completeMultipartiteOfSizes ![3, 3, 4] 3) c') ∧
      (∀ c' : ((i : Fin 3) × Fin ((![3, 3, 4] : Fin 3 → ℕ) i)) → Fin 2,
        monochromaticEdgeCount (completeMultipartiteOfSizes ![3, 3, 4] 3) c₂ ≤
          monochromaticEdgeCount (completeMultipartiteOfSizes ![3, 3, 4] 3) c') ∧
      ¬ ColorEquiv c₁ c₂ ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ γ : Fin 2, ∀ i : Fin 3,
          colorClassCount Sigma.fst c₂ (σ γ) i = colorClassCount Sigma.fst c₁ γ i := by
  have hthr : thm2Threshold 3 3 4 = 5 := by
    have hspec := thm2Threshold_spec (n₁ := 3) (n₂ := 3) (n₃ := 4) (by decide)
    rw [thm2Num_def, thm2Den_def] at hspec
    omega
  have hred : thm2RedCount 3 3 4 = 1 := by rw [thm2RedCount_def, hthr]; decide
  let c₁ := mkCol 3 3 4 1 0 4; let c₂ := mkCol 3 3 4 0 1 4
  have hm1 : monochromaticEdgeCount (completeMultipartiteOfSizes ![3, 3, 4] 3) c₁ = 15 := by
    rw [edges_mkCol (by decide) (by decide) (by decide)]; decide
  have hm2 : monochromaticEdgeCount (completeMultipartiteOfSizes ![3, 3, 4] 3) c₂ = 15 := by
    rw [edges_mkCol (by decide) (by decide) (by decide)]; decide
  have hmin1 := isMin_mkCol (n₁ := 3) (n₂ := 3) (n₃ := 4) (k₁ := 1) (k₂ := 0) (k₃ := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [isThm2TargetCounts_iff]; simp [hred])
  have hc10 : colorClassCount Sigma.fst c₁ 0 0 = 1 :=
    count_mkCol (by decide) (by decide) (by decide) 0
  have hc20 : colorClassCount Sigma.fst c₂ 0 0 = 0 :=
    count_mkCol (by decide) (by decide) (by decide) 0
  have hc21 : colorClassCount Sigma.fst c₂ 1 0 = 3 := by
    rw [colorClassCount_fin2_one, classSize_sigma_fst, hc20]; decide
  refine ⟨by decide, by decide, by decide, by decide, c₁, c₂,
    hc10,
    count_mkCol (by decide) (by decide) (by decide) 1,
    count_mkCol (by decide) (by decide) (by decide) 2,
    hc20,
    count_mkCol (by decide) (by decide) (by decide) 1,
    count_mkCol (by decide) (by decide) (by decide) 2,
    hm1, hm2, hmin1, fun c' ↦ by rw [hm2, ← hm1]; exact hmin1 c', ?_, ?_⟩
  · rw [colorEquiv_def]; rintro ⟨σ, hσ⟩
    have ha : (1 : Fin 2) = σ 0 := by simpa [c₁, c₂, mkCol] using hσ ⟨0, ⟨0, by decide⟩⟩
    have hb : (1 : Fin 2) = σ 1 := by simpa [c₁, c₂, mkCol] using hσ ⟨0, ⟨1, by decide⟩⟩
    exact absurd (σ.injective (ha.symm.trans hb)) (by decide)
  · rintro ⟨σ, hσ⟩
    have h0 := hσ 0 0
    have hfin2 : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
    rcases hfin2 (σ 0) with hs | hs <;> rw [hs] at h0 <;> omega

end Papers.arxiv_2107_09450
