module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Hadrien Mélot, Sébastien
   Bonte, Gauvain Devillez, "Lower Bounds and properties for the average number of colors in the
   non-equivalent colorings of a graph", arXiv:2104.14172 (v1),
   https://arxiv.org/abs/2104.14172, DOI: https://doi.org/10.1016/j.dam.2022.08.011. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.TailTriangle

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Inequalities

/-!
# Path-vs-Cycle Comparisons and Odd-Cycle Tail-Triangle Expansions (Section 5.2)

Formalization of the Section 5.2 intermediate lemmas and corollaries of Alain Hertz, Hadrien
Mélot, Sébastien Bonte, and Gauvain Devillez, *Lower Bounds and properties for the average number
of colors in the non-equivalent colorings of a graph* (`avcolLB.tex`,
`arXiv:2104.14172v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.14172».lem_12`
* `Papers.«arxiv-2104.14172».lem_12_le`
* `Papers.«arxiv-2104.14172».prop_ncolkPath_add`
* `Papers.«arxiv-2104.14172».prop_ncolkCn3`
* `Papers.«arxiv-2104.14172».cor_ncolkC3K1`
* `Papers.«arxiv-2104.14172».cor_avcolPi_add_Cn`
* `Papers.«arxiv-2104.14172».cor_avcolPi_add_Cn_finite`
* `Papers.«arxiv-2104.14172».cor_avcolC3Cx`

## Source correspondence

* `\label{lem:12}` (lines 776–793): `lem_12`, `lem_12_le`.
* `\label{prop:ncolkPath+}` (lines 797–813): `prop_ncolkPath_add`.
* `\label{prop:ncolkCn3}` (lines 815–829): `prop_ncolkCn3`.
* `\label{cor:ncolkC3K1}` (lines 835–862): `cor_ncolkC3K1`.
* `\label{cor:avcolPi+Cn}` (lines 864–871): `cor_avcolPi_add_Cn`, `cor_avcolPi_add_Cn_finite`.
* `\label{cor:avcolC3Cx}` (lines 874–891): `cor_avcolC3Cx`.

## Formalization notes

* **`\label{lem:12}` (lines 776–780)**: When `V` is empty and `n = 4`,
  $\mathcal{A}(G \oplus_g P_4) = \mathcal{A}(G \oplus_g C_4) = 3$, so strict inequality requires
  `Nonempty V ∨ n ≠ 4` (`lem_12`), while the weak inequality `lem_12_le` holds unconditionally.
* **`\label{cor:ncolkC3K1}` (lines 835–842) and `\label{cor:avcolC3Cx}` (lines 885–886)**:
  The literal coefficient formula $\alpha_i$ in the source has a shifted index and swapped parity
  (`paperAlpha` in `Errata.lean`), making $\alpha_0 = 0$. Using the repaired coefficients
  `tailTriangleDiffCoeff` restores both the identity `cor_ncolkC3K1` and strict positivity for
  `cor_avcolC3Cx`.
-/

public section

namespace Papers.arxiv_2104_14172

open SimpleGraph
open scoped Nat Finset

/-- Path-vs-cycle strict comparison: for every finite graph `G` and `3 ≤ n` with
`Nonempty V ∨ n ≠ 4`, $\mathcal{A}(G \oplus_g P_n) < \mathcal{A}(G \oplus_g C_n)$. -/
theorem lem_12 {V : Type*} [Finite V] (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n)
    (hVn : Nonempty V ∨ n ≠ 4) :
    (G ⊕g pathGraph n).avgColorCount < (G ⊕g cycleGraph n).avgColorCount :=
  avgColorCount_sum_pathGraph_lt_sum_cycleGraph G hn hVn

/-- Unconditional weak path-vs-cycle comparison: for every finite graph `G` and `3 ≤ n`,
$\mathcal{A}(G \oplus_g P_n) \le \mathcal{A}(G \oplus_g C_n)$. -/
theorem lem_12_le {V : Type*} [Finite V] (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n) :
    (G ⊕g pathGraph n).avgColorCount ≤ (G ⊕g cycleGraph n).avgColorCount :=
  avgColorCount_sum_pathGraph_le_sum_cycleGraph G hn

/-- Pascal expansion for tail-triangle graphs with isolated vertices, valid for `3 ≤ n`, `x ≤ p`,
and arbitrary `k : ℕ`. -/
theorem prop_ncolkPath_add {n p x : ℕ} (hn : 3 ≤ n) (hx : x ≤ p) (k : ℕ) :
    (tailTriangleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).colorPartitionCount k =
      ∑ i ∈ Finset.range (x + 1),
        x.choose i *
          (tailTriangleGraph (n + i) ⊕g
            (⊥ : SimpleGraph (Fin (p - x)))).colorPartitionCount k := by
  have h := colorPartitionCount_tailTriangleGraph_sum_bot (W := Fin p) (n := n) (x := x) hn
    (by simpa [Nat.card_fin] using hx) k
  rw [Nat.card_fin] at h
  exact h

/-- Odd-cycle tail-triangle expansion, valid for `3 ≤ n`, `Odd n`, and arbitrary `k : ℕ`. -/
theorem prop_ncolkCn3 {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (p k : ℕ) :
    (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).colorPartitionCount k =
      ∑ i ∈ Finset.range ((n - 3) / 2 + 1),
        (tailTriangleGraph (2 * i + 3) ⊕g (⊥ : SimpleGraph (Fin p))).colorPartitionCount k :=
  colorPartitionCount_cycleGraph_sum_eq_sum_tailTriangleGraph hn hodd
    (⊥ : SimpleGraph (Fin p)) k

/-- Difference expansion comparing $C_3 \oplus_g (n - 3) K_1$ with $C_x \oplus_g (n - x) K_1$
for odd `5 ≤ x ≤ n`, using the repaired coefficients `tailTriangleDiffCoeff`. -/
theorem cor_ncolkC3K1 {n x : ℕ} (hx5 : 5 ≤ x) (hxodd : Odd x) (hxn : x ≤ n) (k : ℕ) :
    (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin (n - 3)))).colorPartitionCount k =
      (cycleGraph x ⊕g (⊥ : SimpleGraph (Fin (n - x)))).colorPartitionCount k +
        ∑ i ∈ Finset.range (x - 4),
          tailTriangleDiffCoeff x i *
            (tailTriangleGraph (i + 4) ⊕g
              (⊥ : SimpleGraph (Fin (n - x)))).colorPartitionCount k :=
  colorPartitionCount_cycleGraph_three_sum_bot_eq_add_sum_tailTriangleGraph hx5 hxodd hxn k

/-- Strict comparison between tail-triangle graphs and longer cycles with `p` isolated vertices:
for `5 ≤ n` and `3 ≤ i < n`,
$\mathcal{A}(Q_i \oplus_g p K_1) < \mathcal{A}(C_n \oplus_g p K_1)$. -/
theorem cor_avcolPi_add_Cn {i n : ℕ} (hn : 5 ≤ n) (hi : 3 ≤ i) (hin : i < n) (p : ℕ) :
    (tailTriangleGraph i ⊕g (⊥ : SimpleGraph (Fin p))).avgColorCount <
      (cycleGraph n ⊕g (⊥ : SimpleGraph (Fin p))).avgColorCount :=
  avgColorCount_tailTriangleGraph_sum_bot_lt_cycleGraph_sum_bot hi hin hn

/-- General finite-vertex form of the strict comparison between tail-triangle graphs and longer
cycles with isolated vertices. -/
theorem cor_avcolPi_add_Cn_finite {W : Type*} [Finite W] {i n : ℕ}
    (hn : 5 ≤ n) (hi : 3 ≤ i) (hin : i < n) :
    (tailTriangleGraph i ⊕g (⊥ : SimpleGraph W)).avgColorCount <
      (cycleGraph n ⊕g (⊥ : SimpleGraph W)).avgColorCount :=
  avgColorCount_tailTriangleGraph_sum_bot_lt_cycleGraph_sum_bot hi hin hn

/-- Odd-cycle minimum at $C_3 \oplus_g (n - 3) K_1$: for odd `x` with `5 ≤ x ≤ n`,
$\mathcal{A}(C_3 \oplus_g (n - 3) K_1) < \mathcal{A}(C_x \oplus_g (n - x) K_1)$. -/
theorem cor_avcolC3Cx {n x : ℕ} (hx5 : 5 ≤ x) (hxodd : Odd x) (hxn : x ≤ n) :
    (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin (n - 3)))).avgColorCount <
      (cycleGraph x ⊕g (⊥ : SimpleGraph (Fin (n - x)))).avgColorCount :=
  avgColorCount_cycleGraph_three_sum_bot_lt_of_odd hx5 hxodd hxn

end Papers.arxiv_2104_14172
