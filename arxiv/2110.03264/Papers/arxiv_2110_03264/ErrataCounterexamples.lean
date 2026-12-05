module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Sehrawat, Bikash Bhattacharjya, "RNA
   Number of Some Parity Signed Generalized Petersen Graphs", arXiv:2110.03264,
   https://arxiv.org/abs/2110.03264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03264.Preliminaries

/-!
# Section 2 Wheel-Indexing Erratum Counterexamples and Repair (`arXiv:2110.03264`)

This module formalizes the counterexample, infinite odd-order counterexample family, and sharp
repair for the Section 2 wheel *rna* number statement in `arXiv:2110.03264` under standard Lean
axioms.

At `main.tex:150-154` (``), the paper defines
$W_n$ as the edge-disjoint union of $C_{n-1}$ and $K_{1, n-1}$—which has $(n - 1) + 1 = n$
vertices, modeled canonically by `SimpleGraph.wheelGraph (n - 1)` for `4 ≤ n`—and states
$\sigma^-(W_n) = \lceil (n + 4) / 2 \rceil$. Under that $n$-vertex definition, the exact value is
$\sigma^-(W_n) = \lfloor n / 2 \rfloor + 2 = \lfloor (n + 4) / 2 \rfloor$, which disagrees with
$\lceil (n + 4) / 2 \rceil = (n + 5) / 2$ for every odd $n \geq 5$ (starting at $W_5$, where
$\sigma^-(W_5) = 4 \neq 5$).

## Main declarations

* `Papers.arxiv_2110_03264.wheel_five_vertex_count`: `wheelGraph 4` has `5` vertices.
* `Papers.arxiv_2110_03264.wheel_five_counterexample`: `(wheelGraph 4).rnaNumber = 4` and
  `(wheelGraph 4).rnaNumber ≠ (5 + 4 + 1) / 2`.
* `Papers.arxiv_2110_03264.wheel_odd_counterexample_family`: for every `k ≥ 2`, the
  `(2 * k + 1)`-vertex wheel `wheelGraph (2 * k)` has *rna* number `k + 2`, differing from
  `((2 * k + 1) + 4 + 1) / 2`.
* `Papers.arxiv_2110_03264.wheel_rnaNumber_sharp_repair`: for every `4 ≤ n`,
  `(wheelGraph (n - 1)).rnaNumber = (n + 4) / 2`.

## Source correspondence

* `main.tex` (`arXiv:2110.03264`), Section 2,
  `` (L150–154).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2110_03264

section WheelErratum

/-- The five-vertex wheel `wheelGraph 4` (edge-disjoint union of `C_4` and `K_{1,4}`) has
exact vertex cardinality `5`. -/
theorem wheel_five_vertex_count : Fintype.card (Option (Fin 4)) = 5 := by
  simp

/-- Concrete counterexample at five vertices: `wheelGraph 4` has *rna* number `4`, whereas
the stated ceiling formula `(5 + 4 + 1) / 2` evaluates to `5`. -/
theorem wheel_five_counterexample :
    (wheelGraph 4).rnaNumber = 4 ∧ (wheelGraph 4).rnaNumber ≠ (5 + 4 + 1) / 2 := by
  have h : (wheelGraph 4).rnaNumber = 4 := SimpleGraph.rnaNumber_wheelGraph_four
  exact ⟨h, by omega⟩

/-- Infinite odd-order counterexample family: for every `k ≥ 2`, `wheelGraph (2 * k)` has
`2 * k + 1` vertices and *rna* number `k + 2`, differing from the stated ceiling formula
`((2 * k + 1) + 4 + 1) / 2 = k + 3`. -/
theorem wheel_odd_counterexample_family {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (Option (Fin (2 * k))) = 2 * k + 1 ∧
      (wheelGraph (2 * k)).rnaNumber = k + 2 ∧
      (wheelGraph (2 * k)).rnaNumber ≠ ((2 * k + 1) + 4 + 1) / 2 := by
  have hcard : Fintype.card (Option (Fin (2 * k))) = 2 * k + 1 := by simp
  have hrna : (wheelGraph (2 * k)).rnaNumber = k + 2 := by
    have h := SimpleGraph.rnaNumber_wheelGraph (m := 2 * k) (by omega)
    omega
  exact ⟨hcard, hrna, by omega⟩

/-- Sharp repaired *rna* number formula for `n`-vertex wheels (`4 ≤ n`):
`(wheelGraph (n - 1)).rnaNumber = (n + 4) / 2` (equivalently `n / 2 + 2`). -/
theorem wheel_rnaNumber_sharp_repair {n : ℕ} (hn : 4 ≤ n) :
    (wheelGraph (n - 1)).rnaNumber = (n + 4) / 2 := by
  have h := rnaOfWheel_repaired hn
  omega

end WheelErratum

end Papers.arxiv_2110_03264
