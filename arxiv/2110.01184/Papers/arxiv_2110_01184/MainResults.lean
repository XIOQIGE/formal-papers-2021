module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarun Ghosh, Ervin Győri, Judit
   Nagy-György, Addisu Paulos, Chuanqi Xiao, Oscar Zamora, "Book free 3-uniform hypergraphs",
   arXiv:2110.01184v2, https://arxiv.org/abs/2110.01184, DOI:
   https://doi.org/10.1016/j.disc.2023.113828. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01184.Defs

import PaperLib.Combinatorics.Hypergraph.BergeTriangle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2110_01184.BlueHyperedges
import Papers.arxiv_2110_01184.Counterexamples
import Papers.arxiv_2110_01184.RedHyperedges

/-!
# Main Asymptotic Theorem and Joint Non-Vacuity Witnesses for `arxiv-2110.01184`

Main repaired bounds, asymptotic equality $\mathrm{ex}_3(n, B_k) = \frac{n^2}{8}(1 + o(1))$, and
joint non-vacuity witnesses for Ghosh, Győri, Nagy-György, Paulos, Xiao, and Zamora, *Book free
3-uniform hypergraphs* (`arXiv:2110.01184v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Theorem 4**:
   - `theorem_four_repaired_threshold`, `theorem_four_repaired_fn_threshold`: threshold-explicit
     upper bounds `#H.edges ≤ |V|^2 / 8 + ε * |V|^2` under the corrected threshold
     `n₀(ε / ((6 * k - 8) * (6 * k - 5)))` and `12 * k < |V|`.
   - `theorem_four_book_free_bound`, `theorem_four_extremal_upper_bound`: unconditional asymptotic
     upper bounds on `#H.edges` and `bergeExtremalNumber 3 n (bookGraph k)`.
2. **Main asymptotic theorem (`main.tex:82-84`)**:
   - `tendsto_bergeExtremalNumber_bookGraph_div`:
     `Tendsto (fun n ↦ (bergeExtremalNumber 3 n (bookGraph k) : ℝ) / (n^2 / 8)) atTop (𝓝 1)`.
   - `bergeExtremalNumber_bookGraph_asymptotic`: explicit two-sided `(1 ± ε) * (n^2 / 8)` form.
3. **Joint non-vacuity witnesses**:
   - `bookGraph_extremal_joint_nonvacuity`: `doubledBipartiteThreeFin` on `4 * m` vertices hits
     `12 * k < 4 * m`, Berge-$B_k$-freeness, non-emptiness, and exact edge count `(4 * m)^2 / 8`.
   - `redBlueMixedWitness`, `bookGraph_two_nonempty_red_and_blue_witness`: `8`-vertex
     Berge-$B_2$-free hypergraph with both `redRichSubhypergraph` and `blueRichSubhypergraph`
     simultaneously nonempty (`2` and `4` hyperedges respectively).

## Source correspondence

- `main.tex` (`arXiv:2110.01184v2`):
  - `main.tex:82-84` (Abstract): `tendsto_bergeExtremalNumber_bookGraph_div`,
    `bergeExtremalNumber_bookGraph_asymptotic`.
  - `main.tex:117-121, 164, 235-237` (Theorem 4 and Section 2):
    `theorem_four_repaired_threshold`, `theorem_four_repaired_fn_threshold`,
    `theorem_four_book_free_bound`, `theorem_four_extremal_upper_bound`.
  - `main.tex:122` (Figure 1): `bookGraph_extremal_joint_nonvacuity`.

Note: This module replaces the `n₀(ε / (6 * k^2 - 8 * k))` threshold in `main.tex:164` with the
repaired `n₀(ε / ((6 * k - 8) * (6 * k - 5)))` threshold matching Claim 7's `(6 * k - 5)`
extraction factor (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2110_01184

open Filter Finset SimpleGraph TauCeti TauCeti.UniformHypergraph
open scoped Topology

section RepairedTheoremFour

/-- Threshold-explicit `3`-uniform Berge-$B_k$-free hypergraph upper bound: given `2 ≤ k`,
`ε : ℝ`, and a Ruzsa–Szemerédi threshold `N₀` at density `ε / ((6 * k - 8) * (6 * k - 5))`, every
Berge-$B_k$-free `3`-uniform hypergraph `H` on `V` with `N₀ ≤ |V|` and `12 * k < |V|` satisfies
`#H.edges ≤ |V|^2 / 8 + ε * |V|^2`. -/
theorem theorem_four_repaired_threshold.{u} {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} {N₀ : ℕ}
    (hRS : ∀ {W : Type u} [Fintype W] [DecidableEq W], N₀ ≤ Fintype.card W →
      ∀ L : UniformHypergraph 3 W, L.IsLinear → L.IsBergeFree (cycleGraph 3) →
        (#L.edges : ℝ) ≤
          (ε / (((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ))) * (Fintype.card W : ℝ) ^ 2)
    {V : Type u} [Fintype V] (hN₀ : N₀ ≤ Fintype.card V)
    (h12k : 12 * k < Fintype.card V)
    (H : UniformHypergraph 3 V) (hfree : H.IsBergeFree (bookGraph k)) :
    (#H.edges : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 + ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hpart : (#H.edges : ℝ) =
      (#(redRichSubhypergraph H).edges : ℝ) + (#(blueRichSubhypergraph H).edges : ℝ) := by
    exact_mod_cast (card_edges_redRich_add_blueRich H).symm
  have h1 := lemma_five_redRich_real_le H hfree h12k
  have h2 := lemma_seven_blueRich_threshold hk hRS hN₀ H hfree
  linarith

/-- Threshold-function form of the repaired `3`-uniform Berge-$B_k$-free hypergraph upper bound:
for any threshold function `n₀ : ℝ → ℕ` witnessing Ruzsa–Szemerédi, if
`max (n₀ (ε / ((6 * k - 8) * (6 * k - 5)))) (12 * k) < |V|`, then
`#H.edges ≤ |V|^2 / 8 + ε * |V|^2`. -/
theorem theorem_four_repaired_fn_threshold.{u} {n₀ : ℝ → ℕ}
    (hn₀ : ∀ {δ : ℝ}, 0 < δ → ∀ {W : Type u} [Fintype W] [DecidableEq W], n₀ δ ≤ Fintype.card W →
      ∀ L : UniformHypergraph 3 W, L.IsLinear → L.IsBergeFree (cycleGraph 3) →
        (#L.edges : ℝ) ≤ δ * (Fintype.card W : ℝ) ^ 2)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {V : Type u} [Fintype V]
    (hn : max (n₀ (ε / (((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ)))) (12 * k) <
      Fintype.card V)
    (H : UniformHypergraph 3 V) (hfree : H.IsBergeFree (bookGraph k)) :
    (#H.edges : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 + ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have h1 : 0 < 6 * k - 8 := by omega
  have h2 : 0 < 6 * k - 5 := by omega
  have hfac_pos : (0 : ℝ) < ((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ) := by positivity
  have hδ_pos : 0 < ε / (((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ)) :=
    div_pos hε hfac_pos
  have hN₀ : n₀ (ε / (((6 * k - 8 : ℕ) : ℝ) * ((6 * k - 5 : ℕ) : ℝ))) ≤ Fintype.card V :=
    (le_of_lt ((le_max_left _ _).trans_lt hn))
  have h12k : 12 * k < Fintype.card V := (le_max_right _ _).trans_lt hn
  exact theorem_four_repaired_threshold hk (hn₀ hδ_pos) hN₀ h12k H hfree

/-- Unconditional asymptotic upper bound for Berge-$B_k$-free `3`-uniform hypergraphs: for every
`2 ≤ k` and `0 < ε`, there exists `N₀ : ℕ` such that every Berge-$B_k$-free `3`-uniform hypergraph
`H` on `V` with `N₀ ≤ |V|` satisfies `#H.edges ≤ |V|^2 / 8 + ε * |V|^2`. -/
theorem theorem_four_book_free_bound.{u} {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V], N₀ ≤ Fintype.card V →
      ∀ H : UniformHypergraph 3 V, H.IsBergeFree (bookGraph k) →
        (#H.edges : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 + ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨N₂, hN₂⟩ := lemma_seven_blueRich_unconditional.{u} hk hε
  refine ⟨max N₂ (12 * k + 1), fun {V} _ hN H hfree ↦ ?_⟩
  classical
  have hpart : (#H.edges : ℝ) =
      (#(redRichSubhypergraph H).edges : ℝ) + (#(blueRichSubhypergraph H).edges : ℝ) := by
    exact_mod_cast (card_edges_redRich_add_blueRich H).symm
  have h1 := lemma_five_redRich_real_le H hfree (by have := (le_max_right N₂ _).trans hN; omega)
  have h2 := hN₂ ((le_max_left N₂ _).trans hN) H hfree
  linarith

/-- Extremal-number upper bound: for every `2 ≤ k` and `0 < ε`, there exists `N₀ : ℕ` such that
`(bergeExtremalNumber 3 n (bookGraph k) : ℝ) ≤ n^2 / 8 + ε * n^2` for all `N₀ ≤ n`. -/
theorem theorem_four_extremal_upper_bound {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (bergeExtremalNumber 3 n (bookGraph k) : ℝ) ≤ (n : ℝ) ^ 2 / 8 + ε * (n : ℝ) ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := theorem_four_book_free_bound.{0} hk hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hbound : ∀ H : UniformHypergraph 3 (Fin n), H.IsBergeFree (bookGraph k) →
      8 * #H.edges ≤ Nat.floor ((1 + 8 * ε) * (n : ℝ) ^ 2) := fun H hfree ↦ by
    have hH := hN₀ (by simpa only [Fintype.card_fin] using hn) H hfree
    simp only [Fintype.card_fin] at hH
    have h8H : ((8 * #H.edges : ℕ) : ℝ) ≤ (1 + 8 * ε) * (n : ℝ) ^ 2 := by
      push_cast
      linarith
    exact Nat.le_floor h8H
  have hnat : bergeExtremalNumber 3 n (bookGraph k) ≤
      Nat.floor ((1 + 8 * ε) * (n : ℝ) ^ 2) / 8 := by
    rw [bergeExtremalNumber_def]
    refine csSup_le' ?_
    rintro _ ⟨H, hfree, rfl⟩
    have h8 := hbound H hfree
    omega
  have h8 : 8 * bergeExtremalNumber 3 n (bookGraph k) ≤
      Nat.floor ((1 + 8 * ε) * (n : ℝ) ^ 2) := by omega
  have h8r : ((8 * bergeExtremalNumber 3 n (bookGraph k) : ℕ) : ℝ) ≤
      (Nat.floor ((1 + 8 * ε) * (n : ℝ) ^ 2) : ℝ) := Nat.cast_le.mpr h8
  have hfloor : (Nat.floor ((1 + 8 * ε) * (n : ℝ) ^ 2) : ℝ) ≤ (1 + 8 * ε) * (n : ℝ) ^ 2 :=
    Nat.floor_le (by positivity)
  push_cast at h8r
  linarith

end RepairedTheoremFour

section MainAsymptotics

/-- Asymptotic equality $\mathrm{ex}_3(n, B_k) / (n^2 / 8) \to 1$ as $n \to \infty$ for all
`2 ≤ k`. -/
theorem tendsto_bergeExtremalNumber_bookGraph_div {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (bergeExtremalNumber 3 n (bookGraph k) : ℝ) / ((n : ℝ) ^ 2 / 8))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := theorem_four_extremal_upper_bound hk (div_pos hε (by norm_num : (0 : ℝ) < 16))
  let N₂ : ℕ := Nat.ceil (6 / ε) + 3
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  have hn3 : 3 ≤ n := by dsimp [N₂] at hn2; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 / 8 := by positivity
  have hupper := hN₁ n hn1
  have hratio_upper :
      (bergeExtremalNumber 3 n (bookGraph k) : ℝ) / ((n : ℝ) ^ 2 / 8) ≤ 1 + ε / 2 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hlower_nat := sq_le_eight_mul_bergeExtremalNumber_three_bookGraph n (by omega : 1 ≤ k)
  have hlower_r : (n : ℝ) ^ 2 ≤
      8 * (bergeExtremalNumber 3 n (bookGraph k) : ℝ) + 2 * (n : ℝ) + 3 := by
    exact_mod_cast hlower_nat
  have h3n : 2 * (n : ℝ) + 3 ≤ 3 * (n : ℝ) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have h6_le : 6 / ε ≤ (n : ℝ) := by
    have hceil := Nat.le_ceil (6 / ε)
    have hle_n : (Nat.ceil (6 / ε) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by dsimp [N₂] at hn2; omega)
    exact hceil.trans hle_n
  have h6_mul : 6 ≤ ε * (n : ℝ) := by
    have h := (div_le_iff₀ hε).mp h6_le
    linarith
  have h3n_le : 3 * (n : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by nlinarith
  have h8ex_lower : (1 - ε / 2) * ((n : ℝ) ^ 2 / 8) ≤
      (bergeExtremalNumber 3 n (bookGraph k) : ℝ) := by linarith
  have hratio_lower :
      1 - ε / 2 ≤ (bergeExtremalNumber 3 n (bookGraph k) : ℝ) / ((n : ℝ) ^ 2 / 8) := by
    rw [le_div_iff₀ hden_pos]
    exact h8ex_lower
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Explicit two-sided `(1 ± ε) * (n^2 / 8)` asymptotic bound on `bergeExtremalNumber 3 n
(bookGraph k)` for `2 ≤ k`. -/
theorem bergeExtremalNumber_bookGraph_asymptotic {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (1 - ε) * ((n : ℝ) ^ 2 / 8) ≤ (bergeExtremalNumber 3 n (bookGraph k) : ℝ) ∧
        (bergeExtremalNumber 3 n (bookGraph k) : ℝ) ≤ (1 + ε) * ((n : ℝ) ^ 2 / 8) := by
  have ht := Metric.tendsto_atTop.mp (tendsto_bergeExtremalNumber_bookGraph_div hk) ε hε
  obtain ⟨N₀, hN₀⟩ := ht
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left N₀ 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 2 / 8 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    positivity
  have hdist := hN₀ n hn0
  rw [Real.dist_eq, abs_lt] at hdist
  have h1 : 1 - ε < (bergeExtremalNumber 3 n (bookGraph k) : ℝ) / ((n : ℝ) ^ 2 / 8) := by linarith
  have h2 : (bergeExtremalNumber 3 n (bookGraph k) : ℝ) / ((n : ℝ) ^ 2 / 8) < 1 + ε := by linarith
  exact ⟨(le_div_iff₀ hden_pos).mp h1.le, (div_le_iff₀ hden_pos).mp h2.le⟩

end MainAsymptotics

section JointNonVacuity

/-- Joint non-vacuity witness for every `2 ≤ k` and `N₀ : ℕ`: for every `m ≥ max (4 * k) N₀`,
`doubledBipartiteThreeFin (4 * m) m m` on `4 * m` vertices satisfies `N₀ ≤ |V|` and
`12 * k < |V|`, is Berge-$B_k$-free, has nonempty hyperedge set, and hits `|V|^2 / 8`. -/
theorem bookGraph_extremal_joint_nonvacuity (k : ℕ) (hk : 2 ≤ k) (N₀ m : ℕ)
    (hm : max (4 * k) N₀ ≤ m) :
    ∃ H : UniformHypergraph 3 (Fin (4 * m)),
      N₀ ≤ Fintype.card (Fin (4 * m)) ∧
      12 * k < Fintype.card (Fin (4 * m)) ∧
      H.IsBergeFree (bookGraph k) ∧
      H.edges.Nonempty ∧
      (#H.edges : ℝ) = (Fintype.card (Fin (4 * m)) : ℝ) ^ 2 / 8 := by
  have hm4k : 4 * k ≤ m := (le_max_left _ _).trans hm
  have hmN₀ : N₀ ≤ m := (le_max_right _ _).trans hm
  have hab : 2 * m + 2 * m ≤ 4 * m := by omega
  let H := doubledBipartiteThreeFin (4 * m) m m hab
  refine ⟨H, ?_, ?_,
    isBergeFree_doubledBipartiteThreeFin_bookGraph (4 * m) m m hab (by omega), ?_, ?_⟩
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; omega
  · rw [← card_pos, card_edges_doubledBipartiteThreeFin]
    have hm_pos : 0 < m := by omega
    positivity
  · rw [card_edges_doubledBipartiteThreeFin, Fintype.card_fin]
    push_cast
    ring

/-- Explicit `8`-vertex `3`-uniform hypergraph combining `K_4^{(3)}` on `{0, 1, 2, 3}` with two
edges `{4, 5, 6}, {4, 5, 7}` on `{4, 5, 6, 7}`, witnessing joint satisfiability of
Berge-$B_2$-freeness with both `redRichSubhypergraph` and `blueRichSubhypergraph` nonempty. -/
def redBlueMixedWitness : UniformHypergraph 3 (Fin 8) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {4, 5, 6}, {4, 5, 7}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `redBlueMixedWitness.edges`. -/
lemma redBlueMixedWitness_def :
    redBlueMixedWitness.edges =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {4, 5, 6}, {4, 5, 7}} := by rfl

/-- Membership characterization for `redBlueMixedWitness.edges`. -/
@[simp]
theorem mem_redBlueMixedWitness_edges_iff {e : Finset (Fin 8)} :
    e ∈ redBlueMixedWitness.edges ↔
      e = {0, 1, 2} ∨ e = {0, 1, 3} ∨ e = {0, 2, 3} ∨ e = {1, 2, 3} ∨
        e = {4, 5, 6} ∨ e = {4, 5, 7} := by
  rw [redBlueMixedWitness_def]
  simp only [mem_insert, mem_singleton]

private lemma redBlueMixedWitness_subset_split {e : Finset (Fin 8)}
    (he : e ∈ redBlueMixedWitness.edges) :
    (∀ x ∈ e, x.1 < 4) ∨ (∀ x ∈ e, 4 ≤ x.1) := by
  rw [mem_redBlueMixedWitness_edges_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · left; decide
  · left; decide
  · left; decide
  · left; decide
  · right; decide
  · right; decide

/-- `redBlueMixedWitness` is Berge-$B_2$-free while having nonempty red-rich (`2` hyperedges) and
blue-rich (`4` hyperedges) parts simultaneously. -/
theorem bookGraph_two_nonempty_red_and_blue_witness :
    redBlueMixedWitness.IsBergeFree (bookGraph 2) ∧
      #(redRichSubhypergraph redBlueMixedWitness).edges = 2 ∧
      #(blueRichSubhypergraph redBlueMixedWitness).edges = 4 := by
  have hfree : redBlueMixedWitness.IsBergeFree (bookGraph 2) := by
    rw [isBergeFree_bookGraph_iff, containsBerge_bookGraph_iff]
    rintro ⟨u, v, huv, e₀, he₀, hu₀, hv₀, xs, hxs_card, hu_xs, hv_xs, e₁, e₂,
      he₁, he₂, hne₀, hne₁₂, hinj⟩
    rcases redBlueMixedWitness_subset_split he₀ with hu4 | hu4
    · have hu_lt : u.1 < 4 := hu4 u hu₀
      have hv_lt : v.1 < 4 := hu4 v hv₀
      have hleft_sub : ∀ {w : Fin 8}, w.1 < 4 →
          ∀ {e : Finset (Fin 8)}, e ∈ redBlueMixedWitness.edges → w ∈ e →
            e ∈ ({({0, 1, 2} : Finset (Fin 8)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} :
              Finset (Finset (Fin 8))) := by
        intro w hw e he hwe
        rcases redBlueMixedWitness_subset_split he with _ | hge4
        · rw [mem_redBlueMixedWitness_edges_iff] at he
          simp only [mem_insert, mem_singleton]
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · have h4 : ∀ x ∈ ({4, 5, 6} : Finset (Fin 8)), 4 ≤ x.1 := by decide
            exact False.elim (by have := h4 w hwe; omega)
          · have h4 : ∀ x ∈ ({4, 5, 7} : Finset (Fin 8)), 4 ≤ x.1 := by decide
            exact False.elim (by have := h4 w hwe; omega)
        · exact False.elim (by have := hge4 w hwe; omega)
      let E5 : Finset (Finset (Fin 8)) := insert e₀ (xs.image e₁ ∪ xs.image e₂)
      have hE5_sub : E5 ⊆ ({({0, 1, 2} : Finset (Fin 8)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} :
          Finset (Finset (Fin 8))) := by
        intro e he
        simp only [E5, mem_insert, mem_union, mem_image] at he
        rcases he with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact hleft_sub hu_lt he₀ hu₀
        · exact hleft_sub hu_lt (he₁ x hx).1 (he₁ x hx).2.1
        · exact hleft_sub hv_lt (he₂ x hx).1 (he₂ x hx).2.1
      have hdisj12 : Disjoint (xs.image e₁) (xs.image e₂) := by
        refine disjoint_left.mpr fun e h1 h2 ↦ ?_
        rcases mem_image.mp h1 with ⟨x, hx, rfl⟩
        rcases mem_image.mp h2 with ⟨y, hy, hEq⟩
        exact hne₁₂ x hx y hy hEq.symm
      have he₀_not : e₀ ∉ xs.image e₁ ∪ xs.image e₂ := by
        simp only [mem_union, mem_image, not_or]
        exact ⟨fun ⟨x, hx, h⟩ ↦ (hne₀ x hx).1 h, fun ⟨x, hx, h⟩ ↦ (hne₀ x hx).2 h⟩
      have hinj₁ : Set.InjOn e₁ (xs : Set (Fin 8)) := fun x hx y hy hEq ↦ by
        by_contra hxy; exact (hinj x hx y hy hxy).1 hEq
      have hinj₂ : Set.InjOn e₂ (xs : Set (Fin 8)) := fun x hx y hy hEq ↦ by
        by_contra hxy; exact (hinj x hx y hy hxy).2 hEq
      have hE5_card : #E5 = 5 := by
        dsimp only [E5]
        rw [card_insert_of_notMem he₀_not, card_union_of_disjoint hdisj12,
          card_image_of_injOn hinj₁, card_image_of_injOn hinj₂, hxs_card]
      have hle4 : #E5 ≤ 4 := (card_le_card hE5_sub).trans (by decide)
      omega
    · have hu_ge : 4 ≤ u.1 := hu4 u hu₀
      have hv_ge : 4 ≤ v.1 := hu4 v hv₀
      have hright_sub : ∀ {w : Fin 8}, 4 ≤ w.1 →
          ∀ {e : Finset (Fin 8)}, e ∈ redBlueMixedWitness.edges → w ∈ e →
            e ∈ ({({4, 5, 6} : Finset (Fin 8)), {4, 5, 7}} : Finset (Finset (Fin 8))) := by
        intro w hw e he hwe
        rcases redBlueMixedWitness_subset_split he with hlt4 | _
        · exact False.elim (by have := hlt4 w hwe; omega)
        · rw [mem_redBlueMixedWitness_edges_iff] at he
          simp only [mem_insert, mem_singleton]
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl
          · have hlt : ∀ x ∈ ({0, 1, 2} : Finset (Fin 8)), x.1 < 4 := by decide
            exact False.elim (by have := hlt w hwe; omega)
          · have hlt : ∀ x ∈ ({0, 1, 3} : Finset (Fin 8)), x.1 < 4 := by decide
            exact False.elim (by have := hlt w hwe; omega)
          · have hlt : ∀ x ∈ ({0, 2, 3} : Finset (Fin 8)), x.1 < 4 := by decide
            exact False.elim (by have := hlt w hwe; omega)
          · have hlt : ∀ x ∈ ({1, 2, 3} : Finset (Fin 8)), x.1 < 4 := by decide
            exact False.elim (by have := hlt w hwe; omega)
          · exact Or.inl rfl
          · exact Or.inr rfl
      let E5 : Finset (Finset (Fin 8)) := insert e₀ (xs.image e₁ ∪ xs.image e₂)
      have hE5_sub : E5 ⊆ ({({4, 5, 6} : Finset (Fin 8)), {4, 5, 7}} :
          Finset (Finset (Fin 8))) := by
        intro e he
        simp only [E5, mem_insert, mem_union, mem_image] at he
        rcases he with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact hright_sub hu_ge he₀ hu₀
        · exact hright_sub hu_ge (he₁ x hx).1 (he₁ x hx).2.1
        · exact hright_sub hv_ge (he₂ x hx).1 (he₂ x hx).2.1
      have hdisj12 : Disjoint (xs.image e₁) (xs.image e₂) := by
        refine disjoint_left.mpr fun e h1 h2 ↦ ?_
        rcases mem_image.mp h1 with ⟨x, hx, rfl⟩
        rcases mem_image.mp h2 with ⟨y, hy, hEq⟩
        exact hne₁₂ x hx y hy hEq.symm
      have he₀_not : e₀ ∉ xs.image e₁ ∪ xs.image e₂ := by
        simp only [mem_union, mem_image, not_or]
        exact ⟨fun ⟨x, hx, h⟩ ↦ (hne₀ x hx).1 h, fun ⟨x, hx, h⟩ ↦ (hne₀ x hx).2 h⟩
      have hinj₁ : Set.InjOn e₁ (xs : Set (Fin 8)) := fun x hx y hy hEq ↦ by
        by_contra hxy; exact (hinj x hx y hy hxy).1 hEq
      have hinj₂ : Set.InjOn e₂ (xs : Set (Fin 8)) := fun x hx y hy hEq ↦ by
        by_contra hxy; exact (hinj x hx y hy hxy).2 hEq
      have hE5_card : #E5 = 5 := by
        dsimp only [E5]
        rw [card_insert_of_notMem he₀_not, card_union_of_disjoint hdisj12,
          card_image_of_injOn hinj₁, card_image_of_injOn hinj₂, hxs_card]
      have hle2 : #E5 ≤ 2 := (card_le_card hE5_sub).trans (by decide)
      omega
  have hred2 : 2 ≤ #(redRichSubhypergraph redBlueMixedWitness).edges := by
    have hm1 : ({4, 5, 6} : Finset (Fin 8)) ∈ (redRichSubhypergraph redBlueMixedWitness).edges := by
      simp only [mem_redRichSubhypergraph_edges_iff, codegree_def, redBlueMixedWitness_def]
      decide
    have hm2 : ({4, 5, 7} : Finset (Fin 8)) ∈ (redRichSubhypergraph redBlueMixedWitness).edges := by
      simp only [mem_redRichSubhypergraph_edges_iff, codegree_def, redBlueMixedWitness_def]
      decide
    have hsub : ({({4, 5, 6} : Finset (Fin 8)), {4, 5, 7}} : Finset (Finset (Fin 8))) ⊆
        (redRichSubhypergraph redBlueMixedWitness).edges :=
      insert_subset hm1 (singleton_subset_iff.mpr hm2)
    have h2 : #({({4, 5, 6} : Finset (Fin 8)), {4, 5, 7}} : Finset (Finset (Fin 8))) = 2 := by
      decide
    exact h2 ▸ card_le_card hsub
  have hblue4 : 4 ≤ #(blueRichSubhypergraph redBlueMixedWitness).edges := by
    have hm1 :
        ({0, 1, 2} : Finset (Fin 8)) ∈ (blueRichSubhypergraph redBlueMixedWitness).edges := by
      simp only [mem_blueRichSubhypergraph_edges_iff, codegree_def, redBlueMixedWitness_def]
      decide
    have hm2 :
        ({0, 1, 3} : Finset (Fin 8)) ∈ (blueRichSubhypergraph redBlueMixedWitness).edges := by
      simp only [mem_blueRichSubhypergraph_edges_iff, codegree_def, redBlueMixedWitness_def]
      decide
    have hm3 :
        ({0, 2, 3} : Finset (Fin 8)) ∈ (blueRichSubhypergraph redBlueMixedWitness).edges := by
      simp only [mem_blueRichSubhypergraph_edges_iff, codegree_def, redBlueMixedWitness_def]
      decide
    have hm4 :
        ({1, 2, 3} : Finset (Fin 8)) ∈ (blueRichSubhypergraph redBlueMixedWitness).edges := by
      simp only [mem_blueRichSubhypergraph_edges_iff, codegree_def, redBlueMixedWitness_def]
      decide
    have hsub : ({({0, 1, 2} : Finset (Fin 8)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} :
        Finset (Finset (Fin 8))) ⊆ (blueRichSubhypergraph redBlueMixedWitness).edges :=
      insert_subset hm1 (insert_subset hm2 (insert_subset hm3 (singleton_subset_iff.mpr hm4)))
    have h4 : #({({0, 1, 2} : Finset (Fin 8)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} :
        Finset (Finset (Fin 8))) = 4 := by decide
    exact h4 ▸ card_le_card hsub
  have hpart := card_edges_redRich_add_blueRich redBlueMixedWitness
  have htot : #redBlueMixedWitness.edges = 6 := by
    rw [redBlueMixedWitness_def]
    decide
  exact ⟨hfree, by omega, by omega⟩

end JointNonVacuity

end Papers.arxiv_2110_01184
