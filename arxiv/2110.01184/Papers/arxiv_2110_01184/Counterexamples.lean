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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counterexamples, Extremal Lower Bounds, and Source Repairs for `arxiv-2110.01184`

Formal counterexamples, repairs, and lower-bound constructions for Ghosh, Győri, Nagy-György,
Paulos, Xiao, and Zamora, *Book free 3-uniform hypergraphs* (`arXiv:2110.01184v2`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 3 (`main.tex:111-113`) and supplementary equality disproofs**:
   `theorem_three_ruzsa_szemeredi` proves the two-sided Ruzsa–Szemerédi (`< ε * n^2` upper bound,
   strengthening `arXiv:2110.01184v2`'s `at most ε n^2`) and Behrend lower bound.
   `theorem_three_literal_strong_disproof` and `theorem_three_literal_disproof` are retained as
   supplementary negative results showing that equality `= ε * n^2` cannot hold (noting that
   `arXiv:2110.01184v2` already states `at most ε n^2`).
2. **Claim 7 intermediate bound (`main.tex:225-228`)**:
   `sevenVertexLinearWitness`, `card_edges_sevenVertexLinearWitness`,
   `isLinear_sevenVertexLinearWitness`, `isBergeFree_sevenVertexLinearWitness_bookGraph_two`,
   `sevenVertexLinearWitness_two_bergeTriangles`, and `lemma_seven_intermediate_disproof` refute
   the `≤ k - 1` Berge-triangle bound inside the proof of Claim 7.
3. **Supplementary `k`-independent threshold disproofs**:
   `disjointCompleteThree`, `mem_disjointCompleteThree_edges_iff`,
   `card_edges_disjointCompleteThree`, `isBergeFree_disjointCompleteThree_bookGraph`,
   `blueRichSubhypergraph_disjointCompleteThree_edges`, `lemma_seven_literal_disproof`, and
   `theorem_four_literal_disproof` show that a `k`-independent `√((6k - 8)(3k - 2))` threshold
   fails when `k` is not fixed before choosing `n₀` (noting that `arXiv:2110.01184v2` Theorem 4 is
   existential and Section 2 sets `n₁(k, ε) = max(18k + 12, n₀(ε / (6k^2 - 8k)))`).
4. **Doubled-vertex `⌈n/4⌉ + ⌊n/4⌋` extremal count (`main.tex:122`, Figure 1)**:
   `extremal_construction_vertex_count_disproof`, `nonempty_copy_cycleGraph_three_bookGraph`,
   `isBergeFree_doubledBipartiteThreeFin_bookGraph`, `bergeExtremalNumber_three_bookGraph_ge`,
   and `sq_le_eight_mul_bergeExtremalNumber_three_bookGraph`.

## Source correspondence

- `main.tex` (`arXiv:2110.01184v2`):
  - `main.tex:111-113` (Theorem 3): `theorem_three_ruzsa_szemeredi`.
  - `main.tex:225-228` (proof of Claim 7): `≤ k - 1` Berge triangles sitting on `{a, b}` in
    linear $B_k$-free hypergraphs disproved via `sevenVertexLinearWitness` and
    `lemma_seven_intermediate_disproof`.
  - `main.tex:122` (Figure 1): `⌈n/4⌉ + ⌊n/4⌋` doubled vertex count exceeding `n` for
    `n ≡ 1 (mod 4)` disproved in `extremal_construction_vertex_count_disproof`, and repaired on
    `Fin n` via `doubledBipartiteThreeFin`.
-/

public section

namespace Papers.arxiv_2110_01184

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

/-! ### 1. Literal Theorem 3 Disproof and Repaired Ruzsa–Szemerédi Statement -/

section TheoremThreeDisproof

/-- **Strong disproof of the literal Ruzsa–Szemerédi equality**: for every
`ε > 0` and every `n₀ : ℕ`, there exists `n > n₀` with `ex_3^{lin}(n, C_3) ≠ ε * n^2`. -/
theorem theorem_three_literal_strong_disproof (ε : ℝ) (hε : 0 < ε) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ < n ∧
      (linearBergeExtremalNumber 3 n (cycleGraph 3) : ℝ) ≠ ε * (n : ℝ) ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := linearBergeExtremalNumber_three_cycleGraph_three_le_mul_sq (half_pos hε)
  let n : ℕ := max N₀ (n₀ + 1)
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  have hle := hN₀ n (le_max_left _ _)
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by dsimp [n]; omega : 0 < n)
    exact sq_pos_of_pos this
  intro heq
  nlinarith

/-- **Disproof of the literal Ruzsa–Szemerédi equality**: the literal
equality `ex_3^{lin}(n, C_3) = ε * n^2` for all `ε > 0` and large `n` is false. -/
theorem theorem_three_literal_disproof :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      (linearBergeExtremalNumber 3 n (cycleGraph 3) : ℝ) = ε * (n : ℝ) ^ 2) := by
  intro h
  obtain ⟨n₀, hn₀⟩ := h 1 zero_lt_one
  obtain ⟨n, hn, hne⟩ := theorem_three_literal_strong_disproof 1 zero_lt_one n₀
  exact hne (hn₀ n hn)

/-- **Repaired Ruzsa–Szemerédi and Behrend linear bounds**: `ex_3^{lin}(n, C_3) < ε * n^2`
for large `n` (with strict inequality `<` in place of `=`) and
`n ^ (2 - c / √(log n)) < ex_3^{lin}(n, C_3)` for a constant `c > 0` and large `n`. -/
theorem theorem_three_ruzsa_szemeredi :
    (∀ {ε : ℝ}, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      (linearBergeExtremalNumber 3 n (cycleGraph 3) : ℝ) < ε * (n : ℝ) ^ 2) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (n : ℝ) ^ (2 - c / Real.sqrt (Real.log n)) <
        (linearBergeExtremalNumber 3 n (cycleGraph 3) : ℝ)) := by
  refine ⟨fun {ε} hε ↦ ?_, behrend_linear_berge_triangle_lower_bound⟩
  obtain ⟨N₀, hN₀⟩ := linearBergeExtremalNumber_three_cycleGraph_three_le_mul_sq (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hle := hN₀ n (by omega)
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact sq_pos_of_pos this
  nlinarith

end TheoremThreeDisproof

/-! ### 2. Disproof of the Lemma 7 Intermediate Claim (`main.tex:200`) -/

section LemmaSevenIntermediateDisproof

private lemma isBergeFree_bookGraph_of_card_edges_lt {r k : ℕ} {V : Type*}
    {H : UniformHypergraph r V} (hcard : #H.edges < 2 * k + 1) :
    H.IsBergeFree (bookGraph k) := by
  rw [isBergeFree_iff, containsBerge_iff]
  rintro ⟨b⟩
  have hle : Fintype.card (bookGraph k).edgeSet ≤ Fintype.card H.edges :=
    Fintype.card_le_of_injective b.toEdge b.toEdge.injective
  have hcard_book : Fintype.card (bookGraph k).edgeSet = #(bookGraph k).edgeFinset := by
    simp [SimpleGraph.edgeFinset]
  rw [hcard_book, card_edgeFinset_bookGraph, Fintype.card_coe] at hle
  omega

/-- A `7`-vertex, `4`-edge linear `3`-uniform hypergraph with two distinct Berge triangles sitting
on the pair `{0, 1}` of `{0, 1, 2}` that share the hyperedge `{0, 3, 4}`. -/
def sevenVertexLinearWitness : UniformHypergraph 3 (Fin 7) where
  edges := {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {1, 4, 6}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `sevenVertexLinearWitness.edges`. -/
lemma sevenVertexLinearWitness_def :
    sevenVertexLinearWitness.edges = {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {1, 4, 6}} := by rfl

/-- Membership characterization for `sevenVertexLinearWitness.edges`. -/
@[simp]
theorem mem_sevenVertexLinearWitness_edges_iff {e : Finset (Fin 7)} :
    e ∈ sevenVertexLinearWitness.edges ↔
      e = {0, 1, 2} ∨ e = {0, 3, 4} ∨ e = {1, 3, 5} ∨ e = {1, 4, 6} := by
  rw [sevenVertexLinearWitness_def]
  simp only [mem_insert, mem_singleton]

/-- `sevenVertexLinearWitness` has `4` hyperedges. -/
theorem card_edges_sevenVertexLinearWitness : #sevenVertexLinearWitness.edges = 4 := by
  rw [sevenVertexLinearWitness_def]
  decide

/-- `sevenVertexLinearWitness` is linear. -/
theorem isLinear_sevenVertexLinearWitness : sevenVertexLinearWitness.IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rw [sevenVertexLinearWitness_def] at he₁ he₂
  simp only [mem_insert, mem_singleton] at he₁ he₂
  rcases he₁ with rfl | rfl | rfl | rfl <;>
    rcases he₂ with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

/-- `sevenVertexLinearWitness` is Berge-$B_2$-free (having only `4 < 5` hyperedges). -/
theorem isBergeFree_sevenVertexLinearWitness_bookGraph_two :
    sevenVertexLinearWitness.IsBergeFree (bookGraph 2) :=
  isBergeFree_bookGraph_of_card_edges_lt (by rw [card_edges_sevenVertexLinearWitness]; omega)

/-- Explicit witness on `sevenVertexLinearWitness`: `e₀ = {0, 1, 2}` supports
two distinct Berge triangles `(3, {0, 3, 4}, {1, 3, 5})` and `(4, {0, 3, 4}, {1, 4, 6})` on
`{0, 1}`, even though `sevenVertexLinearWitness` is linear and Berge-$B_2$-free. -/
theorem sevenVertexLinearWitness_two_bergeTriangles :
    sevenVertexLinearWitness.IsLinear ∧
      sevenVertexLinearWitness.IsBergeFree (bookGraph 2) ∧
      ({0, 1, 2} : Finset (Fin 7)) ∈ sevenVertexLinearWitness.edges ∧
      (0 : Fin 7) ∈ ({0, 1, 2} : Finset (Fin 7)) ∧
      (1 : Fin 7) ∈ ({0, 1, 2} : Finset (Fin 7)) ∧
      (0 : Fin 7) ≠ 1 ∧
      (3 : Fin 7) ≠ 4 ∧ (3 : Fin 7) ≠ 0 ∧ (3 : Fin 7) ≠ 1 ∧
      (4 : Fin 7) ≠ 0 ∧ (4 : Fin 7) ≠ 1 ∧
      ({0, 3, 4} : Finset (Fin 7)) ∈ sevenVertexLinearWitness.edges ∧
      ({1, 3, 5} : Finset (Fin 7)) ∈ sevenVertexLinearWitness.edges ∧
      ({1, 4, 6} : Finset (Fin 7)) ∈ sevenVertexLinearWitness.edges ∧
      ({0, 3, 4} : Finset (Fin 7)) ≠ {0, 1, 2} ∧
      ({1, 3, 5} : Finset (Fin 7)) ≠ {0, 1, 2} ∧
      ({1, 4, 6} : Finset (Fin 7)) ≠ {0, 1, 2} ∧
      ({0, 3, 4} : Finset (Fin 7)) ≠ {1, 3, 5} ∧
      ({0, 3, 4} : Finset (Fin 7)) ≠ {1, 4, 6} ∧
      (0 : Fin 7) ∈ ({0, 3, 4} : Finset (Fin 7)) ∧ (3 : Fin 7) ∈ ({0, 3, 4} : Finset (Fin 7)) ∧
      (1 : Fin 7) ∈ ({1, 3, 5} : Finset (Fin 7)) ∧ (3 : Fin 7) ∈ ({1, 3, 5} : Finset (Fin 7)) ∧
      (0 : Fin 7) ∈ ({0, 3, 4} : Finset (Fin 7)) ∧ (4 : Fin 7) ∈ ({0, 3, 4} : Finset (Fin 7)) ∧
      (1 : Fin 7) ∈ ({1, 4, 6} : Finset (Fin 7)) ∧
      (4 : Fin 7) ∈ ({1, 4, 6} : Finset (Fin 7)) := by
  refine ⟨isLinear_sevenVertexLinearWitness,
    isBergeFree_sevenVertexLinearWitness_bookGraph_two, ?_⟩
  simp only [mem_sevenVertexLinearWitness_edges_iff]
  decide

/-- **Disproof of the linear `(k - 1)` Berge-triangle claim**: it is false that for
some vertex threshold `N₀` and every `k ≥ 2`, every linear $B_k$-free `3`-uniform hypergraph `H`
on at least `N₀` vertices has at most `k - 1` Berge triangles sitting on a pair `{a, b}` of a
hyperedge `e₀ ∈ H.edges` (refuted at `k = 2` by padding `sevenVertexLinearWitness`). -/
theorem lemma_seven_intermediate_disproof.{u} :
    ¬ (∃ N₀ : ℕ, ∀ k : ℕ, 2 ≤ k →
        ∀ (V : Type u) [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
          ∀ H : UniformHypergraph 3 V, H.IsLinear → H.IsBergeFree (bookGraph k) →
            ∀ e₀ ∈ H.edges, ∀ a ∈ e₀, ∀ b ∈ e₀, a ≠ b →
              #(Finset.univ.filter fun d : V ↦
                d ≠ a ∧ d ≠ b ∧ ∃ f₁ ∈ H.edges, ∃ f₂ ∈ H.edges,
                  f₁ ≠ e₀ ∧ f₂ ≠ e₀ ∧ f₁ ≠ f₂ ∧
                  a ∈ f₁ ∧ d ∈ f₁ ∧ b ∈ f₂ ∧ d ∈ f₂) ≤ k - 1) := by
  rintro ⟨N₀, hclaim⟩
  let ι : Fin 7 ↪ ULift.{u} (Fin (7 + N₀)) :=
    (Fin.castAddEmb N₀).trans Equiv.ulift.symm.toEmbedding
  let H : UniformHypergraph 3 (ULift.{u} (Fin (7 + N₀))) := sevenVertexLinearWitness.mapEmb ι
  have hlin : H.IsLinear := isLinear_sevenVertexLinearWitness.mapEmb ι
  have hfree : H.IsBergeFree (bookGraph 2) := isBergeFree_bookGraph_of_card_edges_lt (by
    rw [show #H.edges = #sevenVertexLinearWitness.edges from card_edges_mapEmb ι _,
      card_edges_sevenVertexLinearWitness]
    omega)
  have hcardV : N₀ ≤ Fintype.card (ULift.{u} (Fin (7 + N₀))) := by
    rw [Fintype.card_ulift, Fintype.card_fin]; omega
  let e₀ : Finset (ULift.{u} (Fin (7 + N₀))) := ({0, 1, 2} : Finset (Fin 7)).map ι
  have he₀ : e₀ ∈ H.edges := mem_mapEmb_edges_iff.mpr
    ⟨{0, 1, 2}, mem_sevenVertexLinearWitness_edges_iff.mpr (Or.inl rfl), rfl⟩
  have ha : ι 0 ∈ e₀ := mem_map.mpr ⟨0, by decide, rfl⟩
  have hb : ι 1 ∈ e₀ := mem_map.mpr ⟨1, by decide, rfl⟩
  have hab : ι 0 ≠ ι 1 := fun h ↦ absurd (ι.injective h) (by decide)
  have hle := hclaim 2 (le_refl 2) (ULift.{u} (Fin (7 + N₀))) hcardV H hlin hfree e₀ he₀
    (ι 0) ha (ι 1) hb hab
  let f₀₃₄ : Finset (ULift.{u} (Fin (7 + N₀))) := ({0, 3, 4} : Finset (Fin 7)).map ι
  let f₁₃₅ : Finset (ULift.{u} (Fin (7 + N₀))) := ({1, 3, 5} : Finset (Fin 7)).map ι
  let f₁₄₆ : Finset (ULift.{u} (Fin (7 + N₀))) := ({1, 4, 6} : Finset (Fin 7)).map ι
  have hf₀₃₄ : f₀₃₄ ∈ H.edges := mem_mapEmb_edges_iff.mpr
    ⟨{0, 3, 4}, mem_sevenVertexLinearWitness_edges_iff.mpr (Or.inr (Or.inl rfl)), rfl⟩
  have hf₁₃₅ : f₁₃₅ ∈ H.edges := mem_mapEmb_edges_iff.mpr
    ⟨{1, 3, 5}, mem_sevenVertexLinearWitness_edges_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
  have hf₁₄₆ : f₁₄₆ ∈ H.edges := mem_mapEmb_edges_iff.mpr
    ⟨{1, 4, 6}, mem_sevenVertexLinearWitness_edges_iff.mpr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
  have hmap_ne : ∀ {s₁ s₂ : Finset (Fin 7)}, s₁ ≠ s₂ → s₁.map ι ≠ s₂.map ι :=
    fun hne h ↦ hne (Finset.map_injective ι h)
  have h3_mem : ι 3 ∈ Finset.univ.filter (fun d : ULift.{u} (Fin (7 + N₀)) ↦
      d ≠ ι 0 ∧ d ≠ ι 1 ∧ ∃ f₁ ∈ H.edges, ∃ f₂ ∈ H.edges,
        f₁ ≠ e₀ ∧ f₂ ≠ e₀ ∧ f₁ ≠ f₂ ∧ ι 0 ∈ f₁ ∧ d ∈ f₁ ∧ ι 1 ∈ f₂ ∧ d ∈ f₂) := by
    refine mem_filter.mpr ⟨mem_univ _, fun h ↦ absurd (ι.injective h) (by decide),
      fun h ↦ absurd (ι.injective h) (by decide), f₀₃₄, hf₀₃₄, f₁₃₅, hf₁₃₅,
      hmap_ne (by decide), hmap_ne (by decide), hmap_ne (by decide),
      mem_map.mpr ⟨0, by decide, rfl⟩, mem_map.mpr ⟨3, by decide, rfl⟩,
      mem_map.mpr ⟨1, by decide, rfl⟩, mem_map.mpr ⟨3, by decide, rfl⟩⟩
  have h4_mem : ι 4 ∈ Finset.univ.filter (fun d : ULift.{u} (Fin (7 + N₀)) ↦
      d ≠ ι 0 ∧ d ≠ ι 1 ∧ ∃ f₁ ∈ H.edges, ∃ f₂ ∈ H.edges,
        f₁ ≠ e₀ ∧ f₂ ≠ e₀ ∧ f₁ ≠ f₂ ∧ ι 0 ∈ f₁ ∧ d ∈ f₁ ∧ ι 1 ∈ f₂ ∧ d ∈ f₂) := by
    refine mem_filter.mpr ⟨mem_univ _, fun h ↦ absurd (ι.injective h) (by decide),
      fun h ↦ absurd (ι.injective h) (by decide), f₀₃₄, hf₀₃₄, f₁₄₆, hf₁₄₆,
      hmap_ne (by decide), hmap_ne (by decide), hmap_ne (by decide),
      mem_map.mpr ⟨0, by decide, rfl⟩, mem_map.mpr ⟨4, by decide, rfl⟩,
      mem_map.mpr ⟨1, by decide, rfl⟩, mem_map.mpr ⟨4, by decide, rfl⟩⟩
  have h34_ne : ι 3 ≠ ι 4 := fun h ↦ absurd (ι.injective h) (by decide)
  have hsub : ({ι 3, ι 4} : Finset (ULift.{u} (Fin (7 + N₀)))) ⊆ _ :=
    insert_subset h3_mem (singleton_subset_iff.mpr h4_mem)
  have hcard2 : 2 ≤ #({ι 3, ι 4} : Finset (ULift.{u} (Fin (7 + N₀)))) := by
    rw [card_pair h34_ne]
  have hle2 := hcard2.trans (card_le_card hsub)
  omega

end LemmaSevenIntermediateDisproof

/-! ### 3. Disjoint Copies of $K_{k+1}^{(3)}$ and Literal Threshold Disproofs -/

section DisjointCompleteThree

/-- `t` vertex-disjoint copies of the complete `3`-uniform hypergraph $K_{k+1}^{(3)}$ on
`Fin t × Fin (k + 1)`. -/
def disjointCompleteThree (t k : ℕ) : UniformHypergraph 3 (Fin t × Fin (k + 1)) where
  edges := ((univ : Finset (Fin t × Fin (k + 1))).powersetCard 3).filter
    fun e ↦ ∃ i : Fin t, ∀ x ∈ e, x.1 = i
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `(disjointCompleteThree t k).edges`. -/
lemma disjointCompleteThree_def (t k : ℕ) :
    (disjointCompleteThree t k).edges =
      ((univ : Finset (Fin t × Fin (k + 1))).powersetCard 3).filter
        fun e ↦ ∃ i : Fin t, ∀ x ∈ e, x.1 = i := by rfl

/-- Membership characterization for `(disjointCompleteThree t k).edges`. -/
@[simp]
theorem mem_disjointCompleteThree_edges_iff {t k : ℕ} {e : Finset (Fin t × Fin (k + 1))} :
    e ∈ (disjointCompleteThree t k).edges ↔ #e = 3 ∧ ∃ i : Fin t, ∀ x ∈ e, x.1 = i := by
  rw [disjointCompleteThree_def]
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]

private def sliceEmb (t k : ℕ) (i : Fin t) : Fin (k + 1) ↪ Fin t × Fin (k + 1) :=
  ⟨fun y ↦ (i, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

/-- Exact edge count of `disjointCompleteThree t k`: `t * (k + 1).choose 3`. -/
theorem card_edges_disjointCompleteThree (t k : ℕ) :
    #(disjointCompleteThree t k).edges = t * (k + 1).choose 3 := by
  let sliceEdges (i : Fin t) : Finset (Finset (Fin t × Fin (k + 1))) :=
    ((univ : Finset (Fin (k + 1))).powersetCard 3).map
      (Finset.mapEmbedding (sliceEmb t k i)).toEmbedding
  have hpart :
      (disjointCompleteThree t k).edges = (univ : Finset (Fin t)).biUnion sliceEdges := by
    ext e
    simp only [mem_disjointCompleteThree_edges_iff, mem_biUnion, mem_univ, true_and, sliceEdges,
      mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_powersetCard, subset_univ]
    constructor
    · rintro ⟨he, i, hi⟩
      let f : Finset (Fin (k + 1)) := e.image Prod.snd
      have hinj : Set.InjOn Prod.snd (e : Set (Fin t × Fin (k + 1))) := by
        intro x hx y hy hxy
        exact Prod.ext ((hi x hx).trans (hi y hy).symm) hxy
      have hf_card : #f = 3 := by rw [card_image_of_injOn hinj, he]
      refine ⟨i, f, hf_card, ?_⟩
      ext x
      simp only [mem_map, sliceEmb, f, mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        exact (Prod.ext (hi z hz).symm rfl : (i, z.2) = z) ▸ hz
      · intro hx
        exact ⟨x.2, ⟨x, hx, rfl⟩, Prod.ext (hi x hx).symm rfl⟩
    · rintro ⟨i, f, hf, rfl⟩
      refine ⟨by rw [card_map, hf], i, fun x hx ↦ ?_⟩
      rcases mem_map.mp hx with ⟨y, _, rfl⟩
      rfl
  have hdisj : ((univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint sliceEdges := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun e hi hj ↦ ?_
    simp only [sliceEdges, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
      mem_powersetCard, subset_univ, true_and] at hi hj
    rcases hi with ⟨f₁, hf₁, rfl⟩
    rcases hj with ⟨f₂, hf₂, hEq⟩
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < #f₁)
    have hmem : (i, y) ∈ f₂.map (sliceEmb t k j) :=
      hEq ▸ mem_map.mpr ⟨y, hy, rfl⟩
    rcases mem_map.mp hmem with ⟨y', _, hy'⟩
    exact hij (congrArg Prod.fst hy').symm
  rw [hpart, card_biUnion hdisj]
  have hslice_card : ∀ i : Fin t, #(sliceEdges i) = (k + 1).choose 3 := fun i ↦ by
    simp [sliceEdges, card_powersetCard]
  rw [sum_congr rfl fun i _ ↦ hslice_card i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Every `disjointCompleteThree t k` is Berge-$B_k$-free, since each connected component has
only `k + 1` vertices whereas a Berge $B_k$ requires `k + 2` vertices in the same component. -/
theorem isBergeFree_disjointCompleteThree_bookGraph (t k : ℕ) :
    (disjointCompleteThree t k).IsBergeFree (bookGraph k) := by
  rw [isBergeFree_bookGraph_iff, containsBerge_bookGraph_iff]
  rintro ⟨u, v, huv, e₀, he₀, hu₀, hv₀, xs, hxs_card, hu_xs, hv_xs, e₁, _, he₁, _⟩
  rcases mem_disjointCompleteThree_edges_iff.mp he₀ with ⟨_, i₀, hi₀⟩
  have hu_fst : u.1 = i₀ := hi₀ u hu₀
  have hv_fst : v.1 = i₀ := hi₀ v hv₀
  have hxs_fst : ∀ x ∈ xs, x.1 = i₀ := fun x hx ↦ by
    rcases he₁ x hx with ⟨hex, hux, hxx⟩
    rcases mem_disjointCompleteThree_edges_iff.mp hex with ⟨_, ix, hix⟩
    exact (hix x hxx).trans ((hix u hux).symm.trans hu_fst)
  let slice : Finset (Fin t × Fin (k + 1)) :=
    (univ : Finset (Fin (k + 1))).image fun y ↦ (i₀, y)
  have hsub : insert u (insert v xs) ⊆ slice := by
    intro w hw
    simp only [mem_insert] at hw
    have hw_fst : w.1 = i₀ := by
      rcases hw with rfl | rfl | hw
      · exact hu_fst
      · exact hv_fst
      · exact hxs_fst w hw
    exact mem_image.mpr ⟨w.2, mem_univ _, Prod.ext hw_fst.symm rfl⟩
  have hcard_lhs : #(insert u (insert v xs)) = k + 2 := by
    rw [card_insert_of_notMem, card_insert_of_notMem hv_xs, hxs_card]
    simp [huv, hu_xs]
  have hcard_rhs : #slice ≤ k + 1 :=
    (card_image_le).trans (by rw [card_univ, Fintype.card_fin])
  have hle := hcard_lhs ▸ (card_le_card hsub).trans hcard_rhs
  omega

/-- For `3 ≤ k`, every hyperedge of `disjointCompleteThree t k` is blue-rich, so
`blueRichSubhypergraph (disjointCompleteThree t k)` equals `disjointCompleteThree t k`. -/
theorem blueRichSubhypergraph_disjointCompleteThree_edges (t : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    (blueRichSubhypergraph (disjointCompleteThree t k)).edges =
      (disjointCompleteThree t k).edges := by
  apply Subset.antisymm (blueRichSubhypergraph_edges_subset _)
  intro e he
  rw [mem_blueRichSubhypergraph_edges_iff]
  refine ⟨he, ?_⟩
  rcases mem_disjointCompleteThree_edges_iff.mp he with ⟨he3, i₀, hi₀⟩
  let slice : Finset (Fin t × Fin (k + 1)) :=
    (univ : Finset (Fin (k + 1))).map (sliceEmb t k i₀)
  have he_sub : e ⊆ slice := fun x hx ↦
    mem_map.mpr ⟨x.2, mem_univ _, Prod.ext (hi₀ x hx).symm rfl⟩
  have hslice_card : #slice = k + 1 := by simp [slice]
  have hdiff_pos : 0 < #(slice \ e) := by
    rw [card_sdiff_of_subset he_sub, hslice_card, he3]
    omega
  obtain ⟨z, hz⟩ := card_pos.mp hdiff_pos
  rcases mem_sdiff.mp hz with ⟨hz_slice, hz_not_e⟩
  have hz_fst : z.1 = i₀ := by
    rcases mem_map.mp hz_slice with ⟨y, _, rfl⟩
    rfl
  have hall_blue : ∀ p ∈ e.powersetCard 2, 2 ≤ (disjointCompleteThree t k).codegree p := by
    intro p hp
    rcases mem_powersetCard.mp hp with ⟨hp_sub, hp2⟩
    let e' : Finset (Fin t × Fin (k + 1)) := insert z p
    have hz_not_p : z ∉ p := fun h ↦ hz_not_e (hp_sub h)
    have he'3 : #e' = 3 := by rw [card_insert_of_notMem hz_not_p, hp2]
    have he'_mem : e' ∈ (disjointCompleteThree t k).edges := by
      rw [mem_disjointCompleteThree_edges_iff]
      refine ⟨he'3, i₀, fun x hx ↦ ?_⟩
      rcases mem_insert.mp hx with rfl | hxp
      · exact hz_fst
      · exact hi₀ x (hp_sub hxp)
    have he_ne : e ≠ e' := fun hEq ↦ hz_not_e (hEq ▸ mem_insert_self z p)
    have hp_e' : p ⊆ e' := subset_insert z p
    have hsub2 : ({e, e'} : Finset (Finset (Fin t × Fin (k + 1)))) ⊆
        (disjointCompleteThree t k).edges.filter (p ⊆ ·) := by
      intro f hf
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact mem_filter.mpr ⟨he, hp_sub⟩
      · exact mem_filter.mpr ⟨he'_mem, hp_e'⟩
    rw [codegree_def]
    calc 2 = #({e, e'} : Finset (Finset (Fin t × Fin (k + 1)))) := (card_pair he_ne).symm
      _ ≤ #((disjointCompleteThree t k).edges.filter (p ⊆ ·)) := card_le_card hsub2
  rw [filter_true_of_mem hall_blue, card_powersetCard, he3]
  decide

private lemma two_mul_choose_two (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1).choose 1 := by
      rw [Nat.choose_succ_succ, add_comm]
    rw [h1, Nat.choose_one_right]
    nlinarith

private lemma six_mul_choose_three (k : ℕ) (hk : 1 ≤ k) :
    6 * (k + 1).choose 3 = (k + 1) * k * (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : (m + 1 + 1 + 1).choose 3 = (m + 1 + 1).choose 3 + (m + 1 + 1).choose 2 := by
      rw [Nat.choose_succ_succ, add_comm]
    have h2 : 2 * (m + 1 + 1).choose 2 = (m + 1 + 1) * (m + 1) :=
      two_mul_choose_two (m + 1)
    have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    have hsub2 : m + 1 + 1 - 1 = m + 1 := Nat.add_sub_cancel (m + 1) 1
    rw [hsub1] at ih
    rw [hsub2]
    nlinarith

private lemma disjointCompleteThree_literal_counterexample {ε : ℝ} (hε : 0 < ε) (n₀ : ℝ → ℕ) :
    ∃ k ≥ 2, ∃ t : ℕ,
      let V := Fin t × Fin (k + 1)
      let H := disjointCompleteThree t k
      3 ≤ k ∧ H.IsBergeFree (bookGraph k) ∧
        max ((n₀ ε : ℝ) * Real.sqrt (((6 * k - 8 : ℕ) : ℝ) * ((3 * k - 2 : ℕ) : ℝ)))
          ((12 * k : ℕ) : ℝ) < (Fintype.card V : ℝ) ∧
        (Fintype.card V : ℝ) ^ 2 / 8 + ε * (Fintype.card V : ℝ) ^ 2 < (#H.edges : ℝ) := by
  let t : ℕ := 6 * n₀ ε + 13
  let k : ℕ := Nat.ceil (6 * (t : ℝ) * (1 / 8 + ε)) + 3
  have hk3 : 3 ≤ k := by dsimp [k]; omega
  have hk2 : 2 ≤ k := by omega
  have ht13 : 13 ≤ t := by dsimp [t]; omega
  refine ⟨k, hk2, t, hk3, isBergeFree_disjointCompleteThree_bookGraph t k, ?_, ?_⟩
  · have hcardV : (Fintype.card (Fin t × Fin (k + 1)) : ℝ) = (t : ℝ) * ((k : ℝ) + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcardV, max_lt_iff]
    constructor
    · have hprod_le : (((6 * k - 8 : ℕ) : ℝ) * ((3 * k - 2 : ℕ) : ℝ)) ≤
          (6 * ((k : ℝ) + 1)) ^ 2 := by
        have h1 : 6 * k - 8 ≤ 6 * (k + 1) := by omega
        have h2 : 3 * k - 2 ≤ 6 * (k + 1) := by omega
        have h1r : ((6 * k - 8 : ℕ) : ℝ) ≤ 6 * ((k : ℝ) + 1) := by exact_mod_cast h1
        have h2r : ((3 * k - 2 : ℕ) : ℝ) ≤ 6 * ((k : ℝ) + 1) := by exact_mod_cast h2
        nlinarith
      have hsqrt_le : Real.sqrt (((6 * k - 8 : ℕ) : ℝ) * ((3 * k - 2 : ℕ) : ℝ)) ≤
          6 * ((k : ℝ) + 1) := by
        calc Real.sqrt (((6 * k - 8 : ℕ) : ℝ) * ((3 * k - 2 : ℕ) : ℝ))
            ≤ Real.sqrt ((6 * ((k : ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt hprod_le
          _ = 6 * ((k : ℝ) + 1) := Real.sqrt_sq (by positivity)
      have hn_lt : (6 * n₀ ε : ℝ) < (t : ℝ) := by
        exact_mod_cast (by dsimp [t]; omega : 6 * n₀ ε < t)
      have hn_mul_lt : ((n₀ ε : ℝ) * (6 * ((k : ℝ) + 1))) < (t : ℝ) * ((k : ℝ) + 1) := by
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        nlinarith
      exact (mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)).trans_lt hn_mul_lt
    · have h12 : 12 * k < t * (k + 1) := by nlinarith
      have h12r : ((12 * k : ℕ) : ℝ) < (t : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast h12
      exact h12r
  · have hcardV : (Fintype.card (Fin t × Fin (k + 1)) : ℝ) = (t : ℝ) * ((k : ℝ) + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    have hedges : (#(disjointCompleteThree t k).edges : ℝ) =
        (t : ℝ) * ((k + 1).choose 3 : ℝ) := by
      rw [card_edges_disjointCompleteThree]
      push_cast
      rfl
    have h6c : (6 : ℝ) * ((k + 1).choose 3 : ℝ) = ((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) - 1) := by
      have hnat := six_mul_choose_three k (by omega)
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hr : ((6 * (k + 1).choose 3 : ℕ) : ℝ) = (((k + 1) * k * (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at hr
      linarith
    have hceil : 6 * (t : ℝ) * (1 / 8 + ε) ≤ (k : ℝ) - 3 := by
      have h := Nat.le_ceil (6 * (t : ℝ) * (1 / 8 + ε))
      have hk_def : (k : ℝ) = (Nat.ceil (6 * (t : ℝ) * (1 / 8 + ε)) : ℝ) + 3 := by
        dsimp [k]; push_cast; rfl
      linarith
    have hk_sub : 6 * (t : ℝ) * (1 / 8 + ε) < (k : ℝ) - 2 := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hstep1 : 6 * (t : ℝ) * (1 / 8 + ε) * ((k : ℝ) + 1) < ((k : ℝ) - 2) * ((k : ℝ) + 1) :=
      mul_lt_mul_of_pos_right hk_sub hk1_pos
    have hstep2 : ((k : ℝ) - 2) * ((k : ℝ) + 1) < (k : ℝ) * ((k : ℝ) - 1) := by linarith
    have hstep3 : 6 * (t : ℝ) * (1 / 8 + ε) * ((k : ℝ) + 1) < (k : ℝ) * ((k : ℝ) - 1) :=
      hstep1.trans hstep2
    have hmul_tk : 0 < (t : ℝ) * ((k : ℝ) + 1) := mul_pos ht_pos hk1_pos
    have hstep4 : 6 * (t : ℝ) * (1 / 8 + ε) * ((k : ℝ) + 1) * ((t : ℝ) * ((k : ℝ) + 1)) <
        (k : ℝ) * ((k : ℝ) - 1) * ((t : ℝ) * ((k : ℝ) + 1)) :=
      mul_lt_mul_of_pos_right hstep3 hmul_tk
    rw [hcardV, hedges]
    nlinarith [h6c]

private lemma codegree_mapEquiv {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (φ : U ≃ V) (H : UniformHypergraph r U) (p : Finset U) :
    (H.mapEquiv φ).codegree (p.map φ.toEmbedding) = H.codegree p := by
  rw [codegree_def, codegree_def]
  refine card_bij (fun e _ ↦ e.map φ.symm.toEmbedding) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective φ.symm.toEmbedding h) ?_
  · intro e he
    rcases mem_filter.mp he with ⟨he', hp'⟩
    rw [mem_mapEquiv_edges_iff] at he'
    refine mem_filter.mpr ⟨he', fun x hx ↦ ?_⟩
    exact mem_map.mpr ⟨φ x, hp' (mem_map_of_mem _ hx), φ.symm_apply_apply x⟩
  · intro e he
    rcases mem_filter.mp he with ⟨heH, hp⟩
    refine ⟨e.map φ.toEmbedding, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact map_mem_mapEquiv_edges_iff.mpr heH
    · exact map_subset_map.mpr hp
    · ext x; simp

/-- **Disproof of the literal blue-rich threshold**: for every `ε > 0` and every
function `n₀ : ℝ → ℕ`, there exist `k ≥ 2` and a $B_k$-free `3`-uniform hypergraph `H` on `V`
with `|V| > max (n₀ ε * √((6k - 8)(3k - 2))) (12k)` whose blue-rich subhypergraph `H₂`
satisfies `#H₂.edges > ε * |V|^2`. -/
theorem lemma_seven_literal_disproof.{u} :
    ∀ {ε : ℝ}, 0 < ε → ∀ n₀ : ℝ → ℕ,
      ∃ k ≥ 2, ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (H : UniformHypergraph 3 V),
        H.IsBergeFree (bookGraph k) ∧
        max ((n₀ ε : ℝ) * Real.sqrt (((6 * k - 8 : ℕ) : ℝ) * ((3 * k - 2 : ℕ) : ℝ)))
          ((12 * k : ℕ) : ℝ) < (Fintype.card V : ℝ) ∧
        ε * (Fintype.card V : ℝ) ^ 2 < (#(blueRichSubhypergraph H).edges : ℝ) := by
  intro ε hε n₀
  obtain ⟨k, hk2, t, hk3, hfree, hcard, hgt⟩ :=
    disjointCompleteThree_literal_counterexample hε n₀
  let φ : Fin t × Fin (k + 1) ≃ ULift.{u} (Fin t × Fin (k + 1)) := Equiv.ulift.symm
  let H' := (disjointCompleteThree t k).mapEquiv φ
  have hfree' : H'.IsBergeFree (bookGraph k) :=
    ((disjointCompleteThree t k).isoMapEquiv φ).isBergeFree_iff.mp hfree
  have hcardV : Fintype.card (ULift.{u} (Fin t × Fin (k + 1))) =
      Fintype.card (Fin t × Fin (k + 1)) := Fintype.card_ulift _
  have hblue' : (blueRichSubhypergraph H').edges = H'.edges := by
    apply Subset.antisymm (blueRichSubhypergraph_edges_subset _)
    intro e' he'
    rw [mem_blueRichSubhypergraph_edges_iff]
    refine ⟨he', ?_⟩
    have heH : e'.map φ.symm.toEmbedding ∈ (disjointCompleteThree t k).edges :=
      mem_mapEquiv_edges_iff.mp he'
    have heB :
        e'.map φ.symm.toEmbedding ∈ (blueRichSubhypergraph (disjointCompleteThree t k)).edges := by
      rwa [blueRichSubhypergraph_disjointCompleteThree_edges t hk3]
    have hblue2 := (mem_blueRichSubhypergraph_edges_iff.mp heB).2
    have hsub : (((e'.map φ.symm.toEmbedding).powersetCard 2).filter
          fun p ↦ 2 ≤ (disjointCompleteThree t k).codegree p).map
          (Finset.mapEmbedding φ.toEmbedding).toEmbedding ⊆
        (e'.powersetCard 2).filter fun p ↦ 2 ≤ H'.codegree p := by
      intro q hq
      rcases mem_map.mp hq with ⟨p, hp, rfl⟩
      rcases mem_filter.mp hp with ⟨hp_pow, hp_cod⟩
      rcases mem_powersetCard.mp hp_pow with ⟨hp_sub, hp_card⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, by simpa using hp_card⟩, ?_⟩
      · intro x hx
        rcases mem_map.mp hx with ⟨y, hy, rfl⟩
        rcases mem_map.mp (hp_sub hy) with ⟨z, hz, hzy⟩
        exact ((congrArg φ hzy).symm.trans (φ.apply_symm_apply z)) ▸ hz
      · simpa [H', codegree_mapEquiv] using hp_cod
    calc 2 ≤ #(((e'.map φ.symm.toEmbedding).powersetCard 2).filter
            fun p ↦ 2 ≤ (disjointCompleteThree t k).codegree p) := hblue2
      _ = #((((e'.map φ.symm.toEmbedding).powersetCard 2).filter
            fun p ↦ 2 ≤ (disjointCompleteThree t k).codegree p).map
            (Finset.mapEmbedding φ.toEmbedding).toEmbedding) := (card_map _).symm
      _ ≤ #((e'.powersetCard 2).filter fun p ↦ 2 ≤ H'.codegree p) := card_le_card hsub
  refine ⟨k, hk2, ULift.{u} (Fin t × Fin (k + 1)), inferInstance, inferInstance, H', hfree',
    by simpa [hcardV] using hcard, ?_⟩
  rw [hblue']
  have hedges' : #H'.edges = #(disjointCompleteThree t k).edges := card_edges_mapEquiv φ _
  rw [hedges', hcardV]
  have hsq : (0 : ℝ) ≤ (Fintype.card (Fin t × Fin (k + 1)) : ℝ) ^ 2 / 8 := by positivity
  linarith

/-- **Disproof of the literal `B_k`-free hypergraph threshold**: for every `ε > 0`
and every function `n₀ : ℝ → ℕ`, there exist `k ≥ 2` and a $B_k$-free `3`-uniform hypergraph `H`
on `V` with `|V| > max (n₀ ε * √((6k - 8)(3k - 2))) (12k)` and
`#H.edges > |V|^2 / 8 + ε * |V|^2`. -/
theorem theorem_four_literal_disproof.{u} :
    ∀ {ε : ℝ}, 0 < ε → ∀ n₀ : ℝ → ℕ,
      ∃ k ≥ 2, ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (H : UniformHypergraph 3 V),
        H.IsBergeFree (bookGraph k) ∧
        max ((n₀ ε : ℝ) * Real.sqrt (((6 * k - 8 : ℕ) : ℝ) * ((3 * k - 2 : ℕ) : ℝ)))
          ((12 * k : ℕ) : ℝ) < (Fintype.card V : ℝ) ∧
        (Fintype.card V : ℝ) ^ 2 / 8 + ε * (Fintype.card V : ℝ) ^ 2 < (#H.edges : ℝ) := by
  intro ε hε n₀
  obtain ⟨k, hk2, t, _, hfree, hcard, hgt⟩ :=
    disjointCompleteThree_literal_counterexample hε n₀
  let φ : Fin t × Fin (k + 1) ≃ ULift.{u} (Fin t × Fin (k + 1)) := Equiv.ulift.symm
  let H' := (disjointCompleteThree t k).mapEquiv φ
  have hfree' : H'.IsBergeFree (bookGraph k) :=
    ((disjointCompleteThree t k).isoMapEquiv φ).isBergeFree_iff.mp hfree
  have hcardV : Fintype.card (ULift.{u} (Fin t × Fin (k + 1))) =
      Fintype.card (Fin t × Fin (k + 1)) := Fintype.card_ulift _
  have hedges' : #H'.edges = #(disjointCompleteThree t k).edges := card_edges_mapEquiv φ _
  exact ⟨k, hk2, ULift.{u} (Fin t × Fin (k + 1)), inferInstance, inferInstance, H', hfree',
    by simpa [hcardV] using hcard, by simpa [hcardV, hedges'] using hgt⟩

end DisjointCompleteThree

/-! ### 4. Doubled-Vertex `⌈n/4⌉ + ⌊n/4⌋` Disproof and Repaired Figure 1 Construction -/

section DoubledBipartiteBook

/-- **Disproof of the `⌈n/4⌉ + ⌊n/4⌋` doubled vertex count**: for every
`n = 4 * m + 1`, `2 * (⌈n/4⌉ + ⌊n/4⌋) > n`, for every `m ≥ 1` the edge formula
`2 * ⌈n/4⌉ * ⌊n/4⌋` strictly exceeds `n^2 / 8`, and at `n = 5` the doubled vertex count is
`6 > 5` while `2 * ⌈5/4⌉ * ⌊5/4⌋ = 4 > 5^2 / 8`. -/
theorem extremal_construction_vertex_count_disproof :
    (∀ m : ℕ, 4 * m + 1 < 2 * (((4 * m + 1) + 3) / 4 + (4 * m + 1) / 4)) ∧
      (∀ m : ℕ, 1 ≤ m →
        (((4 * m + 1 : ℕ) : ℝ) ^ 2 / 8 <
          ((2 * (((4 * m + 1) + 3) / 4) * ((4 * m + 1) / 4) : ℕ) : ℝ))) ∧
      (5 < 2 * ((5 + 3) / 4 + 5 / 4) ∧
        ((5 : ℝ) ^ 2 / 8 < ((2 * ((5 + 3) / 4) * (5 / 4) : ℕ) : ℝ))) := by
  refine ⟨fun m ↦ by omega, fun m hm ↦ ?_, by omega, ?_⟩
  · have hq : ((4 * m + 1) + 3) / 4 = m + 1 := by omega
    have hr : (4 * m + 1) / 4 = m := by omega
    rw [hq, hr]
    have hnat : (4 * m + 1) ^ 2 < 8 * (2 * (m + 1) * m) := by nlinarith
    have hr_cast : (((4 * m + 1) ^ 2 : ℕ) : ℝ) < ((8 * (2 * (m + 1) * m) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hnat
    push_cast at hr_cast ⊢
    linarith
  · have hnat : 2 * ((5 + 3) / 4) * (5 / 4) = 4 := by decide
    rw [hnat]
    norm_num

/-- Every `k`-book `bookGraph k` with `1 ≤ k` contains a triangle `cycleGraph 3`. -/
theorem nonempty_copy_cycleGraph_three_bookGraph {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (SimpleGraph.Copy (cycleGraph 3) (bookGraph k)) := by
  let f : Fin 3 → Fin 2 ⊕ Fin k
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inr ⟨0, hk⟩
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
  have hne : a ≠ b := hab.ne
  fin_cases a <;> fin_cases b
  · exact (hne rfl).elim
  · exact bookGraph_adj_inl.mpr (by decide)
  · exact bookGraph_adj_inl_inr 0 ⟨0, hk⟩
  · exact bookGraph_adj_inl.mpr (by decide)
  · exact (hne rfl).elim
  · exact bookGraph_adj_inl_inr 1 ⟨0, hk⟩
  · exact bookGraph_adj_inr_inl ⟨0, hk⟩ 0
  · exact bookGraph_adj_inr_inl ⟨0, hk⟩ 1
  · exact (hne rfl).elim

/-- The doubled complete bipartite construction `doubledBipartiteThreeFin n a b hab`
(`2 * a + 2 * b ≤ n`) is Berge-$B_k$-free for all `1 ≤ k` because it is Berge-$C_3$-free. -/
theorem isBergeFree_doubledBipartiteThreeFin_bookGraph (n a b : ℕ) (hab : 2 * a + 2 * b ≤ n)
    {k : ℕ} (hk : 1 ≤ k) :
    (doubledBipartiteThreeFin n a b hab).IsBergeFree (bookGraph k) := by
  obtain ⟨c⟩ := nonempty_copy_cycleGraph_three_bookGraph hk
  rw [isBergeFree_bookGraph_iff]
  intro hcontains
  exact (isBergeFree_iff.mp (isBergeFree_doubledBipartiteThreeFin n a b hab))
    (hcontains.of_copy c)

/-- Lower bound `2 * a * b ≤ ex_3(n, B_k)` for all `1 ≤ k` and `2 * a + 2 * b ≤ n`. -/
theorem bergeExtremalNumber_three_bookGraph_ge (n a b : ℕ) (hab : 2 * a + 2 * b ≤ n)
    {k : ℕ} (hk : 1 ≤ k) :
    2 * a * b ≤ bergeExtremalNumber 3 n (bookGraph k) := by
  rw [← card_edges_doubledBipartiteThreeFin n a b hab]
  exact card_edges_le_bergeExtremalNumber
    (isBergeFree_doubledBipartiteThreeFin_bookGraph n a b hab hk)

/-- Repaired quadratic lower bound `n^2 ≤ 8 * ex_3(n, B_k) + 2 * n + 3` for all `n : ℕ` and
`1 ≤ k` (giving `ex_3(n, B_k) ≥ n^2 / 8 - O(n)`). -/
theorem sq_le_eight_mul_bergeExtremalNumber_three_bookGraph (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    n ^ 2 ≤ 8 * bergeExtremalNumber 3 n (bookGraph k) + 2 * n + 3 := by
  let a : ℕ := n / 4
  let b : ℕ := (n - 2 * a) / 2
  have hab : 2 * a + 2 * b ≤ n := by omega
  have hge := bergeExtremalNumber_three_bookGraph_ge n a b hab hk
  have hmod : n = 4 * a + n % 4 := by dsimp only [a]; omega
  have hrem : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hrem with hr | hr | hr | hr
  · have hb : b = a := by dsimp only [b, a]; omega
    nlinarith
  · have hb : b = a := by dsimp only [b, a]; omega
    nlinarith
  · have hb : b = a + 1 := by dsimp only [b, a]; omega
    nlinarith
  · have hb : b = a + 1 := by dsimp only [b, a]; omega
    nlinarith

end DoubledBipartiteBook

end Papers.arxiv_2110_01184
