module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeepamol J Palathingal, Aparna Lakshmanan
   S, Greg Markowsky, "The transformation of edge-regular and pseudo strongly regular graphs
   under graph operations", arXiv:2110.02101 (v1), https://arxiv.org/abs/2110.02101. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PseudoStronglyRegular

/-!
# Complement of Edge-Regular, Pseudo Strongly Regular, and Strongly Regular Graphs

Formalizes Section 3 ("Complement") of Jeepamol J. Palathingal, Aparna Lakshmanan S., and
Greg Markowsky, *The transformation of edge-regular and pseudo strongly regular graphs under
graph operations* (`arXiv:2110.02101`).

## Main declarations

- `Papers.arxiv_2110_02101.compl_isPseudoSRGWith_of_isEdgeRegularWith`,
  `Papers.arxiv_2110_02101.isEdgeRegularWith_of_compl_isPseudoSRGWith`,
  `Papers.arxiv_2110_02101.isEdgeRegularWith_iff_compl_isPseudoSRGWith`,
  `Papers.arxiv_2110_02101.isEdgeRegularWith_iff_compl_isPseudoSRGWith_int`: exact parameter
  duality between edge-regularity of `G` and pseudo strong regularity of `Gᶜ`.
- `Papers.arxiv_2110_02101.compl_isEdgeRegularWith_of_isPseudoSRGWith`,
  `Papers.arxiv_2110_02101.isPseudoSRGWith_of_compl_isEdgeRegularWith`,
  `Papers.arxiv_2110_02101.isPseudoSRGWith_iff_compl_isEdgeRegularWith`,
  `Papers.arxiv_2110_02101.isPseudoSRGWith_iff_compl_isEdgeRegularWith_int`: reverse parameter
  duality between pseudo strong regularity of `G` and edge-regularity of `Gᶜ`.
- `Papers.arxiv_2110_02101.isEdgeRegular_iff_compl_isPseudoStronglyRegular`,
  `Papers.arxiv_2110_02101.isPseudoStronglyRegular_iff_compl_isEdgeRegular`: parameter-free
  complement equivalences.
- `Papers.arxiv_2110_02101.compl_isSRGWith_of_isSRGWith`,
  `Papers.arxiv_2110_02101.compl_isSRGWith_of_isSRGWith'`,
  `Papers.arxiv_2110_02101.compl_isSRGWith_int_of_isSRGWith`,
  `Papers.arxiv_2110_02101.compl_isStronglyRegular_iff`: strongly regular complement corollary.

## Source correspondence

- Section 3: `compl_isPseudoSRGWith_of_isEdgeRegularWith`,
  `isEdgeRegularWith_iff_compl_isPseudoSRGWith`,
  `isEdgeRegularWith_iff_compl_isPseudoSRGWith_int`,
  `isEdgeRegular_iff_compl_isPseudoStronglyRegular`.
- Section 3 Corollary: `compl_isSRGWith_of_isSRGWith`, `compl_isSRGWith_of_isSRGWith'`,
  `compl_isSRGWith_int_of_isSRGWith`, `compl_isStronglyRegular_iff`.

## Formalization Notes

See `README.md#formalization-notes` for source documentation.
-/

@[expose] public section

namespace Papers.arxiv_2110_02101

open SimpleGraph

section Complement

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `G` is `(n, k, l)`-edge-regular, then its complement `Gᶜ` is
`(n, n - k - 1, n + l - 2 * k)`-pseudo strongly regular. -/
theorem compl_isPseudoSRGWith_of_isEdgeRegularWith {n k l : ℕ} (h : G.IsEdgeRegularWith n k l) :
    Gᶜ.IsPseudoSRGWith n (n - k - 1) (n + l - 2 * k) :=
  h.compl_isPseudoSRGWith

/-- Converse direction of the complement duality: if `k < n`, `2 * k ≤ n + l`, and `Gᶜ` is
`(n, n - k - 1, n + l - 2 * k)`-pseudo strongly regular, then `G` is `(n, k, l)`-edge-regular. -/
theorem isEdgeRegularWith_of_compl_isPseudoSRGWith {n k l : ℕ} (hk : k < n) (hle : 2 * k ≤ n + l)
    (hc : Gᶜ.IsPseudoSRGWith n (n - k - 1) (n + l - 2 * k)) :
    G.IsEdgeRegularWith n k l :=
  SimpleGraph.isEdgeRegularWith_iff_compl_isPseudoSRGWith.mpr ⟨hk, hle, hc⟩

/-- A graph `G` is `(n, k, l)`-edge-regular if and only if `k < n`, `2 * k ≤ n + l`, and `Gᶜ` is
`(n, n - k - 1, n + l - 2 * k)`-pseudo strongly regular. -/
theorem isEdgeRegularWith_iff_compl_isPseudoSRGWith {n k l : ℕ} :
    G.IsEdgeRegularWith n k l ↔
      k < n ∧ 2 * k ≤ n + l ∧ Gᶜ.IsPseudoSRGWith n (n - k - 1) (n + l - 2 * k) :=
  SimpleGraph.isEdgeRegularWith_iff_compl_isPseudoSRGWith

/-- Integer-parameter formulation of the complement theorem: `G` is `(n, k, l)`-edge-regular if
and only if `n - k - 1` and `n - 2k + l` are nonnegative integers `k'` and `μ` such that `Gᶜ` is
`(n, k', μ)`-pseudo strongly regular. -/
theorem isEdgeRegularWith_iff_compl_isPseudoSRGWith_int {n k l : ℕ} :
    G.IsEdgeRegularWith n k l ↔
      ∃ k' μ : ℕ, (k' : ℤ) = (n : ℤ) - k - 1 ∧ (μ : ℤ) = (n : ℤ) - 2 * k + l ∧
        Gᶜ.IsPseudoSRGWith n k' μ := by
  refine ⟨fun h ↦ ?_, fun ⟨k', μ, hk', hμ, hc⟩ ↦ ?_⟩
  · have hk : k < n := h.deg_lt_card
    have hle : 2 * k ≤ n + l := h.two_mul_deg_le_add
    exact ⟨n - k - 1, n + l - 2 * k, by omega, by omega, h.compl_isPseudoSRGWith⟩
  · have hk : k < n := by omega
    have hle : 2 * k ≤ n + l := by omega
    have hk'eq : k' = n - k - 1 := by omega
    have hμeq : μ = n + l - 2 * k := by omega
    subst hk'eq hμeq
    exact isEdgeRegularWith_of_compl_isPseudoSRGWith hk hle hc

/-- If `G` is `(n, k, μ)`-pseudo strongly regular, then its complement `Gᶜ` is
`(n, n - k - 1, n + μ - 2 * k - 2)`-edge-regular. -/
theorem compl_isEdgeRegularWith_of_isPseudoSRGWith {n k μ : ℕ} (h : G.IsPseudoSRGWith n k μ) :
    Gᶜ.IsEdgeRegularWith n (n - k - 1) (n + μ - 2 * k - 2) :=
  h.compl_isEdgeRegularWith

/-- Converse direction of pseudo-SRG complement duality: if `k < n`, `k + 1 < n → 2 * k + 2 ≤
n + μ`, and `Gᶜ` is `(n, n - k - 1, n + μ - 2 * k - 2)`-edge-regular, then `G` is
`(n, k, μ)`-pseudo strongly regular. -/
theorem isPseudoSRGWith_of_compl_isEdgeRegularWith {n k μ : ℕ} (hk : k < n)
    (hle : k + 1 < n → 2 * k + 2 ≤ n + μ)
    (hc : Gᶜ.IsEdgeRegularWith n (n - k - 1) (n + μ - 2 * k - 2)) :
    G.IsPseudoSRGWith n k μ :=
  SimpleGraph.isPseudoSRGWith_iff_compl_isEdgeRegularWith.mpr ⟨hk, hle, hc⟩

/-- A graph `G` is `(n, k, μ)`-pseudo strongly regular if and only if `k < n`,
`k + 1 < n → 2 * k + 2 ≤ n + μ`, and `Gᶜ` is
`(n, n - k - 1, n + μ - 2 * k - 2)`-edge-regular. -/
theorem isPseudoSRGWith_iff_compl_isEdgeRegularWith {n k μ : ℕ} :
    G.IsPseudoSRGWith n k μ ↔
      k < n ∧ (k + 1 < n → 2 * k + 2 ≤ n + μ) ∧
        Gᶜ.IsEdgeRegularWith n (n - k - 1) (n + μ - 2 * k - 2) :=
  SimpleGraph.isPseudoSRGWith_iff_compl_isEdgeRegularWith

/-- Integer-parameter formulation of pseudo-SRG complement duality for non-complete graphs `G ≠ ⊤`:
`G` is `(n, k, μ)`-pseudo strongly regular if and only if `n - k - 1` and `n - 2 - 2k + μ` are
nonnegative integers `k'` and `l'` such that `Gᶜ` is `(n, k', l')`-edge-regular. -/
theorem isPseudoSRGWith_iff_compl_isEdgeRegularWith_int (htop : G ≠ ⊤) {n k μ : ℕ} :
    G.IsPseudoSRGWith n k μ ↔
      ∃ k' l' : ℕ, (k' : ℤ) = (n : ℤ) - k - 1 ∧ (l' : ℤ) = (n : ℤ) - 2 - 2 * k + μ ∧
        Gᶜ.IsEdgeRegularWith n k' l' := by
  refine ⟨fun h ↦ ?_, fun ⟨k', l', hk', hl', hc⟩ ↦ ?_⟩
  · have hk1 : k + 1 < n := h.deg_add_one_lt_card_of_ne_top htop
    have hle : 2 * k + 2 ≤ n + μ := h.two_mul_deg_add_two_le_add_of_ne_top htop
    exact ⟨n - k - 1, n + μ - 2 * k - 2, by omega, by omega, h.compl_isEdgeRegularWith⟩
  · have hk1 : k + 1 < n := by
      obtain ⟨v, w, hvw⟩ := ne_top_iff_exists_not_adj.mp htop
      have hpos : 0 < Gᶜ.degree v :=
        (show Gᶜ.Adj v w from ⟨hvw.1, hvw.2⟩).degree_pos_left
      rw [hc.degree_eq v] at hpos
      omega
    have hle : 2 * k + 2 ≤ n + μ := by omega
    have hk'eq : k' = n - k - 1 := by omega
    have hl'eq : l' = n + μ - 2 * k - 2 := by omega
    subst hk'eq hl'eq
    exact (SimpleGraph.isPseudoSRGWith_iff_compl_isEdgeRegularWith_of_ne_top htop).mpr
      ⟨hk1, hle, hc⟩

/-- Parameter-free complement duality: `G` is edge-regular if and only if `Gᶜ` is pseudo strongly
regular. -/
theorem isEdgeRegular_iff_compl_isPseudoStronglyRegular :
    G.IsEdgeRegular ↔ Gᶜ.IsPseudoStronglyRegular :=
  SimpleGraph.isEdgeRegular_iff_compl_isPseudoStronglyRegular

/-- Parameter-free complement duality: `G` is pseudo strongly regular if and only if `Gᶜ` is
edge-regular. -/
theorem isPseudoStronglyRegular_iff_compl_isEdgeRegular :
    G.IsPseudoStronglyRegular ↔ Gᶜ.IsEdgeRegular :=
  SimpleGraph.isPseudoStronglyRegular_iff_compl_isEdgeRegular

/-- Complement corollary for strongly regular graphs: if `G` is strongly regular with parameters
`(n, k, l, μ)`, then `Gᶜ` is strongly regular with parameters
`(n, n - k - 1, n + μ - 2 * k - 2, n + l - 2 * k)`. -/
theorem compl_isSRGWith_of_isSRGWith {n k l μ : ℕ} (h : G.IsSRGWith n k l μ) :
    Gᶜ.IsSRGWith n (n - k - 1) (n + μ - 2 * k - 2) (n + l - 2 * k) := by
  by_cases hne : Nonempty V
  · have hpsrg := h.isEdgeRegularWith_of_nonempty.compl_isPseudoSRGWith
    have hedg := h.isPseudoSRGWith_of_nonempty.compl_isEdgeRegularWith
    exact ⟨h.card, hedg.regular, fun _ _ huv ↦ hedg.card_commonNeighbors_eq huv, hpsrg.2.2.2⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have hn : n = 0 := by rw [← h.card, Fintype.card_eq_zero]
    subst hn
    exact ⟨Fintype.card_eq_zero, IsRegularOfDegree.of_isEmpty,
      fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v⟩

/-- Mathlib form of the strongly regular complement corollary: if `G` is strongly regular with
parameters `(n, k, l, μ)`, then `Gᶜ` is strongly regular with parameters
`(n, n - k - 1, n - (2 * k - μ) - 2, n - (2 * k - l))`. -/
theorem compl_isSRGWith_of_isSRGWith' {n k l μ : ℕ} (h : G.IsSRGWith n k l μ) :
    Gᶜ.IsSRGWith n (n - k - 1) (n - (2 * k - μ) - 2) (n - (2 * k - l)) :=
  h.compl

end Complement

section SRGBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Parameter bounds for any non-empty, non-complete strongly regular graph `G ≠ ⊥` and `G ≠ ⊤`. -/
theorem isSRGWith_param_bounds_of_ne_bot_ne_top {n k l μ : ℕ} (h : G.IsSRGWith n k l μ)
    (hbot : G ≠ ⊥) (htop : G ≠ ⊤) :
    0 < n ∧ 0 < k ∧ k + 1 < n ∧ l < k ∧ μ ≤ k ∧ 2 * k ≤ n + l ∧ 2 * k + 2 ≤ n + μ := by
  classical
  obtain ⟨u, v, huv⟩ : ∃ u v : V, G.Adj u v := by
    by_contra hemp
    push Not at hemp
    exact hbot (by ext x y; exact ⟨fun hxy ↦ hemp x y hxy, fun hxy ↦ hxy.elim⟩)
  have : Nonempty V := ⟨u⟩
  have he := h.isEdgeRegularWith_of_nonempty
  have hp := h.isPseudoSRGWith_of_nonempty
  have hkpos : 0 < k := by
    rw [← he.degree_eq u]
    exact huv.degree_pos_left
  have hl_lt : l < k := by
    rw [← he.card_commonNeighbors_eq huv, ← he.degree_eq u, ← card_neighborSet_eq_degree]
    have hss : G.commonNeighbors u v ⊂ G.neighborSet u := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨G.commonNeighbors_subset_neighborSet_left u v, ?_⟩
      intro heq
      have hmem : v ∈ G.commonNeighbors u v := by
        rw [heq]
        exact huv
      exact G.notMem_commonNeighbors_right u v hmem
    exact Set.card_lt_card hss
  exact ⟨he.pos, hkpos, hp.deg_add_one_lt_card_of_ne_top htop, hl_lt,
    hp.le_deg_of_ne_top htop, he.two_mul_deg_le_add, hp.two_mul_deg_add_two_le_add_of_ne_top htop⟩

end SRGBounds

section SRGComplementInt

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Integer-parameter form of the strongly regular complement corollary for `G ≠ ⊥` and
`G ≠ ⊤`. -/
theorem compl_isSRGWith_int_of_isSRGWith {n k l μ : ℕ} (h : G.IsSRGWith n k l μ)
    (hbot : G ≠ ⊥) (htop : G ≠ ⊤) :
    ∃ k' l' μ' : ℕ, (k' : ℤ) = (n : ℤ) - k - 1 ∧ (l' : ℤ) = (n : ℤ) - 2 - 2 * k + μ ∧
      (μ' : ℤ) = (n : ℤ) - 2 * k + l ∧ Gᶜ.IsSRGWith n k' l' μ' := by
  have ⟨_, _, hk1, _, _, hle1, hle2⟩ := isSRGWith_param_bounds_of_ne_bot_ne_top h hbot htop
  exact ⟨n - k - 1, n + μ - 2 * k - 2, n + l - 2 * k, by omega, by omega, by omega,
    compl_isSRGWith_of_isSRGWith h⟩

private lemma isSRGWith_congr_graph {W : Type*} [Fintype W] {G₁ G₂ : SimpleGraph W}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) {n k l μ : ℕ} :
    G₁.IsSRGWith n k l μ ↔ G₂.IsSRGWith n k l μ := by
  subst h
  cases Subsingleton.elim d₁ d₂
  rfl

/-- A finite simple graph `G` is strongly regular if and only if its complement `Gᶜ` is strongly
regular. -/
theorem compl_isStronglyRegular_iff : G.IsStronglyRegular ↔ Gᶜ.IsStronglyRegular := by
  refine ⟨fun ⟨n, k, l, μ, h⟩ ↦ (compl_isSRGWith_of_isSRGWith h).isStronglyRegular, ?_⟩
  rintro ⟨n, k, l, μ, h⟩
  have hc := (isSRGWith_congr_graph (compl_compl G)).mp (compl_isSRGWith_of_isSRGWith h)
  exact hc.isStronglyRegular

end SRGComplementInt

end Papers.arxiv_2110_02101

end
