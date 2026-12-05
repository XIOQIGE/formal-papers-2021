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

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.Hypergraph.Berge
public import PaperLib.Combinatorics.Hypergraph.BergeTriangle
public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Definitions, Shadow Colorings, and Section 1 Results for `arxiv-2110.01184`

Core definitions, API lemmas, and Section 1 literature / conjecture statements for Ghosh, Győri,
Nagy-György, Paulos, Xiao, and Zamora, *Book free 3-uniform hypergraphs* (`arXiv:2110.01184v2`):

1. **Family Berge-freeness and extremal numbers**: `IsBergeFamilyFree`,
   `bergeFamilyExtremalNumber`, and singleton reduction to `TauCeti.UniformHypergraph.IsBergeFree`
   and `TauCeti.UniformHypergraph.bergeExtremalNumber`.
2. **Hypergraph `k`-book (`SimpleGraph.bookGraph k`)**: explicit combinatorial characterization
   `containsBerge_bookGraph_iff` and `isBergeFree_bookGraph_iff`.
3. **2-shadow red/blue decomposition**: `shadowGraph`, `redShadowGraph` ($G_1$),
   `blueShadowGraph`, `redRichSubhypergraph` ($H_1$), `blueRichSubhypergraph` ($H_2$), and exact
   edge partition `card_edges_redRich_add_blueRich`.
4. **Section 1 Theorems and Conjecture 1**: `edwards_khadziivanov_nikiforov` (Theorem 1),
   `gyori_berge_triangle_bound` (Theorem 2), and `BergeBookConjecture` (Conjecture 1).

## Source correspondence

- `main.tex` (`arXiv:2110.01184v2`):
  - `main.tex:87`: `containsBerge_bookGraph_iff`, `isBergeFree_bookGraph_iff`.
  - `main.tex:96-98` (Theorem 1): `edwards_khadziivanov_nikiforov`,
    `edwards_khadziivanov_nikiforov_edge`.
  - `main.tex:102`: `IsBergeFamilyFree`, `bergeFamilyExtremalNumber`.
  - `main.tex:106-108` (Theorem 2): `gyori_berge_triangle_bound`, `gyori_berge_triangle_extremal`.
  - `main.tex:165-167`: `shadowGraph`, `redShadowGraph`, `blueShadowGraph`, `redRichSubhypergraph`,
    `blueRichSubhypergraph`, `card_edges_redRich_add_blueRich`.
  - `main.tex:241-243` (Conjecture 1): `BergeBookConjecture`.
-/

public section

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2110_01184

section FamilyBerge

universe u

variable {r : ℕ} {V : Type*}

/-- A uniform hypergraph `H` is Berge-`ℱ`-free if it contains no Berge copy of any graph in `ℱ`. -/
def IsBergeFamilyFree (H : UniformHypergraph r V) (ℱ : Set (Σ W : Type u, SimpleGraph W)) : Prop :=
  ∀ F ∈ ℱ, H.IsBergeFree F.2

/-- Definitional unfolding of `IsBergeFamilyFree`. -/
lemma isBergeFamilyFree_def (H : UniformHypergraph r V)
    (ℱ : Set (Σ W : Type u, SimpleGraph W)) :
    IsBergeFamilyFree H ℱ = ∀ F ∈ ℱ, H.IsBergeFree F.2 := by rfl

/-- Membership characterization of `IsBergeFamilyFree`. -/
@[simp]
theorem isBergeFamilyFree_iff {H : UniformHypergraph r V}
    {ℱ : Set (Σ W : Type u, SimpleGraph W)} :
    IsBergeFamilyFree H ℱ ↔ ∀ F ∈ ℱ, H.IsBergeFree F.2 := by rfl

/-- Family Berge-freeness on a singleton family `{⟨W, F⟩}` agrees with `H.IsBergeFree F`. -/
theorem isBergeFamilyFree_singleton_iff {H : UniformHypergraph r V}
    {W : Type u} (F : SimpleGraph W) :
    IsBergeFamilyFree H ({⟨W, F⟩} : Set (Σ W : Type u, SimpleGraph W)) ↔ H.IsBergeFree F := by
  simp [IsBergeFamilyFree]

/-- The family Berge extremal number $\mathrm{ex}_r(n, \mathcal{F})$ on `n` vertices. -/
noncomputable def bergeFamilyExtremalNumber (r n : ℕ)
    (ℱ : Set (Σ W : Type u, SimpleGraph W)) : ℕ :=
  sSup {m : ℕ | ∃ H : UniformHypergraph r (Fin n), IsBergeFamilyFree H ℱ ∧ #H.edges = m}

/-- Definitional unfolding of `bergeFamilyExtremalNumber`. -/
lemma bergeFamilyExtremalNumber_def (r n : ℕ) (ℱ : Set (Σ W : Type u, SimpleGraph W)) :
    bergeFamilyExtremalNumber r n ℱ =
      sSup {m : ℕ | ∃ H : UniformHypergraph r (Fin n), IsBergeFamilyFree H ℱ ∧ #H.edges = m} := by
  rfl

/-- Any Berge-`ℱ`-free `r`-uniform hypergraph on `Fin n` has at most
`bergeFamilyExtremalNumber r n ℱ` hyperedges. -/
theorem card_edges_le_bergeFamilyExtremalNumber {n : ℕ} {H : UniformHypergraph r (Fin n)}
    {ℱ : Set (Σ W : Type u, SimpleGraph W)} (hfree : IsBergeFamilyFree H ℱ) :
    #H.edges ≤ bergeFamilyExtremalNumber r n ℱ := by
  rw [bergeFamilyExtremalNumber_def]
  exact le_csSup ⟨n.choose r, by rintro _ ⟨G, _, rfl⟩; simpa using G.card_edges_le⟩
    ⟨H, hfree, rfl⟩

/-- On a singleton family `{⟨W, F⟩}`, `bergeFamilyExtremalNumber` equals `bergeExtremalNumber`. -/
@[simp]
theorem bergeFamilyExtremalNumber_singleton_eq (r n : ℕ) {W : Type u} (F : SimpleGraph W) :
    bergeFamilyExtremalNumber r n ({⟨W, F⟩} : Set (Σ W : Type u, SimpleGraph W)) =
      bergeExtremalNumber r n F := by
  rw [bergeFamilyExtremalNumber_def, bergeExtremalNumber_def]
  congr 1
  ext m
  simp

end FamilyBerge

section BookCharacterization

private lemma bookGraph_edgeSet_cases {k : ℕ} (s : (bookGraph k).edgeSet) :
    s.1 = s(Sum.inl 0, Sum.inl 1) ∨
    (∃ j : Fin k, s.1 = s(Sum.inl 0, Sum.inr j)) ∨
    (∃ j : Fin k, s.1 = s(Sum.inl 1, Sum.inr j)) := by
  rcases s with ⟨s, hs⟩
  induction s using Sym2.inductionOn with
  | _ x y =>
    have hadj := (bookGraph k).mem_edgeSet.mp hs
    rcases x with u | i <;> rcases y with v | j
    · have huv : u ≠ v := bookGraph_adj_inl.mp hadj
      fin_cases u <;> fin_cases v
      · exact (huv rfl).elim
      · exact Or.inl rfl
      · exact Or.inl Sym2.eq_swap
      · exact (huv rfl).elim
    · fin_cases u
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
      · exact Or.inr (Or.inr ⟨j, rfl⟩)
    · fin_cases v
      · exact Or.inr (Or.inl ⟨i, Sym2.eq_swap⟩)
      · exact Or.inr (Or.inr ⟨i, Sym2.eq_swap⟩)
    · exact False.elim (bookGraph_adj_inr.mp hadj)

/-- Combinatorial characterization of containing a Berge `k`-book (`bookGraph k`) in `H`:
a base pair `u ≠ v` in a spine hyperedge `e₀` together with `k` distinct page vertices `xs`
outside `{u, v}` and `2 * k` pairwise distinct page hyperedges `e₁ x, e₂ x` (`x ∈ xs`) distinct
from `e₀`. -/
theorem containsBerge_bookGraph_iff {r k : ℕ} {V : Type*} {H : UniformHypergraph r V} :
    H.ContainsBerge (bookGraph k) ↔
      ∃ u v : V, u ≠ v ∧
        ∃ e₀ ∈ H.edges, u ∈ e₀ ∧ v ∈ e₀ ∧
        ∃ xs : Finset V, #xs = k ∧ u ∉ xs ∧ v ∉ xs ∧
        ∃ e₁ e₂ : V → Finset V,
          (∀ x ∈ xs, e₁ x ∈ H.edges ∧ u ∈ e₁ x ∧ x ∈ e₁ x) ∧
          (∀ x ∈ xs, e₂ x ∈ H.edges ∧ v ∈ e₂ x ∧ x ∈ e₂ x) ∧
          (∀ x ∈ xs, e₁ x ≠ e₀ ∧ e₂ x ≠ e₀) ∧
          (∀ x ∈ xs, ∀ y ∈ xs, e₁ x ≠ e₂ y) ∧
          (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → e₁ x ≠ e₁ y ∧ e₂ x ≠ e₂ y) := by
  classical
  rw [containsBerge_iff]
  constructor
  · rintro ⟨cp⟩
    let u : V := cp.toVert (Sum.inl 0)
    let v : V := cp.toVert (Sum.inl 1)
    have huv : u ≠ v := fun h ↦ absurd (cp.toVert.injective h) (by simp)
    let s₀ : (bookGraph k).edgeSet :=
      ⟨s(Sum.inl 0, Sum.inl 1), (bookGraph k).mem_edgeSet.mpr (by simp)⟩
    let e₀ : Finset V := (cp.toEdge s₀).1
    have he₀ : e₀ ∈ H.edges := (cp.toEdge s₀).2
    have hu₀ : u ∈ e₀ := cp.mem_toEdge s₀ (Sym2.mem_mk_left _ _)
    have hv₀ : v ∈ e₀ := cp.mem_toEdge s₀ (Sym2.mem_mk_right _ _)
    let xs : Finset V := univ.image fun j : Fin k ↦ cp.toVert (Sum.inr j)
    have hxs_inj : Function.Injective (fun j : Fin k ↦ cp.toVert (Sum.inr j)) :=
      fun _ _ h ↦ Sum.inr.inj (cp.toVert.injective h)
    have hxs_card : #xs = k := by
      rw [card_image_of_injective _ hxs_inj, card_univ, Fintype.card_fin]
    have hu_xs : u ∉ xs := by
      simp only [xs, mem_image, mem_univ, true_and]
      rintro ⟨j, hj⟩
      exact absurd (cp.toVert.injective hj) (by simp)
    have hv_xs : v ∉ xs := by
      simp only [xs, mem_image, mem_univ, true_and]
      rintro ⟨j, hj⟩
      exact absurd (cp.toVert.injective hj) (by simp)
    let e₁ : V → Finset V := fun x ↦
      if hx : ∃ j : Fin k, cp.toVert (Sum.inr j) = x then
        (cp.toEdge ⟨s(Sum.inl 0, Sum.inr hx.choose),
          (bookGraph k).mem_edgeSet.mpr (bookGraph_adj_inl_inr 0 hx.choose)⟩).1
      else ∅
    let e₂ : V → Finset V := fun x ↦
      if hx : ∃ j : Fin k, cp.toVert (Sum.inr j) = x then
        (cp.toEdge ⟨s(Sum.inl 1, Sum.inr hx.choose),
          (bookGraph k).mem_edgeSet.mpr (bookGraph_adj_inl_inr 1 hx.choose)⟩).1
      else ∅
    have hex_j : ∀ {x : V}, x ∈ xs → ∃ j : Fin k, cp.toVert (Sum.inr j) = x := by
      intro x hx
      simpa [xs] using hx
    refine ⟨u, v, huv, e₀, he₀, hu₀, hv₀, xs, hxs_card, hu_xs, hv_xs, e₁, e₂,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hj := hex_j hx
      simp only [e₁, hj, ↓reduceDIte]
      refine ⟨(cp.toEdge _).2, cp.mem_toEdge _ (Sym2.mem_mk_left _ _), ?_⟩
      have hmem := cp.mem_toEdge
        ⟨s(Sum.inl 0, Sum.inr hj.choose),
          (bookGraph k).mem_edgeSet.mpr (bookGraph_adj_inl_inr 0 hj.choose)⟩
        (Sym2.mem_mk_right _ _)
      rwa [hj.choose_spec] at hmem
    · intro x hx
      have hj := hex_j hx
      simp only [e₂, hj, ↓reduceDIte]
      refine ⟨(cp.toEdge _).2, cp.mem_toEdge _ (Sym2.mem_mk_left _ _), ?_⟩
      have hmem := cp.mem_toEdge
        ⟨s(Sum.inl 1, Sum.inr hj.choose),
          (bookGraph k).mem_edgeSet.mpr (bookGraph_adj_inl_inr 1 hj.choose)⟩
        (Sym2.mem_mk_right _ _)
      rwa [hj.choose_spec] at hmem
    · intro x hx
      have hj := hex_j hx
      simp only [e₁, e₂, hj, ↓reduceDIte]
      constructor <;> intro h
      · have hEq := congrArg Subtype.val (cp.toEdge.injective (Subtype.ext h))
        simp [s₀] at hEq
      · have hEq := congrArg Subtype.val (cp.toEdge.injective (Subtype.ext h))
        simp [s₀] at hEq
    · intro x hx y hy h
      have hjx := hex_j hx
      have hjy := hex_j hy
      simp only [e₁, e₂, hjx, hjy, ↓reduceDIte] at h
      have hEq := congrArg Subtype.val (cp.toEdge.injective (Subtype.ext h))
      simp at hEq
    · intro x hx y hy hxy
      have hjx := hex_j hx
      have hjy := hex_j hy
      have hjne : hjx.choose ≠ hjy.choose := fun h ↦
        hxy (hjx.choose_spec.symm.trans (by rw [h, hjy.choose_spec]))
      simp only [e₁, e₂, hjx, hjy, ↓reduceDIte]
      constructor <;> intro h
      · have hEq := congrArg Subtype.val (cp.toEdge.injective (Subtype.ext h))
        simp only [Sym2.eq_iff, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at hEq
        exact hjne hEq.2
      · have hEq := congrArg Subtype.val (cp.toEdge.injective (Subtype.ext h))
        simp only [Sym2.eq_iff, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at hEq
        exact hjne hEq.2
  · rintro ⟨u, v, huv, e₀, he₀, hu₀, hv₀, xs, hxs_card, hu_xs, hv_xs, e₁, e₂,
        he₁, he₂, hne₀, hne₁₂, hinj⟩
    let φ : Fin k ≃ {x : V // x ∈ xs} :=
      (Fintype.equivFinOfCardEq (by simp [hxs_card])).symm
    let toVertFun : Fin 2 ⊕ Fin k → V
      | .inl 0 => u
      | .inl 1 => v
      | .inr j => (φ j).1
    have htoVertInj : Function.Injective toVertFun := by
      rintro (a | j₁) (b | j₂) hEq
      · fin_cases a <;> fin_cases b <;> dsimp [toVertFun] at hEq
        · rfl
        · exact (huv hEq).elim
        · exact (huv hEq.symm).elim
        · rfl
      · fin_cases a <;> dsimp [toVertFun] at hEq
        · exact (hu_xs (hEq ▸ (φ j₂).2)).elim
        · exact (hv_xs (hEq ▸ (φ j₂).2)).elim
      · fin_cases b <;> dsimp [toVertFun] at hEq
        · exact (hu_xs (hEq.symm ▸ (φ j₁).2)).elim
        · exact (hv_xs (hEq.symm ▸ (φ j₁).2)).elim
      · exact congrArg Sum.inr (φ.injective (Subtype.ext hEq))
    let toEdgeRaw (s : Sym2 (Fin 2 ⊕ Fin k)) : Finset V :=
      if s = s(Sum.inl 0, Sum.inl 1) then e₀
      else if h : ∃ j : Fin k, s = s(Sum.inl 0, Sum.inr j) then e₁ (φ h.choose).1
      else if h : ∃ j : Fin k, s = s(Sum.inl 1, Sum.inr j) then e₂ (φ h.choose).1
      else e₀
    have htoEdgeMem : ∀ s : (bookGraph k).edgeSet, toEdgeRaw s.1 ∈ H.edges := by
      intro s
      rcases bookGraph_edgeSet_cases s with h | ⟨j, h⟩ | ⟨j, h⟩
      · simp [toEdgeRaw, h, he₀]
      · have hne0 : s.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [h]; simp
        have hex : ∃ j' : Fin k, s.1 = s(Sum.inl 0, Sum.inr j') := ⟨j, h⟩
        simp only [toEdgeRaw, hne0, ↓reduceIte, hex, ↓reduceDIte]
        exact (he₁ _ (φ hex.choose).2).1
      · have hne0 : s.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [h]; simp
        have hno1 : ¬ ∃ j' : Fin k, s.1 = s(Sum.inl 0, Sum.inr j') := by
          rintro ⟨j', hj'⟩; rw [h] at hj'; simp at hj'
        have hex : ∃ j' : Fin k, s.1 = s(Sum.inl 1, Sum.inr j') := ⟨j, h⟩
        simp only [toEdgeRaw, hne0, ↓reduceIte, hno1, ↓reduceDIte, hex]
        exact (he₂ _ (φ hex.choose).2).1
    let toEdgeFun (s : (bookGraph k).edgeSet) : H.edges := ⟨toEdgeRaw s.1, htoEdgeMem s⟩
    have htoEdgeInj : Function.Injective toEdgeFun := by
      intro s t hst
      have hv : toEdgeRaw s.1 = toEdgeRaw t.1 := congrArg Subtype.val hst
      rcases bookGraph_edgeSet_cases s with hs | ⟨j₁, hs⟩ | ⟨j₁, hs⟩ <;>
        rcases bookGraph_edgeSet_cases t with ht | ⟨j₂, ht⟩ | ⟨j₂, ht⟩
      · exact Subtype.ext (hs.trans ht.symm)
      · have hne0 : t.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [ht]; simp
        have hex : ∃ j' : Fin k, t.1 = s(Sum.inl 0, Sum.inr j') := ⟨j₂, ht⟩
        simp only [toEdgeRaw, hs, ↓reduceIte, hne0, hex, ↓reduceDIte] at hv
        exact ((hne₀ _ (φ hex.choose).2).1 hv.symm).elim
      · have hne0 : t.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [ht]; simp
        have hno1 : ¬ ∃ j' : Fin k, t.1 = s(Sum.inl 0, Sum.inr j') := by
          rintro ⟨j', hj'⟩; rw [ht] at hj'; simp at hj'
        have hex : ∃ j' : Fin k, t.1 = s(Sum.inl 1, Sum.inr j') := ⟨j₂, ht⟩
        simp only [toEdgeRaw, hs, ↓reduceIte, hne0, hno1, hex, ↓reduceDIte] at hv
        exact ((hne₀ _ (φ hex.choose).2).2 hv.symm).elim
      · have hne0 : s.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [hs]; simp
        have hex : ∃ j' : Fin k, s.1 = s(Sum.inl 0, Sum.inr j') := ⟨j₁, hs⟩
        simp only [toEdgeRaw, ht, ↓reduceIte, hne0, hex, ↓reduceDIte] at hv
        exact ((hne₀ _ (φ hex.choose).2).1 hv).elim
      · have hsne : s.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [hs]; simp
        have htne : t.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [ht]; simp
        have hexs : ∃ j' : Fin k, s.1 = s(Sum.inl 0, Sum.inr j') := ⟨j₁, hs⟩
        have hext : ∃ j' : Fin k, t.1 = s(Sum.inl 0, Sum.inr j') := ⟨j₂, ht⟩
        simp only [toEdgeRaw, hsne, htne, ↓reduceIte, hexs, hext, ↓reduceDIte] at hv
        have hjEq : hexs.choose = hext.choose := by
          by_contra hjne
          have hxy : (φ hexs.choose).1 ≠ (φ hext.choose).1 := fun h ↦
            hjne (φ.injective (Subtype.ext h))
          exact (hinj _ (φ hexs.choose).2 _ (φ hext.choose).2 hxy).1 hv
        exact Subtype.ext (hexs.choose_spec.trans (by rw [hjEq, ← hext.choose_spec]))
      · have hsne : s.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [hs]; simp
        have htne : t.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [ht]; simp
        have hexs : ∃ j' : Fin k, s.1 = s(Sum.inl 0, Sum.inr j') := ⟨j₁, hs⟩
        have hnot : ¬ ∃ j' : Fin k, t.1 = s(Sum.inl 0, Sum.inr j') := by
          rintro ⟨j', hj'⟩; rw [ht] at hj'; simp at hj'
        have hext : ∃ j' : Fin k, t.1 = s(Sum.inl 1, Sum.inr j') := ⟨j₂, ht⟩
        simp only [toEdgeRaw, hsne, htne, ↓reduceIte, hexs, hnot, hext, ↓reduceDIte] at hv
        exact (hne₁₂ _ (φ hexs.choose).2 _ (φ hext.choose).2 hv).elim
      · have hne0 : s.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [hs]; simp
        have hno1 : ¬ ∃ j' : Fin k, s.1 = s(Sum.inl 0, Sum.inr j') := by
          rintro ⟨j', hj'⟩; rw [hs] at hj'; simp at hj'
        have hex : ∃ j' : Fin k, s.1 = s(Sum.inl 1, Sum.inr j') := ⟨j₁, hs⟩
        simp only [toEdgeRaw, ht, ↓reduceIte, hne0, hno1, hex, ↓reduceDIte] at hv
        exact ((hne₀ _ (φ hex.choose).2).2 hv).elim
      · have hsne : s.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [hs]; simp
        have htne : t.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [ht]; simp
        have hnos : ¬ ∃ j' : Fin k, s.1 = s(Sum.inl 0, Sum.inr j') := by
          rintro ⟨j', hj'⟩; rw [hs] at hj'; simp at hj'
        have hexs : ∃ j' : Fin k, s.1 = s(Sum.inl 1, Sum.inr j') := ⟨j₁, hs⟩
        have hext : ∃ j' : Fin k, t.1 = s(Sum.inl 0, Sum.inr j') := ⟨j₂, ht⟩
        simp only [toEdgeRaw, hsne, htne, ↓reduceIte, hnos, hexs, hext, ↓reduceDIte] at hv
        exact (hne₁₂ _ (φ hext.choose).2 _ (φ hexs.choose).2 hv.symm).elim
      · have hsne : s.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [hs]; simp
        have htne : t.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [ht]; simp
        have hnos : ¬ ∃ j' : Fin k, s.1 = s(Sum.inl 0, Sum.inr j') := by
          rintro ⟨j', hj'⟩; rw [hs] at hj'; simp at hj'
        have hnot : ¬ ∃ j' : Fin k, t.1 = s(Sum.inl 0, Sum.inr j') := by
          rintro ⟨j', hj'⟩; rw [ht] at hj'; simp at hj'
        have hexs : ∃ j' : Fin k, s.1 = s(Sum.inl 1, Sum.inr j') := ⟨j₁, hs⟩
        have hext : ∃ j' : Fin k, t.1 = s(Sum.inl 1, Sum.inr j') := ⟨j₂, ht⟩
        simp only [toEdgeRaw, hsne, htne, ↓reduceIte, hnos, hnot, hexs, hext, ↓reduceDIte] at hv
        have hjEq : hexs.choose = hext.choose := by
          by_contra hjne
          have hxy : (φ hexs.choose).1 ≠ (φ hext.choose).1 := fun h ↦
            hjne (φ.injective (Subtype.ext h))
          exact (hinj _ (φ hexs.choose).2 _ (φ hext.choose).2 hxy).2 hv
        exact Subtype.ext (hexs.choose_spec.trans (by rw [hjEq, ← hext.choose_spec]))
    refine ⟨{
      toVert := ⟨toVertFun, htoVertInj⟩
      toEdge := ⟨toEdgeFun, htoEdgeInj⟩
      mem_toEdge := fun s {w} hw ↦ ?_ }⟩
    dsimp only [Function.Embedding.coeFn_mk]
    rcases bookGraph_edgeSet_cases s with hs | ⟨j, hs⟩ | ⟨j, hs⟩
    · have hval : (toEdgeFun s).1 = e₀ := by simp [toEdgeFun, toEdgeRaw, hs]
      rw [hval]
      have hw' : w = Sum.inl 0 ∨ w = Sum.inl 1 := by simpa [hs] using hw
      rcases hw' with rfl | rfl
      · exact hu₀
      · exact hv₀
    · have hsne : s.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [hs]; simp
      have hex : ∃ j' : Fin k, s.1 = s(Sum.inl 0, Sum.inr j') := ⟨j, hs⟩
      have hval : (toEdgeFun s).1 = e₁ (φ hex.choose).1 := by
        simp [toEdgeFun, toEdgeRaw, hsne, hex]
      rw [hval]
      have hw' : w = Sum.inl 0 ∨ w = Sum.inr j := by simpa [hs] using hw
      rcases hw' with rfl | rfl
      · exact (he₁ _ (φ hex.choose).2).2.1
      · have hjEq : hex.choose = j := by
          have hEq := hex.choose_spec.symm.trans hs
          simpa [Sym2.eq_iff] using hEq
        rw [← hjEq]
        exact (he₁ _ (φ hex.choose).2).2.2
    · have hsne : s.1 ≠ s(Sum.inl 0, Sum.inl 1) := by rw [hs]; simp
      have hno : ¬ ∃ j' : Fin k, s.1 = s(Sum.inl 0, Sum.inr j') := by
        rintro ⟨j', hj'⟩; rw [hs] at hj'; simp at hj'
      have hex : ∃ j' : Fin k, s.1 = s(Sum.inl 1, Sum.inr j') := ⟨j, hs⟩
      have hval : (toEdgeFun s).1 = e₂ (φ hex.choose).1 := by
        simp [toEdgeFun, toEdgeRaw, hsne, hno, hex]
      rw [hval]
      have hw' : w = Sum.inl 1 ∨ w = Sum.inr j := by simpa [hs] using hw
      rcases hw' with rfl | rfl
      · exact (he₂ _ (φ hex.choose).2).2.1
      · have hjEq : hex.choose = j := by
          have hEq := hex.choose_spec.symm.trans hs
          simpa [Sym2.eq_iff] using hEq
        rw [← hjEq]
        exact (he₂ _ (φ hex.choose).2).2.2

/-- Characterization of Berge-$B_k$-freeness. -/
theorem isBergeFree_bookGraph_iff {r k : ℕ} {V : Type*} {H : UniformHypergraph r V} :
    H.IsBergeFree (bookGraph k) ↔ ¬ H.ContainsBerge (bookGraph k) :=
  UniformHypergraph.isBergeFree_iff

end BookCharacterization

section ShadowDecomposition

variable {V : Type*}

/-- The `2`-shadow graph $G$ of a `3`-uniform hypergraph `H` (`H.primalGraph`). -/
def shadowGraph (H : UniformHypergraph 3 V) : SimpleGraph V := H.primalGraph

/-- Definitional unfolding of `shadowGraph`. -/
lemma shadowGraph_def (H : UniformHypergraph 3 V) : shadowGraph H = H.primalGraph := by rfl

/-- Two vertices are adjacent in `shadowGraph H` iff `u ≠ v` and `{u, v} ⊆ e` for some
`e ∈ H.edges`. -/
@[simp]
theorem shadowGraph_adj {H : UniformHypergraph 3 V} {u v : V} :
    (shadowGraph H).Adj u v ↔ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e :=
  primalGraph_adj

variable [DecidableEq V]

/-- The red `2`-shadow graph $G_1$ of `H`: pairs `u ≠ v` contained in exactly one hyperedge of
`H` (`H.codegree {u, v} = 1`). -/
def redShadowGraph (H : UniformHypergraph 3 V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ H.codegree {u, v} = 1
  symm := ⟨fun _ _ ⟨hne, hc⟩ ↦ ⟨hne.symm, by rwa [pair_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `redShadowGraph`. -/
lemma redShadowGraph_def (H : UniformHypergraph 3 V) :
    (redShadowGraph H).Adj = fun u v ↦ u ≠ v ∧ H.codegree {u, v} = 1 := by rfl

/-- Adjacency characterization of `redShadowGraph H`. -/
@[simp]
theorem redShadowGraph_adj {H : UniformHypergraph 3 V} {u v : V} :
    (redShadowGraph H).Adj u v ↔ u ≠ v ∧ H.codegree {u, v} = 1 := by rfl

/-- Decidability of adjacency in `redShadowGraph H`. -/
instance instDecidableRelRedShadowGraphAdj (H : UniformHypergraph 3 V) :
    DecidableRel (redShadowGraph H).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ H.codegree {u, v} = 1) redShadowGraph_adj.symm

/-- The blue `2`-shadow graph of `H`: pairs `u ≠ v` contained in at least two hyperedges of `H`
(`2 ≤ H.codegree {u, v}`). -/
def blueShadowGraph (H : UniformHypergraph 3 V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ 2 ≤ H.codegree {u, v}
  symm := ⟨fun _ _ ⟨hne, hc⟩ ↦ ⟨hne.symm, by rwa [pair_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `blueShadowGraph`. -/
lemma blueShadowGraph_def (H : UniformHypergraph 3 V) :
    (blueShadowGraph H).Adj = fun u v ↦ u ≠ v ∧ 2 ≤ H.codegree {u, v} := by rfl

/-- Adjacency characterization of `blueShadowGraph H`. -/
@[simp]
theorem blueShadowGraph_adj {H : UniformHypergraph 3 V} {u v : V} :
    (blueShadowGraph H).Adj u v ↔ u ≠ v ∧ 2 ≤ H.codegree {u, v} := by rfl

/-- Decidability of adjacency in `blueShadowGraph H`. -/
instance instDecidableRelBlueShadowGraphAdj (H : UniformHypergraph 3 V) :
    DecidableRel (blueShadowGraph H).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ 2 ≤ H.codegree {u, v}) blueShadowGraph_adj.symm

/-- The red-rich subhypergraph $H_1$: hyperedges of `H` containing at least two red `2`-subsets. -/
def redRichSubhypergraph (H : UniformHypergraph 3 V) : UniformHypergraph 3 V where
  edges := H.edges.filter fun e ↦ 2 ≤ #((e.powersetCard 2).filter fun p ↦ H.codegree p = 1)
  edge_card e he := H.edge_card e (mem_filter.mp he).1

/-- Definitional unfolding of `redRichSubhypergraph`. -/
lemma redRichSubhypergraph_def (H : UniformHypergraph 3 V) :
    (redRichSubhypergraph H).edges =
      H.edges.filter fun e ↦ 2 ≤ #((e.powersetCard 2).filter fun p ↦ H.codegree p = 1) := by rfl

/-- Membership characterization of `(redRichSubhypergraph H).edges`. -/
@[simp]
theorem mem_redRichSubhypergraph_edges_iff {H : UniformHypergraph 3 V} {e : Finset V} :
    e ∈ (redRichSubhypergraph H).edges ↔
      e ∈ H.edges ∧ 2 ≤ #((e.powersetCard 2).filter fun p ↦ H.codegree p = 1) := by
  rw [redRichSubhypergraph_def, mem_filter]

/-- The blue-rich subhypergraph $H_2$: hyperedges of `H` containing at least two blue
`2`-subsets. -/
def blueRichSubhypergraph (H : UniformHypergraph 3 V) : UniformHypergraph 3 V where
  edges := H.edges.filter fun e ↦ 2 ≤ #((e.powersetCard 2).filter fun p ↦ 2 ≤ H.codegree p)
  edge_card e he := H.edge_card e (mem_filter.mp he).1

/-- Definitional unfolding of `blueRichSubhypergraph`. -/
lemma blueRichSubhypergraph_def (H : UniformHypergraph 3 V) :
    (blueRichSubhypergraph H).edges =
      H.edges.filter fun e ↦ 2 ≤ #((e.powersetCard 2).filter fun p ↦ 2 ≤ H.codegree p) := by
  rfl

/-- Membership characterization of `(blueRichSubhypergraph H).edges`. -/
@[simp]
theorem mem_blueRichSubhypergraph_edges_iff {H : UniformHypergraph 3 V} {e : Finset V} :
    e ∈ (blueRichSubhypergraph H).edges ↔
      e ∈ H.edges ∧ 2 ≤ #((e.powersetCard 2).filter fun p ↦ 2 ≤ H.codegree p) := by
  rw [blueRichSubhypergraph_def, mem_filter]

/-- Every hyperedge of `redRichSubhypergraph H` is a hyperedge of `H`. -/
theorem redRichSubhypergraph_edges_subset (H : UniformHypergraph 3 V) :
    (redRichSubhypergraph H).edges ⊆ H.edges := fun _ he ↦
  (mem_redRichSubhypergraph_edges_iff.mp he).1

/-- Every hyperedge of `blueRichSubhypergraph H` is a hyperedge of `H`. -/
theorem blueRichSubhypergraph_edges_subset (H : UniformHypergraph 3 V) :
    (blueRichSubhypergraph H).edges ⊆ H.edges := fun _ he ↦
  (mem_blueRichSubhypergraph_edges_iff.mp he).1

private lemma card_redPairs_add_card_bluePairs {H : UniformHypergraph 3 V} {e : Finset V}
    (he : e ∈ H.edges) :
    #((e.powersetCard 2).filter fun p ↦ H.codegree p = 1) +
      #((e.powersetCard 2).filter fun p ↦ 2 ≤ H.codegree p) = 3 := by
  have hpart : (e.powersetCard 2).filter (fun p ↦ H.codegree p = 1) ∪
      (e.powersetCard 2).filter (fun p ↦ 2 ≤ H.codegree p) = e.powersetCard 2 := by
    ext p
    simp only [mem_union, mem_filter, mem_powersetCard]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · rintro ⟨hpe, hp2⟩
      have hpos : 1 ≤ H.codegree p := by
        rw [codegree_def]
        exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hpe⟩⟩
      rcases eq_or_lt_of_le hpos with h1 | h2
      · exact Or.inl ⟨⟨hpe, hp2⟩, h1.symm⟩
      · exact Or.inr ⟨⟨hpe, hp2⟩, h2⟩
  have hdisj : Disjoint ((e.powersetCard 2).filter fun p ↦ H.codegree p = 1)
      ((e.powersetCard 2).filter fun p ↦ 2 ≤ H.codegree p) := by
    refine disjoint_left.mpr fun p h1 h2 ↦ ?_
    have hc1 := (mem_filter.mp h1).2
    have hc2 := (mem_filter.mp h2).2
    omega
  rw [← card_union_of_disjoint hdisj, hpart, card_powersetCard, H.edge_card e he]
  decide

/-- The hyperedge sets of `H₁ = redRichSubhypergraph H` and `H₂ = blueRichSubhypergraph H` are
disjoint. -/
theorem disjoint_redRich_blueRich (H : UniformHypergraph 3 V) :
    Disjoint (redRichSubhypergraph H).edges (blueRichSubhypergraph H).edges := by
  refine disjoint_left.mpr fun e h1 h2 ↦ ?_
  rcases mem_redRichSubhypergraph_edges_iff.mp h1 with ⟨he, hr⟩
  rcases mem_blueRichSubhypergraph_edges_iff.mp h2 with ⟨_, hb⟩
  have hsum := card_redPairs_add_card_bluePairs he
  omega

/-- The hyperedges of `H` are partitioned into `redRichSubhypergraph H` and
`blueRichSubhypergraph H`. -/
theorem union_redRich_blueRich (H : UniformHypergraph 3 V) :
    (redRichSubhypergraph H).edges ∪ (blueRichSubhypergraph H).edges = H.edges := by
  ext e
  simp only [mem_union, mem_redRichSubhypergraph_edges_iff, mem_blueRichSubhypergraph_edges_iff]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    have hsum := card_redPairs_add_card_bluePairs he
    by_cases hr : 2 ≤ #((e.powersetCard 2).filter fun p ↦ H.codegree p = 1)
    · exact Or.inl ⟨he, hr⟩
    · exact Or.inr ⟨he, by omega⟩

/-- Exact edge-count partition: `#H₁.edges + #H₂.edges = #H.edges`. -/
theorem card_edges_redRich_add_blueRich (H : UniformHypergraph 3 V) :
    #(redRichSubhypergraph H).edges + #(blueRichSubhypergraph H).edges = #H.edges := by
  rw [← card_union_of_disjoint (disjoint_redRich_blueRich H), union_redRich_blueRich]

end ShadowDecomposition

section SectionOneResults

/-- **Edwards–Khadžiivanov–Nikiforov theorem (`bookSize` form)**: every `n`-vertex graph `G`
with `e(G) > n^2 / 4` satisfies `G.bookSize > n / 6`. -/
theorem edwards_khadziivanov_nikiforov {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : (Fintype.card V : ℝ) ^ 2 / 4 < (#G.edgeFinset : ℝ)) :
    (Fintype.card V : ℝ) / 6 < (G.bookSize : ℝ) :=
  SimpleGraph.card_div_six_lt_bookSize_of_sq_div_four_lt_card_edgeFinset G hm

/-- **Edwards–Khadžiivanov–Nikiforov theorem (explicit edge form)**: every `n`-vertex graph `G`
with `e(G) > n^2 / 4` contains an edge `u ~ v` lying in strictly more than `n / 6` triangles. -/
theorem edwards_khadziivanov_nikiforov_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : (Fintype.card V : ℝ) ^ 2 / 4 < (#G.edgeFinset : ℝ)) :
    ∃ u v : V, G.Adj u v ∧
      (Fintype.card V : ℝ) / 6 < (#(G.neighborFinset u ∩ G.neighborFinset v) : ℝ) := by
  have hlt := edwards_khadziivanov_nikiforov G hm
  let pairs := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hne : pairs.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : G.bookSize = 0 := by
      rw [bookSize_def]
      change pairs.sup _ = 0
      rw [hemp, sup_empty]
      rfl
    have hpos : (0 : ℝ) ≤ (Fintype.card V : ℝ) / 6 := by positivity
    rw [h0, Nat.cast_zero] at hlt
    linarith
  obtain ⟨⟨u, v⟩, hp, hmax⟩ :=
    Finset.exists_mem_eq_sup pairs hne fun p ↦ #(G.neighborFinset p.1 ∩ G.neighborFinset p.2)
  have hadj : G.Adj u v := (mem_filter.mp hp).2
  have hbk : G.bookSize = #(G.neighborFinset u ∩ G.neighborFinset v) := by
    rw [bookSize_def]
    exact hmax
  exact ⟨u, v, hadj, hbk ▸ hlt⟩

/-- **Győri's Berge triangle bound (2006)**: a Berge-$C_3$-free `3`-uniform hypergraph on `V` has
at most `|V|^2 / 8` hyperedges. -/
theorem gyori_berge_triangle_bound {V : Type*} [Fintype V] (H : UniformHypergraph 3 V)
    (hfree : H.IsBergeFree (cycleGraph 3)) :
    (#H.edges : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 :=
  hfree.card_edges_le_div_eight_cycleGraph_three

/-- **Győri's Berge triangle extremal bound**:
`bergeExtremalNumber 3 n (cycleGraph 3) ≤ n ^ 2 / 8`. -/
theorem gyori_berge_triangle_extremal (n : ℕ) :
    bergeExtremalNumber 3 n (cycleGraph 3) ≤ n ^ 2 / 8 :=
  bergeExtremalNumber_three_cycleGraph_three_le n

/-- **Berge book conjecture**: for every `k ≥ 2`, there exists `N₀` such that for all `n ≥ N₀`,
every $B_k$-free `3`-uniform hypergraph on `n` vertices has at most `n^2 / 8` hyperedges. -/
def BergeBookConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    (bergeExtremalNumber 3 n (bookGraph k) : ℝ) ≤ (n : ℝ) ^ 2 / 8

/-- Definitional unfolding of `BergeBookConjecture`. -/
lemma bergeBookConjecture_def :
    BergeBookConjecture =
      (∀ k : ℕ, 2 ≤ k → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        (bergeExtremalNumber 3 n (bookGraph k) : ℝ) ≤ (n : ℝ) ^ 2 / 8) := by rfl

/-- Characterization of `BergeBookConjecture` in terms of arbitrary finite vertex types. -/
theorem bergeBookConjecture_iff.{w} :
    BergeBookConjecture ↔
      ∀ k : ℕ, 2 ≤ k → ∃ N₀ : ℕ, ∀ {V : Type w} [Fintype V],
        N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V,
          H.IsBergeFree (bookGraph k) → (#H.edges : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 := by
  classical
  constructor
  · intro hC k hk
    obtain ⟨N₀, hN₀⟩ := hC k hk
    refine ⟨N₀, fun {V} _ hn H hfree ↦ ?_⟩
    let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hfree' : (H.mapEquiv φ).IsBergeFree (bookGraph k) :=
      (H.isoMapEquiv φ).isBergeFree_iff.mp hfree
    have hcard : #H.edges ≤ bergeExtremalNumber 3 (Fintype.card V) (bookGraph k) := by
      rw [← card_edges_mapEquiv φ H]
      exact card_edges_le_bergeExtremalNumber hfree'
    have h1 : (#H.edges : ℝ) ≤ (bergeExtremalNumber 3 (Fintype.card V) (bookGraph k) : ℝ) := by
      exact_mod_cast hcard
    exact h1.trans (hN₀ (Fintype.card V) hn)
  · intro hV k hk
    obtain ⟨N₀, hN₀⟩ := hV k hk
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hnat : bergeExtremalNumber 3 n (bookGraph k) ≤ n ^ 2 / 8 := by
      rw [bergeExtremalNumber_def]
      refine csSup_le' ?_
      rintro _ ⟨H, hfree, rfl⟩
      let H' : UniformHypergraph 3 (ULift.{w} (Fin n)) := H.mapEquiv Equiv.ulift.symm
      have hfree' : H'.IsBergeFree (bookGraph k) :=
        (H.isoMapEquiv Equiv.ulift.symm).isBergeFree_iff.mp hfree
      have hbound := hN₀ (by simpa using hn) H' hfree'
      have hcard : (#H.edges : ℝ) ≤ (n : ℝ) ^ 2 / 8 := by
        simpa [H', card_edges_mapEquiv] using hbound
      have hle8 : 8 * #H.edges ≤ n ^ 2 := by
        have hle8r : ((8 * #H.edges : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
          push_cast
          linarith
        exact Nat.cast_le.mp hle8r
      omega
    have h8 : 8 * bergeExtremalNumber 3 n (bookGraph k) ≤ n ^ 2 := by omega
    have h8r : ((8 * bergeExtremalNumber 3 n (bookGraph k) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr h8
    push_cast at h8r
    linarith

end SectionOneResults

end Papers.arxiv_2110_01184
