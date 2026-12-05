module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristina Dedndreaj, "Two extremal problems
   in the light of Lex graphs", arXiv:2106.15668, https://arxiv.org/abs/2106.15668. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.LexInitialSegment
public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# Colexicographic Graphs, Kruskal–Katona Clique Extremality, and Fixed-Size Bounds

This module develops colexicographic initial segments `colexInitSeg` on `k`-element subsets of
`Fin n`, colexicographic graphs `colexGraph n m` on `Fin n`, their duality with lexicographic
initial segments `Finset.lexInitSeg` under order-reversal `Finset.revSet`, explicit adjacency and
`r`-clique enumerations under binomial-plus-remainder decompositions `m = s.choose 2 + t`, the
Kruskal–Katona clique-extremality theorem showing that `colexGraph n m` maximizes the number of
`r`-cliques among all `n`-vertex simple graphs with at most `m` edges, and the sharp fixed-size
clique and independent-set upper bounds under standard Lean axioms.

## Main declarations (in `namespace Papers.arxiv_2106_15668`)

- `colexInitSeg`, `colexInitSeg_def`, `mem_colexInitSeg`, `sized_colexInitSeg`,
  `isInitSeg_colexInitSeg`, `card_colexInitSeg`, `card_colexInitSeg_of_le`, `colexInitSeg_mono`,
  `isInitSeg_iff_eq_colexInitSeg`, `revSet_mem_colexInitSeg_iff_notMem_lexInitSeg`,
  `image_revSet_sdiff_lexInitSeg`: colexicographic initial segments of uniform set families on
  `Fin n`, exact cardinalities, characterization of `Finset.Colex.IsInitSeg`, and
  complement-reversal duality with `Finset.lexInitSeg`.
- `colexGraph`, `colexGraph_adj`, `colexGraph_adj_iff_pair_mem`, `instDecidableRelColexGraphAdj`,
  `colexGraph_zero`, `colexGraph_of_choose_two_le`, `cliqueFinset_two_colexGraph`,
  `card_edgeFinset_colexGraph`, `card_edgeFinset_colexGraph_of_le`: colexicographic simple graphs
  on `Fin n`, decidable adjacency, boundary cases, `2`-clique identification, and exact edge counts.
- `colexGraph_adj_iff_of_lt`, `colexGraph_adj_iff_of_decomp`, `cliqueFinset_colexGraph_eq_union`,
  `card_cliqueFinset_colexGraph_of_decomp`, `card_cliqueFinset_colexGraph_choose_two`: explicit
  colexicographic pair rank, adjacency under `m = s.choose 2 + t` (`t ≤ s`), and exact `r`-clique
  counts (`2 ≤ r`).
- `isInitSeg_cliqueFinset_colexGraph`, `card_cliqueFinset_le_colexGraph_fin`,
  `card_cliqueFinset_le_colexGraph`: Kruskal–Katona clique extremality of `colexGraph n m` for all
  `r : ℕ` and all finite simple graphs on `n` vertices with at most `m` edges.
- `card_cliqueFinset_le_choose_add_choose`, `card_cliqueFinset_le_choose_add_choose_of_two_le`,
  `indepSetFinset_eq_cliqueFinset_compl`, `indepSetFinset_compl`,
  `card_indepSetFinset_eq_card_cliqueFinset_compl`, `edgeFinset_compl`, `card_edgeFinset_compl`,
  `card_indepSetFinset_le_colexGraph_sub`, `card_indepSetFinset_le_choose_add_choose`,
  `card_indepSetFinset_le_choose_add_choose_of_two_le`: Hanani–Erdős sharp upper bound on fixed-size
  cliques and its complementation counterpart for fixed-size independent sets, together with
  sharpness witnesses on `colexGraph` and its complement.

## Source correspondence

From `Main.tex` (`arXiv:2106.15668v2`, Section 1, lines 47–99):

- Theorem 1 (``, lines 53–59): `card_cliqueFinset_le_choose_add_choose` (generalized
  to `2 ≤ r` in `card_cliqueFinset_le_choose_add_choose_of_two_le`, sharpness in
  `card_edgeFinset_and_cliqueFinset_colexGraph`).
- Complementation discussion (lines 48, 88–90): `indepSetFinset_eq_cliqueFinset_compl`,
  `card_indepSetFinset_eq_card_cliqueFinset_compl`, `edgeFinset_compl`, `card_edgeFinset_compl`,
  `card_indepSetFinset_le_colexGraph_sub`.
- Theorem 2 (``, lines 92–98): `card_indepSetFinset_le_choose_add_choose`
  (generalized to `2 ≤ r` in `card_indepSetFinset_le_choose_add_choose_of_two_le`, sharpness in
  `card_edgeFinset_and_indepSetFinset_compl_colexGraph`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Colex
open scoped FinsetFamily

namespace Papers.arxiv_2106_15668

/-! ### 1. Colexicographic initial segments (`colexInitSeg`) -/

/-- The colexicographic initial segment of the first `m` `k`-element subsets of `Fin n` in
Mathlib's colexicographic order `Colex`. -/
def colexInitSeg (n k m : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A ↦
    #{B ∈ (Finset.univ : Finset (Fin n)).powersetCard k |
      toColex B < toColex A} < m

/-- Definitional unfolding of `colexInitSeg`. -/
theorem colexInitSeg_def (n k m : ℕ) :
    colexInitSeg n k m =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A ↦
        #{B ∈ (Finset.univ : Finset (Fin n)).powersetCard k |
          toColex B < toColex A} < m := rfl

/-- Membership characterization for `colexInitSeg`. -/
@[simp, grind =]
theorem mem_colexInitSeg {n k m : ℕ} {A : Finset (Fin n)} :
    A ∈ colexInitSeg n k m ↔
      #A = k ∧
        #{B ∈ (Finset.univ : Finset (Fin n)).powersetCard k |
          toColex B < toColex A} < m := by
  simp [colexInitSeg_def]

/-- The empty colexicographic initial segment `colexInitSeg n k 0`. -/
@[simp]
theorem colexInitSeg_zero (n k : ℕ) : colexInitSeg n k 0 = ∅ := by ext A; simp

/-- When `n.choose k ≤ m`, `colexInitSeg n k m` contains all `k`-subsets of `Fin n`. -/
theorem colexInitSeg_eq_powersetCard_of_le {n k m : ℕ} (hm : n.choose k ≤ m) :
    colexInitSeg n k m = (Finset.univ : Finset (Fin n)).powersetCard k := by
  ext A
  simp only [mem_colexInitSeg, mem_powersetCard_univ]
  refine ⟨And.left, fun hA ↦ ⟨hA, ?_⟩⟩
  have hssub :
      {B ∈ (Finset.univ : Finset (Fin n)).powersetCard k |
        toColex B < toColex A} ⊂
        (Finset.univ : Finset (Fin n)).powersetCard k :=
    (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨A, mem_powersetCard_univ.mpr hA, fun hmem ↦ (lt_irrefl _) (mem_filter.mp hmem).2⟩
  exact (card_lt_card hssub).trans_le (by simpa using hm)

/-- Every `colexInitSeg n k m` is `k`-uniform (`Set.Sized k`). -/
theorem sized_colexInitSeg (n k m : ℕ) : (colexInitSeg n k m : Set (Finset (Fin n))).Sized k :=
  fun _ hA ↦ (mem_colexInitSeg.mp hA).1

/-- Monotonicity of `colexInitSeg n k m` in the segment length `m`. -/
theorem colexInitSeg_mono {n k m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    colexInitSeg n k m₁ ⊆ colexInitSeg n k m₂ := fun _ hA ↦
  mem_colexInitSeg.mpr ⟨(mem_colexInitSeg.mp hA).1, (mem_colexInitSeg.mp hA).2.trans_le h⟩

/-- Every `colexInitSeg n k m` is a `k`-uniform colexicographic initial segment in the sense of
`Finset.Colex.IsInitSeg`. -/
theorem isInitSeg_colexInitSeg (n k m : ℕ) : Finset.Colex.IsInitSeg (colexInitSeg n k m) k := by
  refine ⟨sized_colexInitSeg n k m, fun A B hA ⟨hlt, hB⟩ ↦ ?_⟩
  rw [mem_colexInitSeg] at hA ⊢
  refine ⟨hB, (card_le_card fun C hC ↦ ?_).trans_lt hA.2⟩
  exact mem_filter.mpr ⟨(mem_filter.mp hC).1, (mem_filter.mp hC).2.trans hlt⟩

/-- Exact cardinality of `colexInitSeg n k m`: `#(colexInitSeg n k m) = min m (n.choose k)`. -/
@[simp]
theorem card_colexInitSeg (n k m : ℕ) : #(colexInitSeg n k m) = min m (n.choose k) := by
  set U : Finset (Colex (Finset (Fin n))) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).image toColex
  have hU_card : #U = n.choose k := by
    rw [card_image_of_injective _ toColex.injective, card_powersetCard, card_univ,
      Fintype.card_fin]
  let f : Fin (n.choose k) ↪o Colex (Finset (Fin n)) := U.orderEmbOfFin hU_card
  have hf_mem : ∀ i : Fin (n.choose k), f i ∈ U := U.orderEmbOfFin_mem hU_card
  have hf_surj : ∀ u ∈ U, ∃ i : Fin (n.choose k), f i = u := fun u hu ↦ by
    have hu' : u ∈ (U : Set (Colex (Finset (Fin n)))) := hu
    rwa [← U.range_orderEmbOfFin hU_card] at hu'
  have hrank : ∀ i : Fin (n.choose k),
      #{B ∈ (Finset.univ : Finset (Fin n)).powersetCard k |
        toColex B < f i} = i.val := fun i ↦ by
    have heq_set :
        {B ∈ (Finset.univ : Finset (Fin n)).powersetCard k | toColex B < f i} =
          (Finset.finInitialSegment (n.choose k) i.val).image fun j ↦ ofColex (f j) := by
      ext B
      simp only [mem_filter, mem_powersetCard_univ, mem_image, mem_finInitialSegment]
      constructor
      · rintro ⟨hBk, hlt⟩
        obtain ⟨j, hj⟩ := hf_surj _ (mem_image_of_mem _ (mem_powersetCard_univ.mpr hBk))
        exact ⟨j, f.lt_iff_lt.mp (hj ▸ hlt), by rw [hj, ofColex_toColex]⟩
      · rintro ⟨j, hji, rfl⟩
        rcases mem_image.mp (hf_mem j) with ⟨C, hCk, hCeq⟩
        have hC : ofColex (f j) = C := by rw [← hCeq, ofColex_toColex]
        rw [hC]
        exact ⟨mem_powersetCard_univ.mp hCk, hCeq ▸ f.lt_iff_lt.mpr hji⟩
    rw [heq_set, card_image_of_injective _ fun j₁ j₂ h ↦
        f.injective (by simpa using congrArg toColex h),
      card_finInitialSegment_of_le i.isLt.le]
  have himg : colexInitSeg n k m =
      (Finset.finInitialSegment (n.choose k) m).image fun i ↦ ofColex (f i) := by
    ext A
    simp only [mem_colexInitSeg, mem_image, mem_finInitialSegment]
    constructor
    · rintro ⟨hAk, hlt⟩
      obtain ⟨i, hi⟩ := hf_surj _ (mem_image_of_mem _ (mem_powersetCard_univ.mpr hAk))
      have hA_eq : ofColex (f i) = A := by rw [hi, ofColex_toColex]
      exact ⟨i, by rw [← hrank i, hi]; exact hlt, hA_eq⟩
    · rintro ⟨i, him, rfl⟩
      rcases mem_image.mp (hf_mem i) with ⟨C, hCk, hCeq⟩
      have hC : ofColex (f i) = C := by rw [← hCeq, ofColex_toColex]
      exact ⟨hC ▸ mem_powersetCard_univ.mp hCk, by rw [toColex_ofColex, hrank i]; exact him⟩
  rw [himg, card_image_of_injective _ fun i j hij ↦
      f.injective (by simpa using congrArg toColex hij),
    card_finInitialSegment, min_comm]

/-- When `m ≤ n.choose k`, `colexInitSeg n k m` has cardinality `m`. -/
theorem card_colexInitSeg_of_le {n k m : ℕ} (hm : m ≤ n.choose k) : #(colexInitSeg n k m) = m := by
  rw [card_colexInitSeg, min_eq_left hm]

/-- Strict inclusion of colexicographic initial segments when `m₁ < m₂ ≤ n.choose k`. -/
theorem colexInitSeg_ssubset_of_lt {n k m₁ m₂ : ℕ} (hlt : m₁ < m₂) (hm₂ : m₂ ≤ n.choose k) :
    colexInitSeg n k m₁ ⊂ colexInitSeg n k m₂ := by
  refine (colexInitSeg_mono hlt.le).ssubset_of_ne fun heq ↦ hlt.ne ?_
  have hc := congrArg card heq
  rwa [card_colexInitSeg_of_le (hlt.le.trans hm₂), card_colexInitSeg_of_le hm₂] at hc

/-- A family `𝒜` of subsets of `Fin n` satisfies `Finset.Colex.IsInitSeg 𝒜 k` if and only if
`𝒜 = colexInitSeg n k #𝒜`. -/
theorem isInitSeg_iff_eq_colexInitSeg {n k : ℕ} {𝒜 : Finset (Finset (Fin n))} :
    Finset.Colex.IsInitSeg 𝒜 k ↔ 𝒜 = colexInitSeg n k #𝒜 := by
  refine ⟨fun h𝒜 ↦ ?_, fun heq ↦ heq ▸ isInitSeg_colexInitSeg n k #𝒜⟩
  have hle : #𝒜 ≤ n.choose k := by simpa [Fintype.card_fin] using h𝒜.1.card_le
  have hcard : #(colexInitSeg n k #𝒜) = #𝒜 := card_colexInitSeg_of_le hle
  rcases h𝒜.total (isInitSeg_colexInitSeg n k #𝒜) with hsub | hsup
  · exact eq_of_subset_of_card_le hsub hcard.le
  · exact (eq_of_subset_of_card_le hsup hcard.ge).symm

/-- Contravariant complement-reversal duality between `colexInitSeg` and `Finset.lexInitSeg`: for
any `k`-element subset `A ⊆ Fin n`, `Finset.revSet A` belongs to `colexInitSeg n k (n.choose k - m)`
if and only if `A` does not belong to `Finset.lexInitSeg n k m`. -/
theorem revSet_mem_colexInitSeg_iff_notMem_lexInitSeg {n k m : ℕ} {A : Finset (Fin n)}
    (hA : #A = k) :
    Finset.revSet A ∈ colexInitSeg n k (n.choose k - m) ↔ A ∉ Finset.lexInitSeg n k m := by
  set U := (Finset.univ : Finset (Fin n)).powersetCard k
  set R := Finset.revSet A
  have hR_card : #R = k := by simp [R, hA]
  have hR_mem : R ∈ U := mem_powersetCard_univ.mpr hR_card
  set P := {B ∈ U | toColex B < toColex R}
  set Q := {B ∈ U | toColex R < toColex B}
  have hdisj : Disjoint P Q :=
    disjoint_left.mpr fun B hBP hBQ ↦ (mem_filter.mp hBP).2.asymm (mem_filter.mp hBQ).2
  have hR_notMem : R ∉ P ∪ Q := by
    simp only [mem_union, P, Q, mem_filter, lt_irrefl, and_false, or_self, not_false_eq_true]
  have hpart : U = insert R (P ∪ Q) := by
    ext B
    simp only [U, P, Q, mem_insert, mem_union, mem_filter, mem_powersetCard_univ]
    constructor
    · intro hBk
      rcases lt_trichotomy (toColex B) (toColex R) with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨hBk, hlt⟩)
      · exact Or.inl (toColex_inj.mp heq)
      · exact Or.inr (Or.inr ⟨hBk, hgt⟩)
    · rintro (rfl | ⟨hBk, _⟩ | ⟨hBk, _⟩) <;> assumption
  have hsum : #P + #Q + 1 = n.choose k := by
    have hc := congrArg card hpart
    rw [card_powersetCard, card_univ, Fintype.card_fin, card_insert_of_notMem hR_notMem,
      card_union_of_disjoint hdisj] at hc
    omega
  have hQ_eq : #{C ∈ U | Finset.lexLt C A} = #Q := by
    have himg : ({C ∈ U | Finset.lexLt C A}).image Finset.revSet = Q := by
      ext B
      simp only [U, Q, R, mem_image, mem_filter, mem_powersetCard_univ]
      constructor
      · rintro ⟨C, ⟨hCk, hlt⟩, rfl⟩
        exact ⟨by simpa using hCk, Finset.lexLt_iff_toColex_revSet.mp hlt⟩
      · rintro ⟨hBk, hlt⟩
        refine ⟨Finset.revSet B, ⟨by simpa using hBk, ?_⟩, Finset.revSet_revSet B⟩
        rw [Finset.lexLt_iff_toColex_revSet, Finset.revSet_revSet]
        exact hlt
    rw [← himg, card_image_of_injective _ Finset.revSet_injective]
  rw [mem_colexInitSeg, Finset.mem_lexInitSeg]
  simp only [hR_card, hA, true_and, not_lt]
  change #P < n.choose k - m ↔ m ≤ #{C ∈ U | Finset.lexLt C A}
  rw [hQ_eq]
  omega

/-- Applying `Finset.revSet` to the complement of `Finset.lexInitSeg n k m` inside the family of
all `k`-subsets of `Fin n` yields `colexInitSeg n k (n.choose k - m)`. -/
theorem image_revSet_sdiff_lexInitSeg (n k m : ℕ) :
    ((Finset.univ : Finset (Fin n)).powersetCard k \ Finset.lexInitSeg n k m).image Finset.revSet =
      colexInitSeg n k (n.choose k - m) := by
  ext B
  simp only [mem_image, mem_sdiff, mem_powersetCard_univ]
  constructor
  · rintro ⟨A, ⟨hAk, hAnot⟩, rfl⟩
    exact (revSet_mem_colexInitSeg_iff_notMem_lexInitSeg hAk).mpr hAnot
  · intro hB
    have hBk : #B = k := (mem_colexInitSeg.mp hB).1
    have hrev_k : #(Finset.revSet B) = k := by simp [hBk]
    refine ⟨Finset.revSet B, ⟨hrev_k, ?_⟩, Finset.revSet_revSet B⟩
    rw [← revSet_mem_colexInitSeg_iff_notMem_lexInitSeg hrev_k, Finset.revSet_revSet]
    exact hB

/-! ### 2. Colexicographic graphs (`colexGraph`) and edge counts -/

/-- The colexicographic graph `C(n, m)` on vertex set `Fin n`, in which distinct vertices `u, v`
are adjacent if and only if `{u, v}` belongs to `colexInitSeg n 2 m`. -/
def colexGraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ colexInitSeg n 2 m
  symm := ⟨by rintro u v ⟨huv, hmem⟩; exact ⟨huv.symm, by rwa [Finset.pair_comm]⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

/-- Definitional adjacency characterization for `colexGraph`. -/
@[simp, grind =]
theorem colexGraph_adj (n m : ℕ) (u v : Fin n) :
    (colexGraph n m).Adj u v ↔ u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ colexInitSeg n 2 m :=
  Iff.rfl

/-- Two vertices `u, v : Fin n` are adjacent in `colexGraph n m` if and only if `{u, v}` lies in
`colexInitSeg n 2 m` (which automatically forces `u ≠ v`). -/
theorem colexGraph_adj_iff_pair_mem {n m : ℕ} {u v : Fin n} :
    (colexGraph n m).Adj u v ↔ ({u, v} : Finset (Fin n)) ∈ colexInitSeg n 2 m := by
  rw [colexGraph_adj]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  have hc := (mem_colexInitSeg.mp h).1
  simp at hc

/-- Decidability of adjacency in `colexGraph n m`. -/
instance instDecidableRelColexGraphAdj (n m : ℕ) : DecidableRel (colexGraph n m).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ colexInitSeg n 2 m) Iff.rfl

/-- The colexicographic graph with `0` edges is the empty graph `⊥`. -/
@[simp]
theorem colexGraph_zero (n : ℕ) : colexGraph n 0 = ⊥ := by ext u v; simp

/-- When `n.choose 2 ≤ m`, `colexGraph n m` is the complete graph `⊤`. -/
theorem colexGraph_of_choose_two_le {n m : ℕ} (hm : n.choose 2 ≤ m) :
    colexGraph n m = ⊤ := by
  ext u v
  simp only [colexGraph_adj, SimpleGraph.top_adj, colexInitSeg_eq_powersetCard_of_le hm,
    mem_powersetCard_univ, and_iff_left_iff_imp]
  exact Finset.card_pair

/-- Monotonicity of `colexGraph n m` in the edge parameter `m`. -/
theorem colexGraph_mono {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    colexGraph n m₁ ≤ colexGraph n m₂ :=
  fun _ _ huv ↦ ⟨huv.1, colexInitSeg_mono h huv.2⟩

/-- In any finite simple graph `G`, the number of `2`-cliques equals the number of edges. -/
theorem card_cliqueFinset_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #(G.cliqueFinset 2) = #G.edgeFinset := by
  symm
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_
    (fun _ _ _ _ h ↦ Sym2.ext fun x ↦ by simpa using Finset.ext_iff.mp h x) ?_
  · intro e he
    induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [Sym2.toFinset_mk_eq, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
        Finset.coe_pair, SimpleGraph.isClique_pair, Finset.card_pair he.ne]
      exact ⟨fun _ ↦ he, rfl⟩
  · intro S hS
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hS
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS.2
    rw [Finset.coe_pair, SimpleGraph.isClique_pair] at hS
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (hS.1 huv), Sym2.toFinset_mk_eq⟩

/-- The `2`-cliques of `colexGraph n m` are precisely the members of `colexInitSeg n 2 m`. -/
@[simp]
theorem cliqueFinset_two_colexGraph (n m : ℕ) :
    (colexGraph n m).cliqueFinset 2 = colexInitSeg n 2 m := by
  ext S; simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨hcl, hcard⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [Finset.coe_pair, SimpleGraph.isClique_pair] at hcl
    exact (hcl huv).2
  · intro hS
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (mem_colexInitSeg.mp hS).1
    rw [Finset.coe_pair, SimpleGraph.isClique_pair]
    exact ⟨fun _ ↦ ⟨huv, hS⟩, (mem_colexInitSeg.mp hS).1⟩

/-- Exact edge count of `colexGraph n m`: `#(colexGraph n m).edgeFinset = min m (n.choose 2)`. -/
@[simp]
theorem card_edgeFinset_colexGraph (n m : ℕ) :
    #(colexGraph n m).edgeFinset = min m (n.choose 2) := by
  rw [← card_cliqueFinset_two, cliqueFinset_two_colexGraph, card_colexInitSeg]

/-- When `m ≤ n.choose 2`, `colexGraph n m` has exactly `m` edges. -/
theorem card_edgeFinset_colexGraph_of_le {n m : ℕ} (hm : m ≤ n.choose 2) :
    #(colexGraph n m).edgeFinset = m := by rw [card_edgeFinset_colexGraph, min_eq_left hm]

/-- Order-reversing complement bridge: the involution `Fin.rev` maps
`(colexGraph n (n.choose 2 - m))ᶜ` to the graph on `Fin n` whose edges are
`Finset.lexInitSeg n 2 m`. -/
theorem adj_compl_colexGraph_sub_iff_revSet_mem_lexInitSeg {n m : ℕ} {u v : Fin n} :
    (colexGraph n (n.choose 2 - m))ᶜ.Adj u.rev v.rev ↔
      u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ Finset.lexInitSeg n 2 m := by
  rw [SimpleGraph.compl_adj, colexGraph_adj_iff_pair_mem, ne_eq, Fin.rev_inj]
  refine and_congr_right fun huv ↦ ?_
  have hrev_pair : ({u.rev, v.rev} : Finset (Fin n)) = Finset.revSet ({u, v} : Finset (Fin n)) := by
    ext x; simp [Fin.rev_eq_iff]
  rw [hrev_pair, revSet_mem_colexInitSeg_iff_notMem_lexInitSeg (Finset.card_pair huv), not_not]

/-! ### 3. Explicit adjacency and `r`-clique count of `colexGraph` under `m = s.choose 2 + t` -/

/-- Colexicographic comparison of ordered `2`-element subsets `{u, v}` (`u < v`) and `{x, y}`
(`x < y`) in any linear order: `{u, v}` precedes `{x, y}` in `Colex` if and only if `v < y` or
`v = y ∧ u < x`. -/
private lemma toColex_pair_lt_iff {α : Type*} [LinearOrder α] {u v x y : α}
    (huv : u < v) (hxy : x < y) :
    toColex ({u, v} : Finset α) < toColex ({x, y} : Finset α) ↔
      v < y ∨ (v = y ∧ u < x) := by
  constructor
  · intro hlt
    have hv_le_y : v ≤ y := by
      refine Finset.Colex.forall_le_mono hlt.le (fun z hz ↦ ?_) v
        (mem_insert_of_mem (mem_singleton_self v))
      rcases mem_insert.mp hz with rfl | hz'
      · exact hxy.le
      · exact (mem_singleton.mp hz').le
    rcases hv_le_y.lt_or_eq with hvy | rfl
    · exact Or.inl hvy
    · refine Or.inr ⟨rfl, ?_⟩
      have hu : u ∉ ({v} : Finset α) := by simp [huv.ne]
      have hx : x ∉ ({v} : Finset α) := by simp [hxy.ne]
      exact (Finset.Colex.insert_lt_insert hu hx).mp hlt
  · rintro (hvy | ⟨rfl, hux⟩)
    · rw [Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
      refine ⟨y, by simp, ?_, fun b hb _ ↦ ?_⟩
      · simp [hvy.ne', (huv.trans hvy).ne']
      · rcases mem_insert.mp hb with rfl | hb'
        · exact huv.trans hvy
        · exact (mem_singleton.mp hb').trans_lt hvy
    · have hu : u ∉ ({v} : Finset α) := by simp [huv.ne]
      have hx : x ∉ ({v} : Finset α) := by simp [hxy.ne]
      exact (Finset.Colex.insert_lt_insert hu hx).mpr hux

/-- Exact colexicographic predecessor count of an ordered pair `{u, v}` (`u < v`) in `Fin n`:
there are precisely `v.val.choose 2 + u.val` `2`-subsets strictly below `{u, v}` in `Colex`. -/
private lemma card_colex_lt_pair {n : ℕ} {u v : Fin n} (huv : u < v) :
    #{B ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 |
      toColex B < toColex ({u, v} : Finset (Fin n))} =
      v.val.choose 2 + u.val := by
  set P₁ := (Finset.finInitialSegment n v.val).powersetCard 2
  set P₂ := (Finset.finInitialSegment n u.val).image fun x ↦ ({x, v} : Finset (Fin n))
  have hdisj : Disjoint P₁ P₂ := by
    rw [disjoint_left]
    intro B hB₁ hB₂
    rcases mem_image.mp hB₂ with ⟨x, _, rfl⟩
    have hvB : v ∈ (Finset.finInitialSegment n v.val) :=
      (mem_powersetCard.mp hB₁).1 (mem_insert_of_mem (mem_singleton_self v))
    exact (lt_irrefl v.val) (mem_finInitialSegment.mp hvB)
  have heq :
      {B ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 |
        toColex B < toColex ({u, v} : Finset (Fin n))} = P₁ ∪ P₂ := by
    ext B
    simp only [mem_filter, mem_powersetCard_univ, mem_union]
    simp only [P₁, P₂, mem_powersetCard, mem_image, mem_finInitialSegment]
    constructor
    · rintro ⟨hB2, hlt⟩
      obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp hB2
      have hpair : ∀ x y : Fin n, x < y → toColex ({x, y} : Finset (Fin n)) < toColex {u, v} →
          (({x, y} : Finset (Fin n)) ⊆ Finset.finInitialSegment n v.val ∧
            #({x, y} : Finset (Fin n)) = 2) ∨
            ∃ w : Fin n, w.val < u.val ∧ ({w, v} : Finset (Fin n)) = {x, y} := by
        intro x y hxy hlt'
        rcases (toColex_pair_lt_iff hxy huv).mp hlt' with hyv | ⟨rfl, hxu⟩
        · refine Or.inl ⟨fun z hz ↦ ?_, Finset.card_pair hxy.ne⟩
          rw [mem_finInitialSegment]
          rcases mem_insert.mp hz with rfl | hz'
          · exact hxy.trans hyv
          · exact (mem_singleton.mp hz').symm ▸ hyv
        · exact Or.inr ⟨x, hxu, rfl⟩
      rcases lt_or_gt_of_ne hab_ne with hab | hba
      · exact hpair a b hab hlt
      · rw [Finset.pair_comm] at hlt ⊢
        exact hpair b a hba hlt
    · rintro (⟨hsub, hB2⟩ | ⟨x, hxu, rfl⟩)
      · obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp hB2
        rcases lt_or_gt_of_ne hab_ne with hab | hba
        · have hbv : b < v := mem_finInitialSegment.mp (hsub (by simp))
          exact ⟨Finset.card_pair hab_ne, (toColex_pair_lt_iff hab huv).mpr (Or.inl hbv)⟩
        · rw [Finset.pair_comm] at hsub ⊢
          have hav : a < v := mem_finInitialSegment.mp (hsub (by simp))
          exact ⟨Finset.card_pair hab_ne.symm, (toColex_pair_lt_iff hba huv).mpr (Or.inl hav)⟩
      · have hxv : x < v := Fin.lt_def.mpr (hxu.trans huv)
        exact ⟨Finset.card_pair hxv.ne,
          (toColex_pair_lt_iff hxv huv).mpr (Or.inr ⟨rfl, hxu⟩)⟩
  have hP₁_card : #P₁ = v.val.choose 2 := by
    rw [card_powersetCard, card_finInitialSegment_of_le v.isLt.le]
  have hP₂_card : #P₂ = u.val := by
    rw [card_image_of_injOn, card_finInitialSegment_of_le u.isLt.le]
    intro x₁ hx₁ x₂ _ hpair
    change ({x₁, v} : Finset (Fin n)) = {x₂, v} at hpair
    have hx₁v : x₁ ≠ v := (Fin.lt_def.mpr ((mem_finInitialSegment.mp hx₁).trans huv)).ne
    have hx₁_mem : x₁ ∈ ({x₂, v} : Finset (Fin n)) := hpair ▸ mem_insert_self x₁ {v}
    rcases mem_insert.mp hx₁_mem with rfl | hx₁v'
    · rfl
    · exact (hx₁v (mem_singleton.mp hx₁v')).elim
  rw [heq, card_union_of_disjoint hdisj, hP₁_card, hP₂_card]

/-- Explicit numerical adjacency criterion in `colexGraph n m`: for `u < v` in `Fin n`, `u` and `v`
are adjacent in `colexGraph n m` if and only if `v.val.choose 2 + u.val < m`. -/
theorem colexGraph_adj_iff_of_lt {n m : ℕ} {u v : Fin n} (huv : u < v) :
    (colexGraph n m).Adj u v ↔ v.val.choose 2 + u.val < m := by
  rw [colexGraph_adj_iff_pair_mem, mem_colexInitSeg, Finset.card_pair huv.ne,
    card_colex_lt_pair huv]
  simp

/-- Explicit adjacency characterization of `colexGraph n (s.choose 2 + t)` when `t ≤ s`: for
`u < v` in `Fin n`, `u` and `v` are adjacent if and only if either `v.val < s` (forming a `K_s` on
the first `s` vertices) or `v.val = s ∧ u.val < t` (connecting vertex `s` to the first `t`
vertices). -/
theorem colexGraph_adj_iff_of_decomp {n s t : ℕ} (hts : t ≤ s) {u v : Fin n} (huv : u < v) :
    (colexGraph n (s.choose 2 + t)).Adj u v ↔ v.val < s ∨ (v.val = s ∧ u.val < t) := by
  rw [colexGraph_adj_iff_of_lt huv]
  have hchoose_succ : ∀ k : ℕ, (k + 1).choose 2 = k.choose 2 + k := fun k ↦ by
    simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ k 1
  constructor
  · intro hlt
    rcases lt_trichotomy v.val s with hvs | heq | hsv
    · exact Or.inl hvs
    · rw [heq] at hlt
      exact Or.inr ⟨heq, by omega⟩
    · exfalso
      have hle : (s + 1).choose 2 ≤ v.val.choose 2 := Nat.choose_le_choose 2 hsv
      rw [hchoose_succ] at hle
      omega
  · rintro (hvs | ⟨heq, hut⟩)
    · have hle : (v.val + 1).choose 2 ≤ s.choose 2 := Nat.choose_le_choose 2 hvs
      rw [hchoose_succ] at hle
      have huv' : u.val < v.val := huv
      omega
    · rw [heq]
      omega

/-- If `m = s.choose 2 + t` with `0 < t` and `m ≤ n.choose 2`, then `s < n`. -/
theorem lt_of_choose_two_add_le_choose_two {n m s t : ℕ} (hdecomp : m = s.choose 2 + t)
    (ht_pos : 0 < t) (hm : m ≤ n.choose 2) :
    s < n := by
  by_contra! hns
  have hle : n.choose 2 ≤ s.choose 2 := Nat.choose_le_choose 2 hns
  omega

/-- Explicit description of the `r`-cliques (`2 ≤ r`) of `colexGraph n m` when
`m = s.choose 2 + t` with `0 < t ≤ s` and `m ≤ n.choose 2`: every `r`-clique is either an
`r`-subset of `{0, ..., s - 1}` or the union of `{s}` with an `(r - 1)`-subset of
`{0, ..., t - 1}`. -/
theorem cliqueFinset_colexGraph_eq_union {n m r s t : ℕ} (hr : 2 ≤ r)
    (hdecomp : m = s.choose 2 + t) (ht_pos : 0 < t) (hts : t ≤ s) (hm : m ≤ n.choose 2) :
    (colexGraph n m).cliqueFinset r =
      (Finset.finInitialSegment n s).powersetCard r ∪
        ((Finset.finInitialSegment n t).powersetCard (r - 1)).image
          (insert ⟨s, lt_of_choose_two_add_le_choose_two hdecomp ht_pos hm⟩) := by
  have hsn : s < n := lt_of_choose_two_add_le_choose_two hdecomp ht_pos hm
  set s₀ : Fin n := ⟨s, hsn⟩
  subst hdecomp
  ext S
  simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, mem_union,
    mem_powersetCard, mem_image]
  constructor
  · rintro ⟨hcl, hcard⟩
    have hz_le : ∀ z ∈ S, z.val ≤ s := fun z hz ↦ by
      have hgt1 : 1 < #S := by omega
      obtain ⟨w, hwS, hwz⟩ := Finset.exists_mem_ne hgt1 z
      have hadj : (colexGraph n (s.choose 2 + t)).Adj w z := hcl hwS hz hwz
      rcases lt_or_gt_of_ne hwz with hwz_lt | hzw_lt
      · rcases (colexGraph_adj_iff_of_decomp hts hwz_lt).mp hadj with hzs | ⟨hzs, _⟩ <;> omega
      · have hadj' := hadj.symm
        rcases (colexGraph_adj_iff_of_decomp hts hzw_lt).mp hadj' with hws | ⟨hws, _⟩
        · exact (Fin.lt_def.mp hzw_lt).le.trans hws.le
        · exact (Fin.lt_def.mp hzw_lt).le.trans hws.le
    by_cases hs₀ : s₀ ∈ S
    · refine Or.inr ⟨S.erase s₀, ⟨fun u hu ↦ ?_, ?_⟩, insert_erase hs₀⟩
      · obtain ⟨hu_ne, huS⟩ := mem_erase.mp hu
        have hus_lt : u < s₀ :=
          lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (hz_le u huS)) hu_ne
        have hadj : (colexGraph n (s.choose 2 + t)).Adj u s₀ := hcl huS hs₀ hu_ne
        rcases (colexGraph_adj_iff_of_decomp hts hus_lt).mp hadj with hlt | ⟨_, hut⟩
        · exact (lt_irrefl s hlt).elim
        · exact mem_finInitialSegment.mpr hut
      · rw [card_erase_of_mem hs₀, hcard]
    · refine Or.inl ⟨fun z hz ↦ mem_finInitialSegment.mpr ?_, hcard⟩
      have hne : z.val ≠ s := fun heq ↦ by
        have hzs₀ : z = s₀ := Fin.ext heq
        exact hs₀ (hzs₀ ▸ hz)
      exact lt_of_le_of_ne (hz_le z hz) hne
  · rintro (⟨hsub, hcard⟩ | ⟨S', ⟨hsub, hcard'⟩, rfl⟩)
    · refine ⟨fun u hu v hv huv ↦ ?_, hcard⟩
      wlog huv_lt : u < v generalizing u v
      · exact (this v hv u hu huv.symm (lt_of_le_of_ne (le_of_not_gt huv_lt) huv.symm)).symm
      exact (colexGraph_adj_iff_of_decomp hts huv_lt).mpr
        (Or.inl (mem_finInitialSegment.mp (hsub hv)))
    · have hs₀_notMem : s₀ ∉ S' := fun hmem ↦ by
        have := mem_finInitialSegment.mp (hsub hmem)
        change s < t at this
        omega
      refine ⟨?_, by rw [card_insert_of_notMem hs₀_notMem, hcard']; omega⟩
      rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      refine ⟨fun u hu v hv huv ↦ ?_, fun u hu _ ↦ ?_⟩
      · wlog huv_lt : u < v generalizing u v
        · exact (this v hv u hu huv.symm (lt_of_le_of_ne (le_of_not_gt huv_lt) huv.symm)).symm
        exact (colexGraph_adj_iff_of_decomp hts huv_lt).mpr
          (Or.inl ((mem_finInitialSegment.mp (hsub hv)).trans_le hts))
      · have hut : u.val < t := mem_finInitialSegment.mp (hsub hu)
        have hus_lt : u < s₀ := Fin.lt_def.mpr (hut.trans_le hts)
        exact ((colexGraph_adj_iff_of_decomp hts hus_lt).mpr (Or.inr ⟨rfl, hut⟩)).symm

/-- Exact `r`-clique count of `colexGraph n m` (`2 ≤ r`) when `m = s.choose 2 + t` with
`0 < t ≤ s` and `m ≤ n.choose 2`:
`#((colexGraph n m).cliqueFinset r) = s.choose r + t.choose (r - 1)`. -/
theorem card_cliqueFinset_colexGraph_of_decomp {n m r s t : ℕ} (hr : 2 ≤ r)
    (hdecomp : m = s.choose 2 + t) (ht_pos : 0 < t) (hts : t ≤ s) (hm : m ≤ n.choose 2) :
    #((colexGraph n m).cliqueFinset r) = s.choose r + t.choose (r - 1) := by
  have hsn : s < n := lt_of_choose_two_add_le_choose_two hdecomp ht_pos hm
  set s₀ : Fin n := ⟨s, hsn⟩
  rw [cliqueFinset_colexGraph_eq_union hr hdecomp ht_pos hts hm]
  have hdisj :
      Disjoint ((Finset.finInitialSegment n s).powersetCard r)
        (((Finset.finInitialSegment n t).powersetCard (r - 1)).image (insert s₀)) := by
    rw [disjoint_left]
    intro S hS₁ hS₂
    rcases mem_image.mp hS₂ with ⟨S', _, rfl⟩
    have hs₀_in : s₀ ∈ Finset.finInitialSegment n s :=
      (mem_powersetCard.mp hS₁).1 (mem_insert_self s₀ S')
    exact (lt_irrefl s) (mem_finInitialSegment.mp hs₀_in)
  rw [card_union_of_disjoint hdisj, card_powersetCard, card_finInitialSegment_of_le hsn.le,
    card_image_of_injOn, card_powersetCard, card_finInitialSegment_of_le (hts.trans hsn.le)]
  intro S₁ hS₁ S₂ hS₂ hins
  have hnot₁ : s₀ ∉ S₁ := fun hm₁ ↦ by
    have := mem_finInitialSegment.mp ((mem_powersetCard.mp hS₁).1 hm₁)
    change s < t at this
    omega
  have hnot₂ : s₀ ∉ S₂ := fun hm₂ ↦ by
    have := mem_finInitialSegment.mp ((mem_powersetCard.mp hS₂).1 hm₂)
    change s < t at this
    omega
  rw [← erase_insert hnot₁, ← erase_insert hnot₂, hins]

/-- Exact `r`-clique count of `colexGraph n (s.choose 2)` (`2 ≤ r`, `s ≤ n`): the `r`-cliques are
precisely the `r`-subsets of `{0, ..., s - 1}`, giving `s.choose r` cliques. -/
theorem card_cliqueFinset_colexGraph_choose_two {n r s : ℕ} (hr : 2 ≤ r) (hsn : s ≤ n) :
    #((colexGraph n (s.choose 2)).cliqueFinset r) = s.choose r := by
  have heq :
      (colexGraph n (s.choose 2)).cliqueFinset r =
        (Finset.finInitialSegment n s).powersetCard r := by
    ext S
    simp only [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, mem_powersetCard]
    constructor
    · rintro ⟨hcl, hcard⟩
      refine ⟨fun z hz ↦ mem_finInitialSegment.mpr ?_, hcard⟩
      obtain ⟨w, hwS, hwz⟩ := Finset.exists_mem_ne (by omega : 1 < #S) z
      have hadj : (colexGraph n (s.choose 2 + 0)).Adj w z := hcl hwS hz hwz
      rcases lt_or_gt_of_ne hwz with hwz_lt | hzw_lt
      · rcases (colexGraph_adj_iff_of_decomp (Nat.zero_le s) hwz_lt).mp hadj with hzs | ⟨_, h0⟩
        · exact hzs
        · omega
      · rcases (colexGraph_adj_iff_of_decomp (Nat.zero_le s) hzw_lt).mp hadj.symm with hws | ⟨_, h0⟩
        · exact (Fin.lt_def.mp hzw_lt).trans hws
        · omega
    · rintro ⟨hsub, hcard⟩
      refine ⟨fun u hu v hv huv ↦ ?_, hcard⟩
      wlog huv_lt : u < v generalizing u v
      · exact (this v hv u hu huv.symm (lt_of_le_of_ne (le_of_not_gt huv_lt) huv.symm)).symm
      exact (colexGraph_adj_iff_of_decomp (Nat.zero_le s) huv_lt).mpr
        (Or.inl (mem_finInitialSegment.mp (hsub hv)))
  rw [heq, card_powersetCard, card_finInitialSegment_of_le hsn]

/-! ### 4. Kruskal–Katona clique extremality of `colexGraph` -/

/-- Iterating the shadow operator preserves `Finset.Colex.IsInitSeg`, decreasing uniformity by
`k`. -/
private lemma isInitSeg_shadow_iterate {α : Type*} [LinearOrder α] [Finite α]
    {𝒜 : Finset (Finset α)} {r k : ℕ} (h : Finset.Colex.IsInitSeg 𝒜 r) :
    Finset.Colex.IsInitSeg (∂^[k] 𝒜) (r - k) := by
  induction k generalizing r 𝒜 with
  | zero => simpa using h
  | succ k ih =>
    have hsub : r - (k + 1) = r - 1 - k := by omega
    rw [Function.iterate_succ_apply, hsub]
    exact ih h.shadow

/-- For any finite simple graph `G` and `2 ≤ r`, the `(r - 2)`-fold shadow of `G.cliqueFinset r` is
contained in `G.cliqueFinset 2`. -/
private lemma shadow_iterate_cliqueFinset_subset_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) :
    ∂^[r - 2] (G.cliqueFinset r) ⊆ G.cliqueFinset 2 := by
  intro e he
  rw [Finset.mem_shadow_iterate_iff_exists_sdiff] at he
  obtain ⟨S, hS, heS, hsdiff⟩ := he
  rw [SimpleGraph.mem_cliqueFinset_iff] at hS ⊢
  have he_le : #e ≤ r := hS.card_eq ▸ Finset.card_le_card heS
  rw [Finset.card_sdiff_of_subset heS, hS.card_eq] at hsdiff
  exact ⟨hS.isClique.subset (Finset.coe_subset.mpr heS), by omega⟩

/-- For every `n, m, r : ℕ`, the family `(colexGraph n m).cliqueFinset r` of `r`-cliques in
`colexGraph n m` is a colexicographic initial segment of `r`-subsets of `Fin n`. -/
theorem isInitSeg_cliqueFinset_colexGraph (n m r : ℕ) :
    Finset.Colex.IsInitSeg ((colexGraph n m).cliqueFinset r) r := by
  refine ⟨fun S hS ↦ (SimpleGraph.mem_cliqueFinset_iff.mp hS).card_eq, fun S T hS ⟨hlt, hTr⟩ ↦ ?_⟩
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hS ⊢
  rcases le_or_gt r 1 with hr1 | hr2
  · exact ⟨SimpleGraph.IsClique.of_subsingleton (Finset.card_le_one.mp (hTr ▸ hr1)), hTr⟩
  refine ⟨fun x hx y hy hxy ↦ ?_, hTr⟩
  wlog hxy_lt : x < y generalizing x y
  · exact (this y hy x hx hxy.symm (lt_of_le_of_ne (le_of_not_gt hxy_lt) hxy.symm)).symm
  rw [colexGraph_adj_iff_pair_mem]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  set b := S.max' hSne
  have hbS : b ∈ S := S.max'_mem hSne
  have hS'ne : (S.erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hbS, hS.2]
    omega
  set a := (S.erase b).max' hS'ne
  have ha_er : a ∈ S.erase b := (S.erase b).max'_mem hS'ne
  have haS : a ∈ S := Finset.mem_of_mem_erase ha_er
  have hab_ne : a ≠ b := Finset.ne_of_mem_erase ha_er
  have hab_lt : a < b := lt_of_le_of_ne (S.le_max' a haS) hab_ne
  have hab_mem : ({a, b} : Finset (Fin n)) ∈ colexInitSeg n 2 m :=
    (colexGraph_adj_iff_pair_mem.mp (hS.1 haS hbS hab_ne))
  have hy_le_b : y ≤ b :=
    Finset.Colex.forall_le_mono hlt.le (fun z hz ↦ S.le_max' z hz) y hy
  have hpair_le :
      toColex ({x, y} : Finset (Fin n)) ≤ toColex ({a, b} : Finset (Fin n)) := by
    rcases hy_le_b.lt_or_eq with hyb | rfl
    · exact ((toColex_pair_lt_iff hxy_lt hab_lt).mpr (Or.inl hyb)).le
    · have hsubT : ({b} : Finset (Fin n)) ⊆ T := Finset.singleton_subset_iff.mpr hy
      have hsubS : ({b} : Finset (Fin n)) ⊆ S := Finset.singleton_subset_iff.mpr hbS
      have her_lt : toColex (T.erase b) < toColex (S.erase b) := by
        rw [← Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_singleton_eq_erase]
        exact (Finset.Colex.toColex_sdiff_lt_toColex_sdiff hsubT hsubS).mpr hlt
      have hx_er : x ∈ T.erase b := Finset.mem_erase.mpr ⟨hxy_lt.ne, hx⟩
      have hx_le_a : x ≤ a :=
        Finset.Colex.forall_le_mono her_lt.le (fun z hz ↦ (S.erase b).le_max' z hz) x hx_er
      rcases hx_le_a.lt_or_eq with hxa | rfl
      · exact ((toColex_pair_lt_iff hxy_lt hab_lt).mpr (Or.inr ⟨rfl, hxa⟩)).le
      · exact le_rfl
  rcases hpair_le.eq_or_lt with heq | hlt_pair
  · rwa [toColex_inj.mp heq]
  · exact (isInitSeg_colexInitSeg n 2 m).2 hab_mem ⟨hlt_pair, Finset.card_pair hxy⟩

/-- Kruskal–Katona clique extremality on `Fin n`: for every simple graph `G` on `Fin n` with at most
`m` edges and every `r : ℕ`, `#(G.cliqueFinset r) ≤ #((colexGraph n m).cliqueFinset r)`. -/
theorem card_cliqueFinset_le_colexGraph_fin {n m : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hm : #G.edgeFinset ≤ m) (r : ℕ) :
    #(G.cliqueFinset r) ≤ #((colexGraph n m).cliqueFinset r) := by
  rcases r with _ | _ | r'
  · have h0 : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.cliqueFinset 0 = {∅} := by
      intro H _; ext s; simp
    rw [h0 G, h0 (colexGraph n m)]
  · have h1 : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.cliqueFinset 1 = Finset.univ.image singleton := by
      intro H _; ext s; simp [eq_comm]
    rw [h1 G, h1 (colexGraph n m)]
  · set r := r' + 2
    have hr : 2 ≤ r := Nat.le_add_left 2 r'
    rcases le_or_gt (n.choose 2) m with hm_big | hm_lt
    · have hle : G ≤ colexGraph n m := colexGraph_of_choose_two_le hm_big ▸ le_top
      exact Finset.card_le_card (SimpleGraph.cliqueFinset_mono _ hle)
    · by_contra! hgt
      set 𝒞₀ := (colexGraph n m).cliqueFinset r
      set k := #𝒞₀
      have hk_le_G : k + 1 ≤ #(G.cliqueFinset r) := hgt
      have hG_le_choose : #(G.cliqueFinset r) ≤ n.choose r := by
        simpa [Fintype.card_fin] using G.card_cliqueFinset_le (n := r)
      have hk_le_choose : k + 1 ≤ n.choose r := hk_le_G.trans hG_le_choose
      set 𝒞 := colexInitSeg n r (k + 1)
      have h𝒞_card : #𝒞 = k + 1 := card_colexInitSeg_of_le hk_le_choose
      have h𝒞_not_sub : ¬ (𝒞 ⊆ 𝒞₀) := fun hsub ↦ by
        have := Finset.card_le_card hsub
        omega
      obtain ⟨T, hT𝒞, hT_not_𝒞₀⟩ := Finset.not_subset.mp h𝒞_not_sub
      have hTr : #T = r := (mem_colexInitSeg.mp hT𝒞).1
      have hT_not_cl : ¬ (colexGraph n m).IsClique T := fun hcl ↦
        hT_not_𝒞₀ (SimpleGraph.mem_cliqueFinset_iff.mpr ⟨hcl, hTr⟩)
      rw [SimpleGraph.isClique_iff, Set.Pairwise] at hT_not_cl
      push Not at hT_not_cl
      obtain ⟨x, hxT, y, hyT, hxy, hnot_adj⟩ := hT_not_cl
      have he₀_notMem : ({x, y} : Finset (Fin n)) ∉ colexInitSeg n 2 m :=
        mt colexGraph_adj_iff_pair_mem.mpr hnot_adj
      set e₀ : Finset (Fin n) := {x, y}
      have he₀_sub : e₀ ⊆ T :=
        Finset.insert_subset_iff.mpr ⟨hxT, Finset.singleton_subset_iff.mpr hyT⟩
      have he₀_card : #e₀ = 2 := Finset.card_pair hxy
      have he₀_shadow : e₀ ∈ ∂^[r - 2] 𝒞 := by
        rw [Finset.mem_shadow_iterate_iff_exists_sdiff]
        refine ⟨T, hT𝒞, he₀_sub, ?_⟩
        rw [Finset.card_sdiff_of_subset he₀_sub, hTr, he₀_card]
      have hsh_init : Finset.Colex.IsInitSeg (∂^[r - 2] 𝒞) 2 := by
        have h := isInitSeg_shadow_iterate (k := r - 2) (isInitSeg_colexInitSeg n r (k + 1))
        rwa [Nat.sub_sub_self hr] at h
      have hssub : colexInitSeg n 2 m ⊂ ∂^[r - 2] 𝒞 := by
        rcases hsh_init.total (isInitSeg_colexInitSeg n 2 m) with hsub | hsup
        · exact (he₀_notMem (hsub he₀_shadow)).elim
        · exact hsup.ssubset_of_ne fun heq ↦ he₀_notMem (heq ▸ he₀_shadow)
      have hm_lt_sh : m < #(∂^[r - 2] 𝒞) := by
        have hc := Finset.card_lt_card hssub
        rwa [card_colexInitSeg_of_le hm_lt.le] at hc
      have hG_sized : (G.cliqueFinset r : Set (Finset (Fin n))).Sized r :=
        fun S hS ↦ (SimpleGraph.mem_cliqueFinset_iff.mp hS).card_eq
      have hkk : #(∂^[r - 2] 𝒞) ≤ #(∂^[r - 2] (G.cliqueFinset r)) :=
        Finset.iterated_kk hG_sized (h𝒞_card ▸ hk_le_G) (isInitSeg_colexInitSeg n r (k + 1))
      have hsh_le_edges : #(∂^[r - 2] (G.cliqueFinset r)) ≤ #G.edgeFinset := by
        rw [← card_cliqueFinset_two G]
        exact Finset.card_le_card (shadow_iterate_cliqueFinset_subset_two G hr)
      omega

/-- Kruskal–Katona clique extremality for arbitrary finite simple graphs: if `G` is a simple graph
on `n` vertices with `#G.edgeFinset ≤ m`, then for every `r : ℕ`,
`#(G.cliqueFinset r) ≤ #((colexGraph n m).cliqueFinset r)`. -/
theorem card_cliqueFinset_le_colexGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset ≤ m) (r : ℕ) :
    #(G.cliqueFinset r) ≤ #((colexGraph n m).cliqueFinset r) := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  have hm' : #(G.map e.toEmbedding).edgeFinset ≤ m := by
    rwa [SimpleGraph.card_edgeFinset_map]
  have hcl : #(G.cliqueFinset r) = #((G.map e).cliqueFinset r) := by
    rw [SimpleGraph.cliqueFinset_map_of_equiv, Finset.card_map]
  rw [hcl]
  exact card_cliqueFinset_le_colexGraph_fin (G.map e) hm' r

/-! ### 5. Fixed-size clique and independent-set bounds and sharpness -/

/-- Generalized Hanani–Erdős clique bound (`2 ≤ r`, `#G.edgeFinset ≤ m`): if `m = s.choose 2 + t`
with `0 < t ≤ s`, then any finite simple graph `G` with `#G.edgeFinset ≤ m` has at most
`s.choose r + t.choose (r - 1)` cliques of size `r`. -/
theorem card_cliqueFinset_le_choose_add_choose_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m r s t : ℕ} (hm : #G.edgeFinset ≤ m)
    (hr : 2 ≤ r) (hdecomp : m = s.choose 2 + t) (ht_pos : 0 < t) (hts : t ≤ s) :
    #(G.cliqueFinset r) ≤ s.choose r + t.choose (r - 1) := by
  set n := Fintype.card V
  rcases le_or_gt m (n.choose 2) with hmn | hnm
  · calc
      #(G.cliqueFinset r) ≤ #((colexGraph n m).cliqueFinset r) :=
        card_cliqueFinset_le_colexGraph G rfl hm r
      _ = s.choose r + t.choose (r - 1) :=
        card_cliqueFinset_colexGraph_of_decomp hr hdecomp ht_pos hts hmn
  · have hns : n ≤ s := by
      by_contra! hsn
      have hle : (s + 1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hsn
      have hsucc : (s + 1).choose 2 = s.choose 2 + s := by
        simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ s 1
      omega
    exact (G.card_cliqueFinset_le (n := r)).trans
      ((Nat.choose_le_choose r hns).trans (Nat.le_add_right _ _))

/-- Hanani–Erdős upper bound on fixed-size cliques: for any finite simple graph `G` on `m` edges,
any `r ≥ 3`, and natural numbers `s, t` satisfying `m = s.choose 2 + t` with `0 < t ≤ s`, the
number of `r`-cliques in `G` is at most `s.choose r + t.choose (r - 1)`. -/
theorem card_cliqueFinset_le_choose_add_choose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m r s t : ℕ} (hm : #G.edgeFinset = m)
    (hr : 3 ≤ r) (hdecomp : m = s.choose 2 + t) (ht_pos : 0 < t) (hts : t ≤ s) :
    #(G.cliqueFinset r) ≤ s.choose r + t.choose (r - 1) :=
  card_cliqueFinset_le_choose_add_choose_of_two_le G hm.le (by omega) hdecomp ht_pos hts

/-- Sharpness of the Hanani–Erdős clique bound: whenever `m ≤ n.choose 2`, `2 ≤ r`, and
`m = s.choose 2 + t` with `0 < t ≤ s`, `colexGraph n m` has `m` edges and achieves equality
`#((colexGraph n m).cliqueFinset r) = s.choose r + t.choose (r - 1)`. -/
theorem card_edgeFinset_and_cliqueFinset_colexGraph {n m r s t : ℕ} (hm : m ≤ n.choose 2)
    (hr : 2 ≤ r) (hdecomp : m = s.choose 2 + t) (ht_pos : 0 < t) (hts : t ≤ s) :
    #(colexGraph n m).edgeFinset = m ∧
      #((colexGraph n m).cliqueFinset r) = s.choose r + t.choose (r - 1) :=
  ⟨card_edgeFinset_colexGraph_of_le hm,
    card_cliqueFinset_colexGraph_of_decomp hr hdecomp ht_pos hts hm⟩

/-- The `r`-independent sets of a finite simple graph `G` coincide with the `r`-cliques of its
complement `Gᶜ`. -/
theorem indepSetFinset_eq_cliqueFinset_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    G.indepSetFinset r = Gᶜ.cliqueFinset r := by ext s; simp

/-- The `r`-independent sets of `Gᶜ` coincide with the `r`-cliques of `G`. -/
@[simp]
theorem indepSetFinset_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    Gᶜ.indepSetFinset r = G.cliqueFinset r := by ext s; simp

/-- Complementation identity for independent-set counts:
`#(G.indepSetFinset r) = #(Gᶜ.cliqueFinset r)`. -/
theorem card_indepSetFinset_eq_card_cliqueFinset_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    #(G.indepSetFinset r) = #(Gᶜ.cliqueFinset r) := by rw [indepSetFinset_eq_cliqueFinset_compl]

/-- The edge finset of the complement `Gᶜ` is the set difference
`(⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset`. -/
theorem edgeFinset_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
  ext e; induction e using Sym2.ind with | _ u v => simp [SimpleGraph.mem_edgeSet]

/-- Number of edges in the complement graph:
`#Gᶜ.edgeFinset = (Fintype.card V).choose 2 - #G.edgeFinset`. -/
theorem card_edgeFinset_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #Gᶜ.edgeFinset = (Fintype.card V).choose 2 - #G.edgeFinset := by
  rw [edgeFinset_compl, Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono le_top),
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

/-- Complementation extremality for independent sets: for any simple graph `G` on `n` vertices with
`m ≤ #G.edgeFinset` and every `r : ℕ`,
`#(G.indepSetFinset r) ≤ #((colexGraph n (n.choose 2 - m)).cliqueFinset r)`. -/
theorem card_indepSetFinset_le_colexGraph_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n)
    (hm : m ≤ #G.edgeFinset) (r : ℕ) :
    #(G.indepSetFinset r) ≤ #((colexGraph n (n.choose 2 - m)).cliqueFinset r) := by
  rw [card_indepSetFinset_eq_card_cliqueFinset_compl]
  refine card_cliqueFinset_le_colexGraph Gᶜ hn ?_ r
  rw [card_edgeFinset_compl, hn]
  exact Nat.sub_le_sub_left hm (n.choose 2)

/-- Generalized fixed-size independent-set upper bound (`2 ≤ r`, `m ≤ #G.edgeFinset`): if `G` has
`n` vertices, at least `m` edges, and `n.choose 2 - m = s.choose 2 + t` with `0 < t ≤ s`, then
`#(G.indepSetFinset r) ≤ s.choose r + t.choose (r - 1)`. -/
theorem card_indepSetFinset_le_choose_add_choose_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m r s t : ℕ} (hn : Fintype.card V = n)
    (hm : m ≤ #G.edgeFinset) (hr : 2 ≤ r) (hdecomp : n.choose 2 - m = s.choose 2 + t)
    (ht_pos : 0 < t) (hts : t ≤ s) :
    #(G.indepSetFinset r) ≤ s.choose r + t.choose (r - 1) := by
  rw [card_indepSetFinset_eq_card_cliqueFinset_compl]
  refine card_cliqueFinset_le_choose_add_choose_of_two_le Gᶜ ?_ hr hdecomp ht_pos hts
  rw [card_edgeFinset_compl, hn]
  exact Nat.sub_le_sub_left hm (n.choose 2)

/-- Fixed-size independent-set upper bound: for any finite simple graph `G` on `n` vertices and `m`
edges, any `r ≥ 3`, and natural numbers `s, t` satisfying `n.choose 2 - m = s.choose 2 + t` with
`0 < t ≤ s`, the number of independent sets of size `r` in `G` is at most
`s.choose r + t.choose (r - 1)`. -/
theorem card_indepSetFinset_le_choose_add_choose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m r s t : ℕ} (hn : Fintype.card V = n)
    (hm : #G.edgeFinset = m) (hr : 3 ≤ r) (hdecomp : n.choose 2 - m = s.choose 2 + t)
    (ht_pos : 0 < t) (hts : t ≤ s) :
    #(G.indepSetFinset r) ≤ s.choose r + t.choose (r - 1) :=
  card_indepSetFinset_le_choose_add_choose_of_two_le G hn hm.ge (by omega) hdecomp ht_pos hts

/-- Sharpness of the fixed-size independent-set bound: whenever `m ≤ n.choose 2`, `2 ≤ r`, and
`n.choose 2 - m = s.choose 2 + t` with `0 < t ≤ s`, the complement graph
`(colexGraph n (n.choose 2 - m))ᶜ` on `Fin n` has `m` edges and achieves equality
`#(((colexGraph n (n.choose 2 - m))ᶜ).indepSetFinset r) = s.choose r + t.choose (r - 1)`. -/
theorem card_edgeFinset_and_indepSetFinset_compl_colexGraph {n m r s t : ℕ} (hm : m ≤ n.choose 2)
    (hr : 2 ≤ r) (hdecomp : n.choose 2 - m = s.choose 2 + t) (ht_pos : 0 < t) (hts : t ≤ s) :
    #((colexGraph n (n.choose 2 - m))ᶜ).edgeFinset = m ∧
      #(((colexGraph n (n.choose 2 - m))ᶜ).indepSetFinset r) =
        s.choose r + t.choose (r - 1) := by
  have hsub_le : n.choose 2 - m ≤ n.choose 2 := Nat.sub_le _ _
  refine ⟨?_, ?_⟩
  · rw [card_edgeFinset_compl, Fintype.card_fin, card_edgeFinset_colexGraph_of_le hsub_le]
    omega
  · rw [indepSetFinset_compl]
    exact card_cliqueFinset_colexGraph_of_decomp hr hdecomp ht_pos hts hsub_le

/-- Concrete benchmark evaluation on `Fin 5` (`m = 4 = 3.choose 2 + 1` and its `6`-edge complement):
`colexGraph 5 4` has `4` edges and `1` triangle, while `(colexGraph 5 4)ᶜ` has `6` edges and `1`
independent set of size `3` (matching `L(5, 6)`). -/
theorem colexGraph_fin_five_four_benchmark :
    #(colexGraph 5 4).edgeFinset = 4 ∧
      #((colexGraph 5 4).cliqueFinset 3) = 1 ∧
      #((colexGraph 5 4)ᶜ).edgeFinset = 6 ∧
      #(((colexGraph 5 4)ᶜ).indepSetFinset 3) = 1 := by
  have hcl := card_edgeFinset_and_cliqueFinset_colexGraph (n := 5) (m := 4) (r := 3) (s := 3)
    (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hind := card_edgeFinset_and_indepSetFinset_compl_colexGraph (n := 5) (m := 6) (r := 3)
    (s := 3) (t := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsub : (5 : ℕ).choose 2 - 6 = 4 := by decide
  have hrhs : (3 : ℕ).choose 3 + (1 : ℕ).choose 2 = 1 := by decide
  rw [hsub] at hind
  rw [hrhs] at hcl hind
  exact ⟨hcl.1, hcl.2, hind.1, hind.2⟩

end Papers.arxiv_2106_15668
