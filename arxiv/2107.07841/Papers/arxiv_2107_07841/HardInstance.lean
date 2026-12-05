module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, "On
   Two-Pass Streaming Algorithms for Maximum Bipartite Matching", arXiv:2107.07841,
   https://arxiv.org/abs/2107.07841. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07841.Defs
public import Papers.arxiv_2107_07841.AlgorithmAnalysis
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event

/-!
# Hard Input Instance and Interval Concentration (Section 4.2)

This module formalizes Section 4.2 of Konrad and Naidu (arXiv:2107.07841):
- The hard bipartite input instance `G = (A_in ∪ A_out, B_in ∪ B_out, M ∪ E_L ∪ E_R)` and stream
  `π` of Figure `fig:hard-instance` (main.tex:558–581).
- Claim `claim:opt` (`hard_instance_interval_concentration`, main.tex:594–602): simultaneous
  concentration of all interval counts `|{a_in^k b_in^k ∈ M' | i ≤ k ≤ j}|` via Hoeffding's
  inequality and a union bound.
-/

namespace Papers.arxiv_2107_07841

public section

/-! ### 1. Hard Input Instance (`fig:hard-instance`, main.tex:558–581) -/

section HardInstance

/-- One side of the hard instance graph of Figure `fig:hard-instance`: `Sum.inl i` represents
`a_in^{i+1}` (or `b_in^{i+1}`) and `Sum.inr i` represents `a_out^{i+1}` (or `b_out^{i+1}`). -/
abbrev HardVert (N : ℕ) : Type := Fin N ⊕ Fin N

/-- The first-pass perfect matching `M = { a_in^i b_in^i : 1 ≤ i ≤ N }`. -/
@[expose]
def hardInstanceM (N : ℕ) : Finset (HardVert N × HardVert N) :=
  Finset.univ.image fun i : Fin N => (Sum.inl i, Sum.inl i)

/-- The semi-complete left edge set `E_L = { a_in^i b_out^j : i ≥ j }`. -/
@[expose]
def hardInstanceEL (N : ℕ) : Finset (HardVert N × HardVert N) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin N × Fin N => p.2 ≤ p.1).image
    fun p => (Sum.inl p.1, Sum.inr p.2)

/-- The semi-complete right edge set `E_R = { a_out^i b_in^j : i ≥ j }`. -/
@[expose]
def hardInstanceER (N : ℕ) : Finset (HardVert N × HardVert N) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin N × Fin N => p.2 ≤ p.1).image
    fun p => (Sum.inr p.1, Sum.inl p.2)

/-- The hard instance bipartite graph `G = (A_in ∪ A_out, B_in ∪ B_out, M ∪ E_L ∪ E_R)` on
`4 N` vertices (Figure `fig:hard-instance`, main.tex:566). -/
@[expose]
def hardInstanceGraph (N : ℕ) : BipartiteGraph (HardVert N) (HardVert N) :=
  ⟨hardInstanceM N ∪ hardInstanceEL N ∪ hardInstanceER N⟩

/-- Stream of `M` arriving first in `π`. -/
@[expose]
def hardInstanceStreamM (N : ℕ) : List (HardVert N × HardVert N) :=
  (List.finRange N).map fun i => (Sum.inl i, Sum.inl i)

/-- Stream of `E_L` ordered by decreasing `i` and then increasing `j ≤ i` (main.tex:568). -/
@[expose]
def hardInstanceStreamEL (N : ℕ) : List (HardVert N × HardVert N) :=
  (List.finRange N).reverse.flatMap fun i =>
    ((List.finRange N).filter fun j => decide (j ≤ i)).map fun j => (Sum.inl i, Sum.inr j)

/-- Stream of `E_R` ordered by decreasing `i` and then increasing `j ≤ i` (main.tex:568). -/
@[expose]
def hardInstanceStreamER (N : ℕ) : List (HardVert N × HardVert N) :=
  (List.finRange N).reverse.flatMap fun i =>
    ((List.finRange N).filter fun j => decide (j ≤ i)).map fun j => (Sum.inr i, Sum.inl j)

/-- The full edge stream `π = π_M ++ π_{E_L} ++ π_{E_R}` of Figure `fig:hard-instance`. -/
@[expose]
def hardInstanceStream (N : ℕ) : List (HardVert N × HardVert N) :=
  hardInstanceStreamM N ++ hardInstanceStreamEL N ++ hardInstanceStreamER N

/-- Three-phase decomposition of `hardInstanceStream N`. -/
theorem hardInstanceStream_eq (N : ℕ) :
    hardInstanceStream N =
      hardInstanceStreamM N ++ hardInstanceStreamEL N ++ hardInstanceStreamER N :=
  rfl

/-- Explicit `flatMap` formula for `hardInstanceStreamEL N`. -/
theorem hardInstanceStreamEL_eq (N : ℕ) :
    hardInstanceStreamEL N =
      (List.finRange N).reverse.flatMap fun i =>
        ((List.finRange N).filter (fun j => decide (j ≤ i))).map fun j => (Sum.inl i, Sum.inr j) :=
  rfl

/-- Explicit `flatMap` formula for `hardInstanceStreamER N`. -/
theorem hardInstanceStreamER_eq (N : ℕ) :
    hardInstanceStreamER N =
      (List.finRange N).reverse.flatMap fun i =>
        ((List.finRange N).filter (fun j => decide (j ≤ i))).map fun j => (Sum.inr i, Sum.inl j) :=
  rfl

/-- Total number of vertices of `hardInstanceGraph N` is `4 * N` (main.tex:566). -/
theorem hardInstance_vertex_card (N : ℕ) :
    Fintype.card (HardVert N) + Fintype.card (HardVert N) = 4 * N := by
  simp only [HardVert, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Cardinality of `hardInstanceM N` is `N`. -/
theorem card_hardInstanceM (N : ℕ) : (hardInstanceM N).card = N := by
  unfold hardInstanceM
  rw [Finset.card_image_of_injective _ (fun i j h => by
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact h.1)]
  simp

/-- Left vertices of `hardInstanceM N` are precisely `Sum.inl i`. -/
theorem mem_leftVerts_hardInstanceM {N : ℕ} {a : HardVert N} :
    a ∈ BipartiteGraph.leftVerts (hardInstanceM N) ↔ ∃ i : Fin N, a = Sum.inl i := by
  rw [BipartiteGraph.mem_leftVerts_iff]
  simp only [hardInstanceM, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨_, i, rfl, _⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨Sum.inl i, i, rfl, rfl⟩

/-- Right vertices of `hardInstanceM N` are precisely `Sum.inl j`. -/
theorem mem_rightVerts_hardInstanceM {N : ℕ} {b : HardVert N} :
    b ∈ BipartiteGraph.rightVerts (hardInstanceM N) ↔ ∃ j : Fin N, b = Sum.inl j := by
  rw [BipartiteGraph.mem_rightVerts_iff]
  simp only [hardInstanceM, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨_, j, _, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨Sum.inl j, j, rfl, rfl⟩

private theorem nodup_hardInstanceStreamEL (N : ℕ) : (hardInstanceStreamEL N).Nodup := by
  unfold hardInstanceStreamEL
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine ((List.nodup_finRange N).filter _).map ?_
    intro j₁ j₂ h
    simp only [Prod.mk.injEq, Sum.inr.injEq] at h
    exact h.2
  · refine ((List.nodup_finRange N).reverse).imp_of_mem ?_
    intro i₁ i₂ _ _ hne e h₁ h₂
    rcases List.mem_map.mp h₁ with ⟨j₁, _, rfl⟩
    rcases List.mem_map.mp h₂ with ⟨j₂, _, hEq⟩
    simp only [Prod.mk.injEq, Sum.inl.injEq] at hEq
    exact hne hEq.1

private theorem nodup_hardInstanceStreamER (N : ℕ) : (hardInstanceStreamER N).Nodup := by
  unfold hardInstanceStreamER
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine ((List.nodup_finRange N).filter _).map ?_
    intro j₁ j₂ h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact h.2
  · refine ((List.nodup_finRange N).reverse).imp_of_mem ?_
    intro i₁ i₂ _ _ hne e h₁ h₂
    rcases List.mem_map.mp h₁ with ⟨j₁, _, rfl⟩
    rcases List.mem_map.mp h₂ with ⟨j₂, _, hEq⟩
    simp only [Prod.mk.injEq, Sum.inr.injEq] at hEq
    exact hne hEq.1

theorem mem_hardInstanceStreamM {N : ℕ} {e : HardVert N × HardVert N} :
    e ∈ hardInstanceStreamM N ↔ e ∈ hardInstanceM N := by
  simp [hardInstanceStreamM, hardInstanceM]

theorem mem_hardInstanceStreamEL {N : ℕ} {e : HardVert N × HardVert N} :
    e ∈ hardInstanceStreamEL N ↔ e ∈ hardInstanceEL N := by
  simp only [hardInstanceStreamEL, hardInstanceEL, List.mem_flatMap, List.mem_reverse,
    List.mem_finRange, true_and, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Prod.exists]

theorem mem_hardInstanceStreamER {N : ℕ} {e : HardVert N × HardVert N} :
    e ∈ hardInstanceStreamER N ↔ e ∈ hardInstanceER N := by
  simp only [hardInstanceStreamER, hardInstanceER, List.mem_flatMap, List.mem_reverse,
    List.mem_finRange, true_and, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Prod.exists]

/-- `hardInstanceStream N` is a valid duplicate-free edge stream of `hardInstanceGraph N`. -/
theorem isEdgeStream_hardInstance (N : ℕ) :
    IsEdgeStream (hardInstanceGraph N) (hardInstanceStream N) := by
  rw [isEdgeStream_iff]
  refine ⟨?_, fun e => ?_⟩
  · unfold hardInstanceStream
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, nodup_hardInstanceStreamEL N, ?_⟩, nodup_hardInstanceStreamER N, ?_⟩
    · refine (List.nodup_finRange N).map fun i j h => ?_
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact h.1
    · intro e₁ h₁ e₂ h₂ hEq
      subst hEq
      rw [mem_hardInstanceStreamM] at h₁
      rw [mem_hardInstanceStreamEL] at h₂
      rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨⟨i', j'⟩, _, hEq'⟩
      exact Sum.inr_ne_inl (congrArg Prod.snd hEq')
    · intro e₁ h₁ e₂ h₂ hEq
      subst hEq
      rw [mem_hardInstanceStreamER] at h₂
      rcases Finset.mem_image.mp h₂ with ⟨⟨i', j'⟩, _, hEq'⟩
      rcases List.mem_append.mp h₁ with hM | hL
      · rw [mem_hardInstanceStreamM] at hM
        rcases Finset.mem_image.mp hM with ⟨i, _, rfl⟩
        exact Sum.inr_ne_inl (congrArg Prod.fst hEq')
      · rw [mem_hardInstanceStreamEL] at hL
        rcases Finset.mem_image.mp hL with ⟨⟨i, j⟩, _, rfl⟩
        exact Sum.inr_ne_inl (congrArg Prod.fst hEq')
  · simp only [hardInstanceStream, hardInstanceGraph, List.mem_append, Finset.mem_union,
      mem_hardInstanceStreamM, mem_hardInstanceStreamEL, mem_hardInstanceStreamER]

/-- Running Algorithm 1 (`Greedy`) on `hardInstanceStream N` returns `hardInstanceM N`
(main.tex:581). -/
theorem greedyMatching_hardInstance (N : ℕ) :
    greedyMatching (hardInstanceStream N) = hardInstanceM N := by
  have hMstep : ∀ (L : List (Fin N)) (S : Finset (HardVert N × HardVert N)),
      (∀ i ∈ L, Sum.inl i ∉ BipartiteGraph.leftVerts S ∧
        Sum.inl i ∉ BipartiteGraph.rightVerts S) →
      L.Nodup →
      (L.map fun i => (Sum.inl i, Sum.inl i)).foldl greedyStep S =
        S ∪ L.toFinset.image (fun i => (Sum.inl i, Sum.inl i)) := by
    intro L
    induction L with
    | nil => intro S _ _; simp
    | cons i rest ih =>
      intro S hfree hnod
      rw [List.nodup_cons] at hnod
      have hi := hfree i List.mem_cons_self
      rw [List.map_cons, List.foldl_cons]
      have hacc : greedyStep S (Sum.inl i, Sum.inl i) = insert (Sum.inl i, Sum.inl i) S :=
        greedyStep_of_notMem hi.1 hi.2
      rw [hacc, ih (insert (Sum.inl i, Sum.inl i) S)]
      · ext e
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, List.toFinset_cons,
          Finset.mem_insert]
        constructor
        · rintro ((rfl | hS) | ⟨j, hj, rfl⟩)
          · exact Or.inr ⟨i, Or.inl rfl, rfl⟩
          · exact Or.inl hS
          · exact Or.inr ⟨j, Or.inr hj, rfl⟩
        · rintro (hS | ⟨j, rfl | hj, rfl⟩)
          · exact Or.inl (Or.inr hS)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨j, hj, rfl⟩
      · intro j hj
        have hne : j ≠ i := fun h => hnod.1 (h ▸ hj)
        have hjfree := hfree j (List.mem_cons_of_mem i hj)
        constructor
        · intro hmem
          obtain ⟨b, hb⟩ := BipartiteGraph.mem_leftVerts_iff.mp hmem
          rcases Finset.mem_insert.mp hb with hEq | hIn
          · exact hne (Sum.inl.inj (congrArg Prod.fst hEq))
          · exact hjfree.1 (BipartiteGraph.mem_leftVerts_iff.mpr ⟨b, hIn⟩)
        · intro hmem
          obtain ⟨a, ha⟩ := BipartiteGraph.mem_rightVerts_iff.mp hmem
          rcases Finset.mem_insert.mp ha with hEq | hIn
          · exact hne (Sum.inl.inj (congrArg Prod.snd hEq))
          · exact hjfree.2 (BipartiteGraph.mem_rightVerts_iff.mpr ⟨a, hIn⟩)
      · exact hnod.2
  have hnoop : ∀ (L : List (HardVert N × HardVert N)),
      (∀ e ∈ L, e.1 ∈ BipartiteGraph.leftVerts (hardInstanceM N) ∨
        e.2 ∈ BipartiteGraph.rightVerts (hardInstanceM N)) →
      L.foldl greedyStep (hardInstanceM N) = hardInstanceM N := by
    intro L hL
    induction L with
    | nil => rfl
    | cons e rest ih =>
      rw [List.foldl_cons]
      have hrej : greedyStep (hardInstanceM N) e = hardInstanceM N := by
        rcases hL e List.mem_cons_self with h1 | h2
        · exact greedyStep_of_mem_left h1
        · exact greedyStep_of_mem_right h2
      rw [hrej]
      exact ih fun x hx => hL x (List.mem_cons_of_mem e hx)
  rw [greedyMatching_eq_foldl, hardInstanceStream_eq, List.foldl_append, List.foldl_append]
  have h1 : (hardInstanceStreamM N).foldl greedyStep ∅ = hardInstanceM N := by
    unfold hardInstanceStreamM
    rw [hMstep (List.finRange N) ∅ (fun _ _ => by simp [BipartiteGraph.leftVerts_empty,
      BipartiteGraph.rightVerts_empty]) (List.nodup_finRange N)]
    ext e
    simp [hardInstanceM]
  rw [h1]
  have h2 : (hardInstanceStreamEL N).foldl greedyStep (hardInstanceM N) = hardInstanceM N := by
    refine hnoop _ fun e he => Or.inl ?_
    rcases Finset.mem_image.mp (mem_hardInstanceStreamEL.mp he) with ⟨⟨i, j⟩, _, rfl⟩
    exact mem_leftVerts_hardInstanceM.mpr ⟨i, rfl⟩
  rw [h2]
  refine hnoop _ fun e he => Or.inr ?_
  rcases Finset.mem_image.mp (mem_hardInstanceStreamER.mp he) with ⟨⟨i, j⟩, _, rfl⟩
  exact mem_rightVerts_hardInstanceM.mpr ⟨j, rfl⟩

/-- `hardInstanceM N` is a maximal matching in `hardInstanceGraph N` (main.tex:581). -/
theorem isMaximalMatching_hardInstanceM (N : ℕ) :
    (hardInstanceGraph N).IsMaximalMatching (hardInstanceM N) := by
  rw [← greedyMatching_hardInstance N]
  exact isMaximalMatching_greedyMatching (isEdgeStream_hardInstance N)

/-- The matching number of `hardInstanceGraph N` is `2 * N`, achieved by the perfect matching
`M^*_L ∪ M^*_R = {(a_in^i, b_out^i)} ∪ {(a_out^i, b_in^i)}` (main.tex:581). -/
theorem matchingNumber_hardInstance (N : ℕ) :
    (hardInstanceGraph N).matchingNumber = 2 * N := by
  apply le_antisymm
  · obtain ⟨Mstar, hMstar, hcard⟩ := (hardInstanceGraph N).exists_maximum_matching
    rw [← hcard, ← hMstar.card_leftVerts]
    calc (BipartiteGraph.leftVerts Mstar).card
        ≤ (Finset.univ : Finset (HardVert N)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * N := by
          simp only [Finset.card_univ, HardVert, Fintype.card_sum, Fintype.card_fin]
          omega
  · let ML : Finset (HardVert N × HardVert N) :=
      Finset.univ.image fun i : Fin N => (Sum.inl i, Sum.inr i)
    let MR : Finset (HardVert N × HardVert N) :=
      Finset.univ.image fun i : Fin N => (Sum.inr i, Sum.inl i)
    have hML_card : ML.card = N := by
      rw [Finset.card_image_of_injective _ (fun i j h => by
        simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact h.1)]
      simp
    have hMR_card : MR.card = N := by
      rw [Finset.card_image_of_injective _ (fun i j h => by
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact h.1)]
      simp
    have hdisj : Disjoint ML MR := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, hEq⟩
      exact Sum.inr_ne_inl (congrArg Prod.fst hEq)
    have hmatch : (hardInstanceGraph N).IsMatching (ML ∪ MR) := by
      rw [BipartiteGraph.isMatching_iff]
      refine ⟨fun e he => ?_, ?_, ?_⟩
      · rcases Finset.mem_union.mp he with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(i, i),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩))
        · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, i),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)
      · intro e₁ h₁ e₂ h₂ ha
        rcases Finset.mem_union.mp h₁ with h₁ | h₁ <;>
          rcases Finset.mem_union.mp h₂ with h₂ | h₂
        · rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
          have : i = j := Sum.inl.inj ha; subst this; rfl
        · rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
          exact absurd ha Sum.inl_ne_inr
        · rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
          exact absurd ha Sum.inr_ne_inl
        · rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
          have : i = j := Sum.inr.inj ha; subst this; rfl
      · intro e₁ h₁ e₂ h₂ hb
        rcases Finset.mem_union.mp h₁ with h₁ | h₁ <;>
          rcases Finset.mem_union.mp h₂ with h₂ | h₂
        · rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
          have : i = j := Sum.inr.inj hb; subst this; rfl
        · rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
          exact absurd hb Sum.inr_ne_inl
        · rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
          exact absurd hb Sum.inl_ne_inr
        · rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
          have : i = j := Sum.inl.inj hb; subst this; rfl
    calc 2 * N = (ML ∪ MR).card := by
          rw [Finset.card_union_of_disjoint hdisj, hML_card, hMR_card]; omega
      _ ≤ (hardInstanceGraph N).matchingNumber := hmatch.card_le_matchingNumber

/-- Canonical bijection between `Fin N` and the matching edges `{e // e ∈ hardInstanceM N}`. -/
@[expose]
def hardMEquiv (N : ℕ) : Fin N ≃ {e : HardVert N × HardVert N // e ∈ hardInstanceM N} where
  toFun i := ⟨(Sum.inl i, Sum.inl i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  invFun e := match e.1.1 with | Sum.inl i => i | Sum.inr i => i
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨p, hp⟩
    rcases Finset.mem_image.mp hp with ⟨i, _, hEq⟩
    subst hEq
    rfl

/-- Count `|{ a_in^k b_in^k ∈ M' : i ≤ k ≤ j }|` of subsampled matching edges in the interval
`[i, j]` (Claim `claim:opt`, main.tex:597). -/
@[expose]
def hardIntervalCount {N : ℕ} (M' : Finset (HardVert N × HardVert N)) (i j : Fin N) : ℕ :=
  (Finset.univ.filter fun k : Fin N => i ≤ k ∧ k ≤ j ∧ (Sum.inl k, Sum.inl k) ∈ M').card

end HardInstance

/-! ### 2. Claim `claim:opt`: Simultaneous Interval Concentration (main.tex:594–602) -/

section IntervalConcentration

private theorem finset_toOuterMeasure_biUnion_le {α ι : Type*}
    (P : PMF α) (s : Finset ι) (f : ι → Set α) :
    P.toOuterMeasure (⋃ x ∈ s, f x) ≤ ∑ x ∈ s, P.toOuterMeasure (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hEq : (⋃ x ∈ insert a t, f x) = f a ∪ ⋃ x ∈ t, f x := by
      ext y; simp
    rw [hEq]
    exact (MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl ih)

private theorem card_fin_interval {N : ℕ} {i j : Fin N} (hij : i ≤ j) :
    (Finset.univ.filter fun k : Fin N => i ≤ k ∧ k ≤ j).card = j.val - i.val + 1 := by
  have hbij : (Finset.univ.filter fun k : Fin N => i ≤ k ∧ k ≤ j).card =
      (Finset.Icc i.val j.val).card := by
    refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, hk.2⟩
    · intro k₁ _ k₂ _ hEq; exact Fin.ext hEq
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      refine ⟨⟨n, lt_of_le_of_lt hn.2 j.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hn.1, hn.2⟩
  rw [hbij, Nat.card_Icc]
  omega

/-- **Claim (`claim:opt`, main.tex:594–602)**: Under independent Bernoulli(`p`) subsampling
`M' ⊆ hardInstanceM N` with `N ≥ 1`, with probability at least `1 - 2 * N ^ (-16)`, every pair
`i ≤ j` in `Fin N` simultaneously satisfies
`|hardIntervalCount M' i j - p * (j - i + 1)| ≤ 3 * √(N * ln N)`
(and hence `|hardIntervalCount M' i j - p * (j - i)| ≤ 3 * √(N * ln N) + 1`). -/
theorem hard_instance_interval_concentration {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    1 - 2 * ((N : ℝ) ^ (16 : ℕ))⁻¹ ≤
      ((subsamplePMF {e : HardVert N × HardVert N // e ∈ hardInstanceM N} p hp0 hp1).toOuterMeasure
        {mask | ∀ i j : Fin N, i ≤ j →
          |(hardIntervalCount (subsampleEdges (hardInstanceM N) mask) i j : ℝ) -
            p * ((j.val - i.val + 1 : ℕ) : ℝ)| ≤
            3 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))}).toReal := by
  classical
  let P := subsamplePMF {e : HardVert N × HardVert N // e ∈ hardInstanceM N} p hp0 hp1
  by_cases hN2 : 2 ≤ N
  · have hN_pos : (0 : ℝ) < N := by positivity
    have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
    set δ := 3 * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))
    have hδ_nn : 0 ≤ δ := by positivity
    let badPair : Fin N × Fin N →
        Set ({e : HardVert N × HardVert N // e ∈ hardInstanceM N} → Bool) := fun q =>
      {mask | δ < |(hardIntervalCount (subsampleEdges (hardInstanceM N) mask) q.1 q.2 : ℝ) -
        p * ((q.2.val - q.1.val + 1 : ℕ) : ℝ)|}
    have hpair_le : ∀ q : Fin N × Fin N, q.1 ≤ q.2 →
        (P.toOuterMeasure (badPair q)).toReal ≤ 2 * ((N : ℝ) ^ (18 : ℕ))⁻¹ := by
      intro ⟨i, j⟩ hij
      let score : {e : HardVert N × HardVert N // e ∈ hardInstanceM N} → Bool → ℝ :=
        fun e b =>
          if b = true ∧ ∃ k : Fin N, i ≤ k ∧ k ≤ j ∧ e.1 = (Sum.inl k, Sum.inl k) then 1 else 0
      have hscore : ∀ e b, b ∈ (bernoulliPMF p hp0 hp1).support →
          score e b ∈ Set.Icc (0 : ℝ) 1 := fun e b _ => by
        dsimp only [score]; split_ifs <;> simp
      have hsum_eq : ∀ mask : {e : HardVert N × HardVert N // e ∈ hardInstanceM N} → Bool,
          (∑ e, score e (mask e)) =
            (hardIntervalCount (subsampleEdges (hardInstanceM N) mask) i j : ℝ) := by
        intro mask
        have h1 : (∑ e : {e : HardVert N × HardVert N // e ∈ hardInstanceM N},
              score e (mask e)) =
            ∑ k : Fin N, score (hardMEquiv N k) (mask (hardMEquiv N k)) :=
          (Equiv.sum_comp (hardMEquiv N) fun e => score e (mask e)).symm
        rw [h1]
        have hpt : ∀ k : Fin N,
            score (hardMEquiv N k) (mask (hardMEquiv N k)) =
              if i ≤ k ∧ k ≤ j ∧ (Sum.inl k, Sum.inl k) ∈ subsampleEdges (hardInstanceM N) mask
              then (1 : ℝ) else 0 := by
          intro k
          have hmem : (Sum.inl k, Sum.inl k) ∈ subsampleEdges (hardInstanceM N) mask ↔
              mask (hardMEquiv N k) = true := by
            rw [mem_subsampleEdges_iff]
            exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨(hardMEquiv N k).2, hm⟩⟩
          have hex : (∃ k' : Fin N, i ≤ k' ∧ k' ≤ j ∧
              (hardMEquiv N k).1 = (Sum.inl k', Sum.inl k')) ↔ i ≤ k ∧ k ≤ j := by
            simp only [hardMEquiv, Equiv.coe_fn_mk, Prod.mk.injEq, Sum.inl.injEq, and_self]
            constructor
            · rintro ⟨k', hk1, hk2, rfl⟩; exact ⟨hk1, hk2⟩
            · rintro ⟨hk1, hk2⟩; exact ⟨k, hk1, hk2, rfl⟩
          dsimp only [score]
          have hiff : (mask (hardMEquiv N k) = true ∧ ∃ k' : Fin N, i ≤ k' ∧ k' ≤ j ∧
              (hardMEquiv N k).1 = (Sum.inl k', Sum.inl k')) ↔
              (i ≤ k ∧ k ≤ j ∧ (Sum.inl k, Sum.inl k) ∈ subsampleEdges (hardInstanceM N) mask) := by
            rw [hex, hmem]; tauto
          simp only [hiff]
        simp_rw [hpt]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      have hmean : (∑ e : {e : HardVert N × HardVert N // e ∈ hardInstanceM N},
            ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal * score e b) =
          p * ((j.val - i.val + 1 : ℕ) : ℝ) := by
        rw [← Equiv.sum_comp (hardMEquiv N)]
        have hinner : ∀ k : Fin N,
            (∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal * score (hardMEquiv N k) b) =
              if i ≤ k ∧ k ≤ j then p else 0 := by
          intro k
          rw [Fintype.sum_bool]
          have hex : (∃ k' : Fin N, i ≤ k' ∧ k' ≤ j ∧
              (hardMEquiv N k).1 = (Sum.inl k', Sum.inl k')) ↔ i ≤ k ∧ k ≤ j := by
            simp only [hardMEquiv, Equiv.coe_fn_mk, Prod.mk.injEq, Sum.inl.injEq, and_self]
            constructor
            · rintro ⟨k', hk1, hk2, rfl⟩; exact ⟨hk1, hk2⟩
            · rintro ⟨hk1, hk2⟩; exact ⟨k, hk1, hk2, rfl⟩
          dsimp only [score]
          by_cases hk : i ≤ k ∧ k ≤ j
          · simp [hex.mpr hk, hk]
          · have hne : ¬ (∃ k' : Fin N, i ≤ k' ∧ k' ≤ j ∧
                (hardMEquiv N k).1 = (Sum.inl k', Sum.inl k')) := fun h => hk (hex.mp h)
            simp [hne, hk]
        simp_rw [hinner]
        rw [← Finset.sum_filter, Finset.sum_const, card_fin_interval hij, nsmul_eq_mul, mul_comm]
      have hsub : badPair (i, j) ⊆ {mask | δ ≤
          |(∑ e, score e (mask e)) -
            ∑ e, ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal * score e b|} := by
        intro mask hmask
        simp only [badPair, Set.mem_ofPred_eq, hsum_eq, hmean] at hmask ⊢
        exact hmask.le
      have hmono : (P.toOuterMeasure (badPair (i, j))).toReal ≤
          (P.toOuterMeasure {mask | δ ≤
            |(∑ e, score e (mask e)) -
              ∑ e, ∑ b : Bool, (bernoulliPMF p hp0 hp1 b).toReal * score e b|}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
          (PMF.toOuterMeasure_mono P fun _ hx => hsub hx.1)
      refine hmono.trans ?_
      have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge
        (fun _ : {e : HardVert N × HardVert N // e ∈ hardInstanceM N} => bernoulliPMF p hp0 hp1)
        score zero_le_one hscore hδ_nn
      refine hhoeff.trans ?_
      have hcardN : (Fintype.card {e : HardVert N × HardVert N // e ∈ hardInstanceM N} : ℝ) =
          (N : ℝ) := by
        rw [Fintype.card_coe, card_hardInstanceM]
      have hδ_sq : δ ^ 2 = 9 * ((N : ℝ) * Real.log (N : ℝ)) := by
        dsimp only [δ]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hexp_eq : -2 * δ ^ 2 /
            ((Fintype.card {e : HardVert N × HardVert N // e ∈ hardInstanceM N} : ℝ) * 1 ^ 2) =
          -(18 * Real.log (N : ℝ)) := by
        rw [hcardN, one_pow, mul_one, hδ_sq]
        field_simp [hN_pos.ne']
        ring
      rw [hexp_eq, Real.exp_neg,
        show (18 : ℝ) * Real.log (N : ℝ) = ((18 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity)]
    let pairs : Finset (Fin N × Fin N) :=
      Finset.univ.filter fun q : Fin N × Fin N => q.1 ≤ q.2
    let good : Set ({e : HardVert N × HardVert N // e ∈ hardInstanceM N} → Bool) :=
      {mask | ∀ i j : Fin N, i ≤ j →
        |(hardIntervalCount (subsampleEdges (hardInstanceM N) mask) i j : ℝ) -
          p * ((j.val - i.val + 1 : ℕ) : ℝ)| ≤ δ}
    have hcompl_sub : goodᶜ ⊆ ⋃ q ∈ pairs, badPair q := by
      intro mask hnot
      simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hnot
      rcases hnot with ⟨i, j, hij, hgt⟩
      exact Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hgt⟩
    have hunion_enn : P.toOuterMeasure goodᶜ ≤ ∑ q ∈ pairs, P.toOuterMeasure (badPair q) :=
      (PMF.toOuterMeasure_mono P fun _ hx => hcompl_sub hx.1).trans
        (finset_toOuterMeasure_biUnion_le P pairs badPair)
    have hunionR : (P.toOuterMeasure goodᶜ).toReal ≤
        ∑ q ∈ pairs, (P.toOuterMeasure (badPair q)).toReal := by
      have hfin : (∑ q ∈ pairs, P.toOuterMeasure (badPair q)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top P _
      have h1 := (ENNReal.toReal_le_toReal
        (Cslib.Probability.PMF.toOuterMeasure_ne_top P _) hfin).mpr hunion_enn
      rwa [ENNReal.toReal_sum fun _ _ => Cslib.Probability.PMF.toOuterMeasure_ne_top P _] at h1
    have hpairs_card : (pairs.card : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
      have hle : pairs.card ≤ N * N := by
        calc pairs.card ≤ (Finset.univ : Finset (Fin N × Fin N)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = N * N := by simp
      have hleR : (pairs.card : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast hle
      linarith [sq (N : ℝ)]
    have hbad_le : (P.toOuterMeasure goodᶜ).toReal ≤ 2 * ((N : ℝ) ^ (16 : ℕ))⁻¹ := by
      calc (P.toOuterMeasure goodᶜ).toReal
          ≤ ∑ q ∈ pairs, (P.toOuterMeasure (badPair q)).toReal := hunionR
        _ ≤ ∑ _q ∈ pairs, 2 * ((N : ℝ) ^ (18 : ℕ))⁻¹ :=
            Finset.sum_le_sum fun q hq => hpair_le q (Finset.mem_filter.mp hq).2
        _ = (pairs.card : ℝ) * (2 * ((N : ℝ) ^ (18 : ℕ))⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) ^ (2 : ℕ) * (2 * ((N : ℝ) ^ (18 : ℕ))⁻¹) :=
            mul_le_mul_of_nonneg_right hpairs_card (by positivity)
        _ = 2 * ((N : ℝ) ^ (16 : ℕ))⁻¹ := by
            have hpow : (N : ℝ) ^ (18 : ℕ) = (N : ℝ) ^ (2 : ℕ) * (N : ℝ) ^ (16 : ℕ) := by ring
            rw [hpow, mul_inv]
            field_simp [hN_pos.ne']
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P good
    linarith
  · have hN1 : N = 1 := by omega
    subst hN1
    norm_num
    exact le_trans (by norm_num) ENNReal.toReal_nonneg

end IntervalConcentration

end

end Papers.arxiv_2107_07841
