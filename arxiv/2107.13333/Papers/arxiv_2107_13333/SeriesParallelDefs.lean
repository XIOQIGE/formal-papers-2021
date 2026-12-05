/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javiera Barrera, Eduardo Moreno, Gonzalo
   Muñoz, Pablo Romero, "Exact reliability optimization for series-parallel graphs using convex
   envelopes", Networks 80:235-248, 2022, DOI: https://doi.org/10.1002/net.22089,
   https://arxiv.org/abs/2107.13333 (version arXiv:2107.13333). Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Reliability
public import PaperLib.Combinatorics.Graph.TwoTerminalComposition
public import Mathlib.Data.Finset.Card

/-!
# Series-Parallel Multigraphs and Exact All-Terminal Reliability

Formalization of Section 2 (``, lines 117–185) of Barrera, Moreno, Muñoz,
and Romero (2022), *Exact reliability optimization for series-parallel graphs using convex
envelopes* (`arXiv:2107.13333`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Series-parallel construction sequences and component forests**: `SeriesParallelOp`,
   `SeriesParallelStep`, `activeForest`, `SeriesParallelSeq`, `card_activeForest`
   (`(activeForest m seq.steps i).card = m - i`), `activeForest_final`, `TwoTerminalBlock`,
   `SeriesParallelSeq.block`, `SeriesParallelSeq.rootGraph_connected`, `IsSeriesParallelWith`,
   and `IsSeriesParallel`.
2. **Algorithm 1 (``)**: `spRelY`, `spRelOmega`, `spRelCumOmega`,
   and `algComputeReliability`, together with `[0, 1]` interval invariance and coordinatewise
   monotonicity in `p ∈ [0, 1]^m`.
3. **Exact Reliability Theorem for Series-Parallel Graphs**:
   `IsSeriesParallelWith.allTerminalReliability_eq`, proving by induction along the construction
   sequence via Satyanarayana–Wood parallel and series reductions that
   $\mathcal{R}_G(p) = Y_{2|E|-1} \cdot \prod_{i=1}^{2|E|-1} \Omega_i$.
4. **Concrete 3-edge series-parallel multigraph witness**:
   `exists_threeEdge_seriesParallel_witness`.

## Source correspondence

Corresponds to `arxiv.tex`, `` (lines 117–185):
* Lines 122–125: `SeriesParallelOp`, `SeriesParallelStep`, `activeForest`, `SeriesParallelSeq`,
  `card_activeForest`, `activeForest_final`, `SeriesParallelSeq.rootGraph_connected`,
  `IsSeriesParallelWith`, `IsSeriesParallel`.
* Lines 161–184 (``): `spRelY`, `spRelOmega`, `spRelCumOmega`,
  `algComputeReliability`, `algComputeReliability_mem_Icc`, `algComputeReliability_mono`,
  `IsSeriesParallelWith.allTerminalReliability_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Graph unitInterval

namespace Papers.arxiv_2107_13333

/-! ### 1. Series-Parallel Construction Sequences and Component Forests -/

/-- Composition operation $\odot \in \{+_P, +_S\}$ in a series-parallel sequence. -/
inductive SeriesParallelOp where
  /-- Parallel composition $+_P$ merging both source terminals and both sink terminals. -/
  | parallel
  /-- Series composition $+_S$ merging the first sink terminal with the second source terminal. -/
  | series
  deriving DecidableEq, Repr

/-- One composition step $G_{m + i} = G_j +_\odot G_k$ in a series-parallel construction
sequence (0-indexed: base edges occupy $0, \dots, m - 1$ and step $i < m - 1$ forms $m + i$). -/
structure SeriesParallelStep where
  /-- Index `j` of the first component block. -/
  leftIdx : ℕ
  /-- Index `k` of the second component block. -/
  rightIdx : ℕ
  /-- Composition operation (`parallel` or `series`). -/
  op : SeriesParallelOp
  deriving DecidableEq, Repr

/-- Active component index forest $\mathcal{G}_i \subseteq \{0, \dots, m + i - 1\}$ after `i`
composition steps, initialized to $\mathcal{G}_0 = \{0, \dots, m - 1\}$. -/
def activeForest (m : ℕ) (steps : ℕ → SeriesParallelStep) : ℕ → Finset ℕ
  | 0 => Finset.range m
  | i + 1 => insert (m + i)
      (((activeForest m steps i).erase (steps i).leftIdx).erase (steps i).rightIdx)

@[simp] theorem activeForest_zero (m : ℕ) (steps : ℕ → SeriesParallelStep) :
    activeForest m steps 0 = Finset.range m := rfl

@[simp] theorem activeForest_succ (m : ℕ) (steps : ℕ → SeriesParallelStep) (i : ℕ) :
    activeForest m steps (i + 1) = insert (m + i)
      (((activeForest m steps i).erase (steps i).leftIdx).erase (steps i).rightIdx) := rfl

/-- A series-parallel construction sequence
$\mathcal{S}_G = [G_{m+i} = G_j +_\odot G_k]_{i=0}^{m-2}$ starting from $m \ge 1$ single-edge
two-terminal blocks and merging two distinct active components at each step. -/
structure SeriesParallelSeq (m : ℕ) where
  /-- Positivity of the initial edge count $m = |E| \ge 1$. -/
  one_le : 1 ≤ m
  /-- The sequence of $m - 1$ composition steps (indexed by `i < m - 1`). -/
  steps : ℕ → SeriesParallelStep
  /-- At step `i < m - 1`, the first operand belongs to $\mathcal{G}_i$. -/
  left_mem : ∀ i < m - 1, (steps i).leftIdx ∈ activeForest m steps i
  /-- At step `i < m - 1`, the second operand belongs to $\mathcal{G}_i$. -/
  right_mem : ∀ i < m - 1, (steps i).rightIdx ∈ activeForest m steps i
  /-- At step `i < m - 1`, the two merged components are distinct. -/
  ne_idx : ∀ i < m - 1, (steps i).leftIdx ≠ (steps i).rightIdx

theorem activeForest_subset_range {m : ℕ} (seq : SeriesParallelSeq m) :
    ∀ i ≤ m - 1, activeForest m seq.steps i ⊆ Finset.range (m + i)
  | 0, _ => by simp
  | i + 1, hi => fun x hx ↦ by
    rw [activeForest_succ, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Finset.mem_range.mpr (by omega)
    · have := Finset.mem_range.mp (activeForest_subset_range seq i (by omega)
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      exact Finset.mem_range.mpr (by omega)

theorem leftIdx_lt_add {m : ℕ} (seq : SeriesParallelSeq m) {i : ℕ} (hi : i < m - 1) :
    (seq.steps i).leftIdx < m + i :=
  Finset.mem_range.mp (activeForest_subset_range seq i (by omega) (seq.left_mem i hi))

theorem rightIdx_lt_add {m : ℕ} (seq : SeriesParallelSeq m) {i : ℕ} (hi : i < m - 1) :
    (seq.steps i).rightIdx < m + i :=
  Finset.mem_range.mp (activeForest_subset_range seq i (by omega) (seq.right_mem i hi))

/-- **Component-forest cardinality law**: after `i ≤ m - 1` compositions, the active forest
$\mathcal{G}_i$ has exactly `m - i` components. -/
theorem card_activeForest {m : ℕ} (seq : SeriesParallelSeq m) :
    ∀ i ≤ m - 1, (activeForest m seq.steps i).card = m - i
  | 0, _ => by simp
  | i + 1, hi => by
    have hi' : i < m - 1 := by omega
    have hnotmem : m + i ∉
        ((activeForest m seq.steps i).erase (seq.steps i).leftIdx).erase
          (seq.steps i).rightIdx := fun hm ↦ by
      have := Finset.mem_range.mp (activeForest_subset_range seq i (by omega)
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      omega
    have hright_mem : (seq.steps i).rightIdx ∈
        (activeForest m seq.steps i).erase (seq.steps i).leftIdx :=
      Finset.mem_erase.mpr ⟨(seq.ne_idx i hi').symm, seq.right_mem i hi'⟩
    rw [activeForest_succ, Finset.card_insert_of_notMem hnotmem,
      Finset.card_erase_of_mem hright_mem, Finset.card_erase_of_mem (seq.left_mem i hi'),
      card_activeForest seq i (by omega)]; omega

/-- At the final iteration $i = m - 1$, $\mathcal{G}_{m - 1}$ consists solely of the root block
$2m - 2$. -/
theorem activeForest_final {m : ℕ} (seq : SeriesParallelSeq m) :
    activeForest m seq.steps (m - 1) = {2 * m - 2} := by
  have hm1_le := seq.one_le
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp
    (by rw [card_activeForest seq (m - 1) le_rfl]; omega :
      (activeForest m seq.steps (m - 1)).card = 1)
  have hmem : 2 * m - 2 ∈ activeForest m seq.steps (m - 1) := by
    rcases Nat.eq_zero_or_pos (m - 1) with hm1 | hm1
    · have hm : m = 1 := by omega
      subst hm; simp
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm1)
      have heq : m + k = 2 * m - 2 := by omega
      rw [hk, activeForest_succ, heq]; exact Finset.mem_insert_self _ _
  rw [hr, Finset.mem_singleton] at hmem; rw [hr, hmem]

/-- A finite two-terminal multigraph packaged with its vertex and edge carrier types. -/
structure TwoTerminalBlock where
  /-- Vertex carrier type. -/
  V : Type
  /-- Edge carrier type. -/
  E : Type
  /-- Underlying two-terminal multigraph. -/
  tt : Graph.TwoTerminal V E
  /-- Finiteness of the edge set. -/
  finEdges : Fintype E(tt.graph)

attribute [instance] TwoTerminalBlock.finEdges

/-- Equivalence between `E(G₁) ⊕ E(G₂)` and the disjoint-union edge set of a two-terminal
composition. -/
def sumEdgesEquiv {α₁ β₁ α₂ β₂ : Type*} (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) :
    (E(G₁) ⊕ E(G₂)) ≃ {e : β₁ ⊕ β₂ | Sum.elim (· ∈ E(G₁)) (· ∈ E(G₂)) e} where
  toFun := Sum.elim (fun e ↦ ⟨Sum.inl e.1, e.2⟩) (fun e ↦ ⟨Sum.inr e.1, e.2⟩)
  invFun := fun ⟨e, he⟩ ↦ match e, he with
    | Sum.inl e₁, h₁ => Sum.inl ⟨e₁, h₁⟩ | Sum.inr e₂, h₂ => Sum.inr ⟨e₂, h₂⟩
  left_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  right_inv := fun ⟨e, _⟩ ↦ by rcases e with _ | _ <;> rfl

/-- Canonical single-edge two-terminal block $G_e = \{e\}$ with distinct terminals `0` and `1`. -/
noncomputable def singleEdgeBlock : TwoTerminalBlock where
  V := Fin 2; E := Unit; tt := Graph.TwoTerminal.singleEdge (0 : Fin 2) 1 ()
  finEdges := by classical infer_instance

@[simp]
theorem singleEdgeBlock_V : singleEdgeBlock.V = Fin 2 := rfl

@[simp]
theorem singleEdgeBlock_E : singleEdgeBlock.E = Unit := rfl

@[simp]
theorem singleEdgeBlock_tt :
    singleEdgeBlock.tt = Graph.TwoTerminal.singleEdge (0 : Fin 2) 1 () := rfl

/-- Parallel composition $B_1 +_P B_2$ of two finite two-terminal blocks. -/
noncomputable def parallelBlock (B₁ B₂ : TwoTerminalBlock) : TwoTerminalBlock where
  V := Quotient (Graph.TwoTerminal.parallelSetoid B₁.tt B₂.tt); E := B₁.E ⊕ B₂.E
  tt := Graph.TwoTerminal.parallelComp B₁.tt B₂.tt
  finEdges := Fintype.ofEquiv _ (sumEdgesEquiv B₁.tt.graph B₂.tt.graph)

/-- Series composition $B_1 +_S B_2$ of two finite two-terminal blocks. -/
noncomputable def seriesBlock (B₁ B₂ : TwoTerminalBlock) : TwoTerminalBlock where
  V := Quotient (Graph.TwoTerminal.seriesSetoid B₁.tt B₂.tt); E := B₁.E ⊕ B₂.E
  tt := Graph.TwoTerminal.seriesComp B₁.tt B₂.tt
  finEdges := Fintype.ofEquiv _ (sumEdgesEquiv B₁.tt.graph B₂.tt.graph)

namespace SeriesParallelSeq

/-- The two-terminal multigraph block $G_r$ for $r < 2m - 1$ constructed by `seq`. -/
noncomputable def block {m : ℕ} (seq : SeriesParallelSeq m) (r : ℕ) : TwoTerminalBlock :=
  if hr : r < m then singleEdgeBlock
  else if hi : r - m < m - 1 then
    have hl : (seq.steps (r - m)).leftIdx < r := by have := leftIdx_lt_add seq hi; omega
    have hr' : (seq.steps (r - m)).rightIdx < r := by have := rightIdx_lt_add seq hi; omega
    match (seq.steps (r - m)).op with
    | .parallel => parallelBlock (block seq (seq.steps (r - m)).leftIdx)
        (block seq (seq.steps (r - m)).rightIdx)
    | .series => seriesBlock (block seq (seq.steps (r - m)).leftIdx)
        (block seq (seq.steps (r - m)).rightIdx)
  else singleEdgeBlock
termination_by r

/-- The final series-parallel two-terminal multigraph $G_{2m - 2}$ produced by `seq`. -/
noncomputable def rootBlock {m : ℕ} (seq : SeriesParallelSeq m) : TwoTerminalBlock :=
  seq.block (2 * m - 2)

theorem rootBlock_def {m : ℕ} (seq : SeriesParallelSeq m) :
    seq.rootBlock = seq.block (2 * m - 2) := rfl

theorem block_of_lt {m : ℕ} (seq : SeriesParallelSeq m) {r : ℕ} (hr : r < m) :
    seq.block r = singleEdgeBlock := by
  rw [block]; simp only [hr, ↓reduceDIte]

theorem block_of_step {m : ℕ} (seq : SeriesParallelSeq m) {i : ℕ} (hi : i < m - 1) :
    seq.block (m + i) =
      match (seq.steps i).op with
      | .parallel => parallelBlock (seq.block (seq.steps i).leftIdx)
          (seq.block (seq.steps i).rightIdx)
      | .series => seriesBlock (seq.block (seq.steps i).leftIdx)
          (seq.block (seq.steps i).rightIdx) := by
  have h1 : ¬ (m + i < m) := by omega
  rw [block]; simp only [h1, ↓reduceDIte, Nat.add_sub_cancel_left, hi]

end SeriesParallelSeq

private lemma parallelComp_src_ne_snk {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : Graph.TwoTerminal α₁ β₁} {G₂ : Graph.TwoTerminal α₂ β₂}
    (h₁ : G₁.src ≠ G₁.snk) (h₂ : G₂.src ≠ G₂.snk) :
    (Graph.TwoTerminal.parallelComp G₁ G₂).src ≠ (Graph.TwoTerminal.parallelComp G₁ G₂).snk := by
  classical
  intro heq
  let f : α₁ ⊕ α₂ → Fin 3
    | Sum.inl x => if x = G₁.src then 0 else if x = G₁.snk then 1 else 2
    | Sum.inr y => if y = G₂.src then 0 else if y = G₂.snk then 1 else 2
  have hf : ∀ a b, (Graph.TwoTerminal.parallelSetoid G₁ G₂) a b → f a = f b := fun a b hab ↦ by
    change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ hxy => rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [f, h₁.symm, h₂.symm]
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  have h01 := congrArg (Quotient.lift f hf) heq; simp [f, h₁.symm] at h01

private lemma seriesComp_src_ne_snk {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : Graph.TwoTerminal α₁ β₁} {G₂ : Graph.TwoTerminal α₂ β₂}
    (h₁ : G₁.src ≠ G₁.snk) (h₂ : G₂.src ≠ G₂.snk) :
    (Graph.TwoTerminal.seriesComp G₁ G₂).src ≠ (Graph.TwoTerminal.seriesComp G₁ G₂).snk := by
  classical
  intro heq
  let f : α₁ ⊕ α₂ → Fin 3
    | Sum.inl x => if x = G₁.snk then 1 else 0 | Sum.inr y => if y = G₂.src then 1 else 2
  have hf : ∀ a b, (Graph.TwoTerminal.seriesSetoid G₁ G₂) a b → f a = f b := fun a b hab ↦ by
    change Relation.EqvGen _ a b at hab
    induction hab with
    | rel _ _ hxy => rcases hxy with ⟨rfl, rfl⟩; simp [f]
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  have h02 := congrArg (Quotient.lift f hf) heq; simp [f, h₁, h₂.symm] at h02

private lemma comp_graph_connected {α₁ β₁ α₂ β₂ α' : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (G : Graph α' (β₁ ⊕ β₂))
    (mk : α₁ ⊕ α₂ → α') (hv : V(G) = {q | ∃ x, mk x = q ∧ Sum.elim (· ∈ V(G₁)) (· ∈ V(G₂)) x})
    (hmap₁ : ∀ e x y, G₁.IsLink e x y → G.IsLink (Sum.inl e) (mk (Sum.inl x)) (mk (Sum.inl y)))
    (hmap₂ : ∀ e x y, G₂.IsLink e x y → G.IsLink (Sum.inr e) (mk (Sum.inr x)) (mk (Sum.inr y)))
    {r₁ : α₁} {r₂ : α₂} (hr₁ : r₁ ∈ V(G₁)) (hr₂ : r₂ ∈ V(G₂))
    (hbridge : mk (Sum.inl r₁) = mk (Sum.inr r₂))
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) : G.Connected := by
  rw [Graph.connected_iff_forall_reachable] at h₁ h₂ ⊢
  have map₁ : ∀ {x y}, x ∈ V(G₁) → G₁.Walk x y → G.Reachable (mk (Sum.inl x)) (mk (Sum.inl y)) :=
    fun hx w ↦ by induction w with
      | nil => exact Graph.Reachable.refl (hv ▸ ⟨Sum.inl _, rfl, hx⟩)
      | @cons _ _ _ e hl _ ih => exact (hmap₁ e _ _ hl).reachable.trans (ih hl.right_mem)
  have map₂ : ∀ {x y}, x ∈ V(G₂) → G₂.Walk x y → G.Reachable (mk (Sum.inr x)) (mk (Sum.inr y)) :=
    fun hx w ↦ by induction w with
      | nil => exact Graph.Reachable.refl (hv ▸ ⟨Sum.inr _, rfl, hx⟩)
      | @cons _ _ _ e hl _ ih => exact (hmap₂ e _ _ hl).reachable.trans (ih hl.right_mem)
  refine ⟨⟨mk (Sum.inl r₁), hv ▸ ⟨Sum.inl r₁, rfl, hr₁⟩⟩, fun q₁ q₂ hq₁ hq₂ ↦ ?_⟩
  rw [hv] at hq₁ hq₂; obtain ⟨x₁, rfl, hx₁⟩ := hq₁; obtain ⟨x₂, rfl, hx₂⟩ := hq₂
  have to_root : ∀ x, Sum.elim (· ∈ V(G₁)) (· ∈ V(G₂)) x →
      G.Reachable (mk x) (mk (Sum.inl r₁)) := by
    rintro (x | y) hx
    · exact (h₁.2 hx hr₁).elim (map₁ hx)
    · rw [hbridge]; exact (h₂.2 hx hr₂).elim (map₂ hx)
  exact (to_root x₁ hx₁).trans (to_root x₂ hx₂).symm

namespace SeriesParallelSeq

theorem block_src_ne_snk {m : ℕ} (seq : SeriesParallelSeq m) (r : ℕ) :
    (seq.block r).tt.src ≠ (seq.block r).tt.snk := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r < m
    · rw [block_of_lt seq hr]; simp only [singleEdgeBlock_V, singleEdgeBlock_tt,
        Graph.TwoTerminal.singleEdge_src, Graph.TwoTerminal.singleEdge_snk]; decide
    · by_cases hi : r - m < m - 1
      · have heq : r = m + (r - m) := by omega
        have hl : (seq.steps (r - m)).leftIdx < r := by have := leftIdx_lt_add seq hi; omega
        have hr' : (seq.steps (r - m)).rightIdx < r := by have := rightIdx_lt_add seq hi; omega
        rw [heq, block_of_step seq hi]; cases (seq.steps (r - m)).op
        · exact parallelComp_src_ne_snk (ih _ hl) (ih _ hr')
        · exact seriesComp_src_ne_snk (ih _ hl) (ih _ hr')
      · have hb : seq.block r = singleEdgeBlock := by rw [block]; simp only [hr, hi, ↓reduceDIte]
        rw [hb]; simp only [singleEdgeBlock_V, singleEdgeBlock_tt,
          Graph.TwoTerminal.singleEdge_src, Graph.TwoTerminal.singleEdge_snk]; decide

theorem block_connected {m : ℕ} (seq : SeriesParallelSeq m) (r : ℕ) :
    (seq.block r).tt.graph.Connected := by
  have hsingle : singleEdgeBlock.tt.graph.Connected := by
    simp only [singleEdgeBlock_V, singleEdgeBlock_tt, Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, by simp⟩, fun x y _ _ ↦ ?_⟩
    have hlink : (Graph.TwoTerminal.singleEdge (0 : Fin 2) 1 ()).graph.IsLink () 0 1 := by simp
    fin_cases x <;> fin_cases y <;>
      first | exact Graph.Reachable.refl ‹_› | exact hlink.reachable | exact hlink.symm.reachable
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r < m
    · rw [block_of_lt seq hr]; exact hsingle
    · by_cases hi : r - m < m - 1
      · have heq : r = m + (r - m) := by omega
        have hl : (seq.steps (r - m)).leftIdx < r := by have := leftIdx_lt_add seq hi; omega
        have hr' : (seq.steps (r - m)).rightIdx < r := by have := rightIdx_lt_add seq hi; omega
        rw [heq, block_of_step seq hi]; cases (seq.steps (r - m)).op
        · exact comp_graph_connected _ _ rfl (fun e u v hl ↦ ⟨u, v, hl, rfl⟩)
            (fun e u v hl ↦ ⟨u, v, hl, rfl⟩) (seq.block _).tt.src_mem (seq.block _).tt.src_mem
            (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩))) (ih _ hl) (ih _ hr')
        · exact comp_graph_connected _ _ rfl (fun e u v hl ↦ ⟨u, v, hl, rfl⟩)
            (fun e u v hl ↦ ⟨u, v, hl, rfl⟩) (seq.block _).tt.snk_mem (seq.block _).tt.src_mem
            (Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)) (ih _ hl) (ih _ hr')
      · have hb : seq.block r = singleEdgeBlock := by rw [block]; simp only [hr, hi, ↓reduceDIte]
        rw [hb]; exact hsingle

/-- The unique remaining multigraph in $\mathcal{G}_{m - 1}$ is connected. -/
theorem rootGraph_connected {m : ℕ} (seq : SeriesParallelSeq m) :
    seq.rootBlock.tt.graph.Connected := seq.block_connected (2 * m - 2)

end SeriesParallelSeq

/-- `G : Graph α β` is constructed by the series-parallel sequence `seq : SeriesParallelSeq m`. -/
def IsSeriesParallelWith {α β : Type*} {m : ℕ} (seq : SeriesParallelSeq m) (G : Graph α β) :
    Prop := Nonempty (G.Iso seq.rootBlock.tt.graph)

/-- A multigraph `G : Graph α β` is series-parallel if it arises from some series-parallel
construction sequence of length $m - 1$ ($m \ge 1$). -/
def IsSeriesParallel {α β : Type*} (G : Graph α β) : Prop :=
  ∃ (m : ℕ) (seq : SeriesParallelSeq m), IsSeriesParallelWith seq G

/-! ### 2. Algorithm 1: Iterative Reliability Sequences, Bounds, and Monotonicity -/

/-- Edge reliability sequence $Y_r$ ($r = 0, \dots, 2m - 2$) in Algorithm 1
(`label{alg:computeReliability}`): $Y_r = p_r$ for $r < m$, $Y_{m+i} = 1 - (1 - Y_j)(1 - Y_k)$
for $+_P$, and $Y_{m+i} = \frac{Y_j Y_k}{1 - (1 - Y_j)(1 - Y_k)}$ for $+_S$. -/
noncomputable def spRelY {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) (r : ℕ) : ℝ :=
  if hr : r < m then p ⟨r, hr⟩
  else if hi : r - m < m - 1 then
    have hl : (seq.steps (r - m)).leftIdx < r := by have := leftIdx_lt_add seq hi; omega
    have hr' : (seq.steps (r - m)).rightIdx < r := by have := rightIdx_lt_add seq hi; omega
    let y₁ := spRelY seq p (seq.steps (r - m)).leftIdx
    let y₂ := spRelY seq p (seq.steps (r - m)).rightIdx
    match (seq.steps (r - m)).op with
    | .parallel => Graph.parallelReductionProb y₁ y₂
    | .series => Graph.seriesReductionProb y₁ y₂
  else 0
termination_by r

/-- Correction factor sequence $\Omega_r$ ($r = 0, \dots, 2m - 2$) in Algorithm 1:
$\Omega_r = 1$ for $r < m$ or parallel steps, and $\Omega_{m+i} = 1 - (1 - Y_j)(1 - Y_k)$
for series steps. -/
noncomputable def spRelOmega {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) (r : ℕ) : ℝ :=
  if r < m then 1
  else if r - m < m - 1 then
    match (seq.steps (r - m)).op with
    | .parallel => 1
    | .series => Graph.parallelReductionProb
        (spRelY seq p (seq.steps (r - m)).leftIdx) (spRelY seq p (seq.steps (r - m)).rightIdx)
  else 1

/-- Cumulative correction factor $\bar{\Omega}_r = \prod_{s \le r} \Omega_s$
(Section 3.1, equations `(1i)`–`(1j)`). -/
noncomputable def spRelCumOmega {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) (r : ℕ) : ℝ :=
  ∏ s ∈ Finset.range (r + 1), spRelOmega seq p s

/-- All-terminal reliability $\mathcal{R}_G := Y_{2|E|-1} \cdot \prod_{i=1}^{2|E|-1} \Omega_i$
returned by Algorithm 1 (``). -/
noncomputable def algComputeReliability {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) : ℝ :=
  spRelY seq p (2 * m - 2) * ∏ r ∈ Finset.range (2 * m - 1), spRelOmega seq p r

@[simp] theorem spRelY_base {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) {r : ℕ}
    (hr : r < m) : spRelY seq p r = p ⟨r, hr⟩ := by
  rw [spRelY]; simp only [hr, ↓reduceDIte]

theorem spRelY_step_parallel {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) {i : ℕ}
    (hi : i < m - 1) (hop : (seq.steps i).op = .parallel) :
    spRelY seq p (m + i) = Graph.parallelReductionProb
      (spRelY seq p (seq.steps i).leftIdx) (spRelY seq p (seq.steps i).rightIdx) := by
  have h1 : ¬ (m + i < m) := by omega
  rw [spRelY]; simp only [h1, ↓reduceDIte, Nat.add_sub_cancel_left, hi, hop]

theorem spRelY_step_series {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) {i : ℕ}
    (hi : i < m - 1) (hop : (seq.steps i).op = .series) :
    spRelY seq p (m + i) = Graph.seriesReductionProb
      (spRelY seq p (seq.steps i).leftIdx) (spRelY seq p (seq.steps i).rightIdx) := by
  have h1 : ¬ (m + i < m) := by omega
  rw [spRelY]; simp only [h1, ↓reduceDIte, Nat.add_sub_cancel_left, hi, hop]

@[simp] theorem spRelOmega_base {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) {r : ℕ}
    (hr : r < m) : spRelOmega seq p r = 1 := by rw [spRelOmega]; split_ifs; rfl

theorem spRelOmega_step_parallel {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) {i : ℕ}
    (hi : i < m - 1) (hop : (seq.steps i).op = .parallel) :
    spRelOmega seq p (m + i) = 1 := by
  have h1 : ¬ (m + i < m) := by omega
  simp only [spRelOmega, h1, ↓reduceIte, Nat.add_sub_cancel_left, hi, hop]

theorem spRelOmega_step_series {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) {i : ℕ}
    (hi : i < m - 1) (hop : (seq.steps i).op = .series) :
    spRelOmega seq p (m + i) = Graph.parallelReductionProb
      (spRelY seq p (seq.steps i).leftIdx) (spRelY seq p (seq.steps i).rightIdx) := by
  have h1 : ¬ (m + i < m) := by omega
  simp only [spRelOmega, h1, ↓reduceIte, Nat.add_sub_cancel_left, hi, hop]

theorem spRelCumOmega_def {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) (r : ℕ) :
    spRelCumOmega seq p r = ∏ s ∈ Finset.range (r + 1), spRelOmega seq p s := rfl

@[simp] theorem spRelCumOmega_zero {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) :
    spRelCumOmega seq p 0 = spRelOmega seq p 0 := by simp [spRelCumOmega]

theorem spRelCumOmega_succ {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) (r : ℕ) :
    spRelCumOmega seq p (r + 1) = spRelCumOmega seq p r * spRelOmega seq p (r + 1) := by
  simp [spRelCumOmega, Finset.prod_range_succ]

theorem algComputeReliability_eq_mul_cumOmega {m : ℕ} (seq : SeriesParallelSeq m)
    (p : Fin m → ℝ) :
    algComputeReliability seq p = spRelY seq p (2 * m - 2) * spRelCumOmega seq p (2 * m - 2) := by
  have hlen : 2 * m - 2 + 1 = 2 * m - 1 := by have := seq.one_le; omega
  simp [algComputeReliability, spRelCumOmega, hlen]

/-- Interval invariance $Y_r \in [0, 1]$ whenever $p \in [0, 1]^m$. -/
theorem spRelY_mem_Icc {m : ℕ} (seq : SeriesParallelSeq m) {p : Fin m → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) : spRelY seq p r ∈ Set.Icc (0 : ℝ) 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r < m
    · rw [spRelY_base seq p hr]; exact hp _
    · by_cases hi : r - m < m - 1
      · have heq : r = m + (r - m) := by omega
        have hl : (seq.steps (r - m)).leftIdx < r := by have := leftIdx_lt_add seq hi; omega
        have hr' : (seq.steps (r - m)).rightIdx < r := by have := rightIdx_lt_add seq hi; omega
        rw [heq]; cases hop : (seq.steps (r - m)).op
        · rw [spRelY_step_parallel seq p hi hop]
          exact Graph.parallelReductionProb_mem_Icc (ih _ hl) (ih _ hr')
        · rw [spRelY_step_series seq p hi hop]
          exact Graph.seriesReductionProb_mem_Icc (ih _ hl) (ih _ hr')
      · rw [spRelY]; simp only [hr, hi, ↓reduceDIte]; exact ⟨le_rfl, zero_le_one⟩

/-- Interval invariance $\Omega_r \in [0, 1]$ whenever $p \in [0, 1]^m$. -/
theorem spRelOmega_mem_Icc {m : ℕ} (seq : SeriesParallelSeq m) {p : Fin m → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) : spRelOmega seq p r ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hr : r < m
  · rw [spRelOmega_base seq p hr]; exact ⟨zero_le_one, le_rfl⟩
  · by_cases hi : r - m < m - 1
    · rw [show r = m + (r - m) by omega]; cases hop : (seq.steps (r - m)).op
      · rw [spRelOmega_step_parallel seq p hi hop]; exact ⟨zero_le_one, le_rfl⟩
      · rw [spRelOmega_step_series seq p hi hop]
        exact Graph.parallelReductionProb_mem_Icc
          (spRelY_mem_Icc seq hp _) (spRelY_mem_Icc seq hp _)
    · rw [spRelOmega]; split_ifs; exact ⟨zero_le_one, le_rfl⟩

/-- Interval invariance $\bar{\Omega}_r \in [0, 1]$ whenever $p \in [0, 1]^m$. -/
theorem spRelCumOmega_mem_Icc {m : ℕ} (seq : SeriesParallelSeq m) {p : Fin m → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) : ∀ r : ℕ, spRelCumOmega seq p r ∈ Set.Icc (0 : ℝ) 1
  | 0 => by rw [spRelCumOmega_zero]; exact spRelOmega_mem_Icc seq hp 0
  | r + 1 => by
    rw [spRelCumOmega_succ]
    have h1 := spRelCumOmega_mem_Icc seq hp r; have h2 := spRelOmega_mem_Icc seq hp (r + 1)
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩

/-- Interval invariance $\mathcal{R}_G(p) \in [0, 1]$ for Algorithm 1. -/
theorem algComputeReliability_mem_Icc {m : ℕ} (seq : SeriesParallelSeq m) {p : Fin m → ℝ}
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) : algComputeReliability seq p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [algComputeReliability_eq_mul_cumOmega]
  have hy := spRelY_mem_Icc seq hp (2 * m - 2)
  have ho := spRelCumOmega_mem_Icc seq hp (2 * m - 2)
  exact ⟨mul_nonneg hy.1 ho.1, (mul_le_mul hy.2 ho.2 ho.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem parallelReductionProb_mono {x₁ y₁ x₂ y₂ : ℝ}
    (_hx₁ : 0 ≤ x₁) (_hy₁ : 0 ≤ y₁) (hx₂ : x₂ ≤ 1) (hy₂ : y₂ ≤ 1) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    Graph.parallelReductionProb x₁ y₁ ≤ Graph.parallelReductionProb x₂ y₂ := by
  simp only [Graph.parallelReductionProb_def]
  have : (1 - x₂) * (1 - y₂) ≤ (1 - x₁) * (1 - y₁) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

theorem seriesReductionProb_mono {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : x₂ ≤ 1) (hy₂ : y₂ ≤ 1) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    Graph.seriesReductionProb x₁ y₁ ≤ Graph.seriesReductionProb x₂ y₂ := by
  have hx₂_mem : x₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hx₁.trans hx, hx₂⟩
  have hy₂_mem : y₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hy₁.trans hy, hy₂⟩
  have hrhs := (Graph.seriesReductionProb_mem_Icc hx₂_mem hy₂_mem).1
  rw [Graph.seriesReductionProb_def]; split_ifs with h0
  · exact hrhs
  · rcases eq_or_lt_of_le hx₁ with rfl | _; · simp [hrhs]
    · rcases eq_or_lt_of_le hy₁ with rfl | _; · simp [hrhs]
      · have hpar₁ := Graph.parallelReductionProb_mem_Icc ⟨hx₁, hx.trans hx₂⟩ ⟨hy₁, hy.trans hy₂⟩
        have hpar₂ := Graph.parallelReductionProb_mem_Icc hx₂_mem hy₂_mem
        have hpos₁ : 0 < 1 - (1 - x₁) * (1 - y₁) :=
          lt_of_le_of_ne (by simpa [Graph.parallelReductionProb_def] using hpar₁.1) (Ne.symm h0)
        have hne₂ : 1 - (1 - x₂) * (1 - y₂) ≠ 0 := fun heq₂ ↦ by
          linarith [(Graph.parallelReductionProb_eq_zero_iff hx₂_mem hy₂_mem).mp
            (by simpa [Graph.parallelReductionProb_def] using heq₂)]
        have hpos₂ : 0 < 1 - (1 - x₂) * (1 - y₂) :=
          lt_of_le_of_ne (by simpa [Graph.parallelReductionProb_def] using hpar₂.1) (Ne.symm hne₂)
        conv_rhs => rw [Graph.seriesReductionProb_def]; simp only [hne₂, ↓reduceIte]
        rw [div_le_div_iff₀ hpos₁ hpos₂]
        have hring : x₂ * y₂ * (1 - (1 - x₁) * (1 - y₁)) - x₁ * y₁ * (1 - (1 - x₂) * (1 - y₂)) =
            x₁ * x₂ * (y₂ - y₁) + y₁ * y₂ * (x₂ - x₁) := by ring
        have hnonneg : 0 ≤ x₁ * x₂ * (y₂ - y₁) + y₁ * y₂ * (x₂ - x₁) :=
          add_nonneg (mul_nonneg (mul_nonneg hx₁ (hx₁.trans hx)) (sub_nonneg.mpr hy))
            (mul_nonneg (mul_nonneg hy₁ (hy₁.trans hy)) (sub_nonneg.mpr hx))
        linarith

/-- Coordinatewise monotonicity of $Y_r$ on $[0, 1]^m$. -/
theorem spRelY_mono {m : ℕ} (seq : SeriesParallelSeq m) {p₁ p₂ : Fin m → ℝ}
    (hp₁ : ∀ e, 0 ≤ p₁ e) (hp₂ : ∀ e, p₂ e ≤ 1) (hle : ∀ e, p₁ e ≤ p₂ e) (r : ℕ) :
    spRelY seq p₁ r ≤ spRelY seq p₂ r := by
  have hp₁' : ∀ e, p₁ e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ ⟨hp₁ e, (hle e).trans (hp₂ e)⟩
  have hp₂' : ∀ e, p₂ e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ ⟨(hp₁ e).trans (hle e), hp₂ e⟩
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r < m
    · rw [spRelY_base seq p₁ hr, spRelY_base seq p₂ hr]; exact hle _
    · by_cases hi : r - m < m - 1
      · have heq : r = m + (r - m) := by omega
        have hl : (seq.steps (r - m)).leftIdx < r := by have := leftIdx_lt_add seq hi; omega
        have hr' : (seq.steps (r - m)).rightIdx < r := by have := rightIdx_lt_add seq hi; omega
        rw [heq]; cases hop : (seq.steps (r - m)).op
        · rw [spRelY_step_parallel seq p₁ hi hop, spRelY_step_parallel seq p₂ hi hop]
          exact parallelReductionProb_mono (spRelY_mem_Icc seq hp₁' _).1
            (spRelY_mem_Icc seq hp₁' _).1 (spRelY_mem_Icc seq hp₂' _).2
            (spRelY_mem_Icc seq hp₂' _).2 (ih _ hl) (ih _ hr')
        · rw [spRelY_step_series seq p₁ hi hop, spRelY_step_series seq p₂ hi hop]
          exact seriesReductionProb_mono (spRelY_mem_Icc seq hp₁' _).1
            (spRelY_mem_Icc seq hp₁' _).1 (spRelY_mem_Icc seq hp₂' _).2
            (spRelY_mem_Icc seq hp₂' _).2 (ih _ hl) (ih _ hr')
      · rw [spRelY]; conv_rhs => rw [spRelY]
        simp only [hr, hi, ↓reduceDIte, le_rfl]

/-- Coordinatewise monotonicity of $\Omega_r$ on $[0, 1]^m$. -/
theorem spRelOmega_mono {m : ℕ} (seq : SeriesParallelSeq m) {p₁ p₂ : Fin m → ℝ}
    (hp₁ : ∀ e, 0 ≤ p₁ e) (hp₂ : ∀ e, p₂ e ≤ 1) (hle : ∀ e, p₁ e ≤ p₂ e) (r : ℕ) :
    spRelOmega seq p₁ r ≤ spRelOmega seq p₂ r := by
  have hp₁' : ∀ e, p₁ e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ ⟨hp₁ e, (hle e).trans (hp₂ e)⟩
  have hp₂' : ∀ e, p₂ e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ ⟨(hp₁ e).trans (hle e), hp₂ e⟩
  by_cases hr : r < m
  · rw [spRelOmega_base seq p₁ hr, spRelOmega_base seq p₂ hr]
  · by_cases hi : r - m < m - 1
    · rw [show r = m + (r - m) by omega]; cases hop : (seq.steps (r - m)).op
      · rw [spRelOmega_step_parallel seq p₁ hi hop, spRelOmega_step_parallel seq p₂ hi hop]
      · rw [spRelOmega_step_series seq p₁ hi hop, spRelOmega_step_series seq p₂ hi hop]
        exact parallelReductionProb_mono (spRelY_mem_Icc seq hp₁' _).1
          (spRelY_mem_Icc seq hp₁' _).1 (spRelY_mem_Icc seq hp₂' _).2
          (spRelY_mem_Icc seq hp₂' _).2
          (spRelY_mono seq hp₁ hp₂ hle _) (spRelY_mono seq hp₁ hp₂ hle _)
    · rw [spRelOmega, spRelOmega]; split_ifs; rfl

/-- Coordinatewise monotonicity of $\bar{\Omega}_r$ on $[0, 1]^m$. -/
theorem spRelCumOmega_mono {m : ℕ} (seq : SeriesParallelSeq m) {p₁ p₂ : Fin m → ℝ}
    (hp₁ : ∀ e, 0 ≤ p₁ e) (hp₂ : ∀ e, p₂ e ≤ 1) (hle : ∀ e, p₁ e ≤ p₂ e) :
    ∀ r : ℕ, spRelCumOmega seq p₁ r ≤ spRelCumOmega seq p₂ r
  | 0 => by simp only [spRelCumOmega_zero]; exact spRelOmega_mono seq hp₁ hp₂ hle 0
  | r + 1 => by
    have hp₁' : ∀ e, p₁ e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ ⟨hp₁ e, (hle e).trans (hp₂ e)⟩
    have hp₂' : ∀ e, p₂ e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ ⟨(hp₁ e).trans (hle e), hp₂ e⟩
    simp only [spRelCumOmega_succ]
    exact mul_le_mul (spRelCumOmega_mono seq hp₁ hp₂ hle r)
      (spRelOmega_mono seq hp₁ hp₂ hle (r + 1))
      (spRelOmega_mem_Icc seq hp₁' (r + 1)).1 (spRelCumOmega_mem_Icc seq hp₂' r).1

/-- Coordinatewise monotonicity of Algorithm 1 reliability $\mathcal{R}_G(p)$ on $[0, 1]^m$. -/
theorem algComputeReliability_mono {m : ℕ} (seq : SeriesParallelSeq m) {p₁ p₂ : Fin m → ℝ}
    (hp₁ : ∀ e, 0 ≤ p₁ e) (hp₂ : ∀ e, p₂ e ≤ 1) (hle : ∀ e, p₁ e ≤ p₂ e) :
    algComputeReliability seq p₁ ≤ algComputeReliability seq p₂ := by
  have hp₁' : ∀ e, p₁ e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ ⟨hp₁ e, (hle e).trans (hp₂ e)⟩
  have hp₂' : ∀ e, p₂ e ∈ Set.Icc (0 : ℝ) 1 := fun e ↦ ⟨(hp₁ e).trans (hle e), hp₂ e⟩
  rw [algComputeReliability_eq_mul_cumOmega, algComputeReliability_eq_mul_cumOmega]
  exact mul_le_mul (spRelY_mono seq hp₁ hp₂ hle _) (spRelCumOmega_mono seq hp₁ hp₂ hle _)
    (spRelCumOmega_mem_Icc seq hp₁' _).1 (spRelY_mem_Icc seq hp₂' _).1

/-! ### 3. Subtree Partition and Edge-to-Leaf Correspondence -/

namespace SeriesParallelSeq

/-- Set of node indices in the binary construction tree rooted at `r`. -/
def subtreeNodes {m : ℕ} (seq : SeriesParallelSeq m) (r : ℕ) : Finset ℕ :=
  if hr : r < m then {r}
  else if hi : r - m < m - 1 then
    have hl : (seq.steps (r - m)).leftIdx < r := by have := leftIdx_lt_add seq hi; omega
    have hr' : (seq.steps (r - m)).rightIdx < r := by have := rightIdx_lt_add seq hi; omega
    insert r (subtreeNodes seq (seq.steps (r - m)).leftIdx ∪
      subtreeNodes seq (seq.steps (r - m)).rightIdx)
  else {r}
termination_by r

theorem subtreeNodes_of_lt {m : ℕ} (seq : SeriesParallelSeq m) {r : ℕ} (hr : r < m) :
    seq.subtreeNodes r = {r} := by
  rw [subtreeNodes]; simp only [hr, ↓reduceDIte]

theorem subtreeNodes_of_step {m : ℕ} (seq : SeriesParallelSeq m) {i : ℕ} (hi : i < m - 1) :
    seq.subtreeNodes (m + i) =
      insert (m + i) (seq.subtreeNodes (seq.steps i).leftIdx ∪
        seq.subtreeNodes (seq.steps i).rightIdx) := by
  have h1 : ¬ (m + i < m) := by omega
  rw [subtreeNodes]; simp only [h1, ↓reduceDIte, Nat.add_sub_cancel_left, hi]

private theorem subtreeNodes_partition {m : ℕ} (seq : SeriesParallelSeq m) :
    ∀ i ≤ m - 1,
      (activeForest m seq.steps i : Set ℕ).PairwiseDisjoint seq.subtreeNodes ∧
      (activeForest m seq.steps i).biUnion seq.subtreeNodes = Finset.range (m + i)
  | 0, _ => by
    refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
    · rw [Finset.mem_coe, activeForest_zero, Finset.mem_range] at hx hy
      dsimp only [Function.onFun]; rw [subtreeNodes_of_lt seq hx, subtreeNodes_of_lt seq hy]
      exact Finset.disjoint_singleton.mpr hxy
    · ext x; simp only [activeForest_zero, Nat.add_zero, Finset.mem_biUnion, Finset.mem_range]
      refine ⟨fun ⟨r, hr, hx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, by simp [subtreeNodes_of_lt seq hx]⟩⟩
      rw [subtreeNodes_of_lt seq hr, Finset.mem_singleton] at hx; subst hx; exact hr
  | i + 1, hi => by
    have hi' : i < m - 1 := by omega
    obtain ⟨hdisj, hunion⟩ := subtreeNodes_partition seq i (by omega)
    set s := seq.steps i
    let F_rem := ((activeForest m seq.steps i).erase s.leftIdx).erase s.rightIdx
    have hrem_sub : ∀ u ∈ F_rem,
        u ∈ activeForest m seq.steps i ∧ u ≠ s.leftIdx ∧ u ≠ s.rightIdx := fun u hu ↦
      ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1, (Finset.mem_erase.mp hu).1⟩
    have hsub_range : ∀ r ∈ activeForest m seq.steps i,
        seq.subtreeNodes r ⊆ Finset.range (m + i) := fun r hr x hx ↦
      hunion ▸ Finset.mem_biUnion.mpr ⟨r, hr, hx⟩
    have hnot_mi : ∀ r ∈ activeForest m seq.steps i, m + i ∉ seq.subtreeNodes r := fun r hr hm ↦
      Nat.lt_irrefl _ (Finset.mem_range.mp (hsub_range r hr hm))
    have hunion_step : (insert (m + i) F_rem).biUnion seq.subtreeNodes =
        Finset.range (m + (i + 1)) := by
      ext x; rw [Finset.mem_biUnion, Finset.mem_range]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨r, hr, hx⟩; rcases Finset.mem_insert.mp hr with rfl | hr
        · rw [subtreeNodes_of_step seq hi', Finset.mem_insert, Finset.mem_union] at hx
          rcases hx with rfl | hx | hx
          · omega
          · have := Finset.mem_range.mp (hsub_range _ (seq.left_mem i hi') hx); omega
          · have := Finset.mem_range.mp (hsub_range _ (seq.right_mem i hi') hx); omega
        · have := Finset.mem_range.mp (hsub_range r (hrem_sub r hr).1 hx); omega
      · by_cases hxeq : x = m + i
        · subst hxeq; exact ⟨m + i, Finset.mem_insert_self _ _,
            by rw [subtreeNodes_of_step seq hi']; exact Finset.mem_insert_self _ _⟩
        · have hxlt : x < m + i := by omega
          obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp (hunion ▸ Finset.mem_range.mpr hxlt)
          by_cases hrl : r = s.leftIdx
          · subst hrl; refine ⟨m + i, Finset.mem_insert_self _ _, ?_⟩
            rw [subtreeNodes_of_step seq hi']
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hxr)
          · by_cases hrr : r = s.rightIdx
            · subst hrr; refine ⟨m + i, Finset.mem_insert_self _ _, ?_⟩
              rw [subtreeNodes_of_step seq hi']
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hxr)
            · exact ⟨r, Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hrr, Finset.mem_erase.mpr ⟨hrl, hr⟩⟩), hxr⟩
    refine ⟨fun x hx y hy hxy ↦ ?_, by simpa [activeForest_succ, s, F_rem] using hunion_step⟩
    rw [Finset.mem_coe, activeForest_succ] at hx hy
    change x ∈ insert (m + i) F_rem at hx; change y ∈ insert (m + i) F_rem at hy
    have hdisj_mi : ∀ u ∈ F_rem, Disjoint (seq.subtreeNodes (m + i)) (seq.subtreeNodes u) := by
      intro u hu; obtain ⟨huF, hul, hur⟩ := hrem_sub u hu
      rw [subtreeNodes_of_step seq hi', Finset.disjoint_insert_left, Finset.disjoint_union_left]
      exact ⟨hnot_mi u huF, hdisj (seq.left_mem i hi') huF hul.symm,
        hdisj (seq.right_mem i hi') huF hur.symm⟩
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · exact absurd rfl hxy
    · exact hdisj_mi y hy
    · exact (hdisj_mi x hx).symm
    · exact hdisj (hrem_sub x hx).1 (hrem_sub y hy).1 hxy

/-- The root block `2 * m - 2` contains every node index `0, ..., 2 * m - 2` exactly once. -/
theorem subtreeNodes_root {m : ℕ} (seq : SeriesParallelSeq m) :
    seq.subtreeNodes (2 * m - 2) = Finset.range (2 * m - 1) := by
  obtain ⟨_, hunion⟩ := subtreeNodes_partition seq (m - 1) le_rfl
  rw [activeForest_final seq, Finset.singleton_biUnion] at hunion
  have hlen : m + (m - 1) = 2 * m - 1 := by have := seq.one_le; omega
  rwa [hlen] at hunion

/-- Product of `spRelOmega` over the nodes of the subtree rooted at `r`. -/
noncomputable def treeOmegaProd {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) (r : ℕ) : ℝ :=
  if hr : r < m then 1
  else if hi : r - m < m - 1 then
    have hl : (seq.steps (r - m)).leftIdx < r := by have := leftIdx_lt_add seq hi; omega
    have hr' : (seq.steps (r - m)).rightIdx < r := by have := rightIdx_lt_add seq hi; omega
    spRelOmega seq p r *
      (treeOmegaProd seq p (seq.steps (r - m)).leftIdx *
        treeOmegaProd seq p (seq.steps (r - m)).rightIdx)
  else 1
termination_by r

theorem treeOmegaProd_of_lt {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) {r : ℕ}
    (hr : r < m) : seq.treeOmegaProd p r = 1 := by
  rw [treeOmegaProd]; simp only [hr, ↓reduceDIte]

theorem treeOmegaProd_of_step {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) {i : ℕ}
    (hi : i < m - 1) :
    seq.treeOmegaProd p (m + i) =
      spRelOmega seq p (m + i) *
        (seq.treeOmegaProd p (seq.steps i).leftIdx *
          seq.treeOmegaProd p (seq.steps i).rightIdx) := by
  have h1 : ¬ (m + i < m) := by omega
  rw [treeOmegaProd]; simp only [h1, ↓reduceDIte, Nat.add_sub_cancel_left, hi]

private theorem prod_subtreeNodes_eq_treeOmegaProd {m : ℕ} (seq : SeriesParallelSeq m)
    (p : Fin m → ℝ) :
    ∀ i ≤ m - 1, ∀ r ∈ activeForest m seq.steps i,
      ∏ s ∈ seq.subtreeNodes r, spRelOmega seq p s = seq.treeOmegaProd p r
  | 0, _, r, hr => by
    rw [activeForest_zero, Finset.mem_range] at hr
    rw [subtreeNodes_of_lt seq hr, treeOmegaProd_of_lt seq p hr, Finset.prod_singleton,
      spRelOmega_base seq p hr]
  | i + 1, hi, r, hr => by
    have hi' : i < m - 1 := by omega
    obtain ⟨hdisj, hunion⟩ := subtreeNodes_partition seq i (by omega)
    rw [activeForest_succ, Finset.mem_insert] at hr
    rcases hr with rfl | hr
    · have hnot_mi : ∀ u ∈ activeForest m seq.steps i, m + i ∉ seq.subtreeNodes u := fun u hu hm ↦
        Nat.lt_irrefl _ (Finset.mem_range.mp (hunion ▸ Finset.mem_biUnion.mpr ⟨u, hu, hm⟩))
      have hdisj_lr := hdisj (seq.left_mem i hi') (seq.right_mem i hi') (seq.ne_idx i hi')
      have hnot_union : m + i ∉ seq.subtreeNodes (seq.steps i).leftIdx ∪
          seq.subtreeNodes (seq.steps i).rightIdx := by
        rw [Finset.mem_union, not_or]
        exact ⟨hnot_mi _ (seq.left_mem i hi'), hnot_mi _ (seq.right_mem i hi')⟩
      rw [subtreeNodes_of_step seq hi', Finset.prod_insert hnot_union,
        Finset.prod_union hdisj_lr, treeOmegaProd_of_step seq p hi',
        prod_subtreeNodes_eq_treeOmegaProd seq p i (by omega) _ (seq.left_mem i hi'),
        prod_subtreeNodes_eq_treeOmegaProd seq p i (by omega) _ (seq.right_mem i hi')]
    · exact prod_subtreeNodes_eq_treeOmegaProd seq p i (by omega) r
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))

theorem prod_spRelOmega_eq_treeOmegaProd {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) :
    ∏ r ∈ Finset.range (2 * m - 1), spRelOmega seq p r = seq.treeOmegaProd p (2 * m - 2) := by
  rw [← subtreeNodes_root seq]
  refine prod_subtreeNodes_eq_treeOmegaProd seq p (m - 1) le_rfl (2 * m - 2) ?_
  rw [activeForest_final seq]; exact Finset.mem_singleton_self _

/-- Helper for `blockStepEdge` parameterized by an explicit operation and block equality. -/
noncomputable def blockStepEdgeAux {m : ℕ} (seq : SeriesParallelSeq m) (i : ℕ)
    (op : SeriesParallelOp) (B : TwoTerminalBlock)
    (hstep : B = match op with
      | .parallel => parallelBlock (seq.block (seq.steps i).leftIdx)
          (seq.block (seq.steps i).rightIdx)
      | .series => seriesBlock (seq.block (seq.steps i).leftIdx)
          (seq.block (seq.steps i).rightIdx))
    (e : E(B.tt.graph)) :
    E((seq.block (seq.steps i).leftIdx).tt.graph) ⊕
      E((seq.block (seq.steps i).rightIdx).tt.graph) := by
  cases op <;> subst hstep
  · rcases e with ⟨e₁ | e₂, he⟩
    · exact Sum.inl ⟨e₁, he⟩
    · exact Sum.inr ⟨e₂, he⟩
  · rcases e with ⟨e₁ | e₂, he⟩
    · exact Sum.inl ⟨e₁, he⟩
    · exact Sum.inr ⟨e₂, he⟩

theorem blockStepEdgeAux_inl {m : ℕ} (seq : SeriesParallelSeq m) (i : ℕ)
    (op : SeriesParallelOp) (B : TwoTerminalBlock)
    (hstep : B = match op with
      | .parallel => parallelBlock (seq.block (seq.steps i).leftIdx)
          (seq.block (seq.steps i).rightIdx)
      | .series => seriesBlock (seq.block (seq.steps i).leftIdx)
          (seq.block (seq.steps i).rightIdx))
    (hE : B.E = ((seq.block (seq.steps i).leftIdx).E ⊕
      (seq.block (seq.steps i).rightIdx).E))
    (g₁ : (seq.block (seq.steps i).leftIdx).E)
    (hg₁ : g₁ ∈ E((seq.block (seq.steps i).leftIdx).tt.graph))
    (hmem : cast hE.symm (Sum.inl g₁) ∈ E(B.tt.graph)) :
    blockStepEdgeAux seq i op B hstep ⟨cast hE.symm (Sum.inl g₁), hmem⟩ = Sum.inl ⟨g₁, hg₁⟩ := by
  cases op <;> subst hstep <;> dsimp only [parallelBlock, seriesBlock] at hE <;>
    revert hmem <;> generalize hE.symm = hE' <;>
    have hE0 : hE' = rfl := Subsingleton.elim _ _ <;> subst hE0 <;> intro hmem <;> rfl

theorem blockStepEdgeAux_inr {m : ℕ} (seq : SeriesParallelSeq m) (i : ℕ)
    (op : SeriesParallelOp) (B : TwoTerminalBlock)
    (hstep : B = match op with
      | .parallel => parallelBlock (seq.block (seq.steps i).leftIdx)
          (seq.block (seq.steps i).rightIdx)
      | .series => seriesBlock (seq.block (seq.steps i).leftIdx)
          (seq.block (seq.steps i).rightIdx))
    (hE : B.E = ((seq.block (seq.steps i).leftIdx).E ⊕
      (seq.block (seq.steps i).rightIdx).E))
    (g₂ : (seq.block (seq.steps i).rightIdx).E)
    (hg₂ : g₂ ∈ E((seq.block (seq.steps i).rightIdx).tt.graph))
    (hmem : cast hE.symm (Sum.inr g₂) ∈ E(B.tt.graph)) :
    blockStepEdgeAux seq i op B hstep ⟨cast hE.symm (Sum.inr g₂), hmem⟩ = Sum.inr ⟨g₂, hg₂⟩ := by
  cases op <;> subst hstep <;> dsimp only [parallelBlock, seriesBlock] at hE <;>
    revert hmem <;> generalize hE.symm = hE' <;>
    have hE0 : hE' = rfl := Subsingleton.elim _ _ <;> subst hE0 <;> intro hmem <;> rfl

/-- Decompose an edge of a composite block `seq.block r` into an edge of its left or right
child block. -/
noncomputable def blockStepEdge {m : ℕ} (seq : SeriesParallelSeq m) {r : ℕ}
    (hr : ¬ r < m) (hi : r - m < m - 1) (e : E((seq.block r).tt.graph)) :
    E((seq.block (seq.steps (r - m)).leftIdx).tt.graph) ⊕
      E((seq.block (seq.steps (r - m)).rightIdx).tt.graph) :=
  blockStepEdgeAux seq (r - m) (seq.steps (r - m)).op (seq.block r) (by
    have h1 : m + (r - m) = r := by omega
    have hstep := seq.block_of_step hi
    rwa [h1] at hstep) e

/-- Leaf edge index in `Fin m` associated to each edge of `(seq.block r).tt.graph`. -/
noncomputable def blockLeafIdx {m : ℕ} (seq : SeriesParallelSeq m) (r : ℕ) :
    E((seq.block r).tt.graph) → Fin m :=
  if hr : r < m then fun _ ↦ ⟨r, hr⟩
  else if hi : r - m < m - 1 then
    have hl : (seq.steps (r - m)).leftIdx < r := by have := leftIdx_lt_add seq hi; omega
    have hr' : (seq.steps (r - m)).rightIdx < r := by have := rightIdx_lt_add seq hi; omega
    fun e ↦ Sum.elim (blockLeafIdx seq (seq.steps (r - m)).leftIdx)
      (blockLeafIdx seq (seq.steps (r - m)).rightIdx) (blockStepEdge seq hr hi e)
  else fun _ ↦ ⟨0, seq.one_le⟩
termination_by r

/-- Edge reliability assignment induced on `E((seq.block r).tt.graph)` by `p : Fin m → ℝ`. -/
noncomputable def blockEdgeProb {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) (r : ℕ)
    (e : E((seq.block r).tt.graph)) : ℝ := p (seq.blockLeafIdx r e)

/-- Edge reliability assignment induced on the root multigraph `seq.rootBlock.tt.graph`. -/
noncomputable def rootEdgeProb {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) :
    E(seq.rootBlock.tt.graph) → ℝ := seq.blockEdgeProb p (2 * m - 2)

theorem blockEdgeProb_eq_comp_blockLeafIdx {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    (r : ℕ) (e : E((seq.block r).tt.graph)) :
    seq.blockEdgeProb p r e = p (seq.blockLeafIdx r e) := rfl

theorem blockLeafIdx_of_lt {m : ℕ} (seq : SeriesParallelSeq m) {r : ℕ} (hr : r < m)
    (e : E((seq.block r).tt.graph)) :
    seq.blockLeafIdx r e = ⟨r, hr⟩ := by
  rw [blockLeafIdx]; simp only [hr, ↓reduceDIte]

theorem blockEdgeProb_step_inl {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    {r : ℕ} (hr : ¬ r < m) (hi : r - m < m - 1) (B : TwoTerminalBlock)
    (hB : seq.block r = B) (hE : B.E = ((seq.block (seq.steps (r - m)).leftIdx).E ⊕
      (seq.block (seq.steps (r - m)).rightIdx).E))
    (g₁ : (seq.block (seq.steps (r - m)).leftIdx).E)
    (hg₁ : g₁ ∈ E((seq.block (seq.steps (r - m)).leftIdx).tt.graph))
    (hmem : cast (congrArg TwoTerminalBlock.E hB.symm)
      (cast (congrArg id hE.symm) (Sum.inl g₁)) ∈ E((seq.block r).tt.graph)) :
    seq.blockEdgeProb p r
        ⟨cast (congrArg TwoTerminalBlock.E hB.symm)
          (cast (congrArg id hE.symm) (Sum.inl g₁)), hmem⟩ =
      seq.blockEdgeProb p (seq.steps (r - m)).leftIdx ⟨g₁, hg₁⟩ := by
  simp only [blockEdgeProb]; congr 1
  rw [blockLeafIdx]; simp only [hr, hi, ↓reduceDIte]
  have hbe : blockStepEdge seq hr hi
      ⟨cast (congrArg TwoTerminalBlock.E hB.symm)
        (cast (congrArg id hE.symm) (Sum.inl g₁)), hmem⟩ = Sum.inl ⟨g₁, hg₁⟩ := by
    dsimp only [blockStepEdge]
    revert hmem; generalize_proofs pf₁ pf₂ hstep; revert pf₁ pf₂ hstep
    generalize seq.block r = B' at hB ⊢
    subst hB; intro pf₁ pf₂ hstep hmem; simp only [cast_eq] at hmem ⊢
    exact blockStepEdgeAux_inl seq (r - m) _ B' hstep hE g₁ hg₁ hmem
  rw [hbe]; rfl

theorem blockEdgeProb_step_inr {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ)
    {r : ℕ} (hr : ¬ r < m) (hi : r - m < m - 1) (B : TwoTerminalBlock)
    (hB : seq.block r = B) (hE : B.E = ((seq.block (seq.steps (r - m)).leftIdx).E ⊕
      (seq.block (seq.steps (r - m)).rightIdx).E))
    (g₂ : (seq.block (seq.steps (r - m)).rightIdx).E)
    (hg₂ : g₂ ∈ E((seq.block (seq.steps (r - m)).rightIdx).tt.graph))
    (hmem : cast (congrArg TwoTerminalBlock.E hB.symm)
      (cast (congrArg id hE.symm) (Sum.inr g₂)) ∈ E((seq.block r).tt.graph)) :
    seq.blockEdgeProb p r
        ⟨cast (congrArg TwoTerminalBlock.E hB.symm)
          (cast (congrArg id hE.symm) (Sum.inr g₂)), hmem⟩ =
      seq.blockEdgeProb p (seq.steps (r - m)).rightIdx ⟨g₂, hg₂⟩ := by
  simp only [blockEdgeProb]; congr 1
  rw [blockLeafIdx]; simp only [hr, hi, ↓reduceDIte]
  have hbe : blockStepEdge seq hr hi
      ⟨cast (congrArg TwoTerminalBlock.E hB.symm)
        (cast (congrArg id hE.symm) (Sum.inr g₂)), hmem⟩ = Sum.inr ⟨g₂, hg₂⟩ := by
    dsimp only [blockStepEdge]
    revert hmem; generalize_proofs pf₁ pf₂ hstep; revert pf₁ pf₂ hstep
    generalize seq.block r = B' at hB ⊢
    subst hB; intro pf₁ pf₂ hstep hmem; simp only [cast_eq] at hmem ⊢
    exact blockStepEdgeAux_inr seq (r - m) _ B' hstep hE g₂ hg₂ hmem
  rw [hbe]; rfl

end SeriesParallelSeq

theorem algComputeReliability_def {m : ℕ} (seq : SeriesParallelSeq m) (p : Fin m → ℝ) :
    algComputeReliability seq p =
      spRelY seq p (2 * m - 2) * ∏ r ∈ Finset.range (2 * m - 1), spRelOmega seq p r := rfl

end Papers.arxiv_2107_13333
