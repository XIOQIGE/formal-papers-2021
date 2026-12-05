module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, Luis R. Fuentes, Carlos A.
   Martinez, "Multilattice graphs and perfect domination", arXiv:2107.13615,
   https://arxiv.org/abs/2107.13615. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Data.List.Chain

/-!
# Ternary Cube Compounds $\Gamma_n$ and Their Tercube and Lattice Embeddings

This module formalizes the $1$-dimensional ternary tree of triangles $T_1$, the ternary $n$-cube
compound graphs $\Gamma_n = T_1^{\square n}$, their isometric $n$-tercube embeddings
$Q_n^3 \hookrightarrow \Gamma_n$, codimension-$1$ shared $(n-1)$-subtercubes, and their Table I
integer-lattice embeddings $\Lambda_n \hookrightarrow \Gamma_n$ from Dejter, Fuentes, and
Araujo / Martinez (`arXiv:2107.13615`, `dm051022.tex`, Remark `ter` and Section 4).

## Main declarations

- **1-dimensional ternary tree of triangles $T_1$**: `TriNode`, `TriVertex`, `triNodeNil`,
  `triNodeParent`, `triNodeSelf`, `triTree`, `connected_triTree`, `dist_triTree_le_one_iff`,
  `triTreeNeighbors`, `card_neighborFinset_triTree` ($4$-regularity), `isRegularOfDegree_triTree`,
  `triVertex`, `triVertex_adj_iff`, `triTriangleEmb`, `existsUnique_triNode_of_adj`.
- **Ternary $n$-cube compound $\Gamma_n$ and embeddings**: `ternaryCompoundGraph`,
  `connected_ternaryCompoundGraph`, `tercubeEmbedding`, `dist_tercubeEmbedding`, `triNodeAdj`,
  `range_tercubeEmbedding_inter_eq`, `subtercubeEmbedding`, `altList`, `altTriVertex`,
  `latticeToTriTreeEmbOfPair`, `latticeToTriTreeEmb`, `latticeEmbeddingTernaryCompoundOfAxes`,
  `latticeEmbeddingTernaryCompound`.

## Source correspondence

- `dm051022.tex`:
  - Remark `ter` and Section 4 ($T_1$, $\Gamma_n$, codimension-$1$ glued subtercubes, Table I):
    `triTree`, `ternaryCompoundGraph`, `tercubeEmbedding`, `subtercubeEmbedding`,
    `latticeEmbeddingTernaryCompoundOfAxes`, `latticeEmbeddingTernaryCompound`.
- The $81$-vertex $2$-hive $[[\emptyset]] \subset \Gamma_2$ and Theorem `6c` are formalized in
  `Papers/arxiv_2107_13615/HiveTwoPDS.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_13615

open SimpleGraph

/-! ### 1. The 1-Dimensional Ternary Tree of Triangles $T_1$ -/

section TriTree

private lemma isChain_tail {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.IsChain R) : l.tail.IsChain R := by
  cases h with | nil => exact .nil | singleton _ => exact .nil | cons_cons _ h' => exact h'

private lemma getLast_tail_eq_getLast {α : Type*} {l : List α} (ht : l.tail ≠ [])
    (hl : l ≠ []) : l.tail.getLast ht = l.getLast hl := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons _ m => simp [List.getLast_cons (by simpa using ht : m ≠ [])]

/-- Nodes of the dual $3$-regular tree indexing triangles ($1$-tercubes) of $T_1$. -/
abbrev TriNode : Type := { t : List (Fin 3) // t.IsChain (· ≠ ·) }

/-- Vertices of $T_1$: nonempty reduced words over $\mathrm{Fin}\,3$. -/
abbrev TriVertex : Type := { w : List (Fin 3) // w ≠ [] ∧ w.IsChain (· ≠ ·) }

/-- The root triangle node of $T_1$, represented by the empty word. -/
def triNodeNil : TriNode := ⟨[], .nil⟩

@[simp, grind =]
lemma triNodeNil_val : triNodeNil.1 = [] := rfl

/-- The parent triangle node containing a vertex `u : TriVertex`. -/
def triNodeParent (u : TriVertex) : TriNode := ⟨u.1.tail, by exact isChain_tail u.2.2⟩

@[simp, grind =]
lemma triNodeParent_val (u : TriVertex) : (triNodeParent u).1 = u.1.tail := rfl

/-- The child triangle node rooted at a vertex `u : TriVertex`. -/
def triNodeSelf (u : TriVertex) : TriNode := ⟨u.1, u.2.2⟩

@[simp, grind =]
lemma triNodeSelf_val (u : TriVertex) : (triNodeSelf u).1 = u.1 := rfl

/-- The $1$-dimensional ternary tree of triangles $T_1$. -/
def triTree : SimpleGraph TriVertex where
  Adj u v := u ≠ v ∧ (u.1.tail = v.1.tail ∨ u.1.tail = v.1 ∨ u.1 = v.1.tail)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with h1 | h2 | h3
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr h2.symm)
    · exact Or.inr (Or.inl h3.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency on `triTree`. -/
instance instDecidableRelTriTreeAdj : DecidableRel triTree.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u.1.tail = v.1.tail ∨ u.1.tail = v.1 ∨ u.1 = v.1.tail)))

lemma triTree_def :
    triTree = { Adj := fun u v ↦ u ≠ v ∧ (u.1.tail = v.1.tail ∨ u.1.tail = v.1 ∨ u.1 = v.1.tail)
                symm := triTree.symm
                loopless := triTree.loopless } := rfl

@[simp, grind =]
lemma triTree_adj {u v : TriVertex} :
    triTree.Adj u v ↔ u ≠ v ∧ (u.1.tail = v.1.tail ∨ u.1.tail = v.1 ∨ u.1 = v.1.tail) := Iff.rfl

/-- Vertex of triangle `t : TriNode` at color `c : Fin 3`. -/
def triVertex (t : TriNode) (c : Fin 3) : TriVertex :=
  match ht : t.1 with
  | [] => ⟨[c], List.cons_ne_nil c [], List.isChain_singleton c⟩
  | a :: w =>
    if hca : c = a then ⟨a :: w, List.cons_ne_nil a w, ht ▸ t.2⟩
    else ⟨c :: a :: w, List.cons_ne_nil c (a :: w), List.isChain_cons_cons.mpr ⟨hca, ht ▸ t.2⟩⟩

@[simp]
lemma triVertex_nil (c : Fin 3) :
    triVertex triNodeNil c = ⟨[c], List.cons_ne_nil c [], List.isChain_singleton c⟩ := rfl

@[simp]
lemma triVertex_nil_val (c : Fin 3) : (triVertex triNodeNil c).1 = [c] := rfl

@[simp]
lemma triVertex_cons_self {a : Fin 3} {w : List (Fin 3)} (hw : (a :: w).IsChain (· ≠ ·)) :
    (triVertex ⟨a :: w, hw⟩ a).1 = a :: w := by simp [triVertex]

@[simp]
lemma triVertex_cons_ne {a c : Fin 3} {w : List (Fin 3)} (hw : (a :: w).IsChain (· ≠ ·))
    (hca : c ≠ a) : (triVertex ⟨a :: w, hw⟩ c).1 = c :: a :: w := by simp [triVertex, hca]

/-- Word representation of a vertex in a singleton branch triangle. -/
@[simp]
lemma triVertex_singleton_val (a c : Fin 3) :
    (triVertex ⟨[a], List.isChain_singleton a⟩ c).1 = if c = a then [a] else [c, a] := by
  by_cases hca : c = a <;> simp [triVertex, hca]

@[simp, grind =]
lemma triVertex_head (t : TriNode) (c : Fin 3) :
    (triVertex t c).1.head (triVertex t c).2.1 = c := by
  rcases t with ⟨l, hl⟩; cases l with
  | nil => rfl
  | cons a w => by_cases hca : c = a <;> simp [triVertex, hca]

/-- Color indexing within a fixed triangle `t : TriNode` is injective. -/
lemma triVertex_injective (t : TriNode) : Function.Injective (triVertex t) := fun _ _ h ↦ by
  simpa only [triVertex_head] using congrArg (fun u : TriVertex ↦ u.1.head u.2.1) h

/-- A vertex `u : TriVertex` belongs to triangle `t` iff `u.1 = t.1` or `u.1.tail = t.1`. -/
lemma triVertex_mem_iff (t : TriNode) (u : TriVertex) :
    u ∈ Set.range (triVertex t) ↔ u.1 = t.1 ∨ u.1.tail = t.1 := by
  constructor
  · rintro ⟨c, rfl⟩; rcases t with ⟨l, hl⟩; cases l with
    | nil => right; rfl
    | cons a w => by_cases hca : c = a <;> [left; right] <;> simp [triVertex, hca]
  · rintro (h | h)
    · rcases t with ⟨l, hl⟩; cases l with
      | nil => exact False.elim (u.2.1 h)
      | cons a w => exact ⟨a, Subtype.ext (by simp [triVertex, h])⟩
    · rcases u with ⟨w, hwne, hwch⟩; cases w with
      | nil => exact False.elim (hwne rfl)
      | cons c w' =>
        simp only [List.tail_cons] at h; refine ⟨c, Subtype.ext ?_⟩
        rcases t with ⟨l, hl⟩; cases l with
        | nil => simp [triVertex, h]
        | cons a w'' =>
          have hca : c ≠ a := (List.isChain_cons_cons.mp (by simpa [h] using hwch)).1
          simp [triVertex, hca, h]

/-- Each vertex `u : TriVertex` lies in exactly its parent triangle and child triangle. -/
lemma triNode_mem_range_triVertex_iff (t : TriNode) (u : TriVertex) :
    u ∈ Set.range (triVertex t) ↔ t = triNodeParent u ∨ t = triNodeSelf u := by
  rw [triVertex_mem_iff, or_comm]; simp only [Subtype.ext_iff, triNodeParent, triNodeSelf, eq_comm]

@[grind =]
lemma triVertex_adj_iff (t : TriNode) {c₁ c₂ : Fin 3} :
    triTree.Adj (triVertex t c₁) (triVertex t c₂) ↔ c₁ ≠ c₂ := by
  constructor
  · intro h hc; subst hc; exact h.1 rfl
  · intro hne; refine ⟨fun h ↦ hne (triVertex_injective t h), ?_⟩
    have h₁ := (triVertex_mem_iff t (triVertex t c₁)).mp ⟨c₁, rfl⟩
    have h₂ := (triVertex_mem_iff t (triVertex t c₂)).mp ⟨c₂, rfl⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact False.elim (hne (triVertex_injective t (Subtype.ext (h₁.trans h₂.symm))))
    · exact Or.inr (Or.inr (h₁.trans h₂.symm))
    · exact Or.inr (Or.inl (h₁.trans h₂.symm))
    · exact Or.inl (h₁.trans h₂.symm)

/-- Canonical $K_3$ triangle graph embedding onto triangle `t : TriNode` in `triTree`. -/
def triTriangleEmb (t : TriNode) : (⊤ : SimpleGraph (Fin 3)) ↪g triTree where
  toFun := triVertex t
  inj' := by exact triVertex_injective t
  map_rel_iff' {a b} := by
    change triTree.Adj (triVertex t a) (triVertex t b) ↔ a ≠ b; exact triVertex_adj_iff t

@[simp, grind =]
lemma triTriangleEmb_apply (t : TriNode) (c : Fin 3) :
    triTriangleEmb t c = triVertex t c := rfl

private lemma triVertex_mem_length {t : TriNode} {u : TriVertex}
    (h : u ∈ Set.range (triVertex t)) :
    (u.1 = t.1 ∧ u.1.length = t.1.length) ∨
      (u.1.tail = t.1 ∧ u.1.length = t.1.length + 1) := by
  rw [triVertex_mem_iff] at h; have hp := List.length_pos_iff.mpr u.2.1
  rcases h with h | h
  · exact Or.inl ⟨h, congrArg List.length h⟩
  · refine Or.inr ⟨h, ?_⟩; have hl := congrArg List.length h; rw [List.length_tail] at hl; omega

private lemma triNode_unique_of_tail_eq {u v : TriVertex} (h : u.1.tail = v.1) :
    ∃! t : TriNode, u ∈ Set.range (triVertex t) ∧ v ∈ Set.range (triVertex t) := by
  have hpu := List.length_pos_iff.mpr u.2.1
  have hl_tail : u.1.tail.length = v.1.length := congrArg List.length h
  rw [List.length_tail] at hl_tail
  refine ⟨triNodeParent u, ⟨(triVertex_mem_iff _ _).mpr (Or.inr rfl),
    (triVertex_mem_iff _ _).mpr (Or.inl h.symm)⟩, fun t ⟨hu, hv⟩ ↦ ?_⟩
  rcases triVertex_mem_length hu with ⟨_, l1⟩ | ⟨ht1, _⟩ <;>
    rcases triVertex_mem_length hv with ⟨_, l2⟩ | ⟨_, l2⟩ <;>
    first | exact Subtype.ext ht1.symm | omega

/-- Every edge of `triTree` belongs to a unique triangle `t : TriNode`. -/
theorem existsUnique_triNode_of_adj {u v : TriVertex} (h : triTree.Adj u v) :
    ∃! t : TriNode, u ∈ Set.range (triVertex t) ∧ v ∈ Set.range (triVertex t) := by
  have hpu := List.length_pos_iff.mpr u.2.1; have hpv := List.length_pos_iff.mpr v.2.1
  rcases h.2 with h1 | h2 | h3
  · have hl1 := congrArg List.length h1; rw [List.length_tail, List.length_tail] at hl1
    refine ⟨triNodeParent u, ⟨(triVertex_mem_iff _ _).mpr (Or.inr rfl),
      (triVertex_mem_iff _ _).mpr (Or.inr h1.symm)⟩, fun t ⟨hu, hv⟩ ↦ ?_⟩
    rcases triVertex_mem_length hu with ⟨s1, l1⟩ | ⟨s1, _⟩ <;>
      rcases triVertex_mem_length hv with ⟨s2, l2⟩ | ⟨_, l2⟩
    · exact False.elim (h.1 (Subtype.ext (s1.trans s2.symm)))
    · omega
    · omega
    · exact Subtype.ext s1.symm
  · exact triNode_unique_of_tail_eq h2
  · simpa only [and_comm] using triNode_unique_of_tail_eq h3.symm

private lemma reachable_triVertex_base :
    ∀ (n : ℕ) (u : TriVertex), u.1.length ≤ n → triTree.Reachable u (triVertex triNodeNil 0)
  | 0, u, hlen => by have := List.length_pos_iff.mpr u.2.1; omega
  | n + 1, u, hlen => by
    rcases u with ⟨w, hwne, hwch⟩; cases w with
    | nil => exact False.elim (hwne rfl)
    | cons a l => cases l with
      | nil =>
        by_cases ha : a = 0
        · subst ha; exact Reachable.refl _
        · exact Adj.reachable ⟨fun h ↦ ha (by simpa using congrArg (fun z : TriVertex ↦ z.1) h),
            Or.inl rfl⟩
      | cons b l' =>
        let v : TriVertex := ⟨b :: l', List.cons_ne_nil b l', isChain_tail hwch⟩
        have hadj : triTree.Adj ⟨a :: b :: l', hwne, hwch⟩ v :=
          ⟨fun hEq ↦ by simpa [v] using congrArg (fun x : TriVertex ↦ x.1.length) hEq,
            Or.inr (Or.inl rfl)⟩
        exact hadj.reachable.trans (reachable_triVertex_base n v
          (by simp only [List.length_cons] at hlen; simpa [v] using Nat.le_of_lt_succ hlen))

/-- The ternary tree of triangles $T_1$ is connected. -/
theorem connected_triTree : triTree.Connected where
  preconnected u v := (reachable_triVertex_base u.1.length u le_rfl).trans
    (reachable_triVertex_base v.1.length v le_rfl).symm
  nonempty := ⟨triVertex triNodeNil 0⟩

private lemma adj_dist_eq_one_of_connected {V : Type*} {G : SimpleGraph V}
    (hc : G.Connected) {u v : V} (h : G.Adj u v) : G.dist u v = 1 := by
  have hle : G.dist u v ≤ 1 := by simpa using G.dist_le (Walk.cons h .nil)
  have hne : G.dist u v ≠ 0 := mt hc.dist_eq_zero_iff.mp h.ne; omega

/-- Two vertices in `triTree` have graph distance at most `1` iff they are equal or adjacent. -/
lemma dist_triTree_le_one_iff {u v : TriVertex} :
    triTree.dist u v ≤ 1 ↔ u = v ∨ triTree.Adj u v := by
  constructor
  · intro hdist; obtain ⟨w, hw⟩ := connected_triTree.exists_walk_length_eq_dist u v
    cases w with
    | nil => left; rfl
    | @cons _ _ _ hadj q => cases q with
      | nil => right; exact hadj
      | cons _ _ => simp only [Walk.length_cons] at hw; omega
  · rintro (rfl | hadj)
    · simp
    · exact (adj_dist_eq_one_of_connected connected_triTree hadj).le

/-- Explicit $4$-element neighbor finset of `u : TriVertex` in `triTree`. -/
def triTreeNeighbors (u : TriVertex) : Finset TriVertex :=
  (Finset.univ.image (triVertex (triNodeParent u)) ∪
    Finset.univ.image (triVertex (triNodeSelf u))).erase u

@[simp, grind =]
lemma mem_triTreeNeighbors {u v : TriVertex} :
    v ∈ triTreeNeighbors u ↔ triTree.Adj u v := by
  simp only [triTreeNeighbors, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, ne_eq]
  change (v ≠ u ∧ (v ∈ Set.range (triVertex (triNodeParent u)) ∨
    v ∈ Set.range (triVertex (triNodeSelf u)))) ↔ triTree.Adj u v
  rw [triVertex_mem_iff, triVertex_mem_iff, triTree_adj]; simp only [triNodeParent, triNodeSelf]
  constructor
  · rintro ⟨hne, (h1 | h1) | (h2 | h2)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h1.symm)⟩
    · exact ⟨hne.symm, Or.inl h1.symm⟩
    · exact False.elim (hne (Subtype.ext h2))
    · exact ⟨hne.symm, Or.inr (Or.inr h2.symm)⟩
  · rintro ⟨hne, h1 | h2 | h3⟩
    · exact ⟨hne.symm, Or.inl (Or.inr h1.symm)⟩
    · exact ⟨hne.symm, Or.inl (Or.inl h2.symm)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h3.symm)⟩

/-- Finite neighbor-set instance on `triTree`. -/
instance instFintypeTriTreeNeighborSet (u : TriVertex) : Fintype (triTree.neighborSet u) :=
  Fintype.ofFinset (triTreeNeighbors u) fun _ ↦ mem_triTreeNeighbors

lemma triTree_neighborFinset (u : TriVertex) :
    triTree.neighborFinset u = triTreeNeighbors u := by
  ext v; simp only [mem_neighborFinset, mem_triTreeNeighbors]

/-- Every vertex of $T_1$ (`triTree`) has `neighborFinset` cardinality `4`. -/
theorem card_neighborFinset_triTree (u : TriVertex) :
    (triTree.neighborFinset u).card = 4 := by
  rw [triTree_neighborFinset, triTreeNeighbors]
  set A : Finset TriVertex := Finset.univ.image (triVertex (triNodeParent u))
  set B : Finset TriVertex := Finset.univ.image (triVertex (triNodeSelf u))
  have hA : A.card = 3 := by
    rw [Finset.card_image_of_injective _ (triVertex_injective _), Finset.card_fin]
  have hB : B.card = 3 := by
    rw [Finset.card_image_of_injective _ (triVertex_injective _), Finset.card_fin]
  have huA : u ∈ A := Finset.mem_image.mpr
    (let ⟨c, hc⟩ := (triVertex_mem_iff _ _).mpr (Or.inr rfl); ⟨c, Finset.mem_univ c, hc⟩)
  have huB : u ∈ B := Finset.mem_image.mpr
    (let ⟨c, hc⟩ := (triVertex_mem_iff _ _).mpr (Or.inl rfl); ⟨c, Finset.mem_univ c, hc⟩)
  have hAB : A ∩ B = {u} := by
    ext v; simp only [Finset.mem_inter, Finset.mem_singleton]; constructor
    · rintro ⟨hvA, hvB⟩
      rcases triVertex_mem_length (by simpa [A] using hvA) with ⟨_, l1⟩ | ⟨_, l1⟩ <;>
        rcases triVertex_mem_length (by simpa [B] using hvB) with ⟨h2, l2⟩ | ⟨_, l2⟩ <;>
        first
        | exact Subtype.ext h2
        | (simp only [triNodeParent, triNodeSelf, List.length_tail] at l1 l2
           have := List.length_pos_iff.mpr u.2.1; omega)
    · rintro rfl; exact ⟨huA, huB⟩
  have hcu := Finset.card_union_add_card_inter A B
  rw [hA, hB, hAB, Finset.card_singleton] at hcu
  have hce := Finset.card_erase_add_one (Finset.mem_union_left B huA); omega

/-- Every vertex of $T_1$ (`triTree`) has degree `4`. -/
@[simp]
theorem triTree_degree (u : TriVertex) : triTree.degree u = 4 := by
  rw [← card_neighborFinset_eq_degree, card_neighborFinset_triTree]

/-- The ternary tree of triangles $T_1$ is $4$-regular. -/
theorem isRegularOfDegree_triTree : triTree.IsRegularOfDegree 4 := triTree_degree

end TriTree

/-! ### 2. Ternary $n$-Cube Compound $\Gamma_n$, Tercube Embeddings, and Lattice Embeddings -/

section TernaryCompound

/-- The ternary $n$-cube compound graph $\Gamma_n = T_1^{\square n}$. -/
def ternaryCompoundGraph (n : ℕ) : SimpleGraph (Fin n → TriVertex) :=
  SimpleGraph.boxPower n triTree

lemma ternaryCompoundGraph_def (n : ℕ) :
    ternaryCompoundGraph n = SimpleGraph.boxPower n triTree := rfl

@[simp, grind =]
lemma ternaryCompoundGraph_adj {n : ℕ} {u v : Fin n → TriVertex} :
    (ternaryCompoundGraph n).Adj u v ↔
      ∃ i : Fin n, triTree.Adj (u i) (v i) ∧ ∀ j : Fin n, j ≠ i → u j = v j := Iff.rfl

/-- The ternary $n$-cube compound $\Gamma_n$ is connected for all $n$. -/
theorem connected_ternaryCompoundGraph (n : ℕ) : (ternaryCompoundGraph n).Connected :=
  SimpleGraph.boxPower_connected connected_triTree

/-- Canonical isometric embedding of $Q_n^3$ (`uniformHammingGraph n 3`) into $\Gamma_n$. -/
def tercubeEmbedding {n : ℕ} (t : Fin n → TriNode) :
    SimpleGraph.uniformHammingGraph n 3 ↪g ternaryCompoundGraph n where
  toFun x i := triVertex (t i) (x i)
  inj' := by intro x y h; exact funext fun i ↦ triVertex_injective (t i) (congrFun h i)
  map_rel_iff' {x y} := by
    change (ternaryCompoundGraph n).Adj (fun i ↦ triVertex (t i) (x i))
      (fun i ↦ triVertex (t i) (y i)) ↔ (uniformHammingGraph n 3).Adj x y
    simp only [ternaryCompoundGraph_adj, uniformHammingGraph_adj]
    refine exists_congr fun i ↦ ?_; rw [triVertex_adj_iff]
    exact and_congr Iff.rfl (forall_congr' fun j ↦ imp_congr_right fun _ ↦
      (triVertex_injective (t j)).eq_iff)

@[simp, grind =]
lemma tercubeEmbedding_apply {n : ℕ} (t : Fin n → TriNode) (x : Fin n → Fin 3)
    (i : Fin n) : tercubeEmbedding t x i = triVertex (t i) (x i) := rfl

/-- Every $n$-tercube embedding `tercubeEmbedding t` is an isometry for graph distance. -/
theorem dist_tercubeEmbedding {n : ℕ} (t : Fin n → TriNode) (x y : Fin n → Fin 3) :
    (ternaryCompoundGraph n).dist (tercubeEmbedding t x) (tercubeEmbedding t y) =
      hammingDist x y := by
  change (SimpleGraph.boxPower n triTree).dist (tercubeEmbedding t x) (tercubeEmbedding t y) =
    hammingDist x y
  rw [boxPower_def, dist_piBoxProd (fun _ ↦ connected_triTree)]
  have hterm : ∀ i : Fin n,
      triTree.dist (tercubeEmbedding t x i) (tercubeEmbedding t y i) =
        if x i ≠ y i then 1 else 0 := fun i ↦ by
    by_cases hxy : x i = y i
    · simp [hxy]
    · have hadj : triTree.Adj (triVertex (t i) (x i)) (triVertex (t i) (y i)) :=
        (triVertex_adj_iff (t i)).mpr hxy
      simpa [hxy] using adj_dist_eq_one_of_connected connected_triTree hadj
  simp_rw [hterm, hammingDist, Finset.card_filter]

/-- Adjacency of triangle nodes in the dual $3$-regular tree of $T_1$. -/
def triNodeAdj (s t : TriNode) : Prop := s ≠ t ∧ (s.1.tail = t.1 ∨ t.1.tail = s.1)

lemma triNodeAdj_def (s t : TriNode) :
    triNodeAdj s t = (s ≠ t ∧ (s.1.tail = t.1 ∨ t.1.tail = s.1)) := rfl

private lemma existsUnique_inter_of_tail_eq {s t : TriNode} (hst : s ≠ t) (h : s.1.tail = t.1) :
    ∃! u₀ : TriVertex, u₀ ∈ Set.range (triVertex s) ∩ Set.range (triVertex t) := by
  have hs : s.1 ≠ [] := fun hs ↦ hst (Subtype.ext (hs.trans (by simpa [hs] using h)))
  have hps := List.length_pos_iff.mpr hs
  have hl : s.1.tail.length = t.1.length := congrArg List.length h; rw [List.length_tail] at hl
  let u₀ : TriVertex := ⟨s.1, hs, s.2⟩
  refine ⟨u₀, ⟨(triVertex_mem_iff s u₀).mpr (Or.inl rfl),
    (triVertex_mem_iff t u₀).mpr (Or.inr h)⟩, fun v ⟨hvs, hvt⟩ ↦ ?_⟩
  rcases triVertex_mem_length hvs with ⟨h1, _⟩ | ⟨_, l1⟩ <;>
    rcases triVertex_mem_length hvt with ⟨_, l2⟩ | ⟨_, l2⟩ <;>
    first | exact Subtype.ext h1 | omega

/-- Two adjacent triangle nodes in $T_1$ share a unique vertex. -/
lemma existsUnique_inter_triVertex_of_triNodeAdj {s t : TriNode} (h : triNodeAdj s t) :
    ∃! u₀ : TriVertex, u₀ ∈ Set.range (triVertex s) ∩ Set.range (triVertex t) := by
  rcases h.2 with h1 | h2
  · exact existsUnique_inter_of_tail_eq h.1 h1
  · simpa only [Set.inter_comm] using existsUnique_inter_of_tail_eq h.1.symm h2

/-- Characterization of the intersection of two $n$-tercubes differing in one adjacent coordinate
`i`. -/
theorem range_tercubeEmbedding_inter_eq {n : ℕ} {s t : Fin n → TriNode} {i : Fin n}
    (hagree : ∀ j : Fin n, j ≠ i → s j = t j) (hadj : triNodeAdj (s i) (t i)) :
    ∃ u₀ : TriVertex,
      Set.range (tercubeEmbedding s) ∩ Set.range (tercubeEmbedding t) =
        { v : Fin n → TriVertex |
          v i = u₀ ∧ ∀ j : Fin n, j ≠ i → v j ∈ Set.range (triVertex (s j)) } := by
  obtain ⟨u₀, hu₀, huniq⟩ := existsUnique_inter_triVertex_of_triNodeAdj hadj
  refine ⟨u₀, Set.ext fun v ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    refine ⟨huniq (tercubeEmbedding s x i) ⟨⟨x i, rfl⟩, ?_⟩, fun j _ ↦ ⟨x j, rfl⟩⟩
    rw [← congrFun hy i]; exact ⟨y i, rfl⟩
  · rintro ⟨hvi, hrest⟩
    choose x hx using fun j ↦ if hji : j = i then hji ▸ (hvi ▸ hu₀.1) else hrest j hji
    choose y hy using fun j ↦
      if hji : j = i then hji ▸ (hvi ▸ hu₀.2) else hagree j hji ▸ hrest j hji
    exact ⟨⟨x, funext hx⟩, ⟨y, funext hy⟩⟩

/-- Two $(k + 1)$-tercubes differing in a single adjacent coordinate intersect in an embedded
codimension-$1$ $k$-tercube $Q_k^3$. -/
theorem subtercubeEmbedding {k : ℕ} {s t : Fin (k + 1) → TriNode} {i : Fin (k + 1)}
    (hagree : ∀ j : Fin (k + 1), j ≠ i → s j = t j) (hadj : triNodeAdj (s i) (t i)) :
    ∃ f : SimpleGraph.uniformHammingGraph k 3 ↪g ternaryCompoundGraph (k + 1),
      Set.range f = Set.range (tercubeEmbedding s) ∩ Set.range (tercubeEmbedding t) := by
  obtain ⟨u₀, hu₀_inter⟩ := range_tercubeEmbedding_inter_eq hagree hadj
  let fn : (Fin k → Fin 3) → Fin (k + 1) → TriVertex :=
    fun x ↦ Fin.insertNth i u₀ (fun r ↦ triVertex (s (i.succAbove r)) (x r))
  let g : SimpleGraph.uniformHammingGraph k 3 ↪g ternaryCompoundGraph (k + 1) :=
    { toFun := fn
      inj' := fun x y hxy ↦ funext fun r ↦ triVertex_injective (s (i.succAbove r)) (by
        simpa only [fn, Fin.insertNth_apply_succAbove] using congrFun hxy (i.succAbove r))
      map_rel_iff' := fun {x y} ↦ by
        change (ternaryCompoundGraph (k + 1)).Adj (fn x) (fn y) ↔ (uniformHammingGraph k 3).Adj x y
        simp only [ternaryCompoundGraph_adj, uniformHammingGraph_adj]; constructor
        · rintro ⟨j, hadj_j, heq_j⟩; by_cases hji : j = i
          · subst hji; simp only [fn, Fin.insertNth_apply_same] at hadj_j
            exact False.elim (triTree.loopless.irrefl _ hadj_j)
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hji
            simp only [fn, Fin.insertNth_apply_succAbove, triVertex_adj_iff] at hadj_j
            refine ⟨r, hadj_j, fun r' hr' ↦ triVertex_injective (s (i.succAbove r')) ?_⟩
            simpa only [fn, Fin.insertNth_apply_succAbove] using
              heq_j (i.succAbove r') (Fin.succAbove_right_injective.ne hr')
        · rintro ⟨r, hadj_r, heq_r⟩; refine ⟨i.succAbove r, ?_, fun j hj ↦ ?_⟩
          · simp only [fn, Fin.insertNth_apply_succAbove, triVertex_adj_iff]; exact hadj_r
          · by_cases hji : j = i
            · subst hji; simp [fn]
            · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hji
              simp only [fn, Fin.insertNth_apply_succAbove,
                heq_r r' (fun h ↦ hj (congrArg i.succAbove h))] }
  refine ⟨g, ?_⟩; rw [hu₀_inter]; ext v; constructor
  · rintro ⟨x, rfl⟩
    refine ⟨by change fn x i = u₀; exact Fin.insertNth_apply_same _ _ _, fun j hj ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
    exact ⟨x r, by change _ = fn x _; dsimp only [fn]; rw [Fin.insertNth_apply_succAbove]⟩
  · rintro ⟨hvi, hrest⟩
    choose x hx using fun r : Fin k ↦ hrest (i.succAbove r) (Fin.succAbove_ne i r)
    refine ⟨x, funext fun j ↦ ?_⟩; change fn x j = v j; by_cases hji : j = i
    · subst hji; dsimp only [fn]; rw [Fin.insertNth_apply_same, hvi]
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hji
      dsimp only [fn]; rw [Fin.insertNth_apply_succAbove]; exact hx r

/-- Alternating word of length `k + 1` in `Fin 3` ending in `x` and alternating between `x`
and `y`. -/
def altList (x y : Fin 3) : ℕ → List (Fin 3)
  | 0 => [x] | k + 1 => (if k % 2 = 0 then y else x) :: altList x y k

private lemma altList_ne_nil (x y : Fin 3) : ∀ k : ℕ, altList x y k ≠ []
  | 0 => List.cons_ne_nil x [] | _ + 1 => List.cons_ne_nil _ _

private lemma altList_length (x y : Fin 3) : ∀ k : ℕ, (altList x y k).length = k + 1
  | 0 => rfl | k + 1 => by simp [altList, altList_length x y k]

private lemma altList_getLast (x y : Fin 3) :
    ∀ k : ℕ, (altList x y k).getLast (altList_ne_nil x y k) = x
  | 0 => rfl | k + 1 => by
    simp only [altList, List.getLast_cons (altList_ne_nil x y k)]; exact altList_getLast x y k

private lemma altList_head_and_isChain (x y : Fin 3) (hxy : x ≠ y) :
    ∀ k : ℕ, (altList x y k).head (altList_ne_nil x y k) = (if k % 2 = 0 then x else y) ∧
      (altList x y k).IsChain (· ≠ ·)
  | 0 => ⟨rfl, List.isChain_singleton x⟩
  | k + 1 => by
    obtain ⟨hhead, hchain⟩ := altList_head_and_isChain x y hxy k
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    refine ⟨by rcases hmod with h | h <;> simp [altList, h, Nat.add_mod], ?_⟩
    cases hk : altList x y k with
    | nil => exact False.elim (altList_ne_nil x y k hk)
    | cons a l =>
      have ha : a = (altList x y k).head (altList_ne_nil x y k) := by simp [hk]
      rw [hhead] at ha; simp only [altList, hk]
      exact List.isChain_cons_cons.mpr ⟨by rw [ha]; split_ifs <;> [exact hxy.symm; exact hxy],
        hk ▸ hchain⟩

/-- Bi-infinite alternating sequence of vertices in `triTree` using colors `a ≠ b`. -/
def altTriVertex (a b : Fin 3) (hab : a ≠ b) (z : ℤ) : TriVertex :=
  if 0 < z then ⟨altList b a (z.natAbs - 1), by exact altList_ne_nil b a _,
    by exact (altList_head_and_isChain b a hab.symm _).2⟩
  else ⟨altList a b z.natAbs, by exact altList_ne_nil a b _,
    by exact (altList_head_and_isChain a b hab _).2⟩

private lemma altTriVertex_getLast_pos {a b : Fin 3} (hab : a ≠ b) {z : ℤ} (hz : 0 < z) :
    (altTriVertex a b hab z).1.getLast (altTriVertex a b hab z).2.1 = b := by
  simp only [altTriVertex, hz, ↓reduceIte]; exact altList_getLast b a _

private lemma altTriVertex_getLast_nonpos {a b : Fin 3} (hab : a ≠ b) {z : ℤ} (hz : ¬ 0 < z) :
    (altTriVertex a b hab z).1.getLast (altTriVertex a b hab z).2.1 = a := by
  simp only [altTriVertex, hz, ↓reduceIte]; exact altList_getLast a b _

private lemma altTriVertex_length_pos {a b : Fin 3} (hab : a ≠ b) {z : ℤ} (hz : 0 < z) :
    (altTriVertex a b hab z).1.length = z.natAbs := by
  have hpos : 1 ≤ z.natAbs := by omega
  simp only [altTriVertex, hz, ↓reduceIte, altList_length, Nat.sub_add_cancel hpos]

private lemma altTriVertex_length_nonpos {a b : Fin 3} (hab : a ≠ b) {z : ℤ} (hz : ¬ 0 < z) :
    (altTriVertex a b hab z).1.length = z.natAbs + 1 := by
  simp only [altTriVertex, hz, ↓reduceIte, altList_length]

private lemma altTriVertex_length_eq_one_iff {a b : Fin 3} (hab : a ≠ b) (z : ℤ) :
    (altTriVertex a b hab z).1.length = 1 ↔ z = 0 ∨ z = 1 := by
  by_cases hz : 0 < z
  · rw [altTriVertex_length_pos hab hz]; omega
  · rw [altTriVertex_length_nonpos hab hz]; omega

private lemma altTriVertex_same_sign {a b : Fin 3} (hab : a ≠ b) {z₁ z₂ : ℤ}
    (hgl : (altTriVertex a b hab z₁).1.getLast (altTriVertex a b hab z₁).2.1 =
      (altTriVertex a b hab z₂).1.getLast (altTriVertex a b hab z₂).2.1) :
    (0 < z₁ ∧ 0 < z₂) ∨ (¬ 0 < z₁ ∧ ¬ 0 < z₂) := by
  by_cases hz₁ : 0 < z₁ <;> by_cases hz₂ : 0 < z₂
  · exact Or.inl ⟨hz₁, hz₂⟩
  · rw [altTriVertex_getLast_pos hab hz₁, altTriVertex_getLast_nonpos hab hz₂] at hgl
    exact False.elim (hab hgl.symm)
  · rw [altTriVertex_getLast_nonpos hab hz₁, altTriVertex_getLast_pos hab hz₂] at hgl
    exact False.elim (hab hgl)
  · exact Or.inr ⟨hz₁, hz₂⟩

/-- `altTriVertex a b hab` is injective on $\mathbb{Z}$. -/
lemma altTriVertex_injective (a b : Fin 3) (hab : a ≠ b) :
    Function.Injective (altTriVertex a b hab) := by
  intro z₁ z₂ hEq
  have hg := congrArg (fun u : TriVertex ↦ u.1.getLast u.2.1) hEq
  have hl := congrArg (fun u : TriVertex ↦ u.1.length) hEq
  rcases altTriVertex_same_sign hab hg with ⟨hz₁, hz₂⟩ | ⟨hz₁, hz₂⟩
  · rw [altTriVertex_length_pos hab hz₁, altTriVertex_length_pos hab hz₂] at hl; omega
  · rw [altTriVertex_length_nonpos hab hz₁, altTriVertex_length_nonpos hab hz₂] at hl; omega

private lemma int_abs_sub_eq_one_iff (z₁ z₂ : ℤ) :
    |z₁ - z₂| = 1 ↔ z₂ = z₁ + 1 ∨ z₁ = z₂ + 1 := by
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

private lemma altTriVertex_adj_succ (a b : Fin 3) (hab : a ≠ b) (z : ℤ) :
    triTree.Adj (altTriVertex a b hab z) (altTriVertex a b hab (z + 1)) := by
  refine ⟨fun h ↦ by have := altTriVertex_injective a b hab h; omega, ?_⟩
  by_cases hz : z < 0
  · exact Or.inr (Or.inl (by simp only [altTriVertex, show ¬ 0 < z by omega,
      show ¬ 0 < z + 1 by omega, ↓reduceIte, show z.natAbs = (z + 1).natAbs + 1 by omega,
      altList, List.tail_cons]))
  · by_cases hz0 : z = 0
    · subst hz0; exact Or.inl (by simp [altTriVertex, altList])
    · exact Or.inr (Or.inr (by simp only [altTriVertex, show 0 < z by omega,
        show 0 < z + 1 by omega, ↓reduceIte,
        show (z + 1).natAbs - 1 = (z.natAbs - 1) + 1 by omega, altList, List.tail_cons]))

private lemma altTriVertex_tail_eq_imp (a b : Fin 3) (hab : a ≠ b) {z₁ z₂ : ℤ}
    (htail : (altTriVertex a b hab z₁).1.tail = (altTriVertex a b hab z₂).1) : |z₁ - z₂| = 1 := by
  rw [int_abs_sub_eq_one_iff]
  have hlen := congrArg List.length htail; rw [List.length_tail] at hlen
  have hp₁ := List.length_pos_iff.mpr (altTriVertex a b hab z₁).2.1
  have hp₂ := List.length_pos_iff.mpr (altTriVertex a b hab z₂).2.1
  have hlen_eq : (altTriVertex a b hab z₁).1.length = (altTriVertex a b hab z₂).1.length + 1 := by
    omega
  have ht : (altTriVertex a b hab z₁).1.tail ≠ [] := by
    rw [← List.length_pos_iff, List.length_tail]; omega
  have hgl : (altTriVertex a b hab z₁).1.getLast (altTriVertex a b hab z₁).2.1 =
      (altTriVertex a b hab z₂).1.getLast (altTriVertex a b hab z₂).2.1 := by
    rw [← getLast_tail_eq_getLast ht (altTriVertex a b hab z₁).2.1]; congr 1
  rcases altTriVertex_same_sign hab hgl with ⟨hz₁, hz₂⟩ | ⟨hz₁, hz₂⟩
  · rw [altTriVertex_length_pos hab hz₁, altTriVertex_length_pos hab hz₂] at hlen_eq; omega
  · rw [altTriVertex_length_nonpos hab hz₁, altTriVertex_length_nonpos hab hz₂] at hlen_eq; omega

/-- Adjacency along `altTriVertex a b hab` characterizes unit integer steps. -/
lemma altTriVertex_adj_iff (a b : Fin 3) (hab : a ≠ b) (z₁ z₂ : ℤ) :
    triTree.Adj (altTriVertex a b hab z₁) (altTriVertex a b hab z₂) ↔ |z₁ - z₂| = 1 := by
  constructor
  · intro hadj; rcases hadj with ⟨hne, htail | htail | htail⟩
    · rw [int_abs_sub_eq_one_iff]
      have hne_z : z₁ ≠ z₂ := fun h ↦ hne (congrArg (altTriVertex a b hab) h)
      have hlen := congrArg List.length htail
      have hp₁ := List.length_pos_iff.mpr (altTriVertex a b hab z₁).2.1
      have hp₂ := List.length_pos_iff.mpr (altTriVertex a b hab z₂).2.1
      rw [List.length_tail, List.length_tail] at hlen
      have hlen₁ : (altTriVertex a b hab z₁).1.length = (altTriVertex a b hab z₂).1.length := by
        omega
      by_cases hp : (altTriVertex a b hab z₁).1.length = 1
      · have hp' : (altTriVertex a b hab z₂).1.length = 1 := hlen₁.symm.trans hp
        rw [altTriVertex_length_eq_one_iff] at hp hp'; omega
      · have ht₁ : (altTriVertex a b hab z₁).1.tail ≠ [] := by
          rw [← List.length_pos_iff, List.length_tail]; omega
        have ht₂ : (altTriVertex a b hab z₂).1.tail ≠ [] := by
          rw [← List.length_pos_iff, List.length_tail]; omega
        have hgl : (altTriVertex a b hab z₁).1.getLast (altTriVertex a b hab z₁).2.1 =
            (altTriVertex a b hab z₂).1.getLast (altTriVertex a b hab z₂).2.1 := by
          rw [← getLast_tail_eq_getLast ht₁ (altTriVertex a b hab z₁).2.1,
            ← getLast_tail_eq_getLast ht₂ (altTriVertex a b hab z₂).2.1]; congr 1
        rcases altTriVertex_same_sign hab hgl with ⟨hz₁, hz₂⟩ | ⟨hz₁, hz₂⟩
        · rw [altTriVertex_length_pos hab hz₁, altTriVertex_length_pos hab hz₂] at hlen₁; omega
        · rw [altTriVertex_length_nonpos hab hz₁, altTriVertex_length_nonpos hab hz₂] at hlen₁
          omega
    · exact altTriVertex_tail_eq_imp a b hab htail
    · rw [abs_sub_comm]; exact altTriVertex_tail_eq_imp a b hab htail.symm
  · intro habs; rw [int_abs_sub_eq_one_iff] at habs
    rcases habs with rfl | rfl
    · exact altTriVertex_adj_succ a b hab z₁
    · exact (altTriVertex_adj_succ a b hab z₂).symm

/-- Graph embedding $\Lambda_1 \hookrightarrow T_1$ determined by distinct root colors `a ≠ b`. -/
def latticeToTriTreeEmbOfPair (a b : Fin 3) (hab : a ≠ b) :
    SimpleGraph.intLatticeGraph 1 ↪g triTree where
  toFun z := altTriVertex a b hab (z 0)
  inj' := by intro z₁ z₂ h; exact funext fun i ↦ Fin.eq_zero i ▸ altTriVertex_injective a b hab h
  map_rel_iff' {z₁ z₂} := by
    change triTree.Adj (altTriVertex a b hab (z₁ 0)) (altTriVertex a b hab (z₂ 0)) ↔
      (intLatticeGraph 1).Adj z₁ z₂
    simp only [intLatticeGraph_adj, Fin.sum_univ_one]
    exact altTriVertex_adj_iff a b hab (z₁ 0) (z₂ 0)

@[simp, grind =]
lemma latticeToTriTreeEmbOfPair_apply (a b : Fin 3) (hab : a ≠ b)
    (z : Fin 1 → ℤ) : latticeToTriTreeEmbOfPair a b hab z = altTriVertex a b hab (z 0) := rfl

/-- Standard embedding $\Lambda_1 \hookrightarrow T_1$ along colors `0` and `1`. -/
def latticeToTriTreeEmb : SimpleGraph.intLatticeGraph 1 ↪g triTree :=
  latticeToTriTreeEmbOfPair 0 1 (by decide)

/-- Canonical sublattice embedding $\Lambda_n \hookrightarrow \Gamma_n$ along coordinate color
pairs `a i ≠ b i` (`3^n` distinct axis-pair sublattice types). -/
def latticeEmbeddingTernaryCompoundOfAxes (n : ℕ) (a b : Fin n → Fin 3)
    (hab : ∀ i, a i ≠ b i) :
    SimpleGraph.intLatticeGraph n ↪g ternaryCompoundGraph n where
  toFun z i := altTriVertex (a i) (b i) (hab i) (z i)
  inj' := by
    intro z₁ z₂ h; exact funext fun i ↦ altTriVertex_injective (a i) (b i) (hab i) (congrFun h i)
  map_rel_iff' {z₁ z₂} := by
    change (ternaryCompoundGraph n).Adj (fun i ↦ altTriVertex (a i) (b i) (hab i) (z₁ i))
      (fun i ↦ altTriVertex (a i) (b i) (hab i) (z₂ i)) ↔ (intLatticeGraph n).Adj z₁ z₂
    rw [ternaryCompoundGraph_def, boxPower_adj, intLatticeGraph_adj_iff_exists_unique_coord]
    refine exists_congr fun i ↦ ?_; rw [altTriVertex_adj_iff, and_comm]
    exact and_congr (forall_congr' fun j ↦ imp_congr_right fun _ ↦
      (altTriVertex_injective (a j) (b j) (hab j)).eq_iff) Iff.rfl

@[simp, grind =]
lemma latticeEmbeddingTernaryCompoundOfAxes_apply (n : ℕ) (a b : Fin n → Fin 3)
    (hab : ∀ i, a i ≠ b i) (z : Fin n → ℤ) (i : Fin n) :
    latticeEmbeddingTernaryCompoundOfAxes n a b hab z i = altTriVertex (a i) (b i) (hab i) (z i) :=
  rfl

/-- Standard sublattice embedding $\Lambda_n \hookrightarrow \Gamma_n$ along colors `0` and `1`
in every coordinate. -/
def latticeEmbeddingTernaryCompound (n : ℕ) :
    SimpleGraph.intLatticeGraph n ↪g ternaryCompoundGraph n :=
  latticeEmbeddingTernaryCompoundOfAxes n (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ by decide)

end TernaryCompound

end Papers.arxiv_2107_13615
