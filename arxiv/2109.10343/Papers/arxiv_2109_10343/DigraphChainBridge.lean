module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Kumar Mukherjee and Sanjay Mukherjee,
   "Generalized Larcombe-Fenessey invariants of matrix powers", arXiv:2109.10343,
   https://arxiv.org/abs/2109.10343 (DOI 10.1080/03081087.2022.2036087). Original paper copyright
   (c) 2021 Sajal Kumar Mukherjee and Sanjay Mukherjee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2109_10343.AcyclicGraphHomology
public import Papers.arxiv_2109_10343.ChainWeight
public import Papers.arxiv_2109_10343.MatrixDigraph

/-!
# Weighted Digraph and Simplicial Chain Bridges

This module bridges weighted directed walks in `supportDigraph A` with simplicial `1`-chains and
chain weights on the underlying undirected simple graph:

1. `matrixEdgeWeight`: maps signed `1`-cells of `graphSimplicialComplex G` to matrix entries
   `A u v` and reversed entries `A v u`.
2. `walkLoopWeight` and `walkNonLoopSeq`: strip self-loops from a directed walk in
   `supportDigraph A` to factor `walkWeight A p` and `walkWeight A (reverseArrowWalk p hrev)` into
   the self-loop weight times `seqChainWeight` of the non-loop edge sequence, showing that closed
   walks yield `1`-cycles (`∂₀ = 0`).
3. `chainWeight_cycleChain_eq_cycleWeight` and `chainWeight_neg_cycleChain_eq_cycleWeight_reverse`:
   identify the simplicial chain weights of `±cycleChain` on a simple directed cycle with
   `cycleWeight A C` and `cycleWeight A C.reverse`.

## Main declarations

* `Papers.arxiv_2109_10343.matrixEdgeWeight`,
  `Papers.arxiv_2109_10343.matrixEdgeWeight_orientedEdge`,
  `Papers.arxiv_2109_10343.matrixEdgeWeight_neg_orientedEdge`,
  `Papers.arxiv_2109_10343.matrixEdgeWeight_ne_zero`.
* `Papers.arxiv_2109_10343.walkLoopWeight`, `Papers.arxiv_2109_10343.walkNonLoopSeq`,
  `Papers.arxiv_2109_10343.walkWeight_eq_walkLoopWeight_mul_seqChainWeight`,
  `walkWeight_reverseArrowWalk_eq_walkLoopWeight_mul_seqChainWeight_negSeq`
  (loop stripping),
  `Papers.arxiv_2109_10343.boundary_seqToChain_walkNonLoopSeq`,
  `Papers.arxiv_2109_10343.mem_ker_boundary_seqToChain_walkNonLoopSeq`.
* `Papers.arxiv_2109_10343.chainWeight_cycleChain_eq_cycleWeight`,
  `Papers.arxiv_2109_10343.chainWeight_neg_cycleChain_eq_cycleWeight_reverse`.

## Source correspondence

* `main.tex` (`arXiv:2109.10343`):
  - Section 3 (lines 164, 169): `matrixEdgeWeight`, `walkLoopWeight`, `walkNonLoopSeq`,
    `walkWeight_eq_walkLoopWeight_mul_seqChainWeight`,
    `walkWeight_reverseArrowWalk_eq_walkLoopWeight_mul_seqChainWeight_negSeq`,
    `boundary_seqToChain_walkNonLoopSeq`, `chainWeight_cycleChain_eq_cycleWeight`,
    `chainWeight_neg_cycleChain_eq_cycleWeight_reverse`.
-/

namespace Papers.arxiv_2109_10343

open AbstractSimplicialComplex TauCeti
open scoped Matrix

public section

/-! ### 1. Matrix Edge Weight on Signed `1`-Cells -/

section MatrixEdgeWeight

variable {V R : Type*} [LinearOrder V]

/-- Edge weight function on signed `1`-cells of a simple graph `G` induced by a square matrix `A`:
a positively oriented `1`-cell `{u, v}` (`u < v`) receives weight `A u v`, and its negative receives
weight `A v u`. -/
def matrixEdgeWeight (A : Matrix V V R) (G : SimpleGraph V)
    (s : SignedCell (graphSimplicialComplex G) 1) : R :=
  if s.sign = 1 then A (s.cell.vertexEmbedding 0) (s.cell.vertexEmbedding 1)
  else A (s.cell.vertexEmbedding 1) (s.cell.vertexEmbedding 0)

/-- Definitional formula for `matrixEdgeWeight`. -/
lemma matrixEdgeWeight_def (A : Matrix V V R) (G : SimpleGraph V)
    (s : SignedCell (graphSimplicialComplex G) 1) :
    matrixEdgeWeight A G s =
      if s.sign = 1 then A (s.cell.vertexEmbedding 0) (s.cell.vertexEmbedding 1)
      else A (s.cell.vertexEmbedding 1) (s.cell.vertexEmbedding 0) := by
  rfl

private lemma vertexEmbedding_eq_of_val_eq_pair {K : AbstractSimplicialComplex V}
    (c : K.RealizationCell 1) {a b : V} (hab : a < b) (hval : c.1.1 = {a, b}) :
    c.vertexEmbedding 0 = a ∧ c.vertexEmbedding 1 = b := by
  have h0 : c.vertexEmbedding 0 = a ∨ c.vertexEmbedding 0 = b := by
    simpa [hval] using c.vertexEmbedding_mem 0
  have h1 : c.vertexEmbedding 1 = a ∨ c.vertexEmbedding 1 = b := by
    simpa [hval] using c.vertexEmbedding_mem 1
  have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exfalso; rw [h0, h1] at hlt; exact lt_irrefl _ hlt
  · exact ⟨h0, h1⟩
  · exfalso; rw [h0, h1] at hlt; exact hab.asymm hlt
  · exfalso; rw [h0, h1] at hlt; exact lt_irrefl _ hlt

/-- Evaluating `matrixEdgeWeight A G` on an oriented edge from `u` to `v` yields `A u v`. -/
@[simp, grind =]
theorem matrixEdgeWeight_orientedEdge (A : Matrix V V R) (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) (hmem : ({u, v} : Finset V) ∈ graphSimplicialComplex G) :
    matrixEdgeWeight A G (orientedEdge (graphSimplicialComplex G) huv hmem) = A u v := by
  rw [matrixEdgeWeight_def, orientedEdge_sign]
  have hval : (orientedEdge (graphSimplicialComplex G) huv hmem).cell.1.1 = {u, v} := by
    rw [orientedEdge_cell]
  rcases lt_trichotomy u v with hlt | heq | hgt
  · obtain ⟨h0, h1⟩ := vertexEmbedding_eq_of_val_eq_pair _ hlt hval
    simp only [hlt, ↓reduceIte]; rw [h0, h1]
  · exact absurd heq huv
  · obtain ⟨h0, h1⟩ := vertexEmbedding_eq_of_val_eq_pair _ hgt (by rw [hval, Finset.pair_comm])
    have hnot : ¬ u < v := hgt.asymm
    have hneg : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [hnot, hneg, ↓reduceIte]; rw [h0, h1]

/-- Evaluating `matrixEdgeWeight A G` on the negation of an oriented edge from `u` to `v` yields
the reversed matrix entry `A v u`. -/
@[simp, grind =]
theorem matrixEdgeWeight_neg_orientedEdge (A : Matrix V V R) (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) (hmem : ({u, v} : Finset V) ∈ graphSimplicialComplex G) :
    matrixEdgeWeight A G (-(orientedEdge (graphSimplicialComplex G) huv hmem)) = A v u := by
  rw [← orientedEdge_swap (graphSimplicialComplex G) huv hmem, matrixEdgeWeight_orientedEdge]

/-- If every edge `(u, v)` of `G` has nonzero entry `A u v`, then `matrixEdgeWeight A G` is
nowhere zero on signed `1`-cells of `graphSimplicialComplex G`. -/
theorem matrixEdgeWeight_ne_zero [Zero R] {A : Matrix V V R} {G : SimpleGraph V}
    (h : ∀ u v, G.Adj u v → A u v ≠ 0) (s : SignedCell (graphSimplicialComplex G) 1) :
    matrixEdgeWeight A G s ≠ 0 := by
  have hcl : G.IsClique (s.cell.1.1 : Set V) :=
    (mem_graphSimplicialComplex_iff.mp s.cell.1.2).2.1
  have hlt : s.cell.vertexEmbedding 0 < s.cell.vertexEmbedding 1 :=
    s.cell.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  have hadj : G.Adj (s.cell.vertexEmbedding 0) (s.cell.vertexEmbedding 1) :=
    hcl (s.cell.vertexEmbedding_mem 0) (s.cell.vertexEmbedding_mem 1) hlt.ne
  rw [matrixEdgeWeight_def]
  split_ifs
  · exact h _ _ hadj
  · exact h _ _ hadj.symm

private lemma matrixEdgeWeight_transpose (A : Matrix V V R) (G : SimpleGraph V)
    (s : SignedCell (graphSimplicialComplex G) 1) :
    matrixEdgeWeight Aᵀ G s = matrixEdgeWeight A G (-s) := by
  rw [matrixEdgeWeight_def, matrixEdgeWeight_def, SignedCell.neg_cell, SignedCell.neg_sign]
  have hneg : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or s.sign with hs | hs <;> simp [hs, hneg, Matrix.transpose_apply]

private lemma chainWeight_neg_matrixEdgeWeight [CommSemiring R] (A : Matrix V V R)
    (G : SimpleGraph V) (c : OrderedSimplicialChain (graphSimplicialComplex G) ℤ 1) :
    chainWeight (matrixEdgeWeight A G) (-c) = chainWeight (matrixEdgeWeight Aᵀ G) c := by
  rw [chainWeight_def, chainWeight_def, Finsupp.support_neg]
  refine Finset.prod_congr rfl fun σ hσ ↦ ?_
  have hcne : c σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
  have hsgn :
      (⟨σ, if 0 < (-c) σ then 1 else -1⟩ : SignedCell (graphSimplicialComplex G) 1) =
        -⟨σ, if 0 < c σ then 1 else -1⟩ := by
    ext : 1
    · rfl
    · rw [SignedCell.neg_sign, Finsupp.coe_neg, Pi.neg_apply]
      rcases lt_or_gt_of_ne hcne with hlt | hgt
      · simp [hlt, hlt.not_gt]
      · simp [hgt, hgt.le]
  rw [hsgn, ← matrixEdgeWeight_transpose, Finsupp.coe_neg, Pi.neg_apply, Int.natAbs_neg]

end MatrixEdgeWeight

/-! ### 2. Loop Stripping and Non-Loop Edge Sequences -/

section WalkBridge

variable {V R : Type*}

/-- Product of the diagonal matrix entries `A x x` over all self-loops `(x, x)` traversed by a
directed walk `p` in `supportDigraph A`. -/
def walkLoopWeight [DecidableEq V] [CommSemiring R] (A : Matrix V V R) {u : V} :
    ∀ {v : V}, ArrowWalk (supportDigraph A).AdjHom u v → R
  | _, @Quiver.Path.nil _ .(_) _ => 1
  | _, @Quiver.Path.cons _ .(_) _ x y p _ =>
    if x = y then walkLoopWeight A p * A x y else walkLoopWeight A p

/-- The loop weight of the empty walk is `1`. -/
@[simp, grind =]
theorem walkLoopWeight_nil [DecidableEq V] [CommSemiring R] (A : Matrix V V R) (u : V) :
    walkLoopWeight A (ArrowWalk.nil u) = 1 := by
  rfl

/-- Appending an arc `(x, y)` multiplies `walkLoopWeight` by `A x y` when `x = y` and leaves it
unchanged otherwise. -/
@[simp, grind =]
theorem walkLoopWeight_cons [DecidableEq V] [CommSemiring R] (A : Matrix V V R) {u x y : V}
    (p : ArrowWalk (supportDigraph A).AdjHom u x) (e : (supportDigraph A).AdjHom x y) :
    walkLoopWeight A (p.cons e) =
      if x = y then walkLoopWeight A p * A x y else walkLoopWeight A p := by
  rfl

/-- Weighted sequence of unit-multiplicity oriented `1`-cells in `graphSimplicialComplex G`
obtained from the non-loop arcs of a directed walk `p` in `supportDigraph A`. -/
def walkNonLoopSeq [LinearOrder V] [Zero R] (A : Matrix V V R) (G : SimpleGraph V) {u : V} :
    ∀ {v : V} (p : ArrowWalk (supportDigraph A).AdjHom u v),
      (∀ a ∈ p.arrows, a.1 ≠ a.2.1 → G.Adj a.1 a.2.1) →
      List (ℤ × SignedCell (graphSimplicialComplex G) 1)
  | _, @Quiver.Path.nil _ .(⟨(supportDigraph A).AdjHom⟩) _, _ => []
  | _, @Quiver.Path.cons _ .(⟨(supportDigraph A).AdjHom⟩) _ x y p e, hG =>
    let rest := walkNonLoopSeq A G p fun a ha ↦ hG a (by simp [ha])
    if hxy : x = y then rest
    else rest ++ [(1, orientedEdge (graphSimplicialComplex G) hxy
      (pair_mem_graphSimplicialComplex_of_adj (hG ⟨x, y, e⟩ (by simp) hxy)))]

/-- The non-loop edge sequence of the empty walk is empty. -/
@[simp, grind =]
theorem walkNonLoopSeq_nil [LinearOrder V] [Zero R] (A : Matrix V V R) (G : SimpleGraph V) (u : V)
    (hG : ∀ a ∈ (ArrowWalk.nil u : ArrowWalk (supportDigraph A).AdjHom u u).arrows,
      a.1 ≠ a.2.1 → G.Adj a.1 a.2.1) :
    walkNonLoopSeq A G (ArrowWalk.nil u) hG = [] := by
  rfl

/-- Recursive unfolding of `walkNonLoopSeq` on a right-extended walk `p.cons e`. -/
@[simp, grind =]
theorem walkNonLoopSeq_cons [LinearOrder V] [Zero R] (A : Matrix V V R) (G : SimpleGraph V)
    {u x y : V} (p : ArrowWalk (supportDigraph A).AdjHom u x) (e : (supportDigraph A).AdjHom x y)
    (hG : ∀ a ∈ (p.cons e).arrows, a.1 ≠ a.2.1 → G.Adj a.1 a.2.1) :
    walkNonLoopSeq A G (p.cons e) hG =
      let rest := walkNonLoopSeq A G p fun a ha ↦ hG a (by simp [ha])
      if hxy : x = y then rest
      else rest ++ [(1, orientedEdge (graphSimplicialComplex G) hxy
        (pair_mem_graphSimplicialComplex_of_adj (hG ⟨x, y, e⟩ (by simp) hxy)))] := by
  rfl

/-- Factorizing a directed walk weight into its self-loop weight times the simplicial sequence chain
weight of its non-loop arcs. -/
theorem walkWeight_eq_walkLoopWeight_mul_seqChainWeight [LinearOrder V] [CommSemiring R]
    (A : Matrix V V R) (G : SimpleGraph V) {u v : V}
    (p : ArrowWalk (supportDigraph A).AdjHom u v)
    (hG : ∀ a ∈ p.arrows, a.1 ≠ a.2.1 → G.Adj a.1 a.2.1) :
    walkWeight A p =
      walkLoopWeight A p * seqChainWeight (matrixEdgeWeight A G) (walkNonLoopSeq A G p hG) := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    change ArrowWalk (supportDigraph A).AdjHom u x at q
    change (supportDigraph A).AdjHom x y at e
    have hGq : ∀ a ∈ q.arrows, a.1 ≠ a.2.1 → G.Adj a.1 a.2.1 := fun a ha ↦ hG a (by simp [ha])
    rw [walkWeight_cons, walkLoopWeight_cons, walkNonLoopSeq_cons, ih hGq]
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte, ↓reduceDIte]; rw [mul_right_comm]
    · simp only [hxy, ↓reduceIte, ↓reduceDIte, seqChainWeight_append, seqChainWeight_cons,
        seqChainWeight_nil, mul_one, show (0 : ℤ) < 1 by decide, Int.natAbs_one, pow_one, one_smul,
        chainWeight_signedCell_toChain, matrixEdgeWeight_orientedEdge, mul_assoc]

private lemma prod_rev_arrows_eq_walkLoopWeight_mul_seqChainWeight_negSeq [LinearOrder V]
    [CommSemiring R] (A : Matrix V V R) (G : SimpleGraph V) {u v : V}
    (p : ArrowWalk (supportDigraph A).AdjHom u v)
    (hG : ∀ a ∈ p.arrows, a.1 ≠ a.2.1 → G.Adj a.1 a.2.1) :
    (p.arrows.map fun a ↦ A a.2.1 a.1).prod =
      walkLoopWeight A p *
        seqChainWeight (matrixEdgeWeight A G) (negSeq (walkNonLoopSeq A G p hG)) := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    change ArrowWalk (supportDigraph A).AdjHom u x at q
    change (supportDigraph A).AdjHom x y at e
    have hGq : ∀ a ∈ q.arrows, a.1 ≠ a.2.1 → G.Adj a.1 a.2.1 := fun a ha ↦ hG a (by simp [ha])
    rw [ArrowWalk.arrows_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, walkLoopWeight_cons, walkNonLoopSeq_cons, ih hGq]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte, ↓reduceDIte]; rw [mul_right_comm]
    · simp only [hxy, ↓reduceIte, ↓reduceDIte, negSeq_append, negSeq_cons, negSeq_nil,
        seqChainWeight_append, seqChainWeight_cons, seqChainWeight_nil, mul_one,
        show ¬ (0 : ℤ) < -1 by decide, Int.natAbs_neg, Int.natAbs_one, pow_one, neg_smul, one_smul,
        chainWeight_neg_signedCell_toChain, matrixEdgeWeight_neg_orientedEdge, mul_assoc]

/-- Factorizing the weight of a reversed directed walk into the original self-loop weight times the
simplicial sequence chain weight of the negated non-loop sequence. -/
theorem walkWeight_reverseArrowWalk_eq_walkLoopWeight_mul_seqChainWeight_negSeq [LinearOrder V]
    [CommSemiring R] (A : Matrix V V R) (G : SimpleGraph V) {u v : V}
    (p : ArrowWalk (supportDigraph A).AdjHom u v)
    (hrev : ∀ a ∈ p.arrows, (supportDigraph A).Adj a.2.1 a.1)
    (hG : ∀ a ∈ p.arrows, a.1 ≠ a.2.1 → G.Adj a.1 a.2.1) :
    walkWeight A (reverseArrowWalk p hrev) =
      walkLoopWeight A p *
        seqChainWeight (matrixEdgeWeight A G) (negSeq (walkNonLoopSeq A G p hG)) := by
  rw [walkWeight_reverseArrowWalk A p hrev]
  exact prod_rev_arrows_eq_walkLoopWeight_mul_seqChainWeight_negSeq A G p hG

/-- The simplicial `0`-boundary of the ordered `1`-chain associated with the non-loop arcs of a
walk from `u` to `v` equals `[v] - [u]`. -/
theorem boundary_seqToChain_walkNonLoopSeq [LinearOrder V] [Zero R] (A : Matrix V V R)
    (G : SimpleGraph V) {u v : V} (p : ArrowWalk (supportDigraph A).AdjHom u v)
    (hG : ∀ a ∈ p.arrows, a.1 ≠ a.2.1 → G.Adj a.1 a.2.1) :
    OrderedSimplicialChain.boundary ℤ 0 (seqToChain (walkNonLoopSeq A G p hG)) =
      Finsupp.single (RealizationCell.vertex (graphSimplicialComplex G) v) 1 -
        Finsupp.single (RealizationCell.vertex (graphSimplicialComplex G) u) 1 := by
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    change ArrowWalk (supportDigraph A).AdjHom u x at q
    change (supportDigraph A).AdjHom x y at e
    have hGq : ∀ a ∈ q.arrows, a.1 ≠ a.2.1 → G.Adj a.1 a.2.1 := fun a ha ↦ hG a (by simp [ha])
    rw [walkNonLoopSeq_cons]
    by_cases hxy : x = y
    · subst hxy; simpa only [↓reduceDIte] using ih hGq
    · simp only [hxy, ↓reduceDIte, seqToChain_append, seqToChain_cons, seqToChain_nil, add_zero,
        one_smul, map_add, ih hGq, boundary_orientedEdge_toChain]
      abel

/-- For any closed directed walk `p` in `supportDigraph A`, the ordered `1`-chain of its non-loop
arcs is a simplicial `1`-cycle (`∂₀ = 0`). -/
theorem mem_ker_boundary_seqToChain_walkNonLoopSeq [LinearOrder V] [Zero R] (A : Matrix V V R)
    (G : SimpleGraph V) {u : V} (p : ArrowWalk (supportDigraph A).AdjHom u u)
    (hG : ∀ a ∈ p.arrows, a.1 ≠ a.2.1 → G.Adj a.1 a.2.1) :
    seqToChain (walkNonLoopSeq A G p hG) ∈
      LinearMap.ker (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0) := by
  rw [LinearMap.mem_ker, boundary_seqToChain_walkNonLoopSeq, sub_self]

end WalkBridge

/-! ### 3. Cycle Chain Weights -/

section CycleWeightBridge

private lemma listPathPairs_eq_zip_tail {V : Type*} (L : List V) :
    listPathPairs L = L.zip L.tail := by
  induction L using List.twoStepInduction with
  | nil => simp [listPathPairs_nil]
  | singleton _ => simp [listPathPairs_singleton]
  | cons_cons u v rest _ ih =>
    simp only [listPathPairs_cons_cons, List.tail_cons, List.zip_cons_cons]
    exact congrArg ((u, v) :: ·) (ih v)

private lemma zip_dropLast_self_tail {V : Type*} (L : List V) :
    L.dropLast.zip L.tail = L.zip L.tail := by
  induction L using List.twoStepInduction with
  | nil | singleton _ => rfl
  | cons_cons u v rest _ ih =>
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v rest), List.tail_cons,
      List.zip_cons_cons]
    exact congrArg ((u, v) :: ·) (ih v)

private lemma cyclePairs_eq_zip_rotate {V : Type*} (C : List V) (hne : C ≠ []) :
    cyclePairs C hne = C.zip (C.rotate 1) := by
  rcases C with _ | ⟨u, rest⟩
  · exact absurd rfl hne
  · rw [cyclePairs_def, listPathPairs_eq_zip_tail]
    have hrot : (u :: rest).rotate 1 = rest ++ [u] := by simp [List.rotate_cons_succ]
    have hsplit : (u :: rest).dropLast ++ [(u :: rest).getLast hne] = u :: rest :=
      List.dropLast_append_getLast hne
    rw [hrot]
    conv_rhs => rw [← hsplit]
    rw [List.zip_append (by simp), List.zip_cons_cons, List.zip_nil_right]
    congr 1
    simpa [List.tail_cons] using (zip_dropLast_self_tail (u :: rest)).symm

variable {V R : Type*} [LinearOrder V] [CommSemiring R]

private lemma chainWeight_cycleChain_eq_cycleWeight_aux (A : Matrix V V R) (G : SimpleGraph V)
    (C : List V) (hne : C ≠ []) (hnodup : C.Nodup) (hlen : 3 ≤ C.length)
    (hCG : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hne) (C.head hne)) :
    chainWeight (matrixEdgeWeight A G) (cycleChain G C hne hCG hclose) = cycleWeight A C := by
  rw [chainWeight_def, cycleChain_support_of_nodup G C hne hCG hclose hnodup hlen,
    List.prod_toFinset _ (cycleEdgeCells_nodup G C hne hCG hclose hnodup hlen),
    ← cycleDarts_map_graphEdgeCell G C hne hCG hclose, List.map_map]
  have hmap :
      ((cycleDarts G C hne hCG hclose).map fun d ↦
          matrixEdgeWeight A G
              ⟨graphEdgeCell G d.adj,
                if 0 < cycleChain G C hne hCG hclose (graphEdgeCell G d.adj) then 1 else -1⟩ ^
            (cycleChain G C hne hCG hclose (graphEdgeCell G d.adj)).natAbs) =
        ((cycleDarts G C hne hCG hclose).map fun d ↦ A d.fst d.snd) := by
    refine List.map_congr_left fun d hd ↦ ?_
    rw [cycleChain_apply_edgeCell_of_mem_cycleDarts G C hne hCG hclose hnodup hlen hd]
    have hs :
        (⟨graphEdgeCell G d.adj,
            if 0 < (if d.fst < d.snd then (1 : ℤ) else -1) then 1 else -1⟩ :
          SignedCell (graphSimplicialComplex G) 1) =
          orientedEdge (graphSimplicialComplex G) d.adj.ne
            (pair_mem_graphSimplicialComplex_of_adj d.adj) := by
      ext : 1
      · exact RealizationCell.ext (by rw [orientedEdge_cell, graphEdgeCell_val G d.adj])
      · rw [orientedEdge_sign]; split_ifs <;> simp_all
    have hpow : (if d.fst < d.snd then (1 : ℤ) else -1).natAbs = 1 := by split_ifs <;> decide
    rw [hs, hpow, pow_one, matrixEdgeWeight_orientedEdge]
  change ((cycleDarts G C hne hCG hclose).map fun d ↦
      matrixEdgeWeight A G
          ⟨graphEdgeCell G d.adj,
            if 0 < cycleChain G C hne hCG hclose (graphEdgeCell G d.adj) then 1 else -1⟩ ^
        (cycleChain G C hne hCG hclose (graphEdgeCell G d.adj)).natAbs).prod = _
  rw [hmap, show ((cycleDarts G C hne hCG hclose).map fun d ↦ A d.fst d.snd) =
      ((cycleDarts G C hne hCG hclose).map SimpleGraph.Dart.toProd).map fun e ↦ A e.1 e.2 by
        rw [List.map_map]; rfl,
    cycleDarts_map_toProd, cyclePairs_eq_zip_rotate C hne, ← cycleWeight_eq_prod_zip_rotate A C]

/-- For a directed cycle `C` of length at least `3` in `supportDigraph A` whose edges lie in `G`,
the simplicial chain weight of `cycleChain G C ...` equals `cycleWeight A C`. -/
theorem chainWeight_cycleChain_eq_cycleWeight (A : Matrix V V R) (G : SimpleGraph V) (C : List V)
    (hC : (supportDigraph A).IsDirectedCycle C) (hlen : 3 ≤ C.length)
    (hCG : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hC.ne_nil) (C.head hC.ne_nil)) :
    chainWeight (matrixEdgeWeight A G) (cycleChain G C hC.ne_nil hCG hclose) =
      cycleWeight A C :=
  chainWeight_cycleChain_eq_cycleWeight_aux A G C hC.ne_nil hC.nodup hlen hCG hclose

/-- For a directed cycle `C` of length at least `3` in `supportDigraph A` whose edges lie in `G`,
the simplicial chain weight of `-(cycleChain G C ...)` equals `cycleWeight A C.reverse`. -/
theorem chainWeight_neg_cycleChain_eq_cycleWeight_reverse (A : Matrix V V R) (G : SimpleGraph V)
    (C : List V) (hC : (supportDigraph A).IsDirectedCycle C) (hlen : 3 ≤ C.length)
    (hCG : C.IsChain G.Adj) (hclose : G.Adj (C.getLast hC.ne_nil) (C.head hC.ne_nil)) :
    chainWeight (matrixEdgeWeight A G) (-(cycleChain G C hC.ne_nil hCG hclose)) =
      cycleWeight A C.reverse := by
  rw [chainWeight_neg_matrixEdgeWeight,
    chainWeight_cycleChain_eq_cycleWeight_aux Aᵀ G C hC.ne_nil hC.nodup hlen hCG hclose,
    ← cycleWeight_reverse]

end CycleWeightBridge

end

end Papers.arxiv_2109_10343
