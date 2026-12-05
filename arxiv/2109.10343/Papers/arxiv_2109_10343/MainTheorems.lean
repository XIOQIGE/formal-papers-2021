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

public import Papers.arxiv_2109_10343.CompleteGraphBasis
public import Papers.arxiv_2109_10343.DigraphChainBridge
public import Papers.arxiv_2109_10343.WalkMatrixPowers

/-!
# Generalized Larcombe–Fennessey Invariants of Matrix Powers: Main Theorems

This module proves the main theorems and corollaries of Mukherjee and Mukherjee
(`arXiv:2109.10343`):

1. **Section 3 Remark (general cycle-span and cycle-basis invariance)**:
   `larcombeFennessey_of_cycleSpan` and `larcombeFennessey_of_cycleBasis`.
2. **Theorem 1.3 (triangle condition on off-diagonally nonzero matrices)**:
   `larcombeFennessey_of_triangleCondition`, proved via `completeGraphTriangleHomologyBasis` and
   `larcombeFennessey_of_cycleBasis`.
3. **Theorem 1.2 (acyclic matrices)**:
   `larcombeFennessey_of_isAcyclic` over any commutative semiring `R` and any finite vertex type
   `V`.
4. **Theorem 1.1 and Tridiagonal Corollary**:
   `larcombe_two_by_two` and `larcombeFennessey_of_isTridiagonal` (using canonical
   `Matrix.IsTridiagonal` from `PaperLib.LinearAlgebra.Determinant.Condensation`).

## Main declarations

* `Papers.arxiv_2109_10343.isChain_toSimpleGraphInclusive_of_isDirectedCycle`,
  `Papers.arxiv_2109_10343.adj_getLast_head_toSimpleGraphInclusive_of_isDirectedCycle`.
* `Papers.arxiv_2109_10343.larcombeFennessey_of_cycleSpan`,
  `Papers.arxiv_2109_10343.larcombeFennessey_of_cycleBasis`.
* `Papers.arxiv_2109_10343.larcombeFennessey_of_triangleCondition`.
* `Papers.arxiv_2109_10343.larcombeFennessey_of_isAcyclic`,
  `Papers.arxiv_2109_10343.larcombe_two_by_two`,
  `Papers.arxiv_2109_10343.larcombeFennessey_of_isTridiagonal`.

## Source correspondence

* `main.tex` (`arXiv:2109.10343`):
  - Section 1 (lines 45–48): `larcombe_two_by_two`.
  - Section 1 (lines 75–79) and Section 3 (lines 168–170): `larcombeFennessey_of_isAcyclic`,
    `larcombeFennessey_of_isTridiagonal`.
  - Section 1 (lines 83–86) and Section 3 (lines 163–165):
    `larcombeFennessey_of_triangleCondition`.
  - Section 3 Remark (lines 171–172): `larcombeFennessey_of_cycleSpan`,
    `larcombeFennessey_of_cycleBasis`.
-/

namespace Papers.arxiv_2109_10343

open AbstractSimplicialComplex TauCeti

public section

/-! ### 1. General Cycle-Span and Cycle-Basis Theorem -/

section CycleBasisTheorem

/-- Consecutive vertices of a directed cycle `C` in `D` are adjacent in the underlying undirected
simple graph `D.toSimpleGraphInclusive`. -/
theorem isChain_toSimpleGraphInclusive_of_isDirectedCycle {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) : C.IsChain D.toSimpleGraphInclusive.Adj := by
  have haux : ∀ L : List V, L.Nodup → L.IsChain D.Adj → L.IsChain D.toSimpleGraphInclusive.Adj := by
    intro L
    induction L using List.twoStepInduction with
    | nil => intros; exact List.isChain_nil
    | singleton a => intros; exact List.isChain_singleton a
    | cons_cons a b rest _ ih =>
      intro hnd hch
      have hnd' := List.nodup_cons.mp hnd
      have hch' := List.isChain_cons_cons.mp hch
      rw [List.isChain_cons_cons]
      refine ⟨?_, ih b hnd'.2 hch'.2⟩
      rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      exact ⟨fun h ↦ hnd'.1 (h ▸ List.mem_cons_self), .inl hch'.1⟩
  exact haux C hC.nodup hC.isChain

/-- For a directed cycle `C` of length at least `2` in `D`, its last vertex is adjacent to its head
in the underlying undirected simple graph `D.toSimpleGraphInclusive`. -/
theorem adj_getLast_head_toSimpleGraphInclusive_of_isDirectedCycle {V : Type*} {D : Digraph V}
    {C : List V} (hC : D.IsDirectedCycle C) (hlen : 2 ≤ C.length) :
    D.toSimpleGraphInclusive.Adj (C.getLast hC.ne_nil) (C.head hC.ne_nil) := by
  rcases C with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact absurd rfl hC.ne_nil
  · simp at hlen
  · have hnd := List.nodup_cons.mp hC.nodup
    have hlast_mem : (a :: b :: rest).getLast hC.ne_nil ∈ b :: rest := by
      simp only [List.getLast_cons (List.cons_ne_nil b rest)]
      exact List.getLast_mem (List.cons_ne_nil b rest)
    have hne : (a :: b :: rest).getLast hC.ne_nil ≠ (a :: b :: rest).head hC.ne_nil := fun h ↦ by
      rw [List.head_cons] at h; exact hnd.1 (h ▸ hlast_mem)
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨hne, .inl hC.adj_getLast_head⟩

/-- **Cycle-span Larcombe–Fennessey theorem**: over an integral domain `R`, if `A` has symmetric
off-diagonal zero pattern and admits a family of weight-balanced directed cycles of length at least
`3` whose homology classes span `H₁(D(A)^; ℤ)`, then every cyclic product of matrix-power entries
equals its reverse-indexed counterpart. -/
theorem larcombeFennessey_of_cycleSpan {V ι R : Type*} [Fintype V] [LinearOrder V]
    [CommRing R] [IsDomain R] (A : Matrix V V R)
    (hsym : ∀ i j : V, i ≠ j → (A i j = 0 ↔ A j i = 0))
    (C : ι → List V)
    (hC : ∀ t, (supportDigraph A).IsDirectedCycle (C t) ∧ 3 ≤ (C t).length)
    (hspan : Submodule.span ℤ (Set.range fun t ↦
      cycleHomologyClass (supportDigraph A).toSimpleGraphInclusive (C t) (hC t).1.ne_nil
        (isChain_toSimpleGraphInclusive_of_isDirectedCycle (hC t).1)
        (adj_getLast_head_toSimpleGraphInclusive_of_isDirectedCycle (hC t).1
          (Nat.le_of_succ_le (hC t).2))) = ⊤)
    (hw : ∀ t, cycleWeight A (C t) = cycleWeight A (C t).reverse)
    (k : ℕ) (m : Fin k → ℕ) (idx : Fin k → V) :
    ∏ r : Fin k, (A ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (A ^ (m r)) (idx (finRotate k r)) (idx r) := by
  let G : SimpleGraph V := (supportDigraph A).toSimpleGraphInclusive
  let γ (t : ι) : OrderedSimplicialChain (graphSimplicialComplex G) ℤ 1 :=
    cycleChain G (C t) (hC t).1.ne_nil
      (isChain_toSimpleGraphInclusive_of_isDirectedCycle (hC t).1)
      (adj_getLast_head_toSimpleGraphInclusive_of_isDirectedCycle (hC t).1
        (Nat.le_of_succ_le (hC t).2))
  have hrev : ∀ (u : V) (p : ArrowWalk (supportDigraph A).AdjHom u u),
      ∀ a ∈ p.arrows, (supportDigraph A).Adj a.2.1 a.1 := by
    rintro _ _ ⟨x, y, e⟩ _
    rw [supportDigraph_adj]
    have he : A x y ≠ 0 := (supportDigraph_adj A x y).mp e.down
    by_cases h : x = y
    · subst h; exact he
    · exact fun h0 ↦ he ((hsym x y h).mpr h0)
  refine larcombeFennessey_of_closedWalk_weight_eq A hrev (fun u p ↦ ?_) k m idx
  have hG : ∀ a ∈ p.arrows, a.1 ≠ a.2.1 → G.Adj a.1 a.2.1 := fun a _ hne ↦ by
    dsimp only [G]; rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨hne, .inl a.2.2.down⟩
  rw [walkWeight_eq_walkLoopWeight_mul_seqChainWeight A G p hG,
    walkWeight_reverseArrowWalk_eq_walkLoopWeight_mul_seqChainWeight_negSeq A G p (hrev u p) hG]
  congr 1
  have hf : ∀ σ : SignedCell (graphSimplicialComplex G) 1, matrixEdgeWeight A G σ ≠ 0 :=
    matrixEdgeWeight_ne_zero fun x y hxy ↦ by
      dsimp only [G] at hxy; rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hxy
      exact hxy.2.elim (fun h1 ↦ (supportDigraph_adj A x y).mp h1)
        (fun h2 h0 ↦ (supportDigraph_adj A y x).mp h2 ((hsym x y hxy.1).mp h0))
  refine seqChainWeight_eq_neg hf ?_
  have hz_ker := mem_ker_boundary_seqToChain_walkNonLoopSeq A G p hG
  have hspan_G : Submodule.span ℤ (Set.range fun t ↦
      cycleHomologyClass G (C t) (hC t).1.ne_nil
        (isChain_toSimpleGraphInclusive_of_isDirectedCycle (hC t).1)
        (adj_getLast_head_toSimpleGraphInclusive_of_isDirectedCycle (hC t).1
          (Nat.le_of_succ_le (hC t).2))) = ⊤ := hspan
  have hspan_ker : Submodule.span ℤ (Set.range fun t ↦
      (⟨γ t, boundary_cycleChain G _ _ _ _⟩ :
        LinearMap.ker (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0))) =
      ⊤ := by
    have hmap := congrArg (Submodule.map (simplicialHomologyOneEquivKer G).toLinearMap) hspan_G
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      LinearMap.range_eq_top.mpr (simplicialHomologyOneEquivKer G).surjective] at hmap
    simpa only [Function.comp_def, LinearEquiv.coe_toLinearMap,
      simplicialHomologyOneEquivKer_cycleHomologyClass] using hmap
  have hmem_chain : seqToChain (walkNonLoopSeq A G p hG) ∈ Submodule.span ℤ (Set.range γ) := by
    have hmem_ker :
        (⟨seqToChain (walkNonLoopSeq A G p hG), hz_ker⟩ :
          LinearMap.ker (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0)) ∈
          Submodule.span ℤ (Set.range fun t ↦ (⟨γ t, boundary_cycleChain G _ _ _ _⟩ :
            LinearMap.ker
              (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0))) := by
      rw [hspan_ker]; exact Submodule.mem_top
    have hsub := Submodule.apply_mem_span_image_of_mem_span
      (LinearMap.ker (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0)).subtype
      hmem_ker
    rwa [← Set.range_comp] at hsub
  refine chainWeight_eq_neg_of_mem_span hf ?_ hmem_chain
  rintro _ ⟨t, rfl⟩
  dsimp only [γ]
  rw [chainWeight_cycleChain_eq_cycleWeight A G (C t) (hC t).1 (hC t).2 _ _,
    chainWeight_neg_cycleChain_eq_cycleWeight_reverse A G (C t) (hC t).1 (hC t).2 _ _]
  exact hw t

/-- **Cycle-basis Larcombe–Fennessey theorem**: over an integral domain `R`, if `A` has symmetric
off-diagonal zero pattern and admits a family of weight-balanced directed cycles of length at least
`3` whose homology classes form a `ℤ`-basis `b` of `H₁(D(A)^; ℤ)`, then every cyclic product of
matrix-power entries equals its reverse-indexed counterpart. -/
theorem larcombeFennessey_of_cycleBasis {V ι R : Type*} [Fintype V] [LinearOrder V]
    [CommRing R] [IsDomain R] (A : Matrix V V R)
    (hsym : ∀ i j : V, i ≠ j → (A i j = 0 ↔ A j i = 0))
    (C : ι → List V)
    (hC : ∀ t, (supportDigraph A).IsDirectedCycle (C t) ∧ 3 ≤ (C t).length)
    (b : Module.Basis ι ℤ
      ((graphSimplicialComplex (supportDigraph A).toSimpleGraphInclusive).SimplicialHomology ℤ 1))
    (hb : ∀ t, b t =
      cycleHomologyClass (supportDigraph A).toSimpleGraphInclusive (C t) (hC t).1.ne_nil
        (isChain_toSimpleGraphInclusive_of_isDirectedCycle (hC t).1)
        (adj_getLast_head_toSimpleGraphInclusive_of_isDirectedCycle (hC t).1
          (Nat.le_of_succ_le (hC t).2)))
    (hw : ∀ t, cycleWeight A (C t) = cycleWeight A (C t).reverse)
    (k : ℕ) (m : Fin k → ℕ) (idx : Fin k → V) :
    ∏ r : Fin k, (A ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (A ^ (m r)) (idx (finRotate k r)) (idx r) := by
  have hrange :
      (Set.range fun t ↦
        cycleHomologyClass (supportDigraph A).toSimpleGraphInclusive (C t) (hC t).1.ne_nil
          (isChain_toSimpleGraphInclusive_of_isDirectedCycle (hC t).1)
          (adj_getLast_head_toSimpleGraphInclusive_of_isDirectedCycle (hC t).1
            (Nat.le_of_succ_le (hC t).2))) = Set.range b := by
    ext x; simp [hb]
  exact larcombeFennessey_of_cycleSpan A hsym C hC (by rw [hrange]; exact b.span_eq) hw k m idx

end CycleBasisTheorem

/-! ### 2. Triangle-Condition Theorem -/

section TriangleConditionTheorem

private noncomputable def homologyEquivOfEq {V : Type*} [LinearOrder V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ = G₂) :
    (graphSimplicialComplex G₁).SimplicialHomology ℤ 1 ≃ₗ[ℤ]
      (graphSimplicialComplex G₂).SimplicialHomology ℤ 1 :=
  h ▸ LinearEquiv.refl ℤ _

private lemma homologyEquivOfEq_cycleHomologyClass {V : Type*} [LinearOrder V]
    {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) (C : List V) (hne : C ≠ [])
    (hchain₁ : C.IsChain G₁.Adj) (hclose₁ : G₁.Adj (C.getLast hne) (C.head hne))
    (hchain₂ : C.IsChain G₂.Adj) (hclose₂ : G₂.Adj (C.getLast hne) (C.head hne)) :
    homologyEquivOfEq h (cycleHomologyClass G₁ C hne hchain₁ hclose₁) =
      cycleHomologyClass G₂ C hne hchain₂ hclose₂ := by
  subst h; rfl

/-- **Triangle-condition Larcombe–Fennessey theorem**: let `A` be an `n × n` matrix over an
integral domain `R` with all off-diagonal entries nonzero. If every elementary triangle
`(i, j, j + 1)` (`i < j`, `j + 1 < n`) satisfies `A i j * A j (j + 1) * A (j + 1) i =
A j i * A (j + 1) j * A i (j + 1)`, then every cyclic product of matrix-power entries equals its
reverse-indexed counterpart. -/
theorem larcombeFennessey_of_triangleCondition {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j : Fin n, i ≠ j → A i j ≠ 0)
    (htri : ∀ i j : Fin n, (hij : i < j) → (hjn : j.1 + 1 < n) →
      A i j * A j ⟨j.1 + 1, hjn⟩ * A ⟨j.1 + 1, hjn⟩ i =
        A j i * A ⟨j.1 + 1, hjn⟩ j * A i ⟨j.1 + 1, hjn⟩)
    (k : ℕ) (m : Fin k → ℕ) (idx : Fin k → Fin n) :
    ∏ r : Fin k, (A ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (A ^ (m r)) (idx (finRotate k r)) (idx r) := by
  have hsym : ∀ i j : Fin n, i ≠ j → (A i j = 0 ↔ A j i = 0) := fun i j hij ↦
    ⟨fun h ↦ absurd h (hA i j hij), fun h ↦ absurd h (hA j i hij.symm)⟩
  have hGtop : (supportDigraph A).toSimpleGraphInclusive = ⊤ := by
    ext u v
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, .inl ((supportDigraph_adj A u v).mpr (hA u v hne))⟩⟩
  have hC : ∀ p : TriangleIdx n,
      (supportDigraph A).IsDirectedCycle (completeGraphTriangleList p) ∧
        3 ≤ (completeGraphTriangleList p).length := by
    intro p
    have hlist := completeGraphTriangleList_def p
    exact ⟨⟨completeGraphTriangleList_ne_nil p,
      completeGraphTriangleList_nodup p,
      (completeGraphTriangleList_isChain p).imp fun u v huv ↦
        (supportDigraph_adj A u v).mpr (hA u v huv),
      (supportDigraph_adj A _ _).mpr (hA _ _ (completeGraphTriangleList_close p))⟩,
      by rw [hlist]; simp⟩
  let b := (completeGraphTriangleHomologyBasis n).map (homologyEquivOfEq hGtop.symm)
  have hb : ∀ p : TriangleIdx n,
      b p = cycleHomologyClass (supportDigraph A).toSimpleGraphInclusive
        (completeGraphTriangleList p) (hC p).1.ne_nil
        (isChain_toSimpleGraphInclusive_of_isDirectedCycle (hC p).1)
        (adj_getLast_head_toSimpleGraphInclusive_of_isDirectedCycle (hC p).1
          (Nat.le_of_succ_le (hC p).2)) := fun p ↦ by
    dsimp only [b]
    rw [Module.Basis.map_apply, completeGraphTriangleHomologyBasis_apply]
    exact homologyEquivOfEq_cycleHomologyClass hGtop.symm _ _ _ _ _ _
  have hw : ∀ p : TriangleIdx n,
      cycleWeight A (completeGraphTriangleList p) =
        cycleWeight A (completeGraphTriangleList p).reverse := fun p ↦ by
    have hlist := completeGraphTriangleList_def p
    rw [hlist, cycleWeight_triple, cycleWeight_triple_reverse]
    exact htri p.1.1 p.1.2 p.2.1 p.2.2
  exact larcombeFennessey_of_cycleBasis A hsym completeGraphTriangleList hC b hb hw k m idx

end TriangleConditionTheorem

/-! ### 3. Acyclic-Matrix Theorem and Corollaries -/

section AcyclicTheorem

private theorem larcombeFennessey_of_isAcyclic_linearOrder {V R : Type*} [Fintype V]
    [LinearOrder V] [CommSemiring R] (A : Matrix V V R) (hA : IsAcyclicMatrix A) (k : ℕ)
    (m : Fin k → ℕ) (idx : Fin k → V) :
    ∏ r : Fin k, (A ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (A ^ (m r)) (idx (finRotate k r)) (idx r) := by
  have hD : HasNoLongDirectedCycle (supportDigraph A) := isAcyclicMatrix_iff.mp hA
  have hrev : ∀ (u : V) (p : ArrowWalk (supportDigraph A).AdjHom u u),
      ∀ a ∈ p.arrows, (supportDigraph A).Adj a.2.1 a.1 := fun _ p _ ha ↦
    adj_rev_of_mem_closedWalk_of_hasNoLongDirectedCycle hD p ha
  refine larcombeFennessey_of_closedWalk_weight_eq A hrev (fun u p ↦ ?_) k m idx
  let T : SimpleGraph V := walkSimpleGraph p
  have hT_adj : ∀ a ∈ p.arrows, a.1 ≠ a.2.1 → T.Adj a.1 a.2.1 := fun a ha hne ↦
    (walkSimpleGraph_adj p a.1 a.2.1).mpr ⟨hne, .inl ⟨a.2.2, ha⟩⟩
  have hker := ker_boundary_zero_eq_bot_of_isAcyclic
    (walkSimpleGraph_isAcyclic_of_hasNoLongDirectedCycle hD p)
  have h0 : seqToChain (walkNonLoopSeq A T p hT_adj) = 0 := by
    have hmem := mem_ker_boundary_seqToChain_walkNonLoopSeq A T p hT_adj
    rw [hker] at hmem; exact hmem
  rw [walkWeight_eq_walkLoopWeight_mul_seqChainWeight A T p hT_adj,
    walkWeight_reverseArrowWalk_eq_walkLoopWeight_mul_seqChainWeight_negSeq A T p (hrev u p) hT_adj,
    seqChainWeight_eq_neg_of_seqToChain_eq_zero (matrixEdgeWeight A T) h0]

/-- **Acyclic-matrix Larcombe–Fennessey theorem**: over any commutative semiring `R` and any
finite vertex type `V`, if `A` is acyclic (`supportDigraph A` has no directed cycle of length at
least `3`), then every cyclic product of matrix-power entries equals its reverse-indexed
counterpart. -/
theorem larcombeFennessey_of_isAcyclic {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (A : Matrix V V R) (hA : IsAcyclicMatrix A) (k : ℕ) (m : Fin k → ℕ) (idx : Fin k → V) :
    ∏ r : Fin k, (A ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (A ^ (m r)) (idx (finRotate k r)) (idx r) := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  convert @larcombeFennessey_of_isAcyclic_linearOrder V R _ (LinearOrder.lift' e e.injective) _
    A hA k m idx

/-- **Larcombe's `2 × 2` matrix-power identity**: for any `2 × 2` matrix `A` over a commutative
semiring `R` and any `m : ℕ`, `A 0 1 * (A ^ m) 1 0 = A 1 0 * (A ^ m) 0 1`. -/
theorem larcombe_two_by_two {R : Type*} [CommSemiring R] (A : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    A 0 1 * (A ^ m) 1 0 = A 1 0 * (A ^ m) 0 1 := by
  have h := larcombeFennessey_of_isAcyclic A (isAcyclicMatrix_fin_two A) 2 ![1, m] ![0, 1]
  have h0 : finRotate 2 0 = 1 := by decide
  have h1 : finRotate 2 1 = 0 := by decide
  simpa [Fin.prod_univ_two, h0, h1] using h

/-- **Generalized Larcombe–Fennessey theorem for tridiagonal matrices**: every canonical tridiagonal
matrix (`Matrix.IsTridiagonal`) over a commutative semiring `R` satisfies the cyclic matrix-power
product invariance identity. -/
theorem larcombeFennessey_of_isTridiagonal {n : ℕ} {R : Type*} [CommSemiring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) (k : ℕ) (m : Fin k → ℕ)
    (idx : Fin k → Fin n) :
    ∏ r : Fin k, (A ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (A ^ (m r)) (idx (finRotate k r)) (idx r) :=
  larcombeFennessey_of_isAcyclic A (isAcyclicMatrix_of_isTridiagonal hA) k m idx

end AcyclicTheorem

end

end Papers.arxiv_2109_10343
