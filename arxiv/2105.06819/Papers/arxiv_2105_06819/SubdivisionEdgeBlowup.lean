module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T K Jahfar, A V Chithra, "Construction of
   equienergetic and Randic' equienergetic graphs", arXiv:2105.06819,
   https://arxiv.org/abs/2105.06819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06819.Defs

/-!
# Edge-Blowup Subdivision Graph `S(G)_k`, Spectra, Energies, and Integrality

Formalizes the `S(G)_k` portion of Section 3 of T K Jahfar and A V Chithra,
*"Construction of equienergetic and Randić equienergetic graphs"* (`arXiv:2105.06819v1`):

1. **Operation 3.1 (`subdivisionEdgeBlowup`, `S(G)_k`)**: replaces each edge `e` of `G` by `k`
   parallel degree-`2` subdivision vertices, with `|V| + k * |E|` vertices, `2 * k * |E|` edges,
   degrees `k * G.degree v` and `2`, isomorphism `S(G)_1 ≃g S(G)`, bipartiteness, connectedness
   for `1 ≤ k`, and Kronecker bipartite-block decompositions for `adjMatrix` and `randicMatrix`.
2. **Adjacency spectrum, energy, and integrality**: eigenvector lift (`thm_3_1`), full root
   multiset and `spectrumMultiset` (`thm_3_1`), adjacency energy `ε(S(G)_k) = √k * ε(S(G))`
   (`cor_3_2`), regular-graph formula (`cor_3_3`), square-parameter integrality preservation
   (`cor_3_4`), and the integral family `S(K_{1,3})_{m^2}` including `k = 4, 9, 16` (`ex_3_1`).
3. **Randić spectrum and energy**: Randić eigenvector lift (`thm_3_5`), Randić spectrum multiset
   and characteristic polynomial factorization (`thm_3_5`), and `k`-independence of Randić energy
   `ε_R(S(G)_k) = ε_R(S(G))` for `1 ≤ k` (`cor_3_6`).

## Source correspondence

Corresponds to `subdivision_final.tex` (`arXiv:2105.06819v1`),
Section 3 (L490–L745):
- Operation 3.1 (``, L490–L524) → `subdivisionEdgeBlowup`,
  `card_verts_subdivisionEdgeBlowup`, `degree_subdivisionEdgeBlowup_inl`,
  `degree_subdivisionEdgeBlowup_inr`, `card_edgeFinset_subdivisionEdgeBlowup`,
  `subdivisionEdgeBlowupOneIso`, `Iso.subdivisionEdgeBlowup`,
  `isBipartite_subdivisionEdgeBlowup`, `Connected.subdivisionEdgeBlowup`,
  `adjMatrix_subdivisionEdgeBlowup`, `randicMatrix_subdivisionEdgeBlowup`.
- Theorem 3.1 (``, L527–L598) → `thm_3_1_eigenvector_subdivisionEdgeBlowup`,
  `thm_3_1_roots_charpoly_subdivisionEdgeBlowup`, `thm_3_1_spectrumMultiset_subdivisionEdgeBlowup`.
- Corollary 3.2 (L600–L602) → `cor_3_2_energy_subdivisionEdgeBlowup`.
- Corollary 3.3 (L604–L606) → `cor_3_3_energy_subdivisionEdgeBlowup_of_isRegularOfDegree`.
- Corollary 3.4 (``, L610–L612) → `cor_3_4_isIntegral_subdivisionEdgeBlowup`.
- Example 3.1 (L613–L618) → `example_3_1_spectrumMultiset_subdivisionGraph_claw`,
  `example_3_1_isIntegral_subdivisionEdgeBlowup_claw`, and concrete witnesses at `k = 4, 9, 16`.
- Theorem 3.5 (L620–L737) → `thm_3_5_randicEigenvector_subdivisionEdgeBlowup`,
  `thm_3_5_randicSpectrumMultiset_subdivisionEdgeBlowup`,
  `charpoly_randicMatrix_subdivisionEdgeBlowup_eq`.
- Corollary 3.6 (``, L742–L744) → `cor_3_6_randicEnergy_subdivisionEdgeBlowup`.

## Formalization Notes

None for the formal claims in L490–L745 (only a visual column shift in the unnumbered display
matrix for `D(S(G)_k)` at L514; the actual vertex degrees `k * deg(v)` and `2` are exact).
-/

public section

namespace Papers.arxiv_2105_06819

open scoped Matrix Polynomial Kronecker

/-! ### 1. Operation 3.1: The Edge-Blowup Subdivision Graph `S(G)_k` -/

section Operation31

/-- **Operation 3.1**: the edge-blowup subdivision graph `S(G)_k` of a simple graph `G`, obtained
by replacing each edge `e ∈ G.edgeSet` by `k` parallel degree-`2` vertices `(i, e)` (`i : Fin k`)
adjacent to the two endpoints of `e`, and removing the original edges of `G`. -/
def subdivisionEdgeBlowup {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph (V ⊕ (Fin k × G.edgeSet)) where
  Adj x y := match x, y with
    | .inl v, .inr (_, e) => v ∈ (e : Sym2 V)
    | .inr (_, e), .inl v => v ∈ (e : Sym2 V)
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by rintro (v | ⟨i, e⟩) (w | ⟨j, f⟩) h <;> exact h⟩
  loopless := ⟨by rintro (v | ⟨i, e⟩) h <;> exact h⟩

/-- Definitional expansion of `subdivisionEdgeBlowup`. -/
theorem subdivisionEdgeBlowup_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    subdivisionEdgeBlowup G k =
      { Adj := fun x y ↦ match x, y with
          | .inl v, .inr (_, e) => v ∈ (e : Sym2 V)
          | .inr (_, e), .inl v => v ∈ (e : Sym2 V)
          | .inl _, .inl _ => False
          | .inr _, .inr _ => False
        symm := ⟨by rintro (v | ⟨i, e⟩) (w | ⟨j, f⟩) h <;> exact h⟩
        loopless := ⟨by rintro (v | ⟨i, e⟩) h <;> exact h⟩ } := by
  rfl

/-- No two original vertices are adjacent in `subdivisionEdgeBlowup G k`. -/
@[simp, grind =]
theorem subdivisionEdgeBlowup_adj_inl_inl {V : Type*} (G : SimpleGraph V) (k : ℕ) (v w : V) :
    (subdivisionEdgeBlowup G k).Adj (.inl v) (.inl w) ↔ False := by
  rfl

/-- No two subdivision copy vertices are adjacent in `subdivisionEdgeBlowup G k`. -/
@[simp, grind =]
theorem subdivisionEdgeBlowup_adj_inr_inr {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (a b : Fin k × G.edgeSet) :
    (subdivisionEdgeBlowup G k).Adj (.inr a) (.inr b) ↔ False := by
  rfl

/-- Adjacency between an original vertex `.inl v` and a copy vertex `.inr (i, e)`. -/
@[simp, grind =]
theorem subdivisionEdgeBlowup_adj_inl_inr {V : Type*} (G : SimpleGraph V) (k : ℕ) (v : V)
    (i : Fin k) (e : G.edgeSet) :
    (subdivisionEdgeBlowup G k).Adj (.inl v) (.inr (i, e)) ↔ v ∈ (e : Sym2 V) := by
  rfl

/-- Adjacency between a copy vertex `.inr (i, e)` and an original vertex `.inl v`. -/
@[simp, grind =]
theorem subdivisionEdgeBlowup_adj_inr_inl {V : Type*} (G : SimpleGraph V) (k : ℕ) (i : Fin k)
    (e : G.edgeSet) (v : V) :
    (subdivisionEdgeBlowup G k).Adj (.inr (i, e)) (.inl v) ↔ v ∈ (e : Sym2 V) := by
  rfl

/-- Decidable adjacency in `subdivisionEdgeBlowup G k` from decidable vertex equality. -/
instance instDecidableRelSubdivisionEdgeBlowupAdj {V : Type*} (G : SimpleGraph V) (k : ℕ)
    [DecidableEq V] : DecidableRel (subdivisionEdgeBlowup G k).Adj
  | .inl v, .inl w => decidable_of_iff False (by simp)
  | .inr a, .inr b => decidable_of_iff False (by simp)
  | .inl v, .inr (i, e) => decidable_of_iff (v ∈ (e : Sym2 V)) (by simp)
  | .inr (i, e), .inl v => decidable_of_iff (v ∈ (e : Sym2 V)) (by simp)

/-- Vertex count of `S(G)_k`: `|V| + k * |E(G)|`. -/
theorem card_verts_subdivisionEdgeBlowup {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    Fintype.card (V ⊕ (Fin k × G.edgeSet)) = Fintype.card V + k * G.edgeFinset.card := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, SimpleGraph.edgeFinset,
    Set.toFinset_card]

/-- Degree of an original vertex `.inl v` in `subdivisionEdgeBlowup G k` equals `k * G.degree v`.
-/
@[simp, grind =]
theorem degree_subdivisionEdgeBlowup_inl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) :
    (subdivisionEdgeBlowup G k).degree (.inl v) = k * G.degree v := by
  have h := (subdivisionEdgeBlowup G k).degree_eq_sum_if_adj (R := ℕ) (.inl v)
  rw [Nat.cast_id, Fintype.sum_sum_type] at h
  simp only [subdivisionEdgeBlowup_adj_inl_inl, ite_false, Finset.sum_const_zero, zero_add,
    Fintype.sum_prod_type, subdivisionEdgeBlowup_adj_inl_inr] at h
  have hrow : ∑ e : G.edgeSet, (if v ∈ (e : Sym2 V) then 1 else 0) = G.degree v := by
    simpa only [SimpleGraph.vertexEdgeIncMatrix_apply, Nat.cast_id] using
      G.sum_vertexEdgeIncMatrix_row ℕ v
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

/-- Every subdivision copy vertex `.inr (i, e)` in `subdivisionEdgeBlowup G k` has degree `2`. -/
@[simp, grind =]
theorem degree_subdivisionEdgeBlowup_inr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (i : Fin k) (e : G.edgeSet) :
    (subdivisionEdgeBlowup G k).degree (.inr (i, e)) = 2 := by
  have h := (subdivisionEdgeBlowup G k).degree_eq_sum_if_adj (R := ℕ) (.inr (i, e))
  rw [Nat.cast_id, Fintype.sum_sum_type] at h
  simp only [subdivisionEdgeBlowup_adj_inr_inr, ite_false, Finset.sum_const_zero, add_zero,
    subdivisionEdgeBlowup_adj_inr_inl] at h
  exact h.trans
    (by simpa only [SimpleGraph.vertexEdgeIncMatrix_apply] using G.sum_vertexEdgeIncMatrix_col ℕ e)

/-- Edge count of `S(G)_k`: `2 * k * |E(G)|`. -/
@[simp, grind =]
theorem card_edgeFinset_subdivisionEdgeBlowup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (subdivisionEdgeBlowup G k).edgeFinset.card = 2 * k * G.edgeFinset.card := by
  have h1 := (subdivisionEdgeBlowup G k).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h1
  simp only [degree_subdivisionEdgeBlowup_inl, degree_subdivisionEdgeBlowup_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum] at h1
  have hcard : Fintype.card G.edgeSet = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  rw [h2, hcard] at h1
  have h4 : 2 * (subdivisionEdgeBlowup G k).edgeFinset.card =
      2 * (2 * k * G.edgeFinset.card) := by
    nlinarith
  omega

/-- When `k = 1`, `subdivisionEdgeBlowup G 1` is canonically isomorphic to `G.subdivisionGraph`. -/
def subdivisionEdgeBlowupOneIso {V : Type*} (G : SimpleGraph V) :
    subdivisionEdgeBlowup G 1 ≃g G.subdivisionGraph where
  toEquiv := Equiv.sumCongr (Equiv.refl V) (Equiv.uniqueProd G.edgeSet (Fin 1))
  map_rel_iff' := by
    rintro (v | ⟨i, e⟩) (w | ⟨j, f⟩) <;> simp

/-- A graph isomorphism `G ≃g H` induces an isomorphism `S(G)_k ≃g S(H)_k`. -/
def Iso.subdivisionEdgeBlowup {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (k : ℕ) :
    subdivisionEdgeBlowup G k ≃g subdivisionEdgeBlowup H k where
  toEquiv := Equiv.sumCongr φ.toEquiv (Equiv.prodCongr (Equiv.refl (Fin k))
    { toFun := fun e ↦ ⟨e.1.map φ, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b => exact H.mem_edgeSet.mpr (φ.map_adj_iff.mpr (G.mem_edgeSet.mp he))⟩
      invFun := fun e ↦ ⟨e.1.map φ.symm, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b => exact G.mem_edgeSet.mpr (φ.symm.map_adj_iff.mpr (H.mem_edgeSet.mp he))⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map]) })
  map_rel_iff' := by
    rintro (v | ⟨i, e, he⟩) (w | ⟨j, f, hf⟩) <;> simp [Sym2.mem_map, φ.injective.eq_iff]

/-- Every edge-blowup subdivision graph `subdivisionEdgeBlowup G k` is bipartite. -/
theorem isBipartite_subdivisionEdgeBlowup {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (subdivisionEdgeBlowup G k).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun x ↦ Sum.casesOn x (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) (by
    rintro (v | ⟨i, e⟩) (w | ⟨j, f⟩) h <;> simp_all)⟩

private def liftWalkSubdivisionEdgeBlowup {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) :
    ∀ {u v : V}, G.Walk u v → (subdivisionEdgeBlowup G k).Walk (.inl u) (.inl v)
  | _, _, .nil => .nil
  | u, _, .cons (v := w) huw p =>
    let i₀ : Fin k := ⟨0, hk⟩
    let e : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr huw⟩
    .cons ((subdivisionEdgeBlowup_adj_inl_inr G k u i₀ e).mpr (Sym2.mem_mk_left u w))
      (.cons ((subdivisionEdgeBlowup_adj_inr_inl G k i₀ e w).mpr (Sym2.mem_mk_right u w))
        (liftWalkSubdivisionEdgeBlowup hk p))

/-- For `1 ≤ k`, `subdivisionEdgeBlowup G k` preserves connectedness. -/
theorem Connected.subdivisionEdgeBlowup {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {k : ℕ} (hk : 1 ≤ k) :
    (_root_.Papers.arxiv_2105_06819.subdivisionEdgeBlowup G k).Connected where
  nonempty := ⟨.inl hG.nonempty.some⟩
  preconnected := by
    have hinl : ∀ u v : V,
        (_root_.Papers.arxiv_2105_06819.subdivisionEdgeBlowup G k).Reachable
          (.inl u) (.inl v) := by
      intro u v
      obtain ⟨p⟩ := hG.preconnected u v
      exact (liftWalkSubdivisionEdgeBlowup hk p).reachable
    rintro (u | ⟨i, e, he⟩) (v | ⟨j, f, hf⟩)
    · exact hinl u v
    · induction f using Sym2.ind with
      | _ a b => exact (hinl u a).trans (SimpleGraph.Adj.reachable (by simp))
    · induction e using Sym2.ind with
      | _ a b => exact (SimpleGraph.Adj.reachable (by simp)).trans (hinl a v)
    · induction e using Sym2.ind with
      | _ a₁ b₁ =>
        induction f using Sym2.ind with
        | _ a₂ b₂ =>
          exact ((SimpleGraph.Adj.reachable (by simp)).trans (hinl a₁ a₂)).trans
            (SimpleGraph.Adj.reachable (by simp))

/-- Equivalence splitting the left vertex block `V` into `Unit × V` for Kronecker block matrices.
-/
private def blowupBlockEquiv (V : Type*) (G : SimpleGraph V) (k : ℕ) :
    (V ⊕ (Fin k × G.edgeSet)) ≃ ((Unit × V) ⊕ (Fin k × G.edgeSet)) :=
  Equiv.sumCongr (Equiv.punitProd V).symm (Equiv.refl _)

/-- Reindexed adjacency matrix of `S(G)_k` as the bipartite block matrix of
`J_{1×k}(1) ⊗ₖ I(G)`. -/
theorem adjMatrix_subdivisionEdgeBlowup {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (R : Type*) [Semiring R] :
    Matrix.reindex
        (Equiv.sumCongr (Equiv.punitProd V).symm (Equiv.refl (Fin k × G.edgeSet)))
        (Equiv.sumCongr (Equiv.punitProd V).symm (Equiv.refl (Fin k × G.edgeSet)))
        ((subdivisionEdgeBlowup G k).adjMatrix R) =
      Matrix.bipartiteBlock
        (Matrix.constMatrix Unit (Fin k) (1 : R) ⊗ₖ G.vertexEdgeIncMatrix R) := by
  ext (⟨_, v⟩ | ⟨i, e⟩) (⟨_, w⟩ | ⟨j, f⟩) <;>
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.vertexEdgeIncMatrix_apply]

/-- Reindexed Randić matrix of `S(G)_k` as the bipartite block matrix of
`J_{1×k}(1 / √k) ⊗ₖ subdivisionRandicBlock G`. -/
theorem randicMatrix_subdivisionEdgeBlowup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Matrix.reindex
        (Equiv.sumCongr (Equiv.punitProd V).symm (Equiv.refl (Fin k × G.edgeSet)))
        (Equiv.sumCongr (Equiv.punitProd V).symm (Equiv.refl (Fin k × G.edgeSet)))
        (randicMatrix (subdivisionEdgeBlowup G k)) =
      Matrix.bipartiteBlock
        (Matrix.constMatrix Unit (Fin k) (1 / Real.sqrt k) ⊗ₖ subdivisionRandicBlock G) := by
  ext (⟨_, v⟩ | ⟨i, e⟩) (⟨_, w⟩ | ⟨j, f⟩)
  · simp [randicMatrix_apply]
  · by_cases hv : v ∈ (f : Sym2 V)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sumCongr_symm,
        Equiv.symm_symm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.punitProd_apply, Sum.map_inr,
        Equiv.refl_symm, Equiv.refl_apply, randicMatrix_apply, subdivisionEdgeBlowup_adj_inl_inr,
        hv, ite_true, degree_subdivisionEdgeBlowup_inl, degree_subdivisionEdgeBlowup_inr,
        Nat.cast_mul, Nat.cast_ofNat, Matrix.bipartiteBlock_apply_inl_inr,
        Matrix.kroneckerMap_apply, Matrix.constMatrix_apply, subdivisionRandicBlock_apply]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hd0 : (0 : ℝ) ≤ 2 * (G.degree v : ℝ) := by positivity
      calc
        1 / Real.sqrt ((k : ℝ) * (G.degree v : ℝ) * 2)
            = 1 / Real.sqrt ((k : ℝ) * (2 * (G.degree v : ℝ))) := by ring_nf
        _ = 1 / (Real.sqrt k * Real.sqrt (2 * (G.degree v : ℝ))) := by
            rw [Real.sqrt_mul hk0]
        _ = (1 / Real.sqrt k) * (1 / Real.sqrt (2 * (G.degree v : ℝ))) := by ring
    · simp [randicMatrix_apply, hv]
  · by_cases hw : w ∈ (e : Sym2 V)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sumCongr_symm,
        Equiv.symm_symm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_symm, Equiv.refl_apply,
        Sum.map_inl, Equiv.punitProd_apply, randicMatrix_apply, subdivisionEdgeBlowup_adj_inr_inl,
        hw, ite_true, degree_subdivisionEdgeBlowup_inr, degree_subdivisionEdgeBlowup_inl,
        Nat.cast_ofNat, Nat.cast_mul, Matrix.bipartiteBlock_apply_inr_inl,
        Matrix.kroneckerMap_apply, Matrix.constMatrix_apply, subdivisionRandicBlock_apply]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      calc
        1 / Real.sqrt (2 * ((k : ℝ) * (G.degree w : ℝ)))
            = 1 / Real.sqrt ((k : ℝ) * (2 * (G.degree w : ℝ))) := by ring_nf
        _ = 1 / (Real.sqrt k * Real.sqrt (2 * (G.degree w : ℝ))) := by
            rw [Real.sqrt_mul hk0]
        _ = (1 / Real.sqrt k) * (1 / Real.sqrt (2 * (G.degree w : ℝ))) := by ring
    · simp [randicMatrix_apply, hw]
  · simp [randicMatrix_apply]

end Operation31

/-! ### 2. Adjacency Spectrum, Energy, and Integrality of `S(G)_k` (Thm 3.1, Cors 3.2–3.4) -/

section AdjacencySpectrumAndEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma sum_elim_lift_ne_zero {α : Type*} (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : c ≠ 0)
    {x : V → ℝ} {y : α → ℝ} (hxy : Sum.elim x y ≠ 0) :
    (Sum.elim (c • x) (fun p : Fin k × α ↦ y p.2) : V ⊕ (Fin k × α) → ℝ) ≠ 0 := by
  intro h0
  apply hxy
  ext z
  rcases z with v | e
  · have hv := congrFun h0 (.inl v)
    simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
    exact (mul_eq_zero.mp hv).resolve_left hc
  · have he := congrFun h0 (.inr (⟨0, hk⟩, e))
    simpa using he

/-- **Theorem 3.1 (eigenvector lift)**: if `(x, y)` is an eigenvector of `S(G)` with eigenvalue
`τ`, then for `1 ≤ k`, `Z = (√k • x, y, …, y)` is a nonzero eigenvector of `S(G)_k` with
eigenvalue `√k * τ`. -/
theorem thm_3_1_eigenvector_subdivisionEdgeBlowup (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) {x : V → ℝ} {y : G.edgeSet → ℝ} {tau : ℝ} (hxy : Sum.elim x y ≠ 0)
    (heig : Sum.elim x y ∈ G.subdivisionGraph.eigenspace tau) :
    let Z : V ⊕ (Fin k × G.edgeSet) → ℝ := Sum.elim (Real.sqrt k • x) (fun p ↦ y p.2)
    Z ≠ 0 ∧ Z ∈ (subdivisionEdgeBlowup G k).eigenspace (Real.sqrt k * tau) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  refine ⟨sum_elim_lift_ne_zero k hk hsqrt_ne hxy, ?_⟩
  rw [SimpleGraph.mem_eigenspace_iff] at heig ⊢
  have hx_eq : ∀ v : V, (G.vertexEdgeIncMatrix ℝ *ᵥ y) v = tau * x v := fun v ↦ by
    have hv := congrFun heig (.inl v)
    simpa [G.adjMatrix_subdivisionGraph ℝ, Matrix.fromBlocks_mulVec, Matrix.mulVec_zero,
      zero_add] using hv
  have hy_eq : ∀ e : G.edgeSet, ((G.vertexEdgeIncMatrix ℝ)ᵀ *ᵥ x) e = tau * y e := fun e ↦ by
    have he := congrFun heig (.inr e)
    simpa [G.adjMatrix_subdivisionGraph ℝ, Matrix.fromBlocks_mulVec, Matrix.mulVec_zero,
      add_zero] using he
  ext z
  rcases z with v | ⟨i, e⟩
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      SimpleGraph.adjMatrix_apply, subdivisionEdgeBlowup_adj_inl_inl, ite_false, zero_mul,
      Finset.sum_const_zero, zero_add, subdivisionEdgeBlowup_adj_inl_inr, Sum.elim_inr,
      Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
    have hsum : ∑ e : G.edgeSet, (if v ∈ (e : Sym2 V) then (1 : ℝ) else 0) * y e = tau * x v := by
      simpa [Matrix.mulVec, dotProduct, SimpleGraph.vertexEdgeIncMatrix_apply] using hx_eq v
    simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (k : ℝ) * (tau * x v) = (Real.sqrt k * Real.sqrt k) * (tau * x v) := by
          rw [Real.mul_self_sqrt hk_pos.le]
      _ = (Real.sqrt k * tau) * (Real.sqrt k * x v) := by ring
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply,
      subdivisionEdgeBlowup_adj_inr_inl, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      subdivisionEdgeBlowup_adj_inr_inr, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
      Sum.elim_inr]
    have hsum : ∑ v : V, (if v ∈ (e : Sym2 V) then (1 : ℝ) else 0) * x v = tau * y e := by
      simpa [Matrix.mulVec, dotProduct, SimpleGraph.vertexEdgeIncMatrix_apply] using hy_eq e
    calc
      ∑ v : V, (if v ∈ (e : Sym2 V) then (1 : ℝ) else 0) * (Real.sqrt k * x v)
          = Real.sqrt k * ∑ v : V, (if v ∈ (e : Sym2 V) then (1 : ℝ) else 0) * x v := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = (Real.sqrt k * tau) * y e := by rw [hsum]; ring

/-- **Theorem 3.1 (characteristic roots)**: for `1 ≤ k`, the roots of
`((S(G)_k).adjMatrix ℝ).charpoly` consist of `0` with multiplicity
`|V| + k * |E(G)| - 2 * rank(I(G))` together with the nonzero roots of `S(G)` scaled by `√k`. -/
theorem thm_3_1_roots_charpoly_subdivisionEdgeBlowup (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    ((subdivisionEdgeBlowup G k).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate
          (Fintype.card V + k * G.edgeFinset.card - 2 * (G.vertexEdgeIncMatrix ℝ).rank) 0 +
        ((G.subdivisionGraph.adjMatrix ℝ).charpoly.roots.filter (· ≠ 0)).map
          (Real.sqrt k * ·) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let e := blowupBlockEquiv V G k
  have hchar : ((subdivisionEdgeBlowup G k).adjMatrix ℝ).charpoly =
      (Matrix.bipartiteBlock
        (Matrix.constMatrix Unit (Fin k) (1 : ℝ) ⊗ₖ G.vertexEdgeIncMatrix ℝ)).charpoly := by
    rw [← adjMatrix_subdivisionEdgeBlowup, Matrix.charpoly_reindex]
  have hsub : Matrix.bipartiteBlock (G.vertexEdgeIncMatrix ℝ) = G.subdivisionGraph.adjMatrix ℝ := by
    rw [Matrix.bipartiteBlock_def, G.adjMatrix_subdivisionGraph ℝ]
  rw [hchar, Matrix.roots_charpoly_bipartiteBlock_constMatrix_kronecker (α := Unit) (β := Fin k)
    one_pos (G.vertexEdgeIncMatrix ℝ), hsub]
  simp [SimpleGraph.edgeFinset, Set.toFinset_card]

/-- **Theorem 3.1 (spectrum multiset)**: for `1 ≤ k`, `(subdivisionEdgeBlowup G k).spectrumMultiset`
decomposes into `|V| + k * |E(G)| - 2 * rank(I(G))` zeros and the nonzero eigenvalues of
`G.subdivisionGraph` scaled by `√k`. -/
theorem thm_3_1_spectrumMultiset_subdivisionEdgeBlowup (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (subdivisionEdgeBlowup G k).spectrumMultiset =
      Multiset.replicate
          (Fintype.card V + k * G.edgeFinset.card - 2 * (G.vertexEdgeIncMatrix ℝ).rank) 0 +
        (G.subdivisionGraph.spectrumMultiset.filter (· ≠ 0)).map (Real.sqrt k * ·) := by
  rw [SimpleGraph.spectrumMultiset_def, SimpleGraph.spectrumMultiset_def]
  exact thm_3_1_roots_charpoly_subdivisionEdgeBlowup G hk

/-- **Corollary 3.2**: for every `k : ℕ` (including `k = 0`),
`(subdivisionEdgeBlowup G k).energy = Real.sqrt k * G.subdivisionGraph.energy`. -/
theorem cor_3_2_energy_subdivisionEdgeBlowup (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (subdivisionEdgeBlowup G k).energy = Real.sqrt k * G.subdivisionGraph.energy := by
  have hsub : Matrix.bipartiteBlock (G.vertexEdgeIncMatrix ℝ) = G.subdivisionGraph.adjMatrix ℝ := by
    rw [Matrix.bipartiteBlock_def, G.adjMatrix_subdivisionGraph ℝ]
  rw [SimpleGraph.energy_eq_charpolyEnergy,
    ← Matrix.charpolyEnergy_reindex (blowupBlockEquiv V G k), blowupBlockEquiv,
    adjMatrix_subdivisionEdgeBlowup,
    Matrix.charpolyEnergy_bipartiteBlock_constMatrix_kronecker (α := Unit) (β := Fin k)
      zero_le_one (G.vertexEdgeIncMatrix ℝ),
    hsub, ← SimpleGraph.energy_eq_charpolyEnergy]
  simp

/-- **Corollary 3.3**: if `G` is `r₁`-regular, then for every `k : ℕ`,
`(subdivisionEdgeBlowup G k).energy = 2 * Real.sqrt k * ∑ i, Real.sqrt (G.adjEigenvalues i + r₁)`.
-/
theorem cor_3_3_energy_subdivisionEdgeBlowup_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {r₁ : ℕ} (hreg : G.IsRegularOfDegree r₁) (k : ℕ) :
    (subdivisionEdgeBlowup G k).energy =
      2 * Real.sqrt k * ∑ i : Fin (Fintype.card V), Real.sqrt (G.adjEigenvalues i + (r₁ : ℝ)) := by
  rw [cor_3_2_energy_subdivisionEdgeBlowup, hreg.energy_subdivisionGraph]
  ring

/-- **Corollary 3.4**: if `G.subdivisionGraph` is integral and `k` is a perfect square, then
`subdivisionEdgeBlowup G k` is integral. -/
theorem cor_3_4_isIntegral_subdivisionEdgeBlowup {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hint : G.subdivisionGraph.IsIntegral) (hsq : ∃ m : ℕ, k = m ^ 2) :
    (subdivisionEdgeBlowup G k).IsIntegral := by
  rcases hsq with ⟨m, rfl⟩
  cases m with
  | zero =>
    rw [zero_pow two_ne_zero, SimpleGraph.isIntegral_iff]
    intro r hr
    have hadj0 : (subdivisionEdgeBlowup G 0).adjMatrix ℝ = 0 := by
      ext (v | ⟨i, _⟩) (w | ⟨j, _⟩)
      · simp [SimpleGraph.adjMatrix_apply]
      · exact Fin.elim0 j
      · exact Fin.elim0 i
      · exact Fin.elim0 i
    rw [hadj0, Matrix.charpoly_zero, Polynomial.roots_X_pow, Multiset.mem_nsmul] at hr
    exact ⟨0, by simp [Multiset.mem_singleton.mp hr.2]⟩
  | succ n =>
    have hk : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    rw [SimpleGraph.isIntegral_iff] at hint ⊢
    intro r hr
    rw [thm_3_1_roots_charpoly_subdivisionEdgeBlowup G hk, Multiset.mem_add] at hr
    rcases hr with hr0 | hrmap
    · exact ⟨0, by simp [Multiset.eq_of_mem_replicate hr0]⟩
    · rw [Multiset.mem_map] at hrmap
      rcases hrmap with ⟨tau, htau, htr⟩
      have htau_mem : tau ∈ (G.subdivisionGraph.adjMatrix ℝ).charpoly.roots :=
        (Multiset.mem_filter.mp htau).1
      obtain ⟨z, hz⟩ := hint tau htau_mem
      refine ⟨((n + 1 : ℕ) : ℤ) * z, ?_⟩
      have hsqrt : Real.sqrt (((n + 1) ^ 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
      rw [← htr, hsqrt, hz]
      push_cast
      ring

private lemma roots_charpoly_claw_subdivisionGraph :
    ((completeBipartiteGraph (Fin 1) (Fin 3)).subdivisionGraph.adjMatrix ℝ).charpoly.roots =
      ({(-2 : ℝ), -1, -1, 0, 1, 1, 2} : Multiset ℝ) := by
  have hcp := SimpleGraph.charpoly_subdivisionGraph_completeBipartiteGraph_one_three
  have hfac :
      (Polynomial.X : ℝ[X]) * (Polynomial.X ^ 2 - 1) ^ 2 * (Polynomial.X ^ 2 - 4) =
        (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 1) ^ 2 *
          (Polynomial.X - Polynomial.C (-1)) ^ 2 * (Polynomial.X - Polynomial.C 2) *
          (Polynomial.X - Polynomial.C (-2)) := by
    simp only [map_zero, map_one, map_neg, map_ofNat]
    ring
  rw [hcp, hfac]
  have hroots :
      ∀ (p q : ℝ[X]), p ≠ 0 → q ≠ 0 → (p * q).roots = p.roots + q.roots :=
    fun p q hp hq ↦ Polynomial.roots_mul (mul_ne_zero hp hq)
  rw [hroots _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero 0)
        (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1)))
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (-1))))
      (Polynomial.X_sub_C_ne_zero 2)) (Polynomial.X_sub_C_ne_zero (-2)),
    hroots _ _ (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero 0)
        (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1)))
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (-1)))) (Polynomial.X_sub_C_ne_zero 2),
    hroots _ _ (mul_ne_zero (Polynomial.X_sub_C_ne_zero 0)
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1)))
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (-1))),
    hroots _ _ (Polynomial.X_sub_C_ne_zero 0)
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1))]
  simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  ext x
  simp only [Multiset.count_add, Multiset.count_replicate, Multiset.insert_eq_cons,
    Multiset.count_cons, Multiset.count_singleton]
  grind

/-- **Example 3.1** (claw subdivision spectrum): the adjacency spectrum multiset of `S(K_{1,3})`
is `{-2, -1, -1, 0, 1, 1, 2}`. -/
theorem example_3_1_spectrumMultiset_subdivisionGraph_claw :
    (completeBipartiteGraph (Fin 1) (Fin 3)).subdivisionGraph.spectrumMultiset =
      ({(-2 : ℝ), -1, -1, 0, 1, 1, 2} : Multiset ℝ) := by
  rw [SimpleGraph.spectrumMultiset_def]
  exact roots_charpoly_claw_subdivisionGraph

/-- **Example 3.1**: for every `m : ℕ`, `S(K_{1,3})_{m^2}` is integral. -/
theorem example_3_1_isIntegral_subdivisionEdgeBlowup_claw (m : ℕ) :
    (subdivisionEdgeBlowup (completeBipartiteGraph (Fin 1) (Fin 3)) (m ^ 2)).IsIntegral :=
  cor_3_4_isIntegral_subdivisionEdgeBlowup
    SimpleGraph.isIntegral_subdivisionGraph_completeBipartiteGraph_one_three ⟨m, rfl⟩

/-- Concrete instance of Example 3.1 at `k = 4`. -/
theorem example_3_1_isIntegral_subdivisionEdgeBlowup_claw_four :
    (subdivisionEdgeBlowup (completeBipartiteGraph (Fin 1) (Fin 3)) 4).IsIntegral := by
  simpa using example_3_1_isIntegral_subdivisionEdgeBlowup_claw 2

/-- Concrete instance of Example 3.1 at `k = 9`. -/
theorem example_3_1_isIntegral_subdivisionEdgeBlowup_claw_nine :
    (subdivisionEdgeBlowup (completeBipartiteGraph (Fin 1) (Fin 3)) 9).IsIntegral := by
  simpa using example_3_1_isIntegral_subdivisionEdgeBlowup_claw 3

/-- Concrete instance of Example 3.1 at `k = 16`. -/
theorem example_3_1_isIntegral_subdivisionEdgeBlowup_claw_sixteen :
    (subdivisionEdgeBlowup (completeBipartiteGraph (Fin 1) (Fin 3)) 16).IsIntegral := by
  simpa using example_3_1_isIntegral_subdivisionEdgeBlowup_claw 4

end AdjacencySpectrumAndEnergy

/-! ### 3. Randić Spectrum and Energy of `S(G)_k` (Thm 3.5, Cor 3.6) -/

section RandicSpectrumAndEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 3.5 (Randić eigenvector lift)**: if `(x, y)` is a Randić eigenvector of `S(G)`
with eigenvalue `γ`, then for `1 ≤ k`, `W = (√k • x, y, …, y)` is a nonzero Randić eigenvector of
`S(G)_k` with the same eigenvalue `γ`. -/
theorem thm_3_5_randicEigenvector_subdivisionEdgeBlowup (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) {x : V → ℝ} {y : G.edgeSet → ℝ} {gamma : ℝ} (hxy : Sum.elim x y ≠ 0)
    (heig : randicMatrix G.subdivisionGraph *ᵥ Sum.elim x y = gamma • Sum.elim x y) :
    let W : V ⊕ (Fin k × G.edgeSet) → ℝ := Sum.elim (Real.sqrt k • x) (fun p ↦ y p.2)
    W ≠ 0 ∧ randicMatrix (subdivisionEdgeBlowup G k) *ᵥ W = gamma • W := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  refine ⟨sum_elim_lift_ne_zero k hk hsqrt_pos.ne' hxy, ?_⟩
  let B := subdivisionRandicBlock G
  have hx_eq : ∀ v : V, (B *ᵥ y) v = gamma * x v := fun v ↦ by
    have hv := congrFun heig (.inl v)
    simpa [B, randicMatrix_subdivisionGraph, Matrix.bipartiteBlock_def, Matrix.fromBlocks_mulVec,
      Matrix.mulVec_zero, zero_add] using hv
  have hy_eq : ∀ e : G.edgeSet, (Bᵀ *ᵥ x) e = gamma * y e := fun e ↦ by
    have he := congrFun heig (.inr e)
    simpa [B, randicMatrix_subdivisionGraph, Matrix.bipartiteBlock_def, Matrix.fromBlocks_mulVec,
      Matrix.mulVec_zero, add_zero] using he
  ext z
  rcases z with v | ⟨i, e⟩
  · have hsum : ∑ e : G.edgeSet, B v e * y e = gamma * x v := by
      simpa [Matrix.mulVec, dotProduct] using hx_eq v
    have hrow : ∑ _j : Fin k, ∑ f : G.edgeSet,
        (if v ∈ (f : Sym2 V) then
          1 / Real.sqrt (((k : ℝ) * (G.degree v : ℝ)) * 2) else 0) * y f =
        gamma * (Real.sqrt k * x v) := by
      have hterm : ∀ f : G.edgeSet,
          (if v ∈ (f : Sym2 V) then
            1 / Real.sqrt (((k : ℝ) * (G.degree v : ℝ)) * 2) else 0) * y f =
            (1 / Real.sqrt k) * (B v f * y f) := fun f ↦ by
        by_cases hvf : v ∈ (f : Sym2 V)
        · simp only [hvf, ite_true, B, subdivisionRandicBlock_apply]
          rw [show ((k : ℝ) * (G.degree v : ℝ)) * 2 = k * (2 * (G.degree v : ℝ)) by ring,
            Real.sqrt_mul hk_pos.le (2 * (G.degree v : ℝ))]
          ring
        · simp [B, hvf]
      calc
        ∑ _j : Fin k, ∑ f : G.edgeSet,
            (if v ∈ (f : Sym2 V) then
              1 / Real.sqrt (((k : ℝ) * (G.degree v : ℝ)) * 2) else 0) * y f
            = ∑ _j : Fin k, (1 / Real.sqrt k) * ∑ f : G.edgeSet, B v f * y f := by
                refine Finset.sum_congr rfl fun _ _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun f _ ↦ hterm f
        _ = (k : ℝ) * (1 / Real.sqrt k * (gamma * x v)) := by
              rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (Real.sqrt k * Real.sqrt k) * (1 / Real.sqrt k * (gamma * x v)) := by
              rw [Real.mul_self_sqrt hk_pos.le]
        _ = gamma * (Real.sqrt k * x v) := by field_simp [hsqrt_pos.ne']
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Fintype.sum_prod_type, randicMatrix_apply,
      subdivisionEdgeBlowup_adj_inl_inl, ite_false, zero_mul, Finset.sum_const_zero, zero_add,
      subdivisionEdgeBlowup_adj_inl_inr, degree_subdivisionEdgeBlowup_inl,
      degree_subdivisionEdgeBlowup_inr, Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    exact hrow
  · have hsum : ∑ v : V, B v e * x v = gamma * y e := by
      simpa [Matrix.mulVec, dotProduct] using hy_eq e
    have hcol : ∑ v : V,
        (if v ∈ (e : Sym2 V) then 1 / Real.sqrt (2 * ((k : ℝ) * (G.degree v : ℝ))) else 0) *
          (Real.sqrt k * x v) = gamma * y e := by
      have hterm : ∀ v : V,
          (if v ∈ (e : Sym2 V) then 1 / Real.sqrt (2 * ((k : ℝ) * (G.degree v : ℝ))) else 0) *
            (Real.sqrt k * x v) = B v e * x v := fun v ↦ by
        by_cases hve : v ∈ (e : Sym2 V)
        · simp only [hve, ite_true, B, subdivisionRandicBlock_apply]
          rw [mul_left_comm (2 : ℝ) (k : ℝ) (G.degree v : ℝ),
            Real.sqrt_mul hk_pos.le (2 * (G.degree v : ℝ))]
          field_simp [hsqrt_pos.ne']
        · simp [B, hve]
      simp_rw [hterm, hsum]
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, randicMatrix_apply,
      Nat.cast_mul, Nat.cast_ofNat] using hcol

/-- **Theorem 3.5 (Randić spectrum multiset)**: for `1 ≤ k`, `randicSpectrumMultiset (S(G)_k)`
consists of `0` with multiplicity `|V| + k * |E(G)| - 2 * rank(I(G))` together with the nonzero
Randić eigenvalues of `S(G)`. -/
theorem thm_3_5_randicSpectrumMultiset_subdivisionEdgeBlowup (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    randicSpectrumMultiset (subdivisionEdgeBlowup G k) =
      Multiset.replicate
          (Fintype.card V + k * G.edgeFinset.card - 2 * (G.vertexEdgeIncMatrix ℝ).rank) 0 +
        (randicSpectrumMultiset G.subdivisionGraph).filter (· ≠ 0) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hc₀ : 0 < 1 / Real.sqrt k := div_pos one_pos (Real.sqrt_pos.mpr hk_pos)
  have hchar : (randicMatrix (subdivisionEdgeBlowup G k)).charpoly =
      (Matrix.bipartiteBlock (Matrix.constMatrix Unit (Fin k) (1 / Real.sqrt k) ⊗ₖ
        subdivisionRandicBlock G)).charpoly := by
    rw [← randicMatrix_subdivisionEdgeBlowup, Matrix.charpoly_reindex]
  have hscale :
      1 / Real.sqrt k * Real.sqrt ((Fintype.card Unit * Fintype.card (Fin k) : ℕ) : ℝ) = 1 := by
    simp only [Fintype.card_unit, Fintype.card_fin, one_mul]
    exact one_div_mul_cancel (Real.sqrt_pos.mpr hk_pos).ne'
  rw [randicSpectrumMultiset_def, randicSpectrumMultiset_def, hchar,
    Matrix.roots_charpoly_bipartiteBlock_constMatrix_kronecker (α := Unit) (β := Fin k)
      hc₀ (subdivisionRandicBlock G),
    hscale, rank_subdivisionRandicBlock, randicMatrix_subdivisionGraph]
  simp [SimpleGraph.edgeFinset, Set.toFinset_card]

/-- Characteristic polynomial factorization of `randicMatrix (subdivisionEdgeBlowup G k)` for
`1 ≤ k` in terms of the nonzero Randić eigenvalues of `G.subdivisionGraph`. -/
theorem charpoly_randicMatrix_subdivisionEdgeBlowup_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (randicMatrix (subdivisionEdgeBlowup G k)).charpoly =
      Polynomial.X ^ (Fintype.card V + k * G.edgeFinset.card - 2 * (G.vertexEdgeIncMatrix ℝ).rank) *
        (((randicSpectrumMultiset G.subdivisionGraph).filter (· ≠ 0)).map
          fun r ↦ Polynomial.X - Polynomial.C r).prod := by
  rw [charpoly_randicMatrix_eq_prod, thm_3_5_randicSpectrumMultiset_subdivisionEdgeBlowup G hk,
    Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
  simp

/-- **Corollary 3.6**: for `1 ≤ k`, the Randić energy of `S(G)_k` equals the Randić energy of
`S(G)` (independent of `k`). -/
theorem cor_3_6_randicEnergy_subdivisionEdgeBlowup (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    randicEnergy (subdivisionEdgeBlowup G k) = randicEnergy G.subdivisionGraph := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hc₀ : 0 ≤ 1 / Real.sqrt k := div_nonneg zero_le_one (Real.sqrt_nonneg k)
  have hscale : 1 / Real.sqrt k * Real.sqrt ((Fintype.card Unit * Fintype.card (Fin k) : ℕ) : ℝ) =
      1 := by
    simp only [Fintype.card_unit, Fintype.card_fin, one_mul]
    exact one_div_mul_cancel (Real.sqrt_pos.mpr hk_pos).ne'
  rw [randicEnergy_eq_charpolyEnergy,
    ← Matrix.charpolyEnergy_reindex (blowupBlockEquiv V G k), blowupBlockEquiv,
    randicMatrix_subdivisionEdgeBlowup,
    Matrix.charpolyEnergy_bipartiteBlock_constMatrix_kronecker (α := Unit) (β := Fin k)
      hc₀ (subdivisionRandicBlock G),
    hscale, one_mul, ← randicMatrix_subdivisionGraph, ← randicEnergy_eq_charpolyEnergy]

end RandicSpectrumAndEnergy

end Papers.arxiv_2105_06819
