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

public import Papers.arxiv_2105_06819.SubdivisionEdgeBlowup
public import Papers.arxiv_2105_06819.SubdivisionBipartiteBlowup
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Comparisons Between `S(G)_k` and `S(G)_t^n`: Cospectrality and Randić Equienergeticity

Formalizes the cross-family comparison results in Section 3 of T K Jahfar and A V Chithra,
*"Construction of equienergetic and Randić equienergetic graphs"* (`arXiv:2105.06819v1`):

1. **Adjacency energy & order comparisons (Remark 3.1, Proposition 3.1, Remark 3.2)**:
   equal energy `ε(S(G)_{(t+1)(n+1)}) = ε(S(G)_t^n)`, exact order-difference equivalence
   `n ≠ 0 ∧ |V| ≠ (t + 1) * |E(G)|`, adjacency and Randić cospectrality of `S(G)_2` and
   `S(G)_0^1` when `|V| = |E(G)|`, and `ε(S(G)_0^1) = ε(S(G)_2)`.
2. **Example 3.5 (`SimpleGraph.pawGraph`)**: explicit characteristic polynomial and eigenvalue
   multisets of `S(paw)`, `S(paw)_2`, and `S(paw)_0^1`, plus non-isomorphic cospectrality via
   max degree `6` vs `4`.
3. **Randić equienergeticity, order conditions, & sharp repairs (Theorem 3.11, Note (1)–(2))**:
   `k`-independence `ε_R(S(G)_k) = ε_R(S(G)_t^n)` for `1 ≤ k`, exact vertex-count equivalences
   (both `p = q` and general `k * q = n * p + (t + 1) * q`, plus `t = n` and `t + 1 = n`
   specializations), and a sharp degree-obstruction non-isomorphism theorem (`1 ≤ q`, `1 ≤ n`,
   `3 ≤ (t + 1) * d_max`).
4. **Randić cospectral families, Example 3.6 (`P_3`), and `S(K_2)_t^n` (Proposition 3.2, Note)**:
   infinite Randić cospectral and non-isomorphic Randić cospectral pairs, full Randić spectra of
   `S(P_3)`, `S(P_3)_2^2`, and `S(P_3)_6`, and Randić integrality of `S(K_2)_t^n`.

## Source correspondence

Corresponds to `subdivision_final.tex` (`arXiv:2105.06819v1`),
Section 3 (L1113–L1165, L1410–L1478):
- Remark 3.1 (L1113–L1121) → `remark_3_1_energy_eq`, `remark_3_1_card_verts_ne_iff`.
- Proposition 3.1 (L1134–L1136) & Remark 3.2 (L1163–L1165) → `prop_3_1_areCospectral`,
  `prop_3_1_areRandicCospectral`, `prop_3_1_areNonIsoCospectral`,
  `prop_3_1_areNonIsoRandicCospectral`, `remark_3_2_energy_eq`.
- Example 3.5 (L1141–L1162) → `edgeFinset_card_pawGraph`, `charpoly_subdivisionGraph_pawGraph`,
  `example_3_5_spectrumMultiset_S_paw`, `example_3_5_spectrumMultiset_S_paw_2`,
  `example_3_5_spectrumMultiset_S_paw_1_0`, `example_3_5_areNonIsoCospectral`.
- Theorem 3.11 (L1411–L1413) → `thm_3_11_randicEnergy_eq`,
  `thm_3_11_areRandicEquienergetic_of_isEmpty`, `thm_3_11_isEmpty_iso_of_deg_bound`,
  `thm_3_11_isEmpty_iso_of_exists_deg_bound`, `thm_3_11_areRandicEquienergetic`.
- Note (1) & (2) (L1417–L1419) → `note_card_verts_eq_iff_of_card_eq`, `note_card_verts_eq_iff`,
  `note_card_verts_eq_iff_of_t_eq`, `note_card_verts_eq_iff_of_t_add_one_eq`,
  `note_card_verts_eq_iff_real_of_t_eq`, `note_card_verts_eq_iff_real_of_t_add_one_eq`.
- Proposition 3.2 (L1426–L1431) → `prop_3_2_areRandicCospectral`,
  `prop_3_2_areRandicCospectral_real`, `prop_3_2_areNonIsoRandicCospectral`.
- Example 3.6 (L1432–L1460) → `charpoly_randicMatrix_subdivisionGraph_pathGraph_three`,
  `example_3_6_randicSpectrumMultiset_S_P3`, `example_3_6_randicSpectrumMultiset_S_P3_2_2`,
  `example_3_6_randicSpectrumMultiset_S_P3_6`, `example_3_6_areNonIsoRandicCospectral_P3`.
- Note (L1475–L1476) → `charpoly_randicMatrix_subdivisionGraph_completeGraph_fin_two`,
  `randicSpectrumMultiset_subdivisionGraph_completeGraph_fin_two`, `note_isRandicIntegral_S_K2`.

## Formalization Notes

1. **Remark 3.1 (L1120)**: asserted that `S(G)_{(t+1)(n+1)}` and `S(G)_t^n` have different
   orders, without noting that their orders coincide iff `n = 0 ∨ |V| = (t + 1) * |E(G)|`.
2. **Proposition 3.1 (L1134–L1136)**: under the paper's non-isomorphic cospectrality convention
   (`L104`), `|V| = |E(G)|` alone does not guarantee non-isomorphism (e.g. `S(K_3)_2 ≃g S(K_3)_0^1`
   on `K_3`). A sharp sufficient condition is `|V| = |E(G)|` together with `∃ v, 3 ≤ G.degree v`
   (`prop_3_1_areNonIsoCospectral`, `prop_3_1_areNonIsoRandicCospectral`).
3. **Theorem 3.11 (L1411–L1413)**: omitted `1 ≤ k` and non-isomorphism hypotheses; equal order
   alone allows `S(G)_{t+1} ≃g S(G)_t^0` when `n = 0`, as well as `S(K_2)_4 ≃g K_{2,4} ≃g
   S(K_2)_1^1` and `S(C_3)_2 ≃g S(C_3)_0^1`. A sharp sufficient condition for non-isomorphism is
   `1 ≤ q`, `1 ≤ n`, and `3 ≤ (t + 1) * max_v G.degree v`.
4. **Note (1) & (2) (L1417–L1419)**: Note (1) tacitly requires `1 ≤ |V|` (when `|V| = |E| = 0`,
   both orders are `0` for all `k`). Note (2) (`subdivision_final.tex` L1419) wrote
   "either $k = n(\frac{p+q}{q}) + 1$ or $k = n(\frac{p+q}{q})$" without stating the Operation 3.2
   condition `t = n ∨ t + 1 = n` (and `1 ≤ q` for division); e.g. for `G = P_3` (`p = 3, q = 2`)
   with `n = 2, t = 0`, equal order holds at `k = 4` (`|V| = 11` for both), whereas
   `n * ((p + q) / q) + 1 = 6` and `n * ((p + q) / q) = 5`.
5. **Proposition 3.2 (L1426–L1431)**: tacitly assumes `1 ≤ |E(G)|` (ensuring `1 ≤ k` and valid
   division by `q`), and non-isomorphic Randić cospectrality requires a degree obstruction.
6. **Note (L1475–L1476)**: states `S(K_2)_t^n` is Randić integral for `t = n` or `t = n - 1`; in
   fact `S(K_2)` has Randić spectrum `{-1, 0, 1}`, so `S(K_2)_t^n` is Randić integral for all
   `n, t : ℕ`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2105_06819

/-! ### 1. Adjacency Comparisons: Remark 3.1, Proposition 3.1, and Remark 3.2 -/

section AdjacencyComparisons

/-- **Remark 3.1 (energy equality)**: for every finite simple graph `G` and `n, t : ℕ`,
`S(G)_{(t+1)(n+1)}` and `S(G)_t^n` have the same adjacency energy. -/
theorem remark_3_1_energy_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n t : ℕ) :
    (subdivisionEdgeBlowup G ((t + 1) * (n + 1))).energy =
      (subdivisionBipartiteBlowup G n t).energy := by
  rw [cor_3_2_energy_subdivisionEdgeBlowup, cor_3_8_energy_subdivisionBipartiteBlowup]

/-- **Remark 3.1 (order difference)**: `S(G)_{(t+1)(n+1)}` and `S(G)_t^n` have different vertex
counts if and only if `n ≠ 0` and `Fintype.card V ≠ (t + 1) * G.edgeFinset.card`. -/
theorem remark_3_1_card_verts_ne_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n t : ℕ) :
    Fintype.card (V ⊕ (Fin ((t + 1) * (n + 1)) × G.edgeSet)) ≠
        Fintype.card ((Fin (n + 1) × V) ⊕ (Fin (t + 1) × G.edgeSet)) ↔
      n ≠ 0 ∧ Fintype.card V ≠ (t + 1) * G.edgeFinset.card := by
  rw [card_verts_subdivisionEdgeBlowup, card_verts_subdivisionBipartiteBlowup]
  have h1 :
      Fintype.card V + (t + 1) * (n + 1) * G.edgeFinset.card =
        Fintype.card V + (t + 1) * G.edgeFinset.card + n * ((t + 1) * G.edgeFinset.card) := by
    ring
  have h2 :
      (n + 1) * Fintype.card V + (t + 1) * G.edgeFinset.card =
        Fintype.card V + (t + 1) * G.edgeFinset.card + n * Fintype.card V := by
    ring
  rw [h1, h2, ne_eq, add_right_inj]
  constructor
  · intro hne
    refine ⟨fun hn0 ↦ hne (by rw [hn0, zero_mul, zero_mul]), fun hv ↦ hne (by rw [hv])⟩
  · rintro ⟨hn, hv⟩ heq
    exact hv (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) heq).symm

/-- **Proposition 3.1**: if `|V| = |E(G)|`, then `S(G)_2` and `S(G)_0^1` are adjacency
cospectral. -/
theorem prop_3_1_areCospectral {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hpq : Fintype.card V = G.edgeFinset.card) :
    (subdivisionEdgeBlowup G 2).AreCospectral (subdivisionBipartiteBlowup G 1 0) := by
  rw [SimpleGraph.areCospectral_iff_spectrumMultiset_eq,
    thm_3_1_spectrumMultiset_subdivisionEdgeBlowup G (by norm_num : 1 ≤ 2),
    thm_3_7_spectrumMultiset_subdivisionBipartiteBlowup G 1 0, hpq]
  have hcnt :
      G.edgeFinset.card + 2 * G.edgeFinset.card - 2 * (G.vertexEdgeIncMatrix ℝ).rank =
        (1 + 1) * G.edgeFinset.card + (0 + 1) * G.edgeFinset.card -
          2 * (G.vertexEdgeIncMatrix ℝ).rank := by
    omega
  have hscale :
      Real.sqrt (((0 + 1 : ℕ) * (1 + 1 : ℕ) : ℕ) : ℝ) = Real.sqrt ((2 : ℕ) : ℝ) := by
    norm_num
  rw [hcnt, hscale]

/-- **Proposition 3.1 (Randić counterpart)**: if `|V| = |E(G)|`, then `S(G)_2` and `S(G)_0^1` are
Randić cospectral. -/
theorem prop_3_1_areRandicCospectral {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hpq : Fintype.card V = G.edgeFinset.card) :
    AreRandicCospectral (subdivisionEdgeBlowup G 2) (subdivisionBipartiteBlowup G 1 0) := by
  rw [areRandicCospectral_iff_randicSpectrumMultiset_eq,
    thm_3_5_randicSpectrumMultiset_subdivisionEdgeBlowup G (by norm_num : 1 ≤ 2),
    thm_3_10_randicSpectrumMultiset_subdivisionBipartiteBlowup G 1 0, hpq]
  have hcnt :
      G.edgeFinset.card + 2 * G.edgeFinset.card - 2 * (G.vertexEdgeIncMatrix ℝ).rank =
        (1 + 1) * G.edgeFinset.card + (0 + 1) * G.edgeFinset.card -
          2 * (G.vertexEdgeIncMatrix ℝ).rank := by
    omega
  rw [hcnt]

/-- **Remark 3.2**: for every finite simple graph `G`, `ε(S(G)_0^1) = ε(S(G)_2)`. -/
theorem remark_3_2_energy_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (subdivisionBipartiteBlowup G 1 0).energy = (subdivisionEdgeBlowup G 2).energy :=
  (remark_3_1_energy_eq G 1 0).symm

end AdjacencyComparisons

/-! ### 2. Example 3.5: The Paw Graph (`SimpleGraph.pawGraph`) -/

section Example35

private lemma pawGraph_deg_eq (v : Fin 4) :
    SimpleGraph.pawGraph.degree v = ![2, 2, 3, 1] v := by fin_cases v <;> decide

private lemma pawGraph_deg_le_three (v : Fin 4) :
    SimpleGraph.pawGraph.degree v ≤ 3 := by fin_cases v <;> decide

/-- `SimpleGraph.pawGraph` has `4` edges (matching `p = q = 4` in Example 3.5). -/
theorem edgeFinset_card_pawGraph : SimpleGraph.pawGraph.edgeFinset.card = 4 := by decide

private lemma connected_pawGraph : SimpleGraph.pawGraph.Connected :=
  SimpleGraph.isTree_pawSpanningTree.connected.mono SimpleGraph.pawSpanningTree_le_pawGraph

private lemma not_isBipartite_pawGraph : ¬ SimpleGraph.pawGraph.IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  omega

private lemma rank_vertexEdgeIncMatrix_pawGraph :
    (SimpleGraph.pawGraph.vertexEdgeIncMatrix ℝ).rank = 4 := by
  rw [connected_pawGraph.rank_vertexEdgeIncMatrix_real_of_not_isBipartite not_isBipartite_pawGraph,
    Fintype.card_fin]

private lemma pawGraph_adj_int (a b : Fin 4) :
    (if SimpleGraph.pawGraph.Adj a b then (1 : ℤ) else 0) =
      ![![0, 1, 1, 0], ![1, 0, 1, 0], ![1, 1, 0, 1], ![0, 0, 1, 0]] a b := by
  have ht : ∀ u v : Fin 4, SimpleGraph.pawGraph.Adj u v →
      (1 : ℤ) = ![![0, 1, 1, 0], ![1, 0, 1, 0], ![1, 1, 0, 1], ![0, 0, 1, 0]] u v := by decide
  have hf : ∀ u v : Fin 4, ¬ SimpleGraph.pawGraph.Adj u v →
      (0 : ℤ) = ![![0, 1, 1, 0], ![1, 0, 1, 0], ![1, 1, 0, 1], ![0, 0, 1, 0]] u v := by decide
  by_cases h : SimpleGraph.pawGraph.Adj a b
  · simp only [h, ite_true]; exact ht a b h
  · simp only [h, ite_false]; exact hf a b h

private lemma pawGraph_signlessLaplacian_int :
    SimpleGraph.pawGraph.adjMatrix ℤ + SimpleGraph.pawGraph.degMatrix ℤ =
      Matrix.of ![![2, 1, 1, 0], ![1, 2, 1, 0], ![1, 1, 3, 1], ![0, 0, 1, 1]] := by
  ext i j
  rw [Matrix.add_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    pawGraph_deg_eq, pawGraph_adj_int, Matrix.of_apply]
  have ht : ∀ u : Fin 4,
      ![![0, 1, 1, 0], ![1, 0, 1, 0], ![1, 1, 0, 1], ![0, 0, 1, 0]] u u +
        ((![2, 2, 3, 1] u : ℕ) : ℤ) =
      ![![2, 1, 1, 0], ![1, 2, 1, 0], ![1, 1, 3, 1], ![0, 0, 1, 1]] u u := by decide
  have hf : ∀ u v : Fin 4, u ≠ v →
      ![![(0 : ℤ), 1, 1, 0], ![1, 0, 1, 0], ![1, 1, 0, 1], ![0, 0, 1, 0]] u v + 0 =
      ![![2, 1, 1, 0], ![1, 2, 1, 0], ![1, 1, 3, 1], ![0, 0, 1, 1]] u v := by decide
  by_cases hij : i = j
  · subst hij; simp only [ite_true]; exact ht i
  · simp only [hij, ite_false]; exact hf i j hij

private lemma charpoly_pawGraph_signlessLaplacian_int :
    (SimpleGraph.pawGraph.adjMatrix ℤ + SimpleGraph.pawGraph.degMatrix ℤ).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X ^ 2 - 5 * Polynomial.X + 2) := by
  rw [pawGraph_signlessLaplacian_int, Matrix.charpoly, Matrix.det_fin_four]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 4) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 4) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 4) ≠ 3),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 4) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 4) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 4) ≠ 3),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 4) ≠ 3),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (3 : Fin 4) ≠ 2),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_zero, map_one, map_ofNat]
  ring

private lemma charpoly_pawGraph_signlessLaplacian :
    (SimpleGraph.pawGraph.adjMatrix ℝ + SimpleGraph.pawGraph.degMatrix ℝ).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X ^ 2 - 5 * Polynomial.X + 2) := by
  have hmap :
      SimpleGraph.pawGraph.adjMatrix ℝ + SimpleGraph.pawGraph.degMatrix ℝ =
        (SimpleGraph.pawGraph.adjMatrix ℤ + SimpleGraph.pawGraph.degMatrix ℤ).map
          (Int.castRingHom ℝ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply, eq_intCast, Int.cast_add]
    split_ifs <;> simp only [Int.cast_one, Int.cast_zero, Int.cast_natCast]
  have hchar := congrArg (Polynomial.map (Int.castRingHom ℝ))
    charpoly_pawGraph_signlessLaplacian_int
  rw [← Matrix.charpoly_map, ← hmap] at hchar
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat] at hchar
  exact hchar

/-- **Example 3.5 (characteristic polynomial of `S(paw)`)**:
`χ(A(S(paw)); X) = (X^2 - 1) * (X^2 - 2) * (X^4 - 5 * X^2 + 2)`. -/
theorem charpoly_subdivisionGraph_pawGraph :
    (SimpleGraph.pawGraph.subdivisionGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 2) *
        (Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 2) := by
  let B := SimpleGraph.pawGraph.vertexEdgeIncMatrix ℝ
  have hschur := Matrix.X_pow_mul_charpoly_bipartiteBlock B
  have hcardE : Fintype.card SimpleGraph.pawGraph.edgeSet = 4 := by
    rw [← Set.toFinset_card]; exact edgeFinset_card_pawGraph
  have hsub : Matrix.bipartiteBlock B = SimpleGraph.pawGraph.subdivisionGraph.adjMatrix ℝ := by
    rw [Matrix.bipartiteBlock_def, SimpleGraph.pawGraph.adjMatrix_subdivisionGraph ℝ]
  have hBBT : B * Bᵀ = SimpleGraph.pawGraph.adjMatrix ℝ + SimpleGraph.pawGraph.degMatrix ℝ :=
    SimpleGraph.pawGraph.vertexEdgeIncMatrix_mul_transpose ℝ
  rw [hsub, hBBT, charpoly_pawGraph_signlessLaplacian, Fintype.card_fin, hcardE] at hschur
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.one_comp, Polynomial.ofNat_comp] at hschur
  refine mul_left_cancel₀ (pow_ne_zero 4 (Polynomial.X_ne_zero (R := ℝ))) ?_
  rw [hschur]; ring

private lemma sqrt_seventeen_lt_five : Real.sqrt 17 < 5 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **Example 3.5 (spectrum multiset of `S(paw)`)**:
`spec(S(paw)) = {±1, ±√2, ±√((5 ± √17) / 2)}`. -/
theorem example_3_5_spectrumMultiset_S_paw :
    SimpleGraph.pawGraph.subdivisionGraph.spectrumMultiset =
      ({-Real.sqrt ((5 + Real.sqrt 17) / 2), -Real.sqrt 2, -1,
        -Real.sqrt ((5 - Real.sqrt 17) / 2), Real.sqrt ((5 - Real.sqrt 17) / 2),
        1, Real.sqrt 2, Real.sqrt ((5 + Real.sqrt 17) / 2)} : Multiset ℝ) := by
  let r₁ := Real.sqrt ((5 + Real.sqrt 17) / 2)
  let r₂ := Real.sqrt ((5 - Real.sqrt 17) / 2)
  have hr₁_sq : r₁ ^ 2 = (5 + Real.sqrt 17) / 2 := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = (5 - Real.sqrt 17) / 2 :=
    Real.sq_sqrt (by linarith [sqrt_seventeen_lt_five])
  have hsum : r₁ ^ 2 + r₂ ^ 2 = 5 := by linarith
  have hprod : r₁ ^ 2 * r₂ ^ 2 = 2 := by
    rw [hr₁_sq, hr₂_sq]; have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num); nlinarith
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfac :
      (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 2) *
          (Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 2) =
        (({-r₁, -Real.sqrt 2, -1, -r₂, r₂, 1, Real.sqrt 2, r₁} : Multiset ℝ).map
          fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, map_one, map_neg]
    have hq₁ : (Polynomial.X ^ 2 - 1 : ℝ[X]) = (Polynomial.X - 1) * (Polynomial.X + 1) := by ring
    have hq₂ : Polynomial.X ^ 2 - 2 =
        (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
          (Polynomial.X + Polynomial.C (Real.sqrt 2)) := by
      rw [show (2 : ℝ[X]) = Polynomial.C (Real.sqrt 2 ^ 2) by rw [h2, map_ofNat], map_pow]; ring
    have hq₃ : Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 2 =
        (Polynomial.X ^ 2 - Polynomial.C (r₁ ^ 2)) *
          (Polynomial.X ^ 2 - Polynomial.C (r₂ ^ 2)) := by
      rw [show (5 : ℝ[X]) = Polynomial.C (r₁ ^ 2 + r₂ ^ 2) by rw [hsum, map_ofNat],
        show (2 : ℝ[X]) = Polynomial.C (r₁ ^ 2 * r₂ ^ 2) by rw [hprod, map_ofNat],
        map_add, map_mul]; ring
    rw [hq₁, hq₂, hq₃, map_pow, map_pow]; ring
  rw [SimpleGraph.spectrumMultiset_def, charpoly_subdivisionGraph_pawGraph, hfac,
    Polynomial.roots_multiset_prod_X_sub_C]

private lemma spectrumMultiset_S_paw_filter_ne_zero :
    SimpleGraph.pawGraph.subdivisionGraph.spectrumMultiset.filter (· ≠ 0) =
      SimpleGraph.pawGraph.subdivisionGraph.spectrumMultiset := by
  rw [Multiset.filter_eq_self]; intro x hx
  rw [example_3_5_spectrumMultiset_S_paw] at hx
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  have hpos1 : (0 : ℝ) < Real.sqrt ((5 + Real.sqrt 17) / 2) := by positivity
  have hpos2 : (0 : ℝ) < Real.sqrt ((5 - Real.sqrt 17) / 2) :=
    Real.sqrt_pos.mpr (by linarith [sqrt_seventeen_lt_five])
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact neg_ne_zero.mpr hpos1.ne'
  · exact neg_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  · norm_num
  · exact neg_ne_zero.mpr hpos2.ne'
  · exact hpos2.ne'
  · norm_num
  · exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  · exact hpos1.ne'

private lemma sqrt_two_mul_paw_one :
    Real.sqrt 2 * Real.sqrt ((5 + Real.sqrt 17) / 2) = Real.sqrt (5 + Real.sqrt 17) := by
  rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring

private lemma sqrt_two_mul_paw_two :
    Real.sqrt 2 * Real.sqrt ((5 - Real.sqrt 17) / 2) = Real.sqrt (5 - Real.sqrt 17) := by
  rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring

/-- **Example 3.5 (spectrum multiset of `S(paw)_2`)**:
`spec(S(paw)_2) = {0^4, ±2, ±√2, ±√(5 ± √17)}`. -/
theorem example_3_5_spectrumMultiset_S_paw_2 :
    (subdivisionEdgeBlowup SimpleGraph.pawGraph 2).spectrumMultiset =
      Multiset.replicate 4 0 +
        ({-Real.sqrt (5 + Real.sqrt 17), -2, -Real.sqrt 2, -Real.sqrt (5 - Real.sqrt 17),
          Real.sqrt (5 - Real.sqrt 17), Real.sqrt 2, 2, Real.sqrt (5 + Real.sqrt 17)} :
          Multiset ℝ) := by
  rw [thm_3_1_spectrumMultiset_subdivisionEdgeBlowup SimpleGraph.pawGraph (by norm_num : 1 ≤ 2),
    Fintype.card_fin, edgeFinset_card_pawGraph, rank_vertexEdgeIncMatrix_pawGraph,
    spectrumMultiset_S_paw_filter_ne_zero, example_3_5_spectrumMultiset_S_paw]
  have h2 : Real.sqrt ((2 : ℕ) : ℝ) = Real.sqrt 2 := by norm_num
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, h2, mul_neg,
    mul_one, sqrt_two_mul_paw_one, sqrt_two_mul_paw_two, hsq2]

/-- **Example 3.5 (spectrum multiset of `S(paw)_0^1`)**:
`spec(S(paw)_0^1) = {0^4, ±2, ±√2, ±√(5 ± √17)}`. -/
theorem example_3_5_spectrumMultiset_S_paw_1_0 :
    (subdivisionBipartiteBlowup SimpleGraph.pawGraph 1 0).spectrumMultiset =
      Multiset.replicate 4 0 +
        ({-Real.sqrt (5 + Real.sqrt 17), -2, -Real.sqrt 2, -Real.sqrt (5 - Real.sqrt 17),
          Real.sqrt (5 - Real.sqrt 17), Real.sqrt 2, 2, Real.sqrt (5 + Real.sqrt 17)} :
          Multiset ℝ) := by
  have hcos := prop_3_1_areCospectral SimpleGraph.pawGraph
    (by rw [Fintype.card_fin, edgeFinset_card_pawGraph])
  rw [← (SimpleGraph.areCospectral_iff_spectrumMultiset_eq _ _).mp hcos]
  exact example_3_5_spectrumMultiset_S_paw_2

/-- **Example 3.5 (non-isomorphic cospectral pair)**: `S(paw)_2` and `S(paw)_0^1` are
non-isomorphic adjacency cospectral graphs (`Δ(S(paw)_2) = 6 > 4 = Δ(S(paw)_0^1)`). -/
theorem example_3_5_areNonIsoCospectral :
    AreNonIsoCospectral (subdivisionEdgeBlowup SimpleGraph.pawGraph 2)
      (subdivisionBipartiteBlowup SimpleGraph.pawGraph 1 0) := by
  rw [areNonIsoCospectral_iff]
  refine ⟨⟨fun φ ↦ ?_⟩, prop_3_1_areCospectral SimpleGraph.pawGraph
    (by rw [Fintype.card_fin, edgeFinset_card_pawGraph])⟩
  have hdeg2 : (subdivisionEdgeBlowup SimpleGraph.pawGraph 2).degree (.inl 2) = 6 := by
    rw [degree_subdivisionEdgeBlowup_inl, pawGraph_deg_eq]; decide
  have hle4 : ∀ y, (subdivisionBipartiteBlowup SimpleGraph.pawGraph 1 0).degree y ≤ 4 := by
    rintro (⟨i, v⟩ | ⟨j, e⟩)
    · rw [degree_subdivisionBipartiteBlowup_inl]; have hv := pawGraph_deg_le_three v; omega
    · rw [degree_subdivisionBipartiteBlowup_inr]
  have h6 : 6 ≤ 4 := by
    calc
      6 = (subdivisionEdgeBlowup SimpleGraph.pawGraph 2).degree (.inl 2) := hdeg2.symm
      _ = (subdivisionBipartiteBlowup SimpleGraph.pawGraph 1 0).degree (φ (.inl 2)) :=
            (φ.degree_eq (.inl 2)).symm
      _ ≤ 4 := hle4 (φ (.inl 2))
  omega

end Example35

/-! ### 3. Theorem 3.11, Note (1)–(2), and Sharp Repairs -/

section Theorem311AndNotes

private lemma mul_nat_eq_iff_div_real {k m q : ℕ} (hq : 1 ≤ q) :
    k * q = m ↔ (k : ℝ) = (m : ℝ) / q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  constructor
  · intro h
    have hr := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at hr; field_simp [hq_pos.ne']; linarith
  · intro h
    have hm := congrArg (· * (q : ℝ)) h
    field_simp [hq_pos.ne'] at hm
    exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)

/-- **Theorem 3.11 (Randić energy equality)**: for `1 ≤ k` and arbitrary `n, t : ℕ`,
`ε_R(S(G)_k) = ε_R(S(G)_t^n)`. -/
theorem thm_3_11_randicEnergy_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (n t : ℕ) :
    randicEnergy (subdivisionEdgeBlowup G k) =
      randicEnergy (subdivisionBipartiteBlowup G n t) := by
  rw [cor_3_6_randicEnergy_subdivisionEdgeBlowup G hk,
    thm_3_10_randicEnergy_subdivisionBipartiteBlowup G n t]

/-- **Note (1)** (`p = q`, nonempty `V`): when `1 ≤ |V|` and `|V| = |E(G)|`, `S(G)_k` and
`S(G)_t^n` have the same vertex count if and only if `k = n + t + 1`. -/
theorem note_card_verts_eq_iff_of_card_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hp : 1 ≤ Fintype.card V) (hpq : Fintype.card V = G.edgeFinset.card)
    (k n t : ℕ) :
    Fintype.card (V ⊕ (Fin k × G.edgeSet)) =
        Fintype.card ((Fin (n + 1) × V) ⊕ (Fin (t + 1) × G.edgeSet)) ↔
      k = n + t + 1 := by
  rw [card_verts_subdivisionEdgeBlowup, card_verts_subdivisionBipartiteBlowup, ← hpq]
  have h1 : (n + 1) * Fintype.card V + (t + 1) * Fintype.card V =
      Fintype.card V + (n + t + 1) * Fintype.card V := by ring
  rw [h1, add_right_inj]
  exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hp h, fun h ↦ by rw [h]⟩

/-- **Note (2) (general division-free form)**: `S(G)_k` and `S(G)_t^n` have the same vertex count
if and only if `k * |E(G)| = n * |V| + (t + 1) * |E(G)|`. -/
theorem note_card_verts_eq_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k n t : ℕ) :
    Fintype.card (V ⊕ (Fin k × G.edgeSet)) =
        Fintype.card ((Fin (n + 1) × V) ⊕ (Fin (t + 1) × G.edgeSet)) ↔
      k * G.edgeFinset.card = n * Fintype.card V + (t + 1) * G.edgeFinset.card := by
  rw [card_verts_subdivisionEdgeBlowup, card_verts_subdivisionBipartiteBlowup]
  have h : (n + 1) * Fintype.card V + (t + 1) * G.edgeFinset.card =
      Fintype.card V + (n * Fintype.card V + (t + 1) * G.edgeFinset.card) := by ring
  rw [h, add_right_inj]

/-- **Note (2) (`t = n` specialization)**: when `t = n`, `S(G)_k` and `S(G)_t^n` have equal
vertex count if and only if `k * q = n * (p + q) + q`. -/
theorem note_card_verts_eq_iff_of_t_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k n t : ℕ} (ht : t = n) :
    Fintype.card (V ⊕ (Fin k × G.edgeSet)) =
        Fintype.card ((Fin (n + 1) × V) ⊕ (Fin (t + 1) × G.edgeSet)) ↔
      k * G.edgeFinset.card = n * (Fintype.card V + G.edgeFinset.card) + G.edgeFinset.card := by
  rw [note_card_verts_eq_iff, ht]
  have h : n * Fintype.card V + (n + 1) * G.edgeFinset.card =
      n * (Fintype.card V + G.edgeFinset.card) + G.edgeFinset.card := by ring
  rw [h]

/-- **Note (2) (`t + 1 = n` specialization)**: when `t + 1 = n`, `S(G)_k` and `S(G)_t^n` have
equal vertex count if and only if `k * q = n * (p + q)`. -/
theorem note_card_verts_eq_iff_of_t_add_one_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k n t : ℕ} (ht : t + 1 = n) :
    Fintype.card (V ⊕ (Fin k × G.edgeSet)) =
        Fintype.card ((Fin (n + 1) × V) ⊕ (Fin (t + 1) × G.edgeSet)) ↔
      k * G.edgeFinset.card = n * (Fintype.card V + G.edgeFinset.card) := by
  rw [note_card_verts_eq_iff, ht]
  have h : n * Fintype.card V + n * G.edgeFinset.card =
      n * (Fintype.card V + G.edgeFinset.card) := by ring
  rw [h]

/-- **Note (2) (`ℝ`-division form for `t = n`)**: when `1 ≤ |E(G)|` and `t = n`, equal order is
equivalent to `(k : ℝ) = n * ((p + q) / q) + 1`. -/
theorem note_card_verts_eq_iff_real_of_t_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k n t : ℕ} (hq : 1 ≤ G.edgeFinset.card) (ht : t = n) :
    Fintype.card (V ⊕ (Fin k × G.edgeSet)) =
        Fintype.card ((Fin (n + 1) × V) ⊕ (Fin (t + 1) × G.edgeSet)) ↔
      (k : ℝ) =
        (n : ℝ) * (((Fintype.card V : ℝ) + G.edgeFinset.card) / G.edgeFinset.card) + 1 := by
  rw [note_card_verts_eq_iff_of_t_eq G ht, mul_nat_eq_iff_div_real hq]
  have hq_ne : (G.edgeFinset.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  push_cast; constructor <;> intro h <;> field_simp [hq_ne] at h ⊢ <;> linarith

/-- **Note (2) (`ℝ`-division form for `t + 1 = n`)**: when `1 ≤ |E(G)|` and `t + 1 = n`, equal
order is equivalent to `(k : ℝ) = n * ((p + q) / q)`. -/
theorem note_card_verts_eq_iff_real_of_t_add_one_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k n t : ℕ} (hq : 1 ≤ G.edgeFinset.card) (ht : t + 1 = n) :
    Fintype.card (V ⊕ (Fin k × G.edgeSet)) =
        Fintype.card ((Fin (n + 1) × V) ⊕ (Fin (t + 1) × G.edgeSet)) ↔
      (k : ℝ) = (n : ℝ) * (((Fintype.card V : ℝ) + G.edgeFinset.card) / G.edgeFinset.card) := by
  rw [note_card_verts_eq_iff_of_t_add_one_eq G ht, mul_nat_eq_iff_div_real hq]
  have hq_ne : (G.edgeFinset.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  push_cast; constructor <;> intro h <;> field_simp [hq_ne] at h ⊢ <;> linarith

/-- **Theorem 3.11 (conditional on `1 ≤ k` and non-isomorphism)**: if `1 ≤ k`, `S(G)_k` and
`S(G)_t^n` have equal vertex counts, and they are non-isomorphic, then they are Randić
equienergetic. -/
theorem thm_3_11_areRandicEquienergetic_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k n t : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card (V ⊕ (Fin k × G.edgeSet)) =
      Fintype.card ((Fin (n + 1) × V) ⊕ (Fin (t + 1) × G.edgeSet)))
    (hiso : IsEmpty (subdivisionEdgeBlowup G k ≃g subdivisionBipartiteBlowup G n t)) :
    AreRandicEquienergetic (subdivisionEdgeBlowup G k) (subdivisionBipartiteBlowup G n t) := by
  rw [areRandicEquienergetic_iff]
  exact ⟨hcard, hiso, thm_3_11_randicEnergy_eq G hk n t⟩

/-- **Degree-obstruction non-isomorphism theorem**: if `1 ≤ |E(G)|`, `1 ≤ n`,
`k * q = n * p + (t + 1) * q`, and `v₀` is a maximum-degree vertex of `G` with
`3 ≤ (t + 1) * G.degree v₀`, then `k * G.degree v₀ > max (2 * (n + 1)) ((t + 1) * G.degree v₀)`,
so `S(G)_k` and `S(G)_t^n` cannot be isomorphic. -/
theorem thm_3_11_isEmpty_iso_of_deg_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k n t : ℕ} (hq : 1 ≤ G.edgeFinset.card) (hn : 1 ≤ n)
    (hk : k * G.edgeFinset.card = n * Fintype.card V + (t + 1) * G.edgeFinset.card)
    {v₀ : V} (hv₀ : ∀ v : V, G.degree v ≤ G.degree v₀)
    (hdeg : 3 ≤ (t + 1) * G.degree v₀) :
    IsEmpty (subdivisionEdgeBlowup G k ≃g subdivisionBipartiteBlowup G n t) := by
  classical
  refine ⟨fun φ ↦ ?_⟩
  have hhand : 2 * G.edgeFinset.card ≤ Fintype.card V * G.degree v₀ := by
    calc
      2 * G.edgeFinset.card = ∑ v : V, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _v : V, G.degree v₀ := Finset.sum_le_sum fun v _ ↦ hv₀ v
      _ = Fintype.card V * G.degree v₀ := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hmul : (2 * n + (t + 1) * G.degree v₀) * G.edgeFinset.card ≤
      (k * G.degree v₀) * G.edgeFinset.card := by
    calc
      (2 * n + (t + 1) * G.degree v₀) * G.edgeFinset.card
          = n * (2 * G.edgeFinset.card) + (t + 1) * G.degree v₀ * G.edgeFinset.card := by ring
      _ ≤ n * (Fintype.card V * G.degree v₀) + (t + 1) * G.degree v₀ * G.edgeFinset.card := by
            gcongr
      _ = (n * Fintype.card V + (t + 1) * G.edgeFinset.card) * G.degree v₀ := by ring
      _ = (k * G.edgeFinset.card) * G.degree v₀ := by rw [hk]
      _ = (k * G.degree v₀) * G.edgeFinset.card := by ring
  have hkd : 2 * n + (t + 1) * G.degree v₀ ≤ k * G.degree v₀ :=
    Nat.le_of_mul_le_mul_right hmul hq
  have hdeg_img :
      (subdivisionBipartiteBlowup G n t).degree (φ (.inl v₀)) = k * G.degree v₀ := by
    rw [φ.degree_eq (.inl v₀), degree_subdivisionEdgeBlowup_inl]
  rcases hval : φ (.inl v₀) with ⟨i, v⟩ | ⟨j, e⟩
  · rw [hval, degree_subdivisionBipartiteBlowup_inl] at hdeg_img
    have hv := hv₀ v; nlinarith
  · rw [hval, degree_subdivisionBipartiteBlowup_inr] at hdeg_img; omega

/-- Variant of `thm_3_11_isEmpty_iso_of_deg_bound` assuming only existence of some vertex
`v` with `3 ≤ (t + 1) * G.degree v`. -/
theorem thm_3_11_isEmpty_iso_of_exists_deg_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k n t : ℕ} (hq : 1 ≤ G.edgeFinset.card) (hn : 1 ≤ n)
    (hk : k * G.edgeFinset.card = n * Fintype.card V + (t + 1) * G.edgeFinset.card)
    (hdeg : ∃ v : V, 3 ≤ (t + 1) * G.degree v) :
    IsEmpty (subdivisionEdgeBlowup G k ≃g subdivisionBipartiteBlowup G n t) := by
  rcases hdeg with ⟨v, hv⟩
  obtain ⟨v₀, -, hv₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun w ↦ G.degree w) ⟨v, Finset.mem_univ v⟩
  exact thm_3_11_isEmpty_iso_of_deg_bound G hq hn hk (fun w ↦ hv₀ w (Finset.mem_univ w))
    (hv.trans (Nat.mul_le_mul_left (t + 1) (hv₀ v (Finset.mem_univ v))))

/-- **Theorem 3.11 (sharp repair)**: under `1 ≤ |E(G)|`, `1 ≤ n`,
`k * q = n * p + (t + 1) * q`, and the degree obstruction `3 ≤ (t + 1) * G.degree v₀` at a
maximum-degree vertex `v₀`, `S(G)_k` and `S(G)_t^n` are Randić equienergetic. -/
theorem thm_3_11_areRandicEquienergetic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k n t : ℕ} (hq : 1 ≤ G.edgeFinset.card) (hn : 1 ≤ n)
    (hk : k * G.edgeFinset.card = n * Fintype.card V + (t + 1) * G.edgeFinset.card)
    {v₀ : V} (hv₀ : ∀ v : V, G.degree v ≤ G.degree v₀)
    (hdeg : 3 ≤ (t + 1) * G.degree v₀) :
    AreRandicEquienergetic (subdivisionEdgeBlowup G k) (subdivisionBipartiteBlowup G n t) := by
  have hk1 : 1 ≤ k := Nat.le_of_mul_le_mul_right
    (by nlinarith : 1 * G.edgeFinset.card ≤ k * G.edgeFinset.card) hq
  exact thm_3_11_areRandicEquienergetic_of_isEmpty G hk1
    ((note_card_verts_eq_iff G k n t).mpr hk)
    (thm_3_11_isEmpty_iso_of_deg_bound G hq hn hk hv₀ hdeg)

/-- **Proposition 3.1 (sharp non-isomorphic adjacency cospectral repair)**: if `|V| = |E(G)|` and
`G` has a vertex of degree at least `3`, then `S(G)_2` and `S(G)_0^1` are non-isomorphic adjacency
cospectral graphs. -/
theorem prop_3_1_areNonIsoCospectral {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hpq : Fintype.card V = G.edgeFinset.card)
    (hdeg : ∃ v : V, 3 ≤ G.degree v) :
    AreNonIsoCospectral (subdivisionEdgeBlowup G 2) (subdivisionBipartiteBlowup G 1 0) := by
  rcases hdeg with ⟨v, hv⟩
  have hsum : G.degree v ≤ ∑ w : V, G.degree w :=
    Finset.single_le_sum (f := fun w ↦ G.degree w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  have hq : 1 ≤ G.edgeFinset.card := by
    have hshake := G.sum_degrees_eq_twice_card_edges
    omega
  have hk : 2 * G.edgeFinset.card = 1 * Fintype.card V + (0 + 1) * G.edgeFinset.card := by omega
  rw [areNonIsoCospectral_iff]
  exact ⟨thm_3_11_isEmpty_iso_of_exists_deg_bound G hq (by omega) hk ⟨v, by simpa using hv⟩,
    prop_3_1_areCospectral G hpq⟩

/-- **Proposition 3.1 (sharp non-isomorphic Randić cospectral repair)**: if `|V| = |E(G)|` and
`G` has a vertex of degree at least `3`, then `S(G)_2` and `S(G)_0^1` are non-isomorphic Randić
cospectral graphs. -/
theorem prop_3_1_areNonIsoRandicCospectral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpq : Fintype.card V = G.edgeFinset.card)
    (hdeg : ∃ v : V, 3 ≤ G.degree v) :
    AreNonIsoRandicCospectral (subdivisionEdgeBlowup G 2) (subdivisionBipartiteBlowup G 1 0) := by
  rcases hdeg with ⟨v, hv⟩
  have hsum : G.degree v ≤ ∑ w : V, G.degree w :=
    Finset.single_le_sum (f := fun w ↦ G.degree w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  have hq : 1 ≤ G.edgeFinset.card := by
    have hshake := G.sum_degrees_eq_twice_card_edges
    omega
  have hk : 2 * G.edgeFinset.card = 1 * Fintype.card V + (0 + 1) * G.edgeFinset.card := by omega
  rw [areNonIsoRandicCospectral_iff]
  exact ⟨thm_3_11_isEmpty_iso_of_exists_deg_bound G hq (by omega) hk ⟨v, by simpa using hv⟩,
    prop_3_1_areRandicCospectral G hpq⟩

end Theorem311AndNotes

/-! ### 4. Proposition 3.2: Randić Cospectral Pairs -/

section Proposition32

/-- **Proposition 3.2**: if `1 ≤ |E(G)|` and `k * |E(G)| = n * |V| + (t + 1) * |E(G)|`, then
`S(G)_k` and `S(G)_t^n` are Randić cospectral. -/
theorem prop_3_2_areRandicCospectral {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k n t : ℕ} (hq : 1 ≤ G.edgeFinset.card)
    (hk : k * G.edgeFinset.card = n * Fintype.card V + (t + 1) * G.edgeFinset.card) :
    AreRandicCospectral (subdivisionEdgeBlowup G k) (subdivisionBipartiteBlowup G n t) := by
  have hk1 : 1 ≤ k := Nat.le_of_mul_le_mul_right
    (by nlinarith : 1 * G.edgeFinset.card ≤ k * G.edgeFinset.card) hq
  rw [areRandicCospectral_iff_randicSpectrumMultiset_eq,
    thm_3_5_randicSpectrumMultiset_subdivisionEdgeBlowup G hk1,
    thm_3_10_randicSpectrumMultiset_subdivisionBipartiteBlowup G n t]
  have hcard : Fintype.card V + k * G.edgeFinset.card =
      (n + 1) * Fintype.card V + (t + 1) * G.edgeFinset.card := by
    calc
      Fintype.card V + k * G.edgeFinset.card
          = Fintype.card V + (n * Fintype.card V + (t + 1) * G.edgeFinset.card) := by rw [hk]
      _ = (n + 1) * Fintype.card V + (t + 1) * G.edgeFinset.card := by ring
  rw [hcard]

/-- **Proposition 3.2 (`ℝ`-division corollary)**: if `1 ≤ |E(G)|` and
`(k : ℝ) = n * (p / q) + t + 1`, then `S(G)_k` and `S(G)_t^n` are Randić cospectral. -/
theorem prop_3_2_areRandicCospectral_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k n t : ℕ} (hq : 1 ≤ G.edgeFinset.card)
    (hk : (k : ℝ) = (n : ℝ) * ((Fintype.card V : ℝ) / G.edgeFinset.card) + t + 1) :
    AreRandicCospectral (subdivisionEdgeBlowup G k) (subdivisionBipartiteBlowup G n t) := by
  have hq_ne : (G.edgeFinset.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  refine prop_3_2_areRandicCospectral G hq ((mul_nat_eq_iff_div_real hq).mpr ?_)
  push_cast; field_simp [hq_ne] at hk ⊢; linarith

/-- **Proposition 3.2 (non-isomorphic Randić cospectral pair)**: combining
`prop_3_2_areRandicCospectral` with the degree obstruction from
`thm_3_11_isEmpty_iso_of_deg_bound`. -/
theorem prop_3_2_areNonIsoRandicCospectral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k n t : ℕ} (hq : 1 ≤ G.edgeFinset.card)
    (hn : 1 ≤ n)
    (hk : k * G.edgeFinset.card = n * Fintype.card V + (t + 1) * G.edgeFinset.card)
    {v₀ : V} (hv₀ : ∀ v : V, G.degree v ≤ G.degree v₀)
    (hdeg : 3 ≤ (t + 1) * G.degree v₀) :
    AreNonIsoRandicCospectral (subdivisionEdgeBlowup G k) (subdivisionBipartiteBlowup G n t) := by
  rw [areNonIsoRandicCospectral_iff]
  exact ⟨thm_3_11_isEmpty_iso_of_deg_bound G hq hn hk hv₀ hdeg,
    prop_3_2_areRandicCospectral G hq hk⟩

end Proposition32

/-! ### 5. Example 3.6 (`P_3`) and Randić Integrality of `S(K_2)_t^n` -/

section Example36AndNote

private lemma inv_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    (1 / Real.sqrt x) * (1 / Real.sqrt x) = 1 / x := by
  rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hx]

private lemma polynomial_C_half :
    Polynomial.C (1 / 2 : ℝ) = (1 / 2 : ℝ[X]) := by
  rw [Polynomial.C_div, map_one, map_ofNat]

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩,
    fun ⟨h0, h1, h2⟩ ↦ Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_two.mpr ⟨h1, h2⟩⟩⟩

private def path3EdgeEquiv : (SimpleGraph.pathGraph 3).edgeSet ≃ Fin 2 where
  toFun e := if (e : Sym2 (Fin 3)) = s(0, 1) then 0 else 1
  invFun i :=
    if i = 0 then ⟨s(0, 1), by rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; decide⟩
    else ⟨s(1, 2), by rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; decide⟩
  left_inv := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      refine Subtype.ext ?_
      dsimp only
      rw [apply_ite Subtype.val]
      dsimp only
      have hdec : ∀ u v : Fin 3, (SimpleGraph.pathGraph 3).Adj u v →
          (if (if s(u, v) = s(0, 1) then (0 : Fin 2) else 1) = 0 then s((0 : Fin 3), 1)
            else s(1, 2)) = s(u, v) := by
        decide
      exact hdec a b ((SimpleGraph.mem_edgeSet _).mp he)
  right_inv i := by fin_cases i <;> rfl

private lemma path3EdgeEquiv_symm_zero :
    ((path3EdgeEquiv.symm 0 : (SimpleGraph.pathGraph 3).edgeSet) : Sym2 (Fin 3)) = s(0, 1) := rfl

private lemma path3EdgeEquiv_symm_one :
    ((path3EdgeEquiv.symm 1 : (SimpleGraph.pathGraph 3).edgeSet) : Sym2 (Fin 3)) = s(1, 2) := rfl

private lemma pathGraph_three_deg_eq (v : Fin 3) :
    (SimpleGraph.pathGraph 3).degree v = ![1, 2, 1] v := by fin_cases v <;> decide

private noncomputable def path3BlockVal : Fin 3 → Fin 2 → ℝ
  | 0, 0 => 1 / Real.sqrt 2
  | 1, 0 => 1 / Real.sqrt 4
  | 1, 1 => 1 / Real.sqrt 4
  | 2, 1 => 1 / Real.sqrt 2
  | _, _ => 0

private lemma path3_block_apply (v : Fin 3) (j : Fin 2) :
    subdivisionRandicBlock (SimpleGraph.pathGraph 3) v (path3EdgeEquiv.symm j) =
      path3BlockVal v j := by
  have h00 : (0 : Fin 3) ∈ s((0 : Fin 3), 1) := by decide
  have h01 : (0 : Fin 3) ∉ s((1 : Fin 3), 2) := by decide
  have h10 : (1 : Fin 3) ∈ s((0 : Fin 3), 1) := by decide
  have h11 : (1 : Fin 3) ∈ s((1 : Fin 3), 2) := by decide
  have h20 : (2 : Fin 3) ∉ s((0 : Fin 3), 1) := by decide
  have h21 : (2 : Fin 3) ∈ s((1 : Fin 3), 2) := by decide
  revert v j
  refine forall_fin_three.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [subdivisionRandicBlock_apply, path3EdgeEquiv_symm_zero, pathGraph_three_deg_eq,
      h00, ite_true, path3BlockVal]; norm_num
  · simp only [subdivisionRandicBlock_apply, path3EdgeEquiv_symm_one, h01, ite_false,
      path3BlockVal]
  · simp only [subdivisionRandicBlock_apply, path3EdgeEquiv_symm_zero, pathGraph_three_deg_eq,
      h10, ite_true, path3BlockVal]; norm_num
  · simp only [subdivisionRandicBlock_apply, path3EdgeEquiv_symm_one, pathGraph_three_deg_eq,
      h11, ite_true, path3BlockVal]; norm_num
  · simp only [subdivisionRandicBlock_apply, path3EdgeEquiv_symm_zero, h20, ite_false,
      path3BlockVal]
  · simp only [subdivisionRandicBlock_apply, path3EdgeEquiv_symm_one, pathGraph_three_deg_eq,
      h21, ite_true, path3BlockVal]; norm_num

private lemma pathGraph_three_block_gram :
    Matrix.reindex path3EdgeEquiv path3EdgeEquiv
        ((subdivisionRandicBlock (SimpleGraph.pathGraph 3))ᵀ *
          subdivisionRandicBlock (SimpleGraph.pathGraph 3)) =
      Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]] := by
  apply Matrix.ext
  intro i j
  revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, path3_block_apply, path3BlockVal, Matrix.of_apply,
      Matrix.cons_val_zero, mul_zero, add_zero]
    rw [inv_sqrt_mul_self (by norm_num), inv_sqrt_mul_self (by norm_num)]; norm_num
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, path3_block_apply, path3BlockVal, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, zero_add, add_zero]
    rw [inv_sqrt_mul_self (by norm_num)]
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, path3_block_apply, path3BlockVal, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, zero_add, add_zero]
    rw [inv_sqrt_mul_self (by norm_num)]
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, path3_block_apply, path3BlockVal, Matrix.of_apply,
      Matrix.cons_val_one, zero_mul, zero_add]
    rw [inv_sqrt_mul_self (by norm_num), inv_sqrt_mul_self (by norm_num)]; norm_num

/-- **Example 3.6 (Randić characteristic polynomial of `S(P_3)`)**:
`χ(R(S(P_3)); X) = X * (X^2 - 1) * (X^2 - 1 / 2)`. -/
theorem charpoly_randicMatrix_subdivisionGraph_pathGraph_three :
    (randicMatrix (SimpleGraph.pathGraph 3).subdivisionGraph).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 1 / 2) := by
  let B := subdivisionRandicBlock (SimpleGraph.pathGraph 3)
  have hre : (randicMatrix (SimpleGraph.pathGraph 3).subdivisionGraph).charpoly =
      (Matrix.bipartiteBlock Bᵀ).charpoly := by
    rw [randicMatrix_subdivisionGraph, ← Matrix.reindex_sumComm_bipartiteBlock B,
      Matrix.charpoly_reindex]
  have hschur := Matrix.X_pow_mul_charpoly_bipartiteBlock Bᵀ
  rw [Matrix.transpose_transpose] at hschur
  have hBTB : (Bᵀ * B).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (1 / 2)) := by
    rw [← Matrix.charpoly_reindex path3EdgeEquiv, pathGraph_three_block_gram, Matrix.charpoly,
      Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hfac :
        (Polynomial.X - Polynomial.C (3 / 4 : ℝ)) * (Polynomial.X - Polynomial.C (3 / 4 : ℝ)) -
            -(Polynomial.C (1 / 4 : ℝ)) * -(Polynomial.C (1 / 4 : ℝ)) =
          (Polynomial.X - (Polynomial.C (3 / 4 : ℝ) + Polynomial.C (1 / 4 : ℝ))) *
            (Polynomial.X - (Polynomial.C (3 / 4 : ℝ) - Polynomial.C (1 / 4 : ℝ))) := by ring
    rw [hfac, ← map_add, ← map_sub]; norm_num
  have hcomp : ((Bᵀ * B).charpoly).comp (Polynomial.X ^ 2) =
      (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 1 / 2) := by
    rw [hBTB]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [map_one, polynomial_C_half]
  have hcardE : Fintype.card (SimpleGraph.pathGraph 3).edgeSet = 2 :=
    Fintype.card_congr path3EdgeEquiv |>.trans (Fintype.card_fin 2)
  rw [hre]
  refine mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℝ))) ?_
  calc
    Polynomial.X ^ 2 * (Matrix.bipartiteBlock Bᵀ).charpoly
        = Polynomial.X ^ Fintype.card (SimpleGraph.pathGraph 3).edgeSet *
            (Matrix.bipartiteBlock Bᵀ).charpoly := by rw [hcardE]
    _ = ((Bᵀ * B).charpoly.comp (Polynomial.X ^ 2)) * Polynomial.X ^ Fintype.card (Fin 3) :=
          hschur
    _ = Polynomial.X ^ 2 *
          (Polynomial.X * (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 1 / 2)) := by
          rw [hcomp, Fintype.card_fin]; ring

/-- **Example 3.6 (Randić spectrum of `S(P_3)`)**:
`RS(S(P_3)) = {-1, -(1 / √2), 0, 1 / √2, 1}`. -/
theorem example_3_6_randicSpectrumMultiset_S_P3 :
    randicSpectrumMultiset (SimpleGraph.pathGraph 3).subdivisionGraph =
      ({(-1 : ℝ), -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 1} : Multiset ℝ) := by
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hfac :
      Polynomial.X * (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 1 / 2) =
        (({(-1 : ℝ), -(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2, 1} : Multiset ℝ).map
          fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, map_zero, sub_zero, map_one, map_neg]
    rw [← polynomial_C_half, ← hsq, map_pow]; ring
  rw [randicSpectrumMultiset_def, charpoly_randicMatrix_subdivisionGraph_pathGraph_three, hfac,
    Polynomial.roots_multiset_prod_X_sub_C]

private lemma rank_vertexEdgeIncMatrix_pathGraph_three :
    ((SimpleGraph.pathGraph 3).vertexEdgeIncMatrix ℝ).rank = 2 := by
  have hconn : (SimpleGraph.pathGraph 3).Connected := by
    have h0 : ∀ v : Fin 3, (SimpleGraph.pathGraph 3).Reachable 0 v := by
      intro v; fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.pathGraph_adj]; decide)
      · exact (SimpleGraph.Adj.reachable (by rw [SimpleGraph.pathGraph_adj]; decide :
          (SimpleGraph.pathGraph 3).Adj 0 1)).trans
          (SimpleGraph.Adj.reachable (by rw [SimpleGraph.pathGraph_adj]; decide))
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  have hbip : (SimpleGraph.pathGraph 3).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v : Fin 3 ↦ if v = 1 then (1 : Fin 2) else 0) (by
      intro u v huv; rw [SimpleGraph.pathGraph_adj] at huv
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide)⟩
  rw [hconn.rank_vertexEdgeIncMatrix_real_of_isBipartite hbip, Fintype.card_fin]

private lemma card_edgeFinset_pathGraph_three :
    (SimpleGraph.pathGraph 3).edgeFinset.card = 2 := by decide

private lemma randicSpectrumMultiset_S_P3_filter_ne_zero :
    (randicSpectrumMultiset (SimpleGraph.pathGraph 3).subdivisionGraph).filter (· ≠ 0) =
      ({(-1 : ℝ), -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 1} : Multiset ℝ) := by
  rw [example_3_6_randicSpectrumMultiset_S_P3]
  have hsqrt : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton, ne_eq,
    neg_ne_zero, one_ne_zero, not_false_eq_true, not_true_eq_false, hsqrt, ite_true, ite_false,
    Multiset.empty_eq_zero, zero_add, Multiset.singleton_add]

/-- **Example 3.6 (Randić spectrum of `S(P_3)_2^2`)**:
`RS(S(P_3)_2^2) = 0^{11} + {-1, -(1 / √2), 1 / √2, 1}`. -/
theorem example_3_6_randicSpectrumMultiset_S_P3_2_2 :
    randicSpectrumMultiset (subdivisionBipartiteBlowup (SimpleGraph.pathGraph 3) 2 2) =
      Multiset.replicate 11 0 +
        ({(-1 : ℝ), -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 1} : Multiset ℝ) := by
  rw [thm_3_10_randicSpectrumMultiset_subdivisionBipartiteBlowup, Fintype.card_fin,
    card_edgeFinset_pathGraph_three, rank_vertexEdgeIncMatrix_pathGraph_three,
    randicSpectrumMultiset_S_P3_filter_ne_zero]

/-- **Example 3.6 (Randić spectrum of `S(P_3)_6`)**:
`RS(S(P_3)_6) = 0^{11} + {-1, -(1 / √2), 1 / √2, 1}`. -/
theorem example_3_6_randicSpectrumMultiset_S_P3_6 :
    randicSpectrumMultiset (subdivisionEdgeBlowup (SimpleGraph.pathGraph 3) 6) =
      Multiset.replicate 11 0 +
        ({(-1 : ℝ), -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 1} : Multiset ℝ) := by
  rw [thm_3_5_randicSpectrumMultiset_subdivisionEdgeBlowup (SimpleGraph.pathGraph 3)
      (by norm_num : 1 ≤ 6), Fintype.card_fin, card_edgeFinset_pathGraph_three,
    rank_vertexEdgeIncMatrix_pathGraph_three, randicSpectrumMultiset_S_P3_filter_ne_zero]

/-- **Example 3.6**: `S(P_3)_6` and `S(P_3)_2^2` are non-isomorphic Randić cospectral graphs. -/
theorem example_3_6_areNonIsoRandicCospectral_P3 :
    AreNonIsoRandicCospectral (subdivisionEdgeBlowup (SimpleGraph.pathGraph 3) 6)
      (subdivisionBipartiteBlowup (SimpleGraph.pathGraph 3) 2 2) :=
  prop_3_2_areNonIsoRandicCospectral (SimpleGraph.pathGraph 3)
    (by rw [card_edgeFinset_pathGraph_three]; norm_num) (by norm_num : 1 ≤ 2)
    (by rw [card_edgeFinset_pathGraph_three, Fintype.card_fin])
    (v₀ := 1) (fun v ↦ by fin_cases v <;> decide)
    (by rw [pathGraph_three_deg_eq]; decide)

private def k2EdgeEquiv : (SimpleGraph.completeGraph (Fin 2)).edgeSet ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨s(0, 1), by rw [SimpleGraph.mem_edgeSet]; decide⟩
  left_inv := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      fin_cases a <;> fin_cases b <;>
        first | exact absurd he (by decide) | exact Subtype.ext (by dsimp only; decide)
  right_inv i := (Fin.eq_zero i).symm

private lemma completeGraph_two_deg_eq (v : Fin 2) :
    (SimpleGraph.completeGraph (Fin 2)).degree v = 1 := by fin_cases v <;> decide

/-- Randić characteristic polynomial of `S(K_2)`: `X * (X^2 - 1)`. -/
theorem charpoly_randicMatrix_subdivisionGraph_completeGraph_fin_two :
    (randicMatrix (SimpleGraph.completeGraph (Fin 2)).subdivisionGraph).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - 1) := by
  let B := subdivisionRandicBlock (SimpleGraph.completeGraph (Fin 2))
  have hre :
      (randicMatrix (SimpleGraph.completeGraph (Fin 2)).subdivisionGraph).charpoly =
        (Matrix.bipartiteBlock Bᵀ).charpoly := by
    rw [randicMatrix_subdivisionGraph, ← Matrix.reindex_sumComm_bipartiteBlock B,
      Matrix.charpoly_reindex]
  have hschur := Matrix.X_pow_mul_charpoly_bipartiteBlock Bᵀ
  rw [Matrix.transpose_transpose] at hschur
  have hBTB_mat :
      Matrix.reindex k2EdgeEquiv k2EdgeEquiv (Bᵀ * B) = Matrix.of ![![(1 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j; dsimp only [B]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, subdivisionRandicBlock_apply, k2EdgeEquiv,
      Equiv.coe_fn_symm_mk, completeGraph_two_deg_eq, Matrix.of_apply]
    have h0 : (0 : Fin 2) ∈ s((0 : Fin 2), 1) := by decide
    have h1 : (1 : Fin 2) ∈ s((0 : Fin 2), 1) := by decide
    simp only [h0, h1, ite_true, Nat.cast_one, mul_one]
    rw [inv_sqrt_mul_self (by norm_num)]; norm_num
  have hBTB : (Bᵀ * B).charpoly = Polynomial.X - Polynomial.C 1 := by
    rw [← Matrix.charpoly_reindex k2EdgeEquiv, hBTB_mat, Matrix.charpoly, Matrix.det_fin_one,
      Matrix.charmatrix_apply_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero]
  have hcomp : ((Bᵀ * B).charpoly).comp (Polynomial.X ^ 2) = Polynomial.X ^ 2 - 1 := by
    rw [hBTB]; simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]; rw [map_one]
  have hcardE : Fintype.card (SimpleGraph.completeGraph (Fin 2)).edgeSet = 1 :=
    Fintype.card_congr k2EdgeEquiv |>.trans (Fintype.card_fin 1)
  rw [hre]
  refine mul_left_cancel₀ (pow_ne_zero 1 (Polynomial.X_ne_zero (R := ℝ))) ?_
  calc
    Polynomial.X ^ 1 * (Matrix.bipartiteBlock Bᵀ).charpoly
        = Polynomial.X ^ Fintype.card (SimpleGraph.completeGraph (Fin 2)).edgeSet *
            (Matrix.bipartiteBlock Bᵀ).charpoly := by rw [hcardE]
    _ = ((Bᵀ * B).charpoly.comp (Polynomial.X ^ 2)) * Polynomial.X ^ Fintype.card (Fin 2) :=
          hschur
    _ = Polynomial.X ^ 1 * (Polynomial.X * (Polynomial.X ^ 2 - 1)) := by
          rw [hcomp, Fintype.card_fin]; ring

/-- Randić spectrum multiset of `S(K_2)`: `{-1, 0, 1}`. -/
theorem randicSpectrumMultiset_subdivisionGraph_completeGraph_fin_two :
    randicSpectrumMultiset (SimpleGraph.completeGraph (Fin 2)).subdivisionGraph =
      ({(-1 : ℝ), 0, 1} : Multiset ℝ) := by
  have hfac :
      Polynomial.X * (Polynomial.X ^ 2 - 1) =
        (({(-1 : ℝ), 0, 1} : Multiset ℝ).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, map_zero, sub_zero, map_one, map_neg]; ring
  rw [randicSpectrumMultiset_def, charpoly_randicMatrix_subdivisionGraph_completeGraph_fin_two,
    hfac, Polynomial.roots_multiset_prod_X_sub_C]

/-- **Note (`S(K_2)_t^n` Randić integrality)**: for all `n, t : ℕ` (in particular for `t = n` or
`t + 1 = n`), `subdivisionBipartiteBlowup (completeGraph (Fin 2)) n t` is Randić integral. -/
theorem note_isRandicIntegral_S_K2 (n t : ℕ) :
    IsRandicIntegral (subdivisionBipartiteBlowup (SimpleGraph.completeGraph (Fin 2)) n t) := by
  rw [isRandicIntegral_iff, thm_3_10_randicSpectrumMultiset_subdivisionBipartiteBlowup,
    randicSpectrumMultiset_subdivisionGraph_completeGraph_fin_two]
  intro r hr
  rw [Multiset.mem_add] at hr
  rcases hr with hr0 | hrnz
  · exact ⟨0, by simp only [Multiset.eq_of_mem_replicate hr0, Int.cast_zero]⟩
  · have hmem := (Multiset.mem_filter.mp hrnz).1
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩

end Example36AndNote

end Papers.arxiv_2105_06819
