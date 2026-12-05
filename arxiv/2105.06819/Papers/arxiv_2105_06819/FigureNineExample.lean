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

public import Papers.arxiv_2105_06819.ReciprocalProperties

import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Exact Figure 9 Graph of Example 5.5

Formalizes the exact 10-vertex, 13-edge graph `H` depicted in Figure 9 (`pict40.jpg`) of
Example 5.5 in T K Jahfar and A V Chithra, *"Construction of equienergetic and Randić
equienergetic graphs"* (`arXiv:2105.06819v1`), proving under standard Lean axioms:

- `fig9Graph`: the 10-vertex graph `H` of Figure 9, with `connected_fig9Graph` and
  `not_isBipartite_fig9Graph`;
- `charpoly_adjMatrix_fig9Graph`: its exact characteristic polynomial
  `(X^2 - X - 1) * (X^2 + X - 1)^2 * (X^4 - X^3 - 8 X^2 - X + 1)`, computed via an explicit
  change of basis into two `2 × 2` antisymmetric blocks and a `6 × 6` symmetric block reduced by
  a Schur complement to a `4 × 4` determinant;
- `hasPropR_fig9Graph` and `not_hasPropSR_fig9Graph`: `H` satisfies `(R)` but not `(SR)`;
- `example_5_5_fig9Graph`: `HasPropR fig9Graph ∧ ¬ HasPropR (shadowTwistTwo 3 fig9Graph)`.

## Source correspondence

Corresponds to `subdivision_final.tex` (`arXiv:2105.06819v1`),
Section 5, Example 5.5 (L2252–L2269, Figure 9 / `pict40.jpg`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2105_06819

/-- The 10-vertex, 13-edge graph `H` of Figure 9 in Example 5.5, consisting of a central vertex `1`
attached to a pendant vertex `0`, a 4-vertex path `2 - 3 - 4 - 5` forming a fan, and a triangle
`1 - 6 - 8` with pendant leaves `7` at `6` and `9` at `8`. -/
def fig9Graph : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet
    (({s(0, 1), s(1, 2), s(1, 3), s(1, 4), s(1, 5), s(2, 3), s(3, 4), s(4, 5),
      s(1, 6), s(1, 8), s(6, 8), s(6, 7), s(8, 9)} : Finset (Sym2 (Fin 10))) :
        Set (Sym2 (Fin 10)))

/-- Definitional expansion of `fig9Graph`. -/
theorem fig9Graph_def :
    fig9Graph = SimpleGraph.fromEdgeSet
      (({s(0, 1), s(1, 2), s(1, 3), s(1, 4), s(1, 5), s(2, 3), s(3, 4), s(4, 5),
        s(1, 6), s(1, 8), s(6, 8), s(6, 7), s(8, 9)} : Finset (Sym2 (Fin 10))) :
          Set (Sym2 (Fin 10))) := by
  rfl

/-- Adjacency characterization of `fig9Graph`. -/
@[simp, grind =]
theorem fig9Graph_adj (u v : Fin 10) :
    fig9Graph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(1, 4), s(1, 5), s(2, 3), s(3, 4), s(4, 5),
        s(1, 6), s(1, 8), s(6, 8), s(6, 7), s(8, 9)} : Finset (Sym2 (Fin 10))) ∧ u ≠ v := by
  simp [fig9Graph_def, SimpleGraph.fromEdgeSet_adj]

/-- Decidable adjacency instance for `fig9Graph`. -/
instance instDecidableRelFig9GraphAdj : DecidableRel fig9Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig9Graph_adj u v).symm

/-- `fig9Graph` is connected. -/
theorem connected_fig9Graph : fig9Graph.Connected := by
  have hadj1 : ∀ v : Fin 10, fig9Graph.Reachable 1 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : fig9Graph.Adj 1 6)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : fig9Graph.Adj 1 8)).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ (hadj1 u).symm.trans (hadj1 v), ⟨1⟩⟩

/-- `fig9Graph` is not bipartite (witnessed by the triangle `1 - 2 - 3`). -/
theorem not_isBipartite_fig9Graph : ¬ fig9Graph.IsBipartite := by
  rintro ⟨c⟩
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h23 : c 2 ≠ c 3 := c.valid (by decide)
  have h13 : c 1 ≠ c 3 := c.valid (by decide)
  omega

section Charpoly

private abbrev Fig9BlockIdx := (Fin 2 ⊕ Fin 2) ⊕ (Fin 4 ⊕ Fin 2)

private def fig9BlockEquiv : Fig9BlockIdx ≃ Fin 10 where
  toFun
    | .inl (.inl i) => ⟨i.val, by omega⟩
    | .inl (.inr i) => ⟨i.val + 2, by omega⟩
    | .inr (.inl i) => ⟨i.val + 4, by omega⟩
    | .inr (.inr i) => ⟨i.val + 8, by omega⟩
  invFun k :=
    if h2 : k.val < 2 then .inl (.inl ⟨k.val, h2⟩)
    else if h4 : k.val < 4 then .inl (.inr ⟨k.val - 2, by omega⟩)
    else if h8 : k.val < 8 then .inr (.inl ⟨k.val - 4, by omega⟩)
    else .inr (.inr ⟨k.val - 8, by omega⟩)
  left_inv := by
    rintro ((i | i) | (i | i)) <;> fin_cases i <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

private def fig9AntiInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![0, 1], ![1, -1]]

private def fig9SymCInt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of
    ![![0, 2, 2, 2],
      ![1, 0, 1, 0],
      ![1, 1, 1, 0],
      ![1, 0, 0, 1]]

private def fig9SymUInt : Matrix (Fin 4) (Fin 2) ℤ :=
  Matrix.of
    ![![1, 0],
      ![0, 0],
      ![0, 0],
      ![0, 1]]

private def fig9BlockInt : Matrix Fig9BlockIdx Fig9BlockIdx ℤ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks fig9AntiInt 0 0 fig9AntiInt) 0 0
    (Matrix.fromBlocks fig9SymCInt fig9SymUInt fig9SymUIntᵀ 0)

private def fig9BInt : Matrix (Fin 10) (Fin 10) ℤ :=
  fig9BlockInt.reindex fig9BlockEquiv fig9BlockEquiv

private def fig9PInt : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of
    ![![ 0,  0,  0,  0, 0, 0, 0, 0, 1, 0],
      ![ 0,  0,  0,  0, 1, 0, 0, 0, 0, 0],
      ![ 1,  0,  0,  0, 0, 1, 0, 0, 0, 0],
      ![ 0,  1,  0,  0, 0, 0, 1, 0, 0, 0],
      ![ 0, -1,  0,  0, 0, 0, 1, 0, 0, 0],
      ![-1,  0,  0,  0, 0, 1, 0, 0, 0, 0],
      ![ 0,  0,  0,  1, 0, 0, 0, 1, 0, 0],
      ![ 0,  0,  1,  0, 0, 0, 0, 0, 0, 1],
      ![ 0,  0,  0, -1, 0, 0, 0, 1, 0, 0],
      ![ 0,  0, -1,  0, 0, 0, 0, 0, 0, 1]]

private def fig9Q2Int : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of
    ![![0, 0, 1, 0,  0, -1, 0, 0,  0,  0],
      ![0, 0, 0, 1, -1,  0, 0, 0,  0,  0],
      ![0, 0, 0, 0,  0,  0, 0, 1,  0, -1],
      ![0, 0, 0, 0,  0,  0, 1, 0, -1,  0],
      ![0, 2, 0, 0,  0,  0, 0, 0,  0,  0],
      ![0, 0, 1, 0,  0,  1, 0, 0,  0,  0],
      ![0, 0, 0, 1,  1,  0, 0, 0,  0,  0],
      ![0, 0, 0, 0,  0,  0, 1, 0,  1,  0],
      ![2, 0, 0, 0,  0,  0, 0, 0,  0,  0],
      ![0, 0, 0, 0,  0,  0, 0, 1,  0,  1]]

private lemma fig9PInt_mul_fig9Q2Int :
    fig9PInt * fig9Q2Int = (2 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
  decide

private lemma fig9Q2Int_mul_adj_mul_fig9PInt :
    fig9Q2Int * fig9Graph.adjMatrix ℤ * fig9PInt = (2 : ℤ) • fig9BInt := by
  decide

private lemma charpoly_fromBlocks_zero_bottomRight {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {R : Type*} [CommRing R]
    (C : Matrix m m R) (U : Matrix m k R) (V : Matrix k m R) :
    Polynomial.X ^ Fintype.card m * (Matrix.fromBlocks C U V (0 : Matrix k k R)).charpoly =
      Polynomial.X ^ Fintype.card k *
        ((Polynomial.X ^ 2 : R[X]) • (1 : Matrix m m R[X]) -
          (Polynomial.X : R[X]) • C.map Polynomial.C -
          U.map Polynomial.C * V.map Polynomial.C).det := by
  let C' : Matrix m m R[X] := C.map Polynomial.C
  let U' : Matrix m k R[X] := U.map Polynomial.C
  let V' : Matrix k m R[X] := V.map Polynomial.C
  let L : Matrix (m ⊕ k) (m ⊕ k) R[X] := Matrix.fromBlocks ((Polynomial.X : R[X]) • 1) U' 0 1
  let M : Matrix (m ⊕ k) (m ⊕ k) R[X] :=
    Matrix.fromBlocks ((Polynomial.X : R[X]) • 1 - C') (-U') (-V') ((Polynomial.X : R[X]) • 1)
  have hM : (Matrix.fromBlocks C U V (0 : Matrix k k R)).charmatrix = M := by
    rw [Matrix.charmatrix_fromBlocks, Matrix.charmatrix_zero, Matrix.charmatrix,
      Matrix.scalar_apply, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      ← Matrix.smul_one_eq_diagonal]
    rfl
  have hXdet_m :
      ((Polynomial.X : R[X]) • (1 : Matrix m m R[X])).det = Polynomial.X ^ Fintype.card m := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  have hXdet_k :
      ((Polynomial.X : R[X]) • (1 : Matrix k k R[X])).det = Polynomial.X ^ Fintype.card k := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  have hLdet : L.det = Polynomial.X ^ Fintype.card m := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, hXdet_m]
  have hLM : L * M =
      Matrix.fromBlocks
        ((Polynomial.X ^ 2 : R[X]) • 1 - (Polynomial.X : R[X]) • C' - U' * V')
        0 (-V') ((Polynomial.X : R[X]) • 1) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, ← sq, Matrix.mul_neg, ← sub_eq_add_neg]
    · rw [Matrix.mul_neg, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        neg_add_cancel]
    · simp
    · simp
  have hdet := congrArg Matrix.det hLM
  rw [Matrix.det_mul, hLdet, ← hM, ← Matrix.charpoly,
    Matrix.det_fromBlocks_zero₁₂, hXdet_k, mul_comm _ (Polynomial.X ^ Fintype.card k)] at hdet
  exact hdet

private lemma charpoly_fig9Anti :
    (fig9AntiInt.map (Int.castRingHom ℝ)).charpoly = Polynomial.X ^ 2 + Polynomial.X - 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.map_apply, fig9AntiInt,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_zero, map_one, map_neg]
  norm_num
  ring

private lemma charpoly_fig9Sym :
    ((Matrix.fromBlocks fig9SymCInt fig9SymUInt fig9SymUIntᵀ (0 : Matrix (Fin 2) (Fin 2) ℤ)).map
        (Int.castRingHom ℝ)).charpoly =
      (Polynomial.X ^ 2 - Polynomial.X - 1) *
        (Polynomial.X ^ 4 - Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 - Polynomial.X + 1) := by
  rw [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
  have h := charpoly_fromBlocks_zero_bottomRight
    (fig9SymCInt.map (Int.castRingHom ℝ))
    (fig9SymUInt.map (Int.castRingHom ℝ))
    (fig9SymUIntᵀ.map (Int.castRingHom ℝ))
  simp only [Fintype.card_fin] at h
  let D : Matrix (Fin 4) (Fin 4) ℝ[X] :=
    (Polynomial.X ^ 2 : ℝ[X]) • 1 -
      (Polynomial.X : ℝ[X]) • (fig9SymCInt.map (Int.castRingHom ℝ)).map Polynomial.C -
      (fig9SymUInt.map (Int.castRingHom ℝ)).map Polynomial.C *
        (fig9SymUIntᵀ.map (Int.castRingHom ℝ)).map Polynomial.C
  have hD : D.det =
      Polynomial.X ^ 2 *
        ((Polynomial.X ^ 2 - Polynomial.X - 1) *
          (Polynomial.X ^ 4 - Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 - Polynomial.X + 1)) := by
    rw [Matrix.det_fin_four]
    have hentry (i j : Fin 4) :
        D i j = (if i = j then Polynomial.X ^ 2 else 0) -
          Polynomial.X * Polynomial.C ((fig9SymCInt i j : ℤ) : ℝ) -
          ∑ k : Fin 2,
            Polynomial.C ((fig9SymUInt i k : ℤ) : ℝ) *
              Polynomial.C ((fig9SymUInt j k : ℤ) : ℝ) := by
      simp [D, Matrix.mul_apply, Matrix.one_apply, apply_ite]
    simp only [hentry, Fin.sum_univ_two, fig9SymCInt, fig9SymUInt, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [map_ofNat]
    ring
  change Polynomial.X ^ 4 * _ = Polynomial.X ^ 2 * D.det at h
  rw [hD, ← mul_assoc, show (Polynomial.X : ℝ[X]) ^ 2 * Polynomial.X ^ 2 = Polynomial.X ^ 4 by
    ring] at h
  exact mul_left_cancel₀ (pow_ne_zero 4 Polynomial.X_ne_zero) h

/-- Exact characteristic polynomial of `fig9Graph` over `ℝ`. -/
theorem charpoly_adjMatrix_fig9Graph :
    (fig9Graph.adjMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 - Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.X - 1) ^ 2 *
        (Polynomial.X ^ 4 - Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 - Polynomial.X + 1) := by
  let f := Int.castRingHom ℝ
  let P : Matrix (Fin 10) (Fin 10) ℝ := fig9PInt.map f
  let Q : Matrix (Fin 10) (Fin 10) ℝ := (2⁻¹ : ℝ) • fig9Q2Int.map f
  let B : Matrix (Fin 10) (Fin 10) ℝ := fig9BInt.map f
  have hAdj : fig9Graph.adjMatrix ℝ = (fig9Graph.adjMatrix ℤ).map f := by
    refine Matrix.ext fun i j ↦ ?_
    simp [f, SimpleGraph.adjMatrix_apply]
  have hPQ : P * Q = 1 := by
    calc P * Q
        = (2⁻¹ : ℝ) • (fig9PInt.map f * fig9Q2Int.map f) := by
          simp [P, Q]
      _ = (2⁻¹ : ℝ) • (fig9PInt * fig9Q2Int).map f := by
          rw [← Matrix.map_mul]
      _ = (2⁻¹ : ℝ) • ((2 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)).map f := by
          rw [fig9PInt_mul_fig9Q2Int]
      _ = 1 := by
          refine Matrix.ext fun i j ↦ ?_
          rw [Matrix.smul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
            Matrix.one_apply]
          split_ifs <;> simp [f]
  have hconj : Q * fig9Graph.adjMatrix ℝ * P = B := by
    calc Q * fig9Graph.adjMatrix ℝ * P
        = (2⁻¹ : ℝ) • (fig9Q2Int.map f * (fig9Graph.adjMatrix ℤ).map f * fig9PInt.map f) := by
          simp [P, Q, hAdj]
      _ = (2⁻¹ : ℝ) • (fig9Q2Int * fig9Graph.adjMatrix ℤ * fig9PInt).map f := by
          rw [← Matrix.map_mul, ← Matrix.map_mul]
      _ = (2⁻¹ : ℝ) • ((2 : ℤ) • fig9BInt).map f := by
          rw [fig9Q2Int_mul_adj_mul_fig9PInt]
      _ = B := by
          refine Matrix.ext fun i j ↦ ?_
          rw [Matrix.smul_apply, Matrix.map_apply, Matrix.smul_apply]
          simp [B, f]
  have hsim : (fig9Graph.adjMatrix ℝ).charpoly = B.charpoly := by
    calc (fig9Graph.adjMatrix ℝ).charpoly
        = (fig9Graph.adjMatrix ℝ * (P * Q)).charpoly := by rw [hPQ, mul_one]
      _ = ((fig9Graph.adjMatrix ℝ * P) * Q).charpoly := by rw [Matrix.mul_assoc]
      _ = (Q * (fig9Graph.adjMatrix ℝ * P)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (Q * fig9Graph.adjMatrix ℝ * P).charpoly := by rw [Matrix.mul_assoc]
      _ = B.charpoly := by rw [hconj]
  have hB : B = (fig9BlockInt.map f).reindex fig9BlockEquiv fig9BlockEquiv := by
    refine Matrix.ext fun i j ↦ ?_
    rfl
  rw [hsim, hB, Matrix.charpoly_reindex]
  simp only [fig9BlockInt, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero f),
    Matrix.charpoly_fromBlocks_zero₁₂]
  dsimp only [f]
  rw [charpoly_fig9Anti]
  rw [show Matrix.fromBlocks (fig9SymCInt.map (Int.castRingHom ℝ))
        (fig9SymUInt.map (Int.castRingHom ℝ)) (fig9SymUIntᵀ.map (Int.castRingHom ℝ)) 0 =
      (Matrix.fromBlocks fig9SymCInt fig9SymUInt fig9SymUIntᵀ
        (0 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom ℝ) by
    rw [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]]
  rw [charpoly_fig9Sym]
  ring

end Charpoly

/-- `fig9Graph` satisfies the reciprocal eigenvalue property `(R)`. -/
theorem hasPropR_fig9Graph : HasPropR fig9Graph := by
  rw [hasPropR_iff]
  have h0 : (fig9Graph.adjMatrix ℝ).charpoly.eval 0 ≠ 0 := by
    rw [charpoly_adjMatrix_fig9Graph]
    norm_num
  have hns : IsNonsingular fig9Graph := by
    rw [isNonsingular_iff_zero_notMem, fig9Graph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero]
    exact h0
  refine ⟨hns, fun r hr ↦ ?_⟩
  rw [fig9Graph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero] at hr ⊢
  have hr0 : r ≠ 0 := fun h ↦ h0 (h ▸ hr)
  rw [charpoly_adjMatrix_fig9Graph] at hr ⊢
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] at hr ⊢
  rcases mul_eq_zero.mp hr with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have hinv : (r⁻¹) ^ 2 + r⁻¹ - 1 = 0 := by
        field_simp [hr0]
        linarith
      rw [hinv, zero_pow two_ne_zero, mul_zero, zero_mul]
    · have h2' : r ^ 2 + r - 1 = 0 := sq_eq_zero_iff.mp h2
      have hinv : (r⁻¹) ^ 2 - r⁻¹ - 1 = 0 := by
        field_simp [hr0]
        linarith
      rw [hinv, zero_mul, zero_mul]
  · have hinv : (r⁻¹) ^ 4 - (r⁻¹) ^ 3 - 8 * (r⁻¹) ^ 2 - r⁻¹ + 1 = 0 := by
      field_simp [hr0]
      linarith
    rw [hinv, mul_zero]

/-- `fig9Graph` does not satisfy the strong reciprocal eigenvalue property `(SR)`: the golden ratio
`(1 + √5) / 2` has multiplicity `1` while its reciprocal `(√5 - 1) / 2` has multiplicity `2`. -/
theorem not_hasPropSR_fig9Graph : ¬ HasPropSR fig9Graph := by
  intro hSR
  rw [hasPropSR_iff] at hSR
  have hP : (fig9Graph.adjMatrix ℝ).charpoly =
      (fig9Graph.spectrumMultiset.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [fig9Graph.charpoly_adjMatrix_real_eq_prod,
      fig9Graph.spectrumMultiset_eq_map_adjEigenvalues,
      Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  have hmult (r : ℝ) : fig9Graph.eigenvalueMultiplicity r =
      (fig9Graph.adjMatrix ℝ).charpoly.rootMultiplicity r := by
    rw [fig9Graph.eigenvalueMultiplicity_def, ← Polynomial.count_roots, hP,
      Polynomial.roots_multiset_prod_X_sub_C]
  let p₁ : ℝ[X] := Polynomial.X ^ 2 - Polynomial.X - 1
  let p₂ : ℝ[X] := Polynomial.X ^ 2 + Polynomial.X - 1
  let p₃ : ℝ[X] := Polynomial.X ^ 4 - Polynomial.X ^ 3 - 8 * Polynomial.X ^ 2 - Polynomial.X + 1
  have hp₁0 : p₁ ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h
    norm_num [p₁] at this
  have hp₂0 : p₂ ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h
    norm_num [p₂] at this
  have hp₃0 : p₃ ≠ 0 := fun h ↦ by
    have := congrArg (Polynomial.eval 0) h
    norm_num [p₃] at this
  have hprod0 : p₁ * p₂ ^ 2 * p₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp₁0 (pow_ne_zero 2 hp₂0)) hp₃0
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_pos : 0 < φ := by
    dsimp [φ]
    positivity
  have hφ_sq : φ ^ 2 - φ - 1 = 0 := by
    dsimp [φ]
    linear_combination (1 / 4 : ℝ) * hsq5
  have hφ_ne : φ ≠ 1 - φ := by
    have hgt : (0 : ℝ) < Real.sqrt 5 := by positivity
    dsimp [φ]
    linarith
  have hp₁_fac : p₁ = (Polynomial.X - Polynomial.C φ) * (Polynomial.X - Polynomial.C (1 - φ)) := by
    have hmul : φ * (1 - φ) = -1 := by linarith [hφ_sq]
    have hadd : φ + (1 - φ) = 1 := by ring
    dsimp [p₁]
    calc Polynomial.X ^ 2 - Polynomial.X - 1
        = Polynomial.X ^ 2 - Polynomial.C (φ + (1 - φ)) * Polynomial.X +
            Polynomial.C (φ * (1 - φ)) := by
          rw [hadd, hmul, map_one, one_mul, map_neg, map_one]
          ring
      _ = (Polynomial.X - Polynomial.C φ) * (Polynomial.X - Polynomial.C (1 - φ)) := by
          simp only [map_add, map_mul]
          ring
  have hrm1 : p₁.rootMultiplicity φ = 1 := by
    rw [hp₁_fac, Polynomial.rootMultiplicity_mul (by
      rw [← hp₁_fac]
      exact hp₁0), Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_X_sub_C,
      ite_eq_right_iff.mpr (fun h ↦ (hφ_ne h).elim), add_zero]
  have hrm2 : p₂.rootMultiplicity φ = 0 := by
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    intro h
    exfalso
    simp only [p₂, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h
    linarith [hφ_sq, hφ_pos]
  have hrm3 : p₃.rootMultiplicity φ = 0 := by
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    intro h
    exfalso
    simp only [p₃, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat] at h
    nlinarith [hφ_sq, hφ_pos]
  have hφ_mult : fig9Graph.eigenvalueMultiplicity φ = 1 := by
    rw [hmult φ, charpoly_adjMatrix_fig9Graph]
    change (p₁ * p₂ ^ 2 * p₃).rootMultiplicity φ = 1
    rw [Polynomial.rootMultiplicity_mul hprod0,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hp₁0 (pow_ne_zero 2 hp₂0)),
      sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hp₂0 hp₂0), hrm1, hrm2, hrm3]
  have hinv_root : p₂.IsRoot φ⁻¹ := by
    simp only [p₂, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    field_simp [hφ_pos.ne']
    linarith [hφ_sq]
  have hinv_mult : 2 ≤ fig9Graph.eigenvalueMultiplicity φ⁻¹ := by
    rw [hmult φ⁻¹, charpoly_adjMatrix_fig9Graph]
    change 2 ≤ (p₁ * p₂ ^ 2 * p₃).rootMultiplicity φ⁻¹
    rw [Polynomial.rootMultiplicity_mul hprod0,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hp₁0 (pow_ne_zero 2 hp₂0)),
      sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hp₂0 hp₂0)]
    have hpos : 0 < p₂.rootMultiplicity φ⁻¹ :=
      (Polynomial.rootMultiplicity_pos hp₂0).mpr hinv_root
    omega
  have heq := hSR.2 φ
  omega

/-- **Example 5.5**: the 10-vertex Figure 9 graph `fig9Graph` satisfies `(R)`, while
`shadowTwistTwo 3 fig9Graph` does not satisfy `(R)`. -/
theorem example_5_5_fig9Graph :
    HasPropR fig9Graph ∧ ¬ HasPropR (shadowTwistTwo 3 fig9Graph) := by
  refine ⟨hasPropR_fig9Graph, ?_⟩
  rw [thm_5_5_iff (by omega : 2 ≤ 3) connected_fig9Graph hasPropR_fig9Graph]
  exact not_isBipartite_fig9Graph

end Papers.arxiv_2105_06819
