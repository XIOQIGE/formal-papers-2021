module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, Renata Del-Vecchio, Lucas
   Portugal, Vilmar Trevisan, "Adjacency energy of hypergraphs", arXiv:2106.07042v1,
   https://arxiv.org/abs/2106.07042, DOI: https://doi.org/10.1016/j.laa.2022.04.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07042.Deletion

import Papers.arxiv_2106_07042.NeverOdd

/-!
# Edge-Deletion Energy Trichotomy Witnesses for Hypergraphs

Formalizes Section 5 Part 2 (Example 5.3: all three single-edge deletion energy
phenomena) of Cardoso, Del-Vecchio, Portugal, and Trevisan, *Adjacency energy of hypergraphs*
(`arXiv:2106.07042v1`). Exact spectral proofs under standard Lean axioms establish:
1. Strict energy decrease on **every** hyperedge of `completeUniform 5 3` (`K_5^[3]`, energy `24`
   vs. `7 + √217` after deleting any hyperedge).
2. Strict energy increase on **every** hyperedge of `completeTripartiteThree` (the complete
   `3`-partite `3`-graph with parts of size `2`, energy `16` vs. `4 * √17` after deleting any
   hyperedge).
3. Exact energy invariance on deleting a bridge `2`-edge of `bridgedTwoCompleteFiveThree` (two
   disjoint copies of `K_5^[3]` joined by three vertex-disjoint bridge `2`-edges, both having exact
   energy `18 + 2 * √58 + 2 * √55`).

## Main declarations

- **Strict decrease (`completeUniform 5 3`)**: `Hypergraph.completeUniform_five_three_energy`,
  `Hypergraph.completeUniform_five_three_deleteEdge_charpoly`,
  `Hypergraph.completeUniform_five_three_deleteEdge_energy`,
  `Hypergraph.completeUniform_five_three_deleteEdge_energy_lt`.
- **Strict increase (`completeTripartiteThree`)**: `Hypergraph.completeTripartiteThree`,
  `Hypergraph.isUniform_completeTripartiteThree`, `Hypergraph.completeTripartiteThree_size`,
  `Hypergraph.completeTripartiteThree_charpoly`, `Hypergraph.completeTripartiteThree_energy`,
  `Hypergraph.completeTripartiteThree_deleteEdge_charpoly`,
  `Hypergraph.completeTripartiteThree_deleteEdge_energy`,
  `Hypergraph.completeTripartiteThree_energy_lt_deleteEdge`.
- **Exact invariance (`bridgedTwoCompleteFiveThree`)**: `Hypergraph.bridgedTwoCompleteFiveThree`,
  `Hypergraph.bridgeEdgeZero_mem_bridgedTwoCompleteFiveThree`,
  `Hypergraph.bridgedTwoCompleteFiveThree_energy`,
  `Hypergraph.bridgedTwoCompleteFiveThree_deleteEdge_zero_energy`,
  `Hypergraph.bridgedTwoCompleteFiveThree_energy_eq_deleteEdge_zero`.
- **Vertex-deletion edge-collision counterexample**: `Hypergraph.shrinkDeleteVertexCounterexample`,
  `Hypergraph.not_forall_shrinkDeleteVertex_energy_le`.

## Source correspondence

`Energia_hipergrafos.tex`, Section 5:
- Definition 5.1 & Theorem 10 (lines 409–423): `Hypergraph.shrinkDeleteVertexCounterexample`,
  `Hypergraph.not_forall_shrinkDeleteVertex_energy_le`.
- Example 5.3 (lines 474–488):
  - (1) `completeUniform 5 3` (`K_5^[3]`).
  - (2) `completeTripartiteThree`.
  - (3) `bridgedTwoCompleteFiveThree`.

## Formalization Notes

- **Definition 5.1 & Theorem 10 (lines 409–423)**: On non-uniform simple hypergraphs, set-union
  deletion `shrinkDeleteVertex` deduplicates colliding shrunk edges (`e \ {v} ∈ E(H)`), which
  can strictly increase adjacency energy (`not_forall_shrinkDeleteVertex_energy_le`, witnessed on
  `shrinkDeleteVertexCounterexample` at `v = 0`). See `Deletion` for the unconditional
  `MultiHypergraph` repair and non-collision guard.
-/

public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial Matrix

/-! ### 1. Twin-Block and Equipartite Matrix Spectral Helpers -/

section TwinAndTripartiteSpectralHelpers

private lemma charpoly_conj_of_left_inv {n : Type*} [Fintype n] [DecidableEq n]
    {Qinv Q : Matrix n n ℝ} (hQ : Qinv * Q = 1) (M : Matrix n n ℝ) :
    (Qinv * M * Q).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp hQ, Matrix.one_mul]

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private def offDiagOnes (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private def eigenBasisThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then 1 else if j = 1 then (if i = 0 then 1 else if i = 1 then -1 else 0)
    else (if i = 0 then 1 else if i = 2 then -1 else 0)

private noncomputable def eigenBasisThreeInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then 1 / 3 else if i = 1 then (if j = 1 then -2 / 3 else 1 / 3)
    else (if j = 2 then -2 / 3 else 1 / 3)

private lemma eigenBasisThreeInv_mul_self : eigenBasisThreeInv * eigenBasisThree = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eigenBasisThree, eigenBasisThreeInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma conj_offDiagOnes_three (d a : ℝ) :
    eigenBasisThreeInv * (d • 1 + a • offDiagOnes 3) * eigenBasisThree =
      Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then d + 2 * a else d - a := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eigenBasisThree, eigenBasisThreeInv, offDiagOnes, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

private def eigenBasisTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then 1 else -1

private noncomputable def eigenBasisTwoInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 / 2 else if j = 0 then 1 / 2 else -1 / 2

private lemma eigenBasisTwoInv_mul_self : eigenBasisTwoInv * eigenBasisTwo = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eigenBasisTwo, eigenBasisTwoInv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma conj_offDiagOnes_two (d a : ℝ) :
    eigenBasisTwoInv * (d • 1 + a • offDiagOnes 2) * eigenBasisTwo =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then d + a else d - a := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eigenBasisTwo, eigenBasisTwoInv, offDiagOnes, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

private def twinBlock32 (d₁ a₁ d₂ a₂ c : ℝ) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (d₁ • 1 + a₁ • offDiagOnes 3) (Matrix.of fun _ _ ↦ c)
    (Matrix.of fun _ _ ↦ c) (d₂ • 1 + a₂ • offDiagOnes 2)

private def twinCore2 (d₁ a₁ d₂ a₂ c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then d₁ + 2 * a₁ else 2 * c) else (if j = 0 then 3 * c else d₂ + a₂)

private def twinDiag3 (u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i : Fin 3 ↦ if i = 2 then v else u

private def twinSplitEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 3 where
  toFun | .inl 0 => .inl 0 | .inr 0 => .inl 1 | .inl 1 => .inr 0 | .inl 2 => .inr 1
        | .inr 1 => .inr 2
  invFun | .inl 0 => .inl 0 | .inl 1 => .inr 0 | .inr 0 => .inl 1 | .inr 1 => .inl 2
         | .inr 2 => .inr 1
  left_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  right_inv y := by rcases y with i | j <;> [fin_cases i; fin_cases j] <;> rfl

private lemma charpoly_twinCore2 (d₁ a₁ d₂ a₂ c : ℝ) :
    (twinCore2 d₁ a₁ d₂ a₂ c).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (d₁ + 2 * a₁ + d₂ + a₂) * Polynomial.X +
        Polynomial.C ((d₁ + 2 * a₁) * (d₂ + a₂) - 6 * c ^ 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    twinCore2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    map_add, map_sub, map_mul, map_pow, map_ofNat]; ring

private lemma charpoly_twinDiag3 (u v : ℝ) :
    (twinDiag3 u v).charpoly =
      (Polynomial.X - Polynomial.C u) ^ 2 * (Polynomial.X - Polynomial.C v) := by
  rw [twinDiag3, Matrix.charpoly_diagonal, Fin.prod_univ_three]
  simp only [Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    ↓reduceIte]; ring

private lemma charpoly_twinBlock32_eq_mul (d₁ a₁ d₂ a₂ c : ℝ) :
    (twinBlock32 d₁ a₁ d₂ a₂ c).charpoly =
      (twinCore2 d₁ a₁ d₂ a₂ c).charpoly * (twinDiag3 (d₁ - a₁) (d₂ - a₂)).charpoly := by
  let Q : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks eigenBasisThree 0 0 eigenBasisTwo
  let Qinv : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks eigenBasisThreeInv 0 0 eigenBasisTwoInv
  have hQ : Qinv * Q = 1 := by
    simp [Q, Qinv, Matrix.fromBlocks_multiply, eigenBasisThreeInv_mul_self,
      eigenBasisTwoInv_mul_self, Matrix.fromBlocks_one]
  have h12 : eigenBasisThreeInv * (Matrix.of fun (_ : Fin 3) (_ : Fin 2) ↦ c) * eigenBasisTwo =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 * c else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Matrix.mul_apply, Fin.sum_univ_three];
       dsimp [eigenBasisThreeInv, eigenBasisTwo]; ring)
  have h21 : eigenBasisTwoInv * (Matrix.of fun (_ : Fin 2) (_ : Fin 3) ↦ c) * eigenBasisThree =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 * c else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_three]; simp only [Matrix.mul_apply, Fin.sum_univ_two];
       dsimp [eigenBasisTwoInv, eigenBasisThree]; ring)
  have hconj : Qinv * twinBlock32 d₁ a₁ d₂ a₂ c * Q =
      Matrix.fromBlocks
        (Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then d₁ + 2 * a₁ else d₁ - a₁)
        (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 * c else 0)
        (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 * c else 0)
        (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then d₂ + a₂ else d₂ - a₂) := by
    dsimp only [Q, Qinv, twinBlock32]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [conj_offDiagOnes_three, conj_offDiagOnes_two, h12, h21]
  have hre :
      Matrix.reindex twinSplitEquiv twinSplitEquiv (Qinv * twinBlock32 d₁ a₁ d₂ a₂ c * Q) =
        Matrix.fromBlocks (twinCore2 d₁ a₁ d₂ a₂ c) 0 0 (twinDiag3 (d₁ - a₁) (d₂ - a₂)) := by
    rw [hconj]; ext x y
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [twinSplitEquiv, twinCore2, twinDiag3, Matrix.diagonal]
  rw [← charpoly_conj_of_left_inv hQ, ← Matrix.charpoly_reindex twinSplitEquiv, hre,
    Matrix.charpoly_fromBlocks_zero₁₂]

private lemma charpoly_twinBlock32 (d₁ a₁ d₂ a₂ c : ℝ) :
    (twinBlock32 d₁ a₁ d₂ a₂ c).charpoly =
      (Polynomial.X - Polynomial.C (d₁ - a₁)) ^ 2 * (Polynomial.X - Polynomial.C (d₂ - a₂)) *
        (Polynomial.X ^ 2 - Polynomial.C (d₁ + 2 * a₁ + d₂ + a₂) * Polynomial.X +
          Polynomial.C ((d₁ + 2 * a₁) * (d₂ + a₂) - 6 * c ^ 2)) := by
  rw [charpoly_twinBlock32_eq_mul, charpoly_twinCore2, charpoly_twinDiag3]; ring

private lemma charpolyEnergy_twinBlock32 {d₁ a₁ d₂ a₂ c : ℝ}
    (hdet : (d₁ + 2 * a₁) * (d₂ + a₂) - 6 * c ^ 2 < 0) :
    (twinBlock32 d₁ a₁ d₂ a₂ c).charpolyEnergy =
      2 * |d₁ - a₁| + |d₂ - a₂| +
        Real.sqrt
          ((d₁ + 2 * a₁ + d₂ + a₂) ^ 2 - 4 * ((d₁ + 2 * a₁) * (d₂ + a₂) - 6 * c ^ 2)) := by
  have hdet2_eq : (twinCore2 d₁ a₁ d₂ a₂ c).det = (d₁ + 2 * a₁) * (d₂ + a₂) - 6 * c ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [twinCore2, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero]; ring
  have hdet2 : (twinCore2 d₁ a₁ d₂ a₂ c).det < 0 := hdet2_eq ▸ hdet
  have htr2 : (twinCore2 d₁ a₁ d₂ a₂ c).trace = d₁ + 2 * a₁ + d₂ + a₂ := by
    rw [Matrix.trace_fin_two]; simp only [twinCore2, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero]; ring
  have hD : (twinDiag3 (d₁ - a₁) (d₂ - a₂)).charpolyEnergy = 2 * |d₁ - a₁| + |d₂ - a₂| := by
    rw [Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul
        (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)
        (charpoly_twinDiag3 _ _),
      Matrix.sum_map_abs_roots_X_sub_C_pow, Polynomial.roots_X_sub_C, Multiset.map_singleton,
      Multiset.sum_singleton]; norm_num
  rw [Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul
      (twinCore2 d₁ a₁ d₂ a₂ c).charpoly_monic.ne_zero
      (twinDiag3 (d₁ - a₁) (d₂ - a₂)).charpoly_monic.ne_zero
      (charpoly_twinBlock32_eq_mul d₁ a₁ d₂ a₂ c),
    ← Matrix.charpolyEnergy_def, ← Matrix.charpolyEnergy_def,
    Matrix.charpolyEnergy_two_by_two_of_det_lt_zero hdet2, htr2, hdet2_eq, hD]
  ring

private def tripartiteBlock (a : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (a • offDiagOnes 3) ((2 : ℝ) • offDiagOnes 3)
    ((2 : ℝ) • offDiagOnes 3) ((2 : ℝ) • offDiagOnes 3)

private def triCoreTop (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 * a else 4

private def triCoreSub (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -a else -2

private lemma charpoly_triCoreTop (a : ℝ) :
    (triCoreTop a).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 * a + 4) * Polynomial.X + Polynomial.C (8 * a - 16) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    triCoreTop, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, one_ne_zero,
    and_false, false_and, map_add, map_sub, map_mul, map_ofNat]; ring

private lemma charpoly_triCoreSub (a : ℝ) :
    (triCoreSub a).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (a + 2) * Polynomial.X + Polynomial.C (2 * a - 4) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    triCoreSub, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, one_ne_zero,
    and_false, false_and, map_add, map_sub, map_neg, map_mul, map_ofNat]; ring

private def tripartiteSplitEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 2 ⊕ (Fin 2 ⊕ Fin 2) where
  toFun | .inl 0 => .inl 0 | .inr 0 => .inl 1 | .inl 1 => .inr (.inl 0)
        | .inr 1 => .inr (.inl 1) | .inl 2 => .inr (.inr 0) | .inr 2 => .inr (.inr 1)
  invFun | .inl 0 => .inl 0 | .inl 1 => .inr 0 | .inr (.inl 0) => .inl 1
         | .inr (.inl 1) => .inr 1 | .inr (.inr 0) => .inl 2 | .inr (.inr 1) => .inr 2
  left_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  right_inv y := by rcases y with i | (j | k) <;> [fin_cases i; fin_cases j; fin_cases k] <;> rfl

private lemma charpoly_tripartiteBlock_eq_mul (a : ℝ) :
    (tripartiteBlock a).charpoly =
      (triCoreTop a).charpoly * ((triCoreSub a).charpoly * (triCoreSub a).charpoly) := by
  let R := Matrix.fromBlocks eigenBasisThree 0 0 eigenBasisThree
  let Rinv := Matrix.fromBlocks eigenBasisThreeInv 0 0 eigenBasisThreeInv
  have hR : Rinv * R = 1 := by
    simp [R, Rinv, Matrix.fromBlocks_multiply, eigenBasisThreeInv_mul_self, Matrix.fromBlocks_one]
  have hcA : ∀ c : ℝ, eigenBasisThreeInv * (c • offDiagOnes 3) * eigenBasisThree =
      Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then 2 * c else -c := fun c ↦ by
    simpa [zero_smul, zero_add, zero_sub] using conj_offDiagOnes_three 0 c
  have hconj : Rinv * tripartiteBlock a * R =
      Matrix.fromBlocks (Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then 2 * a else -a)
        (Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then 4 else -2)
        (Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then 4 else -2)
        (Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then 4 else -2) := by
    simp only [R, Rinv, tripartiteBlock, Matrix.fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, hcA a, hcA 2]; norm_num
  have hre :
      Matrix.reindex tripartiteSplitEquiv tripartiteSplitEquiv (Rinv * tripartiteBlock a * R) =
        Matrix.fromBlocks (triCoreTop a) 0 0
          (Matrix.fromBlocks (triCoreSub a) 0 0 (triCoreSub a)) := by
    rw [hconj]; ext x y; rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp [tripartiteSplitEquiv, triCoreTop, triCoreSub, Matrix.diagonal]
  rw [← charpoly_conj_of_left_inv hR, ← Matrix.charpoly_reindex tripartiteSplitEquiv, hre,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂]

private lemma charpoly_fromBlocks_symm {n : Type*} [Fintype n] [DecidableEq n]
    (B P : Matrix n n ℝ) :
    (Matrix.fromBlocks B P P B).charpoly = (B + P).charpoly * (B - P).charpoly := by
  let Q : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 1 1 (-1)
  let Qinv : Matrix (n ⊕ n) (n ⊕ n) ℝ := (1 / 2 : ℝ) • Q
  have hQ : Qinv * Q = 1 := by
    dsimp only [Q, Qinv]; rw [smul_mul_assoc, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num
  have hconj : Qinv * Matrix.fromBlocks B P P B * Q = Matrix.fromBlocks (B + P) 0 0 (B - P) := by
    dsimp only [Q, Qinv]; rw [smul_mul_assoc, smul_mul_assoc, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]; ext (i | i) (j | j) <;> simp <;> ring
  rw [← charpoly_conj_of_left_inv hQ, hconj, Matrix.charpoly_fromBlocks_zero₁₂]

end TwinAndTripartiteSpectralHelpers

namespace Hypergraph

open _root_.Hypergraph

/-! ### 2. Strict Energy Decrease on Every Hyperedge: `completeUniform 5 3` -/

section CompleteUniformFiveThree

private lemma completeUniform_self_setDegree_pair {k : ℕ} (i j : Fin k) :
    setDegree (completeUniform k k) {i, j} = 1 := by
  have hset : {s ∈ E(completeUniform k k) | ({i, j} : Set (Fin k)) ⊆ s} = {Set.univ} := by
    ext s; simp only [mem_completeUniform_edgeSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hc, _⟩ ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ s) (by simp [hc]),
      fun hs ↦ by subst hs; simp⟩
  rw [setDegree_def, hset, Set.ncard_singleton]

private lemma completeUniform_five_three_setDegree_pair {i j : Fin 5} (hij : i ≠ j) :
    setDegree (completeUniform 5 3) {i, j} = 3 := by
  let T : Finset (Fin 5) := (Finset.univ.erase i).erase j
  have hT_card : #T = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
  have hbij : (T : Set (Fin 5)).ncard =
      {e ∈ E(completeUniform 5 3) | ({i, j} : Set (Fin 5)) ⊆ e}.ncard := by
    refine Set.ncard_congr (fun k _ ↦ ({i, j, k} : Set (Fin 5))) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_coe, T, Finset.mem_erase, Finset.mem_univ, and_true] at hk
      refine ⟨mem_completeUniform_edgeSet_iff.mpr ?_, by rintro x (rfl | rfl) <;> simp⟩
      rw [Set.ncard_insert_of_notMem (by simp [hij, hk.2.symm]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [hk.1.symm]) (Set.finite_singleton k),
        Set.ncard_singleton]
    · intro k₁ k₂ hk₁ _ heq
      simp only [Finset.mem_coe, T, Finset.mem_erase, Finset.mem_univ, and_true] at hk₁
      rcases (heq ▸ by simp : k₁ ∈ ({i, j, k₂} : Set (Fin 5))) with rfl | rfl | rfl <;>
        [exact False.elim (hk₁.2 rfl); exact False.elim (hk₁.1 rfl); rfl]
    · rintro e ⟨heE, hsub⟩
      have he_card : e.ncard = 3 := mem_completeUniform_edgeSet_iff.mp heE
      have hi : i ∈ e := hsub (Set.mem_insert i {j})
      have hj : j ∈ e \ {i} := ⟨hsub (Set.mem_insert_of_mem i rfl), by simp [hij.symm]⟩
      obtain ⟨k, hk_eq⟩ := Set.ncard_eq_one.mp (by
        rw [Set.ncard_sdiff_singleton_of_mem hj, Set.ncard_sdiff_singleton_of_mem hi, he_card])
      have hk_in : k ∈ (e \ {i}) \ {j} := hk_eq ▸ Set.mem_singleton k
      refine ⟨k, by simp [T, hk_in.2, hk_in.1.2], Set.eq_of_subset_of_ncard_le ?_ ?_⟩
      · rintro x (rfl | rfl | rfl) <;> [exact hi; exact hj.1; exact hk_in.1.1]
      · rw [he_card,
          Set.ncard_insert_of_notMem (by simp [hij, Ne.symm hk_in.1.2]) (Set.toFinite _),
          Set.ncard_insert_of_notMem (by simp [Ne.symm hk_in.2]) (Set.finite_singleton k),
          Set.ncard_singleton]
  rw [setDegree_def, ← hbij, Set.ncard_coe_finset, hT_card]

/-- The complete `3`-uniform hypergraph `K_5^[3]` (`completeUniform 5 3`) has exact energy `24`. -/
theorem completeUniform_five_three_energy : energy (completeUniform 5 3) = 24 := by
  classical
  let eqV : V(completeUniform 5 5) ≃ V(completeUniform 5 3) :=
    ⟨fun x ↦ ⟨x.1, by simp⟩, fun x ↦ ⟨x.1, by simp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Fintype V(completeUniform 5 3) := (Set.toFinite _).fintype
  let _ : Fintype V(completeUniform 5 5) := (Set.toFinite _).fintype
  have hadj : adjMatrix (completeUniform 5 3) =
      (3 : ℝ) • Matrix.reindex eqV eqV (adjMatrix (completeUniform 5 5)) := by
    ext i j; rw [Matrix.smul_apply]
    change adjMatrix (completeUniform 5 3) i j =
      (3 : ℝ) * adjMatrix (completeUniform 5 5) (eqV.symm i) (eqV.symm j)
    by_cases hij : i = j
    · subst hij; rw [adjMatrix_apply_self (completeUniform 5 3),
        adjMatrix_apply_self (completeUniform 5 5), mul_zero]
    · rw [adjMatrix_apply_of_ne (completeUniform 5 3) hij,
        adjMatrix_apply_of_ne (completeUniform 5 5) (eqV.symm.injective.ne hij)]
      change (setDegree (completeUniform 5 3) {i.1, j.1} : ℝ) =
        (3 : ℝ) * (setDegree (completeUniform 5 5) {i.1, j.1} : ℝ)
      rw [completeUniform_five_three_setDegree_pair (Subtype.val_injective.ne hij),
        completeUniform_self_setDegree_pair i.1 j.1]; norm_num
  rw [energy_eq_nuclearNorm_adjMatrix (completeUniform 5 3), hadj, Matrix.nuclearNorm_smul,
    Matrix.nuclearNorm_reindex, ← energy_eq_nuclearNorm_adjMatrix (completeUniform 5 5),
    completeUniform_self_energy (by decide : 1 ≤ 5)]; norm_num

private lemma completeUniform_five_three_deleteEdge_charpoly_eq_twinBlock32
    {e : Set (Fin 5)} (he : e ∈ E(completeUniform 5 3)) :
    charpoly ((completeUniform 5 3).deleteEdge e) = (twinBlock32 0 2 0 3 3).charpoly := by
  classical
  have he_card : e.ncard = 3 := mem_completeUniform_edgeSet_iff.mp he
  have hcard1 : Fintype.card {x : Fin 5 // x ∈ e} = 3 := by
    rw [← he_card, Set.ncard_eq_toFinset_card e (Set.toFinite e)]
    exact Fintype.card_of_finset' _ fun _ ↦ (Set.toFinite e).mem_toFinset
  have hcard2 : Fintype.card {x : Fin 5 // x ∉ e} = 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard1]
  let φ₁ : {x : Fin 5 // x ∈ e} ≃ Fin 3 := Fintype.equivOfCardEq hcard1
  let φ₂ : {x : Fin 5 // x ∉ e} ≃ Fin 2 := Fintype.equivOfCardEq hcard2
  let ψ : V((completeUniform 5 3).deleteEdge e) ≃ Fin 3 ⊕ Fin 2 :=
    (⟨Subtype.val, fun x ↦ ⟨x, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩ :
      V((completeUniform 5 3).deleteEdge e) ≃ Fin 5).trans
      ((Equiv.sumCompl (· ∈ e)).symm.trans (Equiv.sumCongr φ₁ φ₂))
  let _ : Fintype V((completeUniform 5 3).deleteEdge e) := Fintype.ofEquiv _ ψ.symm
  have hmem_e : ∀ z : Fin 3 ⊕ Fin 2, (ψ.symm z).1 ∈ e ↔ ∃ i, z = .inl i := by
    rintro (i | j)
    · exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ (φ₁.symm i).2⟩
    · exact ⟨fun h ↦ False.elim ((φ₂.symm j).2 h), fun ⟨_, h⟩ ↦ nomatch h⟩
  have hre : Matrix.reindex ψ ψ (adjMatrix ((completeUniform 5 3).deleteEdge e)) =
      twinBlock32 0 2 0 3 3 := by
    ext x y
    change adjMatrix ((completeUniform 5 3).deleteEdge e) (ψ.symm x) (ψ.symm y) =
      twinBlock32 0 2 0 3 3 x y
    by_cases hxy : x = y
    · subst hxy; rw [adjMatrix_apply_self ((completeUniform 5 3).deleteEdge e)]
      rcases x with i | j <;> simp [twinBlock32, offDiagOnes]
    · have hne : ψ.symm x ≠ ψ.symm y := ψ.symm.injective.ne hxy
      rw [adjMatrix_apply_of_ne ((completeUniform 5 3).deleteEdge e) hne]
      have hdeg := deleteEdge_setDegree_of_mem (Set.toFinite _) he {(ψ.symm x).1, (ψ.symm y).1}
      rw [completeUniform_five_three_setDegree_pair (Subtype.val_injective.ne hne)] at hdeg
      have hsub_iff : ({(ψ.symm x).1, (ψ.symm y).1} : Set (Fin 5)) ⊆ e ↔
          (∃ i, x = .inl i) ∧ (∃ j, y = .inl j) := by
        rw [Set.insert_subset_iff, Set.singleton_subset_iff, hmem_e, hmem_e]
      change (setDegree ((completeUniform 5 3).deleteEdge e) _ : ℝ) = _
      rcases x with i | i <;> rcases y with j | j
      · have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inl h)
        rw [ite_eq_left (hsub_iff.mpr ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩)] at hdeg
        rw [show setDegree ((completeUniform 5 3).deleteEdge e) _ = 2 by omega]
        simp [twinBlock32, offDiagOnes, hij]
      · rw [ite_eq_right (fun h ↦ by obtain ⟨_, _, hk⟩ := hsub_iff.mp h; cases hk),
          add_zero] at hdeg; rw [← hdeg]; simp [twinBlock32]
      · rw [ite_eq_right (fun h ↦ by obtain ⟨⟨_, hk⟩, _⟩ := hsub_iff.mp h; cases hk),
          add_zero] at hdeg; rw [← hdeg]; simp [twinBlock32]
      · have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inr h)
        rw [ite_eq_right (fun h ↦ by obtain ⟨⟨_, hk⟩, _⟩ := hsub_iff.mp h; cases hk),
          add_zero] at hdeg; rw [← hdeg]; simp [twinBlock32, offDiagOnes, hij]
  rw [charpoly_eq_adjMatrix_charpoly ((completeUniform 5 3).deleteEdge e),
    ← Matrix.charpoly_reindex ψ, hre]

/-- Characteristic polynomial of `K_5^[3] - e` for every `e ∈ E(completeUniform 5 3)`. -/
theorem completeUniform_five_three_deleteEdge_charpoly {e : Set (Fin 5)}
    (he : e ∈ E(completeUniform 5 3)) :
    charpoly ((completeUniform 5 3).deleteEdge e) =
      (Polynomial.X + Polynomial.C 3) * (Polynomial.X + Polynomial.C 2) ^ 2 *
        (Polynomial.X ^ 2 - Polynomial.C 7 * Polynomial.X - Polynomial.C 42) := by
  rw [completeUniform_five_three_deleteEdge_charpoly_eq_twinBlock32 he, charpoly_twinBlock32]
  norm_num; ring

/-- Deleting any hyperedge `e` from `completeUniform 5 3` yields exact energy `7 + √217`. -/
theorem completeUniform_five_three_deleteEdge_energy {e : Set (Fin 5)}
    (he : e ∈ E(completeUniform 5 3)) :
    energy ((completeUniform 5 3).deleteEdge e) = 7 + Real.sqrt 217 := by
  rw [energy_eq_sum_abs_roots_charpoly,
    completeUniform_five_three_deleteEdge_charpoly_eq_twinBlock32 he, ← Matrix.charpolyEnergy_def,
    charpolyEnergy_twinBlock32 (by norm_num)]; norm_num

/-- Deleting **any** hyperedge `e ∈ E(completeUniform 5 3)` strictly decreases energy. -/
theorem completeUniform_five_three_deleteEdge_energy_lt {e : Set (Fin 5)}
    (he : e ∈ E(completeUniform 5 3)) :
    energy ((completeUniform 5 3).deleteEdge e) < energy (completeUniform 5 3) := by
  rw [completeUniform_five_three_deleteEdge_energy he, completeUniform_five_three_energy]
  have hsqrt : Real.sqrt 217 < 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end CompleteUniformFiveThree

/-! ### 3. Strict Energy Increase on Every Hyperedge: `completeTripartiteThree` -/

section CompleteTripartiteThree

/-- The complete `3`-partite `3`-uniform hypergraph on `Fin 6` with parts `{0, 1}`, `{2, 3}`, and
`{4, 5}`, having `8` hyperedges `{a, b, c}`. -/
@[expose] def completeTripartiteThree : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ a ∈ ({0, 1} : Set (Fin 6)), ∃ b ∈ ({2, 3} : Set (Fin 6)),
    ∃ c ∈ ({4, 5} : Set (Fin 6)), e = {a, b, c}}
  subset_vertexSet_of_mem_edgeSet' _ _ _ _ := Set.mem_univ _

lemma completeTripartiteThree_def :
    completeTripartiteThree = ⟨Set.univ, {e | ∃ a ∈ ({0, 1} : Set (Fin 6)),
      ∃ b ∈ ({2, 3} : Set (Fin 6)), ∃ c ∈ ({4, 5} : Set (Fin 6)), e = {a, b, c}},
      fun _ _ _ _ ↦ Set.mem_univ _⟩ := rfl

@[simp] theorem completeTripartiteThree_vertexSet : V(completeTripartiteThree) = Set.univ := rfl

@[simp] theorem completeTripartiteThree_order : completeTripartiteThree.order = 6 := by
  simp [order_def]

@[simp, grind =] theorem mem_completeTripartiteThree_edgeSet_iff {e : Set (Fin 6)} :
    e ∈ E(completeTripartiteThree) ↔ ∃ a ∈ ({0, 1} : Set (Fin 6)),
      ∃ b ∈ ({2, 3} : Set (Fin 6)), ∃ c ∈ ({4, 5} : Set (Fin 6)), e = {a, b, c} := Iff.rfl

private def triPartOf (x : Fin 6) : Fin 3 := ⟨x.1 / 2, by omega⟩

private def triEdgeFinset (t : Fin 2 × Fin 2 × Fin 2) : Finset (Fin 6) :=
  {⟨t.1.1, by omega⟩, ⟨2 + t.2.1.1, by omega⟩, ⟨4 + t.2.2.1, by omega⟩}

private lemma triEdgeFinset_injective : Function.Injective triEdgeFinset := by decide

private lemma range_triEdgeFinset_coe :
    Set.range (fun t ↦ (triEdgeFinset t : Set (Fin 6))) = E(completeTripartiteThree) := by
  ext e; simp only [Set.mem_range, mem_completeTripartiteThree_edgeSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, y, z⟩, rfl⟩
    refine ⟨⟨x.1, by omega⟩, by fin_cases x <;> decide, ⟨2 + y.1, by omega⟩,
      by fin_cases y <;> decide, ⟨4 + z.1, by omega⟩, by fin_cases z <;> decide, ?_⟩
    ext w; simp [triEdgeFinset]
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    refine ⟨(if a = 0 then 0 else 1, if b = 2 then 0 else 1, if c = 4 then 0 else 1), ?_⟩
    ext w; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hc with rfl | rfl <;> simp [triEdgeFinset]

/-- `completeTripartiteThree` is `3`-uniform. -/
theorem isUniform_completeTripartiteThree : completeTripartiteThree.IsUniform 3 := by
  intro e he
  obtain ⟨t, rfl⟩ : e ∈ Set.range (fun t ↦ (triEdgeFinset t : Set (Fin 6))) :=
    range_triEdgeFinset_coe.symm ▸ he
  exact ⟨Set.toFinite _, by rw [Set.ncard_coe_finset]; fin_cases t <;> decide⟩

/-- `completeTripartiteThree` has `8` hyperedges. -/
theorem completeTripartiteThree_size : completeTripartiteThree.size = 8 := by
  have hinj : Function.Injective (fun t ↦ (triEdgeFinset t : Set (Fin 6))) :=
    fun _ _ h ↦ triEdgeFinset_injective (Finset.coe_injective h)
  rw [size_def, ← range_triEdgeFinset_coe, Set.ncard_range_of_injective hinj]; simp

private lemma completeTripartiteThree_setDegree_pair (u v : Fin 6) :
    setDegree completeTripartiteThree {u, v} =
      if u = v then 4 else if triPartOf u = triPartOf v then 0 else 2 := by
  let S : Finset (Fin 2 × Fin 2 × Fin 2) :=
    Finset.univ.filter fun t ↦ u ∈ triEdgeFinset t ∧ v ∈ triEdgeFinset t
  have hbij : (S : Set (Fin 2 × Fin 2 × Fin 2)).ncard =
      setDegree completeTripartiteThree {u, v} := by
    rw [setDegree_def, ← range_triEdgeFinset_coe]
    refine Set.ncard_congr (fun t _ ↦ (triEdgeFinset t : Set (Fin 6)))
      (fun t ht ↦ ⟨⟨t, rfl⟩, Set.insert_subset (Finset.mem_filter.mp ht).2.1
        (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp ht).2.2)⟩)
      (fun _ _ _ _ h ↦ triEdgeFinset_injective (Finset.coe_injective h)) ?_
    rintro _ ⟨⟨t, rfl⟩, hsub⟩
    exact ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_univ t, hsub (Set.mem_insert u {v}), hsub (Set.mem_insert_of_mem u rfl)⟩, rfl⟩
  rw [← hbij, Set.ncard_coe_finset]; fin_cases u <;> fin_cases v <;> decide

private def triPerm (t : Fin 2 × Fin 2 × Fin 2) : Fin 3 ⊕ Fin 3 → Fin 6
  | .inl 0 => ⟨t.1.1, by omega⟩ | .inl 1 => ⟨2 + t.2.1.1, by omega⟩
  | .inl 2 => ⟨4 + t.2.2.1, by omega⟩ | .inr 0 => ⟨1 - t.1.1, by omega⟩
  | .inr 1 => ⟨2 + (1 - t.2.1.1), by omega⟩ | .inr 2 => ⟨4 + (1 - t.2.2.1), by omega⟩

private lemma triPerm_injective (t : Fin 2 × Fin 2 × Fin 2) :
    Function.Injective (triPerm t) := by fin_cases t <;> decide

private lemma triPartOf_triPerm_inl (t : Fin 2 × Fin 2 × Fin 2) (i : Fin 3) :
    triPartOf (triPerm t (.inl i)) = i := by fin_cases t <;> fin_cases i <;> decide

private lemma triPartOf_triPerm_inr (t : Fin 2 × Fin 2 × Fin 2) (j : Fin 3) :
    triPartOf (triPerm t (.inr j)) = j := by fin_cases t <;> fin_cases j <;> decide

private lemma triPerm_mem_iff (t : Fin 2 × Fin 2 × Fin 2) (x : Fin 3 ⊕ Fin 3) :
    triPerm t x ∈ triEdgeFinset t ↔ ∃ i, x = .inl i := by
  rcases x with i | j <;> [fin_cases t <;> fin_cases i <;> decide;
    fin_cases t <;> fin_cases j <;> decide]

private lemma completeTripartiteThree_charpoly_eq_tripartiteBlock :
    charpoly completeTripartiteThree = (tripartiteBlock 2).charpoly := by
  classical
  let f := triPerm (0, 0, 0)
  have hf_inj := triPerm_injective (0, 0, 0)
  let eqF := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by decide⟩)
  let ψ : Fin 3 ⊕ Fin 3 ≃ V(completeTripartiteThree) :=
    eqF.trans ⟨fun v ↦ ⟨v, trivial⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let _ : Fintype V(completeTripartiteThree) := Fintype.ofEquiv _ ψ
  have hre : Matrix.reindex ψ.symm ψ.symm (adjMatrix completeTripartiteThree) =
      tripartiteBlock 2 := by
    ext x y; change adjMatrix completeTripartiteThree (ψ x) (ψ y) = tripartiteBlock 2 x y
    by_cases hxy : x = y
    · subst hxy; rw [adjMatrix_apply_self completeTripartiteThree]
      rcases x with i | j <;> simp [tripartiteBlock, offDiagOnes]
    · rw [adjMatrix_apply_of_ne completeTripartiteThree (ψ.injective.ne hxy)]
      change (setDegree completeTripartiteThree {f x, f y} : ℝ) = _
      rw [completeTripartiteThree_setDegree_pair, ite_eq_right (hf_inj.ne hxy)]
      rcases x with i | i <;> rcases y with j | j <;>
        [rw [triPartOf_triPerm_inl, triPartOf_triPerm_inl];
         rw [triPartOf_triPerm_inl, triPartOf_triPerm_inr];
         rw [triPartOf_triPerm_inr, triPartOf_triPerm_inl];
         rw [triPartOf_triPerm_inr, triPartOf_triPerm_inr]] <;>
        (by_cases hij : i = j <;> simp [tripartiteBlock, offDiagOnes, hij])
  rw [charpoly_eq_adjMatrix_charpoly completeTripartiteThree, ← Matrix.charpoly_reindex ψ.symm, hre]

/-- Characteristic polynomial of `completeTripartiteThree`: `(X - 8) * X^3 * (X + 4)^2`. -/
theorem completeTripartiteThree_charpoly :
    charpoly completeTripartiteThree =
      (Polynomial.X - Polynomial.C 8) * Polynomial.X ^ 3 * (Polynomial.X + Polynomial.C 4) ^ 2 := by
  rw [completeTripartiteThree_charpoly_eq_tripartiteBlock, charpoly_tripartiteBlock_eq_mul,
    charpoly_triCoreTop, charpoly_triCoreSub]; norm_num; ring

/-- The complete `3`-partite `3`-graph `completeTripartiteThree` has exact energy `16`. -/
theorem completeTripartiteThree_energy : energy completeTripartiteThree = 16 := by
  have h1 : (Polynomial.X - Polynomial.C (8 : ℝ)) * Polynomial.X ^ 3 ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero 3 Polynomial.X_ne_zero)
  have h2 : (Polynomial.X + Polynomial.C (4 : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.monic_X_add_C 4).ne_zero
  rw [energy_eq_sum_abs_roots_charpoly, completeTripartiteThree_charpoly,
    Matrix.sum_abs_roots_mul h1 h2,
    Matrix.sum_abs_roots_mul (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero 3 Polynomial.X_ne_zero),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_pow, Matrix.sum_map_abs_roots_X_add_C_pow,
    Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_nsmul, Multiset.sum_nsmul]
  norm_num

private lemma completeTripartiteThree_deleteEdge_charpoly_eq_tripartiteBlock
    {e : Set (Fin 6)} (he : e ∈ E(completeTripartiteThree)) :
    charpoly (completeTripartiteThree.deleteEdge e) = (tripartiteBlock 1).charpoly := by
  classical
  obtain ⟨t, rfl⟩ : e ∈ Set.range (fun t ↦ (triEdgeFinset t : Set (Fin 6))) :=
    range_triEdgeFinset_coe.symm ▸ he
  dsimp only at he ⊢
  have hf_inj := triPerm_injective t
  let eqF := Equiv.ofBijective (triPerm t)
    ((Fintype.bijective_iff_injective_and_card (triPerm t)).mpr ⟨hf_inj, by decide⟩)
  let ψ : Fin 3 ⊕ Fin 3 ≃ V(completeTripartiteThree.deleteEdge (triEdgeFinset t : Set (Fin 6))) :=
    eqF.trans ⟨fun v ↦ ⟨v, by simp⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let _ : Fintype V(completeTripartiteThree.deleteEdge (triEdgeFinset t : Set (Fin 6))) :=
    Fintype.ofEquiv _ ψ
  have hre : Matrix.reindex ψ.symm ψ.symm
      (adjMatrix (completeTripartiteThree.deleteEdge (triEdgeFinset t : Set (Fin 6)))) =
      tripartiteBlock 1 := by
    ext x y
    change adjMatrix (completeTripartiteThree.deleteEdge (triEdgeFinset t : Set (Fin 6)))
      (ψ x) (ψ y) = tripartiteBlock 1 x y
    by_cases hxy : x = y
    · subst hxy; rw [adjMatrix_apply_self (completeTripartiteThree.deleteEdge _)]
      rcases x with i | j <;> simp [tripartiteBlock, offDiagOnes]
    · rw [adjMatrix_apply_of_ne (completeTripartiteThree.deleteEdge _) (ψ.injective.ne hxy)]
      have hdeg := deleteEdge_setDegree_of_mem (Set.toFinite _) he {triPerm t x, triPerm t y}
      rw [completeTripartiteThree_setDegree_pair, ite_eq_right (hf_inj.ne hxy)] at hdeg
      have hsub_iff : ({triPerm t x, triPerm t y} : Set (Fin 6)) ⊆ (triEdgeFinset t : Set (Fin 6)) ↔
          (∃ i, x = .inl i) ∧ (∃ j, y = .inl j) := by
        rw [Set.insert_subset_iff, Set.singleton_subset_iff, Finset.mem_coe, Finset.mem_coe,
          triPerm_mem_iff, triPerm_mem_iff]
      change (setDegree (completeTripartiteThree.deleteEdge _) {triPerm t x, triPerm t y} : ℝ) = _
      rcases x with i | i <;> rcases y with j | j
      · have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inl h)
        rw [triPartOf_triPerm_inl, triPartOf_triPerm_inl, ite_eq_right hij,
          ite_eq_left (hsub_iff.mpr ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩)] at hdeg
        rw [← Nat.succ_injective hdeg]; simp [tripartiteBlock, offDiagOnes, hij]
      · have hnot : ¬ ({triPerm t (.inl i), triPerm t (.inr j)} : Set (Fin 6)) ⊆
            (triEdgeFinset t : Set (Fin 6)) :=
          fun h ↦ by obtain ⟨_, _, hk⟩ := hsub_iff.mp h; cases hk
        rw [triPartOf_triPerm_inl, triPartOf_triPerm_inr, ite_eq_right hnot, add_zero] at hdeg
        rw [← hdeg]; by_cases hij : i = j <;> simp [tripartiteBlock, offDiagOnes, hij]
      · have hnot : ¬ ({triPerm t (.inr i), triPerm t (.inl j)} : Set (Fin 6)) ⊆
            (triEdgeFinset t : Set (Fin 6)) :=
          fun h ↦ by obtain ⟨⟨_, hk⟩, _⟩ := hsub_iff.mp h; cases hk
        rw [triPartOf_triPerm_inr, triPartOf_triPerm_inl, ite_eq_right hnot, add_zero] at hdeg
        rw [← hdeg]; by_cases hij : i = j <;> simp [tripartiteBlock, offDiagOnes, hij]
      · have hnot : ¬ ({triPerm t (.inr i), triPerm t (.inr j)} : Set (Fin 6)) ⊆
            (triEdgeFinset t : Set (Fin 6)) :=
          fun h ↦ by obtain ⟨⟨_, hk⟩, _⟩ := hsub_iff.mp h; cases hk
        rw [triPartOf_triPerm_inr, triPartOf_triPerm_inr, ite_eq_right hnot, add_zero] at hdeg
        rw [← hdeg]; by_cases hij : i = j <;> simp [tripartiteBlock, offDiagOnes, hij]
  rw [charpoly_eq_adjMatrix_charpoly (completeTripartiteThree.deleteEdge _),
    ← Matrix.charpoly_reindex ψ.symm, hre]

/-- Characteristic polynomial of `completeTripartiteThree - e` for every
`e ∈ E(completeTripartiteThree)`. -/
theorem completeTripartiteThree_deleteEdge_charpoly {e : Set (Fin 6)}
    (he : e ∈ E(completeTripartiteThree)) :
    charpoly (completeTripartiteThree.deleteEdge e) =
      (Polynomial.X ^ 2 - Polynomial.C 6 * Polynomial.X - Polynomial.C 8) *
        (Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X - Polynomial.C 2) ^ 2 := by
  rw [completeTripartiteThree_deleteEdge_charpoly_eq_tripartiteBlock he,
    charpoly_tripartiteBlock_eq_mul, charpoly_triCoreTop, charpoly_triCoreSub]; norm_num; ring

/-- Deleting any hyperedge `e` from `completeTripartiteThree` yields exact energy `4 * √17`. -/
theorem completeTripartiteThree_deleteEdge_energy {e : Set (Fin 6)}
    (he : e ∈ E(completeTripartiteThree)) :
    energy (completeTripartiteThree.deleteEdge e) = 4 * Real.sqrt 17 := by
  have hdet_top : (triCoreTop 1).det < 0 := by rw [Matrix.det_fin_two]; simp [triCoreTop]; norm_num
  have hdet_sub : (triCoreSub 1).det < 0 := by rw [Matrix.det_fin_two]; simp [triCoreSub]
  have he_top : (triCoreTop 1).charpolyEnergy = 2 * Real.sqrt 17 := by
    rw [Matrix.charpolyEnergy_two_by_two_of_det_lt_zero hdet_top, Matrix.trace_fin_two,
      Matrix.det_fin_two]
    simp only [triCoreTop, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, mul_one,
      one_ne_zero, false_and, and_false]
    rw [show ((2 : ℝ) + 4) ^ 2 - 4 * (2 * 4 - 4 * 4) = 4 * 17 by norm_num,
      Real.sqrt_mul (by norm_num), sqrt_four]
  have he_sub : (triCoreSub 1).charpolyEnergy = Real.sqrt 17 := by
    rw [Matrix.charpolyEnergy_two_by_two_of_det_lt_zero hdet_sub, Matrix.trace_fin_two,
      Matrix.det_fin_two]
    simp only [triCoreSub, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, one_ne_zero,
      false_and, and_false]; norm_num
  rw [energy_eq_sum_abs_roots_charpoly,
    completeTripartiteThree_deleteEdge_charpoly_eq_tripartiteBlock he,
    charpoly_tripartiteBlock_eq_mul,
    Matrix.sum_abs_roots_mul (triCoreTop 1).charpoly_monic.ne_zero
      (mul_ne_zero (triCoreSub 1).charpoly_monic.ne_zero (triCoreSub 1).charpoly_monic.ne_zero),
    Matrix.sum_abs_roots_mul (triCoreSub 1).charpoly_monic.ne_zero
      (triCoreSub 1).charpoly_monic.ne_zero,
    ← Matrix.charpolyEnergy_def, ← Matrix.charpolyEnergy_def, he_top, he_sub]; ring

/-- Deleting **any** hyperedge `e ∈ E(completeTripartiteThree)` strictly increases energy. -/
theorem completeTripartiteThree_energy_lt_deleteEdge {e : Set (Fin 6)}
    (he : e ∈ E(completeTripartiteThree)) :
    energy completeTripartiteThree < energy (completeTripartiteThree.deleteEdge e) := by
  rw [completeTripartiteThree_energy, completeTripartiteThree_deleteEdge_energy he]
  have hsqrt : (4 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end CompleteTripartiteThree

/-! ### 4. Exact Energy Invariance on Deleting a Bridge `2`-Edge: `bridgedTwoCompleteFiveThree` -/

section BridgedTwoCompleteFiveThree

/-- Two disjoint copies of `completeUniform 5 3` on `Fin 5 ⊕ Fin 5` joined by the three
vertex-disjoint bridge `2`-edges `{Sum.inl 0, Sum.inr 0}`, `{Sum.inl 1, Sum.inr 1}`, and
`{Sum.inl 2, Sum.inr 2}`. -/
@[expose] def bridgedTwoCompleteFiveThree : Hypergraph (Fin 5 ⊕ Fin 5) where
  vertexSet := Set.univ
  edgeSet := {f | (∃ e ∈ E(completeUniform 5 3), f = Sum.inl '' e) ∨
    (∃ e ∈ E(completeUniform 5 3), f = Sum.inr '' e) ∨
    f = {Sum.inl 0, Sum.inr 0} ∨ f = {Sum.inl 1, Sum.inr 1} ∨ f = {Sum.inl 2, Sum.inr 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ _ _ := Set.mem_univ _

lemma bridgedTwoCompleteFiveThree_def :
    bridgedTwoCompleteFiveThree = ⟨Set.univ,
      {f | (∃ e ∈ E(completeUniform 5 3), f = Sum.inl '' e) ∨
        (∃ e ∈ E(completeUniform 5 3), f = Sum.inr '' e) ∨
        f = {Sum.inl 0, Sum.inr 0} ∨ f = {Sum.inl 1, Sum.inr 1} ∨ f = {Sum.inl 2, Sum.inr 2}},
      fun _ _ _ _ ↦ Set.mem_univ _⟩ := rfl

@[simp] theorem bridgedTwoCompleteFiveThree_vertexSet :
    V(bridgedTwoCompleteFiveThree) = Set.univ := rfl

@[simp] theorem bridgedTwoCompleteFiveThree_order : bridgedTwoCompleteFiveThree.order = 10 := by
  simp [order_def]

@[simp, grind =] theorem mem_bridgedTwoCompleteFiveThree_edgeSet_iff {f : Set (Fin 5 ⊕ Fin 5)} :
    f ∈ E(bridgedTwoCompleteFiveThree) ↔ (∃ e ∈ E(completeUniform 5 3), f = Sum.inl '' e) ∨
      (∃ e ∈ E(completeUniform 5 3), f = Sum.inr '' e) ∨ f = {Sum.inl 0, Sum.inr 0} ∨
      f = {Sum.inl 1, Sum.inr 1} ∨ f = {Sum.inl 2, Sum.inr 2} := Iff.rfl

/-- The bridge `2`-edge `{Sum.inl 0, Sum.inr 0}` belongs to `E(bridgedTwoCompleteFiveThree)`. -/
theorem bridgeEdgeZero_mem_bridgedTwoCompleteFiveThree :
    ({Sum.inl 0, Sum.inr 0} : Set (Fin 5 ⊕ Fin 5)) ∈ E(bridgedTwoCompleteFiveThree) :=
  Or.inr (Or.inr (Or.inl rfl))

private lemma bridged_setDegree_same_side {ι : Fin 5 → Fin 5 ⊕ Fin 5}
    (hι : ι = Sum.inl ∨ ι = Sum.inr) {i j : Fin 5} (hij : i ≠ j) :
    setDegree bridgedTwoCompleteFiveThree {ι i, ι j} = 3 := by
  have heq : {f ∈ E(bridgedTwoCompleteFiveThree) | {ι i, ι j} ⊆ f} =
      (fun e : Set (Fin 5) ↦ (ι '' e : Set (Fin 5 ⊕ Fin 5))) ''
        {e ∈ E(completeUniform 5 3) | {i, j} ⊆ e} := by
    ext f; simp only [mem_bridgedTwoCompleteFiveThree_edgeSet_iff, Set.mem_image]
    rcases hι with rfl | rfl <;> refine ⟨?_, ?_⟩
    · rintro ⟨⟨e, he, rfl⟩ | ⟨_, _, rfl⟩ | hbr, hsub⟩
      · obtain ⟨a, ha, ha_eq⟩ := hsub (Set.mem_insert _ _)
        obtain ⟨b, hb, hb_eq⟩ := hsub (Set.mem_insert_of_mem _ rfl)
        cases Sum.inl.inj ha_eq; cases Sum.inl.inj hb_eq
        exact ⟨e, ⟨he, Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)⟩, rfl⟩
      · obtain ⟨_, _, h⟩ := hsub (Set.mem_insert _ _); cases h
      · have hi := hsub (Set.mem_insert _ _); have hj := hsub (Set.mem_insert_of_mem _ rfl)
        rcases hbr with rfl | rfl | rfl <;>
          (simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
            or_false] at hi hj; exact False.elim (hij (hi.trans hj.symm)))
    · rintro ⟨e, ⟨he, hsub⟩, rfl⟩; exact ⟨Or.inl ⟨e, he, rfl⟩,
        Set.insert_subset ⟨i, hsub (Set.mem_insert i {j}), rfl⟩
          (Set.singleton_subset_iff.mpr ⟨j, hsub (Set.mem_insert_of_mem i rfl), rfl⟩)⟩
    · rintro ⟨⟨_, _, rfl⟩ | ⟨e, he, rfl⟩ | hbr, hsub⟩
      · obtain ⟨_, _, h⟩ := hsub (Set.mem_insert _ _); cases h
      · obtain ⟨a, ha, ha_eq⟩ := hsub (Set.mem_insert _ _)
        obtain ⟨b, hb, hb_eq⟩ := hsub (Set.mem_insert_of_mem _ rfl)
        cases Sum.inr.inj ha_eq; cases Sum.inr.inj hb_eq
        exact ⟨e, ⟨he, Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)⟩, rfl⟩
      · have hi := hsub (Set.mem_insert _ _); have hj := hsub (Set.mem_insert_of_mem _ rfl)
        rcases hbr with rfl | rfl | rfl <;>
          (simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq,
            false_or] at hi hj; exact False.elim (hij (hi.trans hj.symm)))
    · rintro ⟨e, ⟨he, hsub⟩, rfl⟩; exact ⟨Or.inr (Or.inl ⟨e, he, rfl⟩),
        Set.insert_subset ⟨i, hsub (Set.mem_insert i {j}), rfl⟩
          (Set.singleton_subset_iff.mpr ⟨j, hsub (Set.mem_insert_of_mem i rfl), rfl⟩)⟩
  have hinj : Function.Injective ι := by
    rcases hι with rfl | rfl; exacts [Sum.inl_injective, Sum.inr_injective]
  rw [setDegree_def, heq, Set.ncard_image_of_injective _ (Set.image_injective.mpr hinj),
    ← setDegree_def, completeUniform_five_three_setDegree_pair hij]

private lemma bridged_setDegree_inl_inr (i j : Fin 5) :
    setDegree bridgedTwoCompleteFiveThree {Sum.inl i, Sum.inr j} =
      if i = j ∧ (i = 0 ∨ i = 1 ∨ i = 2) then 1 else 0 := by
  let S := {f ∈ E(bridgedTwoCompleteFiveThree) | {Sum.inl i, Sum.inr j} ⊆ f}
  change S.ncard = _
  have hmem : ∀ f, f ∈ S ↔ (i = j ∧ ((i = 0 ∧ f = {Sum.inl 0, Sum.inr 0}) ∨
      (i = 1 ∧ f = {Sum.inl 1, Sum.inr 1}) ∨ (i = 2 ∧ f = {Sum.inl 2, Sum.inr 2}))) := fun f ↦ by
    simp only [S, mem_bridgedTwoCompleteFiveThree_edgeSet_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | hbr, hi, hj⟩
      · obtain ⟨_, _, h⟩ := hj; cases h
      · obtain ⟨_, _, h⟩ := hi; cases h
      · rcases hbr with rfl | rfl | rfl <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, or_false, false_or] at hi hj <;>
          [exact ⟨hi.trans hj.symm, Or.inl ⟨hi, rfl⟩⟩;
           exact ⟨hi.trans hj.symm, Or.inr (Or.inl ⟨hi, rfl⟩)⟩;
           exact ⟨hi.trans hj.symm, Or.inr (Or.inr ⟨hi, rfl⟩)⟩]
    · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;>
        [exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp, by simp⟩;
         exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp, by simp⟩;
         exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp, by simp⟩]
  by_cases hcond : i = j ∧ (i = 0 ∨ i = 1 ∨ i = 2)
  · rcases hcond with ⟨rfl, rfl | rfl | rfl⟩ <;>
      [rw [show S = {{Sum.inl 0, Sum.inr 0}} by ext f; rw [hmem]; simp];
       rw [show S = {{Sum.inl 1, Sum.inr 1}} by ext f; rw [hmem]; simp];
       rw [show S = {{Sum.inl 2, Sum.inr 2}} by ext f; rw [hmem]; simp]] <;>
      (rw [Set.ncard_singleton]; simp)
  · have hS : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ by
      rcases (hmem f).mp hf with ⟨hij, ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩⟩ <;>
        [exact hcond ⟨hij, Or.inl h0⟩; exact hcond ⟨hij, Or.inr (Or.inl h1)⟩;
         exact hcond ⟨hij, Or.inr (Or.inr h2)⟩]
    rw [hS, Set.ncard_empty, ite_eq_right hcond]

private lemma energy_of_bridged_diag (H : Hypergraph (Fin 5 ⊕ Fin 5)) (hV : V(H) = Set.univ)
    (hinl : ∀ {i j : Fin 5}, i ≠ j → setDegree H {Sum.inl i, Sum.inl j} = 3)
    (hinr : ∀ {i j : Fin 5}, i ≠ j → setDegree H {Sum.inr i, Sum.inr j} = 3) (d : Fin 5 → ℝ)
    (hcross : ∀ i j : Fin 5, (setDegree H {Sum.inl i, Sum.inr j} : ℝ) = Matrix.diagonal d i j)
    (equiv : Fin 5 ≃ Fin 3 ⊕ Fin 2) (d₁ d₂ : ℝ)
    (hd₁ : ∀ i : Fin 3, d (equiv.symm (.inl i)) = d₁)
    (hd₂ : ∀ j : Fin 2, d (equiv.symm (.inr j)) = d₂) :
    energy H = (twinBlock32 d₁ 3 d₂ 3 3).charpolyEnergy +
      (twinBlock32 (-d₁) 3 (-d₂) 3 3).charpolyEnergy := by
  classical
  let eqV : Fin 5 ⊕ Fin 5 ≃ V(H) :=
    ⟨fun x ↦ ⟨x, hV.symm ▸ trivial⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let _ : Fintype V(H) := Fintype.ofEquiv _ eqV
  have hre : Matrix.reindex eqV.symm eqV.symm (adjMatrix H) =
      Matrix.fromBlocks ((3 : ℝ) • offDiagOnes 5) (Matrix.diagonal d)
        (Matrix.diagonal d) ((3 : ℝ) • offDiagOnes 5) := by
    ext x y; change adjMatrix H (eqV x) (eqV y) = _
    rcases x with i | i <;> rcases y with j | j
    · by_cases hij : i = j
      · subst hij; rw [adjMatrix_apply_self H]; simp [offDiagOnes]
      · rw [adjMatrix_apply_of_ne H (eqV.injective.ne (Sum.inl_injective.ne hij))]
        change (setDegree H {Sum.inl i, Sum.inl j} : ℝ) = _; rw [hinl hij]; simp [offDiagOnes, hij]
    · rw [adjMatrix_apply_of_ne H (eqV.injective.ne (by simp))]; exact hcross i j
    · rw [adjMatrix_apply_of_ne H (eqV.injective.ne (by simp))]
      change (setDegree H {Sum.inr i, Sum.inl j} : ℝ) = Matrix.diagonal d i j
      rw [setDegree_pair_comm H, hcross j i]
      by_cases hij : i = j <;> [subst hij; simp [Matrix.diagonal, hij, Ne.symm hij]]; rfl
    · by_cases hij : i = j
      · subst hij; rw [adjMatrix_apply_self H]; simp [offDiagOnes]
      · rw [adjMatrix_apply_of_ne H (eqV.injective.ne (Sum.inr_injective.ne hij))]
        change (setDegree H {Sum.inr i, Sum.inr j} : ℝ) = _; rw [hinr hij]; simp [offDiagOnes, hij]
  have hblk : ∀ (c : Fin 5 → ℝ) (c₁ c₂ : ℝ),
      (∀ i, c (equiv.symm (.inl i)) = c₁) → (∀ j, c (equiv.symm (.inr j)) = c₂) →
      Matrix.reindex equiv equiv ((3 : ℝ) • offDiagOnes 5 + Matrix.diagonal c) =
        twinBlock32 c₁ 3 c₂ 3 3 := fun c c₁ c₂ hc₁ hc₂ ↦ by
    ext x y
    change ((3 : ℝ) • offDiagOnes 5 + Matrix.diagonal c) (equiv.symm x) (equiv.symm y) =
      twinBlock32 c₁ 3 c₂ 3 3 x y
    by_cases hxy : x = y
    · subst hxy
      rcases x with i | j <;> simp [offDiagOnes, Matrix.diagonal, twinBlock32, hc₁, hc₂]
    · have hne : equiv.symm x ≠ equiv.symm y := equiv.symm.injective.ne hxy
      rcases x with i | i <;> rcases y with j | j
      · simp [offDiagOnes, Matrix.diagonal, twinBlock32, hne,
          show i ≠ j from fun h ↦ hxy (congrArg Sum.inl h)]
      · simp [offDiagOnes, Matrix.diagonal, twinBlock32, hne]
      · simp [offDiagOnes, Matrix.diagonal, twinBlock32, hne]
      · simp [offDiagOnes, Matrix.diagonal, twinBlock32, hne,
          show i ≠ j from fun h ↦ hxy (congrArg Sum.inr h)]
  have hplus := hblk d d₁ d₂ hd₁ hd₂
  have hminus : Matrix.reindex equiv equiv ((3 : ℝ) • offDiagOnes 5 - Matrix.diagonal d) =
      twinBlock32 (-d₁) 3 (-d₂) 3 3 := by
    have hneg : (3 : ℝ) • offDiagOnes 5 - Matrix.diagonal d =
        (3 : ℝ) • offDiagOnes 5 + Matrix.diagonal (-d) := by
      ext a b; by_cases hab : a = b
      · subst hab; simp [Matrix.diagonal]; ring
      · simp [Matrix.diagonal, hab]
    rw [hneg]; exact hblk (-d) (-d₁) (-d₂) (fun i ↦ by simp [hd₁ i]) (fun j ↦ by simp [hd₂ j])
  have hcp : charpoly H =
      (twinBlock32 d₁ 3 d₂ 3 3).charpoly * (twinBlock32 (-d₁) 3 (-d₂) 3 3).charpoly := by
    rw [charpoly_eq_adjMatrix_charpoly H, ← Matrix.charpoly_reindex eqV.symm, hre,
      charpoly_fromBlocks_symm, ← Matrix.charpoly_reindex equiv, hplus,
      ← Matrix.charpoly_reindex equiv ((3 : ℝ) • offDiagOnes 5 - Matrix.diagonal d), hminus]
  rw [energy_eq_sum_abs_roots_charpoly, hcp,
    Matrix.sum_abs_roots_mul (twinBlock32 d₁ 3 d₂ 3 3).charpoly_monic.ne_zero
      (twinBlock32 (-d₁) 3 (-d₂) 3 3).charpoly_monic.ne_zero,
    ← Matrix.charpolyEnergy_def, ← Matrix.charpolyEnergy_def]

private def finFiveSplit32 : Fin 5 ≃ Fin 3 ⊕ Fin 2 where
  toFun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inr 0 | 4 => .inr 1
  invFun | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inr 0 => 3 | .inr 1 => 4
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by rcases y with i | j <;> [fin_cases i; fin_cases j] <;> rfl

private def finFiveSplit2Bridges : Fin 5 ≃ Fin 3 ⊕ Fin 2 where
  toFun | 0 => .inl 0 | 3 => .inl 1 | 4 => .inl 2 | 1 => .inr 0 | 2 => .inr 1
  invFun | .inl 0 => 0 | .inl 1 => 3 | .inl 2 => 4 | .inr 0 => 1 | .inr 1 => 2
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by rcases y with i | j <;> [fin_cases i; fin_cases j] <;> rfl

/-- Exact adjacency energy of `bridgedTwoCompleteFiveThree`: `18 + 2 * √58 + 2 * √55`. -/
theorem bridgedTwoCompleteFiveThree_energy :
    energy bridgedTwoCompleteFiveThree = 18 + 2 * Real.sqrt 58 + 2 * Real.sqrt 55 := by
  let d : Fin 5 → ℝ := fun k ↦ if k = 0 ∨ k = 1 ∨ k = 2 then 1 else 0
  rw [energy_of_bridged_diag bridgedTwoCompleteFiveThree rfl
    (bridged_setDegree_same_side (Or.inl rfl)) (bridged_setDegree_same_side (Or.inr rfl)) d
    (fun i j ↦ by
      rw [bridged_setDegree_inl_inr]
      by_cases hij : i = j <;> [subst hij; skip] <;> simp [d, Matrix.diagonal, *])
    finFiveSplit32 1 0
    (fun i ↦ by fin_cases i <;> simp [finFiveSplit32, d])
    (fun j ↦ by fin_cases j <;> simp [finFiveSplit32, d]),
    charpolyEnergy_twinBlock32 (by norm_num), charpolyEnergy_twinBlock32 (by norm_num),
    show ((1 : ℝ) + 2 * 3 + 0 + 3) ^ 2 - 4 * ((1 + 2 * 3) * (0 + 3) - 6 * 3 ^ 2) =
      4 * 58 by norm_num,
    show ((-1 : ℝ) + 2 * 3 + -0 + 3) ^ 2 - 4 * ((-1 + 2 * 3) * (-0 + 3) - 6 * 3 ^ 2) =
      4 * 55 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), sqrt_four]
  norm_num; ring

/-- Deleting the bridge `2`-edge `{Sum.inl 0, Sum.inr 0}` from `bridgedTwoCompleteFiveThree`
yields exact energy `18 + 2 * √58 + 2 * √55`. -/
theorem bridgedTwoCompleteFiveThree_deleteEdge_zero_energy :
    energy (bridgedTwoCompleteFiveThree.deleteEdge {Sum.inl 0, Sum.inr 0}) =
      18 + 2 * Real.sqrt 58 + 2 * Real.sqrt 55 := by
  let e₀ : Set (Fin 5 ⊕ Fin 5) := {Sum.inl 0, Sum.inr 0}
  have he₀ : e₀ ∈ E(bridgedTwoCompleteFiveThree) := bridgeEdgeZero_mem_bridgedTwoCompleteFiveThree
  let d' : Fin 5 → ℝ := fun k ↦ if k = 1 ∨ k = 2 then 1 else 0
  have hsame : ∀ {ι : Fin 5 → Fin 5 ⊕ Fin 5}, (ι = Sum.inl ∨ ι = Sum.inr) →
      ∀ {i j : Fin 5}, i ≠ j →
        setDegree (bridgedTwoCompleteFiveThree.deleteEdge e₀) {ι i, ι j} = 3 := by
    rintro ι hι i j hij
    have hdeg := deleteEdge_setDegree_of_mem (Set.toFinite _) he₀ {ι i, ι j}
    have hnot : ¬ ({ι i, ι j} : Set (Fin 5 ⊕ Fin 5)) ⊆ e₀ := fun h ↦ by
      have hi := h (Set.mem_insert _ _); have hj := h (Set.mem_insert_of_mem _ rfl)
      rcases hι with rfl | rfl
      · simp only [e₀, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
          or_false] at hi hj; exact hij (hi.trans hj.symm)
      · simp only [e₀, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq,
          false_or] at hi hj; exact hij (hi.trans hj.symm)
    rw [bridged_setDegree_same_side hι hij, ite_eq_right hnot, add_zero] at hdeg; exact hdeg.symm
  have hcross : ∀ i j : Fin 5,
      (setDegree (bridgedTwoCompleteFiveThree.deleteEdge e₀) {Sum.inl i, Sum.inr j} : ℝ) =
        Matrix.diagonal d' i j := fun i j ↦ by
    have hsub_iff : ∀ a b : Fin 5,
        ({Sum.inl a, Sum.inr b} : Set (Fin 5 ⊕ Fin 5)) ⊆ e₀ ↔ a = 0 ∧ b = 0 := fun a b ↦ by
      simp [e₀, Set.insert_subset_iff, Set.singleton_subset_iff]
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq]
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : setDegree bridgedTwoCompleteFiveThree {Sum.inl 0, Sum.inr 0} = 1 := by
          rw [bridged_setDegree_inl_inr]; simp
        have hdeg := deleteEdge_setDegree_of_mem (Set.toFinite _) he₀ {Sum.inl 0, Sum.inr 0}
        rw [h1, ite_eq_left ((hsub_iff 0 0).mpr ⟨rfl, rfl⟩)] at hdeg
        rw [show setDegree (bridgedTwoCompleteFiveThree.deleteEdge e₀) _ = 0 by omega]; simp [d']
      · have hdeg := deleteEdge_setDegree_of_mem (Set.toFinite _) he₀ {Sum.inl i, Sum.inr i}
        rw [bridged_setDegree_inl_inr, ite_eq_right (fun h ↦ hi0 ((hsub_iff i i).mp h).1),
          add_zero] at hdeg; rw [← hdeg]; simp [d', hi0]
    · have hdeg := deleteEdge_setDegree_of_mem (Set.toFinite _) he₀ {Sum.inl i, Sum.inr j}
      have hs : ¬ ({Sum.inl i, Sum.inr j} : Set (Fin 5 ⊕ Fin 5)) ⊆ e₀ :=
        fun h ↦ hij (((hsub_iff i j).mp h).1.trans ((hsub_iff i j).mp h).2.symm)
      rw [bridged_setDegree_inl_inr, ite_eq_right hs, add_zero] at hdeg
      rw [← hdeg, Matrix.diagonal_apply_ne _ hij]; simp [hij]
  rw [energy_of_bridged_diag (bridgedTwoCompleteFiveThree.deleteEdge e₀) (by simp)
    (hsame (Or.inl rfl)) (hsame (Or.inr rfl)) d' hcross finFiveSplit2Bridges 0 1
    (fun i ↦ by fin_cases i <;> simp [finFiveSplit2Bridges, d'])
    (fun j ↦ by fin_cases j <;> simp [finFiveSplit2Bridges, d']),
    charpolyEnergy_twinBlock32 (by norm_num), charpolyEnergy_twinBlock32 (by norm_num),
    show ((0 : ℝ) + 2 * 3 + 1 + 3) ^ 2 - 4 * ((0 + 2 * 3) * (1 + 3) - 6 * 3 ^ 2) =
      4 * 55 by norm_num,
    show ((-0 : ℝ) + 2 * 3 + -1 + 3) ^ 2 - 4 * ((-0 + 2 * 3) * (-1 + 3) - 6 * 3 ^ 2) =
      4 * 58 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), sqrt_four]
  norm_num; ring

/-- Deleting the bridge `2`-edge `{Sum.inl 0, Sum.inr 0}` from `bridgedTwoCompleteFiveThree`
leaves its adjacency energy strictly invariant: `E(H) = E(H - e₀)`. -/
theorem bridgedTwoCompleteFiveThree_energy_eq_deleteEdge_zero :
    energy bridgedTwoCompleteFiveThree =
      energy (bridgedTwoCompleteFiveThree.deleteEdge {Sum.inl 0, Sum.inr 0}) := by
  rw [bridgedTwoCompleteFiveThree_energy, bridgedTwoCompleteFiveThree_deleteEdge_zero_energy]

end BridgedTwoCompleteFiveThree

/-! ### 5. Non-Uniform Edge-Collision Counterexample to Set-Based Vertex Deletion -/

section ShrinkDeleteVertexCounterexample

/-- Seven-vertex non-uniform simple hypergraph on `Fin 7` (`V = Set.univ`, `18` hyperedges of
sizes `2` and `3`), witnessing that `shrinkDeleteVertex` can strictly increase adjacency energy
when deleting vertex `0` shrinks `{0, 1, 2}` onto the existing edge `{1, 2}`:
`E(H) < 26 < 2 + √41 + √313 = E(shrinkDeleteVertex H 0)`. -/
@[expose] def shrinkDeleteVertexCounterexample : Hypergraph (Fin 7) where
  vertexSet := Set.univ
  edgeSet := ((↑) : Finset (Fin 7) → Set (Fin 7)) ''
    (({{0, 1, 2}, {1, 2}, {1, 3}, {1, 4}, {2, 5}, {2, 6}, {3, 6}, {4, 5},
        {1, 3, 4}, {1, 3, 5}, {1, 3, 6}, {1, 4, 5}, {1, 4, 6},
        {2, 3, 5}, {2, 3, 6}, {2, 4, 5}, {2, 4, 6}, {2, 5, 6}} :
      Finset (Finset (Fin 7))) : Set _)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private def shrinkCollisionEdges : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {1, 2}, {1, 3}, {1, 4}, {2, 5}, {2, 6}, {3, 6}, {4, 5},
    {1, 3, 4}, {1, 3, 5}, {1, 3, 6}, {1, 4, 5}, {1, 4, 6},
    {2, 3, 5}, {2, 3, 6}, {2, 4, 5}, {2, 4, 6}, {2, 5, 6}}

private def shrinkCollisionDeletedEdges : Finset (Finset (Fin 7)) :=
  shrinkCollisionEdges.image fun s ↦ s.erase 0

@[simp]
theorem shrinkDeleteVertexCounterexample_vertexSet :
    V(shrinkDeleteVertexCounterexample) = Set.univ := rfl

private lemma shrinkDeleteVertexCounterexample_edgeSet_eq :
    E(shrinkDeleteVertexCounterexample) =
      ((↑) : Finset (Fin 7) → Set (Fin 7)) '' (shrinkCollisionEdges : Set _) := rfl

private lemma shrinkDeleteVertexCounterexample_ncard_ge_two :
    ∀ e ∈ E(shrinkDeleteVertexCounterexample), 2 ≤ e.ncard := by
  rintro _ ⟨s, hs, rfl⟩
  rw [Set.ncard_coe_finset]
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def shrinkDelVertEquiv :
    Fin 6 ≃ V(shrinkDeleteVertex shrinkDeleteVertexCounterexample 0) where
  toFun i := ⟨i.succ, by simp⟩
  invFun v := ⟨v.1.1 - 1, by
    have hv := v.2
    simp only [shrinkDeleteVertex_vertexSet, shrinkDeleteVertexCounterexample_vertexSet,
      Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hv
    have hlt := v.1.isLt
    have hne : v.1.1 ≠ 0 := fun h ↦ hv (Fin.ext h)
    omega⟩
  left_inv i := by ext; simp
  right_inv v := by
    apply Subtype.ext; ext
    have hv := v.2
    simp only [shrinkDeleteVertex_vertexSet, shrinkDeleteVertexCounterexample_vertexSet,
      Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hv
    have hne : v.1.1 ≠ 0 := fun h ↦ hv (Fin.ext h)
    dsimp; omega

private lemma setDegree_of_edgeSet_coe {V : Type*} [DecidableEq V] {H : Hypergraph V}
    {S : Finset (Finset V)} (hE : E(H) = ((↑) : Finset V → Set V) '' (S : Set _))
    (u w : V) :
    setDegree H {u, w} = (S.filter fun s ↦ u ∈ s ∧ w ∈ s).card := by
  have hset : {e ∈ E(H) | ({u, w} : Set V) ⊆ e} =
      ((↑) : Finset V → Set V) '' ((S.filter fun s ↦ u ∈ s ∧ w ∈ s) : Set _) := by
    ext e; simp only [hE, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, huw⟩
      exact ⟨s, ⟨hs, huw (by simp), huw (by simp)⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hu, hw⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, Set.pair_subset hu hw⟩
  rw [setDegree_def, hset, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

private lemma shrinkDeleteVertexCounterexample_del_edgeSet :
    E(shrinkDeleteVertex shrinkDeleteVertexCounterexample 0) =
      ((↑) : Finset (Fin 7) → Set (Fin 7)) '' (shrinkCollisionDeletedEdges : Set _) := by
  ext f
  simp only [mem_shrinkDeleteVertex_edgeSet_iff, shrinkDeleteVertexCounterexample_edgeSet_eq,
    Set.mem_image, Finset.mem_coe, shrinkCollisionDeletedEdges, Finset.mem_image]
  constructor
  · rintro ⟨e, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s.erase 0, ⟨s, hs, rfl⟩, by ext x; simp⟩
  · rintro ⟨t, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨(s : Set (Fin 7)), ⟨s, hs, rfl⟩, by ext x; simp⟩

private def shrinkMatBInt : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![
    ![0, 1, 4, 4, 2, 2],
    ![1, 0, 2, 2, 4, 4],
    ![4, 2, 0, 1, 2, 3],
    ![4, 2, 1, 0, 3, 2],
    ![2, 4, 2, 3, 0, 1],
    ![2, 4, 3, 2, 1, 0]]

private def shrinkPBInt : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![
    ![0, 0,  1,  0, 1, 0],
    ![0, 0, -1,  0, 1, 0],
    ![1, 1,  0,  1, 0, 1],
    ![-1, -1, 0, 1, 0, 1],
    ![1, -1, 0, -1, 0, 1],
    ![-1, 1, 0, -1, 0, 1]]

private def shrinkPBInv4Int : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![
    ![0, 0, 1, -1, 1, -1],
    ![0, 0, 1, -1, -1, 1],
    ![2, -2, 0, 0, 0, 0],
    ![0, 0, 1, 1, -1, -1],
    ![2, 2, 0, 0, 0, 0],
    ![0, 0, 1, 1, 1, 1]]

private def shrinkBlockBInt : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![
    ![-2, 0,  0,  0, 0,  0],
    ![ 0, 0,  0,  0, 0,  0],
    ![ 0, 0, -1,  4, 0,  0],
    ![ 0, 0,  2, -4, 0,  0],
    ![ 0, 0,  0,  0, 1, 12],
    ![ 0, 0,  0,  0, 6,  6]]

private def shrinkBlockBEquiv : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 6 where
  toFun | .inl 0 => 0 | .inl 1 => 1
        | .inr (.inl 0) => 2 | .inr (.inl 1) => 3
        | .inr (.inr 0) => 4 | .inr (.inr 1) => 5
  invFun | 0 => .inl 0 | 1 => .inl 1
         | 2 => .inr (.inl 0) | 3 => .inr (.inl 1)
         | 4 => .inr (.inr 0) | 5 => .inr (.inr 1)
  left_inv x := by rcases x with i | (i | i) <;> fin_cases i <;> rfl
  right_inv y := by fin_cases y <;> rfl

private def shrinkCoreB1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, 4], ![2, -4]]

private def shrinkCoreB2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 12], ![6, 6]]

private lemma shrinkPBInv4Int_mul_self :
    shrinkPBInv4Int * shrinkPBInt = (4 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  ext i j; revert i j; decide

private lemma shrinkMatBInt_mul_PBInt :
    shrinkMatBInt * shrinkPBInt = shrinkPBInt * shrinkBlockBInt := by
  ext i j; revert i j; decide

private lemma shrinkDelVert_adj_eq_int (i j : Fin 6) :
    (if i = j then (0 : ℤ)
      else ((shrinkCollisionDeletedEdges.filter fun s ↦ i.succ ∈ s ∧ j.succ ∈ s).card : ℤ)) =
      shrinkMatBInt i j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma charpoly_conj_int_four {n : ℕ} (A P P4 B : Matrix (Fin n) (Fin n) ℤ)
    (hinv : P4 * P = (4 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) (hconj : A * P = P * B) :
    (A.map (Int.castRingHom ℝ)).charpoly = (B.map (Int.castRingHom ℝ)).charpoly := by
  let f := Int.castRingHom ℝ
  let Pinv : Matrix (Fin n) (Fin n) ℝ := (1 / 4 : ℝ) • P4.map f
  have hmul : P4.map f * P.map f = (P4 * P).map f := by simp [Matrix.map_mul]
  have hm : P4.map f * P.map f = (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hmul, hinv]
    ext i j
    simp [f, Matrix.ofNat_apply, Matrix.one_apply]
  have hP : Pinv * P.map f = 1 := by
    dsimp [Pinv]; rw [Matrix.smul_mul, hm, smul_smul]; norm_num
  have hAB : A.map f * P.map f = P.map f * B.map f := by
    simpa [Matrix.map_mul] using congrArg (Matrix.map · f) hconj
  rw [← charpoly_conj_of_left_inv hP, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc, hP, Matrix.one_mul]

private lemma shrinkDeleteVertexCounterexample_del_energy :
    energy (shrinkDeleteVertex shrinkDeleteVertexCounterexample 0) =
      2 + Real.sqrt 41 + Real.sqrt 313 := by
  let H' := shrinkDeleteVertex shrinkDeleteVertexCounterexample 0
  let _ : Fintype V(H') := Fintype.ofEquiv _ shrinkDelVertEquiv
  have hre : Matrix.reindex shrinkDelVertEquiv.symm shrinkDelVertEquiv.symm (adjMatrix H') =
      shrinkMatBInt.map (Int.castRingHom ℝ) := by
    ext i j
    change adjMatrix H' (shrinkDelVertEquiv i) (shrinkDelVertEquiv j) =
      (shrinkMatBInt i j : ℝ)
    by_cases hij : i = j
    · subst hij
      rw [adjMatrix_apply_self, ← shrinkDelVert_adj_eq_int i i]
      simp
    · rw [adjMatrix_apply_of_ne H' (shrinkDelVertEquiv.injective.ne hij),
        setDegree_of_edgeSet_coe shrinkDeleteVertexCounterexample_del_edgeSet,
        ← shrinkDelVert_adj_eq_int i j]
      simp [hij]
      congr 1
  have hblock :
      Matrix.reindex shrinkBlockBEquiv.symm shrinkBlockBEquiv.symm
        (shrinkBlockBInt.map (Int.castRingHom ℝ)) =
        Matrix.fromBlocks (Matrix.diagonal ![-2, (0 : ℝ)]) 0 0
          (Matrix.fromBlocks shrinkCoreB1 0 0 shrinkCoreB2) := by
    ext x y
    rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp [shrinkBlockBEquiv, shrinkBlockBInt, shrinkCoreB1, shrinkCoreB2, Matrix.diagonal]
  have hcp : charpoly H' =
      (Polynomial.X + Polynomial.C (2 : ℝ)) * Polynomial.X *
        shrinkCoreB1.charpoly * shrinkCoreB2.charpoly := by
    rw [charpoly_eq_adjMatrix_charpoly H', ← Matrix.charpoly_reindex shrinkDelVertEquiv.symm, hre,
      charpoly_conj_int_four _ _ _ _ shrinkPBInv4Int_mul_self shrinkMatBInt_mul_PBInt,
      ← Matrix.charpoly_reindex shrinkBlockBEquiv.symm, hblock,
      Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_zero, map_ofNat]
    ring
  have he1 : shrinkCoreB1.charpolyEnergy = Real.sqrt 41 := by
    have hdet : shrinkCoreB1.det < 0 := by
      rw [Matrix.det_fin_two]; simp [shrinkCoreB1]
    rw [Matrix.charpolyEnergy_two_by_two_of_det_lt_zero hdet, Matrix.trace_fin_two,
      Matrix.det_fin_two]
    simp [shrinkCoreB1]; norm_num
  have he2 : shrinkCoreB2.charpolyEnergy = Real.sqrt 313 := by
    have hdet : shrinkCoreB2.det < 0 := by
      rw [Matrix.det_fin_two]; simp [shrinkCoreB2]
    rw [Matrix.charpolyEnergy_two_by_two_of_det_lt_zero hdet, Matrix.trace_fin_two,
      Matrix.det_fin_two]
    simp [shrinkCoreB2]; norm_num
  have hp1 : (Polynomial.X + Polynomial.C (2 : ℝ)) * Polynomial.X ≠ 0 :=
    mul_ne_zero (Polynomial.X_add_C_ne_zero _) Polynomial.X_ne_zero
  have hp12 : shrinkCoreB1.charpoly * shrinkCoreB2.charpoly ≠ 0 :=
    mul_ne_zero shrinkCoreB1.charpoly_monic.ne_zero shrinkCoreB2.charpoly_monic.ne_zero
  rw [energy_eq_sum_abs_roots_charpoly, hcp, mul_assoc,
    Matrix.sum_abs_roots_mul hp1 hp12,
    Matrix.sum_abs_roots_mul (Polynomial.X_add_C_ne_zero _) Polynomial.X_ne_zero,
    Matrix.sum_abs_roots_mul shrinkCoreB1.charpoly_monic.ne_zero
      shrinkCoreB2.charpoly_monic.ne_zero,
    ← Matrix.charpolyEnergy_def, ← Matrix.charpolyEnergy_def, he1, he2]
  simp only [Polynomial.roots_X_add_C, Polynomial.roots_X, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num; ring

private def shrinkMatHInt : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![
    ![0, 1, 1, 0, 0, 0, 0],
    ![1, 0, 2, 4, 4, 2, 2],
    ![1, 2, 0, 2, 2, 4, 4],
    ![0, 4, 2, 0, 1, 2, 3],
    ![0, 4, 2, 1, 0, 3, 2],
    ![0, 2, 4, 2, 3, 0, 1],
    ![0, 2, 4, 3, 2, 1, 0]]

private def shrinkPHInt : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![
    ![0, 0,  0,  0, 1, 0, 0],
    ![0, 0,  1,  0, 0, 1, 0],
    ![0, 0, -1,  0, 0, 1, 0],
    ![1, 1,  0,  1, 0, 0, 1],
    ![-1, -1, 0, 1, 0, 0, 1],
    ![1, -1, 0, -1, 0, 0, 1],
    ![-1, 1, 0, -1, 0, 0, 1]]

private def shrinkPHInv4Int : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![
    ![0, 0, 0, 1, -1, 1, -1],
    ![0, 0, 0, 1, -1, -1, 1],
    ![0, 2, -2, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, -1, -1],
    ![4, 0, 0, 0, 0, 0, 0],
    ![0, 2, 2, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 1, 1]]

private def shrinkBlockHInt : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of ![
    ![-2, 0,  0,  0, 0,  0,  0],
    ![ 0, 0,  0,  0, 0,  0,  0],
    ![ 0, 0, -2,  4, 0,  0,  0],
    ![ 0, 0,  2, -4, 0,  0,  0],
    ![ 0, 0,  0,  0, 0,  2,  0],
    ![ 0, 0,  0,  0, 1,  2, 12],
    ![ 0, 0,  0,  0, 0,  6,  6]]

private def shrinkBlockHEquiv : Fin 2 ⊕ (Fin 2 ⊕ Fin 3) ≃ Fin 7 where
  toFun | .inl 0 => 0 | .inl 1 => 1
        | .inr (.inl 0) => 2 | .inr (.inl 1) => 3
        | .inr (.inr 0) => 4 | .inr (.inr 1) => 5 | .inr (.inr 2) => 6
  invFun | 0 => .inl 0 | 1 => .inl 1
         | 2 => .inr (.inl 0) | 3 => .inr (.inl 1)
         | 4 => .inr (.inr 0) | 5 => .inr (.inr 1) | 6 => .inr (.inr 2)
  left_inv x := by rcases x with i | (i | i) <;> fin_cases i <;> rfl
  right_inv y := by fin_cases y <;> rfl

private def shrinkCoreH2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2, 4], ![2, -4]]

private def shrinkCoreH3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 2, 0], ![1, 2, 12], ![0, 6, 6]]

private lemma shrinkPHInv4Int_mul_self :
    shrinkPHInv4Int * shrinkPHInt = (4 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  ext i j; revert i j; decide

private lemma shrinkMatHInt_mul_PHInt :
    shrinkMatHInt * shrinkPHInt = shrinkPHInt * shrinkBlockHInt := by
  ext i j; revert i j; decide

private lemma shrinkMatH_adj_eq_int (i j : Fin 7) :
    (if i = j then (0 : ℤ)
      else ((shrinkCollisionEdges.filter fun s ↦ i ∈ s ∧ j ∈ s).card : ℤ)) =
      shrinkMatHInt i j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma shrinkCoreH3_charpoly :
    shrinkCoreH3.charpoly =
      Polynomial.X ^ 3 - Polynomial.C (8 : ℝ) * Polynomial.X ^ 2 -
        Polynomial.C (62 : ℝ) * Polynomial.X + Polynomial.C (12 : ℝ) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    shrinkCoreH3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, map_zero, map_one, map_ofNat]
  ring

private lemma shrinkCoreH3_charpolyEnergy_lt_18 (hsplits : shrinkCoreH3.charpoly.Splits) :
    shrinkCoreH3.charpolyEnergy < 18 := by
  have hcard : shrinkCoreH3.charpoly.roots.card = 3 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, shrinkCoreH3_charpoly]
    compute_degree!
  obtain ⟨r₁, r₂, r₃, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hfac : shrinkCoreH3.charpoly =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) := by
    have h1 := hsplits.eq_prod_roots_of_monic shrinkCoreH3.charpoly_monic
    rw [hroots] at h1
    simpa [Multiset.insert_eq_cons, mul_assoc] using h1
  have hexp :
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
          (Polynomial.X - Polynomial.C r₃) =
        Polynomial.X ^ 3 - Polynomial.C (r₁ + r₂ + r₃) * Polynomial.X ^ 2 +
          Polynomial.C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * Polynomial.X -
          Polynomial.C (r₁ * r₂ * r₃) := by
    simp only [map_add, map_mul]; ring
  have hpoly := hexp.symm.trans (hfac.symm.trans shrinkCoreH3_charpoly)
  have hcoeff (k : ℕ) := congrArg (fun p : ℝ[X] ↦ p.coeff k) hpoly
  have hsum : r₁ + r₂ + r₃ = 8 := by
    have h2 := hcoeff 2
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h2
    norm_num at h2; linarith
  have hprod : r₁ * r₂ * r₃ = -12 := by
    have h0 := hcoeff 0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h0
    norm_num at h0; linarith
  have hgt_neg5 : ∀ r : ℝ, (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) = shrinkCoreH3.charpoly → r ∈ ({r₁, r₂, r₃} : Multiset ℝ) →
      -5 < r := by
    intro r _ hr
    have heval : shrinkCoreH3.charpoly.eval r = 0 := by
      rw [hfac]
      rcases (by simpa using hr : r = r₁ ∨ r = r₂ ∨ r = r₃) with rfl | rfl | rfl <;> simp
    rw [shrinkCoreH3_charpoly] at heval
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at heval
    by_contra hle; push Not at hle
    have hid : r ^ 3 - 8 * r ^ 2 - 62 * r + 12 = (r + 5) * (r ^ 2 - 13 * r + 3) - 3 := by ring
    have hsq : 0 < r ^ 2 - 13 * r + 3 := by nlinarith
    nlinarith
  have hbound : ∀ a b c : ℝ, a + b + c = 8 → a * b * c = -12 →
      -5 < a → -5 < b → -5 < c → |a| + |b| + |c| < 18 := by
    intro a b c hs hp ha5 hb5 hc5
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hc : 0 ≤ c
    · nlinarith [mul_nonneg ha (mul_nonneg hb hc)]
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_neg (lt_of_not_ge hc)]; linarith
    · rw [abs_of_nonneg ha, abs_of_neg (lt_of_not_ge hb), abs_of_nonneg hc]; linarith
    · nlinarith [mul_nonneg ha (mul_nonneg_of_nonpos_of_nonpos
        (le_of_not_ge hb) (le_of_not_ge hc))]
    · rw [abs_of_neg (lt_of_not_ge ha), abs_of_nonneg hb, abs_of_nonneg hc]; linarith
    · nlinarith [mul_nonneg hb (mul_nonneg_of_nonpos_of_nonpos
        (le_of_not_ge ha) (le_of_not_ge hc))]
    · nlinarith [mul_nonneg hc (mul_nonneg_of_nonpos_of_nonpos
        (le_of_not_ge ha) (le_of_not_ge hb))]
    · linarith
  rw [Matrix.charpolyEnergy_def, hroots]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  simpa [add_assoc] using hbound r₁ r₂ r₃ hsum hprod
    (hgt_neg5 r₁ hfac.symm (by simp))
    (hgt_neg5 r₂ hfac.symm (by simp))
    (hgt_neg5 r₃ hfac.symm (by simp))

private lemma shrinkDeleteVertexCounterexample_energy_lt_26 :
    energy shrinkDeleteVertexCounterexample < 26 := by
  let H := shrinkDeleteVertexCounterexample
  let eV : Fin 7 ≃ V(H) :=
    ⟨fun i ↦ ⟨i, Set.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let _ : Fintype V(H) := Fintype.ofEquiv _ eV
  have hre : Matrix.reindex eV.symm eV.symm (adjMatrix H) =
      shrinkMatHInt.map (Int.castRingHom ℝ) := by
    ext i j
    change adjMatrix H (eV i) (eV j) = (shrinkMatHInt i j : ℝ)
    by_cases hij : i = j
    · subst hij
      rw [adjMatrix_apply_self, ← shrinkMatH_adj_eq_int i i]
      simp
    · rw [adjMatrix_apply_of_ne H (eV.injective.ne hij),
        setDegree_of_edgeSet_coe shrinkDeleteVertexCounterexample_edgeSet_eq,
        ← shrinkMatH_adj_eq_int i j]
      simp [hij, eV]
  have hblock :
      Matrix.reindex shrinkBlockHEquiv.symm shrinkBlockHEquiv.symm
        (shrinkBlockHInt.map (Int.castRingHom ℝ)) =
        Matrix.fromBlocks (Matrix.diagonal ![-2, (0 : ℝ)]) 0 0
          (Matrix.fromBlocks shrinkCoreH2 0 0 shrinkCoreH3) := by
    ext x y
    rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp [shrinkBlockHEquiv, shrinkBlockHInt, shrinkCoreH2, shrinkCoreH3, Matrix.diagonal]
  have hcpH2 : shrinkCoreH2.charpoly = Polynomial.X * (Polynomial.X + Polynomial.C (6 : ℝ)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      shrinkCoreH2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      map_neg, map_ofNat]
    ring
  have heH2 : shrinkCoreH2.charpolyEnergy = 6 := by
    rw [Matrix.charpolyEnergy_def, hcpH2,
      Matrix.sum_abs_roots_mul Polynomial.X_ne_zero (Polynomial.X_add_C_ne_zero _),
      Polynomial.roots_X, Polynomial.roots_X_add_C]
    norm_num
  have hcp : charpoly H =
      (Polynomial.X + Polynomial.C (2 : ℝ)) * Polynomial.X *
        shrinkCoreH2.charpoly * shrinkCoreH3.charpoly := by
    rw [charpoly_eq_adjMatrix_charpoly H, ← Matrix.charpoly_reindex eV.symm, hre,
      charpoly_conj_int_four _ _ _ _ shrinkPHInv4Int_mul_self shrinkMatHInt_mul_PHInt,
      ← Matrix.charpoly_reindex shrinkBlockHEquiv.symm, hblock,
      Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_zero, map_ofNat]
    ring
  have hsplitsH : (charpoly H).Splits := by
    rw [charpoly_eq_prod_adjEigenvalues]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  have hp1 : (Polynomial.X + Polynomial.C (2 : ℝ)) * Polynomial.X ≠ 0 :=
    mul_ne_zero (Polynomial.X_add_C_ne_zero _) Polynomial.X_ne_zero
  have hp23 : shrinkCoreH2.charpoly * shrinkCoreH3.charpoly ≠ 0 :=
    mul_ne_zero shrinkCoreH2.charpoly_monic.ne_zero shrinkCoreH3.charpoly_monic.ne_zero
  have hsplits3 : shrinkCoreH3.charpoly.Splits := by
    rw [hcp, mul_assoc] at hsplitsH
    exact hsplitsH.of_dvd (mul_ne_zero hp1 hp23)
      ⟨(Polynomial.X + Polynomial.C 2) * Polynomial.X * shrinkCoreH2.charpoly, by ring⟩
  have he_eq : energy H = 8 + shrinkCoreH3.charpolyEnergy := by
    rw [energy_eq_sum_abs_roots_charpoly, hcp, mul_assoc,
      Matrix.sum_abs_roots_mul hp1 hp23,
      Matrix.sum_abs_roots_mul (Polynomial.X_add_C_ne_zero _) Polynomial.X_ne_zero,
      Matrix.sum_abs_roots_mul shrinkCoreH2.charpoly_monic.ne_zero
        shrinkCoreH3.charpoly_monic.ne_zero,
      ← Matrix.charpolyEnergy_def, ← Matrix.charpolyEnergy_def, heH2]
    simp only [Polynomial.roots_X_add_C, Polynomial.roots_X, Multiset.map_singleton,
      Multiset.sum_singleton]
    norm_num; ring
  linarith [shrinkCoreH3_charpolyEnergy_lt_18 hsplits3]

/-- Disproof of set-union vertex-deletion energy monotonicity `E(H - v) ≤ E(H)` on general
non-uniform simple hypergraphs (Theorem 10 under Definition 5.1 without edge-collision
deduplication guard), witnessed on `shrinkDeleteVertexCounterexample` at vertex `0` where
`E(H) < 26 < 2 + √41 + √313 = E(shrinkDeleteVertex H 0)`. -/
theorem not_forall_shrinkDeleteVertex_energy_le :
    ¬ ∀ (n : ℕ) (H : Hypergraph (Fin n)), (∀ e ∈ E(H), 2 ≤ e.ncard) →
      ∀ v ∈ V(H), energy (shrinkDeleteVertex H v) ≤ energy H := by
  intro hall
  have hle := hall 7 shrinkDeleteVertexCounterexample
    shrinkDeleteVertexCounterexample_ncard_ge_two 0 (Set.mem_univ 0)
  have h1 : (6.4 : ℝ) < Real.sqrt 41 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6.4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : (17.6 : ℝ) < Real.sqrt 313 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17.6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [shrinkDeleteVertexCounterexample_del_energy,
    shrinkDeleteVertexCounterexample_energy_lt_26]

end ShrinkDeleteVertexCounterexample

end Hypergraph

end Papers.arxiv_2106_07042
