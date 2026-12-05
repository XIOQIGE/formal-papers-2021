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

public import Papers.arxiv_2106_07042.DeletionWitnesses
public import Papers.arxiv_2106_07042.Division

/-!
# Edge-Division Energy Trichotomy: Strict Decrease, Strict Increase, and Exact Equality

Formalizes the three edge-division energy phenomena concluding Section 6 ("Edge division") of
Cardoso, Del-Vecchio, Portugal, and Trevisan, *Adjacency energy of hypergraphs*
(`arXiv:2106.07042v1`), under standard Lean axioms, establishing that outside weak-cut hypotheses
dividing a hyperedge can strictly decrease, strictly increase, or preserve adjacency energy:
1. **Strict decrease on every division of every edge**: `Hypergraph.completeUniform 5 4` (`K_5^4`)
   has adjacency energy `24`, while any single-edge division reduces its energy (`7 + √193 < 24` on
   `2 + 2` splits and `< 24` on `1 + 3` / `3 + 1` splits).
2. **Strict increase on every division of every edge**: the complete `4`-uniform `4`-partite
   hypergraph `Hypergraph.completeQuadripartiteFour` (`K_{2,2,2,2}^4`) has adjacency energy `48`,
   while any single-edge division strictly increases its energy (`48 < E(K_{2,2,2,2}^4 ◁ e)`).
3. **Exact equality on dividing a bridge `2`-edge**: dividing any cardinality-`2` hyperedge `e` into
   singletons preserves both the characteristic polynomial and the adjacency energy relative to
   `H - e`, so dividing the bridge `2`-edge `{Sum.inl 0, Sum.inr 0}` of
   `Hypergraph.bridgedTwoCompleteFiveThree` leaves its adjacency energy strictly invariant.

## Main declarations

- **Phenomenon 1 — strict decrease on `K_5^4`**:
  `Hypergraph.completeUniform_five_four_energy`,
  `Hypergraph.completeUniform_five_four_divideEdge_two_two_energy`,
  `Hypergraph.completeUniform_five_four_divideEdge_energy_lt`.
- **Phenomenon 2 — strict increase on `K_{2,2,2,2}^4`**:
  `Hypergraph.completeQuadripartiteFour`,
  `Hypergraph.completeQuadripartiteFour_vertexSet`,
  `Hypergraph.mem_completeQuadripartiteFour_edgeSet_iff`,
  `Hypergraph.completeQuadripartiteFour_energy`,
  `Hypergraph.completeQuadripartiteFour_energy_lt_divideEdge_energy`.
- **Phenomenon 3 — `2`-edge division-deletion equivalence & bridge invariance**:
  `Hypergraph.divideEdge_pair_charpoly_eq_deleteEdge_charpoly`,
  `Hypergraph.divideEdge_pair_energy_eq_deleteEdge_energy`,
  `Hypergraph.isSingleEdgeDivision_bridgedTwoCompleteFiveThree_zero`,
  `Hypergraph.bridgedTwoCompleteFiveThree_energy_eq_divideEdge_zero`.

## Source correspondence

`Energia_hipergrafos.tex`, `\label{division}` (ll. 686–714):
- Item (1) (`E(H) > E(H ◁ e)` on every division of every edge of `K_5^4`, ll. 689–696):
  `Hypergraph.completeUniform_five_four_energy`,
  `Hypergraph.completeUniform_five_four_divideEdge_two_two_energy`,
  `Hypergraph.completeUniform_five_four_divideEdge_energy_lt`.
- Item (2) (`E(H) < E(H ◁ e)` on every division of every edge of `K_{2,2,2,2}^4`, ll. 697–708):
  `Hypergraph.completeQuadripartiteFour`, `Hypergraph.completeQuadripartiteFour_energy`,
  `Hypergraph.completeQuadripartiteFour_energy_lt_divideEdge_energy`.
- Item (3) (`E(H) = E(H ◁ e)` via `A(H ◁ e) = A(H - e)` on `2`-edges and `\label{ExAresta}` (3),
  ll. 709–714): `Hypergraph.divideEdge_pair_charpoly_eq_deleteEdge_charpoly`,
  `Hypergraph.divideEdge_pair_energy_eq_deleteEdge_energy`,
  `Hypergraph.isSingleEdgeDivision_bridgedTwoCompleteFiveThree_zero`,
  `Hypergraph.bridgedTwoCompleteFiveThree_energy_eq_divideEdge_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial _root_.Matrix Kronecker

namespace Hypergraph

open _root_.Hypergraph

section ThreePhenomena

private lemma charpoly_eq_of_mul_inv_fin {m : ℕ} {A P Q B : Matrix (Fin m) (Fin m) ℝ}
    (hPQ : P * Q = 1) (hAP : A * P = P * B) : A.charpoly = B.charpoly :=
  Matrix.charpoly_eq_of_mul_eq_mul (fun h0 ↦ by
    have h1 := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; norm_num at h1) hAP

private lemma finset_card_four_pair_mem {i j : Fin 5} (hij : i ≠ j) :
    (Finset.univ.filter fun s : Finset (Fin 5) ↦ s.card = 4 ∧ i ∈ s ∧ j ∈ s).card = 3 := by
  revert i j; decide

/-! ### 1. Strict Decrease Under Every Division of Every Edge (`K_5^4`) -/

private lemma completeUniform_five_four_setDegree_eq {i j : Fin 5} (hij : i ≠ j) :
    setDegree (completeUniform 5 4) {i, j} = 3 := by
  have hset : {s ∈ E(completeUniform 5 4) | ({i, j} : Set (Fin 5)) ⊆ s} =
      (fun s : Finset (Fin 5) ↦ (s : Set (Fin 5))) ''
        ↑(Finset.univ.filter fun s : Finset (Fin 5) ↦ s.card = 4 ∧ i ∈ s ∧ j ∈ s) := by
    ext s; simp only [mem_completeUniform_edgeSet_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hc, hi, hj⟩ ↦ ⟨(Set.toFinite s).toFinset,
      ⟨by rw [← Set.ncard_eq_toFinset_card s (Set.toFinite s), hc],
        (Set.toFinite s).mem_toFinset.mpr hi, (Set.toFinite s).mem_toFinset.mpr hj⟩,
      (Set.toFinite s).coe_toFinset⟩,
      fun ⟨fs, ⟨hc, hi, hj⟩, hs⟩ ↦ hs ▸ ⟨by rw [Set.ncard_coe_finset, hc], hi, hj⟩⟩
  rw [setDegree_def, hset, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]
  exact finset_card_four_pair_mem hij

/-- Energy of `completeUniform 5 4`: `energy (completeUniform 5 4) = 24`. -/
theorem completeUniform_five_four_energy : energy (completeUniform 5 4) = 24 := by
  let _ : Fintype V(completeUniform 5 4) := Set.fintypeUniv
  let e : V(completeUniform 5 4) ≃ Fin 5 :=
    ⟨fun x ↦ x.1, fun x ↦ ⟨x, Set.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hre : Matrix.reindex e e (adjMatrix (completeUniform 5 4)) =
      (3 : ℝ) • (Matrix.vecMulVec (fun _ : Fin 5 ↦ (1 : ℝ)) (fun _ : Fin 5 ↦ (1 : ℝ)) -
        Matrix.scalar (Fin 5) 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply_self (completeUniform 5 4)]
      simp [Matrix.vecMulVec_apply, Matrix.scalar_apply]
    · have hij' : e.symm i ≠ e.symm j := fun h ↦ hij (e.symm.injective h)
      rw [Matrix.reindex_apply, Matrix.submatrix_apply,
        adjMatrix_apply_of_ne (completeUniform 5 4) hij']
      change (setDegree (completeUniform 5 4) {i, j} : ℝ) = _
      rw [completeUniform_five_four_setDegree_eq hij]
      simp [hij, Matrix.vecMulVec_apply, Matrix.scalar_apply]
  have hcp : charpoly (completeUniform 5 4) =
      (Polynomial.X - Polynomial.C 12) * (Polynomial.X + Polynomial.C 3) ^ 4 := by
    rw [charpoly_eq_adjMatrix_charpoly (completeUniform 5 4),
      ← Matrix.charpoly_reindex e (adjMatrix (completeUniform 5 4)), hre]
    have hsm : (3 : ℝ) • (Matrix.vecMulVec (fun _ : Fin 5 ↦ (1 : ℝ)) (fun _ : Fin 5 ↦ (1 : ℝ)) -
        Matrix.scalar (Fin 5) 1) =
        Matrix.vecMulVec (fun _ : Fin 5 ↦ (3 : ℝ)) (fun _ : Fin 5 ↦ (1 : ℝ)) -
          Matrix.scalar (Fin 5) 3 := by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.vecMulVec_apply, Matrix.scalar_apply]
    rw [hsm, Matrix.charpoly_sub_scalar, Matrix.charpoly_vecMulVec, Fintype.card_fin,
      show ((fun _ : Fin 5 ↦ (3 : ℝ)) ⬝ᵥ (fun _ : Fin 5 ↦ (1 : ℝ))) = 15 by
        simp [dotProduct]; norm_num,
      Polynomial.smul_eq_C_mul]
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.X_comp,
      Polynomial.C_comp]
    rw [show (Polynomial.C (3 : ℝ) : ℝ[X]) = Polynomial.C 3 from rfl,
      show (Polynomial.C (15 : ℝ) : ℝ[X]) = Polynomial.C 15 from rfl]
    have h15 : (Polynomial.C 15 : ℝ[X]) = Polynomial.C 12 + Polynomial.C 3 := by
      rw [← map_add]; norm_num
    rw [h15]; ring
  rw [energy_eq_charpolyEnergy_adjMatrix (completeUniform 5 4),
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul (Polynomial.X_sub_C_ne_zero 12)
      (pow_ne_zero 4 (Polynomial.monic_X_add_C 3).ne_zero)
      ((charpoly_eq_adjMatrix_charpoly (completeUniform 5 4)).symm.trans hcp),
    Polynomial.roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton,
    Matrix.sum_map_abs_roots_X_add_C_pow]
  norm_num

private def k54Model22 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 3, 2, 2, 3], ![3, 0, 2, 2, 3], ![2, 2, 0, 3, 3], ![2, 2, 3, 0, 3],
    ![3, 3, 3, 3, 0]]

private def k54Model13 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 2, 2, 2, 3], ![2, 0, 3, 3, 3], ![2, 3, 0, 3, 3], ![2, 3, 3, 0, 3],
    ![3, 3, 3, 3, 0]]

private lemma k54Model22_energy : Matrix.nuclearNorm k54Model22 = 7 + Real.sqrt 193 := by
  have hsym : k54Model22.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [k54Model22]
  let P : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![1, 0, 1, 1, 0], ![-1, 0, 1, 1, 0], ![0, 1, -1, 1, 0], ![0, -1, -1, 1, 0],
      ![0, 0, 0, 0, 1]]
  let Q : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![1/2, -1/2, 0, 0, 0], ![0, 0, 1/2, -1/2, 0], ![1/4, 1/4, -1/4, -1/4, 0],
      ![1/4, 1/4, 1/4, 1/4, 0], ![0, 0, 0, 0, 1]]
  let B3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-3, -3, -1]
  let B2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![7, 3], ![12, 0]]
  let B5 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![-3, 0, 0, 0, 0], ![0, -3, 0, 0, 0], ![0, 0, -1, 0, 0], ![0, 0, 0, 7, 3],
      ![0, 0, 0, 12, 0]]
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hAP : k54Model22 * P = P * B5 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [k54Model22, P, B5, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hB5 : B5 = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B3 0 0 B2) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hcp : k54Model22.charpoly =
      ((Polynomial.X + Polynomial.C 3) ^ 2 * (Polynomial.X + Polynomial.C 1)) * B2.charpoly := by
    rw [charpoly_eq_of_mul_inv_fin hPQ hAP, hB5, Matrix.charpoly_reindex,
      Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, map_neg, sub_neg_eq_add]
    ring
  have hdet2 : B2.det < 0 := by rw [Matrix.det_fin_two]; norm_num [B2]
  have htr2 : B2.trace = 7 := by simp [B2, Matrix.trace_fin_two]
  have he2 : B2.charpolyEnergy = Real.sqrt 193 := by
    rw [Matrix.charpolyEnergy_two_by_two_of_det_lt_zero hdet2, htr2, Matrix.det_fin_two]
    norm_num [B2]
  rw [hsym.nuclearNorm_eq_sum_abs_eigenvalues,
    ← (Matrix.isHermitian_iff_isSymm.mpr hsym).energy_def,
    (Matrix.isHermitian_iff_isSymm.mpr hsym).energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul
      (mul_ne_zero (pow_ne_zero 2 (Polynomial.monic_X_add_C 3).ne_zero)
        (Polynomial.monic_X_add_C 1).ne_zero) B2.charpoly_monic.ne_zero hcp,
    Matrix.sum_abs_roots_mul (pow_ne_zero 2 (Polynomial.monic_X_add_C 3).ne_zero)
      (Polynomial.monic_X_add_C 1).ne_zero,
    Matrix.sum_map_abs_roots_X_add_C_pow,
    show (Polynomial.X + Polynomial.C (1 : ℝ)) = Polynomial.X - Polynomial.C (-1 : ℝ) by
      simp [sub_neg_eq_add],
    Polynomial.roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton,
    ← Matrix.charpolyEnergy_def, he2]
  norm_num

private lemma k54Model13_energy_lt : Matrix.nuclearNorm k54Model13 < 24 := by
  have hsym : k54Model13.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [k54Model13]
  have hH : k54Model13.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsym
  let P : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![0, 0, 1, 0, 0], ![1, 1, 0, 1, 0], ![-1, 0, 0, 1, 0], ![0, -1, 0, 1, 0],
      ![0, 0, 0, 0, 1]]
  let Q : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![0, 1/3, -2/3, 1/3, 0], ![0, 1/3, 1/3, -2/3, 0], ![1, 0, 0, 0, 0],
      ![0, 1/3, 1/3, 1/3, 0], ![0, 0, 0, 0, 1]]
  let B2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-3, -3]
  let B3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 6, 3], ![2, 6, 3], ![3, 9, 0]]
  let B5 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![-3, 0, 0, 0, 0], ![0, -3, 0, 0, 0], ![0, 0, 0, 6, 3], ![0, 0, 2, 6, 3],
      ![0, 0, 3, 9, 0]]
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hAP : k54Model13 * P = P * B5 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [k54Model13, P, B5, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hB5 : B5 = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B2 0 0 B3) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hcp3 : B3.charpoly =
      Polynomial.X ^ 3 - Polynomial.C 6 * Polynomial.X ^ 2 - Polynomial.C 48 * Polynomial.X -
        Polynomial.C 54 := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
      B3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      map_zero, sub_zero, neg_mul, mul_neg, sub_neg_eq_add]
    have h48 : Polynomial.C (6 : ℝ) * Polynomial.C 2 + Polynomial.C 3 * Polynomial.C 9 +
        Polynomial.C 3 * Polynomial.C 3 = Polynomial.C 48 := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]; norm_num
    have h6 : Polynomial.C (6 : ℝ) * Polynomial.C 3 ^ 2 = Polynomial.C 54 := by
      rw [← map_pow, ← map_mul]; norm_num
    have h329 : Polynomial.C (3 : ℝ) * Polynomial.C 2 * Polynomial.C 9 = Polynomial.C 54 := by
      rw [← map_mul, ← map_mul]; norm_num
    rw [h6] at *; linear_combination -Polynomial.X * h48 - h329
  have hcp : k54Model13.charpoly = (Polynomial.X + Polynomial.C 3) ^ 2 * B3.charpoly := by
    rw [charpoly_eq_of_mul_inv_fin hPQ hAP, hB5, Matrix.charpoly_reindex,
      Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, sub_neg_eq_add]
    ring
  have hsplits5 : k54Model13.charpoly.Splits := by
    rw [hH.charpoly_eq]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  have hsplits3 : B3.charpoly.Splits := by
    rw [hcp] at hsplits5
    exact hsplits5.of_dvd (mul_ne_zero (pow_ne_zero 2 (Polynomial.monic_X_add_C 3).ne_zero)
      B3.charpoly_monic.ne_zero) (dvd_mul_left _ _)
  have hcard3 : B3.charpoly.roots.card = 3 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits3, hcp3]; compute_degree!
  obtain ⟨r₁, r₂, r₃, hroots⟩ := Multiset.card_eq_three.mp hcard3
  have hfac : B3.charpoly =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) := by
    have h1 := hsplits3.eq_prod_roots_of_monic B3.charpoly_monic
    rw [hroots] at h1
    simpa [Multiset.insert_eq_cons, mul_assoc] using h1
  have hexp :
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
          (Polynomial.X - Polynomial.C r₃) =
        Polynomial.X ^ 3 - Polynomial.C (r₁ + r₂ + r₃) * Polynomial.X ^ 2 +
          Polynomial.C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * Polynomial.X -
          Polynomial.C (r₁ * r₂ * r₃) := by
    simp only [map_add, map_mul]; ring
  have hpoly := hexp.symm.trans (hfac.symm.trans hcp3)
  have hcoeff (k : ℕ) := congrArg (fun p : ℝ[X] ↦ p.coeff k) hpoly
  have hvieta : r₁ + r₂ + r₃ = 6 ∧ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = -48 ∧ r₁ * r₂ * r₃ = 54 := by
    have h2 := hcoeff 2; have h1 := hcoeff 1; have h0 := hcoeff 0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h2 h1 h0
    norm_num at h2 h1 h0; exact ⟨by linarith, by linarith, by linarith⟩
  have hroot_lt : ∀ r, r ∈ ({r₁, r₂, r₃} : Multiset ℝ) → r < 12 := fun r hr ↦ by
    by_contra h12; push Not at h12
    have heval : B3.charpoly.eval r = 0 := by
      rw [hfac]; rcases (by simpa using hr : r = r₁ ∨ r = r₂ ∨ r = r₃) with rfl | rfl | rfl <;> simp
    have hpos : 0 < B3.charpoly.eval r := by
      rw [hcp3]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]; nlinarith [sq_nonneg r]
    linarith
  have he3 : B3.charpolyEnergy < 18 := by
    have hne0 : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    have key : ∀ a b c : ℝ, 0 < a → b < 0 → c < 0 → a < 12 → a + b + c = 6 →
        |a| + |b| + |c| < 18 := fun a b c ha hb hc ha12 hsum ↦ by
      rw [abs_of_pos ha, abs_of_neg hb, abs_of_neg hc]; linarith
    rw [Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul hne0 (Polynomial.X_sub_C_ne_zero _) hfac,
      Matrix.sum_abs_roots_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.map_singleton, Multiset.map_singleton, Multiset.map_singleton,
      Multiset.sum_singleton, Multiset.sum_singleton, Multiset.sum_singleton]
    rcases le_or_gt r₁ 0 with h1 | h1 <;> rcases le_or_gt r₂ 0 with h2 | h2 <;>
      rcases le_or_gt r₃ 0 with h3 | h3
    · have : r₁ * r₂ * r₃ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h1 h2) h3
      linarith [hvieta.2.2]
    · have h1n : r₁ < 0 := h1.lt_of_ne fun h0 ↦ by simp [h0] at hvieta
      have h2n : r₂ < 0 := h2.lt_of_ne fun h0 ↦ by simp [h0] at hvieta
      have := key r₃ r₁ r₂ h3 h1n h2n (hroot_lt r₃ (by simp)) (by linarith [hvieta.1]); linarith
    · have h1n : r₁ < 0 := h1.lt_of_ne fun h0 ↦ by simp [h0] at hvieta
      have h3n : r₃ < 0 := h3.lt_of_ne fun h0 ↦ by simp [h0] at hvieta
      have := key r₂ r₁ r₃ h2 h1n h3n (hroot_lt r₂ (by simp)) (by linarith [hvieta.1]); linarith
    · nlinarith [hvieta.2.1, mul_nonpos_of_nonpos_of_nonneg h1 (mul_pos h2 h3).le]
    · have h2n : r₂ < 0 := h2.lt_of_ne fun h0 ↦ by simp [h0] at hvieta
      have h3n : r₃ < 0 := h3.lt_of_ne fun h0 ↦ by simp [h0] at hvieta
      exact key r₁ r₂ r₃ h1 h2n h3n (hroot_lt r₁ (by simp)) hvieta.1
    · nlinarith [hvieta.2.1, mul_nonpos_of_nonpos_of_nonneg h2 (mul_pos h1 h3).le]
    · nlinarith [hvieta.2.1, mul_nonpos_of_nonpos_of_nonneg h3 (mul_pos h1 h2).le]
    · nlinarith [hvieta.2.1]
  rw [hsym.nuclearNorm_eq_sum_abs_eigenvalues,
    ← (Matrix.isHermitian_iff_isSymm.mpr hsym).energy_def,
    (Matrix.isHermitian_iff_isSymm.mpr hsym).energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_eq_add_of_charpoly_eq_mul
      (pow_ne_zero 2 (Polynomial.monic_X_add_C 3).ne_zero) B3.charpoly_monic.ne_zero hcp,
    Matrix.sum_map_abs_roots_X_add_C_pow, ← Matrix.charpolyEnergy_def]
  norm_num; linarith

private lemma completeUniform_five_four_divideEdge_reindex
    {e e' e'' : Set (Fin 5)}
    (hdiv : IsSingleEdgeDivision (completeUniform 5 4) e e' e'')
    (hV : V(completeUniform 5 4).Finite := Set.toFinite _) :
    (e'.ncard = 2 ∧ e''.ncard = 2 →
      ∃ eqv : Fin 5 ≃ (divideEdge (completeUniform 5 4) hV e e' e'').verts,
        (MultiHypergraph.adjMatrix
          (divideEdge (completeUniform 5 4) hV e e' e'')).submatrix eqv eqv =
          k54Model22) ∧
    (e'.ncard = 1 ∧ e''.ncard = 3 →
      ∃ eqv : Fin 5 ≃ (divideEdge (completeUniform 5 4) hV e e' e'').verts,
        (MultiHypergraph.adjMatrix
          (divideEdge (completeUniform 5 4) hV e e' e'')).submatrix eqv eqv =
          k54Model13) := by
  classical
  let M := divideEdge (completeUniform 5 4) hV e e' e''
  have he4 : e.ncard = 4 := mem_completeUniform_edgeSet_iff.mp hdiv.1
  have hec_card : eᶜ.ncard = 1 := by
    have h := Set.ncard_add_ncard_compl e
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, he4] at h; omega
  obtain ⟨w, hwc⟩ := Set.ncard_eq_one.mp hec_card
  have hw_not_e : w ∉ e := by
    have hw_mem : w ∈ eᶜ := by rw [hwc]; exact Set.mem_singleton w
    exact hw_mem
  have hadj_rule : ∀ (x y : Fin 5), x ≠ y →
      MultiHypergraph.adjMatrix M ⟨x, hV.mem_toFinset.mpr (Set.mem_univ x)⟩
        ⟨y, hV.mem_toFinset.mpr (Set.mem_univ y)⟩ =
        if (x ∈ e' ∧ y ∈ e'') ∨ (x ∈ e'' ∧ y ∈ e') then 2 else 3 := fun x y hxy ↦ by
    have hxy' : (⟨x, hV.mem_toFinset.mpr (Set.mem_univ x)⟩ : M.verts) ≠
        ⟨y, hV.mem_toFinset.mpr (Set.mem_univ y)⟩ := fun h ↦ hxy (Subtype.mk.inj h)
    rw [MultiHypergraph.adjMatrix_apply_of_ne M hxy']
    have hdeg := hdiv.setDegree_eq_divideEdge_add hV x y
    rw [completeUniform_five_four_setDegree_eq hxy] at hdeg
    by_cases hcr : (x ∈ e' ∧ y ∈ e'') ∨ (x ∈ e'' ∧ y ∈ e')
    · simp only [ite_eq_left hcr] at hdeg ⊢
      have hm : MultiHypergraph.setDegree M {x, y} = 2 := by
        have h3 : (3 : ℕ) = MultiHypergraph.setDegree M {x, y} + 1 := hdeg
        omega
      rw [hm]; norm_num
    · simp only [ite_eq_right hcr, add_zero] at hdeg ⊢
      rw [← hdeg]; norm_num
  have hnot_e' : ∀ x ∈ e'', x ∉ e' := fun x hx h ↦ Set.disjoint_left.mp hdiv.2.2.2.1 h hx
  have hnot_e'' : ∀ x ∈ e', x ∉ e'' := fun x hx h ↦ Set.disjoint_left.mp hdiv.2.2.2.1 hx h
  have hw_not1 : w ∉ e' := fun h ↦ hw_not_e (hdiv.2.2.2.2 ▸ Set.mem_union_left _ h)
  have hw_not2 : w ∉ e'' := fun h ↦ hw_not_e (hdiv.2.2.2.2 ▸ Set.mem_union_right _ h)
  have card_coe_eq : ∀ {s : Set (Fin 5)} {k : ℕ}, s.ncard = k → Fintype.card ↥s = k :=
    fun {s k} hk ↦ by
      rw [← hk, Set.ncard_eq_toFinset_card s (Set.toFinite s)]
      exact (Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Set.toFinite s).mem_toFinset.mpr x.2⟩,
        fun x ↦ ⟨x.1, (Set.toFinite s).mem_toFinset.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
        (Fintype.card_coe _)
  constructor
  · rintro ⟨hc1, hc2⟩
    let eq1 : Fin 2 ≃ ↥e' := (Fintype.equivFinOfCardEq (card_coe_eq hc1)).symm
    let eq2 : Fin 2 ≃ ↥e'' := (Fintype.equivFinOfCardEq (card_coe_eq hc2)).symm
    let f : Fin 5 → Fin 5 := ![ (eq1 0).1, (eq1 1).1, (eq2 0).1, (eq2 1).1, w ]
    have hf_inj : Function.Injective f := by
      have hd12 : ∀ a b, (eq1 a).1 ≠ (eq2 b).1 := fun a b h ↦
        Set.disjoint_left.mp hdiv.2.2.2.1 (eq1 a).2 (h ▸ (eq2 b).2)
      have hd1w : ∀ a, (eq1 a).1 ≠ w := fun a h ↦
        hw_not_e (hdiv.2.2.2.2 ▸ Set.mem_union_left _ (h ▸ (eq1 a).2))
      have hd2w : ∀ b, (eq2 b).1 ≠ w := fun b h ↦
        hw_not_e (hdiv.2.2.2.2 ▸ Set.mem_union_right _ (h ▸ (eq2 b).2))
      intro i j hij; fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals first
        | rfl
        | exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (eq1.injective (Subtype.ext hij)))
        | exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (eq1.injective (Subtype.ext hij)))
        | exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (eq2.injective (Subtype.ext hij)))
        | exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (eq2.injective (Subtype.ext hij)))
        | exact False.elim (hd12 _ _ hij) | exact False.elim (hd12 _ _ hij.symm)
        | exact False.elim (hd1w _ hij) | exact False.elim (hd1w _ hij.symm)
        | exact False.elim (hd2w _ hij) | exact False.elim (hd2w _ hij.symm)
    let e5 : Fin 5 ≃ Fin 5 :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    let eqv : Fin 5 ≃ M.verts := e5.trans ⟨fun x ↦ ⟨x, hV.mem_toFinset.mpr (Set.mem_univ x)⟩,
      fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨eqv, ?_⟩
    have heqv_mem1 : ∀ i : Fin 5, (eqv i).1 ∈ e' ↔ i = 0 ∨ i = 1 := fun i ↦ by
      fin_cases i <;> simp [eqv, e5, f, (eq1 0).2, (eq1 1).2, hnot_e' _ (eq2 0).2,
        hnot_e' _ (eq2 1).2, hw_not1]
    have heqv_mem2 : ∀ i : Fin 5, (eqv i).1 ∈ e'' ↔ i = 2 ∨ i = 3 := fun i ↦ by
      fin_cases i <;> simp [eqv, e5, f, (eq2 0).2, (eq2 1).2, hnot_e'' _ (eq1 0).2,
        hnot_e'' _ (eq1 1).2, hw_not2]
    ext i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.submatrix_apply, MultiHypergraph.adjMatrix_apply_self M]
      fin_cases i <;> simp [k54Model22]
    · have hij' : (eqv i).1 ≠ (eqv j).1 := fun h ↦ hij (eqv.injective (Subtype.ext h))
      rw [Matrix.submatrix_apply]
      change MultiHypergraph.adjMatrix M ⟨(eqv i).1, _⟩ ⟨(eqv j).1, _⟩ = k54Model22 i j
      rw [hadj_rule _ _ hij', heqv_mem1 i, heqv_mem1 j, heqv_mem2 i, heqv_mem2 j]
      fin_cases i <;> fin_cases j <;> simp [k54Model22] at hij ⊢
  · rintro ⟨hc1, hc2⟩
    obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hc1
    let eq2 : Fin 3 ≃ ↥e'' := (Fintype.equivFinOfCardEq (card_coe_eq hc2)).symm
    let f : Fin 5 → Fin 5 := ![ u, (eq2 0).1, (eq2 1).1, (eq2 2).1, w ]
    have hf_inj : Function.Injective f := by
      have hu_mem : u ∈ e' := hu ▸ Set.mem_singleton u
      have hd12 : ∀ b, u ≠ (eq2 b).1 := fun b h ↦
        Set.disjoint_left.mp hdiv.2.2.2.1 hu_mem (h ▸ (eq2 b).2)
      have hduw : u ≠ w := fun h ↦ hw_not_e (hdiv.2.2.2.2 ▸ Set.mem_union_left _ (h ▸ hu_mem))
      have hd2w : ∀ b, (eq2 b).1 ≠ w := fun b h ↦
        hw_not_e (hdiv.2.2.2.2 ▸ Set.mem_union_right _ (h ▸ (eq2 b).2))
      intro i j hij; fin_cases i <;> fin_cases j <;> simp only [f] at hij
      all_goals first
        | rfl
        | exact False.elim (hd12 _ hij) | exact False.elim (hd12 _ hij.symm)
        | exact False.elim (hduw hij) | exact False.elim (hduw hij.symm)
        | exact False.elim (hd2w _ hij) | exact False.elim (hd2w _ hij.symm)
        | exact False.elim ((by decide : (0 : Fin 3) ≠ 1) (eq2.injective (Subtype.ext hij)))
        | exact False.elim ((by decide : (0 : Fin 3) ≠ 2) (eq2.injective (Subtype.ext hij)))
        | exact False.elim ((by decide : (1 : Fin 3) ≠ 0) (eq2.injective (Subtype.ext hij)))
        | exact False.elim ((by decide : (1 : Fin 3) ≠ 2) (eq2.injective (Subtype.ext hij)))
        | exact False.elim ((by decide : (2 : Fin 3) ≠ 0) (eq2.injective (Subtype.ext hij)))
        | exact False.elim ((by decide : (2 : Fin 3) ≠ 1) (eq2.injective (Subtype.ext hij)))
    let e5 : Fin 5 ≃ Fin 5 :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    let eqv : Fin 5 ≃ M.verts := e5.trans ⟨fun x ↦ ⟨x, hV.mem_toFinset.mpr (Set.mem_univ x)⟩,
      fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨eqv, ?_⟩
    have hu_mem : u ∈ e' := hu ▸ Set.mem_singleton u
    have hnot_e''u : u ∉ e'' := fun h ↦ Set.disjoint_left.mp hdiv.2.2.2.1 hu_mem h
    have heqv_mem1 : ∀ i : Fin 5, (eqv i).1 ∈ e' ↔ i = 0 := fun i ↦ by
      fin_cases i <;> simp [eqv, e5, f, hu_mem, hnot_e' _ (eq2 0).2, hnot_e' _ (eq2 1).2,
        hnot_e' _ (eq2 2).2, hw_not1]
    have heqv_mem2 : ∀ i : Fin 5, (eqv i).1 ∈ e'' ↔ i = 1 ∨ i = 2 ∨ i = 3 := fun i ↦ by
      fin_cases i <;> simp [eqv, e5, f, (eq2 0).2, (eq2 1).2, (eq2 2).2, hnot_e''u, hw_not2]
    ext i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.submatrix_apply, MultiHypergraph.adjMatrix_apply_self M]
      fin_cases i <;> simp [k54Model13]
    · have hij' : (eqv i).1 ≠ (eqv j).1 := fun h ↦ hij (eqv.injective (Subtype.ext h))
      rw [Matrix.submatrix_apply]
      change MultiHypergraph.adjMatrix M ⟨(eqv i).1, _⟩ ⟨(eqv j).1, _⟩ = k54Model13 i j
      rw [hadj_rule _ _ hij', heqv_mem1 i, heqv_mem1 j, heqv_mem2 i, heqv_mem2 j]
      fin_cases i <;> fin_cases j <;> simp [k54Model13] at hij ⊢

/-- Dividing any hyperedge of `completeUniform 5 4` into two parts of size `2` yields adjacency
energy `7 + √193`. -/
theorem completeUniform_five_four_divideEdge_two_two_energy
    (hV : V(completeUniform 5 4).Finite := Set.toFinite _)
    {e e' e'' : Set (Fin 5)}
    (hdiv : IsSingleEdgeDivision (completeUniform 5 4) e e' e'')
    (he' : e'.ncard = 2) (he'' : e''.ncard = 2) :
    MultiHypergraph.energy (divideEdge (completeUniform 5 4) hV e e' e'') =
      7 + Real.sqrt 193 := by
  obtain ⟨eqv, hsub⟩ := (completeUniform_five_four_divideEdge_reindex hdiv hV).1 ⟨he', he''⟩
  rw [MultiHypergraph.energy_eq_nuclearNorm_adjMatrix
      (divideEdge (completeUniform 5 4) hV e e' e''),
    ← Matrix.nuclearNorm_submatrix_equiv eqv eqv, hsub, k54Model22_energy]

/-- **First division phenomenon (strict decrease on every edge division)**: for every single-edge
division `e = e' ∪ e''` of `completeUniform 5 4`,
`MultiHypergraph.energy (divideEdge (completeUniform 5 4) hV e e' e'') <
energy (completeUniform 5 4)`. -/
theorem completeUniform_five_four_divideEdge_energy_lt
    (hV : V(completeUniform 5 4).Finite := Set.toFinite _)
    {e e' e'' : Set (Fin 5)}
    (hdiv : IsSingleEdgeDivision (completeUniform 5 4) e e' e'') :
    MultiHypergraph.energy (divideEdge (completeUniform 5 4) hV e e' e'') <
      energy (completeUniform 5 4) := by
  rw [completeUniform_five_four_energy]
  have he4 : e.ncard = 4 := mem_completeUniform_edgeSet_iff.mp hdiv.1
  have hsum : e'.ncard + e''.ncard = 4 := by
    rw [← Set.ncard_union_eq hdiv.2.2.2.1 (Set.toFinite _) (Set.toFinite _), hdiv.2.2.2.2, he4]
  have h1 : 1 ≤ e'.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hdiv.2.1
  have h2 : 1 ≤ e''.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hdiv.2.2.1
  rcases (by omega : (e'.ncard = 2 ∧ e''.ncard = 2) ∨ (e'.ncard = 1 ∧ e''.ncard = 3) ∨
      (e'.ncard = 3 ∧ e''.ncard = 1)) with h22 | h13 | h31
  · rw [completeUniform_five_four_divideEdge_two_two_energy hV hdiv h22.1 h22.2]
    have hs : Real.sqrt 193 < 17 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · obtain ⟨eqv, hsub⟩ := (completeUniform_five_four_divideEdge_reindex hdiv hV).2 h13
    rw [MultiHypergraph.energy_eq_nuclearNorm_adjMatrix
        (divideEdge (completeUniform 5 4) hV e e' e''),
      ← Matrix.nuclearNorm_submatrix_equiv eqv eqv, hsub]; exact k54Model13_energy_lt
  · rw [hdiv.divideEdge_comm_energy_eq hV]
    obtain ⟨eqv, hsub⟩ :=
      (completeUniform_five_four_divideEdge_reindex hdiv.symm hV).2 ⟨h31.2, h31.1⟩
    rw [MultiHypergraph.energy_eq_nuclearNorm_adjMatrix
        (divideEdge (completeUniform 5 4) hV e e'' e'),
      ← Matrix.nuclearNorm_submatrix_equiv eqv eqv, hsub]; exact k54Model13_energy_lt

/-! ### 2. Strict Increase Under Every Division of Every Edge (`K_{2,2,2,2}^4`) -/

/-- The complete `4`-uniform `4`-partite hypergraph `K_{2,2,2,2}^4` on `Fin 8`, with parts
`{0, 1}`, `{2, 3}`, `{4, 5}`, `{6, 7}`. -/
def completeQuadripartiteFour : Hypergraph (Fin 8) where
  vertexSet := Set.univ
  edgeSet := {e : Set (Fin 8) | ∀ p : Fin 4, ∃! x ∈ e, x.1 / 2 = p.1}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma completeQuadripartiteFour_def :
    completeQuadripartiteFour =
      ⟨Set.univ, {e : Set (Fin 8) | ∀ p : Fin 4, ∃! x ∈ e, x.1 / 2 = p.1},
        fun _ _ ↦ Set.subset_univ _⟩ := rfl
@[simp] theorem completeQuadripartiteFour_vertexSet :
    V(completeQuadripartiteFour) = Set.univ := rfl
@[simp, grind =] theorem mem_completeQuadripartiteFour_edgeSet_iff {e : Set (Fin 8)} :
    e ∈ E(completeQuadripartiteFour) ↔ ∀ p : Fin 4, ∃! x ∈ e, x.1 / 2 = p.1 := Iff.rfl

private lemma finset_card_completeQuadripartiteFour_pair {i j : Fin 8} (hij : i ≠ j) :
    (Finset.univ.filter fun s : Finset (Fin 8) ↦
      (∀ p : Fin 4, (s.filter fun x ↦ x.1 / 2 = p.1).card = 1) ∧ i ∈ s ∧ j ∈ s).card =
      if i.1 / 2 = j.1 / 2 then 0 else 4 := by
  revert i j; decide

private lemma completeQuadripartiteFour_setDegree_eq {i j : Fin 8} (hij : i ≠ j) :
    setDegree completeQuadripartiteFour {i, j} = if i.1 / 2 = j.1 / 2 then 0 else 4 := by
  have hset : {s ∈ E(completeQuadripartiteFour) | ({i, j} : Set (Fin 8)) ⊆ s} =
      (fun s : Finset (Fin 8) ↦ (s : Set (Fin 8))) ''
        ↑(Finset.univ.filter fun s : Finset (Fin 8) ↦
          (∀ p : Fin 4, (s.filter fun x ↦ x.1 / 2 = p.1).card = 1) ∧ i ∈ s ∧ j ∈ s) := by
    ext s; simp only [mem_completeQuadripartiteFour_edgeSet_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨hp, hi, hj⟩ ↦ ⟨(Set.toFinite s).toFinset, ⟨fun p ↦ ?_,
      (Set.toFinite s).mem_toFinset.mpr hi, (Set.toFinite s).mem_toFinset.mpr hj⟩,
      (Set.toFinite s).coe_toFinset⟩, fun ⟨fs, ⟨hp, hi, hj⟩, hs⟩ ↦ hs ▸ ⟨fun p ↦ ?_, hi, hj⟩⟩
    · obtain ⟨x, ⟨hx, hxp⟩, huniq⟩ := hp p; rw [Finset.card_eq_one]
      refine ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
        ⟨(Set.toFinite s).mem_toFinset.mpr hx, hxp⟩, fun y hy ↦ ?_⟩⟩
      obtain ⟨hys, hyp⟩ := Finset.mem_filter.mp hy
      exact huniq y ⟨(Set.toFinite s).mem_toFinset.mp hys, hyp⟩
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hp p)
      have hx' := Finset.eq_singleton_iff_unique_mem.mp hx
      obtain ⟨hxs, hxp⟩ := Finset.mem_filter.mp hx'.1
      exact ⟨x, ⟨hxs, hxp⟩, fun y ⟨hys, hyp⟩ ↦ hx'.2 y (Finset.mem_filter.mpr ⟨hys, hyp⟩)⟩
  rw [setDegree_def, hset, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]
  exact finset_card_completeQuadripartiteFour_pair hij

private def k2222Model22 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if i.1 / 2 = j.1 / 2 then 0 else
    4 - if ((i = 0 ∨ i = 2) ∧ (j = 4 ∨ j = 6)) ∨ ((i = 4 ∨ i = 6) ∧ (j = 0 ∨ j = 2)) then 1 else 0

private def k2222Model13 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if i.1 / 2 = j.1 / 2 then 0 else
    4 - if (i = 0 ∧ (j = 2 ∨ j = 4 ∨ j = 6)) ∨ ((i = 2 ∨ i = 4 ∨ i = 6) ∧ j = 0) then 1 else 0

private lemma completeQuadripartiteFour_exists_kronecker_reindex :
    let _ : Fintype V(completeQuadripartiteFour) := Set.fintypeUniv
    ∃ e : V(completeQuadripartiteFour) ≃ Fin 4 × Fin 2,
      Matrix.reindex e e (adjMatrix completeQuadripartiteFour) =
        (Matrix.vecMulVec (fun _ : Fin 4 ↦ (4 : ℝ)) (fun _ ↦ 1) - Matrix.scalar (Fin 4) 4) ⊗ₖ
          Matrix.vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 1) := by
  let _ : Fintype V(completeQuadripartiteFour) := Set.fintypeUniv
  let e : V(completeQuadripartiteFour) ≃ Fin 4 × Fin 2 :=
    { toFun := fun x ↦ (⟨x.1.1 / 2, by omega⟩, ⟨x.1.1 % 2, by omega⟩)
      invFun := fun ⟨p, a⟩ ↦ ⟨⟨2 * p.1 + a.1, by omega⟩, Set.mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext (by simp; omega))
      right_inv := fun ⟨p, a⟩ ↦ Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)) }
  have he_symm : ∀ (p : Fin 4) (a : Fin 2), (e.symm (p, a)).1 = ⟨2 * p.1 + a.1, by omega⟩ :=
    fun _ _ ↦ rfl
  refine ⟨e, ?_⟩
  ext ⟨p, a⟩ ⟨q, b⟩
  by_cases hpq : p = q
  · subst hpq
    by_cases hab : a = b
    · subst hab
      rw [Matrix.reindex_apply, Matrix.submatrix_apply,
        adjMatrix_apply_self completeQuadripartiteFour]
      simp [Matrix.kroneckerMap_apply, Matrix.scalar_apply, Matrix.vecMulVec_apply]
    · have hne : e.symm (p, a) ≠ e.symm (p, b) :=
        fun h ↦ hab (Prod.ext_iff.mp (e.symm.injective h)).2
      rw [Matrix.reindex_apply, Matrix.submatrix_apply,
        adjMatrix_apply_of_ne completeQuadripartiteFour hne]
      change (setDegree completeQuadripartiteFour {(e.symm (p, a)).1, (e.symm (p, b)).1} : ℝ) = _
      have hne' : (e.symm (p, a)).1 ≠ (e.symm (p, b)).1 := fun h ↦ hne (Subtype.ext h)
      rw [completeQuadripartiteFour_setDegree_eq hne']
      have hd : (e.symm (p, a)).1.1 / 2 = (e.symm (p, b)).1.1 / 2 := by
        rw [he_symm, he_symm]; simp; omega
      rw [ite_eq_left hd]
      simp [Matrix.kroneckerMap_apply, Matrix.scalar_apply, Matrix.vecMulVec_apply]
  · have hne : e.symm (p, a) ≠ e.symm (q, b) :=
      fun h ↦ hpq (Prod.ext_iff.mp (e.symm.injective h)).1
    rw [Matrix.reindex_apply, Matrix.submatrix_apply,
      adjMatrix_apply_of_ne completeQuadripartiteFour hne]
    change (setDegree completeQuadripartiteFour {(e.symm (p, a)).1, (e.symm (q, b)).1} : ℝ) = _
    have hne' : (e.symm (p, a)).1 ≠ (e.symm (q, b)).1 := fun h ↦ hne (Subtype.ext h)
    rw [completeQuadripartiteFour_setDegree_eq hne']
    have hd : (e.symm (p, a)).1.1 / 2 ≠ (e.symm (q, b)).1.1 / 2 := by
      rw [he_symm, he_symm]; simp; omega
    rw [ite_eq_right hd]
    simp [hpq, Matrix.kroneckerMap_apply, Matrix.scalar_apply, Matrix.vecMulVec_apply]

/-- Energy of `completeQuadripartiteFour` (`K_{2,2,2,2}^4`):
`energy completeQuadripartiteFour = 48`. -/
theorem completeQuadripartiteFour_energy : energy completeQuadripartiteFour = 48 := by
  let _ : Fintype V(completeQuadripartiteFour) := Set.fintypeUniv
  let A4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.vecMulVec (fun _ ↦ 4) (fun _ ↦ 1) - Matrix.scalar (Fin 4) 4
  let J2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)
  let B : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ := A4 ⊗ₖ J2
  obtain ⟨e, hre⟩ := completeQuadripartiteFour_exists_kronecker_reindex
  have hre' : Matrix.reindex e e (adjMatrix completeQuadripartiteFour) = B := hre
  have hre := hre'
  have hA4_herm : A4.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j
    by_cases hij : i = j
    · subst hij; simp [A4]
    · simp [A4, Matrix.scalar_apply, hij, Ne.symm hij, Matrix.vecMulVec_apply]
  have hJ2_herm : J2.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [J2, Matrix.vecMulVec_apply]
  have hJ2_cp : J2.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 2) := by
    rw [Matrix.charpoly_vecMulVec, Fintype.card_fin]
    simp [dotProduct, Polynomial.smul_eq_C_mul]; ring
  have hJ2_roots : J2.charpoly.roots = (2 : ℝ) ::ₘ (0 : ℝ) ::ₘ 0 := by
    rw [hJ2_cp,
      Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 2))]
    rw [Polynomial.roots_X, Polynomial.roots_X_sub_C]
    exact Multiset.singleton_add _ _ |>.symm ▸ Multiset.cons_swap (0 : ℝ) 2 0
  have hA4_cp : A4.charpoly =
      (Polynomial.X - Polynomial.C 12) * (Polynomial.X + Polynomial.C 4) ^ 3 := by
    rw [Matrix.charpoly_sub_scalar, Matrix.charpoly_vecMulVec, Fintype.card_fin]
    simp only [dotProduct, Fin.sum_univ_four, mul_one,
      show (4 : ℝ) + 4 + 4 + 4 = 16 by norm_num, Polynomial.smul_eq_C_mul,
      Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.X_comp,
      Polynomial.C_comp]
    have h16 : (Polynomial.C (16 : ℝ) : ℝ[X]) = Polynomial.C 12 + Polynomial.C 4 := by
      rw [← map_add]; norm_num
    rw [show (4 - 1 : ℕ) = 3 from rfl,
      show (Polynomial.X + Polynomial.C (4 : ℝ)) ^ 4 =
        (Polynomial.X + Polynomial.C 4) ^ 3 * (Polynomial.X + Polynomial.C 4) by ring, h16]
    ring
  have hA4_roots : A4.charpoly.roots = (12 : ℝ) ::ₘ Multiset.replicate 3 (-4 : ℝ) := by
    rw [hA4_cp, show Polynomial.X + Polynomial.C (4 : ℝ) = Polynomial.X - Polynomial.C (-4 : ℝ) by
        rw [map_neg, sub_neg_eq_add],
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
      Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton, Multiset.singleton_add]
  have hB_eq : B =
      ((hA4_herm.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ
        (hJ2_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)) *
      Matrix.diagonal
        (fun p : Fin 4 × Fin 2 ↦ hA4_herm.eigenvalues p.1 * hJ2_herm.eigenvalues p.2) *
      (star (hA4_herm.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ
        star (hJ2_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hs4 : A4 = (hA4_herm.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) *
        Matrix.diagonal hA4_herm.eigenvalues *
        star (hA4_herm.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) := by
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hA4_herm.spectral_theorem
    have hs2 : J2 = (hJ2_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.diagonal hJ2_herm.eigenvalues *
        star (hJ2_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) := by
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hJ2_herm.spectral_theorem
    conv_lhs => dsimp only [B]; rw [hs4, hs2]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal]
  have horth :
      (star (hA4_herm.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ
        star (hJ2_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)) *
      ((hA4_herm.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ
        (hJ2_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Unitary.coe_star_mul_self, Unitary.coe_star_mul_self,
      Matrix.one_kronecker_one]
  have hB_roots : B.charpoly.roots =
      (Multiset.product A4.charpoly.roots J2.charpoly.roots).map fun p ↦ p.1 * p.2 := by
    have hnez : (∏ p : Fin 4 × Fin 2, (Polynomial.X -
        Polynomial.C (hA4_herm.eigenvalues p.1 * hJ2_herm.eigenvalues p.2))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [hB_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, horth, Matrix.one_mul,
      Matrix.charpoly_diagonal, Polynomial.roots_prod _ _ hnez]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton,
      hA4_herm.roots_charpoly_eq_eigenvalues, hJ2_herm.roots_charpoly_eq_eigenvalues,
      RCLike.ofReal_real_eq_id, Function.id_comp]
    have huniv : (Finset.univ : Finset (Fin 4 × Fin 2)).val =
        (Finset.univ : Finset (Fin 4)).val ×ˢ (Finset.univ : Finset (Fin 2)).val := by
      rw [← Finset.univ_product_univ]; rfl
    rw [huniv]
    change Multiset.map
        (fun p : Fin 4 × Fin 2 ↦ hA4_herm.eigenvalues p.1 * hJ2_herm.eigenvalues p.2)
        ((Finset.univ : Finset (Fin 4)).val ×ˢ (Finset.univ : Finset (Fin 2)).val) =
      Multiset.map (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (Multiset.product (Multiset.map hA4_herm.eigenvalues Finset.univ.val)
          (Multiset.map hJ2_herm.eigenvalues Finset.univ.val))
    simp only [Multiset.product, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]; rfl
  rw [energy_eq_charpolyEnergy_adjMatrix completeQuadripartiteFour,
    ← Matrix.charpolyEnergy_reindex e, hre, Matrix.charpolyEnergy_def, hB_roots,
    hA4_roots, hJ2_roots]
  have hsum_prod : (Multiset.map (fun x : ℝ × ℝ ↦ |x.1 * x.2|)
      (Multiset.product ((12 : ℝ) ::ₘ Multiset.replicate 3 (-4 : ℝ))
        ((2 : ℝ) ::ₘ (0 : ℝ) ::ₘ 0))).sum = 48 := by
    simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.product,
      Multiset.bind_cons, Multiset.bind_zero, Multiset.add_zero, Multiset.map_cons,
      Multiset.map_zero, Multiset.map_add, Multiset.sum_cons, Multiset.sum_zero, Multiset.sum_add]
    norm_num
  simpa using hsum_prod

private lemma nuclearNorm_gt_of_symm_proj_witness {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (c₁ c₂ : ℝ) (u₁ u₂ : n → ℝ)
    (hc₁ : c₁ = 1 / (u₁ ⬝ᵥ u₁)) (hc₂ : c₂ = 1 / (u₂ ⬝ᵥ u₂))
    (hn₁ : u₁ ⬝ᵥ u₁ ≠ 0) (hn₂ : u₂ ⬝ᵥ u₂ ≠ 0) (hdot : u₁ ⬝ᵥ u₂ = 0)
    (hlt : 48 < (((2 : ℝ) •
        (c₁ • Matrix.vecMulVec u₁ u₁ + c₂ • Matrix.vecMulVec u₂ u₂) - 1) * A).trace) :
    48 < Matrix.nuclearNorm A := by
  open scoped _root_.Matrix.Norms.L2Operator MatrixOrder in
  let P₁ : Matrix n n ℝ := c₁ • Matrix.vecMulVec u₁ u₁
  let P₂ : Matrix n n ℝ := c₂ • Matrix.vecMulVec u₂ u₂
  let Z : Matrix n n ℝ := (2 : ℝ) • (P₁ + P₂) - 1
  have hZ_symm : Z.IsSymm := by
    ext i j; simp only [Z, P₁, P₂, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, eq_comm]; ring
  have hP1 : P₁ * P₁ = P₁ := by
    ext i j
    simp only [P₁, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hmul : ∑ x, (c₁ * (u₁ i * u₁ x)) * (c₁ * (u₁ x * u₁ j)) =
        (c₁ * (u₁ ⬝ᵥ u₁)) * (c₁ * (u₁ i * u₁ j)) := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
    rw [hmul, hc₁, one_div_mul_cancel hn₁, one_mul]
  have hP2 : P₂ * P₂ = P₂ := by
    ext i j
    simp only [P₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hmul : ∑ x, (c₂ * (u₂ i * u₂ x)) * (c₂ * (u₂ x * u₂ j)) =
        (c₂ * (u₂ ⬝ᵥ u₂)) * (c₂ * (u₂ i * u₂ j)) := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
    rw [hmul, hc₂, one_div_mul_cancel hn₂, one_mul]
  have hP12 : P₁ * P₂ = 0 := by
    ext i j; simp only [P₁, P₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.zero_apply, smul_eq_mul]
    calc ∑ x, (c₁ * (u₁ i * u₁ x)) * (c₂ * (u₂ x * u₂ j))
        = (c₁ * c₂ * u₁ i * u₂ j) * (u₁ ⬝ᵥ u₂) := by
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
      _ = 0 := by rw [hdot, mul_zero]
  have hP21 : P₂ * P₁ = 0 := by
    ext i j; simp only [P₁, P₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.zero_apply, smul_eq_mul]
    calc ∑ x, (c₂ * (u₂ i * u₂ x)) * (c₁ * (u₁ x * u₁ j))
        = (c₂ * c₁ * u₂ i * u₁ j) * (u₁ ⬝ᵥ u₂) := by
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
      _ = 0 := by rw [hdot, mul_zero]
  have hP_sq : (P₁ + P₂) * (P₁ + P₂) = P₁ + P₂ := by
    rw [mul_add, add_mul, add_mul, hP1, hP2, hP12, hP21, add_zero, zero_add]
  have hZ2 : Z * Z = 1 := by
    dsimp only [Z]
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      hP_sq, smul_smul]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> ring
  have hZ_norm : ‖Z‖ ≤ 1 := by
    rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
    have hZtZ : (1 : Matrix n n ℝ) - Zᴴ * Z = 0 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hZ_symm.eq, hZ2, sub_self]
    rw [hZtZ]; exact Matrix.PosSemidef.zero
  have hZ_mem : Z ∈ Set.Icc (-1 : Matrix n n ℝ) 1 :=
    Matrix.mem_Icc_neg_one_one_iff_isSymm_l2_opNorm_le_one.mpr ⟨hZ_symm, hZ_norm⟩
  exact hlt.trans_le (Matrix.trace_mul_le_nuclearNorm_of_mem_Icc (X := A) hZ_mem)

private lemma k2222Model22_gt : 48 < Matrix.nuclearNorm k2222Model22 := by
  refine nuclearNorm_gt_of_symm_proj_witness k2222Model22 (1/8) (1/52)
    ![1, 1, 1, 1, 1, 1, 1, 1] ![3, -2, 3, -2, -3, 2, -3, 2]
    (by simp [dotProduct, Fin.sum_univ_eight]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_eight]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_eight]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_eight]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_eight]; norm_num) ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_eight,
    k2222Model22, Matrix.of_apply]
  norm_num

private lemma k2222Model13_gt : 48 < Matrix.nuclearNorm k2222Model13 := by
  refine nuclearNorm_gt_of_symm_proj_witness k2222Model13 (1/8) (1/14)
    ![1, 1, 1, 1, 1, 1, 1, 1] ![2, -2, -1, 1, -1, 1, -1, 1]
    (by simp [dotProduct, Fin.sum_univ_eight]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_eight]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_eight]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_eight]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_eight]) ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_eight,
    k2222Model13, Matrix.of_apply]
  norm_num

private lemma completeQuadripartiteFour_exists_partEquiv
    {e e' e'' : Set (Fin 8)}
    (hdiv : IsSingleEdgeDivision completeQuadripartiteFour e e' e'')
    (hV : V(completeQuadripartiteFour).Finite) [DecidablePred (· ∈ e')] [DecidablePred (· ∈ e'')] :
    ∃ pick : Fin 4 → Fin 8,
      (∀ p : Fin 4, pick p ∈ e ∧ (pick p).1 / 2 = p.1) ∧
      Fintype.card {p : Fin 4 // pick p ∈ e'} = e'.ncard ∧
      Fintype.card {p : Fin 4 // pick p ∈ e''} = e''.ncard ∧
      ∀ π : Fin 4 ≃ Fin 4,
        ∃ eqv : Fin 8 ≃ (divideEdge completeQuadripartiteFour hV e e' e'').verts,
          ∀ i j : Fin 8,
            ((MultiHypergraph.adjMatrix
              (divideEdge completeQuadripartiteFour hV e e' e'')).submatrix eqv eqv) i j =
              if i.1 / 2 = j.1 / 2 then 0 else
                4 - if ((i.1 % 2 = 0 ∧ pick (π ⟨i.1 / 2, by omega⟩) ∈ e') ∧
                    (j.1 % 2 = 0 ∧ pick (π ⟨j.1 / 2, by omega⟩) ∈ e'')) ∨
                  ((i.1 % 2 = 0 ∧ pick (π ⟨i.1 / 2, by omega⟩) ∈ e'') ∧
                    (j.1 % 2 = 0 ∧ pick (π ⟨j.1 / 2, by omega⟩) ∈ e')) then 1 else 0 := by
  let M := divideEdge completeQuadripartiteFour hV e e' e''
  have he_parts : ∀ p : Fin 4, ∃! x ∈ e, x.1 / 2 = p.1 :=
    mem_completeQuadripartiteFour_edgeSet_iff.mp hdiv.1
  let pick : Fin 4 → Fin 8 := fun p ↦ Classical.choose (he_parts p).exists
  have hpick_mem : ∀ p : Fin 4, pick p ∈ e ∧ (pick p).1 / 2 = p.1 :=
    fun p ↦ Classical.choose_spec (he_parts p).exists
  let mate : Fin 8 → Fin 8 := fun x ↦ ⟨2 * (x.1 / 2) + (1 - x.1 % 2), by omega⟩
  have hmate_div : ∀ x : Fin 8, (mate x).1 / 2 = x.1 / 2 := fun x ↦ by simp only [mate]; omega
  have hmate_ne : ∀ x : Fin 8, mate x ≠ x := fun x h ↦ by
    have := congrArg Fin.val h; simp only [mate] at this; omega
  have hmate_not_e : ∀ p : Fin 4, mate (pick p) ∉ e := fun p hm ↦
    hmate_ne (pick p) ((he_parts p).unique ⟨hm, (hmate_div _).trans (hpick_mem p).2⟩ (hpick_mem p))
  have hpick_inj : Function.Injective pick := fun p q h ↦ Fin.ext (by
    have hp := (hpick_mem p).2; have hq := (hpick_mem q).2; rw [h] at hp; omega)
  have he_image : e = Set.range pick := by
    ext x; refine ⟨fun hx ↦ ⟨⟨x.1 / 2, by omega⟩,
      (he_parts ⟨x.1 / 2, by omega⟩).unique (hpick_mem _) ⟨hx, rfl⟩⟩, ?_⟩
    rintro ⟨p, rfl⟩; exact (hpick_mem p).1
  have hadj_rule : ∀ (x y : Fin 8), x ≠ y →
      MultiHypergraph.adjMatrix M ⟨x, hV.mem_toFinset.mpr (Set.mem_univ x)⟩
        ⟨y, hV.mem_toFinset.mpr (Set.mem_univ y)⟩ =
        if x.1 / 2 = y.1 / 2 then 0 else
          4 - if (x ∈ e' ∧ y ∈ e'') ∨ (x ∈ e'' ∧ y ∈ e') then 1 else 0 := fun x y hxy ↦ by
    have hxy' : (⟨x, hV.mem_toFinset.mpr (Set.mem_univ x)⟩ : M.verts) ≠
        ⟨y, hV.mem_toFinset.mpr (Set.mem_univ y)⟩ := fun h ↦ hxy (Subtype.mk.inj h)
    rw [MultiHypergraph.adjMatrix_apply_of_ne M hxy']
    have hdeg := hdiv.setDegree_eq_divideEdge_add hV x y
    rw [completeQuadripartiteFour_setDegree_eq hxy] at hdeg
    by_cases hdiv_eq : x.1 / 2 = y.1 / 2
    · have hnot : ¬ ((x ∈ e' ∧ y ∈ e'') ∨ (x ∈ e'' ∧ y ∈ e')) := by
        rintro (⟨hx1, hy2⟩ | ⟨hx2, hy1⟩)
        · exact hxy ((he_parts ⟨x.1 / 2, by omega⟩).unique
            ⟨hdiv.2.2.2.2 ▸ Set.mem_union_left _ hx1, rfl⟩
            ⟨hdiv.2.2.2.2 ▸ Set.mem_union_right _ hy2, hdiv_eq.symm⟩)
        · exact hxy ((he_parts ⟨x.1 / 2, by omega⟩).unique
            ⟨hdiv.2.2.2.2 ▸ Set.mem_union_right _ hx2, rfl⟩
            ⟨hdiv.2.2.2.2 ▸ Set.mem_union_left _ hy1, hdiv_eq.symm⟩)
      rw [ite_eq_left hdiv_eq, ite_eq_right hnot, add_zero] at hdeg
      rw [ite_eq_left hdiv_eq, ← hdeg]; norm_num
    · by_cases hcr : (x ∈ e' ∧ y ∈ e'') ∨ (x ∈ e'' ∧ y ∈ e')
      · simp only [ite_eq_right hdiv_eq, ite_eq_left hcr] at hdeg ⊢
        have hm : MultiHypergraph.setDegree M {x, y} = 3 := by
          have h4 : (4 : ℕ) = MultiHypergraph.setDegree M {x, y} + 1 := by simpa using hdeg
          omega
        rw [hm]; norm_num
      · simp only [ite_eq_right hdiv_eq, ite_eq_right hcr, add_zero] at hdeg ⊢
        rw [← hdeg]; norm_num
  have hP_card : ∀ (s : Set (Fin 8)) [DecidablePred (· ∈ s)], s ⊆ e →
      Fintype.card {p : Fin 4 // pick p ∈ s} = s.ncard := fun s _ hs ↦ by
    have hbij : Set.BijOn pick {p : Fin 4 | pick p ∈ s} s :=
      ⟨fun _ h ↦ h, fun _ _ _ _ h ↦ hpick_inj h, fun x hx ↦ by
        obtain ⟨p, rfl⟩ := he_image ▸ hs hx; exact ⟨p, hx, rfl⟩⟩
    rw [← hbij.ncard_eq, Set.ncard_eq_toFinset_card _ (Set.toFinite _),
      ← Fintype.card_coe (Set.toFinite {p : Fin 4 | pick p ∈ s}).toFinset]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (Set.toFinite {p : Fin 4 | pick p ∈ s}).mem_toFinset.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, (Set.toFinite {p : Fin 4 | pick p ∈ s}).mem_toFinset.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have he'_sub : e' ⊆ e := hdiv.2.2.2.2 ▸ Set.subset_union_left
  have he''_sub : e'' ⊆ e := hdiv.2.2.2.2 ▸ Set.subset_union_right
  refine ⟨pick, hpick_mem, hP_card e' he'_sub, hP_card e'' he''_sub, fun π ↦ ?_⟩
  let g : Fin 8 → Fin 8 := fun i ↦
    if i.1 % 2 = 0 then pick (π ⟨i.1 / 2, by omega⟩) else mate (pick (π ⟨i.1 / 2, by omega⟩))
  have hg_div : ∀ i : Fin 8, (g i).1 / 2 = (π ⟨i.1 / 2, by omega⟩).1 := fun i ↦ by
    dsimp only [g]; split_ifs
    · exact (hpick_mem _).2
    · exact (hmate_div _).trans (hpick_mem _).2
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hp : π ⟨i.1 / 2, by omega⟩ = π ⟨j.1 / 2, by omega⟩ := Fin.ext (by
      have hi := hg_div i; have hj := hg_div j; rw [hij] at hi; omega)
    have hdiv_ij : i.1 / 2 = j.1 / 2 := by
      have := congrArg Fin.val (π.injective hp); simpa using this
    dsimp only [g] at hij
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;>
      simp only [hi, hj, ↓reduceIte] at hij
    · exact Fin.ext (by omega)
    · exact False.elim (hmate_not_e _ (hij ▸ (hpick_mem _).1))
    · exact False.elim (hmate_not_e _ (hij.symm ▸ (hpick_mem _).1))
    · exact Fin.ext (by omega)
  let eqv : Fin 8 ≃ M.verts :=
    (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)).trans
      ⟨fun x ↦ ⟨x, hV.mem_toFinset.mpr (Set.mem_univ x)⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmk_mem : ∀ {s : Set (Fin 8)}, s ⊆ e → ∀ i : Fin 8,
      (eqv i).1 ∈ s ↔ i.1 % 2 = 0 ∧ pick (π ⟨i.1 / 2, by omega⟩) ∈ s := fun {s} hse i ↦ by
    simp only [eqv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_ofBijective, g]
    by_cases hi : i.1 % 2 = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte, false_and, iff_false]
      exact fun hs ↦ hmate_not_e _ (hse hs)
  have hdiv_eq : ∀ i j : Fin 8,
      ((eqv i).1.1 / 2 = (eqv j).1.1 / 2) ↔ (i.1 / 2 = j.1 / 2) := fun i j ↦ by
    have hpart : ∀ x : Fin 8, (eqv x).1.1 / 2 = (π ⟨x.1 / 2, by omega⟩).1 := fun x ↦ by
      simp only [eqv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_ofBijective]; exact hg_div x
    rw [hpart i, hpart j, Fin.val_eq_val, Equiv.apply_eq_iff_eq, Fin.mk.injEq]
  refine ⟨eqv, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [Matrix.submatrix_apply, MultiHypergraph.adjMatrix_apply_self M, ite_eq_left rfl]
  · have hij' : (eqv i).1 ≠ (eqv j).1 := fun h ↦ hij (eqv.injective (Subtype.ext h))
    rw [Matrix.submatrix_apply]
    change MultiHypergraph.adjMatrix M ⟨(eqv i).1, _⟩ ⟨(eqv j).1, _⟩ = _
    rw [hadj_rule _ _ hij']
    simp only [hdiv_eq i j, hmk_mem he'_sub i, hmk_mem he'_sub j, hmk_mem he''_sub i,
      hmk_mem he''_sub j]

private lemma completeQuadripartiteFour_divideEdge_reindex
    {e e' e'' : Set (Fin 8)}
    (hdiv : IsSingleEdgeDivision completeQuadripartiteFour e e' e'')
    (hV : V(completeQuadripartiteFour).Finite := Set.toFinite _) :
    (e'.ncard = 2 ∧ e''.ncard = 2 →
      ∃ eqv : Fin 8 ≃ (divideEdge completeQuadripartiteFour hV e e' e'').verts,
        (MultiHypergraph.adjMatrix
          (divideEdge completeQuadripartiteFour hV e e' e'')).submatrix eqv eqv =
          k2222Model22) ∧
    (e'.ncard = 1 ∧ e''.ncard = 3 →
      ∃ eqv : Fin 8 ≃ (divideEdge completeQuadripartiteFour hV e e' e'').verts,
        (MultiHypergraph.adjMatrix
          (divideEdge completeQuadripartiteFour hV e e' e'')).submatrix eqv eqv =
          k2222Model13) := by
  classical
  obtain ⟨pick, hpick_mem, hP_card₁, hP_card₂, hmk⟩ :=
    completeQuadripartiteFour_exists_partEquiv hdiv hV
  let P₁ := {p : Fin 4 // pick p ∈ e'}
  let P₂ := {p : Fin 4 // pick p ∈ e''}
  have hpart_or : ∀ p : Fin 4, pick p ∈ e' ∨ pick p ∈ e'' := fun p ↦ by
    have hp : pick p ∈ e' ∪ e'' := by rw [hdiv.2.2.2.2]; exact (hpick_mem p).1
    exact hp
  have hnot_e' : ∀ x ∈ e'', x ∉ e' := fun x hx h ↦ Set.disjoint_left.mp hdiv.2.2.2.1 h hx
  have hnot_e'' : ∀ x ∈ e', x ∉ e'' := fun x hx h ↦ Set.disjoint_left.mp hdiv.2.2.2.1 hx h
  let hP_sum : P₁ ⊕ P₂ ≃ Fin 4 :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun p ↦ if hp : pick p ∈ e' then Sum.inl ⟨p, hp⟩
        else Sum.inr ⟨p, (hpart_or p).resolve_left hp⟩
      left_inv := fun
        | Sum.inl ⟨p, hp⟩ => by simp [hp]
        | Sum.inr ⟨p, hp⟩ => by simp [hnot_e' _ hp]
      right_inv := fun p ↦ by by_cases hp : pick p ∈ e' <;> simp [hp] }
  have hP_sum_inl : ∀ x : P₁, hP_sum (Sum.inl x) = x.1 := fun _ ↦ rfl
  have hP_sum_inr : ∀ x : P₂, hP_sum (Sum.inr x) = x.1 := fun _ ↦ rfl
  constructor
  · rintro ⟨hc1, hc2⟩
    let eq1 : Fin 2 ≃ P₁ := (Fintype.equivFinOfCardEq (hP_card₁.trans hc1)).symm
    let eq2 : Fin 2 ≃ P₂ := (Fintype.equivFinOfCardEq (hP_card₂.trans hc2)).symm
    let π : Fin 4 ≃ Fin 4 :=
      ((finSumFinEquiv (m := 2) (n := 2)).symm.trans (eq1.sumCongr eq2)).trans hP_sum
    obtain ⟨eqv, heqv⟩ := hmk π
    have hpi0 : π 0 = (eq1 0).1 := by
      change π (finSumFinEquiv (m := 2) (n := 2) (Sum.inl 0)) = _; simp [π, hP_sum_inl]
    have hpi1 : π 1 = (eq1 1).1 := by
      change π (finSumFinEquiv (m := 2) (n := 2) (Sum.inl 1)) = _; simp [π, hP_sum_inl]
    have hpi2 : π 2 = (eq2 0).1 := by
      change π (finSumFinEquiv (m := 2) (n := 2) (Sum.inr 0)) = _; simp [π, hP_sum_inr]
    have hpi3 : π 3 = (eq2 1).1 := by
      change π (finSumFinEquiv (m := 2) (n := 2) (Sum.inr 1)) = _; simp [π, hP_sum_inr]
    have hp_e' : ∀ p : Fin 4, pick (π p) ∈ e' ↔ p.1 = 0 ∨ p.1 = 1 := fun p ↦ by
      fin_cases p
      · simp [hpi0, (eq1 0).2]
      · simp [hpi1, (eq1 1).2]
      · simp [hpi2, hnot_e' _ (eq2 0).2]
      · simp [hpi3, hnot_e' _ (eq2 1).2]
    have hp_e'' : ∀ p : Fin 4, pick (π p) ∈ e'' ↔ p.1 = 2 ∨ p.1 = 3 := fun p ↦ by
      fin_cases p
      · simp [hpi0, hnot_e'' _ (eq1 0).2]
      · simp [hpi1, hnot_e'' _ (eq1 1).2]
      · simp [hpi2, (eq2 0).2]
      · simp [hpi3, (eq2 1).2]
    have hm1 : ∀ i : Fin 8, (i.1 % 2 = 0 ∧ pick (π ⟨i.1 / 2, by omega⟩) ∈ e') ↔
        (i = 0 ∨ i = 2) := fun i ↦ by
      rw [hp_e']; dsimp only; revert i; decide
    have hm2 : ∀ i : Fin 8, (i.1 % 2 = 0 ∧ pick (π ⟨i.1 / 2, by omega⟩) ∈ e'') ↔
        (i = 4 ∨ i = 6) := fun i ↦ by
      rw [hp_e'']; dsimp only; revert i; decide
    refine ⟨eqv, ?_⟩
    ext i j; rw [heqv i j, k2222Model22, Matrix.of_apply]
    simp only [hm1 i, hm1 j, hm2 i, hm2 j]
  · rintro ⟨hc1, hc2⟩
    let eq1 : Fin 1 ≃ P₁ := (Fintype.equivFinOfCardEq (hP_card₁.trans hc1)).symm
    let eq2 : Fin 3 ≃ P₂ := (Fintype.equivFinOfCardEq (hP_card₂.trans hc2)).symm
    let π : Fin 4 ≃ Fin 4 :=
      ((finSumFinEquiv (m := 1) (n := 3)).symm.trans (eq1.sumCongr eq2)).trans hP_sum
    obtain ⟨eqv, heqv⟩ := hmk π
    have hpi0 : π 0 = (eq1 0).1 := by
      change π (finSumFinEquiv (m := 1) (n := 3) (Sum.inl 0)) = _; simp [π, hP_sum_inl]
    have hpi1 : π 1 = (eq2 0).1 := by
      change π (finSumFinEquiv (m := 1) (n := 3) (Sum.inr 0)) = _; simp [π, hP_sum_inr]
    have hpi2 : π 2 = (eq2 1).1 := by
      change π (finSumFinEquiv (m := 1) (n := 3) (Sum.inr 1)) = _; simp [π, hP_sum_inr]
    have hpi3 : π 3 = (eq2 2).1 := by
      change π (finSumFinEquiv (m := 1) (n := 3) (Sum.inr 2)) = _; simp [π, hP_sum_inr]
    have hp_e' : ∀ p : Fin 4, pick (π p) ∈ e' ↔ p.1 = 0 := fun p ↦ by
      fin_cases p
      · simp [hpi0, (eq1 0).2]
      · simp [hpi1, hnot_e' _ (eq2 0).2]
      · simp [hpi2, hnot_e' _ (eq2 1).2]
      · simp [hpi3, hnot_e' _ (eq2 2).2]
    have hp_e'' : ∀ p : Fin 4, pick (π p) ∈ e'' ↔ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 := fun p ↦ by
      fin_cases p
      · simp [hpi0, hnot_e'' _ (eq1 0).2]
      · simp [hpi1, (eq2 0).2]
      · simp [hpi2, (eq2 1).2]
      · simp [hpi3, (eq2 2).2]
    have hm1 : ∀ i : Fin 8, (i.1 % 2 = 0 ∧ pick (π ⟨i.1 / 2, by omega⟩) ∈ e') ↔ i = 0 := fun i ↦ by
      rw [hp_e']; dsimp only; revert i; decide
    have hm2 : ∀ i : Fin 8, (i.1 % 2 = 0 ∧ pick (π ⟨i.1 / 2, by omega⟩) ∈ e'') ↔
        (i = 2 ∨ i = 4 ∨ i = 6) := fun i ↦ by
      rw [hp_e'']; dsimp only; revert i; decide
    refine ⟨eqv, ?_⟩
    ext i j; rw [heqv i j, k2222Model13, Matrix.of_apply]
    simp only [hm1 i, hm1 j, hm2 i, hm2 j]

/-- **Second division phenomenon (strict increase on every edge division)**: for every single-edge
division `e = e' ∪ e''` of `completeQuadripartiteFour` (`K_{2,2,2,2}^4`),
`energy completeQuadripartiteFour <
MultiHypergraph.energy (divideEdge completeQuadripartiteFour hV e e' e'')`. -/
theorem completeQuadripartiteFour_energy_lt_divideEdge_energy
    (hV : V(completeQuadripartiteFour).Finite := Set.toFinite _)
    {e e' e'' : Set (Fin 8)}
    (hdiv : IsSingleEdgeDivision completeQuadripartiteFour e e' e'') :
    energy completeQuadripartiteFour <
      MultiHypergraph.energy (divideEdge completeQuadripartiteFour hV e e' e'') := by
  rw [completeQuadripartiteFour_energy]
  have he_parts : ∀ p : Fin 4, ∃! x ∈ e, x.1 / 2 = p.1 :=
    mem_completeQuadripartiteFour_edgeSet_iff.mp hdiv.1
  have he4 : e.ncard = 4 := by
    let f : Fin 4 → Fin 8 := fun p ↦ Classical.choose (he_parts p).exists
    have hf_inj : Function.Injective f := fun p q h ↦ Fin.ext (by
      have hp : (f p).1 / 2 = p.1 := (Classical.choose_spec (he_parts p).exists).2
      have hq : (f q).1 / 2 = q.1 := (Classical.choose_spec (he_parts q).exists).2
      rw [h] at hp; omega)
    have he_eq : e = Set.range f := by
      ext x; refine ⟨fun hx ↦ ⟨⟨x.1 / 2, by omega⟩, (he_parts ⟨x.1 / 2, by omega⟩).unique
        (Classical.choose_spec (he_parts ⟨x.1 / 2, by omega⟩).exists) ⟨hx, rfl⟩⟩, ?_⟩
      rintro ⟨p, rfl⟩; exact (Classical.choose_spec (he_parts p).exists).1
    rw [he_eq, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsum : e'.ncard + e''.ncard = 4 := by
    rw [← Set.ncard_union_eq hdiv.2.2.2.1 (Set.toFinite _) (Set.toFinite _), hdiv.2.2.2.2, he4]
  have h1 : 1 ≤ e'.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hdiv.2.1
  have h2 : 1 ≤ e''.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hdiv.2.2.1
  rcases (by omega : (e'.ncard = 2 ∧ e''.ncard = 2) ∨ (e'.ncard = 1 ∧ e''.ncard = 3) ∨
      (e'.ncard = 3 ∧ e''.ncard = 1)) with h22 | h13 | h31
  · obtain ⟨eqv, hsub⟩ := (completeQuadripartiteFour_divideEdge_reindex hdiv hV).1 h22
    rw [MultiHypergraph.energy_eq_nuclearNorm_adjMatrix
        (divideEdge completeQuadripartiteFour hV e e' e''),
      ← Matrix.nuclearNorm_submatrix_equiv eqv eqv, hsub]; exact k2222Model22_gt
  · obtain ⟨eqv, hsub⟩ := (completeQuadripartiteFour_divideEdge_reindex hdiv hV).2 h13
    rw [MultiHypergraph.energy_eq_nuclearNorm_adjMatrix
        (divideEdge completeQuadripartiteFour hV e e' e''),
      ← Matrix.nuclearNorm_submatrix_equiv eqv eqv, hsub]; exact k2222Model13_gt
  · rw [hdiv.divideEdge_comm_energy_eq hV]
    obtain ⟨eqv, hsub⟩ :=
      (completeQuadripartiteFour_divideEdge_reindex hdiv.symm hV).2 ⟨h31.2, h31.1⟩
    rw [MultiHypergraph.energy_eq_nuclearNorm_adjMatrix
        (divideEdge completeQuadripartiteFour hV e e'' e'),
      ← Matrix.nuclearNorm_submatrix_equiv eqv eqv, hsub]; exact k2222Model13_gt

/-! ### 3. Spectral & Energy Equality on `2`-Edges and Bridge Division Invariance -/

/-- **Third division phenomenon — spectral preservation on `2`-edges**: dividing a cardinality-`2`
hyperedge `e ∈ E(H)` into singletons yields the same characteristic polynomial as deleting `e`:
`MultiHypergraph.charpoly (divideEdge H hV e e' e'') = charpoly (H.deleteEdge e)`. -/
theorem divideEdge_pair_charpoly_eq_deleteEdge_charpoly {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) {e e' e'' : Set V} (hdiv : IsSingleEdgeDivision H e e' e'')
    (he2 : e.ncard = 2) :
    MultiHypergraph.charpoly (divideEdge H hV e e' e'') = charpoly (H.deleteEdge e) := by
  classical
  let _ : Fintype V(H.deleteEdge e) := hV.fintype
  have he_fin : e.Finite := H.finite_of_mem_edgeSet hV hdiv.1
  have he'_fin : e'.Finite := he_fin.subset (hdiv.2.2.2.2 ▸ Set.subset_union_left)
  have he''_fin : e''.Finite := he_fin.subset (hdiv.2.2.2.2 ▸ Set.subset_union_right)
  have hsum : e'.ncard + e''.ncard = 2 := by
    rw [← Set.ncard_union_eq hdiv.2.2.2.1 he'_fin he''_fin, hdiv.2.2.2.2, he2]
  have h1 : 1 ≤ e'.ncard := (Set.ncard_pos he'_fin).mpr hdiv.2.1
  have h2 : 1 ≤ e''.ncard := (Set.ncard_pos he''_fin).mpr hdiv.2.2.1
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp (by omega : e'.ncard = 1)
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (by omega : e''.ncard = 1)
  have he_pair : e = {u, w} := by
    rw [← hdiv.2.2.2.2, hu, hw]; ext x; simp [or_comm]
  let eqv : (divideEdge H hV e e' e'').verts ≃ V(H.deleteEdge e) :=
    ⟨fun x ↦ ⟨x.1, hV.mem_toFinset.mp x.2⟩,
      fun x ↦ ⟨x.1, hV.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hadj : MultiHypergraph.adjMatrix (divideEdge H hV e e' e'') =
      (adjMatrix (H.deleteEdge e)).submatrix eqv eqv := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [MultiHypergraph.adjMatrix_apply_self (divideEdge H hV e e' e''),
        Matrix.submatrix_apply, adjMatrix_apply_self (H.deleteEdge e)]
    · have hij' : eqv i ≠ eqv j := fun h ↦ hij (eqv.injective h)
      have hijV : (i : V) ≠ (j : V) := fun h ↦ hij (Subtype.ext h)
      rw [MultiHypergraph.adjMatrix_apply_of_ne (divideEdge H hV e e' e'') hij,
        Matrix.submatrix_apply, adjMatrix_apply_of_ne (H.deleteEdge e) hij']
      have hdiv_deg := hdiv.setDegree_eq_divideEdge_add hV (i : V) (j : V)
      have hdel_deg : setDegree H {(i : V), (j : V)} =
          setDegree (H.deleteEdge e) {(i : V), (j : V)} +
            if ({(i : V), (j : V)} : Set V) ⊆ e then 1 else 0 := by
        simpa using deleteEdge_setDegree_of_mem hV hdiv.1 {(i : V), (j : V)}
      have hcr_iff : (((i : V) ∈ e' ∧ (j : V) ∈ e'') ∨ ((i : V) ∈ e'' ∧ (j : V) ∈ e')) ↔
          ({(i : V), (j : V)} : Set V) ⊆ e := by
        rw [hu, hw, he_pair]
        simp only [Set.mem_singleton_iff, Set.insert_subset_iff, Set.singleton_subset_iff,
          Set.mem_insert_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, Or.inr h2⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, Or.inl h2⟩),
          fun ⟨hi, hj⟩ ↦ hi.elim
            (fun hiu ↦ hj.elim (fun hju ↦ False.elim (hijV (hiu.trans hju.symm)))
              (fun hjw ↦ Or.inl ⟨hiu, hjw⟩))
            (fun hiw ↦ hj.elim (fun hju ↦ Or.inr ⟨hiw, hju⟩)
              (fun hjw ↦ False.elim (hijV (hiw.trans hjw.symm))))⟩
      simp only [hcr_iff] at hdiv_deg
      exact_mod_cast (by omega :
        MultiHypergraph.setDegree (divideEdge H hV e e' e'') {(i : V), (j : V)} =
          setDegree (H.deleteEdge e) {(i : V), (j : V)})
  rw [MultiHypergraph.charpoly_eq_adjMatrix_charpoly (divideEdge H hV e e' e''),
    charpoly_eq_adjMatrix_charpoly (H.deleteEdge e), hadj,
    show (adjMatrix (H.deleteEdge e)).submatrix eqv eqv =
      Matrix.reindex eqv.symm eqv.symm (adjMatrix (H.deleteEdge e)) from rfl,
    Matrix.charpoly_reindex]

/-- **Third division phenomenon — energy preservation on `2`-edges**: dividing a cardinality-`2`
hyperedge `e ∈ E(H)` preserves adjacency energy relative to deleting `e`:
`MultiHypergraph.energy (divideEdge H hV e e' e'') = energy (H.deleteEdge e)`. -/
theorem divideEdge_pair_energy_eq_deleteEdge_energy {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) {e e' e'' : Set V} (hdiv : IsSingleEdgeDivision H e e' e'')
    (he2 : e.ncard = 2) :
    MultiHypergraph.energy (divideEdge H hV e e' e'') = energy (H.deleteEdge e) := by
  classical
  let _ : Fintype V(H.deleteEdge e) := hV.fintype
  rw [MultiHypergraph.energy_eq_charpolyEnergy_adjMatrix (divideEdge H hV e e' e''),
    energy_eq_charpolyEnergy_adjMatrix (H.deleteEdge e)]
  exact Matrix.charpolyEnergy_eq_of_charpoly_eq (by
    rw [← MultiHypergraph.charpoly_eq_adjMatrix_charpoly (divideEdge H hV e e' e''),
      ← charpoly_eq_adjMatrix_charpoly (H.deleteEdge e)]
    exact divideEdge_pair_charpoly_eq_deleteEdge_charpoly hV hdiv he2)

/-- Validity of dividing the bridge `2`-edge `{Sum.inl 0, Sum.inr 0}` into `{Sum.inl 0}` and
`{Sum.inr 0}` in `bridgedTwoCompleteFiveThree`. -/
theorem isSingleEdgeDivision_bridgedTwoCompleteFiveThree_zero :
    IsSingleEdgeDivision bridgedTwoCompleteFiveThree
      {Sum.inl 0, Sum.inr 0} {Sum.inl 0} {Sum.inr 0} :=
  ⟨bridgeEdgeZero_mem_bridgedTwoCompleteFiveThree, Set.singleton_nonempty _,
    Set.singleton_nonempty _, by simp, by ext x; simp [or_comm]⟩

/-- Dividing the bridge `2`-edge `{Sum.inl 0, Sum.inr 0}` of `bridgedTwoCompleteFiveThree` into
`{Sum.inl 0}` and `{Sum.inr 0}` leaves its adjacency energy strictly invariant. -/
theorem bridgedTwoCompleteFiveThree_energy_eq_divideEdge_zero
    (hV : V(bridgedTwoCompleteFiveThree).Finite := Set.toFinite _) :
    energy bridgedTwoCompleteFiveThree =
      MultiHypergraph.energy (divideEdge bridgedTwoCompleteFiveThree hV
        {Sum.inl 0, Sum.inr 0} {Sum.inl 0} {Sum.inr 0}) := by
  rw [bridgedTwoCompleteFiveThree_energy_eq_deleteEdge_zero,
    divideEdge_pair_energy_eq_deleteEdge_energy hV
      isSingleEdgeDivision_bridgedTwoCompleteFiveThree_zero (Set.ncard_pair Sum.inl_ne_inr)]

end ThreePhenomena

end Hypergraph

end Papers.arxiv_2106_07042
