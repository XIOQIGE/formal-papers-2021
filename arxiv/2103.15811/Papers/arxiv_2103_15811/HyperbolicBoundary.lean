module

/- Source paper attribution (adapted work):
   Adapted from: Khazhgali Kozhasov, "On eigenvalues of symmetric matrices with PSD
   principal submatrices", arXiv:2103.15811 (v1, 2021-03-29), https://arxiv.org/abs/2103.15811.
   Copyright (c) 2021 Khazhgali Kozhasov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the license). Modifications: formalized in Lean 4 with additional
   constructive proofs; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_15811.HyperbolicityEmbedding

import Papers.arxiv_2103_15811.StarAndRankOne

/-!
# Vectors in `H(e^4_2)` with at Most One Negative Entry

Constructively formalizes Corollary `` of Kozhasov (`arXiv:2103.15811v1`) under
standard Lean axioms: every vector `lam ∈ H(e^4_2)` having at most one negative entry is a permuted
eigenvalue vector of some `4 × 4` `2`-locally positive semidefinite matrix (`lam ∈ λ(S^{4,2})`).

The proof follows Section 4 (`proofof` Corollary ``, lines 427–442) by sorting
`lam`, handling the nonnegative case directly, and projecting any vector with one negative entry
onto the boundary `e^4_2 = 0` along `(0, 0, 0, 1)` via star-shapedness (`prop:star`), combined with
an explicit constructive proof of the `e^4_2 = 0` boundary realization (Blekherman–Dey–Shu–Sun,
`arXiv:2012.04031`, Theorem 8.1) via rank-`1` perturbations of `2 × 2`-PSD diagonal matrices and the
zero-padding lemma (`lemma1`).

## Main declarations

- `Papers.arxiv_2103_15811.det_diagonal_add_vecMulVec`: matrix determinant lemma for
  `diagonal d + vecMulVec u w` over any commutative ring.
- `Papers.arxiv_2103_15811.mem_permutedEigenvalueSet_four_two_of_boundary`: every antitone
  boundary vector `(m_0, m_1, m_2, -d)` with `m_0 ≥ m_1 ≥ m_2 ≥ 0`, `d > 0`, and `e^4_2 = 0` lies
  in `λ(S^{4,2})`.
- `Papers.arxiv_2103_15811.mem_permutedEigenvalueSet_four_two_of_frontier`: every vector on
  `∂H(e^4_2)` with one negative entry lies in `λ(S^{4,2})`.
- `Papers.arxiv_2103_15811.mem_permutedEigenvalueSet_four_two_of_neg_card_le_one`: any
  `lam ∈ H(e^4_2)` with at most one negative entry belongs to `λ(S^{4,2})`.

## Source correspondence

Corresponds to `locally_symmetric_matrices.tex` (`arXiv:2103.15811v1`):
- Section 1 (``, lines 82–87) and Section 4 (lines 427–442):
  `mem_permutedEigenvalueSet_four_two_of_neg_card_le_one`,
  `mem_permutedEigenvalueSet_four_two_of_frontier`,
  `mem_permutedEigenvalueSet_four_two_of_boundary`.

## Formalization Notes

None for this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_15811

open Finset Matrix Polynomial

section RankOneDeterminant

private lemma det_diagonal_add_partial_vecMulVec {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (d u w : ι → R) (S : Finset ι) :
    (Matrix.of fun i j : ι ↦
        Matrix.diagonal d i j + (if i ∈ S then u i * w j else 0)).det =
      (∏ i : ι, d i) + ∑ i ∈ S, u i * w i * ∏ j ∈ Finset.univ.erase i, d j := by
  induction S using Finset.induction with
  | empty =>
    have heq : (Matrix.of fun i j : ι ↦
        Matrix.diagonal d i j + (if i ∈ (∅ : Finset ι) then u i * w j else 0)) =
        Matrix.diagonal d := by ext i j; simp
    rw [heq, Matrix.det_diagonal, Finset.sum_empty, add_zero]
  | @insert a s ha ih =>
    let M : Matrix ι ι R := Matrix.of fun i j ↦
      Matrix.diagonal d i j + (if i ∈ s then u i * w j else 0)
    have hupd : (Matrix.of fun i j : ι ↦
        Matrix.diagonal d i j + (if i ∈ insert a s then u i * w j else 0)) =
        M.updateRow a (M a + u a • w) := by
      ext i j
      by_cases hia : i = a
      · subst hia; simp [M, ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · simp [M, hia]
    rw [hupd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
      show M.det = (∏ i : ι, d i) + ∑ i ∈ s, u i * w i * ∏ j ∈ Finset.univ.erase i, d j from ih,
      Finset.sum_insert ha]
    have hrow : (M.updateRow a w).det = w a * ∏ j ∈ Finset.univ.erase a, d j := by
      let N : Matrix ι ι R := (Matrix.diagonal d).updateRow a w
      have hMN : M.updateRow a w =
          Matrix.of fun i j ↦ N i j + (if i ∈ s then u i * N a j else 0) := by
        ext i j
        by_cases hia : i = a
        · subst hia; simp [M, N, ha]
        · simp [M, N, hia]
      have hclear : ∀ T : Finset ι, a ∉ T →
          (Matrix.of fun i j ↦ N i j + (if i ∈ T then u i * N a j else 0)).det = N.det := by
        intro T
        induction T using Finset.induction with
        | empty =>
          intro _
          have h0 : (Matrix.of fun i j ↦
              N i j + (if i ∈ (∅ : Finset ι) then u i * N a j else 0)) = N := by
            ext i j; simp
          rw [h0]
        | @insert b t hb iht =>
          intro hat
          have hba : b ≠ a := fun h ↦ hat (h ▸ Finset.mem_insert_self b t)
          have hat' : a ∉ t := fun h ↦ hat (Finset.mem_insert_of_mem h)
          let K : Matrix ι ι R := Matrix.of fun i j ↦
            N i j + (if i ∈ t then u i * N a j else 0)
          have hKa : K a = N a := by ext j; simp [K, hat']
          have hins : (Matrix.of fun i j ↦
              N i j + (if i ∈ insert b t then u i * N a j else 0)) =
              K.updateRow b (K b + u b • K a) := by
            ext i j
            by_cases hib : i = b
            · subst hib; simp [K, hKa, hb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            · simp [K, hib]
          rw [hins, Matrix.det_updateRow_add_smul_self K hba (u b)]
          exact iht hat'
      rw [hMN, hclear s ha, Matrix.det_apply']
      have hsingle : ∀ σ : Equiv.Perm ι, σ ≠ 1 →
          (Equiv.Perm.sign σ : R) * (∏ i : ι, N (σ i) i) = 0 := by
        intro σ hσ
        have hex : ∃ i : ι, σ i ≠ i := by
          by_contra hall
          push Not at hall
          exact hσ (Equiv.ext hall)
        obtain ⟨i, hi⟩ := hex
        have hex2 : ∃ j : ι, σ j ≠ a ∧ σ j ≠ j := by
          by_cases hia : σ i = a
          · have haa : σ a ≠ a := fun h ↦ hi (hia.trans (σ.injective (h.trans hia.symm)))
            exact ⟨a, haa, haa⟩
          · exact ⟨i, hia, hi⟩
        obtain ⟨j, hja, hjj⟩ := hex2
        have hN0 : N (σ j) j = 0 := by simp [N, hja, hjj]
        have hprod0 : (∏ k : ι, N (σ k) k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) hN0
        rw [hprod0, mul_zero]
      rw [Finset.sum_eq_single 1 (fun σ _ hσ ↦ hsingle σ hσ) (by simp)]
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
        Equiv.Perm.coe_one, id_eq]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ N i i) (Finset.mem_univ a)]
      have hNaa : N a a = w a := by simp [N]
      have hNrest : (∏ j ∈ Finset.univ.erase a, N j j) = ∏ j ∈ Finset.univ.erase a, d j :=
        Finset.prod_congr rfl fun j hj ↦ by simp [N, Finset.ne_of_mem_erase hj]
      rw [hNaa, hNrest]
    rw [hrow]
    ring

/-- Matrix determinant lemma over a commutative ring: for diagonal entries `d` and vectors
`u, w : ι → R`, `det (diagonal d + vecMulVec u w) = (∏ i, d i) + ∑ i, u i * w i * ∏ j ≠ i, d j`. -/
theorem det_diagonal_add_vecMulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (d u w : ι → R) :
    (Matrix.diagonal d + Matrix.vecMulVec u w).det =
      (∏ i : ι, d i) + ∑ i : ι, u i * w i * ∏ j ∈ Finset.univ.erase i, d j := by
  have heq : Matrix.diagonal d + Matrix.vecMulVec u w =
      Matrix.of fun i j : ι ↦
        Matrix.diagonal d i j + (if i ∈ (Finset.univ : Finset ι) then u i * w j else 0) := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [heq, det_diagonal_add_partial_vecMulVec]

end RankOneDeterminant

section BoundaryFourTwo

private lemma poly_eq_of_natDegree_le_four {P Q : ℝ[X]}
    (hP : P.natDegree ≤ 4) (hQ : Q.natDegree ≤ 4) (heval : ∀ t : ℝ, P.eval t = Q.eval t) :
    P = Q := by
  rw [← sub_eq_zero]
  by_contra hne
  have hdeg : (P - Q).natDegree ≤ 4 := (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)
  have hsub : ({0, 1, 2, 3, 4} : Finset ℝ) ⊆ (P - Q).roots.toFinset := fun t _ ↦ by
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, Polynomial.eval_sub, heval t, sub_self]
  have hcard5 : ({0, 1, 2, 3, 4} : Finset ℝ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  have h5 : 5 ≤ (P - Q).roots.toFinset.card := hcard5 ▸ Finset.card_le_card hsub
  have hle : (P - Q).roots.toFinset.card ≤ (P - Q).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  omega

private def boundaryThreeMatrix (a0 a1 d s0 s1 s2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => a0      | 0, 1 => s0 * s1  | 0, 2 => s0 * s2
    | 1, 0 => s0 * s1 | 1, 1 => a1       | 1, 2 => -s1 * s2
    | 2, 0 => s0 * s2 | 2, 1 => -s1 * s2 | 2, 2 => d
    | _, _ => 0

private lemma boundaryThreeMatrix_isLocallyPosSemidef {a0 a1 d s0 s1 s2 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hd : 0 ≤ d)
    (hs0 : s0 ^ 2 = a0) (hs1 : s1 ^ 2 = a1) (hs2 : s2 ^ 2 = d) :
    IsLocallyPosSemidef 2 (boundaryThreeMatrix a0 a1 d s0 s1 s2) := by
  have hXh : (boundaryThreeMatrix a0 a1 d s0 s1 s2).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boundaryThreeMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
  refine isLocallyPosSemidef_two_of_diag_and_minors hXh ?_ ?_
  · intro i
    fin_cases i
    · exact ha0
    · exact ha1
    · exact hd
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [boundaryThreeMatrix, Matrix.of_apply]
    · exact absurd rfl hij
    · nlinarith only [hs0, hs1]
    · nlinarith only [hs0, hs2]
    · nlinarith only [hs0, hs1]
    · exact absurd rfl hij
    · nlinarith only [hs1, hs2]
    · nlinarith only [hs0, hs2]
    · nlinarith only [hs1, hs2]
    · exact absurd rfl hij

private lemma boundaryThreeMatrix_det (a0 a1 d s0 s1 s2 t : ℝ)
    (hs0 : s0 ^ 2 = a0) (hs1 : s1 ^ 2 = a1) (hs2 : s2 ^ 2 = d) :
    (Matrix.scalar (Fin 3) t - boundaryThreeMatrix a0 a1 d s0 s1 s2).det =
      t ^ 3 - (a0 + a1 + d) * t ^ 2 + 4 * a0 * a1 * d := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, boundaryThreeMatrix,
    Matrix.of_apply, Fin.isValue]
  norm_num
  have hsq : (s0 * s1) * (s0 * s1) = a0 * a1 ∧
      (s0 * s2) * (s0 * s2) = a0 * d ∧
      (s1 * s2) * (s1 * s2) = a1 * d ∧
      (s0 * s1) * (s1 * s2) * (s0 * s2) = a0 * a1 * d := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (s0 * s1) * (s0 * s1) = s0 ^ 2 * s1 ^ 2 := by ring
        _ = a0 * a1 := by rw [hs0, hs1]
    · calc (s0 * s2) * (s0 * s2) = s0 ^ 2 * s2 ^ 2 := by ring
        _ = a0 * d := by rw [hs0, hs2]
    · calc (s1 * s2) * (s1 * s2) = s1 ^ 2 * s2 ^ 2 := by ring
        _ = a1 * d := by rw [hs1, hs2]
    · calc (s0 * s1) * (s1 * s2) * (s0 * s2) = s0 ^ 2 * s1 ^ 2 * s2 ^ 2 := by ring
        _ = a0 * a1 * d := by rw [hs0, hs1, hs2]
  linear_combination
    -(t - d) * hsq.1 - (t - a1) * hsq.2.1 - (t - a0) * hsq.2.2.1 + 2 * hsq.2.2.2

private lemma three_two_boundary_mem_permutedEigenvalueSet {m0 m1 : ℝ}
    (hm01 : m1 ≤ m0) (hm1_pos : 0 < m1) :
    (![m0, m1, -(m0 * m1 / (m0 + m1))] : Fin 3 → ℝ) ∈ permutedEigenvalueSet 3 2 := by
  have hm0_pos : 0 < m0 := hm1_pos.trans_le hm01
  have hsum_pos : 0 < m0 + m1 := add_pos hm0_pos hm1_pos
  let d : ℝ := m0 * m1 / (m0 + m1)
  have hd_pos : 0 < d := div_pos (mul_pos hm0_pos hm1_pos) hsum_pos
  let S12 : ℝ := (m0 ^ 2 + m1 ^ 2) / (m0 + m1)
  let q : ℝ := m0 ^ 2 + m0 * m1 + m1 ^ 2
  have hq_nn : 0 ≤ q := by positivity
  let Δ : ℝ := (m0 - m1) * √q / (m0 + m1)
  have hΔ_nn : 0 ≤ Δ :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hm01) (Real.sqrt_nonneg q)) hsum_pos.le
  have hprod_eq : S12 ^ 2 - Δ ^ 2 = m0 * m1 := by
    have hsq : √q ^ 2 = q := Real.sq_sqrt hq_nn
    dsimp only [S12, Δ]
    field_simp [hsum_pos.ne']
    rw [hsq]
    dsimp only [q]
    ring
  have hS12_pos : 0 < S12 := div_pos (by positivity) hsum_pos
  let a0 : ℝ := (S12 + Δ) / 2
  let a1 : ℝ := (S12 - Δ) / 2
  have ha0_pos : 0 < a0 := div_pos (add_pos_of_pos_of_nonneg hS12_pos hΔ_nn) (by norm_num)
  have ha01_mul : a0 * a1 = m0 * m1 / 4 := by
    change ((S12 + Δ) / 2) * ((S12 - Δ) / 2) = m0 * m1 / 4
    linear_combination hprod_eq / 4
  have ha1_pos : 0 < a1 :=
    pos_of_mul_pos_right (ha01_mul ▸ div_pos (mul_pos hm0_pos hm1_pos) (by norm_num)) ha0_pos.le
  have ha01_add : a0 + a1 = S12 := by dsimp only [a0, a1]; ring
  let X := boundaryThreeMatrix a0 a1 d (√a0) (√a1) (√d)
  have hXloc : IsLocallyPosSemidef 2 X :=
    boundaryThreeMatrix_isLocallyPosSemidef ha0_pos.le ha1_pos.le hd_pos.le
      (Real.sq_sqrt ha0_pos.le) (Real.sq_sqrt ha1_pos.le) (Real.sq_sqrt hd_pos.le)
  rw [mem_permutedEigenvalueSet_iff_exists_charpoly_eq]
  refine ⟨X, hXloc, ?_⟩
  let P : ℝ[X] := X.charpoly
  let Q : ℝ[X] := ∏ i : Fin 3, (Polynomial.X - Polynomial.C ((![m0, m1, -d] : Fin 3 → ℝ) i))
  change P = Q
  have hPdeg : P.natDegree ≤ 4 := by
    have : P.natDegree = 3 := by simp [P, Matrix.charpoly_natDegree_eq_dim]
    omega
  have hQdeg : Q.natDegree ≤ 4 := by
    have hdeg3 : Q.natDegree = 3 := by
      rw [Polynomial.natDegree_prod Finset.univ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).ne_zero]
      simp
    omega
  refine poly_eq_of_natDegree_le_four hPdeg hQdeg fun t ↦ ?_
  rw [show P.eval t = (Matrix.scalar (Fin 3) t - X).det from Matrix.eval_charpoly X t,
    boundaryThreeMatrix_det a0 a1 d (√a0) (√a1) (√d) t
      (Real.sq_sqrt ha0_pos.le) (Real.sq_sqrt ha1_pos.le) (Real.sq_sqrt hd_pos.le)]
  have hQeval : Q.eval t = (t - m0) * (t - m1) * (t + d) := by
    simp only [Q, Fin.prod_univ_three, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    change (t - m0) * (t - m1) * (t - -d) = _
    ring
  rw [hQeval, ha01_add, show 4 * a0 * a1 * d = 4 * (a0 * a1) * d by ring, ha01_mul]
  dsimp only [S12, d]
  field_simp [hsum_pos.ne']
  ring

private lemma rankOneHalfPerturbation_isLocallyPosSemidef {a u : Fin 4 → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, u i * u i = a i / 2) :
    IsLocallyPosSemidef 2 (Matrix.diagonal a - Matrix.vecMulVec u u) := by
  have hXh : (Matrix.diagonal a - Matrix.vecMulVec u u).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.conjTranspose_apply, star_trivial]
    · simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply,
        Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij),
        Matrix.vecMulVec_apply, mul_comm]
  have hdiag_entry : ∀ k : Fin 4,
      (Matrix.diagonal a - Matrix.vecMulVec u u) k k = a k / 2 := fun k ↦ by
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply, hu k]; ring
  refine isLocallyPosSemidef_two_of_diag_and_minors hXh
    (fun i ↦ hdiag_entry i ▸ div_nonneg (ha i) (by norm_num)) fun i j hij ↦ ?_
  have hij_val : (Matrix.diagonal a - Matrix.vecMulVec u u) i j = -(u i * u j) := by
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, Matrix.vecMulVec_apply, zero_sub]
  rw [hdiag_entry i, hdiag_entry j, hij_val]
  have hsq_ij : (-(u i * u j)) ^ 2 = (a i / 2) * (a j / 2) := by
    calc (-(u i * u j)) ^ 2 = (u i * u i) * (u j * u j) := by ring
      _ = (a i / 2) * (a j / 2) := by rw [hu i, hu j]
  rw [hsq_ij, sub_self]

private lemma rankOneHalfPerturbation_det {r1 m1 r2 : ℝ} {u : Fin 4 → ℝ}
    (hu : ∀ i, u i * u i = (![r1, m1, m1, r2] : Fin 4 → ℝ) i / 2) (t : ℝ) :
    (Matrix.scalar (Fin 4) t - (Matrix.diagonal (![r1, m1, m1, r2] : Fin 4 → ℝ) -
        Matrix.vecMulVec u u)).det =
      t ^ 4 - (m1 + (r1 + r2) / 2) * t ^ 3 +
        (m1 * (r1 * r2) + m1 ^ 2 * (r1 + r2) / 2) * t - m1 ^ 2 * (r1 * r2) := by
  let a : Fin 4 → ℝ := ![r1, m1, m1, r2]
  have hmat_eq :
      Matrix.scalar (Fin 4) t - (Matrix.diagonal a - Matrix.vecMulVec u u) =
        Matrix.diagonal (fun i ↦ t - a i) + Matrix.vecMulVec u u := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        Matrix.add_apply, Matrix.vecMulVec_apply]
      ring
    · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.add_apply, Matrix.vecMulVec_apply, zero_sub, neg_neg, zero_add]
  change (Matrix.scalar (Fin 4) t - (Matrix.diagonal a - Matrix.vecMulVec u u)).det = _
  rw [hmat_eq, det_diagonal_add_vecMulVec]
  have her0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have her1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have her2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have her3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  rw [Fin.prod_univ_four, Fin.sum_univ_four, her0, her1, her2, her3,
    hu 0, hu 1, hu 2, hu 3]
  have hprod_erase : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
      (∏ j ∈ ({x, y, z} : Finset (Fin 4)), (t - a j)) =
        (t - a x) * (t - a y) * (t - a z) := fun x y z hxy hxz hyz ↦ by
    rw [Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz, mul_assoc]
  rw [hprod_erase 1 2 3 (by decide) (by decide) (by decide),
    hprod_erase 0 2 3 (by decide) (by decide) (by decide),
    hprod_erase 0 1 3 (by decide) (by decide) (by decide),
    hprod_erase 0 1 2 (by decide) (by decide) (by decide)]
  have ha_eq : a = ![r1, m1, m1, r2] := rfl
  have hv0 : (![r1, m1, m1, r2] : Fin 4 → ℝ) 0 = r1 := rfl
  have hv1 : (![r1, m1, m1, r2] : Fin 4 → ℝ) 1 = m1 := rfl
  have hv2 : (![r1, m1, m1, r2] : Fin 4 → ℝ) 2 = m1 := rfl
  have hv3 : (![r1, m1, m1, r2] : Fin 4 → ℝ) 3 = r2 := rfl
  rw [ha_eq, hv0, hv1, hv2, hv3]
  ring

private lemma four_two_pos_boundary_mem_permutedEigenvalueSet {m0 m1 m2 : ℝ}
    (hm01 : m1 ≤ m0) (hm12 : m2 ≤ m1) (hm2_pos : 0 < m2) :
    (![m0, m1, m2, -((m0 * m1 + m0 * m2 + m1 * m2) / (m0 + m1 + m2))] : Fin 4 → ℝ) ∈
      permutedEigenvalueSet 4 2 := by
  have hm1_pos : 0 < m1 := hm2_pos.trans_le hm12
  have hm0_pos : 0 < m0 := hm1_pos.trans_le hm01
  let S : ℝ := m0 + m1 + m2
  have hS_pos : 0 < S := by dsimp [S]; positivity
  let E : ℝ := m0 * m1 + m0 * m2 + m1 * m2
  have hE_pos : 0 < E := by dsimp [E]; positivity
  let d : ℝ := E / S
  have hd_pos : 0 < d := div_pos hE_pos hS_pos
  let b : ℝ := 2 * (m0 ^ 2 + m0 * m2 + m2 ^ 2) / S
  let c : ℝ := m0 * m2 * d / m1
  have hb_pos : 0 < b := div_pos (by positivity) hS_pos
  have hc_pos : 0 < c := div_pos (mul_pos (mul_pos hm0_pos hm2_pos) hd_pos) hm1_pos
  have hdisc_eq :
      b ^ 2 - 4 * c =
        4 * ((m0 + m2) * (m0 ^ 2 - m1 * m2) * (m0 * m1 - m2 ^ 2)) / (m1 * S ^ 2) := by
    dsimp only [b, c, d, E, S]
    field_simp [hS_pos.ne', hm1_pos.ne']
    ring
  have hdisc_nn : 0 ≤ b ^ 2 - 4 * c := by
    rw [hdisc_eq]
    have hf1 : 0 ≤ m0 + m2 := by positivity
    have hf2 : 0 ≤ m0 ^ 2 - m1 * m2 := by
      have : m1 * m2 ≤ m0 * m0 := mul_le_mul hm01 (hm12.trans hm01) hm2_pos.le hm0_pos.le
      nlinarith only [this]
    have hf3 : 0 ≤ m0 * m1 - m2 ^ 2 := by
      have : m2 * m2 ≤ m0 * m1 := mul_le_mul (hm12.trans hm01) hm12 hm2_pos.le hm0_pos.le
      nlinarith only [this]
    exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hf1 hf2) hf3))
      (mul_nonneg hm1_pos.le (sq_nonneg S))
  let δ : ℝ := √(b ^ 2 - 4 * c)
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ_sq : δ ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc_nn
  let r1 : ℝ := (b + δ) / 2
  let r2 : ℝ := (b - δ) / 2
  have hr1_pos : 0 < r1 := div_pos (add_pos_of_pos_of_nonneg hb_pos hδ_nn) (by norm_num)
  have hr_mul : r1 * r2 = c := by
    change ((b + δ) / 2) * ((b - δ) / 2) = c
    linear_combination -hδ_sq / 4
  have hr_add : r1 + r2 = b := by dsimp only [r1, r2]; ring
  have hr2_pos : 0 < r2 := pos_of_mul_pos_right (hr_mul.symm ▸ hc_pos) hr1_pos.le
  let a : Fin 4 → ℝ := ![r1, m1, m1, r2]
  have ha_pos : ∀ i : Fin 4, 0 < a i := fun i ↦ by
    fin_cases i
    · exact hr1_pos
    · exact hm1_pos
    · exact hm1_pos
    · exact hr2_pos
  let u : Fin 4 → ℝ := fun i ↦ √(a i / 2)
  have hu_sq : ∀ i : Fin 4, u i * u i = a i / 2 := fun i ↦
    Real.mul_self_sqrt (div_nonneg (ha_pos i).le (by norm_num))
  let X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal a - Matrix.vecMulVec u u
  have hXloc : IsLocallyPosSemidef 2 X :=
    rankOneHalfPerturbation_isLocallyPosSemidef (fun i ↦ (ha_pos i).le) hu_sq
  rw [mem_permutedEigenvalueSet_iff_exists_charpoly_eq]
  refine ⟨X, hXloc, ?_⟩
  let P : ℝ[X] := X.charpoly
  let Q : ℝ[X] := ∏ i : Fin 4, (Polynomial.X - Polynomial.C ((![m0, m1, m2, -d] : Fin 4 → ℝ) i))
  change P = Q
  have hPdeg : P.natDegree ≤ 4 := by simp [P, Matrix.charpoly_natDegree_eq_dim]
  have hQdeg : Q.natDegree ≤ 4 := by
    rw [Polynomial.natDegree_prod Finset.univ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).ne_zero]
    simp
  refine poly_eq_of_natDegree_le_four hPdeg hQdeg fun t ↦ ?_
  rw [show P.eval t = (Matrix.scalar (Fin 4) t - X).det from Matrix.eval_charpoly X t,
    show X = Matrix.diagonal (![r1, m1, m1, r2] : Fin 4 → ℝ) - Matrix.vecMulVec u u from rfl,
    rankOneHalfPerturbation_det hu_sq t, hr_add, hr_mul]
  have hQeval : Q.eval t = (t - m0) * (t - m1) * (t - m2) * (t + d) := by
    simp only [Q, Fin.prod_univ_four, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    change (t - m0) * (t - m1) * (t - m2) * (t - -d) = _
    ring
  rw [hQeval]
  dsimp only [b, c, d, E, S]
  field_simp [hS_pos.ne', hm1_pos.ne']
  ring

private lemma card_neg_comp_perm {n : ℕ} (f : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun i : Fin n ↦ (f ∘ τ) i < 0).card =
      (Finset.univ.filter fun i : Fin n ↦ f i < 0).card := by
  refine Finset.card_bij (fun i _ ↦ τ i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ τ.injective h) fun j hj ↦ ?_
  exact ⟨τ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa using (Finset.mem_filter.mp hj).2⟩, τ.apply_symm_apply j⟩

private lemma nonneg_two_of_neg_card_le_one {x : Fin 4 → ℝ} (hx3 : x 3 < 0)
    (hneg : (Finset.univ.filter fun i : Fin 4 ↦ x i < 0).card ≤ 1) :
    0 ≤ x 2 := by
  by_contra h2_neg
  have h2_lt : x 2 < 0 := not_le.mp h2_neg
  have hsub : ({2, 3} : Finset (Fin 4)) ⊆ Finset.univ.filter fun i : Fin 4 ↦ x i < 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2_lt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3⟩
  have h2_le := (show ({2, 3} : Finset (Fin 4)).card = 2 by decide) ▸ Finset.card_le_card hsub
  omega

private lemma sum_top_three_pos_of_mem_esymmHyperbolicityCone {μ : Fin 4 → ℝ}
    (hcone : μ ∈ esymmHyperbolicityCone 4 2)
    (h0 : 0 ≤ μ 0) (h1 : 0 ≤ μ 1) (h2 : 0 ≤ μ 2) (h3 : μ 3 < 0) :
    0 < μ 0 + μ 1 + μ 2 := by
  by_contra hnp
  push Not at hnp
  have h0_z : μ 0 = 0 := by linarith only [h0, h1, h2, hnp]
  have h1_z : μ 1 = 0 := by linarith only [h0, h1, h2, hnp]
  have h2_z : μ 2 = 0 := by linarith only [h0, h1, h2, hnp]
  have ht_root :
      MvPolynomial.eval (fun i : Fin 4 ↦ μ i + (-μ 3 / 2))
        (MvPolynomial.esymm (Fin 4) ℝ 2) = 0 := by
    rw [eval_esymm_four_two, h0_z, h1_z, h2_z]
    ring
  have hle : -μ 3 / 2 ≤ 0 :=
    (mem_esymmHyperbolicityCone_iff (by decide : 2 ≤ 4)).mp hcone (-μ 3 / 2) ht_root
  linarith only [hle, h3]

private lemma fourth_entry_eq_of_eval_esymm_four_two_eq_zero {x : Fin 4 → ℝ}
    (hsum : 0 < x 0 + x 1 + x 2)
    (hes : MvPolynomial.eval x (MvPolynomial.esymm (Fin 4) ℝ 2) = 0) :
    x 3 = -((x 0 * x 1 + x 0 * x 2 + x 1 * x 2) / (x 0 + x 1 + x 2)) := by
  rw [eval_esymm_four_two] at hes
  apply eq_neg_iff_add_eq_zero.mpr
  rw [add_comm, div_add' _ _ _ hsum.ne', div_eq_zero_iff]
  left
  linarith only [hes]

/-- Constructive boundary realization (Blekherman–Dey–Shu–Sun, Theorem 8.1): every antitone
vector `μ ∈ H(e^4_2)` on the boundary `e^4_2(μ) = 0` with `0 ≤ μ 2` and `μ 3 < 0` belongs to
`λ(S^{4,2})`. -/
theorem mem_permutedEigenvalueSet_four_two_of_boundary {μ : Fin 4 → ℝ}
    (hcone : μ ∈ esymmHyperbolicityCone 4 2) (hanti : Antitone μ)
    (h2 : 0 ≤ μ 2) (h3 : μ 3 < 0)
    (hes : MvPolynomial.eval μ (MvPolynomial.esymm (Fin 4) ℝ 2) = 0) :
    μ ∈ permutedEigenvalueSet 4 2 := by
  have h0 : 0 ≤ μ 0 := h2.trans (hanti (by decide : (0 : Fin 4) ≤ 2))
  have h1 : 0 ≤ μ 1 := h2.trans (hanti (by decide : (1 : Fin 4) ≤ 2))
  have h012_pos : 0 < μ 0 + μ 1 + μ 2 :=
    sum_top_three_pos_of_mem_esymmHyperbolicityCone hcone h0 h1 h2 h3
  have hμ1_pos : 0 < μ 1 := by
    by_contra hnp
    push Not at hnp
    have h1_z : μ 1 = 0 := le_antisymm hnp h1
    have h2_z : μ 2 = 0 := le_antisymm ((hanti (by decide : (1 : Fin 4) ≤ 2)).trans hnp) h2
    have h0_pos : 0 < μ 0 := by linarith only [h012_pos, h1_z, h2_z]
    have hes' := hes
    rw [eval_esymm_four_two, h1_z, h2_z] at hes'
    nlinarith only [hes', h0_pos, h3]
  have hμ3_eq : μ 3 = -((μ 0 * μ 1 + μ 0 * μ 2 + μ 1 * μ 2) / (μ 0 + μ 1 + μ 2)) :=
    fourth_entry_eq_of_eval_esymm_four_two_eq_zero h012_pos hes
  rcases h2.eq_or_lt with h2_eq | h2_pos
  · have h3mem := three_two_boundary_mem_permutedEigenvalueSet
      (hanti (by decide : (0 : Fin 4) ≤ 1)) hμ1_pos
    have happ := finAppend_zero_mem_permutedEigenvalueSet (n' := 3) (m := 1) (k := 2) (by decide)
      h3mem
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    have hperm := (comp_perm_mem_permutedEigenvalueSet_iff σ).mpr happ
    have heq_μ : (Fin.append (![μ 0, μ 1, -(μ 0 * μ 1 / (μ 0 + μ 1))] : Fin 3 → ℝ)
        (0 : Fin 1 → ℝ)) ∘ σ = μ := by
      ext i
      fin_cases i
      · rfl
      · rfl
      · change (Fin.append (![μ 0, μ 1, -(μ 0 * μ 1 / (μ 0 + μ 1))] : Fin 3 → ℝ)
          (0 : Fin 1 → ℝ)) (Fin.natAdd 3 (0 : Fin 1)) = μ 2
        rw [Fin.append_right, Pi.zero_apply, h2_eq]
      · change (Fin.append (![μ 0, μ 1, -(μ 0 * μ 1 / (μ 0 + μ 1))] : Fin 3 → ℝ)
          (0 : Fin 1 → ℝ)) (Fin.castAdd 1 (2 : Fin 3)) = μ 3
        rw [Fin.append_left]
        change -(μ 0 * μ 1 / (μ 0 + μ 1)) = μ 3
        rw [hμ3_eq, ← h2_eq]
        ring
    rwa [heq_μ] at hperm
  · have h4mem := four_two_pos_boundary_mem_permutedEigenvalueSet
      (hanti (by decide : (0 : Fin 4) ≤ 1)) (hanti (by decide : (1 : Fin 4) ≤ 2)) h2_pos
    have heq_μ :
        (![μ 0, μ 1, μ 2, -((μ 0 * μ 1 + μ 0 * μ 2 + μ 1 * μ 2) / (μ 0 + μ 1 + μ 2))] :
          Fin 4 → ℝ) = μ := by
      ext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · exact hμ3_eq.symm
    rwa [heq_μ] at h4mem

/-- Boundary realization on the topological frontier `∂H(e^4_2)`: every vector
`μ ∈ frontier (esymmHyperbolicityCone 4 2)` with exactly one negative entry belongs to
`λ(S^{4,2})`. -/
theorem mem_permutedEigenvalueSet_four_two_of_frontier {μ : Fin 4 → ℝ}
    (hfront : μ ∈ frontier (esymmHyperbolicityCone 4 2))
    (hneg : (Finset.univ.filter fun i : Fin 4 ↦ μ i < 0).card = 1) :
    μ ∈ permutedEigenvalueSet 4 2 := by
  have hh : (MvPolynomial.esymm (Fin 4) ℝ 2).IsHyperbolic 2 (fun _ ↦ 1) :=
    MvPolynomial.isHyperbolic_esymm (by decide)
  have hμ_cone : μ ∈ esymmHyperbolicityCone 4 2 :=
    frontier_subset_iff_isClosed.mpr (MvPolynomial.isClosed_hyperbolicityCone hh) hfront
  have hμ_es : MvPolynomial.eval μ (MvPolynomial.esymm (Fin 4) ℝ 2) = 0 :=
    (mem_frontier_esymmHyperbolicityCone_iff (by decide) hμ_cone).mp hfront
  let τ : Equiv.Perm (Fin 4) := Tuple.sortDesc μ
  let ν : Fin 4 → ℝ := μ ∘ τ
  have hν_anti : Antitone ν := Tuple.antitone_sortDesc μ
  have hν_cone : ν ∈ esymmHyperbolicityCone 4 2 :=
    (comp_perm_mem_esymmHyperbolicityCone_iff (by decide) τ).mpr hμ_cone
  have hν_es : MvPolynomial.eval ν (MvPolynomial.esymm (Fin 4) ℝ 2) = 0 := by
    rw [eval_esymm_comp_perm, hμ_es]
  have hν_neg : (Finset.univ.filter fun i : Fin 4 ↦ ν i < 0).card = 1 :=
    (card_neg_comp_perm μ τ).trans hneg
  have hν3 : ν 3 < 0 := by
    by_contra h3_nn
    have h3_le : 0 ≤ ν 3 := not_lt.mp h3_nn
    have hempty : (Finset.univ.filter fun i : Fin 4 ↦ ν i < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦
        not_lt.mpr (h3_le.trans (hν_anti (Fin.le_last i)))
    rw [hempty, Finset.card_empty] at hν_neg
    omega
  have hν2 : 0 ≤ ν 2 :=
    nonneg_two_of_neg_card_le_one hν3 hν_neg.le
  exact (comp_perm_mem_permutedEigenvalueSet_iff τ).mp
    (mem_permutedEigenvalueSet_four_two_of_boundary hν_cone hν_anti hν2 hν3 hν_es)

/-- Corollary (``): every vector `lam ∈ H(e^4_2)` with at most one negative entry
is a permuted eigenvalue vector of some `2`-locally PSD matrix in `S^{4,2}`. -/
theorem mem_permutedEigenvalueSet_four_two_of_neg_card_le_one {lam : Fin 4 → ℝ}
    (hlam : lam ∈ esymmHyperbolicityCone 4 2)
    (hneg : (Finset.univ.filter fun i : Fin 4 ↦ lam i < 0).card ≤ 1) :
    lam ∈ permutedEigenvalueSet 4 2 := by
  let τ : Equiv.Perm (Fin 4) := Tuple.sortDesc lam
  let μ : Fin 4 → ℝ := lam ∘ τ
  have hμ_anti : Antitone μ := Tuple.antitone_sortDesc lam
  have hμ_cone : μ ∈ esymmHyperbolicityCone 4 2 :=
    (comp_perm_mem_esymmHyperbolicityCone_iff (by decide) τ).mpr hlam
  have hμ_neg : (Finset.univ.filter fun i : Fin 4 ↦ μ i < 0).card ≤ 1 :=
    (card_neg_comp_perm lam τ).trans_le hneg
  suffices hμ_mem : μ ∈ permutedEigenvalueSet 4 2 by
    exact (comp_perm_mem_permutedEigenvalueSet_iff τ).mp hμ_mem
  by_cases h3_nn : 0 ≤ μ 3
  · exact mem_permutedEigenvalueSet_of_nonneg fun i ↦ h3_nn.trans (hμ_anti (Fin.le_last i))
  · have h3_lt : μ 3 < 0 := not_le.mp h3_nn
    have h2_nn : 0 ≤ μ 2 := nonneg_two_of_neg_card_le_one h3_lt hμ_neg
    have h1_nn : 0 ≤ μ 1 := h2_nn.trans (hμ_anti (by decide : (1 : Fin 4) ≤ 2))
    have h0_nn : 0 ≤ μ 0 := h1_nn.trans (hμ_anti (by decide : (0 : Fin 4) ≤ 1))
    have hes_nn : 0 ≤ MvPolynomial.eval μ (MvPolynomial.esymm (Fin 4) ℝ 2) :=
      eval_esymm_nonneg_of_mem_esymmHyperbolicityCone (by decide) hμ_cone
    have hsum_pos : 0 < μ 0 + μ 1 + μ 2 :=
      sum_top_three_pos_of_mem_esymmHyperbolicityCone hμ_cone h0_nn h1_nn h2_nn h3_lt
    let s : ℝ := MvPolynomial.eval μ (MvPolynomial.esymm (Fin 4) ℝ 2) / (μ 0 + μ 1 + μ 2)
    have hs_nn : 0 ≤ s := div_nonneg hes_nn hsum_pos.le
    let ν : Fin 4 → ℝ := ![μ 0, μ 1, μ 2, μ 3 - s]
    have hν0 : ν 0 = μ 0 := rfl
    have hν1 : ν 1 = μ 1 := rfl
    have hν2_eq : ν 2 = μ 2 := rfl
    have hν3_eq : ν 3 = μ 3 - s := rfl
    have hν_eq_if : ∀ i : Fin 4, ν i = if i = 3 then μ 3 - s else μ i := fun i ↦ by
      fin_cases i <;> rfl
    have hν_anti : Antitone ν := by
      intro i j hij
      rw [hν_eq_if i, hν_eq_if j]
      by_cases hi3 : i = 3 <;> by_cases hj3 : j = 3 <;> simp only [hi3, hj3, ↓reduceIte]
      · exact le_rfl
      · subst hi3
        exact absurd (Fin.le_last j) (not_le.mpr (lt_of_le_of_ne hij (Ne.symm hj3)))
      · subst hj3
        exact (sub_le_self _ hs_nn).trans (hμ_anti hij)
      · exact hμ_anti hij
    have hν2 : 0 ≤ ν 2 := h2_nn
    have hν3 : ν 3 < 0 := by rw [hν3_eq]; linarith only [h3_lt, hs_nn]
    have hν_es : MvPolynomial.eval ν (MvPolynomial.esymm (Fin 4) ℝ 2) = 0 := by
      rw [eval_esymm_four_two, hν0, hν1, hν2_eq, hν3_eq]
      have hes_μ := eval_esymm_four_two μ
      dsimp only [s]
      field_simp [hsum_pos.ne']
      linear_combination (μ 0 + μ 1 + μ 2) * hes_μ.symm
    have hν_cone : ν ∈ esymmHyperbolicityCone 4 2 := by
      rw [mem_esymmHyperbolicityCone_iff (by decide)]
      intro u hu
      have hu_eq :
          MvPolynomial.eval (fun i : Fin 4 ↦ ν i + u) (MvPolynomial.esymm (Fin 4) ℝ 2) =
            6 * u ^ 2 + (3 * (μ 0 + μ 1 + μ 2 + (μ 3 - s))) * u +
              MvPolynomial.eval ν (MvPolynomial.esymm (Fin 4) ℝ 2) := by
        rw [eval_esymm_four_two, eval_esymm_four_two, hν0, hν1, hν2_eq, hν3_eq]
        ring
      rw [hu_eq, hν_es, add_zero] at hu
      by_contra hu_pos
      push Not at hu_pos
      have hcoef_pos : 0 < 6 * u + 3 * (μ 0 + μ 1 + μ 2 + (μ 3 - s)) := by
        have htr_pos : 0 < μ 0 + μ 1 + μ 2 + (μ 3 - s) := by
          rw [← hν3_eq, fourth_entry_eq_of_eval_esymm_four_two_eq_zero (x := ν) hsum_pos hν_es]
          have hnum : 0 < (μ 0 + μ 1 + μ 2) ^ 2 - (μ 0 * μ 1 + μ 0 * μ 2 + μ 1 * μ 2) := by
            nlinarith only [sq_nonneg (μ 0), sq_nonneg (μ 1), sq_nonneg (μ 2),
              sq_pos_of_pos hsum_pos]
          calc 0 < ((μ 0 + μ 1 + μ 2) ^ 2 - (μ 0 * μ 1 + μ 0 * μ 2 + μ 1 * μ 2)) /
                (μ 0 + μ 1 + μ 2) := div_pos hnum hsum_pos
            _ = μ 0 + μ 1 + μ 2 +
                -((μ 0 * μ 1 + μ 0 * μ 2 + μ 1 * μ 2) / (μ 0 + μ 1 + μ 2)) := by
              field_simp [hsum_pos.ne']
              ring
        linarith only [hu_pos, htr_pos]
      have hprod_pos : 0 < u * (6 * u + 3 * (μ 0 + μ 1 + μ 2 + (μ 3 - s))) :=
        mul_pos hu_pos hcoef_pos
      have hfac : u * (6 * u + 3 * (μ 0 + μ 1 + μ 2 + (μ 3 - s))) = 0 := by
        linear_combination hu
      linarith only [hprod_pos, hfac]
    have hν_mem : ν ∈ permutedEigenvalueSet 4 2 :=
      mem_permutedEigenvalueSet_four_two_of_boundary hν_cone hν_anti hν2 hν3 hν_es
    let lamPlus : Fin 4 → ℝ := ![0, 0, 0, s]
    have hplus : ∀ i : Fin 4, 0 ≤ lamPlus i := fun i ↦ by fin_cases i <;> simp [lamPlus, hs_nn]
    have hsum_mem := add_nonneg_mem_permutedEigenvalueSet hν_mem hplus
    have hsum_eq : ν + lamPlus = μ := by ext i; fin_cases i <;> simp [ν, lamPlus]
    rwa [hsum_eq] at hsum_mem

end BoundaryFourTwo

end Papers.arxiv_2103_15811

end
