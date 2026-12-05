module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
"Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory",
arXiv:2108.08159 (staged source HieuVuHoa_Ver10.tex), https://arxiv.org/abs/2108.08159.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Matrix.SchurTriangular

/-!
# Simultaneous Triangularization of Commuting Matrices and Endomorphisms

This module formalizes the simultaneous complex unitary upper triangularization and real
orthogonal block upper triangularization results of Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
*Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory*
(`arXiv:2108.08159`, staged source `HieuVuHoa_Ver10.tex`), proved under standard Lean axioms:

1. **Simultaneous complex unitary triangularization**: every pairwise commuting set of complex
   $n \times n$ matrices is simultaneously conjugated by a unitary matrix $T$ so that $T^{-1} A T$
   is upper triangular.
2. **Simultaneous real orthogonal block triangularization**: every pairwise commuting set of real
   $n \times n$ matrices is simultaneously conjugated by an orthogonal matrix $T$ so that
   $T^{-1} A T$ is block upper triangular with diagonal blocks of size $1$ or $2$.
3. **Real endomorphism basis and dual-orbit bounds**: every pairwise commuting family of real
   endomorphisms of a finite-dimensional real vector space $V$ admits a block upper-triangular
   basis with blocks of size $1$ or $2$, and on nontrivial $V$ every commuting subspace
   $W \le \mathrm{End}_{\mathbb{R}}(V)$ admits a nonzero linear functional $\varphi \in V^*$ whose
   precomposition orbit $\{\varphi \circ f \mid f \in W\}$ has dimension at most $2$.

## Main declarations

- `Papers.arxiv_2108_08159.exists_mem_unitaryGroup_forall_inv_mul_mul_isUpperTriangular`:
  simultaneous unitary upper triangularization $T^{-1} A T$ of a commuting set of complex matrices.
- `Papers.arxiv_2108_08159.exists_mem_orthogonalGroup_forall_blockTriangular_of_commute`:
  simultaneous orthogonal block upper triangularization $T^{-1} A T$ of a commuting set of real
  $n \times n$ matrices with diagonal blocks of size $1$ or $2$.
- `Papers.arxiv_2108_08159.exists_basis_forall_toMatrix_blockTriangular_of_commute`: basis version
  of real commuting block upper triangularization with diagonal blocks of size $1$ or $2$.
- `Papers.arxiv_2108_08159.exists_dual_ne_zero_finrank_map_comp_le_two_of_commute`,
  `Papers.arxiv_2108_08159.exists_dual_ne_zero_finrank_span_comp_le_two_of_commute`: existence
  of a nonzero $\varphi \in V^*$ such that $\{\varphi \circ f \mid f \in W\}$ spans a subspace of
  dimension at most $2$ for any commuting subspace $W \le \mathrm{End}_{\mathbb{R}}(V)$.

## Source correspondence

In `HieuVuHoa_Ver10.tex` (`arXiv:2108.08159`):
- Proposition 2.7 (item (i), line 236):
  `Papers.arxiv_2108_08159.exists_mem_unitaryGroup_forall_inv_mul_mul_isUpperTriangular`.
- Proposition 2.7 (item (ii), line 237) and Theorem 3.6 (Case 2 rank bound,
  lines 586–599):
  `Papers.arxiv_2108_08159.exists_mem_orthogonalGroup_forall_blockTriangular_of_commute`,
  `Papers.arxiv_2108_08159.exists_basis_forall_toMatrix_blockTriangular_of_commute`,
  `Papers.arxiv_2108_08159.exists_dual_ne_zero_finrank_map_comp_le_two_of_commute`,
  `Papers.arxiv_2108_08159.exists_dual_ne_zero_finrank_span_comp_le_two_of_commute`.
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open Matrix
open scoped InnerProductSpace Matrix

/-! ### Simultaneous Complex Unitary and Real Orthogonal Block Triangularization -/

/-- **Simultaneous unitary upper triangularization**: for any pairwise commuting set `S` of complex
square matrices on a finite linearly ordered index set `n`, there exists a unitary matrix
`T ∈ unitaryGroup n ℂ` such that `T⁻¹ * A * T` is upper triangular for every `A ∈ S`. -/
theorem exists_mem_unitaryGroup_forall_inv_mul_mul_isUpperTriangular
    {n : Type*} [Fintype n] [LinearOrder n] [DecidableEq n] {S : Set (Matrix n n ℂ)}
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) :
    ∃ T ∈ unitaryGroup n ℂ, ∀ A ∈ S, (T⁻¹ * A * T).IsUpperTriangular := by
  have hdec : ‹DecidableEq n› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  have hpair : S.Pairwise Commute := fun A hA B hB _ ↦ hcomm A hA B hB
  obtain ⟨T, hT, htri⟩ := exists_mem_unitaryGroup_forall_isUpperTriangular_of_commute hpair
  have hT_inv : T⁻¹ = star T := Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hT)
  exact ⟨T, hT, fun A hA ↦ hT_inv.symm ▸ htri A hA⟩

private lemma exists_common_complex_eigenvector_of_commute {n : ℕ} (hn : 0 < n)
    {S : Set (Matrix (Fin n) (Fin n) ℝ)} (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) :
    ∃ w : Fin n → ℂ, w ≠ 0 ∧
      ∀ A ∈ S, ∃ μ : ℂ, (A.map Complex.ofRealHom) *ᵥ w = μ • w := by
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  have hpair : (φ '' S).Pairwise Commute := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _
    rw [commute_iff_eq, ← map_mul, ← map_mul, hcomm A hA B hB]
  obtain ⟨U, hU, htri⟩ := exists_mem_unitaryGroup_forall_isUpperTriangular_of_commute hpair
  let i0 : Fin n := ⟨0, hn⟩
  let w : Fin n → ℂ := fun i ↦ U i i0
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h1 : (star U * U) i0 i0 = 1 := by
      rw [Unitary.star_mul_self_of_mem hU, one_apply_eq]
    rw [Matrix.mul_apply] at h1
    have h0 : ∑ j : Fin n, (star U) i0 j * U j i0 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hUj : U j i0 = 0 := congrFun hw0 j
        rw [hUj, mul_zero]
    exact one_ne_zero (h1.symm.trans h0)
  refine ⟨w, hw_ne, fun A hA ↦ ?_⟩
  have hR_tri : (star U * φ A * U).IsUpperTriangular := htri (φ A) ⟨A, hA, rfl⟩
  have hAU : φ A * U = U * (star U * φ A * U) := by
    simp only [← Matrix.mul_assoc]
    rw [mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
  refine ⟨(star U * φ A * U) i0 i0, funext fun i ↦ ?_⟩
  have hentry := congrFun (congrFun hAU i) i0
  have hlhs : (φ A * U) i i0 = ((A.map Complex.ofRealHom) *ᵥ w) i := by
    simp [φ, Matrix.mul_apply, mulVec, dotProduct, w]
  have hrhs : (U * (star U * φ A * U)) i i0 = (star U * φ A * U) i0 i0 * w i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · exact mul_comm _ _
    · intro j _ hj
      have hij : i0 < j := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
      have hzero : (star U * φ A * U) j i0 = 0 := hR_tri hij
      rw [hzero, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ i0) h
  simpa [Pi.smul_apply, smul_eq_mul, hlhs, hrhs] using hentry

private lemma exists_invariant_subspace_finrank_one_or_two {n : ℕ} (hn : 3 ≤ n)
    {S : Set (Matrix (Fin n) (Fin n) ℝ)} (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2) ∧
      ∀ A ∈ S, ∀ x ∈ W, toEuclideanLin A x ∈ W := by
  obtain ⟨w, hw_ne, hw_eig⟩ :=
    exists_common_complex_eigenvector_of_commute (by omega : 0 < n) hcomm
  let u : Fin n → ℝ := fun i ↦ (w i).re
  let v : Fin n → ℝ := fun i ↦ (w i).im
  let uE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {uE, vE}
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    apply hw_ne
    ext i
    have hu0 : uE = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span (by simp))
    have hv0 : vE = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span (by simp))
    exact Complex.ext (congrFun (congrArg WithLp.ofLp hu0) i)
      (congrFun (congrArg WithLp.ofLp hv0) i)
  have hk_pos : 0 < Module.finrank ℝ W := by
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne_bot
    exact Module.finrank_pos
  have hk_le : Module.finrank ℝ W ≤ 2 := by
    classical
    simpa [W] using (finrank_span_le_card ({uE, vE} : Set (EuclideanSpace ℝ (Fin n)))).trans
      (by simpa using Finset.card_insert_le uE {vE})
  refine ⟨W, by omega, fun A hA ↦ ?_⟩
  obtain ⟨μ, hμ⟩ := hw_eig A hA
  have hAu : toEuclideanLin A uE = μ.re • uE - μ.im • vE := by
    ext i
    have hi := congrArg Complex.re (congrFun hμ i)
    simp only [mulVec, dotProduct, map_apply, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      at hi
    simpa [toLpLin_apply, mulVec, dotProduct, uE, vE, u, v, sub_eq_add_neg] using hi
  have hAv : toEuclideanLin A vE = μ.im • uE + μ.re • vE := by
    ext i
    have hi := congrArg Complex.im (congrFun hμ i)
    simp only [mulVec, dotProduct, map_apply, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      at hi
    simpa [toLpLin_apply, mulVec, dotProduct, uE, vE, u, v, add_comm] using hi
  have hu_mem : uE ∈ W := Submodule.subset_span (by simp)
  have hv_mem : vE ∈ W := Submodule.subset_span (by simp)
  have hmap : W ≤ W.comap (toEuclideanLin A) := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · change toEuclideanLin A uE ∈ W
      rw [hAu]
      exact W.sub_mem (W.smul_mem μ.re hu_mem) (W.smul_mem μ.im hv_mem)
    · change toEuclideanLin A vE ∈ W
      rw [hAv]
      exact W.add_mem (W.smul_mem μ.im hu_mem) (W.smul_mem μ.re hv_mem)
  exact fun x hx ↦ hmap hx

private lemma exists_orthogonal_block_split_real {k r n : ℕ} (hn : 0 < n) (hkr : k + r = n)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hk : Module.finrank ℝ W = k)
    (hr : Module.finrank ℝ ↥Wᗮ = r) {S : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hW_inv : ∀ A ∈ S, ∀ x ∈ W, toEuclideanLin A x ∈ W) :
    let e_sum : Fin k ⊕ Fin r ≃ Fin n := finSumFinEquiv.trans (finCongr hkr)
    ∃ Q ∈ orthogonalGroup (Fin n) ℝ, ∀ A ∈ S, ∀ (j : Fin r) (i : Fin k),
      (star Q * A * Q) (e_sum (Sum.inr j)) (e_sum (Sum.inl i)) = 0 := by
  intro e_sum
  let E := EuclideanSpace ℝ (Fin n)
  let bW : OrthonormalBasis (Fin k) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hk)
  let bWp : OrthonormalBasis (Fin r) ℝ ↥Wᗮ := (stdOrthonormalBasis ℝ ↥Wᗮ).reindex (finCongr hr)
  let v_fam : Fin n → E := fun idx ↦
    Sum.elim (fun i ↦ (bW i : E)) (fun j ↦ (bWp j : E)) (e_sum.symm idx)
  have hv_orth : Orthonormal ℝ v_fam := by
    rw [orthonormal_iff_ite]; intro x y; simp only [v_fam]
    rcases hx : e_sum.symm x with i1 | j1 <;> rcases hy : e_sum.symm y with i2 | j2
    · have hxy : (x = y) ↔ (i1 = i2) := by
        rw [← e_sum.symm.injective.eq_iff, hx, hy, Sum.inl.injEq]
      rw [Sum.elim_inl, Sum.elim_inl, ← Submodule.coe_inner,
        orthonormal_iff_ite.mp bW.orthonormal i1 i2]
      by_cases h : i1 = i2 <;> [simp [h, hxy.mpr h]; simp [h, mt hxy.mp h]]
    · rw [ite_eq_right_iff.mpr fun hc ↦ by rw [hc, hy] at hx; cases hx]
      exact Submodule.inner_right_of_mem_orthogonal (bW i1).2 (bWp j2).2
    · rw [ite_eq_right_iff.mpr fun hc ↦ by rw [hc, hy] at hx; cases hx]
      exact Submodule.inner_left_of_mem_orthogonal (bW i2).2 (bWp j1).2
    · have hxy : (x = y) ↔ (j1 = j2) := by
        rw [← e_sum.symm.injective.eq_iff, hx, hy, Sum.inr.injEq]
      rw [Sum.elim_inr, Sum.elim_inr, ← Submodule.coe_inner,
        orthonormal_iff_ite.mp bWp.orthonormal j1 j2]
      by_cases h : j1 = j2 <;> [simp [h, hxy.mpr h]; simp [h, mt hxy.mp h]]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let b_all := (basisOfLinearIndependentOfCardEqFinrank hv_orth.linearIndependent
    (by rw [finrank_euclideanSpace])).toOrthonormalBasis (by simpa using hv_orth)
  let Q := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b_all.toBasis
  have hQ : Q ∈ orthogonalGroup (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary b_all
  refine ⟨Q, hQ, fun A hA j i ↦ ?_⟩
  have hQ_ap : ∀ a b_idx, Q a b_idx = (v_fam b_idx).ofLp a := fun a b_idx ↦ by
    simp [Q, Module.Basis.toMatrix_apply, b_all]
  have hAQ : ∀ a, (A * Q) a (e_sum (Sum.inl i)) =
      (toEuclideanLin A (bW i : E)).ofLp a := fun a ↦ by
    simp [Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct, hQ_ap, v_fam]
  rw [Matrix.mul_assoc, Matrix.mul_apply,
    ← Submodule.inner_left_of_mem_orthogonal (hW_inv A hA _ (bW i).2) (bWp j).2, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [star_apply, hQ_ap, hAQ, RCLike.inner_apply, RCLike.star_def, mul_comm]
  simp [v_fam]

private lemma conj_block_diag_blockTriangular {k r n s₂ : ℕ} (hkr : k + r = n)
    {B : Matrix (Fin n) (Fin n) ℝ} {U₂ : Matrix (Fin r) (Fin r) ℝ} {b₂ : Fin r → Fin s₂}
    (hblock : ∀ (j : Fin r) (i : Fin k),
      B ((finSumFinEquiv.trans (finCongr hkr)) (Sum.inr j))
        ((finSumFinEquiv.trans (finCongr hkr)) (Sum.inl i)) = 0)
    (htri₂ : (star U₂ * B.submatrix ((finSumFinEquiv.trans (finCongr hkr)) ∘ Sum.inr)
      ((finSumFinEquiv.trans (finCongr hkr)) ∘ Sum.inr) * U₂).BlockTriangular b₂) :
    let e := finSumFinEquiv.trans (finCongr hkr)
    let U_ext := (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 U₂).submatrix e.symm e.symm
    let b : Fin n → Fin (s₂ + 1) := fun idx ↦
      Sum.elim (fun _ : Fin k ↦ (0 : Fin (s₂ + 1))) (fun j : Fin r ↦ (b₂ j).succ) (e.symm idx)
    (star U_ext * B * U_ext).BlockTriangular b := by
  intro e U_ext b x y hbyx
  have hU_star : star U_ext =
      (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 (star U₂)).submatrix e.symm e.symm := by
    ext a c
    simp only [U_ext, star_eq_conjTranspose, conjTranspose_submatrix, fromBlocks_conjTranspose,
      conjTranspose_one, conjTranspose_zero]
  rw [Matrix.mul_apply, ← e.sum_comp]
  simp only [U_ext, submatrix_apply, Equiv.symm_apply_apply]
  rcases hx : e.symm x with i1 | j1 <;> rcases hy : e.symm y with i2 | j2
  · simp [b, hx, hy] at hbyx
  · simp [b, hx, hy] at hbyx
  · rw [Fintype.sum_sum_type, show ∑ z : Fin r, (star U_ext * B) x (e (Sum.inr z)) *
        (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 U₂) (Sum.inr z) (Sum.inl i2) = 0 by simp,
      add_zero]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have h0 : (star U_ext * B) x (e (Sum.inl z)) = 0 := by
      rw [Matrix.mul_apply, hU_star, ← e.sum_comp, Fintype.sum_sum_type]
      simp only [submatrix_apply, Equiv.symm_apply_apply, hx, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂]
      rw [show ∑ w : Fin k, (0 : Matrix (Fin r) (Fin k) ℝ) j1 w *
          B (e (Sum.inl w)) (e (Sum.inl z)) = 0 by simp, zero_add]
      exact Finset.sum_eq_zero fun w _ ↦ by rw [hblock w z, mul_zero]
    rw [h0, zero_mul]
  · have hb₂ : b₂ j2 < b₂ j1 := Fin.succ_lt_succ_iff.mp (by simpa [b, hx, hy] using hbyx)
    rw [Fintype.sum_sum_type, show ∑ z : Fin k, (star U_ext * B) x (e (Sum.inl z)) *
        (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 U₂) (Sum.inl z) (Sum.inr j2) = 0 by simp,
      zero_add]
    have hsub₂ : ∑ z : Fin r, (star U_ext * B) x (e (Sum.inr z)) *
        (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 U₂) (Sum.inr z) (Sum.inr j2) =
        (star U₂ * B.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) * U₂) j1 j2 := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [fromBlocks_apply₂₂]; congr 1
      rw [Matrix.mul_apply, hU_star, ← e.sum_comp, Fintype.sum_sum_type]
      simp [hx, Matrix.mul_apply]
    rw [hsub₂]
    exact htri₂ hb₂

/-- **Simultaneous real orthogonal block triangularization**: for any pairwise commuting set `S` of
real `n × n` matrices, there exist a block count `s`, a monotone block assignment
`b : Fin n → Fin s` whose fibers all have cardinality `1` or `2`, and an orthogonal matrix
`T ∈ orthogonalGroup (Fin n) ℝ` such that `T⁻¹ * A * T` is `b`-block upper triangular for every
`A ∈ S`. -/
theorem exists_mem_orthogonalGroup_forall_blockTriangular_of_commute
    {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) :
    ∃ (s : ℕ) (b : Fin n → Fin s) (T : Matrix (Fin n) (Fin n) ℝ),
      T ∈ orthogonalGroup (Fin n) ℝ ∧ Monotone b ∧
      (∀ k : Fin s, (Finset.univ.filter (fun i ↦ b i = k)).card = 1 ∨
        (Finset.univ.filter (fun i ↦ b i = k)).card = 2) ∧
      ∀ A ∈ S, (T⁻¹ * A * T).BlockTriangular b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, Fin.elim0, 1, Submonoid.one_mem _, fun i ↦ Fin.elim0 i,
        fun k ↦ Fin.elim0 k, fun _ _ i ↦ Fin.elim0 i⟩
    rcases eq_or_ne n 1 with rfl | hn1
    · refine ⟨1, fun _ ↦ 0, 1, Submonoid.one_mem _, monotone_const, fun k ↦ ?_,
        fun _ _ _ _ h ↦ absurd h (lt_irrefl _)⟩
      left
      rw [Fin.eq_zero k]
      simp
    rcases eq_or_ne n 2 with rfl | hn2
    · refine ⟨1, fun _ ↦ 0, 1, Submonoid.one_mem _, monotone_const, fun k ↦ ?_,
        fun _ _ _ _ h ↦ absurd h (lt_irrefl _)⟩
      right
      rw [Fin.eq_zero k]
      simp
    have hn3 : 3 ≤ n := by omega
    obtain ⟨W, hk_12, hW_inv⟩ := exists_invariant_subspace_finrank_one_or_two hn3 hcomm
    let k := Module.finrank ℝ W
    let r := Module.finrank ℝ ↥Wᗮ
    have hkr : k + r = n := by
      have hsum := W.finrank_add_finrank_orthogonal
      rwa [finrank_euclideanSpace, Fintype.card_fin] at hsum
    have hr_lt : r < n := by omega
    let e_sum : Fin k ⊕ Fin r ≃ Fin n := finSumFinEquiv.trans (finCongr hkr)
    obtain ⟨Q, hQ, h_block_zero⟩ :=
      exists_orthogonal_block_split_real (by omega) hkr W rfl rfl hW_inv
    let f₂ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin r) (Fin r) ℝ := fun A ↦
      (star Q * A * Q).submatrix (e_sum ∘ Sum.inr) (e_sum ∘ Sum.inr)
    have hconj_mul : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
        star Q * (X * Y) * Q = (star Q * X * Q) * (star Q * Y * Q) := fun X Y ↦ by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q (star Q), mem_unitaryGroup_iff.mp hQ, Matrix.one_mul]
    have hf₂_mul : ∀ A ∈ S, ∀ B ∈ S, f₂ (A * B) = f₂ A * f₂ B := fun A hA B _ ↦ by
      ext j1 j2
      change (star Q * (A * B) * Q) (e_sum (Sum.inr j1)) (e_sum (Sum.inr j2)) =
        (f₂ A * f₂ B) j1 j2
      rw [hconj_mul, Matrix.mul_apply, ← e_sum.sum_comp, Fintype.sum_sum_type, Matrix.mul_apply]
      have hzero : ∑ x : Fin k, (star Q * A * Q) (e_sum (Sum.inr j1)) (e_sum (Sum.inl x)) *
          (star Q * B * Q) (e_sum (Sum.inl x)) (e_sum (Sum.inr j2)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [h_block_zero A hA j1 x, zero_mul]
      rw [hzero, zero_add]; rfl
    have hcomm₂ : ∀ M₁ ∈ f₂ '' S, ∀ M₂ ∈ f₂ '' S, M₁ * M₂ = M₂ * M₁ := by
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      rw [← hf₂_mul A hA B hB, ← hf₂_mul B hB A hA, hcomm A hA B hB]
    obtain ⟨s₂, b₂, U₂, hU₂, hb₂_mono, hb₂_card, hU₂_tri⟩ := ih r hr_lt hcomm₂
    let b : Fin n → Fin (s₂ + 1) := fun idx ↦
      Sum.elim (fun _ : Fin k ↦ (0 : Fin (s₂ + 1))) (fun j : Fin r ↦ (b₂ j).succ) (e_sum.symm idx)
    let U_ext : Matrix (Fin n) (Fin n) ℝ :=
      (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 U₂).submatrix e_sum.symm e_sum.symm
    have hU_ext : U_ext ∈ orthogonalGroup (Fin n) ℝ := by
      apply submatrix_equiv_mem_unitary.mpr
      rw [mem_unitaryGroup_iff']
      have hstar : star (fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 U₂) =
          fromBlocks 1 0 0 (star U₂) := by
        ext (x | x) (y | y) <;> simp [Matrix.one_apply, eq_comm]
      rw [hstar, fromBlocks_multiply]
      simp [mem_unitaryGroup_iff'.mp hU₂, fromBlocks_one]
    have hT : Q * U_ext ∈ orthogonalGroup (Fin n) ℝ := Submonoid.mul_mem _ hQ hU_ext
    have hb_mono : Monotone b := by
      intro x y hxy
      have hx_eq : e_sum (e_sum.symm x) = x := e_sum.apply_symm_apply x
      have hy_eq : e_sum (e_sum.symm y) = y := e_sum.apply_symm_apply y
      rcases hx : e_sum.symm x with i1 | j1 <;> rcases hy : e_sum.symm y with i2 | j2
      · simp [b, hx, hy]
      · simp [b, hx, hy]
      · exfalso
        rw [hx] at hx_eq; rw [hy] at hy_eq; rw [← hx_eq, ← hy_eq] at hxy
        simp only [e_sum, Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.le_def, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hxy
        omega
      · rw [hx] at hx_eq; rw [hy] at hy_eq
        have hj : j1 ≤ j2 := by
          rw [← hx_eq, ← hy_eq] at hxy
          simp only [e_sum, Equiv.trans_apply, finSumFinEquiv_apply_right, Fin.le_def,
            finCongr_apply, Fin.val_cast, Fin.val_natAdd] at hxy ⊢
          omega
        simpa [b, hx, hy] using hb₂_mono hj
    have hb_card : ∀ m : Fin (s₂ + 1),
        (Finset.univ.filter (fun i ↦ b i = m)).card = 1 ∨
          (Finset.univ.filter (fun i ↦ b i = m)).card = 2 := by
      intro m
      refine Fin.cases ?_ (fun m' ↦ ?_) m
      · have hfilter : Finset.univ.filter (fun idx : Fin n ↦ b idx = 0) =
            Finset.univ.map ⟨fun i : Fin k ↦ e_sum (Sum.inl i),
              e_sum.injective.comp Sum.inl_injective⟩ := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hb0
            rcases hidx : e_sum.symm idx with i1 | j1
            · exact ⟨i1, by rw [← hidx, e_sum.apply_symm_apply]⟩
            · simp [b, hidx] at hb0
          · rintro ⟨i1, rfl⟩
            simp [b]
        rw [hfilter, Finset.card_map, Finset.card_fin]
        exact hk_12
      · have hfilter : Finset.univ.filter (fun idx : Fin n ↦ b idx = m'.succ) =
            (Finset.univ.filter (fun j : Fin r ↦ b₂ j = m')).map
              ⟨fun j : Fin r ↦ e_sum (Sum.inr j), e_sum.injective.comp Sum.inr_injective⟩ := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hbm
            rcases hidx : e_sum.symm idx with i1 | j1
            · simp [b, hidx, Fin.ext_iff] at hbm
            · refine ⟨j1, ?_, by rw [← hidx, e_sum.apply_symm_apply]⟩
              exact Fin.succ_inj.mp (by simpa [b, hidx] using hbm)
          · rintro ⟨j1, hj1, rfl⟩
            simp [b, hj1]
        rw [hfilter, Finset.card_map]
        exact hb₂_card m'
    refine ⟨s₂ + 1, b, Q * U_ext, hT, hb_mono, hb_card, fun A hA ↦ ?_⟩
    have hT_inv : (Q * U_ext)⁻¹ = star (Q * U_ext) :=
      Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hT)
    have hU₂_inv : U₂⁻¹ = star U₂ :=
      Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hU₂)
    rw [hT_inv, show star (Q * U_ext) * A * (Q * U_ext) = star U_ext * (star Q * A * Q) * U_ext by
      simp only [star_mul, Matrix.mul_assoc]]
    exact conj_block_diag_blockTriangular hkr (h_block_zero A hA)
      (hU₂_inv ▸ hU₂_tri (f₂ A) ⟨A, hA, rfl⟩)

/-! ### Basis and Dual-Space Corollaries for Commuting Real Endomorphisms -/

/-- **Simultaneous real block-triangular basis**: for any pairwise commuting set `S` of linear
endomorphisms of a finite-dimensional real vector space `V`, there exist a block count `s`, a
monotone block assignment `b : Fin (Module.finrank ℝ V) → Fin s` whose fibers all have cardinality
`1` or `2`, and a basis `e` of `V` in which every `f ∈ S` has `b`-block upper-triangular matrix. -/
theorem exists_basis_forall_toMatrix_blockTriangular_of_commute
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {S : Set (Module.End ℝ V)} (hcomm : ∀ f ∈ S, ∀ g ∈ S, f ∘ₗ g = g ∘ₗ f) :
    ∃ (s : ℕ) (b : Fin (Module.finrank ℝ V) → Fin s)
      (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V),
      Monotone b ∧
      (∀ k : Fin s, (Finset.univ.filter (fun i ↦ b i = k)).card = 1 ∨
        (Finset.univ.filter (fun i ↦ b i = k)).card = 2) ∧
      ∀ f ∈ S, (LinearMap.toMatrix e e f).BlockTriangular b := by
  let n := Module.finrank ℝ V
  let e₀ : Module.Basis (Fin n) ℝ V := Module.finBasis ℝ V
  have hcomm_mat : ∀ A ∈ (LinearMap.toMatrix e₀ e₀) '' S,
      ∀ B ∈ (LinearMap.toMatrix e₀ e₀) '' S, A * B = B * A := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, hcomm f hf g hg]
  obtain ⟨s, b, T, hT, hb_mono, hb_card, hT_tri⟩ :=
    exists_mem_orthogonalGroup_forall_blockTriangular_of_commute hcomm_mat
  have hT_right : T * Tᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hT
  have hT_left : Tᵀ * T = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hT
  have hT_inv : T⁻¹ = Tᵀ := Matrix.inv_eq_left_inv hT_left
  let φ : V ≃ₗ[ℝ] V := Matrix.toLinOfInv (v₁ := e₀) (v₂ := e₀) hT_right hT_left
  let e : Module.Basis (Fin n) ℝ V := e₀.map φ
  refine ⟨s, b, e, hb_mono, hb_card, fun f hf ↦ ?_⟩
  have hmat : LinearMap.toMatrix e e f = T⁻¹ * LinearMap.toMatrix e₀ e₀ f * T := by
    have heq : LinearMap.toMatrix e e f =
        LinearMap.toMatrix e₀ e₀ (φ.symm.toLinearMap ∘ₗ f ∘ₗ φ.toLinearMap) := by
      ext i j
      simp [e, LinearMap.toMatrix_apply]
    rw [heq, LinearMap.toMatrix_comp e₀ e₀ e₀, LinearMap.toMatrix_comp e₀ e₀ e₀]
    have hφ : LinearMap.toMatrix e₀ e₀ φ.toLinearMap = T := LinearMap.toMatrix_toLin e₀ e₀ T
    have hφ_symm : LinearMap.toMatrix e₀ e₀ φ.symm.toLinearMap = T⁻¹ := by
      rw [hT_inv]; exact LinearMap.toMatrix_toLin e₀ e₀ Tᵀ
    rw [hφ, hφ_symm, Matrix.mul_assoc]
  rw [hmat]
  exact hT_tri (LinearMap.toMatrix e₀ e₀ f) ⟨f, hf, rfl⟩

/-- On any nontrivial finite-dimensional real vector space `V`, for any subspace `W` of pairwise
commuting endomorphisms of `V`, there exists a nonzero dual functional `φ : Module.Dual ℝ V` whose
precomposition image `W.map (LinearMap.llcomp ℝ V V ℝ φ)` has dimension at most `2`. -/
theorem exists_dual_ne_zero_finrank_map_comp_le_two_of_commute
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    (W : Submodule ℝ (Module.End ℝ V))
    (hcomm : ∀ f ∈ W, ∀ g ∈ W, f ∘ₗ g = g ∘ₗ f) :
    ∃ φ : Module.Dual ℝ V, φ ≠ 0 ∧
      Module.finrank ℝ (W.map (LinearMap.llcomp ℝ V V ℝ φ)) ≤ 2 := by
  obtain ⟨s, b, e, hb_mono, hb_card, htri⟩ :=
    exists_basis_forall_toMatrix_blockTriangular_of_commute (S := (W : Set (Module.End ℝ V)))
      (fun f hf g hg ↦ hcomm f hf g hg)
  let m := Module.finrank ℝ V
  have hm_pos : 0 < m := Module.finrank_pos
  let i_max : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  let φ : Module.Dual ℝ V := e.coord i_max
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h1 : φ (e i_max) = 1 := by simp [φ]
    rw [h0, LinearMap.zero_apply] at h1
    exact one_ne_zero h1.symm
  let S_top : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ b j = b i_max)
  let L : Module.End ℝ V →ₗ[ℝ] Module.Dual ℝ V := LinearMap.llcomp ℝ V V ℝ φ
  let res : ↥(W.map L) →ₗ[ℝ] (S_top → ℝ) :=
    { toFun := fun ψ k ↦ ψ.1 (e k.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨ψ, f, hfW, rfl⟩ hker
    ext x
    suffices h : L f = 0 by simp [h]
    refine e.ext fun j ↦ ?_
    by_cases hbj : b j = b i_max
    · have hj_mem : j ∈ S_top := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj⟩
      exact congrFun hker ⟨j, hj_mem⟩
    · have hj_le : j ≤ i_max := Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2)
      have hbj_lt : b j < b i_max := lt_of_le_of_ne (hb_mono hj_le) hbj
      have hzero := htri f hfW hbj_lt
      simpa [L, φ, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using hzero
  have hfin_le : Module.finrank ℝ ↥(W.map L) ≤ S_top.card := by
    calc Module.finrank ℝ ↥(W.map L)
        ≤ Module.finrank ℝ (S_top → ℝ) := LinearMap.finrank_le_finrank_of_injective hres_inj
      _ = S_top.card := by rw [Module.finrank_pi, Fintype.card_coe]
  have hcard_le : S_top.card ≤ 2 := by
    rcases hb_card (b i_max) with h1 | h2
    · change S_top.card = 1 at h1; omega
    · change S_top.card = 2 at h2; omega
  exact ⟨φ, hφ_ne, hfin_le.trans hcard_le⟩

/-- On any nontrivial finite-dimensional real vector space `V`, for any subspace `W` of pairwise
commuting endomorphisms of `V`, there exists a nonzero dual functional `φ : Module.Dual ℝ V` such
that `{φ.comp f | f ∈ W}` spans a subspace of `Module.Dual ℝ V` of dimension at most `2`. -/
theorem exists_dual_ne_zero_finrank_span_comp_le_two_of_commute
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    (W : Submodule ℝ (Module.End ℝ V))
    (hcomm : ∀ f ∈ W, ∀ g ∈ W, f ∘ₗ g = g ∘ₗ f) :
    ∃ φ : Module.Dual ℝ V, φ ≠ 0 ∧
      Module.finrank ℝ (Submodule.span ℝ {ψ : Module.Dual ℝ V | ∃ f ∈ W, ψ = φ.comp f}) ≤ 2 := by
  obtain ⟨φ, hφ_ne, hle⟩ := exists_dual_ne_zero_finrank_map_comp_le_two_of_commute W hcomm
  refine ⟨φ, hφ_ne, ?_⟩
  have hset : {ψ : Module.Dual ℝ V | ∃ f ∈ W, ψ = φ.comp f} =
      (W.map (LinearMap.llcomp ℝ V V ℝ φ) : Set (Module.Dual ℝ V)) := by
    ext ψ
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_map]
    exact ⟨fun ⟨f, hf, hEq⟩ ↦ ⟨f, hf, hEq.symm⟩, fun ⟨f, hf, hEq⟩ ↦ ⟨f, hf, hEq.symm⟩⟩
  rwa [hset, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

end Papers.arxiv_2108_08159
