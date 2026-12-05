module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Towards a Singular Value
   Decomposition and spectral theory for all rings", arXiv:2112.10247,
   https://arxiv.org/abs/2112.10247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10247.DualQuaternionSubalgebra

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Dual-Quaternion Subalgebra: Repaired Theorem 3 Row 8 (`arXiv:2112.10247`, §4)

Formalization of the sharp repair of **Theorem 3 Row 8** of Ran Gutin, *"Towards a Singular Value
Decomposition and spectral theory for all rings"* (`arXiv:2112.10247v1`, `svds_via_monoids.tex`),
over `Row8Ring ≅ span_ℝ(1, i, εj, εk)` via complex singular value decomposition and the
Jordan–Wielandt embedding `MatBar Row8Ring →+ HermBar Row8Ring` under standard Lean axioms.

## Source correspondence & formalization notes

- §4, Theorem 3 Row 8 (`svds_via_monoids.tex:374-380, 429`): repaired with `δ ≠ 0` (equivalently
  `δ = yεj, y > 0`) in `theorem_3_row8_repaired_canon` and `theorem_3_row8_repaired`.
-/

public section

namespace Papers.arxiv_2112_10247

open Matrix

/-! ### 1. Matrix Reindexing, Complex SVD, and First-Order Equivalence -/

private lemma map_star_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (B : Matrix (Fin k) (Fin n) ℂ) : (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply]

private lemma conjTranspose_map_star {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Aᴴ.map star = Aᵀ := by ext i j; simp

private lemma unitary_mul_ct {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) : Q * Qᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hQ

private lemma unitary_conj_mul_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) : Q.map star * Qᵀ = 1 := by
  have h := congrArg Matrix.transpose (unitary_mul_ct hQ)
  rwa [Matrix.transpose_mul, Matrix.transpose_one,
    show Qᴴᵀ = Q.map star from by ext i j; simp] at h

private lemma isHermitian_diagonal_real {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal (fun k ↦ (d k : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j; by_cases h : i = j <;> simp [h, Ne.symm]

private lemma unitary_map_star_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ) : Q.map star ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, show (Q.map star)ᴴ = Qᴴ.map star from by ext i j; simp,
      ← map_star_mul, unitary_mul_ct hQ]
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h])

private lemma row8Mat_equiv_firstOrder {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ)
    (hAreal : A.map star = A) (S_U : Matrix (Fin m) (Fin m) ℂ) (S_V : Matrix (Fin n) (Fin n) ℂ)
    (hSV : S_Vᵀ = S_V) :
    mkRMat 1 S_U * mkRMat A B * (mkRMat 1 S_V)ᴴ = mkRMat A (B + S_U * A - A * S_V) := by
  rw [mkRMat_conjTranspose, Matrix.conjTranspose_one, hSV, mkRMat_mul, mkRMat_mul, hAreal,
    show (1 : Matrix (Fin n) (Fin n) ℂ).map star = 1 from by ext i j; by_cases h : i = j <;>
      simp [Matrix.one_apply, h]]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg]; congr 1; abel

private lemma reindex_mul_eq {R : Type*} [Semiring R] {l m n l' m' n' : Type*}
    [Fintype m] [Fintype m'] (e₁ : l ≃ l') (e₂ : m ≃ m') (e₃ : n ≃ n')
    (A : Matrix l m R) (B : Matrix m n R) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private lemma reindex_add_eq {R : Type*} [Add R] {l m l' m' : Type*} (e₁ : l ≃ l') (e₂ : m ≃ m')
    (A B : Matrix l m R) :
    Matrix.reindex e₁ e₂ A + Matrix.reindex e₁ e₂ B = Matrix.reindex e₁ e₂ (A + B) :=
  Matrix.ext fun _ _ ↦ rfl

private lemma reindex_sub_eq {R : Type*} [Sub R] {l m l' m' : Type*} (e₁ : l ≃ l') (e₂ : m ≃ m')
    (A B : Matrix l m R) :
    Matrix.reindex e₁ e₂ A - Matrix.reindex e₁ e₂ B = Matrix.reindex e₁ e₂ (A - B) :=
  Matrix.ext fun _ _ ↦ rfl

private lemma fromBlocks_sub_eq {R : Type*} [Sub R] {l m n o : Type*}
    (A₁ A₂ : Matrix l n R) (B₁ B₂ : Matrix l o R) (C₁ C₂ : Matrix m n R) (D₁ D₂ : Matrix m o R) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) :=
  Matrix.ext fun i j ↦ by cases i <;> cases j <;> rfl

private lemma cols_orthonormal_mem_unitaryGroup {n : ℕ}
    (u : Fin n → EuclideanSpace ℂ (Fin n)) (hu : Orthonormal ℂ u) :
    Matrix.of (fun i j : Fin n ↦ (u j).ofLp i) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]; ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  have hdot : (∑ k : Fin n, star ((u i).ofLp k) * (u j).ofLp k) = inner ℂ (u i) (u j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hdot, orthonormal_iff_ite.mp hu i j]

private lemma complex_svd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (r a b : ℕ) (hm : m = r + a) (hn : n = r + b) (d : Fin r → ℝ) (_ : ∀ k, 0 < d k)
      (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ),
      U ∈ Matrix.unitaryGroup (Fin m) ℂ ∧ V ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      Uᴴ * A * V = castMatrix hm.symm hn.symm
        (blockDiagMat (Matrix.diagonal fun k ↦ (d k : ℂ)) (0 : Matrix (Fin a) (Fin b) ℂ)) := by
  classical
  let G : Matrix (Fin n) (Fin n) ℂ := Aᴴ * A
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let e := hG.eigenvectorBasis; let μ := hG.eigenvalues
  have hμ_nn : ∀ j, 0 ≤ μ j := Matrix.eigenvalues_conjTranspose_mul_self_nonneg A
  have hAv_dot : ∀ i j : Fin n,
      (A *ᵥ (e j).ofLp) ⬝ᵥ star (A *ᵥ (e i).ofLp) = if i = j then (μ j : ℂ) else 0 := fun i j ↦ by
    calc (A *ᵥ (e j).ofLp) ⬝ᵥ star (A *ᵥ (e i).ofLp)
        = (star (e i).ofLp ᵥ* Aᴴ) ⬝ᵥ (A *ᵥ (e j).ofLp) := by
            rw [dotProduct_comm]; congr 1
            ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      _ = star (e i).ofLp ⬝ᵥ (G *ᵥ (e j).ofLp) := by rw [← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec]
      _ = (μ j : ℂ) * inner ℂ (e i) (e j) := by
            rw [hG.mulVec_eigenvectorBasis j, dotProduct_smul, Complex.real_smul, dotProduct_comm,
              ← EuclideanSpace.inner_eq_star_dotProduct]
      _ = if i = j then (μ j : ℂ) else 0 := by
            rw [orthonormal_iff_ite.mp e.orthonormal i j]; split_ifs <;> simp
  let S1 := {j : Fin n // 0 < μ j}; let S2 := {j : Fin n // ¬ 0 < μ j}
  let r := Fintype.card S1; let b := Fintype.card S2
  let e1 : Fin r ≃ S1 := (Fintype.equivFin S1).symm
  let e2 : Fin b ≃ S2 := (Fintype.equivFin S2).symm
  let eqV : Fin (r + b) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl _))
  have hn : n = r + b := by simpa [Fintype.card_fin] using Fintype.card_congr eqV.symm
  let v : Fin n → EuclideanSpace ℂ (Fin n) := fun j ↦ e (eqV (Fin.cast hn j))
  have hv_orth : Orthonormal ℂ v :=
    e.orthonormal.comp _ (eqV.injective.comp (Fin.cast_injective hn))
  let d : Fin r → ℝ := fun k ↦ Real.sqrt (μ (e1 k).1)
  have hd : ∀ k, 0 < d k := fun k ↦ Real.sqrt_pos.mpr (e1 k).2
  let w : Fin r → EuclideanSpace ℂ (Fin m) := fun k ↦
    WithLp.toLp 2 ((((d k)⁻¹ : ℝ) : ℂ) • (A *ᵥ (e (e1 k).1).ofLp))
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]; intro k l; rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ((((d l)⁻¹ : ℝ) : ℂ) • (A *ᵥ (e (e1 l).1).ofLp)) ⬝ᵥ
      star ((((d k)⁻¹ : ℝ) : ℂ) • (A *ᵥ (e (e1 k).1).ofLp)) = _
    rw [star_smul, RCLike.star_def, Complex.conj_ofReal, smul_dotProduct, dotProduct_smul,
      hAv_dot, smul_eq_mul, smul_eq_mul]
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul]
      have hsq : d k * d k = μ (e1 k).1 := Real.mul_self_sqrt (le_of_lt (e1 k).2)
      rw [show (d k)⁻¹ * (d k)⁻¹ * μ (e1 k).1 = 1 from by rw [← hsq]; field_simp [(hd k).ne']]
      simp
    · simp [hkl, show (e1 k).1 ≠ (e1 l).1 from fun h ↦ hkl (e1.injective (Subtype.ext h))]
  obtain ⟨hrm, u, hu_eq⟩ := extend_orthonormal_prefix w hw_orth
  let a := m - r; have hm : m = r + a := by omega
  let U : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ (u j).ofLp i
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (v j).ofLp i
  refine ⟨r, a, b, hm, hn, d, hd, U, V, cols_orthonormal_mem_unitaryGroup u u.orthonormal,
    cols_orthonormal_mem_unitaryGroup v hv_orth, ?_⟩
  ext i j
  have hUV : (Uᴴ * A * V) i j = (A *ᵥ (v j).ofLp) ⬝ᵥ star (u i).ofLp := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, V, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hUV, castMatrix_apply, row8BlockDiagMat_apply_split]; simp only [Fin.val_cast]
  by_cases hj : j.1 < r
  · have heqj : eqV (Fin.cast hn j) = (e1 ⟨j.1, hj⟩).1 := by
      have h1 : finSumFinEquiv (Sum.inl (⟨j.1, hj⟩ : Fin r)) = Fin.cast hn j := Fin.ext (by simp)
      rw [← h1]; simp only [eqV, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inl]; rfl
    have hAv : A *ᵥ (v j).ofLp = (d ⟨j.1, hj⟩ : ℂ) • (u ⟨j.1, by omega⟩).ofLp := by
      rw [show v j = e (e1 ⟨j.1, hj⟩).1 from by simp [v, heqj], hu_eq ⟨j.1, hj⟩]
      change A *ᵥ (e (e1 ⟨j.1, hj⟩).1).ofLp =
        (d ⟨j.1, hj⟩ : ℂ) • ((((d ⟨j.1, hj⟩)⁻¹ : ℝ) : ℂ) • (A *ᵥ (e (e1 ⟨j.1, hj⟩).1).ofLp))
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hd ⟨j.1, hj⟩).ne',
        Complex.ofReal_one, one_smul]
    rw [hAv, smul_dotProduct, smul_eq_mul, ← EuclideanSpace.inner_eq_star_dotProduct,
      orthonormal_iff_ite.mp u.orthonormal]
    split_ifs with hi h1 h2 <;> simp_all [Fin.ext_iff, Matrix.diagonal]
  · let k0 : Fin n := (e2 ⟨j.1 - r, by omega⟩).1
    have heqj : eqV (Fin.cast hn j) = k0 := by
      have h1 : finSumFinEquiv (Sum.inr (⟨j.1 - r, by omega⟩ : Fin b)) = Fin.cast hn j :=
        Fin.ext (by simp; omega)
      rw [← h1]; simp only [eqV, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr]; rfl
    have hμ0 : μ k0 = 0 := le_antisymm (not_lt.mp (e2 ⟨j.1 - r, by omega⟩).2) (hμ_nn k0)
    have hAv0 : A *ᵥ (v j).ofLp = 0 := by
      rw [show v j = e k0 from by simp [v, heqj]]
      have hre := congrArg Complex.re (by simpa [hμ0] using hAv_dot k0 k0)
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re, RCLike.star_def,
        Complex.mul_conj, Complex.ofReal_re] at hre
      ext k; exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Complex.normSq_nonneg _).mp hre k (Finset.mem_univ k))
    rw [hAv0, zero_dotProduct]; split_ifs <;> rfl

/-! ### 2. Theorem 3 Row 8 Repaired: Existence -/

private abbrev hermGenSetCanon : Set (HermBar Row8Ring) :=
  {a | ∃ x : ℝ, a = (Herm.singleton (Row8Ring.ofReal x) (Row8Ring.star_ofReal x)).toBar} ∪
  {a | ∃ (x y : ℝ), 0 < y ∧ a = (row8HermBlock2 x (row8EpsJ y) (row8EpsJ_sq y)).toBar}

private abbrev matGenSetCanon : Set (MatBar Row8Ring) :=
  {a | ∃ x : ℝ, 0 < x ∧ a = (Mat.singleton (Row8Ring.ofReal x)).toBar} ∪
  {a | ∃ (x y : ℝ), 0 < x ∧ 0 < y ∧ a = (row8Block2 x (row8EpsJ y)).toBar} ∪
  {a | ∃ y : ℝ, 0 < y ∧ a = (Mat.singleton (row8EpsJ y)).toBar} ∪
  {(Mat.zeroOneZero Row8Ring).toBar, (Mat.zeroZeroOne Row8Ring).toBar}

private def hermToMatBar : HermBar Row8Ring →+ MatBar Row8Ring where
  toFun := Quotient.lift (s := Herm.unitarySimSetoid Row8Ring)
    (fun H ↦ (⟨H.dim, H.dim, H.matrix⟩ : Mat Row8Ring).toBar)
    fun _ _ ⟨hd, V, hV, hm⟩ ↦ Quotient.sound (s := Mat.unitaryEquivSetoid _)
      ⟨hd, hd, V, V, hV, hV, hm⟩
  map_zero' := rfl
  map_add' a b := Quotient.inductionOn₂ (s₁ := Herm.unitarySimSetoid _)
    (s₂ := Herm.unitarySimSetoid _) a b fun _ _ ↦ rfl

private lemma hermToMatBar_mem_range {a : HermBar Row8Ring}
    (ha : a ∈ Set.range (freeAbelianEval (hermGenSetOn {x : ℝ | 0 < x}))) :
    hermToMatBar a ∈ Set.range (freeAbelianEval matGenSetCanon) := by
  rcases ha with ⟨s, rfl⟩
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons p t ih =>
    rw [← Multiset.singleton_add, map_add, map_add, freeAbelianEval_singleton]
    refine mem_range_freeAbelianEval_add (mem_range_freeAbelianEval_of_mem ?_) ih
    rcases (mem_hermGenSetOn_iff _ _).mp p.property with ⟨x, hx, hp⟩ | ⟨x, hx, y, hy, hp⟩
    · exact Or.inl (Or.inl (Or.inl ⟨x, hx, by rw [hp]; rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨x, y, hx, hy, by rw [hp]; rfl⟩))

private lemma mat_zero_mem_range (a b : ℕ) :
    (⟨a, b, (0 : Matrix (Fin a) (Fin b) Row8Ring)⟩ : Mat Row8Ring).toBar ∈
      Set.range (freeAbelianEval matGenSetCanon) := by
  have h00 : ∀ M : Mat Row8Ring, M.rows = 0 → M.cols = 0 →
      M.toBar ∈ Set.range (freeAbelianEval matGenSetCanon) := fun M hr hc ↦ by
    refine ⟨0, ?_⟩; rw [map_zero]; change (0 : Mat Row8Ring).toBar = M.toBar
    congr 1; exact Mat.ext hr.symm hc.symm (Matrix.ext fun i _ ↦ Fin.elim0 (hr ▸ i))
  have hL : ∀ k, (⟨k, 0, 0⟩ : Mat Row8Ring).toBar ∈ Set.range (freeAbelianEval matGenSetCanon) := by
    intro k; induction k with
    | zero => exact h00 _ rfl rfl
    | succ k ih =>
      have heq : (⟨k + 1, 0, 0⟩ : Mat Row8Ring).toBar =
          (⟨k, 0, 0⟩ : Mat Row8Ring).toBar + (Mat.zeroOneZero Row8Ring).toBar := by
        rw [← Mat.toBar_add]; congr 1; exact Mat.ext rfl rfl (Matrix.ext fun _ j ↦ Fin.elim0 j)
      rw [heq]; exact mem_range_freeAbelianEval_add ih
        (mem_range_freeAbelianEval_of_mem (Or.inr (Or.inl rfl)))
  have hR : ∀ k, (⟨0, k, 0⟩ : Mat Row8Ring).toBar ∈ Set.range (freeAbelianEval matGenSetCanon) := by
    intro k; induction k with
    | zero => exact h00 _ rfl rfl
    | succ k ih =>
      have heq : (⟨0, k + 1, 0⟩ : Mat Row8Ring).toBar =
          (⟨0, k, 0⟩ : Mat Row8Ring).toBar + (Mat.zeroZeroOne Row8Ring).toBar := by
        rw [← Mat.toBar_add]; congr 1; exact Mat.ext rfl rfl (Matrix.ext fun i _ ↦ Fin.elim0 i)
      rw [heq]; exact mem_range_freeAbelianEval_add ih
        (mem_range_freeAbelianEval_of_mem (Or.inr (Or.inr rfl)))
  have hsplit : (⟨a, b, 0⟩ : Mat Row8Ring).toBar =
      (⟨a, 0, 0⟩ : Mat Row8Ring).toBar + (⟨0, b, 0⟩ : Mat Row8Ring).toBar := by
    rw [← Mat.toBar_add]; congr 1; refine Mat.ext (add_zero a).symm (zero_add b).symm ?_
    change castMatrix (add_zero a).symm (zero_add b).symm (0 : Matrix (Fin a) (Fin b) Row8Ring) =
      blockDiagMat (0 : Matrix (Fin a) (Fin 0) Row8Ring) (0 : Matrix (Fin 0) (Fin b) Row8Ring)
    refine Matrix.ext fun i j ↦ ?_; rw [castMatrix_apply, row8BlockDiagMat_apply_split]
    split_ifs <;> rfl
  rw [hsplit]; exact mem_range_freeAbelianEval_add (hL a) (hR b)

private lemma mat_diag_epsJ_mem_range : ∀ (r : ℕ) (d : Fin r → ℝ) (_ : ∀ k, 0 < d k),
    (⟨r, r, mkRMat 0 (Matrix.diagonal fun k ↦ (d k : ℂ))⟩ : Mat Row8Ring).toBar ∈
      Set.range (freeAbelianEval matGenSetCanon) := by
  intro r; induction r with
  | zero =>
    intro _ _; refine ⟨0, ?_⟩; rw [map_zero]; change (0 : Mat Row8Ring).toBar = _
    congr 1; exact Mat.ext rfl rfl (Matrix.ext fun i _ ↦ Fin.elim0 i)
  | succ r ih =>
    intro d hd
    have heq : (⟨r + 1, r + 1, mkRMat 0 (Matrix.diagonal fun k ↦ (d k : ℂ))⟩ : Mat Row8Ring).toBar =
        (⟨r, r, mkRMat 0 (Matrix.diagonal fun k ↦ (d (Fin.castSucc k) : ℂ))⟩ : Mat Row8Ring).toBar +
        (Mat.singleton (row8EpsJ (d (Fin.last r)))).toBar := by
      rw [← Mat.toBar_add]; congr 1; refine Mat.ext rfl rfl ?_
      change castMatrix rfl rfl (mkRMat 0 (Matrix.diagonal fun k ↦ (d k : ℂ))) =
        blockDiagMat (mkRMat 0 (Matrix.diagonal fun k ↦ (d (Fin.castSucc k) : ℂ)))
          (Mat.singleton (row8EpsJ (d (Fin.last r)))).matrix
      rw [castMatrix_rfl]
      change mkRMat 0 (Matrix.diagonal fun k ↦ (d k : ℂ)) =
        blockDiagMat (mkRMat 0 (Matrix.diagonal fun k ↦ (d (Fin.castSucc k) : ℂ)))
          (Matrix.of fun _ _ : Fin 1 ↦ row8EpsJ (d (Fin.last r)))
      refine Matrix.ext fun i j ↦ ?_; rw [row8BlockDiagMat_apply_split]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · apply Row8Ring.ext <;> simp
      · have hne : Fin.last r ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
        apply Row8Ring.ext <;> simp [hne]
      · have hne : i'.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last i').ne
        apply Row8Ring.ext <;> simp [hne]
      · apply Row8Ring.ext <;> (by_cases h : i' = j' <;> simp [h, Fin.castSucc_inj])
    rw [heq]; exact mem_range_freeAbelianEval_add (ih _ fun k ↦ hd _)
      (mem_range_freeAbelianEval_of_mem (Or.inl (Or.inr ⟨d (Fin.last r), hd _, rfl⟩)))

private lemma mat_zero_fst_mem_range {a b : ℕ} (B : Matrix (Fin a) (Fin b) ℂ) :
    (⟨a, b, mkRMat 0 B⟩ : Mat Row8Ring).toBar ∈ Set.range (freeAbelianEval matGenSetCanon) := by
  obtain ⟨r, a', b', ha, hb, d, hd, U, V, hU, hV, hSVD⟩ := complex_svd B
  have heq : (⟨a, b, mkRMat 0 B⟩ : Mat Row8Ring).toBar =
      (⟨r, r, mkRMat 0 (Matrix.diagonal fun k ↦ (d k : ℂ))⟩ : Mat Row8Ring).toBar +
      (⟨a', b', 0⟩ : Mat Row8Ring).toBar := by
    rw [← Mat.toBar_add]; apply Quotient.sound (s := Mat.unitaryEquivSetoid _)
    refine ⟨ha, hb, mkRMat U 0, mkRMat (V.map star) 0, isUnitary_mkRMat_unitary U hU,
      isUnitary_mkRMat_unitary _ (unitary_map_star_mem hV), ?_⟩
    change mkRMat 0 B = mkRMat U 0 * castMatrix ha.symm hb.symm
      (blockDiagMat (mkRMat 0 (Matrix.diagonal fun k ↦ (d k : ℂ)))
        (0 : Matrix (Fin a') (Fin b') Row8Ring)) * (mkRMat (V.map star) 0)ᴴ
    have hblk : castMatrix ha.symm hb.symm
        (blockDiagMat (mkRMat 0 (Matrix.diagonal fun k ↦ (d k : ℂ)))
          (0 : Matrix (Fin a') (Fin b') Row8Ring)) = mkRMat 0 (Uᴴ * B * V) := by
      rw [show (0 : Matrix (Fin a') (Fin b') Row8Ring) = mkRMat 0 0 from
          by ext i j <;> simp,
        mkRMat_blockDiagMat, castMatrix_mkRMat, ← hSVD]
      congr 1; ext i j; simp [castMatrix_apply, row8BlockDiagMat_apply_split]
    rw [hblk, mkRMat_conjTranspose, Matrix.transpose_zero, neg_zero, mkRMat_mul, mkRMat_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1; rw [show (V.map star)ᴴ.map star = Vᴴ from by ext i j; simp]
    calc B = (U * Uᴴ) * B * (V * Vᴴ) := by
            rw [unitary_mul_ct hU, unitary_mul_ct hV, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * B * V) * Vᴴ := by simp only [Matrix.mul_assoc]
  rw [heq]; exact mem_range_freeAbelianEval_add (mat_diag_epsJ_mem_range r d hd)
    (mat_zero_mem_range a' b')

private lemma mat_kill_off_block {r a b : ℕ} (d : Fin r → ℝ) (hd : ∀ k, 0 < d k)
    (B : Matrix (Fin (r + a)) (Fin (r + b)) ℂ) :
    ∃ (S_U : Matrix (Fin (r + a)) (Fin (r + a)) ℂ) (S_V : Matrix (Fin (r + b)) (Fin (r + b)) ℂ)
      (K11 : Matrix (Fin r) (Fin r) ℂ) (B22 : Matrix (Fin a) (Fin b) ℂ),
      S_Uᵀ = S_U ∧ S_Vᵀ = S_V ∧ K11ᵀ = -K11 ∧ (∀ i j, d i ≠ d j → K11 i j = 0) ∧
      B + S_U * blockDiagMat (Matrix.diagonal fun k ↦ (d k : ℂ)) (0 : Matrix (Fin a) (Fin b) ℂ) -
        blockDiagMat (Matrix.diagonal fun k ↦ (d k : ℂ)) (0 : Matrix (Fin a) (Fin b) ℂ) * S_V =
        blockDiagMat K11 B22 := by
  classical
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun k ↦ (d k : ℂ)
  let B11 : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦ B (Fin.castAdd a i) (Fin.castAdd b j)
  let B12 : Matrix (Fin r) (Fin b) ℂ := Matrix.of fun i j ↦ B (Fin.castAdd a i) (Fin.natAdd r j)
  let B21 : Matrix (Fin a) (Fin r) ℂ := Matrix.of fun i j ↦ B (Fin.natAdd r i) (Fin.castAdd b j)
  let B22 : Matrix (Fin a) (Fin b) ℂ := Matrix.of fun i j ↦ B (Fin.natAdd r i) (Fin.natAdd r j)
  let SU11 : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦
    if d i = d j then -(B11 i j + B11 j i) / ((4 * d i : ℝ) : ℂ)
    else ((d j : ℂ) * B11 i j - (d i : ℂ) * B11 j i) / ((d i ^ 2 - d j ^ 2 : ℝ) : ℂ)
  let SV11 : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦
    if d i = d j then (B11 i j + B11 j i) / ((4 * d i : ℝ) : ℂ)
    else ((d i : ℂ) * B11 i j - (d j : ℂ) * B11 j i) / ((d i ^ 2 - d j ^ 2 : ℝ) : ℂ)
  let SU21 : Matrix (Fin a) (Fin r) ℂ := Matrix.of fun i j ↦ -B21 i j / (d j : ℂ)
  let SV12 : Matrix (Fin r) (Fin b) ℂ := Matrix.of fun i j ↦ B12 i j / (d i : ℂ)
  let K11 : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦
    if d i = d j then (B11 i j - B11 j i) / 2 else 0
  let S_U := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks SU11 SU21ᵀ SU21 0)
  let S_V := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks SV11 SV12 SV12ᵀ 0)
  have hSU11 : SU11ᵀ = SU11 := by
    ext i j; simp only [Matrix.transpose_apply, SU11, Matrix.of_apply]
    by_cases h : d j = d i
    · simp only [h, ↓reduceIte, add_comm]
    · simp only [h, Ne.symm h, ↓reduceIte]
      rw [show ((d j ^ 2 - d i ^ 2 : ℝ) : ℂ) = -((d i ^ 2 - d j ^ 2 : ℝ) : ℂ) by push_cast; ring,
        show (d i : ℂ) * B11 j i - (d j : ℂ) * B11 i j =
          -((d j : ℂ) * B11 i j - (d i : ℂ) * B11 j i) by ring, neg_div_neg_eq]
  have hSV11 : SV11ᵀ = SV11 := by
    ext i j; simp only [Matrix.transpose_apply, SV11, Matrix.of_apply]
    by_cases h : d j = d i
    · simp only [h, ↓reduceIte, add_comm]
    · simp only [h, Ne.symm h, ↓reduceIte]
      rw [show ((d j ^ 2 - d i ^ 2 : ℝ) : ℂ) = -((d i ^ 2 - d j ^ 2 : ℝ) : ℂ) by push_cast; ring,
        show (d j : ℂ) * B11 j i - (d i : ℂ) * B11 i j =
          -((d i : ℂ) * B11 i j - (d j : ℂ) * B11 j i) by ring, neg_div_neg_eq]
  have hK11 : K11ᵀ = -K11 := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, K11, Matrix.of_apply]
    by_cases h : d j = d i
    · simp only [h, ↓reduceIte]; ring
    · simp [h, Ne.symm h]
  refine ⟨S_U, S_V, K11, B22, by simp [S_U, Matrix.fromBlocks_transpose, hSU11],
    by simp [S_V, Matrix.fromBlocks_transpose, hSV11], hK11, fun i j hij ↦ by simp [K11, hij], ?_⟩
  have hB_blk : B =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks B11 B12 B21 B22) := by
    ext i j; rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp [B11, B12, B21, B22]
  rw [hB_blk, blockDiagMat_def, blockDiagMat_def]
  simp only [S_U, S_V, reindex_mul_eq, reindex_add_eq, reindex_sub_eq,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, fromBlocks_sub_eq,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero]
  congr 1; congr 1
  · ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, SU11, SV11, K11, Matrix.of_apply]
    by_cases h : d i = d j
    · simp only [h, ↓reduceIte]
      have hne : (d j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd j).ne'
      push_cast; field_simp [hne]; ring
    · simp only [h, ↓reduceIte]
      have hne : ((d i ^ 2 - d j ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun h2 ↦ by
        have hsum : d i + d j ≠ 0 := by linarith [hd i, hd j]
        exact mul_ne_zero (sub_ne_zero.mpr h) hsum
          (by rw [show (d i - d j) * (d i + d j) = d i ^ 2 - d j ^ 2 by ring, h2])
      push_cast at hne ⊢; field_simp [hne]; ring
  · ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_mul, SV12, Matrix.of_apply,
      Matrix.zero_apply]
    have hne : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd i).ne'
    field_simp [hne]; ring
  · ext i j; simp only [Matrix.add_apply, Matrix.mul_diagonal, SU21, Matrix.of_apply,
      Matrix.zero_apply]
    have hne : (d j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd j).ne'
    field_simp [hne]; ring

private lemma matBar_exists_decomp (a : MatBar Row8Ring) :
    a ∈ Set.range (freeAbelianEval matGenSetCanon) := by
  refine Quotient.inductionOn (s := Mat.unitaryEquivSetoid _) a fun M ↦ ?_
  cases M with | mk m n mat =>
  obtain ⟨r, a', b', hm, hn, d, hd, U, V, hU, hV, hSVD⟩ := complex_svd (matFst mat)
  let D0 : Matrix (Fin (r + a')) (Fin (r + b')) ℂ :=
    blockDiagMat (Matrix.diagonal fun k ↦ (d k : ℂ)) (0 : Matrix (Fin a') (Fin b') ℂ)
  have hD0real : D0.map star = D0 := by
    ext i j; simp only [Matrix.map_apply, D0, row8BlockDiagMat_apply_split]
    split_ifs <;> simp [Matrix.diagonal]
    by_cases h : i.1 = j.1 <;> simp [h]
  let B1 : Matrix (Fin (r + a')) (Fin (r + b')) ℂ :=
    castMatrix hm hn (Uᴴ * matSnd mat * V.map star)
  obtain ⟨S_U, S_V, K11, B22, hSU, hSV, hK11, hK11off, hkill⟩ := mat_kill_off_block d hd B1
  have hsim : Mat.UnitaryEquiv ⟨m, n, mat⟩
      (⟨r, r, mkRMat (Matrix.diagonal fun k ↦ (d k : ℂ)) K11⟩ +
       ⟨a', b', mkRMat 0 B22⟩ : Mat Row8Ring) := by
    let U' : Matrix (Fin m) (Fin m) Row8Ring :=
      mkRMat U 0 * castMatrix hm.symm hm.symm (mkRMat 1 (-S_U))
    let V' : Matrix (Fin n) (Fin n) Row8Ring :=
      mkRMat V 0 * castMatrix hn.symm hn.symm (mkRMat 1 (-S_V))
    have hU' : IsUnitaryMatrix U' := (isUnitary_mkRMat_unitary U hU).mul (by
      subst hm; rw [castMatrix_rfl]
      have h1 := isUnitary_mkRMat_unitary_symm 1 (-S_U)
        (Matrix.mem_unitaryGroup_iff.mpr (by simp)) (by rw [Matrix.transpose_neg, hSU])
      simpa using h1)
    have hV' : IsUnitaryMatrix V' := (isUnitary_mkRMat_unitary V hV).mul (by
      subst hn; rw [castMatrix_rfl]
      have h1 := isUnitary_mkRMat_unitary_symm 1 (-S_V)
        (Matrix.mem_unitaryGroup_iff.mpr (by simp)) (by rw [Matrix.transpose_neg, hSV])
      simpa using h1)
    refine ⟨hm, hn, U', V', hU', hV', ?_⟩
    subst hm hn
    change mat = (mkRMat U 0 * castMatrix rfl rfl (mkRMat 1 (-S_U))) *
      castMatrix rfl rfl
        (blockDiagMat (mkRMat (Matrix.diagonal fun k ↦ (d k : ℂ)) K11) (mkRMat 0 B22)) *
      (mkRMat V 0 * castMatrix rfl rfl (mkRMat 1 (-S_V)))ᴴ
    simp only [castMatrix_rfl, mkRMat_blockDiagMat]
    have h1 : mkRMat 1 (-S_U) * mkRMat D0 (blockDiagMat K11 B22) * (mkRMat 1 (-S_V))ᴴ =
        mkRMat D0 B1 := by
      rw [row8Mat_equiv_firstOrder D0 _ hD0real (-S_U) (-S_V) (by rw [Matrix.transpose_neg, hSV]),
        ← hkill, Matrix.neg_mul, Matrix.mul_neg]; congr 1; abel
    have h2 : mkRMat U 0 * mkRMat D0 B1 * (mkRMat V 0)ᴴ = mat := by
      rw [mkRMat_conjTranspose, Matrix.transpose_zero, neg_zero, mkRMat_mul, mkRMat_mul,
        conjTranspose_map_star]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [show U * D0 * Vᴴ = matFst mat by
            have hD : D0 = Uᴴ * matFst mat * V := by simpa [D0] using hSVD.symm
            rw [hD]; calc U * (Uᴴ * matFst mat * V) * Vᴴ
                = (U * Uᴴ) * matFst mat * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
              _ = matFst mat := by rw [unitary_mul_ct hU, unitary_mul_ct hV, Matrix.one_mul,
                    Matrix.mul_one],
          show U * B1 * Vᵀ = matSnd mat by
            dsimp only [B1]; rw [castMatrix_rfl]
            calc U * (Uᴴ * matSnd mat * V.map star) * Vᵀ
                = (U * Uᴴ) * matSnd mat * (V.map star * Vᵀ) := by simp only [Matrix.mul_assoc]
              _ = matSnd mat := by rw [unitary_mul_ct hU, unitary_conj_mul_transpose hV,
                    Matrix.one_mul, Matrix.mul_one],
          mkRMat_eta]
    rw [Matrix.conjTranspose_mul]
    calc mat = mkRMat U 0 * (mkRMat 1 (-S_U) * mkRMat D0 (blockDiagMat K11 B22) *
          (mkRMat 1 (-S_V))ᴴ) * (mkRMat V 0)ᴴ := by rw [h1, h2]
      _ = mkRMat U 0 * mkRMat 1 (-S_U) * mkRMat D0 (blockDiagMat K11 B22) *
          ((mkRMat 1 (-S_V))ᴴ * (mkRMat V 0)ᴴ) := by simp only [Matrix.mul_assoc]
  change (⟨m, n, mat⟩ : Mat Row8Ring).toBar ∈ _
  rw [Mat.toBar_eq_iff.mpr hsim, Mat.toBar_add]
  refine mem_range_freeAbelianEval_add ?_ (mat_zero_fst_mem_range B22)
  exact hermToMatBar_mem_range (herm_block_diag_mem_range {x : ℝ | 0 < x} r d hd K11 hK11
    hK11off ((isHermitian_row8_iff _).mpr ⟨by rw [matFst_mkRMat]; exact isHermitian_diagonal_real d,
      by rw [matSnd_mkRMat]; exact hK11⟩))

/-! ### 3. Jordan–Wielandt Embedding and Theorem 3 Row 8 Uniqueness -/

private def jwMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) Row8Ring) :
    Matrix (Fin (m + n)) (Fin (m + n)) Row8Ring :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 M Mᴴ 0)

private lemma jwMat_isHermitian {m n : ℕ} (M : Matrix (Fin m) (Fin n) Row8Ring) :
    (jwMat M).IsHermitian := by
  simp [Matrix.IsHermitian, jwMat, Matrix.fromBlocks_conjTranspose]

private def jwHerm (M : Mat Row8Ring) : Herm Row8Ring :=
  ⟨⟨M.rows + M.cols, jwMat M.matrix⟩, jwMat_isHermitian M.matrix⟩

private def jwBar : MatBar Row8Ring →+ HermBar Row8Ring where
  toFun := Quotient.lift (s := Mat.unitaryEquivSetoid Row8Ring) (fun M ↦ (jwHerm M).toBar)
    fun M₁ M₂ ⟨hm, hn, U, V, hU, hV, hmat⟩ ↦ by
      cases M₁ with | mk m₁ n₁ A₁ => cases M₂ with | mk m₂ n₂ A₂ =>
      dsimp at hm hn U V hU hV hmat; subst hm hn; simp only [castMatrix_rfl] at hmat
      apply Quotient.sound (s := Herm.unitarySimSetoid _)
      refine ⟨rfl, blockDiagMat U V, hU.blockDiagMat hV, ?_⟩
      change jwMat A₁ = blockDiagMat U V * castMatrix rfl rfl (jwMat A₂) * (blockDiagMat U V)ᴴ
      rw [castMatrix_rfl, jwMat, jwMat, blockDiagMat_def, Matrix.conjTranspose_reindex,
        Matrix.fromBlocks_conjTranspose, reindex_mul_eq, reindex_mul_eq,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        hmat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  map_zero' := by
    change (jwHerm 0).toBar = (0 : Herm Row8Ring).toBar
    congr 1; exact Herm.ext rfl (Matrix.ext fun i _ ↦ Fin.elim0 i)
  map_add' a b := Quotient.inductionOn₂ (s₁ := Mat.unitaryEquivSetoid _)
    (s₂ := Mat.unitaryEquivSetoid _) a b fun M₁ M₂ ↦ by
      cases M₁ with | mk m₁ n₁ A₁ => cases M₂ with | mk m₂ n₂ A₂ =>
      apply Quotient.sound (s := Herm.unitarySimSetoid _)
      have hdim : (m₁ + m₂) + (n₁ + n₂) = (m₁ + n₁) + (m₂ + n₂) := by omega
      let e : Fin ((m₁ + m₂) + (n₁ + n₂)) ≃ Fin ((m₁ + n₁) + (m₂ + n₂)) :=
        finSumFinEquiv.symm.trans
          (((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
            (Equiv.sumSumSumComm _ _ _ _)).trans
            ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv))
      let e' : Fin ((m₁ + m₂) + (n₁ + n₂)) ≃ Fin ((m₁ + m₂) + (n₁ + n₂)) :=
        e.trans (finCongr hdim.symm)
      refine ⟨hdim, permMatrix Row8Ring e', isUnitaryMatrix_permMatrix Row8Ring e', ?_⟩
      change jwMat (blockDiagMat A₁ A₂) =
        permMatrix Row8Ring e' *
          (blockDiagMat (jwMat A₁) (jwMat A₂)).submatrix (Fin.cast hdim) (Fin.cast hdim) *
        (permMatrix Row8Ring e')ᴴ
      rw [permMatrix_conjTranspose, permMatrix_mul_matrix_mul_symm]
      have he_sub : ∀ k, Fin.cast hdim (e' k) = e k := fun k ↦ by simp [e', finCongr]
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.submatrix_apply, he_sub, jwMat, blockDiagMat_def]
      rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
        rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;>
        rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
        rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;>
        simp [e, Matrix.conjTranspose_apply]

private lemma jwBar_of_herm (H : Herm Row8Ring) :
    jwBar (⟨H.dim, H.dim, H.matrix⟩ : Mat Row8Ring).toBar =
      H.toBar + (⟨⟨H.dim, -H.matrix⟩, by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_neg,
          H.isHermitian.eq]⟩ : Herm Row8Ring).toBar := by
  let n := H.dim; let c : Row8Ring := Row8Ring.ofReal (Real.sqrt 2)⁻¹
  have hc_star : star c = c := Row8Ring.star_ofReal _
  have hc_comm : ∀ a : Row8Ring, a * c = c * a :=
    fun a ↦ by apply Row8Ring.ext <;> simp [c, mul_comm]
  have hc_sq : c * c + c * c = 1 := by
    apply Row8Ring.ext <;> simp only [c, Row8Ring.add_fst, Row8Ring.add_snd, Row8Ring.mul_fst,
      Row8Ring.mul_snd, Row8Ring.ofReal_fst, Row8Ring.ofReal_snd, Row8Ring.one_fst,
      Row8Ring.one_snd, mul_zero, zero_mul, add_zero, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
      have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs]; linarith
    rw [h2, Complex.ofReal_one]
  let C : Matrix (Fin n) (Fin n) Row8Ring := Matrix.diagonal fun _ ↦ c
  have hCh : Cᴴ = C := Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [C, h, Ne.symm, hc_star]
  have hCcomm : ∀ A : Matrix (Fin n) (Fin n) Row8Ring, A * C = C * A := fun A ↦
    Matrix.ext fun i j ↦ by simp [C, hc_comm]
  have hCsq : C * C + C * C = 1 := Matrix.ext fun i j ↦ by
    by_cases h : i = j <;> simp [C, Matrix.diagonal_mul_diagonal, h, hc_sq, Matrix.one_apply]
  let W : Matrix (Fin (n + n)) (Fin (n + n)) Row8Ring :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks C C C (-C))
  have hWh : Wᴴ = W := by simp [W, Matrix.fromBlocks_conjTranspose, hCh]
  have hW2 : W * W = 1 := by
    simp only [W, reindex_mul_eq, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, hCsq, add_neg_cancel]
    rw [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  rw [← Herm.toBar_add]; apply Quotient.sound (s := Herm.unitarySimSetoid _)
  have hWu : IsUnitaryMatrix W := ⟨by rw [hWh, hW2], by rw [hWh, hW2]⟩
  refine ⟨rfl, W, hWu, ?_⟩
  change jwMat H.matrix = W * castMatrix rfl rfl (blockDiagMat H.matrix (-H.matrix)) * Wᴴ
  rw [castMatrix_rfl, hWh, jwMat, blockDiagMat_def]
  simp only [W, reindex_mul_eq, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg, hCcomm, ← Matrix.mul_assoc, ← Matrix.add_mul,
    add_neg_cancel, hCsq, Matrix.one_mul, H.isHermitian.eq]

private lemma jwBar_epsJ (y : ℝ) (hy : 0 < y) :
    jwBar (Mat.singleton (row8EpsJ y)).toBar =
      (row8HermBlock2 0 (row8EpsJ y) (row8EpsJ_sq y)).toBar := by
  have hneg : (-row8EpsJ y) ^ 2 = 0 := by rw [neg_sq]; exact row8EpsJ_sq y
  have h1 : jwHerm (Mat.singleton (row8EpsJ y)) = row8HermBlock2 0 (-row8EpsJ y) hneg := by
    refine Herm.ext rfl ?_
    change castMatrix rfl rfl (jwMat (Matrix.of fun _ _ : Fin 1 ↦ row8EpsJ y)) =
      (row8HermBlock2 0 (-row8EpsJ y) hneg).matrix
    rw [castMatrix_rfl, row8HermBlock2_matrix]; refine Matrix.ext fun i j ↦ ?_
    have hL : ∀ k : Fin 1, finSumFinEquiv (Sum.inl k : Fin 1 ⊕ Fin 1) = (0 : Fin 2) :=
      fun k ↦ by rw [finSumFinEquiv_apply_left]; exact Fin.ext (by simp [Fin.eq_zero k])
    have hR : ∀ k : Fin 1, finSumFinEquiv (Sum.inr k : Fin 1 ⊕ Fin 1) = (1 : Fin 2) :=
      fun k ↦ by rw [finSumFinEquiv_apply_right]; exact Fin.ext (by simp [Fin.eq_zero k])
    rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩
    · simp only [jwMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁]; rw [hL, hL]; apply Row8Ring.ext <;> simp
    · simp only [jwMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply]; rw [hL, hR]; simp
    · simp only [jwMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [hR, hL]; apply Row8Ring.ext <;> simp
    · simp only [jwMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₂]; rw [hR, hR]; apply Row8Ring.ext <;> simp
  change (jwHerm (Mat.singleton (row8EpsJ y))).toBar = _
  rw [h1, row8HermBlock2_toBar_eq_epsJ 0 (-row8EpsJ y) hneg]
  have hnorm : ‖(-row8EpsJ y).snd‖ = y := by simp [abs_of_pos hy]
  simp only [hnorm]

private lemma jwBar_zeroOneZero :
    jwBar (Mat.zeroOneZero Row8Ring).toBar =
      (Herm.singleton (Row8Ring.ofReal 0) (Row8Ring.star_ofReal 0)).toBar := by
  change (jwHerm (Mat.zeroOneZero Row8Ring)).toBar = _; congr 1
  refine Herm.ext rfl ?_
  change castMatrix rfl rfl (jwMat (Matrix.of fun (_ : Fin 1) (j : Fin 0) ↦ Fin.elim0 j)) =
    Matrix.of fun _ _ : Fin 1 ↦ Row8Ring.ofReal 0
  rw [castMatrix_rfl]; refine Matrix.ext fun i j ↦ ?_
  rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩
  · rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩
    · simp only [jwMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁]; apply Row8Ring.ext <;> simp
    · exact Fin.elim0 j
  · exact Fin.elim0 i

private lemma jwBar_zeroZeroOne :
    jwBar (Mat.zeroZeroOne Row8Ring).toBar =
      (Herm.singleton (Row8Ring.ofReal 0) (Row8Ring.star_ofReal 0)).toBar := by
  change (jwHerm (Mat.zeroZeroOne Row8Ring)).toBar = _; congr 1
  refine Herm.ext rfl ?_
  change castMatrix rfl rfl (jwMat (Matrix.of fun (i : Fin 0) (_ : Fin 1) ↦ Fin.elim0 i)) =
    Matrix.of fun _ _ : Fin 1 ↦ Row8Ring.ofReal 0
  rw [castMatrix_rfl]; refine Matrix.ext fun i j ↦ ?_
  rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩
  · exact Fin.elim0 i
  · rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩
    · exact Fin.elim0 j
    · simp only [jwMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₂]; apply Row8Ring.ext <;> simp

/-- Theorem 3, Row 8 (repaired, canonical `y > 0` form; `svds_via_monoids.tex:374-380, 429`):
`MatBar Row8Ring` is freely generated by
`{[x] : x > 0} ∪ {row8Block2 x (row8EpsJ y) : x > 0, y > 0} ∪ {[row8EpsJ y] : y > 0} ∪ {0_{1,0},
  0_{0,1}}`. -/
theorem theorem_3_row8_repaired_canon :
    IsFreelyGeneratedBy (MatBar Row8Ring)
      ({a | ∃ x : ℝ, 0 < x ∧ a = (Mat.singleton (Row8Ring.ofReal x)).toBar} ∪
       {a | ∃ (x y : ℝ), 0 < x ∧ 0 < y ∧ a = (row8Block2 x (row8EpsJ y)).toBar} ∪
       {a | ∃ y : ℝ, 0 < y ∧ a = (Mat.singleton (row8EpsJ y)).toBar} ∪
       {(Mat.zeroOneZero Row8Ring).toBar, (Mat.zeroZeroOne Row8Ring).toBar}) := by
  classical
  change IsFreelyGeneratedBy (MatBar Row8Ring) matGenSetCanon
  refine ⟨fun s t hst ↦ ?_, matBar_exists_decomp⟩
  let hS (x : ℝ) : hermGenSetCanon :=
    ⟨(Herm.singleton (Row8Ring.ofReal x) (Row8Ring.star_ofReal x)).toBar, Or.inl ⟨x, rfl⟩⟩
  let hB (x y : ℝ) (hy : 0 < y) : hermGenSetCanon :=
    ⟨(row8HermBlock2 x (row8EpsJ y) (row8EpsJ_sq y)).toBar, Or.inr ⟨x, y, hy, rfl⟩⟩
  let jwAtoms : matGenSetCanon → Multiset hermGenSetCanon :=
    fun p ↦ Classical.choose (theorem_4_row8_repaired_canon.2 (jwBar p.val))
  have hjw_eval : ∀ p, freeAbelianEval hermGenSetCanon (jwAtoms p) = jwBar p.val :=
    fun p ↦ Classical.choose_spec (theorem_4_row8_repaired_canon.2 (jwBar p.val))
  have hjw_bind : ∀ u : Multiset matGenSetCanon,
      freeAbelianEval hermGenSetCanon (u.bind jwAtoms) =
        jwBar (freeAbelianEval matGenSetCanon u) := fun u ↦ by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a v ih =>
      rw [Multiset.cons_bind, map_add, hjw_eval, ih, ← Multiset.singleton_add, map_add,
        freeAbelianEval_singleton, map_add]
  have hbind : s.bind jwAtoms = t.bind jwAtoms :=
    theorem_4_row8_repaired_canon.1 (by rw [hjw_bind, hjw_bind, hst])
  have hjw_posReal : ∀ (p : matGenSetCanon) (x : ℝ),
      p.val = (Mat.singleton (Row8Ring.ofReal x)).toBar → jwAtoms p = {hS x, hS (-x)} := by
    intro p x hp; apply theorem_4_row8_repaired_canon.1
    rw [hjw_eval, hp, show {hS x, hS (-x)} = ({hS x} : Multiset hermGenSetCanon) + {hS (-x)} by rfl,
      map_add, freeAbelianEval_singleton, freeAbelianEval_singleton]
    let Hx := Herm.singleton (Row8Ring.ofReal x) (Row8Ring.star_ofReal x)
    have h := jwBar_of_herm Hx
    have hneg : (⟨⟨Hx.dim, -Hx.matrix⟩, by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Hx.isHermitian.eq]⟩ : Herm Row8Ring) =
        Herm.singleton (Row8Ring.ofReal (-x)) (Row8Ring.star_ofReal (-x)) := by
      refine Herm.ext rfl ?_
      change -(Matrix.of fun _ _ : Fin 1 ↦ Row8Ring.ofReal x) =
        Matrix.of fun _ _ : Fin 1 ↦ Row8Ring.ofReal (-x)
      refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
      rw [Matrix.neg_apply]; apply Row8Ring.ext <;> simp
    change jwBar (⟨Hx.dim, Hx.dim, Hx.matrix⟩ : Mat Row8Ring).toBar = _
    rw [h, hneg]
  have hjw_block2 : ∀ (p : matGenSetCanon) (x y : ℝ) (hy : 0 < y),
      p.val = (row8Block2 x (row8EpsJ y)).toBar → jwAtoms p = {hB x y hy, hB (-x) y hy} := by
    intro p x y hy hp; apply theorem_4_row8_repaired_canon.1
    rw [hjw_eval, hp, show {hB x y hy, hB (-x) y hy} =
        ({hB x y hy} : Multiset hermGenSetCanon) + {hB (-x) y hy} by rfl,
      map_add, freeAbelianEval_singleton, freeAbelianEval_singleton]
    let Hxy := row8HermBlock2 x (row8EpsJ y) (row8EpsJ_sq y)
    have h := jwBar_of_herm Hxy
    have hneg : (-row8EpsJ y) ^ 2 = 0 := by rw [neg_sq]; exact row8EpsJ_sq y
    have hnorm : ‖(-row8EpsJ y).snd‖ = y := by simp [abs_of_pos hy]
    have heq : (⟨⟨Hxy.dim, -Hxy.matrix⟩, by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Hxy.isHermitian.eq]⟩ : Herm Row8Ring) =
        row8HermBlock2 (-x) (-row8EpsJ y) hneg := by
      refine Herm.ext rfl ?_
      change -(Matrix.of ![![Row8Ring.ofReal x, -row8EpsJ y], ![row8EpsJ y, Row8Ring.ofReal x]]) =
        (row8HermBlock2 (-x) (-row8EpsJ y) hneg).matrix
      rw [row8HermBlock2_matrix]; refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> (rw [Matrix.neg_apply]; apply Row8Ring.ext <;> simp)
    change jwBar (⟨Hxy.dim, Hxy.dim, Hxy.matrix⟩ : Mat Row8Ring).toBar = _
    rw [h, heq, row8HermBlock2_toBar_eq_epsJ (-x) (-row8EpsJ y) hneg]; simp only [hnorm]; rfl
  have hjw_epsJ : ∀ (p : matGenSetCanon) (y : ℝ) (hy : 0 < y),
      p.val = (Mat.singleton (row8EpsJ y)).toBar → jwAtoms p = {hB 0 y hy} := fun p y hy hp ↦
    theorem_4_row8_repaired_canon.1 (by
      rw [hjw_eval, hp, freeAbelianEval_singleton]; exact jwBar_epsJ y hy)
  have hjw_z10 : ∀ p : matGenSetCanon, p.val = (Mat.zeroOneZero Row8Ring).toBar →
      jwAtoms p = {hS 0} := fun p hp ↦
    theorem_4_row8_repaired_canon.1 (by
      rw [hjw_eval, hp, freeAbelianEval_singleton]; exact jwBar_zeroOneZero)
  have hjw_z01 : ∀ p : matGenSetCanon, p.val = (Mat.zeroZeroOne Row8Ring).toBar →
      jwAtoms p = {hS 0} := fun p hp ↦
    theorem_4_row8_repaired_canon.1 (by
      rw [hjw_eval, hp, freeAbelianEval_singleton]; exact jwBar_zeroZeroOne)
  have hS_inj : ∀ {u v : ℝ}, hS u = hS v → u = v :=
    fun h ↦ hermGen_singleton_inj (congrArg Subtype.val h)
  have hB_inj : ∀ {u₁ y₁ u₂ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂),
      hB u₁ y₁ hy₁ = hB u₂ y₂ hy₂ → u₁ = u₂ ∧ y₁ = y₂ :=
    fun hy₁ hy₂ h ↦ hermGen_block2_inj hy₁ hy₂ (congrArg Subtype.val h)
  have hS_ne_B : ∀ (u v y : ℝ) (hy : 0 < y), hS u ≠ hB v y hy :=
    fun u v y _ h ↦ hermGen_singleton_ne_block2 u v y (congrArg Subtype.val h)
  have hB_ne_S : ∀ (u v y : ℝ) (hy : 0 < y), hB v y hy ≠ hS u :=
    fun u v y hy ↦ (hS_ne_B u v y hy).symm
  have hcnt_eq : ∀ h : hermGenSetCanon,
      (s.map fun q ↦ Multiset.count h (jwAtoms q)).sum =
        (t.map fun q ↦ Multiset.count h (jwAtoms q)).sum := fun h ↦ by
    have := congrArg (Multiset.count h) hbind; rwa [Multiset.count_bind,
      Multiset.count_bind] at this
  have hcount_of_unique : ∀ (p : matGenSetCanon) (h : hermGenSetCanon),
      Multiset.count h (jwAtoms p) = 1 →
      (∀ q : matGenSetCanon, q = p ∨ Multiset.count h (jwAtoms q) = 0) →
      Multiset.count p s = Multiset.count p t := fun p h hp1 hall ↦ by
    have hsum : ∀ u : Multiset matGenSetCanon,
        (u.map fun q ↦ Multiset.count h (jwAtoms q)).sum = 1 * Multiset.count p u := fun u ↦ by
      rw [← multiset_sum_ite_eq_mul_count]; congr 1
      refine Multiset.map_congr rfl fun q _ ↦ ?_
      rcases hall q with rfl | h0
      · simp [hp1]
      · rw [h0, ite_eq_right_iff.mpr fun hqp ↦ by subst hqp; omega]
    have := hcnt_eq h; rw [hsum s, hsum t] at this; omega
  let z10 : matGenSetCanon := ⟨(Mat.zeroOneZero Row8Ring).toBar, Or.inr (Or.inl rfl)⟩
  let z01 : matGenSetCanon := ⟨(Mat.zeroZeroOne Row8Ring).toBar, Or.inr (Or.inr rfl)⟩
  have hz_ne : z10 ≠ z01 := fun h ↦ by
    have := congrArg (fun a ↦ (MatBar.dimsHom Row8Ring a.val).1) h; simp [z10, z01] at this
  have hsq_ne : ∀ q : matGenSetCanon,
      (MatBar.dimsHom Row8Ring q.val).1 = (MatBar.dimsHom Row8Ring q.val).2 →
      q ≠ z10 ∧ q ≠ z01 := fun q hsq ↦
    ⟨fun h ↦ by subst h; simp [z10] at hsq, fun h ↦ by subst h; simp [z01] at hsq⟩
  have hsum_z : Multiset.count z10 s + Multiset.count z01 s =
      Multiset.count z10 t + Multiset.count z01 t := by
    have h0 : ∀ u : Multiset matGenSetCanon,
        (u.map fun q ↦ Multiset.count (hS 0) (jwAtoms q)).sum =
          Multiset.count z10 u + Multiset.count z01 u := fun u ↦ by
      induction u using Multiset.induction_on with
      | empty => simp
      | cons q v ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ih]
        rcases q.property with ((⟨x, hx, hq⟩ | ⟨x, y, _, hy, hq⟩) | ⟨y, hy, hq⟩) | (hq | hq)
        · obtain ⟨h1, h2⟩ := hsq_ne q (by simp [hq])
          rw [hjw_posReal q x hq, Multiset.count_cons_of_ne h1.symm,
            Multiset.count_cons_of_ne h2.symm]
          simp [show hS 0 ≠ hS x from fun h ↦ hx.ne (hS_inj h),
            show hS 0 ≠ hS (-x) from fun h ↦ by linarith [hS_inj h]]
        · obtain ⟨h1, h2⟩ := hsq_ne q (by simp [hq])
          rw [hjw_block2 q x y hy hq, Multiset.count_cons_of_ne h1.symm,
            Multiset.count_cons_of_ne h2.symm]; simp [hS_ne_B]
        · obtain ⟨h1, h2⟩ := hsq_ne q (by simp [hq])
          rw [hjw_epsJ q y hy hq, Multiset.count_cons_of_ne h1.symm,
            Multiset.count_cons_of_ne h2.symm]; simp [hS_ne_B]
        · rw [hjw_z10 q hq, show q = z10 from Subtype.ext hq, Multiset.count_cons_self,
            Multiset.count_cons_of_ne hz_ne.symm]; simp; omega
        · rw [hjw_z01 q hq, show q = z01 from Subtype.ext hq, Multiset.count_cons_self,
            Multiset.count_cons_of_ne hz_ne]; simp; omega
    have := hcnt_eq (hS 0); rwa [h0 s, h0 t] at this
  have hdiff_z : (Multiset.count z10 s : ℤ) - (Multiset.count z01 s : ℤ) =
      (Multiset.count z10 t : ℤ) - (Multiset.count z01 t : ℤ) := by
    let rowSubCol : MatBar Row8Ring →+ ℤ :=
      { toFun := fun a ↦ ((MatBar.dimsHom Row8Ring a).1 : ℤ) - ((MatBar.dimsHom Row8Ring a).2 : ℤ)
        map_zero' := by simp
        map_add' := fun a b ↦ by simp [map_add]; ring }
    have hrc : ∀ u : Multiset matGenSetCanon,
        rowSubCol (freeAbelianEval matGenSetCanon u) =
          (Multiset.count z10 u : ℤ) - (Multiset.count z01 u : ℤ) := fun u ↦ by
      induction u using Multiset.induction_on with
      | empty => simp
      | cons q v ih =>
        rw [show freeAbelianEval matGenSetCanon (q ::ₘ v) =
          q.val + freeAbelianEval matGenSetCanon v by
            rw [← Multiset.singleton_add, map_add, freeAbelianEval_singleton], map_add, ih]
        rcases q.property with ((⟨x, _, hq⟩ | ⟨x, y, _, _, hq⟩) | ⟨y, _, hq⟩) | (hq | hq)
        · obtain ⟨h1, h2⟩ := hsq_ne q (by simp [hq])
          simp [rowSubCol, hq, Multiset.count_cons_of_ne h1.symm, Multiset.count_cons_of_ne h2.symm]
        · obtain ⟨h1, h2⟩ := hsq_ne q (by simp [hq])
          simp [rowSubCol, hq, Multiset.count_cons_of_ne h1.symm, Multiset.count_cons_of_ne h2.symm]
        · obtain ⟨h1, h2⟩ := hsq_ne q (by simp [hq])
          simp [rowSubCol, hq, Multiset.count_cons_of_ne h1.symm, Multiset.count_cons_of_ne h2.symm]
        · rw [show q = z10 from Subtype.ext hq, Multiset.count_cons_self,
            Multiset.count_cons_of_ne hz_ne.symm]; simp [rowSubCol, z10]; ring
        · rw [show q = z01 from Subtype.ext hq, Multiset.count_cons_self,
            Multiset.count_cons_of_ne hz_ne]; simp [rowSubCol, z01]; ring
    have := congrArg rowSubCol hst; rwa [hrc s, hrc t] at this
  rw [Multiset.ext]; intro p
  rcases p.property with ((⟨x, hx, hp⟩ | ⟨x, y, hx, hy, hp⟩) | ⟨y, hy, hp⟩) | (hp | hp)
  · refine hcount_of_unique p (hS x)
      (by rw [hjw_posReal p x hp]; simp [show hS x ≠ hS (-x) from fun h ↦ by linarith [hS_inj h]])
      fun q ↦ ?_
    rcases q.property with ((⟨x', hx', hq⟩ | ⟨x', y', _, hy', hq⟩) | ⟨y', hy', hq⟩) | (hq | hq)
    · by_cases hxx : x = x'
      · exact Or.inl (Subtype.ext (by rw [hq, hp, hxx]))
      · exact Or.inr (by rw [hjw_posReal q x' hq]; simp [show hS x ≠ hS x' from fun h ↦
          hxx (hS_inj h), show hS x ≠ hS (-x') from fun h ↦ by linarith [hS_inj h]])
    · exact Or.inr (by rw [hjw_block2 q x' y' hy' hq]; simp [hS_ne_B])
    · exact Or.inr (by rw [hjw_epsJ q y' hy' hq]; simp [hS_ne_B])
    · exact Or.inr (by rw [hjw_z10 q hq]; simp [show hS x ≠ hS 0 from fun h ↦ hx.ne' (hS_inj h)])
    · exact Or.inr (by rw [hjw_z01 q hq]; simp [show hS x ≠ hS 0 from fun h ↦ hx.ne' (hS_inj h)])
  · refine hcount_of_unique p (hB x y hy)
      (by rw [hjw_block2 p x y hy hp]
          simp [show hB x y hy ≠ hB (-x) y hy from fun h ↦ by linarith [(hB_inj hy hy h).1]])
      fun q ↦ ?_
    rcases q.property with ((⟨x', _, hq⟩ | ⟨x', y', hx', hy', hq⟩) | ⟨y', hy', hq⟩) | (hq | hq)
    · exact Or.inr (by rw [hjw_posReal q x' hq]; simp [hB_ne_S])
    · by_cases hcond : x = x' ∧ y = y'
      · rcases hcond with ⟨rfl, rfl⟩; exact Or.inl (Subtype.ext (hq.trans hp.symm))
      · exact Or.inr (by rw [hjw_block2 q x' y' hy' hq]; simp [show hB x y hy ≠ hB x' y' hy' from
          fun h ↦ hcond (hB_inj hy hy' h), show hB x y hy ≠ hB (-x') y' hy' from fun h ↦ by
          linarith [(hB_inj hy hy' h).1]])
    · exact Or.inr (by rw [hjw_epsJ q y' hy' hq]; simp [show hB x y hy ≠ hB 0 y' hy' from fun h ↦
        hx.ne' (hB_inj hy hy' h).1])
    · exact Or.inr (by rw [hjw_z10 q hq]; simp [hB_ne_S])
    · exact Or.inr (by rw [hjw_z01 q hq]; simp [hB_ne_S])
  · refine hcount_of_unique p (hB 0 y hy) (by rw [hjw_epsJ p y hy hp]; simp) fun q ↦ ?_
    rcases q.property with ((⟨x', _, hq⟩ | ⟨x', y', hx', hy', hq⟩) | ⟨y', hy', hq⟩) | (hq | hq)
    · exact Or.inr (by rw [hjw_posReal q x' hq]; simp [hB_ne_S])
    · exact Or.inr (by rw [hjw_block2 q x' y' hy' hq]; simp [show hB 0 y hy ≠ hB x' y' hy' from
        fun h ↦ hx'.ne (hB_inj hy hy' h).1, show hB 0 y hy ≠ hB (-x') y' hy' from fun h ↦ by
        linarith [(hB_inj hy hy' h).1]])
    · by_cases hyy : y = y'
      · exact Or.inl (Subtype.ext (by rw [hq, hp, hyy]))
      · exact Or.inr (by rw [hjw_epsJ q y' hy' hq]; simp [show hB 0 y hy ≠ hB 0 y' hy' from fun h ↦
          hyy (hB_inj hy hy' h).2])
    · exact Or.inr (by rw [hjw_z10 q hq]; simp [hB_ne_S])
    · exact Or.inr (by rw [hjw_z01 q hq]; simp [hB_ne_S])
  · rw [show p = z10 from Subtype.ext hp]; omega
  · rw [show p = z01 from Subtype.ext hp]; omega

/-- Theorem 3, Row 8 (repaired, general `δ ≠ 0` form; `svds_via_monoids.tex:374-380, 429`):
`MatBar Row8Ring` is freely generated by
`{[x] : x > 0} ∪ {row8Block2 x δ : x > 0, δ ^ 2 = 0, δ ≠ 0} ∪ {[row8EpsJ y] : y > 0} ∪
  {0_{1,0}, 0_{0,1}}`. -/
theorem theorem_3_row8_repaired :
    IsFreelyGeneratedBy (MatBar Row8Ring)
      ({a | ∃ x : ℝ, 0 < x ∧ a = (Mat.singleton (Row8Ring.ofReal x)).toBar} ∪
       {a | ∃ (x : ℝ) (δ : Row8Ring), 0 < x ∧ δ ^ 2 = 0 ∧ δ ≠ 0 ∧
           a = (row8Block2 x δ).toBar} ∪
       {a | ∃ y : ℝ, 0 < y ∧ a = (Mat.singleton (row8EpsJ y)).toBar} ∪
       {(Mat.zeroOneZero Row8Ring).toBar, (Mat.zeroZeroOne Row8Ring).toBar}) := by
  convert theorem_3_row8_repaired_canon using 1
  ext a; constructor
  · rintro (((h | ⟨x, δ, hx, hδ, hne, rfl⟩) | h) | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr ⟨x, ‖δ.snd‖, hx, norm_pos_iff.mpr fun h0 ↦
        hne (Row8Ring.ext ((Row8Ring.sq_eq_zero_iff δ).mp hδ) h0),
        row8Block2_toBar_eq_epsJ x δ hδ⟩))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro (((h | ⟨x, y, hx, hy, rfl⟩) | h) | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr ⟨x, row8EpsJ y, hx, row8EpsJ_sq y,
        fun h0 ↦ hy.ne' (Complex.ofReal_eq_zero.mp (congrArg Row8Ring.snd h0)), rfl⟩))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

end Papers.arxiv_2112_10247
