module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2103_05631.Rigidity
public import Papers.arxiv_2103_05631.TailBounds

import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# V-Matrix Decompositions and Iterated Kronecker Products

This module formalizes Section 3.1 and Appendix A of Bohdan Kivva, *"Improved upper bounds for the
rigidity of Kronecker products"* (`arXiv:2103.05631`), under standard Lean axioms.

## Main definitions

* `vMatrix`: the $d \times d$ V-matrix $G_d(x)$ (Definition 3.1 / Eq. (5)).
* `piKronecker`, `vMatrixKronecker`, `vMatrixKroneckerUniform`: iterated Kronecker products over
  finite product index tuples `TupleIndex d` (Eq. (6)).

## Main results

* `piKronecker_one`, `piKronecker_mul`, `piKronecker_transpose`, `rank_piKronecker`,
  `isPermMatrix_piKronecker`, `isMonomialMatrix_piKronecker`,
  `rowColumnRigidity_piKronecker_filter_two_le`, `rigidity_piKronecker_filter_two_le`: algebraic
  laws, rank multiplicativity, monomial preservation, and $1 \times 1$ scalar-factor stripping for
  iterated Kronecker products.
* `exists_vMatrix_factor`: single-step V-matrix factorization of any $d \times d$ matrix
  (Observation 3.2, `\label{obs:factor}`, and Appendix A, `\label{obs:factor-app}`).
* `exists_vMatrix_decomp`: iterative decomposition of any $d \times d$ matrix into at most
  $2d - 2$ V-matrices, a diagonal matrix, and permutation matrices (Corollary 3.3,
  `\label{cor:v-mat-decomp}`).
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped BigOperators Kronecker Matrix

/-! ### 1. V-matrices (Eq. (5)) -/

section VMatrix

/-- The $d \times d$ **V-matrix** $G_d(x)$ (Eq. (5)), having $1$ on the first $d - 1$ diagonal
positions, $x$ in the last column, and $0$ elsewhere. -/
def vMatrix {F : Type*} [Zero F] [One F] (d : ℕ) (x : Fin d → F) :
    Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j ↦ if j.val = d - 1 then x i else if i = j then 1 else 0

/-- Definitional expansion of `vMatrix`. -/
theorem vMatrix_def {F : Type*} [Zero F] [One F] (d : ℕ) (x : Fin d → F) :
    vMatrix d x = Matrix.of fun i j ↦ if j.val = d - 1 then x i else if i = j then 1 else 0 := by
  unfold vMatrix; rfl

/-- Entrywise formula for `vMatrix`. -/
@[simp, grind =]
theorem vMatrix_apply {F : Type*} [Zero F] [One F] (d : ℕ) (x : Fin d → F) (i j : Fin d) :
    vMatrix d x i j = if j.val = d - 1 then x i else if i = j then 1 else 0 := by
  unfold vMatrix; rfl

/-- The V-matrix whose last column is the standard basis vector `e_{d-1}` equals the identity. -/
theorem vMatrix_single_last {F : Type*} [Zero F] [One F] {d : ℕ} (hd : 1 ≤ d) :
    vMatrix d (Pi.single ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩ (1 : F)) = 1 := by
  ext i j; simp only [vMatrix_apply, Matrix.one_apply]
  by_cases hj : j.val = d - 1
  · have hj_eq : j = ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := Fin.ext hj
    simp [hj_eq, Pi.single_apply]
  · simp [hj]

private lemma mul_vMatrix_apply_of_ne_last {R : Type*} [Semiring R] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) R) (x : Fin d → R) (i : Fin m) {j : Fin d}
    (hj : j.val ≠ d - 1) : (A * vMatrix d x) i j = A i j := by
  simp only [Matrix.mul_apply, vMatrix_apply, hj, ↓reduceIte]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma mul_vMatrix_apply_last {R : Type*} [Semiring R] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) R) (x : Fin d → R) (i : Fin m) {j : Fin d}
    (hj : j.val = d - 1) : (A * vMatrix d x) i j = ∑ k : Fin d, A i k * x k := by
  simp [Matrix.mul_apply, vMatrix_apply, hj]

private lemma transpose_vMatrix_mul_apply_of_ne_last {R : Type*} [Semiring R] {d n : ℕ}
    (y : Fin d → R) (B : Matrix (Fin d) (Fin n) R) {i : Fin d} (hi : i.val ≠ d - 1)
    (j : Fin n) : ((vMatrix d y)ᵀ * B) i j = B i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, vMatrix_apply, hi, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma transpose_vMatrix_mul_apply_last {R : Type*} [Semiring R] {d n : ℕ}
    (y : Fin d → R) (B : Matrix (Fin d) (Fin n) R) {i : Fin d} (hi : i.val = d - 1)
    (j : Fin n) : ((vMatrix d y)ᵀ * B) i j = ∑ k : Fin d, y k * B k j := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, vMatrix_apply, hi]

end VMatrix

/-! ### 2. Iterated Kronecker products -/

section PiKronecker

/-- Iterated Kronecker product $\bigotimes_{i=0}^{k-1} M_i$ indexed by `TupleIndex d`. -/
def piKronecker {k : ℕ} {d : Fin k → ℕ} {R : Type*} [CommSemiring R]
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) :
    Matrix (TupleIndex d) (TupleIndex d) R :=
  Matrix.of fun x y ↦ ∏ i : Fin k, M i (x i) (y i)

/-- Definitional expansion of `piKronecker`. -/
theorem piKronecker_def {k : ℕ} {d : Fin k → ℕ} {R : Type*} [CommSemiring R]
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) :
    piKronecker M = Matrix.of fun x y ↦ ∏ i : Fin k, M i (x i) (y i) := by
  unfold piKronecker; rfl

/-- Entrywise formula for `piKronecker`. -/
@[simp, grind =]
theorem piKronecker_apply {k : ℕ} {d : Fin k → ℕ} {R : Type*} [CommSemiring R]
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) (x y : TupleIndex d) :
    piKronecker M x y = ∏ i : Fin k, M i (x i) (y i) := by
  unfold piKronecker; rfl

/-- The iterated Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem piKronecker_one {k : ℕ} {d : Fin k → ℕ} {R : Type*} [CommSemiring R] :
    piKronecker (fun i : Fin k ↦ (1 : Matrix (Fin (d i)) (Fin (d i)) R)) = 1 := by
  ext x y; simp only [piKronecker_apply, Matrix.one_apply, funext_iff]
  by_cases h : ∀ i : Fin k, x i = y i
  · simp [h]
  · simp only [h, ↓reduceIte]; push Not at h; obtain ⟨i₀, hi₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun heq ↦ absurd heq hi₀)

/-- Mixed-product property for iterated Kronecker products:
$(\bigotimes_i M_i) (\bigotimes_i N_i) = \bigotimes_i (M_i N_i)$. -/
theorem piKronecker_mul {k : ℕ} {d : Fin k → ℕ} {R : Type*} [CommSemiring R]
    (M N : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) :
    piKronecker M * piKronecker N = piKronecker fun i ↦ M i * N i := by
  ext x z; simp only [Matrix.mul_apply, piKronecker_apply]
  have hprod : (∏ i : Fin k, ∑ a : Fin (d i), M i (x i) a * N i a (z i)) =
      ∑ y : TupleIndex d, ∏ i : Fin k, M i (x i) (y i) * N i (y i) (z i) :=
    Fintype.prod_sum (fun (i : Fin k) (a : Fin (d i)) ↦ M i (x i) a * N i a (z i))
  rw [hprod]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib.symm

/-- Transposing an iterated Kronecker product transposes each factor. -/
@[simp]
theorem piKronecker_transpose {k : ℕ} {d : Fin k → ℕ} {R : Type*} [CommSemiring R]
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) :
    (piKronecker M)ᵀ = piKronecker fun i ↦ (M i)ᵀ := by
  ext x y; simp

private def tupleIndexSuccEquiv {k : ℕ} (d : Fin (k + 1) → ℕ) :
    TupleIndex d ≃ Fin (d 0) × TupleIndex (fun j : Fin k ↦ d j.succ) where
  toFun x := (x 0, fun j ↦ x j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := Prod.ext (by simp) (by ext j; simp)

/-- Rank multiplicativity of iterated Kronecker products over a field:
$\mathrm{rank}(\bigotimes_{i=0}^{k-1} M_i) = \prod_{i=0}^{k-1} \mathrm{rank}(M_i)$. -/
theorem rank_piKronecker {k : ℕ} {d : Fin k → ℕ} {F : Type*} [Field F]
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F) :
    (piKronecker M).rank = ∏ i : Fin k, (M i).rank := by
  induction k with
  | zero =>
    have huniq : Unique (TupleIndex d) :=
      ⟨⟨fun i ↦ Fin.elim0 i⟩, fun x ↦ funext fun i ↦ Fin.elim0 i⟩
    have hpi : piKronecker M = 1 := by ext x y; rw [Subsingleton.elim x y]; simp
    rw [hpi, Matrix.rank_one, Fintype.card_unique]; simp
  | succ k ih =>
    let e := tupleIndexSuccEquiv d
    have hsub : (piKronecker M).submatrix e.symm e.symm =
        M 0 ⊗ₖ piKronecker (fun j : Fin k ↦ M j.succ) := by
      ext ⟨a₀, a'⟩ ⟨b₀, b'⟩
      simp only [Matrix.submatrix_apply, piKronecker_apply, e, tupleIndexSuccEquiv]
      rw [Fin.prod_univ_succ]; rfl
    rw [← Matrix.rank_submatrix _ e.symm e.symm, hsub, Matrix.rank_kronecker,
      ih (fun j : Fin k ↦ M j.succ), Fin.prod_univ_succ]

/-- An iterated Kronecker product of permutation matrices is a permutation matrix. -/
theorem isPermMatrix_piKronecker {k : ℕ} {d : Fin k → ℕ} {R : Type*} [CommSemiring R]
    {M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R}
    (hM : ∀ i : Fin k, IsPermMatrix (M i)) :
    IsPermMatrix (piKronecker M) := by
  classical
  choose σ hσ using fun i : Fin k ↦ hM i
  refine ⟨Equiv.piCongrRight σ, ?_⟩
  ext x y
  simp only [piKronecker_apply, Matrix.of_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    funext_iff]
  by_cases h : ∀ i : Fin k, x i = σ i (y i)
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
    exact Finset.prod_eq_one fun i _ ↦ by simp [hσ i, h i]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]; push Not at h; obtain ⟨i₀, hi₀⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hσ i₀, hi₀]

/-- An iterated Kronecker product of monomial matrices is a monomial matrix. -/
theorem isMonomialMatrix_piKronecker {k : ℕ} {d : Fin k → ℕ} {R : Type*} [CommSemiring R]
    {M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R}
    (hM : ∀ i : Fin k, IsMonomialMatrix (M i)) :
    IsMonomialMatrix (piKronecker M) := by
  classical
  have hrow : ∀ (N : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R),
      (∀ i : Fin k, IsMonomialMatrix (N i)) →
      ∀ x : TupleIndex d, rowSupportCard (piKronecker N) x ≤ 1 := by
    intro N hN x
    rw [rowSupportCard_eq_card_filter, Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    refine funext fun i ↦ ?_
    have h₁ : N i (x i) (y₁ i) ≠ 0 := fun h0 ↦
      (Finset.mem_filter.mp hy₁).2 (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have h₂ : N i (x i) (y₂ i) ≠ 0 := fun h0 ↦
      (Finset.mem_filter.mp hy₂).2 (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hcard : rowSupportCard (N i) (x i) ≤ 1 :=
      (rowSupportCard_le_maxRowColSupport (N i) (x i)).trans (hN i)
    rw [rowSupportCard_eq_card_filter, Finset.card_le_one] at hcard
    exact hcard (y₁ i) (Finset.mem_filter.mpr ⟨Finset.mem_univ (y₁ i), h₁⟩)
      (y₂ i) (Finset.mem_filter.mpr ⟨Finset.mem_univ (y₂ i), h₂⟩)
  refine maxRowColSupport_le_iff.mpr ⟨hrow M hM, fun y ↦ ?_⟩
  have hcol : colSupportCard (piKronecker M) y = rowSupportCard (piKronecker M)ᵀ y := by
    rw [colSupportCard_eq_card_filter, rowSupportCard_eq_card_filter]; rfl
  rw [hcol, piKronecker_transpose]
  exact hrow (fun i ↦ (M i)ᵀ) (fun i ↦ PaperLib.Matrix.IsMonomialMatrix.transpose (hM i)) y

/-- An iterated Kronecker product of diagonal matrices is diagonal. -/
theorem isDiag_piKronecker {k : ℕ} {d : Fin k → ℕ} {R : Type*} [CommSemiring R]
    {W : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R} (hW : ∀ i : Fin k, (W i).IsDiag) :
    (piKronecker W).IsDiag := by
  intro x y hxy
  have hex : ∃ i : Fin k, x i ≠ y i := by
    by_contra h; push Not at h; exact hxy (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hW i₀ hi₀)

/-- Every diagonal matrix is a monomial matrix. -/
theorem isDiag_isMonomialMatrix {n R : Type*} [Fintype n] [Zero R]
    {W : Matrix n n R} (hW : W.IsDiag) : IsMonomialMatrix W := by
  classical
  refine maxRowColSupport_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [rowSupportCard_eq_card_filter]
    refine (Finset.card_le_card (t := {i}) ?_).trans (by simp)
    intro j hj; simp only [Finset.mem_singleton]; by_contra h
    exact (Finset.mem_filter.mp hj).2 (hW (Ne.symm h))
  · rw [colSupportCard_eq_card_filter]
    refine (Finset.card_le_card (t := {j}) ?_).trans (by simp)
    intro i hi; simp only [Finset.mem_singleton]; by_contra h
    exact (Finset.mem_filter.mp hi).2 (hW h)

/-- Stripping all $1 \times 1$ scalar factors from an iterated Kronecker product preserves the
total order and can only increase `rowColumnRigidity` and `rigidity`. -/
theorem exists_piKronecker_strip_ones {F : Type*} [Field F] {k : ℕ} {d : Fin k → ℕ}
    (hd_pos : ∀ i : Fin k, 1 ≤ d i)
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F) :
    ∃ (k' : ℕ) (emb : Fin k' ↪ Fin k),
      (∀ j : Fin k', 2 ≤ d (emb j)) ∧
      (∀ i : Fin k, 2 ≤ d i → i ∈ Set.range emb) ∧
      (∏ j : Fin k', d (emb j)) = (∏ i : Fin k, d i) ∧
      (∀ r : ℕ, rowColumnRigidity (piKronecker M) r ≤
        rowColumnRigidity (piKronecker fun j : Fin k' ↦ M (emb j)) r) ∧
      (∀ r : ℕ, rigidity (piKronecker M) r ≤
        rigidity (piKronecker fun j : Fin k' ↦ M (emb j)) r) := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ 2 ≤ d i
  let Sc : Finset (Fin k) := Finset.univ \ S
  let eS : Fin S.card ≃ ↥S := S.equivFin.symm
  let emb : Fin S.card ↪ Fin k := ⟨fun j ↦ (eS j).1, fun j₁ j₂ h ↦ eS.injective (Subtype.ext h)⟩
  have hSc_one : ∀ i ∈ Sc, d i = 1 := fun i hi ↦ by
    have hnot : ¬ 2 ≤ d i := by simpa [S, Sc] using hi
    have h1 := hd_pos i
    omega
  have hprod_eq : (∏ j : Fin S.card, d (emb j)) = ∏ i : Fin k, d i := by
    have h1 : (∏ j : Fin S.card, d (emb j)) = ∏ x : ↥S, d x.1 :=
      Equiv.prod_comp eS fun x : ↥S ↦ d x.1
    have h2 : (∏ x : ↥S, d x.1) = ∏ i ∈ S, d i :=
      (Finset.prod_subtype S (fun _ ↦ Iff.rfl) d).symm
    have h3 : (∏ i ∈ Sc, d i) = 1 := Finset.prod_eq_one hSc_one
    rw [h1, h2, ← Finset.prod_sdiff (Finset.subset_univ S),
      show Finset.univ \ S = Sc from rfl, h3, one_mul]
  let dS : Fin S.card → ℕ := fun j ↦ d (emb j)
  let eqIdx : TupleIndex d ≃ TupleIndex dS :=
    { toFun := fun x j ↦ x (emb j)
      invFun := fun y i ↦
        if hi : i ∈ S then
          Fin.cast (congrArg d (congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)))
            (y (eS.symm ⟨i, hi⟩))
        else ⟨0, hd_pos i⟩
      left_inv := fun x ↦ funext fun i ↦ by
        by_cases hi : i ∈ S
        · simp only [hi, dite_true]
          ext
          simp only [Fin.val_cast]
          have hsub : (eS (eS.symm ⟨i, hi⟩)).1 = i :=
            congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)
          exact congrArg (fun t ↦ (x t).val) hsub
        · simp only [hi, dite_false]
          have h1 : d i = 1 := hSc_one i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
          have hlt := (x i).isLt
          ext; dsimp only; omega
      right_inv := fun y ↦ funext fun j ↦ by
        have hj : emb j ∈ S := (eS j).2
        simp only [emb, hj, dite_true]
        ext
        simp only [Fin.val_cast]
        have hsub : eS.symm ⟨(eS j).1, hj⟩ = j := eS.symm_apply_apply j
        exact congrArg (fun t ↦ (y t).val) hsub }
  let c : F := ∏ i ∈ Sc, M i ⟨0, hd_pos i⟩ ⟨0, hd_pos i⟩
  have hreind : _root_.Matrix.reindex eqIdx eqIdx (piKronecker M) =
      c • piKronecker (fun j : Fin S.card ↦ M (emb j)) := by
    ext x y
    simp only [_root_.Matrix.reindex_apply, _root_.Matrix.submatrix_apply, piKronecker_apply,
      _root_.Matrix.smul_apply, smul_eq_mul, c]
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp [eqIdx, hnot]
    · have h1 : (∏ j : Fin S.card, M (emb j) (x j) (y j)) =
          ∏ s : ↥S, M s.1 (eqIdx.symm x s.1) (eqIdx.symm y s.1) := by
        refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans
          (Equiv.prod_comp eS (fun s : ↥S ↦ M s.1 (eqIdx.symm x s.1) (eqIdx.symm y s.1)))
        have hx : eqIdx.symm x (emb j) = x j := congrFun (eqIdx.right_inv x) j
        have hy : eqIdx.symm y (emb j) = y j := congrFun (eqIdx.right_inv y) j
        change M (emb j) (x j) (y j) = M (emb j) (eqIdx.symm x (emb j)) (eqIdx.symm y (emb j))
        rw [hx, hy]
      rw [h1]
      exact Finset.prod_subtype S (fun _ ↦ Iff.rfl)
        fun i ↦ M i (eqIdx.symm x i) (eqIdx.symm y i)
  refine ⟨S.card, emb, fun j ↦ (Finset.mem_filter.mp (eS j).2).2,
    fun i hi ↦ ⟨eS.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩,
      congrArg Subtype.val (eS.apply_symm_apply _)⟩,
    hprod_eq,
    fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [← rowColumnRigidity_reindex eqIdx eqIdx (piKronecker M), hreind]
    exact rowColumnRigidity_smul_le c _ r
  · rw [← rigidity_reindex eqIdx eqIdx (piKronecker M), hreind]
    exact rigidity_smul_le c _ r

/-- Iterated Kronecker product $G_{\vec{d}}(X) = \bigotimes_{i=0}^{k-1} G_{d_i}(X_i)$ of
V-matrices (Eq. (6)). -/
def vMatrixKronecker {k : ℕ} {F : Type*} [CommSemiring F] (d : Fin k → ℕ)
    (X : ∀ i : Fin k, Fin (d i) → F) : Matrix (TupleIndex d) (TupleIndex d) F :=
  piKronecker fun i ↦ vMatrix (d i) (X i)

/-- Definitional expansion of `vMatrixKronecker`. -/
theorem vMatrixKronecker_def {k : ℕ} {F : Type*} [CommSemiring F] (d : Fin k → ℕ)
    (X : ∀ i : Fin k, Fin (d i) → F) :
    vMatrixKronecker d X = piKronecker fun i ↦ vMatrix (d i) (X i) := by
  unfold vMatrixKronecker; rfl

/-- Entrywise formula for `vMatrixKronecker`. -/
@[simp, grind =]
theorem vMatrixKronecker_apply {k : ℕ} {F : Type*} [CommSemiring F] (d : Fin k → ℕ)
    (X : ∀ i : Fin k, Fin (d i) → F) (x y : TupleIndex d) :
    vMatrixKronecker d X x y = ∏ i : Fin k, vMatrix (d i) (X i) (x i) (y i) := by
  unfold vMatrixKronecker piKronecker; rfl

/-- Uniform-size iterated Kronecker product $G_{d, k}(X) = \bigotimes_{i=0}^{k-1} G_d(X_i)$ of
V-matrices (Section 3.1). -/
def vMatrixKroneckerUniform (d k : ℕ) {F : Type*} [CommSemiring F]
    (X : Fin k → Fin d → F) :
    Matrix (TupleIndex fun _ : Fin k ↦ d) (TupleIndex fun _ : Fin k ↦ d) F :=
  vMatrixKronecker (fun _ : Fin k ↦ d) X

/-- Definitional expansion of `vMatrixKroneckerUniform`. -/
theorem vMatrixKroneckerUniform_def (d k : ℕ) {F : Type*} [CommSemiring F]
    (X : Fin k → Fin d → F) :
    vMatrixKroneckerUniform d k X = vMatrixKronecker (fun _ : Fin k ↦ d) X := by
  unfold vMatrixKroneckerUniform; rfl

/-- Entrywise formula for `vMatrixKroneckerUniform`. -/
@[simp, grind =]
theorem vMatrixKroneckerUniform_apply (d k : ℕ) {F : Type*} [CommSemiring F]
    (X : Fin k → Fin d → F) (x y : TupleIndex fun _ : Fin k ↦ d) :
    vMatrixKroneckerUniform d k X x y = ∏ i : Fin k, vMatrix d (X i) (x i) (y i) := by
  unfold vMatrixKroneckerUniform vMatrixKronecker piKronecker; rfl

end PiKronecker

/-! ### 3. Single-step V-matrix factorization (Observation 3.2 and Appendix A) -/

section ObservationFactor

private noncomputable def swapPermMatrix {n : ℕ} {F : Type*} [Zero F] [One F]
    (a b : Fin n) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    @ite _ (i = Equiv.swap a b j) (Classical.propDecidable _) (1 : F) 0

private lemma isPermMatrix_swapPermMatrix {n : ℕ} {F : Type*} [Zero F] [One F]
    (a b : Fin n) : IsPermMatrix (swapPermMatrix (F := F) a b) :=
  ⟨Equiv.swap a b, rfl⟩

private lemma swapPermMatrix_transpose {n : ℕ} {F : Type*} [Zero F] [One F]
    (a b : Fin n) : (swapPermMatrix (F := F) a b)ᵀ = swapPermMatrix a b := by
  ext i j
  simp only [Matrix.transpose_apply, swapPermMatrix, Matrix.of_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (Equiv.swap_apply_eq_iff.mp h₁.symm) h₂
  · exact absurd (Equiv.swap_apply_eq_iff.mp h₂.symm) h₁
  · rfl

private lemma swapPermMatrix_mul_self {n : ℕ} {F : Type*} [Semiring F]
    (a b : Fin n) : swapPermMatrix (F := F) a b * swapPermMatrix a b = 1 := by
  have h := (isPermMatrix_swapPermMatrix (F := F) a b).mul_transpose_self
  rwa [swapPermMatrix_transpose] at h

private lemma mul_swapPermMatrix_apply {n : ℕ} {F : Type*} [Semiring F]
    (A : Matrix (Fin n) (Fin n) F) (a b i j : Fin n) :
    (A * swapPermMatrix (F := F) a b) i j = A i (Equiv.swap a b j) := by
  simp only [Matrix.mul_apply, swapPermMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (Equiv.swap a b j)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma swapPermMatrix_mul_apply {n : ℕ} {F : Type*} [Semiring F]
    (a b : Fin n) (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (swapPermMatrix (F := F) a b * A) i j = A (Equiv.swap a b i) j := by
  simp only [Matrix.mul_apply, swapPermMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (Equiv.swap a b i)]
  · simp
  · intro k _ hk
    have hne : i ≠ Equiv.swap a b k := fun h ↦ hk (by rw [h, Equiv.swap_apply_self])
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private def finSumLastEquiv {d : ℕ} (hd : 1 ≤ d) : Fin (d - 1) ⊕ Fin 1 ≃ Fin d :=
  finSumFinEquiv.trans (finCongr (by omega : (d - 1) + 1 = d))

private lemma finSumLastEquiv_inl_val {d : ℕ} (hd : 1 ≤ d) (i : Fin (d - 1)) :
    (finSumLastEquiv hd (Sum.inl i)).val = i.val :=
  rfl

private lemma finSumLastEquiv_inl_ne_last {d : ℕ} (hd : 1 ≤ d) (i : Fin (d - 1)) :
    (finSumLastEquiv hd (Sum.inl i)).val ≠ d - 1 := by
  rw [finSumLastEquiv_inl_val]; omega

private lemma finSumLastEquiv_inr_val {d : ℕ} (hd : 1 ≤ d) (j : Fin 1) :
    (finSumLastEquiv hd (Sum.inr j)).val = d - 1 := by
  simp [finSumLastEquiv]

private lemma finSumLastEquiv_inr_zero {d : ℕ} (hd : 1 ≤ d) :
    finSumLastEquiv hd (Sum.inr 0) = ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :=
  Fin.ext (finSumLastEquiv_inr_val hd 0)

private lemma finSumLastEquiv_symm_last {d : ℕ} (hd : 1 ≤ d) :
    (finSumLastEquiv hd).symm ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = Sum.inr 0 :=
  (finSumLastEquiv hd).symm_apply_eq.mpr (finSumLastEquiv_inr_zero hd).symm

private lemma rank_eq_card_iff_mulVec_injective {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) : A.rank = n ↔ Function.Injective A.mulVec := by
  have hrl := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrl
  change Module.finrank F (LinearMap.range A.mulVecLin) = n ↔
    Function.Injective A.mulVecLin
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

private lemma exists_mulVec_eq_of_rank_eq {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hA : A.rank = n) (b : Fin n → F) :
    ∃ μ : Fin n → F, A *ᵥ μ = b := by
  have hinj : Function.Injective A.mulVecLin :=
    (rank_eq_card_iff_mulVec_injective A).mp hA
  have hsurj : Function.Surjective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  exact hsurj b

private lemma exists_ne_zero_mulVec_eq_zero_of_rank_lt {F : Type*} [Field F] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) F} (hA : A.rank < n) :
    ∃ (μ : Fin n → F) (j₀ : Fin n), A *ᵥ μ = 0 ∧ μ j₀ ≠ 0 := by
  have hnot_inj : ¬ Function.Injective A.mulVec := by
    rw [← rank_eq_card_iff_mulVec_injective A]
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨μ₁, μ₂, heq, hne⟩ := hnot_inj
  refine ⟨μ₁ - μ₂, ?_⟩
  have hsub_ne : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hsub_ne
  refine ⟨j₀, ?_, hj₀⟩
  rw [Matrix.mulVec_sub, heq, sub_self]

private lemma exists_col_reduced_vMatrix {F : Type*} [Field F] {m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) F) (c : Fin m → F) (μ : Fin d → F)
    (hAμ : A *ᵥ μ = c) (hne : μ ≠ 0) :
    ∃ (M₀ : Matrix (Fin m) (Fin d) F) (x : Fin d → F) (Q₁ : Matrix (Fin d) (Fin d) F),
      IsPermMatrix Q₁ ∧ Q₁ᵀ = Q₁ ∧ Q₁ * Q₁ = 1 ∧
      (∀ i : Fin m, ∀ j : Fin d, j.val ≠ d - 1 → M₀ i j = (A * Q₁) i j) ∧
      (∀ i : Fin m, M₀ i ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = c i) ∧
      A * Q₁ = M₀ * vMatrix d x := by
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  let σ₂ : Equiv.Perm (Fin d) := Equiv.swap j₀ lastIdx
  let Q₁ : Matrix (Fin d) (Fin d) F := swapPermMatrix j₀ lastIdx
  let A₁ : Matrix (Fin m) (Fin d) F := A * Q₁
  let μ' : Fin d → F := fun j ↦ μ (σ₂ j)
  have hμ'_last : μ' lastIdx ≠ 0 := by
    simpa [μ', σ₂, lastIdx] using hj₀
  have hA₁_μ' : A₁ *ᵥ μ' = c := by
    have hQ₁_μ' : Q₁ *ᵥ μ' = μ := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Q₁, swapPermMatrix, Matrix.of_apply, μ', σ₂]
      rw [Finset.sum_eq_single (Equiv.swap j₀ lastIdx k)]
      · simp
      · intro j _ hj
        have hne : k ≠ Equiv.swap j₀ lastIdx j := fun h ↦ hj (Equiv.swap_apply_eq_iff.mp h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [A₁]
    rw [← Matrix.mulVec_mulVec, hQ₁_μ', hAμ]
  let x : Fin d → F := fun j ↦
    if j = lastIdx then (μ' lastIdx)⁻¹ else -μ' j * (μ' lastIdx)⁻¹
  let M₀ : Matrix (Fin m) (Fin d) F := Matrix.of fun i j ↦
    if j = lastIdx then c i else A₁ i j
  refine ⟨M₀, x, Q₁, isPermMatrix_swapPermMatrix (F := F) j₀ lastIdx,
    swapPermMatrix_transpose j₀ lastIdx, swapPermMatrix_mul_self j₀ lastIdx,
    fun i j hj ↦ ?_, fun i ↦ ?_, ?_⟩
  · have hj_ne : j ≠ lastIdx := fun h ↦ hj (congr_arg Fin.val h)
    simp only [M₀, Matrix.of_apply, hj_ne, ↓reduceIte]
    rfl
  · simp only [M₀, Matrix.of_apply, lastIdx, ↓reduceIte]
  · ext i j
    by_cases hj : j.val = d - 1
    · have hj_eq : j = lastIdx := Fin.ext hj
      subst hj_eq
      rw [mul_vMatrix_apply_last M₀ x i rfl]
      have hsum_split := Finset.add_sum_erase Finset.univ
        (fun k : Fin d ↦ M₀ i k * x k) (Finset.mem_univ lastIdx)
      have hdot := congr_fun hA₁_μ' i
      simp only [Matrix.mulVec, dotProduct] at hdot
      have hdot_split := Finset.add_sum_erase Finset.univ
        (fun k : Fin d ↦ A₁ i k * μ' k) (Finset.mem_univ lastIdx)
      rw [← hdot_split] at hdot
      have hrest : ∑ k ∈ Finset.univ.erase lastIdx, M₀ i k * x k =
          -(∑ k ∈ Finset.univ.erase lastIdx, A₁ i k * μ' k) * (μ' lastIdx)⁻¹ := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : k ≠ lastIdx := (Finset.mem_erase.mp hk).1
        simp only [M₀, Matrix.of_apply, hkne, ↓reduceIte, x]
        ring
      rw [← hsum_split, hrest]
      simp only [M₀, Matrix.of_apply, ↓reduceIte, x]
      have hmul_inv : A₁ i lastIdx * μ' lastIdx * (μ' lastIdx)⁻¹ = A₁ i lastIdx :=
        mul_inv_cancel_right₀ hμ'_last _
      calc
        A₁ i lastIdx
          = (A₁ i lastIdx * μ' lastIdx) * (μ' lastIdx)⁻¹ := hmul_inv.symm
        _ = (c i - ∑ k ∈ Finset.univ.erase lastIdx, A₁ i k * μ' k) *
              (μ' lastIdx)⁻¹ := by rw [← hdot, add_sub_cancel_right]
        _ = c i * (μ' lastIdx)⁻¹ +
              -(∑ k ∈ Finset.univ.erase lastIdx, A₁ i k * μ' k) * (μ' lastIdx)⁻¹ := by ring
    · have hj_ne : j ≠ lastIdx := fun h ↦ hj (congr_arg Fin.val h)
      rw [mul_vMatrix_apply_of_ne_last M₀ x i hj]
      simp only [M₀, Matrix.of_apply, hj_ne, ↓reduceIte]
      rfl

/-- **Observation 3.2 (`\label{obs:factor}`, Appendix A `\label{obs:factor-app}`)**:
Any $d \times d$ matrix $A$ over a field $\mathbb{F}$ ($d \ge 2$) factors as
$A = P_1 \cdot G_d(y)^T \cdot \mathrm{diag}(B, \lambda) \cdot G_d(x) \cdot P_2$
with $B \in \mathbb{F}^{(d-1)\times(d-1)}$, $x, y \in \mathbb{F}^d$, $\lambda \in \{0, 1\}$, and
permutation matrices $P_1, P_2$. -/
theorem exists_vMatrix_factor {F : Type*} [Field F] {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) F) :
    ∃ (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) (x y : Fin d → F) (lam : F)
      (P₁ P₂ : Matrix (Fin d) (Fin d) F),
      (lam = 0 ∨ lam = 1) ∧ IsPermMatrix P₁ ∧ IsPermMatrix P₂ ∧
      A = P₁ * (vMatrix d y)ᵀ *
        Matrix.reindex (finSumFinEquiv.trans (finCongr (by omega : (d - 1) + 1 = d)))
          (finSumFinEquiv.trans (finCongr (by omega : (d - 1) + 1 = d)))
          (Matrix.fromBlocks B 0 0 (Matrix.of fun (_ _ : Fin 1) ↦ lam)) *
        vMatrix d x * P₂ := by
  have hd1 : 1 ≤ d := by omega
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  have hlast_eq : lastIdx = finSumLastEquiv hd1 (Sum.inr 0) := (finSumLastEquiv_inr_zero hd1).symm
  have hrk_le : A.rank ≤ d := by simpa using A.rank_le_card_width
  rcases hrk_le.eq_or_lt with hrk_eq | hrk_lt
  · -- Case 1: `A` has full rank `d`
    obtain ⟨μ, hμ⟩ := exists_mulVec_eq_of_rank_eq hrk_eq (Pi.single lastIdx 1)
    have hμ_ne : μ ≠ 0 := by
      intro h0; have h1 := congr_fun hμ lastIdx; simp [h0, lastIdx] at h1
    obtain ⟨M₀, x, Q₁, hQ₁_perm, hQ₁_trans, hQ₁_sq, hM₀_left, hM₀_last, hAQ₁⟩ :=
      exists_col_reduced_vMatrix hd1 A (Pi.single lastIdx 1) μ hμ hμ_ne
    let A₁ : Matrix (Fin d) (Fin d) F := A * Q₁
    let B : Matrix (Fin (d - 1)) (Fin (d - 1)) F :=
      Matrix.of fun i j ↦ A₁ (finSumLastEquiv hd1 (Sum.inl i)) (finSumLastEquiv hd1 (Sum.inl j))
    let r : Fin (d - 1) → F := fun j ↦ A₁ lastIdx (finSumLastEquiv hd1 (Sum.inl j))
    have hM₀_blocks : M₀ = Matrix.reindex (finSumLastEquiv hd1) (finSumLastEquiv hd1)
        (Matrix.fromBlocks B 0 (Matrix.of fun (_ : Fin 1) j ↦ r j) 1) := by
      ext i j
      rw [← (finSumLastEquiv hd1).apply_symm_apply i, ← (finSumLastEquiv hd1).apply_symm_apply j,
        Matrix.reindex_apply, Matrix.submatrix_apply]
      simp only [Equiv.symm_apply_apply]
      rcases (finSumLastEquiv hd1).symm i with i' | i' <;>
        rcases (finSumLastEquiv hd1).symm j with j' | j'
      · rw [hM₀_left _ _ (finSumLastEquiv_inl_ne_last hd1 j')]; simp [B, A₁]
      · fin_cases j'
        have hj0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
        have hi_ne : finSumLastEquiv hd1 (Sum.inl i') ≠ lastIdx := by
          intro h; exact finSumLastEquiv_inl_ne_last hd1 i' (congr_arg Fin.val h)
        rw [hj0, finSumLastEquiv_inr_zero, hM₀_last]
        simp [hi_ne]
      · fin_cases i'
        have hi0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
        rw [hi0, finSumLastEquiv_inr_zero, hM₀_left _ _ (finSumLastEquiv_inl_ne_last hd1 j')]
        simp [r, A₁, lastIdx]
      · fin_cases i'; fin_cases j'
        have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
        rw [h0, finSumLastEquiv_inr_zero, hM₀_last]
        simp [lastIdx]
    have hA_det : A.det ≠ 0 := by
      have hinj : Function.Injective A.mulVec :=
        (rank_eq_card_iff_mulVec_injective A).mp hrk_eq
      exact ((Matrix.isUnit_iff_isUnit_det A).mp
        (Matrix.linearIndependent_col_iff_isUnit.mp
          (Matrix.mulVec_injective_iff.mp hinj))).ne_zero
    have hQ₁_det : Q₁.det ≠ 0 := by
      have hmul : Q₁.det * Q₁.det = 1 := by rw [← Matrix.det_mul, hQ₁_sq, Matrix.det_one]
      exact left_ne_zero_of_mul (hmul.symm ▸ one_ne_zero)
    have hM₀_det : M₀.det ≠ 0 := by
      have hA₁_det : A₁.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA_det hQ₁_det
      rw [show A₁ = M₀ * vMatrix d x from hAQ₁, Matrix.det_mul] at hA₁_det
      exact left_ne_zero_of_mul hA₁_det
    have hB_det : B.det ≠ 0 := by
      rwa [hM₀_blocks, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_one, mul_one] at hM₀_det
    have hBT_rank : Bᵀ.rank = d - 1 := by
      rw [Matrix.rank_transpose, Matrix.rank_of_det_ne_zero hB_det, Fintype.card_fin]
    obtain ⟨y', hy'⟩ := exists_mulVec_eq_of_rank_eq hBT_rank r
    have hval_lt : ∀ {k : Fin d}, k ≠ lastIdx → k.val < d - 1 := by
      intro k hk; have := k.isLt; have : k.val ≠ d - 1 := fun h ↦ hk (Fin.ext h); omega
    let y : Fin d → F := fun k ↦ if hk : k = lastIdx then 1 else y' ⟨k.val, hval_lt hk⟩
    let D₁ : Matrix (Fin d) (Fin d) F :=
      Matrix.reindex (finSumLastEquiv hd1) (finSumLastEquiv hd1)
        (Matrix.fromBlocks B 0 0 (Matrix.of fun (_ _ : Fin 1) ↦ (1 : F)))
    have hM₀_eq_D₁ : M₀ = (vMatrix d y)ᵀ * D₁ := by
      ext i j
      by_cases hi : i.val = d - 1
      · have hi_eq : i = lastIdx := Fin.ext hi
        subst hi_eq
        rw [transpose_vMatrix_mul_apply_last y D₁ rfl j, ← (finSumLastEquiv hd1).apply_symm_apply j]
        rcases (finSumLastEquiv hd1).symm j with j' | j'
        · have hsum_split := Finset.add_sum_erase Finset.univ
            (fun k : Fin d ↦ y k * D₁ k (finSumLastEquiv hd1 (Sum.inl j')))
            (Finset.mem_univ lastIdx)
          have hlast0 : y lastIdx * D₁ lastIdx (finSumLastEquiv hd1 (Sum.inl j')) = 0 := by
            rw [hlast_eq]; simp [D₁]
          rw [← hsum_split, hlast0, zero_add]
          have hsum_inl :
              ∑ k ∈ Finset.univ.erase lastIdx, y k * D₁ k (finSumLastEquiv hd1 (Sum.inl j')) =
              ∑ k' : Fin (d - 1), y' k' * B k' j' := by
            refine Finset.sum_bij (fun k hk ↦ ⟨k.val, hval_lt (Finset.mem_erase.mp hk).1⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a₁ _ a₂ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun k' _ ↦ ⟨finSumLastEquiv hd1 (Sum.inl k'), Finset.mem_erase.mpr ⟨fun h ↦
                finSumLastEquiv_inl_ne_last hd1 k' (congr_arg Fin.val h), Finset.mem_univ _⟩,
                Fin.ext (finSumLastEquiv_inl_val hd1 k')⟩)
              (fun k hk ↦ ?_)
            have hkne : k ≠ lastIdx := (Finset.mem_erase.mp hk).1
            let k' : Fin (d - 1) := ⟨k.val, hval_lt hkne⟩
            have hk_eq : k = finSumLastEquiv hd1 (Sum.inl k') :=
              Fin.ext (finSumLastEquiv_inl_val hd1 k').symm
            have hy_k : y k = y' k' := by
              dsimp only [y]
              split_ifs with h
              · exact absurd h hkne
              · rfl
            rw [hy_k]; congr 1; conv_lhs => rw [hk_eq]; simp [D₁]
          rw [hsum_inl]
          have hr_eq : (Bᵀ *ᵥ y') j' = r j' := congr_fun hy' j'
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hr_eq
          rw [Finset.sum_congr rfl (fun k' _ ↦ mul_comm (y' k') (B k' j')), hr_eq]
          simp [hM₀_blocks, r, lastIdx, finSumLastEquiv_symm_last]
        · fin_cases j'
          have hj0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
          rw [hj0, finSumLastEquiv_inr_zero, Finset.sum_eq_single lastIdx]
          · simp only [y, ↓reduceDIte, one_mul]
            conv_lhs => rw [hlast_eq]
            simp [D₁, hM₀_blocks, lastIdx, finSumLastEquiv_symm_last]
          · intro k _ hkne
            let k' : Fin (d - 1) := ⟨k.val, hval_lt hkne⟩
            have hk_eq : k = finSumLastEquiv hd1 (Sum.inl k') :=
              Fin.ext (finSumLastEquiv_inl_val hd1 k').symm
            conv_lhs => rw [hk_eq]; simp [D₁, finSumLastEquiv_symm_last]
          · intro h; exact absurd (Finset.mem_univ lastIdx) h
      · have hi_ne : i ≠ lastIdx := fun h ↦ hi (congr_arg Fin.val h)
        rw [transpose_vMatrix_mul_apply_of_ne_last y D₁ hi j]
        let i' : Fin (d - 1) := ⟨i.val, hval_lt hi_ne⟩
        have hi_eq : i = finSumLastEquiv hd1 (Sum.inl i') :=
          Fin.ext (finSumLastEquiv_inl_val hd1 i').symm
        rw [← (finSumLastEquiv hd1).apply_symm_apply j, hi_eq]
        rcases (finSumLastEquiv hd1).symm j with j' | j'
        · simp [hM₀_blocks, D₁]
        · fin_cases j'; simp [hM₀_blocks, D₁]
    refine ⟨B, x, y, 1, 1, Q₁ᵀ, Or.inr rfl, isPermMatrix_one, hQ₁_perm.transpose, ?_⟩
    calc
      A = A * 1 := (Matrix.mul_one A).symm
      _ = A * (Q₁ * Q₁ᵀ) := by rw [hQ₁_trans, hQ₁_sq]
      _ = (A * Q₁) * Q₁ᵀ := by rw [Matrix.mul_assoc]
      _ = (M₀ * vMatrix d x) * Q₁ᵀ := by rw [hAQ₁]
      _ = 1 * (vMatrix d y)ᵀ * D₁ * vMatrix d x * Q₁ᵀ := by
          rw [Matrix.one_mul, hM₀_eq_D₁]
  · -- Case 2: `A` has rank `< d`
    obtain ⟨μ, j₀, hA_μ, hj₀⟩ := exists_ne_zero_mulVec_eq_zero_of_rank_lt hrk_lt
    have hμ_ne : μ ≠ 0 := Function.ne_iff.mpr ⟨j₀, hj₀⟩
    obtain ⟨M₀, x, Q₁, hQ₁_perm, hQ₁_trans, hQ₁_sq, hM₀_left, hM₀_last, hAQ₁⟩ :=
      exists_col_reduced_vMatrix hd1 A 0 μ hA_μ hμ_ne
    let A₁ : Matrix (Fin d) (Fin d) F := A * Q₁
    let A' : Matrix (Fin d) (Fin (d - 1)) F :=
      Matrix.of fun i j ↦ A₁ i (finSumLastEquiv hd1 (Sum.inl j))
    have hA'_rank : A'.rank < d := by
      have hsub : A' = A₁.submatrix id (fun j : Fin (d - 1) ↦ finSumLastEquiv hd1 (Sum.inl j)) :=
        rfl
      rw [hsub]
      exact ((Matrix.rank_submatrix_le _ _ _).trans (Matrix.rank_mul_le_left A Q₁)).trans_lt hrk_lt
    have hA'T_rank : A'ᵀ.rank < d := by rwa [Matrix.rank_transpose]
    obtain ⟨ν, i₀, hA'T_ν, hi₀⟩ := exists_ne_zero_mulVec_eq_zero_of_rank_lt hA'T_rank
    have hν_ne : ν ≠ 0 := Function.ne_iff.mpr ⟨i₀, hi₀⟩
    obtain ⟨N₀, y, P₁, hP₁_perm, hP₁_trans, hP₁_sq, hN₀_left, hN₀_last, hA'TP₁⟩ :=
      exists_col_reduced_vMatrix hd1 A'ᵀ 0 ν hA'T_ν hν_ne
    let B : Matrix (Fin (d - 1)) (Fin (d - 1)) F :=
      Matrix.of fun i j ↦ N₀ j (finSumLastEquiv hd1 (Sum.inl i))
    let D₀ : Matrix (Fin d) (Fin d) F :=
      Matrix.reindex (finSumLastEquiv hd1) (finSumLastEquiv hd1)
        (Matrix.fromBlocks B 0 0 (Matrix.of fun (_ _ : Fin 1) ↦ (0 : F)))
    have hP₁M₀ : P₁ᵀ * M₀ = (vMatrix d y)ᵀ * D₀ := by
      have hA'P₁ : P₁ᵀ * A' = (vMatrix d y)ᵀ * N₀ᵀ := by
        rw [← Matrix.transpose_transpose A', ← Matrix.transpose_mul, hA'TP₁,
          Matrix.transpose_mul]
      ext i j
      rw [← (finSumLastEquiv hd1).apply_symm_apply j]
      rcases (finSumLastEquiv hd1).symm j with j' | j'
      · have hj_ne := finSumLastEquiv_inl_ne_last hd1 j'
        have hLHS : (P₁ᵀ * M₀) i (finSumLastEquiv hd1 (Sum.inl j')) = (P₁ᵀ * A') i j' := by
          simp only [Matrix.mul_apply, A', Matrix.of_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hM₀_left k _ hj_ne]
        have hRHS : ((vMatrix d y)ᵀ * D₀) i (finSumLastEquiv hd1 (Sum.inl j')) =
            ((vMatrix d y)ᵀ * N₀ᵀ) i j' := by
          simp only [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          by_cases hk : k.val = d - 1
          · have hk_eq : k = finSumLastEquiv hd1 (Sum.inr 0) :=
              (Fin.ext hk).trans (finSumLastEquiv_inr_zero hd1).symm
            rw [hk_eq, finSumLastEquiv_inr_zero]
            simp [D₀, Matrix.transpose_apply, hN₀_last j', finSumLastEquiv_symm_last]
          · let k' : Fin (d - 1) := ⟨k.val, by have := k.isLt; omega⟩
            have hk_eq : k = finSumLastEquiv hd1 (Sum.inl k') :=
              Fin.ext (finSumLastEquiv_inl_val hd1 k').symm
            rw [hk_eq]
            simp [D₀, B, Matrix.transpose_apply]
        rw [hLHS, hRHS, hA'P₁]
      · fin_cases j'
        have hj0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
        rw [hj0, finSumLastEquiv_inr_zero]
        have hLHS : (P₁ᵀ * M₀) i lastIdx = 0 := by
          simp [Matrix.mul_apply, lastIdx, hM₀_last]
        rw [hLHS]
        symm
        simp only [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [← (finSumLastEquiv hd1).apply_symm_apply k, ← finSumLastEquiv_inr_zero hd1]
        rcases (finSumLastEquiv hd1).symm k with k' | k' <;> simp [D₀]
    refine ⟨B, x, y, 0, P₁, Q₁ᵀ, Or.inl rfl, hP₁_perm, hQ₁_perm.transpose, ?_⟩
    calc
      A = (P₁ * P₁ᵀ) * A * (Q₁ * Q₁ᵀ) := by
          rw [hP₁_trans, hP₁_sq, hQ₁_trans, hQ₁_sq, Matrix.one_mul, Matrix.mul_one]
      _ = P₁ * (P₁ᵀ * (A * Q₁)) * Q₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = P₁ * ((P₁ᵀ * M₀) * vMatrix d x) * Q₁ᵀ := by
          rw [hAQ₁]; simp only [Matrix.mul_assoc]
      _ = P₁ * (vMatrix d y)ᵀ * D₀ * vMatrix d x * Q₁ᵀ := by
          rw [hP₁M₀]; simp only [Matrix.mul_assoc]

end ObservationFactor

/-! ### 4. Full V-matrix decomposition (Corollary 3.3) -/

section CorollaryDecomp

private def embedLastBlock {F : Type*} [Zero F] {d : ℕ} (hd : 1 ≤ d)
    (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) (lam : F) :
    Matrix (Fin d) (Fin d) F :=
  Matrix.reindex (finSumLastEquiv hd) (finSumLastEquiv hd)
    (Matrix.fromBlocks B 0 0 (Matrix.of fun (_ _ : Fin 1) ↦ lam))

private lemma embedLastBlock_mul {F : Type*} [Semiring F] {d : ℕ} (hd : 1 ≤ d)
    (B₁ B₂ : Matrix (Fin (d - 1)) (Fin (d - 1)) F) (c₁ c₂ : F) :
    embedLastBlock hd (B₁ * B₂) (c₁ * c₂) =
      embedLastBlock hd B₁ c₁ * embedLastBlock hd B₂ c₂ := by
  simp only [embedLastBlock, Matrix.reindex_apply]
  rw [← Matrix.submatrix_mul (he₂ := (finSumLastEquiv hd).symm.bijective),
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 2
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]

private lemma embedLastBlock_transpose {F : Type*} [Zero F] {d : ℕ} (hd : 1 ≤ d)
    (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) (lam : F) :
    (embedLastBlock hd B lam)ᵀ = embedLastBlock hd Bᵀ lam := by
  ext i j
  simp only [Matrix.transpose_apply, embedLastBlock, Matrix.reindex_apply]
  rcases h1 : (finSumLastEquiv hd).symm i with i' | i' <;>
    rcases h2 : (finSumLastEquiv hd).symm j with j' | j' <;> simp [h1, h2]

private lemma embedLastBlock_isDiag {F : Type*} [Zero F] {d : ℕ} (hd : 1 ≤ d)
    {W : Matrix (Fin (d - 1)) (Fin (d - 1)) F} (hW : W.IsDiag) (lam : F) :
    (embedLastBlock hd W lam).IsDiag := by
  intro i j hij
  simp only [embedLastBlock, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsymm : (finSumLastEquiv hd).symm i ≠ (finSumLastEquiv hd).symm j :=
    (finSumLastEquiv hd).symm.injective.ne hij
  rcases h1 : (finSumLastEquiv hd).symm i with i' | i' <;>
    rcases h2 : (finSumLastEquiv hd).symm j with j' | j'
  · simp only [Matrix.fromBlocks_apply₁₁]
    exact hW fun heq ↦ hsymm (h1.trans ((congr_arg Sum.inl heq).trans h2.symm))
  · simp
  · simp
  · exact absurd (h1.trans ((congr_arg Sum.inr (Subsingleton.elim i' j')).trans h2.symm)) hsymm

private lemma isDiag_conj_swapPermMatrix {n : ℕ} {F : Type*} [Semiring F]
    (a b : Fin n) {W : Matrix (Fin n) (Fin n) F} (hW : W.IsDiag) :
    (swapPermMatrix (F := F) a b * W * swapPermMatrix a b).IsDiag := by
  intro i j hij
  rw [mul_swapPermMatrix_apply, swapPermMatrix_mul_apply]
  exact hW ((Equiv.swap a b).injective.ne hij)

private lemma embedLastBlock_isPermMatrix {F : Type*} [Zero F] [One F] {d : ℕ} (hd : 1 ≤ d)
    {P : Matrix (Fin (d - 1)) (Fin (d - 1)) F} (hP : IsPermMatrix P) :
    IsPermMatrix (embedLastBlock hd P 1) := by
  classical
  obtain ⟨σ, rfl⟩ := hP
  refine ⟨(finSumLastEquiv hd).symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin 1))).trans
      (finSumLastEquiv hd)), ?_⟩
  ext i j
  rw [← (finSumLastEquiv hd).apply_symm_apply i, ← (finSumLastEquiv hd).apply_symm_apply j]
  simp only [embedLastBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.sumCongr_apply, Matrix.of_apply]
  rcases (finSumLastEquiv hd).symm i with i' | i' <;>
    rcases (finSumLastEquiv hd).symm j with j' | j'
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Sum.map_inl,
      EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
    split_ifs <;> rfl
  · simp
  · simp
  · simp [Subsingleton.elim i' j']

private def liftVVec {F : Type*} [Zero F] {d : ℕ} (hd : 2 ≤ d) (x : Fin (d - 1) → F) :
    Fin d → F := fun i ↦
  if hi1 : i.val = d - 2 then 0
  else if hi2 : i.val = d - 1 then x ⟨d - 2, by omega⟩
  else x ⟨i.val, by have := i.isLt; omega⟩

private def swapSum {d : ℕ} (hd : 2 ≤ d) :
    Fin (d - 1) ⊕ Fin 1 → Fin (d - 1) ⊕ Fin 1
  | Sum.inl j' => if j'.val = d - 2 then Sum.inr 0 else Sum.inl j'
  | Sum.inr _ => Sum.inl ⟨d - 2, by omega⟩

private lemma swap_finSumLastEquiv {d : ℕ} (hd : 2 ≤ d) (a : Fin (d - 1) ⊕ Fin 1) :
    let iPrev : Fin d := ⟨d - 2, by omega⟩
    let iLast : Fin d := ⟨d - 1, by omega⟩
    Equiv.swap iPrev iLast (finSumLastEquiv (by omega : 1 ≤ d) a) =
      finSumLastEquiv (by omega : 1 ≤ d) (swapSum hd a) := by
  intro iPrev iLast
  rcases a with j' | j'
  · dsimp only [swapSum]
    split_ifs with hj'
    · have heq : finSumLastEquiv (by omega : 1 ≤ d) (Sum.inl j') = iPrev :=
        Fin.ext ((finSumLastEquiv_inl_val _ j').trans hj')
      rw [heq, Equiv.swap_apply_left, finSumLastEquiv_inr_zero]
    · refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · intro h; exact hj' (congr_arg Fin.val h)
      · intro h; exact finSumLastEquiv_inl_ne_last _ j' (congr_arg Fin.val h)
  · fin_cases j'
    have hj0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    have heq : finSumLastEquiv (by omega : 1 ≤ d) (Sum.inl ⟨d - 2, by omega⟩) = iPrev :=
      Fin.ext (finSumLastEquiv_inl_val _ _)
    rw [hj0, finSumLastEquiv_inr_zero, Equiv.swap_apply_right, swapSum, heq]

private lemma embedLastBlock_vMatrix_one {F : Type*} [Semiring F] {d : ℕ} (hd : 2 ≤ d)
    (x : Fin (d - 1) → F) :
    let iPrev : Fin d := ⟨d - 2, by omega⟩
    let iLast : Fin d := ⟨d - 1, by omega⟩
    let S : Matrix (Fin d) (Fin d) F := swapPermMatrix iPrev iLast
    embedLastBlock (by omega : 1 ≤ d) (vMatrix (d - 1) x) 1 =
      S * vMatrix d (liftVVec hd x) * S := by
  intro iPrev iLast S
  have hd1 : 1 ≤ d := by omega
  ext i j
  rw [← (finSumLastEquiv hd1).apply_symm_apply i, ← (finSumLastEquiv hd1).apply_symm_apply j,
    mul_swapPermMatrix_apply, swapPermMatrix_mul_apply, swap_finSumLastEquiv hd,
    swap_finSumLastEquiv hd]
  simp only [embedLastBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases (finSumLastEquiv hd1).symm i with i' | i' <;>
    rcases (finSumLastEquiv hd1).symm j with j' | j'
  · simp only [Matrix.fromBlocks_apply₁₁, vMatrix_apply, swapSum]
    by_cases hj' : j'.val = d - 2
    · simp only [hj', Nat.sub_sub, ↓reduceIte, finSumLastEquiv_inr_val]
      by_cases hi' : i'.val = d - 2
      · simp only [hi', ↓reduceIte, liftVVec, finSumLastEquiv_inr_val]
        split_ifs with h1
        · omega
        · congr 1; exact Fin.ext hi'
      · simp only [hi', ↓reduceIte, liftVVec, finSumLastEquiv_inl_val]
        split_ifs with h1 h2
        · exact False.elim h1
        · exact absurd h2 (finSumLastEquiv_inl_ne_last hd1 i')
        · rfl
    · simp only [hj', Nat.sub_sub, ↓reduceIte, finSumLastEquiv_inl_ne_last hd1 j']
      by_cases hi' : i'.val = d - 2
      · have hne1 : i' ≠ j' := fun h ↦ hj' (h ▸ hi')
        have hne2 : finSumLastEquiv hd1 (Sum.inr 0) ≠ finSumLastEquiv hd1 (Sum.inl j') :=
          fun h ↦ by cases (finSumLastEquiv hd1).injective h
        simp [hi', hne1, hne2]
      · simp only [hi', ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, vMatrix_apply, swapSum,
      finSumLastEquiv_inl_ne_last hd1, ↓reduceIte]
    by_cases hi' : i'.val = d - 2
    · have hne : finSumLastEquiv hd1 (Sum.inr 0) ≠
          finSumLastEquiv hd1 (Sum.inl ⟨d - 2, by omega⟩) :=
        fun h ↦ by cases (finSumLastEquiv hd1).injective h
      simp [hi', hne]
    · have hne : finSumLastEquiv hd1 (Sum.inl i') ≠
          finSumLastEquiv hd1 (Sum.inl ⟨d - 2, by omega⟩) :=
        fun h ↦ hi' (congr_arg Fin.val (Sum.inl.inj ((finSumLastEquiv hd1).injective h)))
      simp [hi', hne]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, vMatrix_apply, swapSum]
    by_cases hj' : j'.val = d - 2
    · simp [hj', finSumLastEquiv_inr_val, finSumLastEquiv_inl_val, liftVVec]
    · have hne : finSumLastEquiv hd1 (Sum.inl ⟨d - 2, by omega⟩) ≠
          finSumLastEquiv hd1 (Sum.inl j') :=
        fun h ↦ hj' (congr_arg Fin.val (Sum.inl.inj ((finSumLastEquiv hd1).injective h))).symm
      simp [hj', finSumLastEquiv_inl_ne_last hd1 j', hne]
  · have hne : (finSumLastEquiv hd1 (Sum.inl ⟨d - 2, by omega⟩)).val ≠ d - 1 :=
      finSumLastEquiv_inl_ne_last hd1 _
    simp [swapSum, vMatrix_apply, hne]

private lemma mul_list_prod_ofFn_shift_right {α : Type*} [Monoid α] (m : ℕ)
    (L V : Fin (m + 1) → α) (S : α) :
    S * (List.ofFn fun j : Fin (m + 1) ↦
      (if j.val = 0 then L j * S else S * L j * S) * V j).prod =
      (List.ofFn fun j : Fin (m + 1) ↦ (S * L j * S) * V j).prod := by
  cases m with
  | zero => simp [List.ofFn_succ, mul_assoc]
  | succ m =>
    rw [List.ofFn_succ]
    conv_rhs => rw [List.ofFn_succ]
    simp only [List.prod_cons, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, mul_assoc]

private lemma list_prod_ofFn_shift_right {α : Type*} [Monoid α] (m : ℕ)
    (L V : Fin (m + 1) → α) (S : α) :
    (List.ofFn fun j : Fin (m + 1) ↦ L j * (S * V j * S)).prod =
      (List.ofFn fun j : Fin (m + 1) ↦
        (if j.val = 0 then L j * S else S * L j * S) * V j).prod * S := by
  induction m with
  | zero =>
    simp [List.ofFn_succ, mul_assoc]
  | succ m ih =>
    rw [List.ofFn_succ]
    conv_rhs => rw [List.ofFn_succ]
    rw [List.prod_cons, List.prod_cons,
      ih (fun j : Fin (m + 1) ↦ L j.succ) (fun j : Fin (m + 1) ↦ V j.succ)]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, mul_assoc]
    congr 3
    rw [← mul_assoc]
    congr 1
    have hmul := mul_list_prod_ofFn_shift_right m (fun j ↦ L j.succ) (fun j ↦ V j.succ) S
    simp only [mul_assoc] at hmul ⊢
    exact hmul

private lemma list_prod_ofFn_shift_left {α : Type*} [Monoid α] (m : ℕ)
    (U R : Fin (m + 1) → α) (S : α) :
    (List.ofFn fun j : Fin (m + 1) ↦
      (S * U ⟨m - j.val, by omega⟩ * S) * R ⟨m - j.val, by omega⟩).prod =
      S * (List.ofFn fun j : Fin (m + 1) ↦
        U ⟨m - j.val, by omega⟩ *
          (if m - j.val = 0 then S * R ⟨m - j.val, by omega⟩
           else S * R ⟨m - j.val, by omega⟩ * S)).prod := by
  induction m with
  | zero =>
    simp [List.ofFn_succ, mul_assoc]
  | succ m ih =>
    rw [List.ofFn_succ]
    conv_rhs => rw [List.ofFn_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.succ_ne_zero, ↓reduceIte,
      List.prod_cons, Fin.val_succ, Nat.succ_sub_succ]
    have hcongr1 : (List.ofFn fun j : Fin (m + 1) ↦
        (S * U ⟨m - j.val, by omega⟩ * S) * R ⟨m - j.val, by omega⟩) =
        List.ofFn fun j : Fin (m + 1) ↦
          (S * (fun r : Fin (m + 1) ↦ U r.castSucc) ⟨m - j.val, by omega⟩ * S) *
            (fun r : Fin (m + 1) ↦ R r.castSucc) ⟨m - j.val, by omega⟩ :=
      congr_arg List.ofFn (funext fun _ ↦ rfl)
    have hcongr2 : (List.ofFn fun j : Fin (m + 1) ↦
        U ⟨m - j.val, by omega⟩ *
          (if m - j.val = 0 then S * R ⟨m - j.val, by omega⟩
           else S * R ⟨m - j.val, by omega⟩ * S)) =
        List.ofFn fun j : Fin (m + 1) ↦
          (fun r : Fin (m + 1) ↦ U r.castSucc) ⟨m - j.val, by omega⟩ *
            (if m - j.val = 0 then S * (fun r : Fin (m + 1) ↦ R r.castSucc) ⟨m - j.val, by omega⟩
             else S * (fun r : Fin (m + 1) ↦ R r.castSucc) ⟨m - j.val, by omega⟩ * S) :=
      congr_arg List.ofFn (funext fun _ ↦ rfl)
    rw [hcongr1, hcongr2,
      ih (fun r : Fin (m + 1) ↦ U r.castSucc) (fun r : Fin (m + 1) ↦ R r.castSucc)]
    simp only [mul_assoc]

/-- **Corollary 3.3 (`\label{cor:decomp}`)**:
Every $d \times d$ matrix $A$ over a field $\mathbb{F}$ ($d \ge 2$) admits a decomposition
$$A = Q_1 G_d(Y_1)^T \cdots Q_{d-1} G_d(Y_{d-1})^T \cdot W \cdot
G_d(X_{d-1}) P_{d-1} \cdots G_d(X_1) P_1$$
where $W$ is diagonal, $X_j, Y_j \in \mathbb{F}^d$, and $P_j, Q_j$ are permutation matrices. -/
theorem exists_vMatrix_decomp {F : Type*} [Field F] {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) F) :
    ∃ (W : Matrix (Fin d) (Fin d) F) (X Y : Fin (d - 1) → Fin d → F)
      (P Q : Fin (d - 1) → Matrix (Fin d) (Fin d) F),
      W.IsDiag ∧ (∀ j, IsPermMatrix (P j)) ∧ (∀ j, IsPermMatrix (Q j)) ∧
      A = (List.ofFn fun j : Fin (d - 1) ↦ Q j * (vMatrix d (Y j))ᵀ).prod * W *
        (List.ofFn fun j : Fin (d - 1) ↦
          vMatrix d (X ⟨d - 2 - j.val, by omega⟩) * P ⟨d - 2 - j.val, by omega⟩).prod := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 2 := ⟨d - 2, by omega⟩
  induction m with
  | zero =>
    obtain ⟨B, x, y, lam, P₁, P₂, _, hP₁, hP₂, hA⟩ := exists_vMatrix_factor (by omega : 2 ≤ 2) A
    let W : Matrix (Fin 2) (Fin 2) F := embedLastBlock (by omega : 1 ≤ 2) B lam
    have hW : W.IsDiag := by
      refine embedLastBlock_isDiag (by omega : 1 ≤ 2) ?_ lam
      intro i j hij
      fin_cases i; fin_cases j
      exact absurd rfl hij
    refine ⟨W, fun _ ↦ x, fun _ ↦ y, fun _ ↦ P₂, fun _ ↦ P₁, hW,
      fun _ ↦ hP₂, fun _ ↦ hP₁, ?_⟩
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.mul_assoc]
    simpa [W, embedLastBlock, finSumLastEquiv, Matrix.mul_assoc] using hA
  | succ m ih =>
    have hd : 2 ≤ m + 3 := by omega
    have hd1 : 1 ≤ m + 3 := by omega
    obtain ⟨B, x₀, y₀, lam, P₁, P₂, _, hP₁, hP₂, hA⟩ := exists_vMatrix_factor hd A
    obtain ⟨W', X', Y', P', Q', hW', hP', hQ', hB⟩ := ih (by omega : 2 ≤ m + 2) B
    have hB' : B = (List.ofFn fun j : Fin (m + 1) ↦ Q' j * (vMatrix (m + 2) (Y' j))ᵀ).prod * W' *
        (List.ofFn fun j : Fin (m + 1) ↦
          vMatrix (m + 2) (X' ⟨m - j.val, by omega⟩) * P' ⟨m - j.val, by omega⟩).prod := by
      simpa [Nat.add_sub_cancel] using hB
    let iPrev : Fin (m + 3) := ⟨m + 1, by omega⟩
    let iLast : Fin (m + 3) := ⟨m + 2, by omega⟩
    let S : Matrix (Fin (m + 3)) (Fin (m + 3)) F := swapPermMatrix iPrev iLast
    have hS_perm : IsPermMatrix S := isPermMatrix_swapPermMatrix (F := F) iPrev iLast
    have hS_trans : Sᵀ = S := swapPermMatrix_transpose iPrev iLast
    have hv_embed : ∀ z : Fin (m + 2) → F,
        embedLastBlock hd1 (vMatrix (m + 2) z) 1 =
          S * vMatrix (m + 3) (liftVVec hd z) * S :=
      fun z ↦ embedLastBlock_vMatrix_one hd z
    have hB_embed : embedLastBlock hd1 B lam =
        embedLastBlock hd1
          ((List.ofFn fun j : Fin (m + 1) ↦ Q' j * (vMatrix (m + 2) (Y' j))ᵀ).prod) 1 *
        embedLastBlock hd1 W' lam *
        embedLastBlock hd1
          ((List.ofFn fun j : Fin (m + 1) ↦
            vMatrix (m + 2) (X' ⟨m - j.val, by omega⟩) * P' ⟨m - j.val, by omega⟩).prod) 1 := by
      have hlam : lam = 1 * lam * 1 := by simp
      conv_lhs => rw [hB', hlam]
      rw [← embedLastBlock_mul hd1, ← embedLastBlock_mul hd1]
    have hhom : ∀ l : List (Matrix (Fin (m + 2)) (Fin (m + 2)) F),
        embedLastBlock hd1 l.prod 1 = (l.map fun M ↦ embedLastBlock hd1 M 1).prod := by
      intro l
      induction l with
      | nil =>
        ext i j
        rw [← (finSumLastEquiv hd1).apply_symm_apply i, ← (finSumLastEquiv hd1).apply_symm_apply j]
        simp only [List.prod_nil, List.map_nil, embedLastBlock, Matrix.reindex_apply]
        rcases (finSumLastEquiv hd1).symm i with i' | i' <;>
          rcases (finSumLastEquiv hd1).symm j with j' | j'
        · simp [Matrix.one_apply]
        · simp
        · simp
        · fin_cases i'; fin_cases j'; simp
      | cons a t iht =>
        simp only [List.prod_cons, List.map_cons]
        have h1 : (1 : F) = 1 * 1 := (one_mul 1).symm
        conv_lhs => rw [h1]
        rw [embedLastBlock_mul hd1 a t.prod 1 1, iht]
    have hleft_prod :
        embedLastBlock hd1
          ((List.ofFn fun j : Fin (m + 1) ↦ Q' j * (vMatrix (m + 2) (Y' j))ᵀ).prod) 1 =
        (List.ofFn fun j : Fin (m + 1) ↦
          (if j.val = 0 then embedLastBlock hd1 (Q' j) 1 * S
           else S * embedLastBlock hd1 (Q' j) 1 * S) *
            (vMatrix (m + 3) (liftVVec hd (Y' j)))ᵀ).prod * S := by
      have hmap : embedLastBlock hd1
          ((List.ofFn fun j : Fin (m + 1) ↦ Q' j * (vMatrix (m + 2) (Y' j))ᵀ).prod) 1 =
          (List.ofFn fun j : Fin (m + 1) ↦
            embedLastBlock hd1 (Q' j) 1 *
              (S * (vMatrix (m + 3) (liftVVec hd (Y' j)))ᵀ * S)).prod := by
        rw [hhom, List.map_ofFn]
        refine congr_arg List.prod (congr_arg List.ofFn (funext fun j ↦ ?_))
        simp only [Function.comp_apply]
        have h1 : (1 : F) = 1 * 1 := (one_mul 1).symm
        conv_lhs => rw [h1]
        rw [embedLastBlock_mul hd1 (Q' j) (vMatrix (m + 2) (Y' j))ᵀ 1 1,
          ← embedLastBlock_transpose hd1 (vMatrix (m + 2) (Y' j)) 1, hv_embed (Y' j)]
        simp only [Matrix.transpose_mul, hS_trans, Matrix.mul_assoc]
      rw [hmap]
      exact list_prod_ofFn_shift_right m
        (fun j ↦ embedLastBlock hd1 (Q' j) 1)
        (fun j ↦ (vMatrix (m + 3) (liftVVec hd (Y' j)))ᵀ) S
    have hright_prod :
        embedLastBlock hd1
          ((List.ofFn fun j : Fin (m + 1) ↦
            vMatrix (m + 2) (X' ⟨m - j.val, by omega⟩) * P' ⟨m - j.val, by omega⟩).prod) 1 =
        S * (List.ofFn fun j : Fin (m + 1) ↦
          vMatrix (m + 3) (liftVVec hd (X' ⟨m - j.val, by omega⟩)) *
            (if m - j.val = 0 then S * embedLastBlock hd1 (P' ⟨m - j.val, by omega⟩) 1
             else S * embedLastBlock hd1 (P' ⟨m - j.val, by omega⟩) 1 * S)).prod := by
      have hmap : embedLastBlock hd1
          ((List.ofFn fun j : Fin (m + 1) ↦
            vMatrix (m + 2) (X' ⟨m - j.val, by omega⟩) * P' ⟨m - j.val, by omega⟩).prod) 1 =
          (List.ofFn fun j : Fin (m + 1) ↦
            (S * vMatrix (m + 3) (liftVVec hd (X' ⟨m - j.val, by omega⟩)) * S) *
              embedLastBlock hd1 (P' ⟨m - j.val, by omega⟩) 1).prod := by
        rw [hhom, List.map_ofFn]
        refine congr_arg List.prod (congr_arg List.ofFn (funext fun j ↦ ?_))
        simp only [Function.comp_apply]
        have h1 : (1 : F) = 1 * 1 := (one_mul 1).symm
        conv_lhs => rw [h1]
        rw [embedLastBlock_mul hd1 (vMatrix (m + 2) _) (P' _) 1 1, hv_embed]
      rw [hmap]
      exact list_prod_ofFn_shift_left m
        (fun r ↦ vMatrix (m + 3) (liftVVec hd (X' r)))
        (fun r ↦ embedLastBlock hd1 (P' r) 1) S
    let W : Matrix (Fin (m + 3)) (Fin (m + 3)) F := S * embedLastBlock hd1 W' lam * S
    have hW : W.IsDiag :=
      isDiag_conj_swapPermMatrix iPrev iLast (embedLastBlock_isDiag hd1 hW' lam)
    let X : Fin (m + 2) → Fin (m + 3) → F := Fin.cons x₀ fun j ↦ liftVVec hd (X' j)
    let Y : Fin (m + 2) → Fin (m + 3) → F := Fin.cons y₀ fun j ↦ liftVVec hd (Y' j)
    let P : Fin (m + 2) → Matrix (Fin (m + 3)) (Fin (m + 3)) F := Fin.cons P₂ fun j ↦
      if j.val = 0 then S * embedLastBlock hd1 (P' j) 1
      else S * embedLastBlock hd1 (P' j) 1 * S
    let Q : Fin (m + 2) → Matrix (Fin (m + 3)) (Fin (m + 3)) F := Fin.cons P₁ fun j ↦
      if j.val = 0 then embedLastBlock hd1 (Q' j) 1 * S
      else S * embedLastBlock hd1 (Q' j) 1 * S
    have hP : ∀ j : Fin (m + 2), IsPermMatrix (P j) := by
      refine Fin.cases hP₂ fun j ↦ ?_
      simp only [P, Fin.cons_succ]
      split_ifs
      · exact hS_perm.mul (embedLastBlock_isPermMatrix hd1 (hP' j))
      · exact (hS_perm.mul (embedLastBlock_isPermMatrix hd1 (hP' j))).mul hS_perm
    have hQ : ∀ j : Fin (m + 2), IsPermMatrix (Q j) := by
      refine Fin.cases hP₁ fun j ↦ ?_
      simp only [Q, Fin.cons_succ]
      split_ifs
      · exact (embedLastBlock_isPermMatrix hd1 (hQ' j)).mul hS_perm
      · exact (hS_perm.mul (embedLastBlock_isPermMatrix hd1 (hQ' j))).mul hS_perm
    refine ⟨W, X, Y, P, Q, hW, hP, hQ, ?_⟩
    have hleft_eq :
        (List.ofFn fun j : Fin (m + 2) ↦ Q j * (vMatrix (m + 3) (Y j))ᵀ).prod =
          P₁ * (vMatrix (m + 3) y₀)ᵀ *
            (List.ofFn fun j : Fin (m + 1) ↦
              (if j.val = 0 then embedLastBlock hd1 (Q' j) 1 * S
               else S * embedLastBlock hd1 (Q' j) 1 * S) *
                (vMatrix (m + 3) (liftVVec hd (Y' j)))ᵀ).prod := by
      rw [List.ofFn_succ, List.prod_cons]
      rfl
    have hright_eq :
        (List.ofFn fun j : Fin (m + 2) ↦
          vMatrix (m + 3) (X ⟨m + 1 - j.val, by omega⟩) * P ⟨m + 1 - j.val, by omega⟩).prod =
        (List.ofFn fun j : Fin (m + 1) ↦
          vMatrix (m + 3) (liftVVec hd (X' ⟨m - j.val, by omega⟩)) *
            (if m - j.val = 0 then S * embedLastBlock hd1 (P' ⟨m - j.val, by omega⟩) 1
             else S * embedLastBlock hd1 (P' ⟨m - j.val, by omega⟩) 1 * S)).prod *
          (vMatrix (m + 3) x₀ * P₂) := by
      have hrev : (List.ofFn fun j : Fin (m + 2) ↦
          vMatrix (m + 3) (X ⟨m + 1 - j.val, by omega⟩) * P ⟨m + 1 - j.val, by omega⟩) =
          (List.ofFn fun j : Fin (m + 1) ↦
            vMatrix (m + 3) (liftVVec hd (X' ⟨m - j.val, by omega⟩)) *
              (if m - j.val = 0 then S * embedLastBlock hd1 (P' ⟨m - j.val, by omega⟩) 1
               else S * embedLastBlock hd1 (P' ⟨m - j.val, by omega⟩) 1 * S)) ++
            [vMatrix (m + 3) x₀ * P₂] := by
        refine List.ext_getElem ?_ fun idx h1 h2 ↦ ?_
        · simp
        · simp only [List.length_ofFn] at h1
          by_cases hlt : idx < m + 1
          · rw [List.getElem_append_left (by simpa using hlt)]
            simp only [List.getElem_ofFn]
            have hidx_eq : (⟨m + 1 - idx, by omega⟩ : Fin (m + 2)) =
                (⟨m - idx, by omega⟩ : Fin (m + 1)).succ := by
              ext; simp; omega
            rw [hidx_eq]
            simp only [X, P, Fin.cons_succ]
          · have hidx_eq : idx = m + 1 := by omega
            subst hidx_eq
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn]
            have h0 : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
            rw [h0]
            simp [X, P]
      rw [hrev, List.prod_append, List.prod_singleton]
    have hA_clean : A = P₁ * (vMatrix (m + 3) y₀)ᵀ * embedLastBlock hd1 B lam *
        vMatrix (m + 3) x₀ * P₂ := by
      simpa [embedLastBlock, finSumLastEquiv] using hA
    change A = (List.ofFn fun j : Fin (m + 2) ↦ Q j * (vMatrix (m + 3) (Y j))ᵀ).prod * W *
      (List.ofFn fun j : Fin (m + 2) ↦
        vMatrix (m + 3) (X ⟨m + 1 - j.val, by omega⟩) * P ⟨m + 1 - j.val, by omega⟩).prod
    rw [hleft_eq, hright_eq, hA_clean, hB_embed, hleft_prod, hright_prod]
    simp only [Matrix.mul_assoc]
    congr 3
    simp only [← Matrix.mul_assoc, W]

end CorollaryDecomp

end Papers.arxiv_2103_05631
