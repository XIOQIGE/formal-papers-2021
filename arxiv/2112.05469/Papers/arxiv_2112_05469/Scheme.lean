module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haradhan Ghosh, Sanjit Bhowmick, Pramod Kumar Maurya, Satya Bagchi, "Linear complementary dual
code-based Multi-secret sharing scheme", arXiv:2112.05469 (v1), https://arxiv.org/abs/2112.05469.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_05469.LocalRingCodes

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# LCD Code-Based Multi-Secret Sharing Scheme over Local Rings

This module formalizes Section 3 of Haradhan Ghosh, Sanjit Bhowmick, Pramod Kumar Maurya, and
Satya Bagchi, *"Linear complementary dual code-based Multi-secret sharing scheme"*
(`arXiv:2112.05469v1`, `main.tex`).

## Main declarations

* `Papers.arxiv_2112_05469.scheme_params_bounds`: bounds `k < n`, `n - k ≤ k`, and `1 ≤ n - k` for
  scheme parameters satisfying `2 ≤ n`, `r ≤ n / 2 - 1`, and `(n + 1) / 2 ≤ k ≤ (n + 1) / 2 + r`.
* `Papers.arxiv_2112_05469.Share`, `Papers.arxiv_2112_05469.Share.codeword_mk`,
  `Papers.arxiv_2112_05469.Share.codeEval_mk`, `Papers.arxiv_2112_05469.Share.dualEval_mk`:
  participant share triples `(c_i, x_i, y_i)`.
* `Papers.arxiv_2112_05469.truncatePrefix`, `Papers.arxiv_2112_05469.truncatePrefix_def`,
  `Papers.arxiv_2112_05469.truncatePrefix_apply`,
  `Papers.arxiv_2112_05469.truncateMatrixColumns`,
  `Papers.arxiv_2112_05469.truncateMatrixColumns_def`,
  `Papers.arxiv_2112_05469.truncateMatrixColumns_apply`,
  `Papers.arxiv_2112_05469.truncateMatrixColumns_row`: prefix truncation of vectors and square
  matrices.
* `Papers.arxiv_2112_05469.stackVec`, `Papers.arxiv_2112_05469.stackVec_def`,
  `Papers.arxiv_2112_05469.stackVec_apply`,
  `Papers.arxiv_2112_05469.stackMatrices_mulVec_eq_stackVec`: vertical concatenation of vectors
  and block matrix-vector multiplication compatibility.
* `Papers.arxiv_2112_05469.distributeShare`, `Papers.arxiv_2112_05469.distributeShare_def`,
  `Papers.arxiv_2112_05469.distributeShare_codeword`,
  `Papers.arxiv_2112_05469.distributeShare_codeEval`,
  `Papers.arxiv_2112_05469.distributeShare_dualEval`: dealer's secret-distribution map.
* `Papers.arxiv_2112_05469.recoverLeftMatrix`: unique recovery and invertibility of
  `L = Matrix.of l` from `k` shares with linearly independent codewords.
* `Papers.arxiv_2112_05469.exists_nonsingular_submatrix_of_truncateMatrixColumns`: extraction
  of an `(n - k) × (n - k)` submatrix of `truncateMatrixColumns hkn L` with unit determinant.
* `Papers.arxiv_2112_05469.recoveryMatrix`, `Papers.arxiv_2112_05469.recoveryMatrix_def`,
  `Papers.arxiv_2112_05469.recoveryMatrix_apply`,
  `Papers.arxiv_2112_05469.recoveryMatrix_mulVec`, `Papers.arxiv_2112_05469.recoveryRHS`,
  `Papers.arxiv_2112_05469.recoveryRHS_def`, `Papers.arxiv_2112_05469.recoveryRHS_apply`,
  `Papers.arxiv_2112_05469.recoveryMatrix_isUnit`: linear system matrix and right-hand side for
  secret recovery, and invertibility of the recovery matrix.
* `Papers.arxiv_2112_05469.secret_recover_of_minor`,
  `Papers.arxiv_2112_05469.secret_recover_correct`: correctness and uniqueness of secret recovery
  from `k` linearly independent participant shares.
* `Papers.arxiv_2112_05469.remark_even_r_zero`: simplified recovery for even length `n = 2 * m`
  and `r = 0` (`k = m`), where no row selection is needed.
* `Papers.arxiv_2112_05469.schemeAuthorizedSets`,
  `Papers.arxiv_2112_05469.schemeAuthorizedSets_def`,
  `Papers.arxiv_2112_05469.mem_schemeAuthorizedSets_iff`,
  `Papers.arxiv_2112_05469.schemeAuthorizedSets_isAccessStructure`: verification that the
  authorized coalitions (containing `k` shares with linearly independent codewords) form an access
  structure when `1 ≤ k`.
* `Papers.arxiv_2112_05469.counterexample_delete_last_two_mul_r`,
  `Papers.arxiv_2112_05469.counterexample_first_rows_dependent`: counterexamples documenting the
  two Section 3.1.2 statement discrepancies in `arXiv:2112.05469v1`.

## Source correspondence

* `main.tex` (`arXiv:2112.05469v1`):
  * Section 3.1, parameter range: `scheme_params_bounds`.
  * Section 3.1.1, secret distribution: `Share`, `truncatePrefix`, `distributeShare`.
  * Section 3.1.2, secret recovery: `truncateMatrixColumns`, `stackVec`, `recoverLeftMatrix`,
    `exists_nonsingular_submatrix_of_truncateMatrixColumns`, `recoveryMatrix`, `recoveryRHS`,
    `recoveryMatrix_isUnit`, `secret_recover_of_minor`, `secret_recover_correct`,
    `schemeAuthorizedSets`, `schemeAuthorizedSets_isAccessStructure`.
  * Section 3.1.2, Remark 3.1: `remark_even_r_zero`.

## Formalization Notes

* In `arXiv:2112.05469v1`, Section 3.1.2 describes forming `L'` of order `k × (n - k)` by
  "deleting last `2r` entries from each `l''_i`". That formula holds when `n` is even, whereas for
  odd `n` one has `k - 2r = n - k + 1 ≠ n - k` (`counterexample_delete_last_two_mul_r`); taking the
  first `n - k` entries (`truncatePrefix` / `truncateMatrixColumns`) matches Section 3.1.1.
* In `arXiv:2112.05469v1`, Section 3.1.2 also writes `c''_i = l'''_i H` where `l'''_i` are the
  `i`th row of `L'` for `i = 1, ..., n - k`, and takes `B' = (x_1, ..., x_k, y_1, ..., y_{n-k})ᵀ`.
  Even when `L` is invertible and `L'` has full column rank `n - k`, the first `n - k` rows of
  `L'` need not be nonsingular (`counterexample_first_rows_dependent`); one must select an
  `(n - k)`-row nonsingular minor `σ : Fin (n - k) ↪ Fin k`
  (`exists_nonsingular_submatrix_of_truncateMatrixColumns`, `secret_recover_correct`).
-/

@[expose] public section

namespace Papers.arxiv_2112_05469

open scoped Matrix

/-! ### 1. Scheme parameters, shares, and truncation/stacking helpers -/

section Prelims

/-- Under the scheme parameter inequalities `2 ≤ n`, `r ≤ n / 2 - 1`, and
`(n + 1) / 2 ≤ k ≤ (n + 1) / 2 + r`, we have `k < n`, `n - k ≤ k`, and `1 ≤ n - k`. -/
theorem scheme_params_bounds {n k r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2 - 1)
    (hk1 : (n + 1) / 2 ≤ k) (hk2 : k ≤ (n + 1) / 2 + r) :
    k < n ∧ n - k ≤ k ∧ 1 ≤ n - k := by
  omega

/-- A participant share in the LCD multi-secret sharing scheme over `R` of code length `n`,
consisting of a public codeword `c_i`, the codeword secret evaluation `x_i = c_i ⬝ᵥ s`, and the
dual-codeword secret evaluation `y_i = c'_i ⬝ᵥ s`. -/
@[ext]
structure Share (R : Type*) (n : ℕ) where
  /-- Public codeword assigned to the participant. -/
  codeword : Fin n → R
  /-- Dot product of the public codeword with the secret vector. -/
  codeEval : R
  /-- Dot product of the auxiliary dual codeword with the secret vector. -/
  dualEval : R

@[simp]
theorem Share.codeword_mk {R : Type*} {n : ℕ} (c : Fin n → R) (x y : R) :
    (Share.mk c x y).codeword = c := by
  rfl

@[simp]
theorem Share.codeEval_mk {R : Type*} {n : ℕ} (c : Fin n → R) (x y : R) :
    (Share.mk c x y).codeEval = x := by
  rfl

@[simp]
theorem Share.dualEval_mk {R : Type*} {n : ℕ} (c : Fin n → R) (x y : R) :
    (Share.mk c x y).dualEval = y := by
  rfl

/-- Restriction of a length-`k` vector to its first `m ≤ k` coordinates. -/
def truncatePrefix {R : Type*} {k m : ℕ} (hm : m ≤ k) (l : Fin k → R) : Fin m → R :=
  fun i ↦ l (Fin.castLE hm i)

/-- Definitional characterization of `truncatePrefix`. -/
theorem truncatePrefix_def {R : Type*} {k m : ℕ} (hm : m ≤ k) (l : Fin k → R) :
    truncatePrefix hm l = fun i ↦ l (Fin.castLE hm i) := by
  rfl

@[simp]
theorem truncatePrefix_apply {R : Type*} {k m : ℕ} (hm : m ≤ k) (l : Fin k → R) (i : Fin m) :
    truncatePrefix hm l i = l (Fin.castLE hm i) := by
  rfl

/-- Restriction of a `k × k` matrix to its first `m ≤ k` columns. -/
def truncateMatrixColumns {R : Type*} {k m : ℕ} (hm : m ≤ k)
    (L : Matrix (Fin k) (Fin k) R) : Matrix (Fin k) (Fin m) R :=
  L.submatrix id (Fin.castLE hm)

/-- Definitional characterization of `truncateMatrixColumns`. -/
theorem truncateMatrixColumns_def {R : Type*} {k m : ℕ} (hm : m ≤ k)
    (L : Matrix (Fin k) (Fin k) R) :
    truncateMatrixColumns hm L = L.submatrix id (Fin.castLE hm) := by
  rfl

@[simp]
theorem truncateMatrixColumns_apply {R : Type*} {k m : ℕ} (hm : m ≤ k)
    (L : Matrix (Fin k) (Fin k) R) (i : Fin k) (j : Fin m) :
    truncateMatrixColumns hm L i j = L i (Fin.castLE hm j) := by
  rfl

/-- Each row of `truncateMatrixColumns hm L` is the prefix truncation of the corresponding row
of `L`. -/
theorem truncateMatrixColumns_row {R : Type*} {k m : ℕ} (hm : m ≤ k)
    (L : Matrix (Fin k) (Fin k) R) (i : Fin k) :
    (truncateMatrixColumns hm L).row i = truncatePrefix hm (L.row i) := by
  rfl

/-- Vertical concatenation of a length-`k` vector above a length-`m` vector along `k + m = p`. -/
def stackVec {R : Type*} {k m p : ℕ} (hkm : k + m = p) (x : Fin k → R) (y : Fin m → R) :
    Fin p → R :=
  Sum.elim x y ∘ ((finCongr hkm.symm).trans finSumFinEquiv.symm)

/-- Definitional characterization of `stackVec`. -/
theorem stackVec_def {R : Type*} {k m p : ℕ} (hkm : k + m = p)
    (x : Fin k → R) (y : Fin m → R) :
    stackVec hkm x y = Sum.elim x y ∘ ((finCongr hkm.symm).trans finSumFinEquiv.symm) := by
  rfl

@[simp]
theorem stackVec_apply {R : Type*} {k m p : ℕ} (hkm : k + m = p)
    (x : Fin k → R) (y : Fin m → R) (i : Fin p) :
    stackVec hkm x y i =
      if hi : (i : ℕ) < k then x ⟨i, hi⟩ else y ⟨i - k, by omega⟩ := by
  rw [stackVec_def, Function.comp_apply, Equiv.trans_apply]
  set i' : Fin (k + m) := finCongr hkm.symm i
  have hi'_val : (i' : ℕ) = (i : ℕ) := rfl
  have hi_lt : (i : ℕ) < k + m := hkm ▸ i.isLt
  by_cases hi : (i : ℕ) < k
  · have hi_eq : i' = Fin.castAdd m ⟨i, hi⟩ := Fin.ext hi'_val
    rw [hi_eq, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, dite_eq_left hi]
  · have hi_eq : i' = Fin.natAdd k ⟨i - k, by omega⟩ := by
      rw [Fin.ext_iff, hi'_val]
      dsimp [Fin.natAdd]
      omega
    rw [hi_eq, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, dite_eq_right hi]

/-- Multiplying a vertically stacked matrix on the right by a vector yields the stacked vector of
the block matrix-vector products. -/
theorem stackMatrices_mulVec_eq_stackVec {R : Type*} [Semiring R] {k m p n : ℕ}
    (hkm : k + m = p) (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin m) (Fin n) R)
    (s : Fin n → R) :
    stackMatrices hkm G H *ᵥ s = stackVec hkm (G *ᵥ s) (H *ᵥ s) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, stackMatrices_apply, stackVec_apply]
  split_ifs with hi <;> rfl

end Prelims

/-! ### 2. Secret distribution and left-factor recovery -/

section DistributionAndLeftRecovery

/-- Dealer's share generation for secret `s : Fin n → R` and choice vector `l : Fin k → R`,
given generator matrix `G`, parity-check matrix `H`, and `n - k ≤ k`. -/
def distributeShare {R : Type*} [CommRing R] {n k : ℕ} (hkn : n - k ≤ k)
    (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin (n - k)) (Fin n) R)
    (s : Fin n → R) (l : Fin k → R) : Share R n where
  codeword := l ᵥ* G
  codeEval := (l ᵥ* G) ⬝ᵥ s
  dualEval := (truncatePrefix hkn l ᵥ* H) ⬝ᵥ s

/-- Definitional characterization of `distributeShare`. -/
theorem distributeShare_def {R : Type*} [CommRing R] {n k : ℕ} (hkn : n - k ≤ k)
    (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin (n - k)) (Fin n) R)
    (s : Fin n → R) (l : Fin k → R) :
    distributeShare hkn G H s l =
      { codeword := l ᵥ* G
        codeEval := (l ᵥ* G) ⬝ᵥ s
        dualEval := (truncatePrefix hkn l ᵥ* H) ⬝ᵥ s } := by
  rfl

@[simp]
theorem distributeShare_codeword {R : Type*} [CommRing R] {n k : ℕ} (hkn : n - k ≤ k)
    (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin (n - k)) (Fin n) R)
    (s : Fin n → R) (l : Fin k → R) :
    (distributeShare hkn G H s l).codeword = l ᵥ* G := by
  rfl

@[simp]
theorem distributeShare_codeEval {R : Type*} [CommRing R] {n k : ℕ} (hkn : n - k ≤ k)
    (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin (n - k)) (Fin n) R)
    (s : Fin n → R) (l : Fin k → R) :
    (distributeShare hkn G H s l).codeEval = (l ᵥ* G) ⬝ᵥ s := by
  rfl

@[simp]
theorem distributeShare_dualEval {R : Type*} [CommRing R] {n k : ℕ} (hkn : n - k ≤ k)
    (G : Matrix (Fin k) (Fin n) R) (H : Matrix (Fin (n - k)) (Fin n) R)
    (s : Fin n → R) (l : Fin k → R) :
    (distributeShare hkn G H s l).dualEval = (truncatePrefix hkn l ᵥ* H) ⬝ᵥ s := by
  rfl

private lemma isFullRowRank_and_mul_transpose_eq_zero_of_isLCD {R : Type*} [CommRing R]
    [IsLocalRing R] [Finite R] {k n : ℕ} (hk : k ≤ n) {C : TauCeti.LinearCode R (Fin n)}
    (hLCD : C.IsLCD) {G : Matrix (Fin k) (Fin n) R} {H : Matrix (Fin (n - k)) (Fin n) R}
    (hG : IsGenMatrix C G) (hH : IsParCheckMatrix C H) :
    IsFullRowRank G ∧ IsFullRowRank H ∧ G * Hᵀ = 0 := by
  have hU : IsUnit (stackMatrices (Nat.add_sub_cancel' hk) G H) :=
    (isLCD_iff_isUnit_stackMatrices hk hG hH).mp hLCD
  have hGH : G * Hᵀ = 0 := by
    rw [← rowCode_le_checkCode_iff, (isGenMatrix_def C G).mp hG, (isParCheckMatrix_def C H).mp hH]
  have hres := isGenMatrix_and_isLCD_of_mul_transpose_eq_zero_of_isUnit_stack hk hGH hU
  exact ⟨hres.2.2.2.1, hres.2.2.2.2, hGH⟩

/-- Given `k` shares produced from `l : Fin k → Fin k → R` whose codewords are linearly
independent over `R`, `Matrix.of l` is the unique `k × k` matrix `L` satisfying
`L * G = Matrix.of (fun i ↦ (P i).codeword)`, and `Matrix.of l` is a unit. -/
theorem recoverLeftMatrix {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] {n k : ℕ}
    (hk : k ≤ n) (hkn : n - k ≤ k) {C : TauCeti.LinearCode R (Fin n)} (hLCD : C.IsLCD)
    {G : Matrix (Fin k) (Fin n) R} {H : Matrix (Fin (n - k)) (Fin n) R}
    (hG : IsGenMatrix C G) (hH : IsParCheckMatrix C H) (s : Fin n → R) (l : Fin k → Fin k → R)
    (hInd : LinearIndependent R (fun i ↦ (distributeShare hkn G H s (l i)).codeword)) :
    let P : Fin k → Share R n := fun i ↦ distributeShare hkn G H s (l i)
    (∀ L : Matrix (Fin k) (Fin k) R,
      L * G = Matrix.of (fun i ↦ (P i).codeword) ↔ L = Matrix.of l) ∧
      IsUnit (Matrix.of l) := by
  intro P
  have hG_rank : IsFullRowRank G :=
    (isFullRowRank_and_mul_transpose_eq_zero_of_isLCD hk hLCD hG hH).1
  let A₁ : Matrix (Fin k) (Fin n) R := Matrix.of (fun i ↦ (P i).codeword)
  have hmul : Matrix.of l * G = A₁ := by
    ext i j
    simp [A₁, P, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hA₁_mem : ∀ i, A₁.row i ∈ C := by
    intro i
    rw [← (isGenMatrix_def C G).mp hG]
    refine mem_rowCode_iff.mpr ⟨l i, ?_⟩
    ext j
    simp [A₁, P]
  have hA₁_rank : IsFullRowRank A₁ := by
    rw [isFullRowRank_iff_linearIndependent_row]
    exact hInd
  obtain ⟨L₀, _, hL₀_uniq⟩ := hG.existsUnique_leftFactor hG_rank hA₁_mem
  have hL₀_is_l : L₀ = Matrix.of l := (hL₀_uniq (Matrix.of l) hmul).symm
  refine ⟨fun L ↦ ⟨fun hL ↦ (hL₀_uniq L hL).trans hL₀_is_l, fun hL ↦ hL ▸ hmul⟩,
    isUnit_of_mul_eq_isFullRowRank hmul hA₁_rank⟩

end DistributionAndLeftRecovery

/-! ### 3. Nonsingular minor extraction and secret recovery -/

section Recovery

/-- Any invertible `k × k` matrix `L` over a commutative local ring has a `(n - k) × (n - k)`
row submatrix of its column truncation `truncateMatrixColumns hkn L` with unit determinant. -/
theorem exists_nonsingular_submatrix_of_truncateMatrixColumns {R : Type*} [CommRing R]
    [IsLocalRing R] {n k : ℕ} (hkn : n - k ≤ k) {L : Matrix (Fin k) (Fin k) R}
    (hL : IsUnit L) :
    ∃ σ : Fin (n - k) ↪ Fin k, IsUnit ((truncateMatrixColumns hkn L).submatrix σ id).det := by
  let φ := IsLocalRing.residue R
  let Lbar := L.map φ
  have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hLbar_det : Lbar.det ≠ 0 := by
    have hres : φ L.det = Lbar.det := by
      rw [RingHom.map_det]
      rfl
    rw [← hres, IsLocalRing.residue_ne_zero_iff_isUnit]
    exact hL_det
  have hLbar_unit : IsUnit Lbar :=
    (Matrix.isUnit_iff_isUnit_det Lbar).mpr (isUnit_iff_ne_zero.mpr hLbar_det)
  have hLbar_inj : Function.Injective Lbar.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hLbar_unit
  have hcol_inj : Function.Injective (Lbar.submatrix id (Fin.castLE hkn)).mulVec := by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro x hx
    let x' : Fin k → IsLocalRing.ResidueField R :=
      fun j ↦ if hj : (j : ℕ) < n - k then x ⟨j, hj⟩ else 0
    have hx' : Lbar *ᵥ x' = 0 := by
      ext i
      let m := k - (n - k)
      have hm : (n - k) + m = k := Nat.add_sub_cancel' hkn
      let e : Fin (n - k) ⊕ Fin m ≃ Fin k := finSumFinEquiv.trans (finCongr hm)
      have he_inl : ∀ j : Fin (n - k), e (Sum.inl j) = Fin.castLE hkn j := fun j ↦ by
        ext
        simp [e]
      have he_inr : ∀ j : Fin m, x' (e (Sum.inr j)) = 0 := fun j ↦ by
        have hnot : ¬ (e (Sum.inr j) : ℕ) < n - k := by
          simp [e]
        simp [x', hnot]
      calc
        (Lbar *ᵥ x') i = ∑ j : Fin k, Lbar i j * x' j := rfl
        _ = ∑ u : Fin (n - k) ⊕ Fin m, Lbar i (e u) * x' (e u) :=
            (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
        _ = (∑ j : Fin (n - k), Lbar i (e (Sum.inl j)) * x' (e (Sum.inl j))) +
              (∑ j : Fin m, Lbar i (e (Sum.inr j)) * x' (e (Sum.inr j))) :=
            Fintype.sum_sum_type _
        _ = (∑ j : Fin (n - k), (Lbar.submatrix id (Fin.castLE hkn)) i j * x j) + 0 := by
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [he_inl j]
              simp [x', j.isLt]
            · refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [he_inr j, mul_zero]
        _ = ((Lbar.submatrix id (Fin.castLE hkn)) *ᵥ x) i := add_zero _
        _ = (0 : Fin k → IsLocalRing.ResidueField R) i := congrFun hx i
    have hx'0 : x' = 0 := hLbar_inj (hx'.trans (Matrix.mulVec_zero Lbar).symm)
    ext j
    have hj := congrFun hx'0 (Fin.castLE hkn j)
    simpa [x', j.isLt] using hj
  have hrank : (Lbar.submatrix id (Fin.castLE hkn)).rank = Fintype.card (Fin (n - k)) :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mpr hcol_inj
  obtain ⟨σ, hσ⟩ := Matrix.exists_row_submatrix_isUnit_det_of_col_rank_eq hrank
  refine ⟨σ, ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  have hmap : ((truncateMatrixColumns hkn L).submatrix σ id).map φ =
      Lbar.submatrix σ (Fin.castLE hkn) := by
    ext i j
    simp [Lbar, truncateMatrixColumns_apply]
  have hdet : φ ((truncateMatrixColumns hkn L).submatrix σ id).det =
      (Lbar.submatrix σ (Fin.castLE hkn)).det := by
    rw [← hmap]
    exact RingHom.map_det φ ((truncateMatrixColumns hkn L).submatrix σ id)
  rw [hdet]
  exact hσ.ne_zero

/-- The stacked `p × n` system matrix `A` formed from the participant codeword rows `A₁` and the
selected auxiliary dual rows `L_sub * H`. -/
def recoveryMatrix {R : Type*} [Semiring R] {k m p n : ℕ} (hkm : k + m = p)
    (A₁ : Matrix (Fin k) (Fin n) R) (L_sub : Matrix (Fin m) (Fin m) R)
    (H : Matrix (Fin m) (Fin n) R) : Matrix (Fin p) (Fin n) R :=
  stackMatrices hkm A₁ (L_sub * H)

/-- Definitional characterization of `recoveryMatrix`. -/
theorem recoveryMatrix_def {R : Type*} [Semiring R] {k m p n : ℕ} (hkm : k + m = p)
    (A₁ : Matrix (Fin k) (Fin n) R) (L_sub : Matrix (Fin m) (Fin m) R)
    (H : Matrix (Fin m) (Fin n) R) :
    recoveryMatrix hkm A₁ L_sub H = stackMatrices hkm A₁ (L_sub * H) := by
  rfl

@[simp]
theorem recoveryMatrix_apply {R : Type*} [Semiring R] {k m p n : ℕ} (hkm : k + m = p)
    (A₁ : Matrix (Fin k) (Fin n) R) (L_sub : Matrix (Fin m) (Fin m) R)
    (H : Matrix (Fin m) (Fin n) R) (i : Fin p) (j : Fin n) :
    recoveryMatrix hkm A₁ L_sub H i j =
      if hi : (i : ℕ) < k then A₁ ⟨i, hi⟩ j else (L_sub * H) ⟨i - k, by omega⟩ j := by
  rw [recoveryMatrix_def, stackMatrices_apply]

@[simp]
theorem recoveryMatrix_mulVec {R : Type*} [Semiring R] {k m p n : ℕ} (hkm : k + m = p)
    (A₁ : Matrix (Fin k) (Fin n) R) (L_sub : Matrix (Fin m) (Fin m) R)
    (H : Matrix (Fin m) (Fin n) R) (s : Fin n → R) :
    recoveryMatrix hkm A₁ L_sub H *ᵥ s = stackVec hkm (A₁ *ᵥ s) ((L_sub * H) *ᵥ s) := by
  rw [recoveryMatrix_def, stackMatrices_mulVec_eq_stackVec]

/-- The stacked right-hand side vector `B'` pairing `x` (`codeEval`) with the selected `y_sub`
(`dualEval`). -/
def recoveryRHS {R : Type*} {k m p : ℕ} (hkm : k + m = p)
    (x : Fin k → R) (y_sub : Fin m → R) : Fin p → R :=
  stackVec hkm x y_sub

/-- Definitional characterization of `recoveryRHS`. -/
theorem recoveryRHS_def {R : Type*} {k m p : ℕ} (hkm : k + m = p)
    (x : Fin k → R) (y_sub : Fin m → R) :
    recoveryRHS hkm x y_sub = stackVec hkm x y_sub := by
  rfl

@[simp]
theorem recoveryRHS_apply {R : Type*} {k m p : ℕ} (hkm : k + m = p)
    (x : Fin k → R) (y_sub : Fin m → R) (i : Fin p) :
    recoveryRHS hkm x y_sub i =
      if hi : (i : ℕ) < k then x ⟨i, hi⟩ else y_sub ⟨i - k, by omega⟩ := by
  rw [recoveryRHS_def, stackVec_apply]

/-- When `C` is LCD with generator matrix `G` and parity-check matrix `H`, and `L` and `L_sub`
are units, the `n × n` recovery matrix `recoveryMatrix ... (L * G) L_sub H` is a unit. -/
theorem recoveryMatrix_isUnit {R : Type*} [CommRing R] [Finite R] {k n : ℕ}
    (hk : k ≤ n) {C : TauCeti.LinearCode R (Fin n)} (hLCD : C.IsLCD)
    {G : Matrix (Fin k) (Fin n) R} {H : Matrix (Fin (n - k)) (Fin n) R}
    (hG : IsGenMatrix C G) (hH : IsParCheckMatrix C H)
    {L : Matrix (Fin k) (Fin k) R} (hL : IsUnit L)
    {L_sub : Matrix (Fin (n - k)) (Fin (n - k)) R} (hL_sub : IsUnit L_sub) :
    IsUnit (recoveryMatrix (Nat.add_sub_cancel' hk) (L * G) L_sub H) := by
  have hstackU : IsUnit (stackMatrices (Nat.add_sub_cancel' hk) G H) :=
    (isLCD_iff_isUnit_stackMatrices hk hG hH).mp hLCD
  rw [← Matrix.mulVec_surjective_iff_isUnit, ← Finite.injective_iff_surjective,
    ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  intro x hx
  rw [Matrix.mulVecLin_apply, recoveryMatrix_mulVec] at hx
  have hLGx : (L * G) *ᵥ x = 0 := by
    ext i
    have hi := congrFun hx (Fin.castLE hk i)
    simp only [stackVec_apply, Fin.val_castLE, i.isLt, ↓reduceDIte, Pi.zero_apply] at hi
    exact hi
  have hLHx : (L_sub * H) *ᵥ x = 0 := by
    ext j
    let idx : Fin n := ⟨k + j, by omega⟩
    have hj := congrFun hx idx
    have hnot : ¬ (idx : ℕ) < k := by
      dsimp [idx]
      omega
    have hsub : idx.val - k = j.val := by
      dsimp [idx]
      omega
    simp only [stackVec_apply, hnot, ↓reduceDIte, Pi.zero_apply] at hj
    rwa [show (⟨(idx : ℕ) - k, _⟩ : Fin (n - k)) = j from Fin.ext hsub] at hj
  have hGx : G *ᵥ x = 0 := by
    obtain ⟨u, hu⟩ := hL
    calc
      G *ᵥ x = (1 : Matrix (Fin k) (Fin k) R) *ᵥ (G *ᵥ x) := (Matrix.one_mulVec _).symm
      _ = (↑u⁻¹ * (u : Matrix (Fin k) (Fin k) R)) *ᵥ (G *ᵥ x) := by rw [Units.inv_mul]
      _ = ↑u⁻¹ *ᵥ (L *ᵥ (G *ᵥ x)) := by rw [hu]; exact (Matrix.mulVec_mulVec _ _ _).symm
      _ = ↑u⁻¹ *ᵥ ((L * G) *ᵥ x) := by rw [Matrix.mulVec_mulVec x L G]
      _ = 0 := by rw [hLGx, Matrix.mulVec_zero]
  have hHx : H *ᵥ x = 0 := by
    obtain ⟨u, hu⟩ := hL_sub
    calc
      H *ᵥ x = (1 : Matrix (Fin (n - k)) (Fin (n - k)) R) *ᵥ (H *ᵥ x) :=
          (Matrix.one_mulVec _).symm
      _ = (↑u⁻¹ * (u : Matrix (Fin (n - k)) (Fin (n - k)) R)) *ᵥ (H *ᵥ x) := by
          rw [Units.inv_mul]
      _ = ↑u⁻¹ *ᵥ (L_sub *ᵥ (H *ᵥ x)) := by rw [hu]; exact (Matrix.mulVec_mulVec _ _ _).symm
      _ = ↑u⁻¹ *ᵥ ((L_sub * H) *ᵥ x) := by rw [Matrix.mulVec_mulVec x L_sub H]
      _ = 0 := by rw [hLHx, Matrix.mulVec_zero]
  have hstack_zero : stackMatrices (Nat.add_sub_cancel' hk) G H *ᵥ x = 0 :=
    (stackMatrices_mulVec_eq_zero_iff (Nat.add_sub_cancel' hk) G H x).mpr ⟨hGx, hHx⟩
  obtain ⟨u, hu⟩ := hstackU
  calc
    x = (1 : Matrix (Fin n) (Fin n) R) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (↑u⁻¹ * (u : Matrix (Fin n) (Fin n) R)) *ᵥ x := by rw [Units.inv_mul]
    _ = ↑u⁻¹ *ᵥ (stackMatrices (Nat.add_sub_cancel' hk) G H *ᵥ x) := by
        rw [hu, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hstack_zero, Matrix.mulVec_zero]

/-- Given a row selection `σ : Fin (n - k) ↪ Fin k` whose `(n - k) × (n - k)` minor in
`truncateMatrixColumns hkn (Matrix.of l)` has unit determinant, the resulting recovery system
has an invertible, full-row-rank matrix `A` whose unique solution is the secret `s`. -/
theorem secret_recover_of_minor {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] {n k : ℕ}
    (hk : k ≤ n) (hkn : n - k ≤ k) {C : TauCeti.LinearCode R (Fin n)} (hLCD : C.IsLCD)
    {G : Matrix (Fin k) (Fin n) R} {H : Matrix (Fin (n - k)) (Fin n) R}
    (hG : IsGenMatrix C G) (hH : IsParCheckMatrix C H) (s : Fin n → R) (l : Fin k → Fin k → R)
    (hInd : LinearIndependent R (fun i ↦ (distributeShare hkn G H s (l i)).codeword))
    (σ : Fin (n - k) ↪ Fin k)
    (hσ : IsUnit ((truncateMatrixColumns hkn (Matrix.of l)).submatrix σ id).det) :
    let P : Fin k → Share R n := fun i ↦ distributeShare hkn G H s (l i)
    let L_sub := (truncateMatrixColumns hkn (Matrix.of l)).submatrix σ id
    let A := recoveryMatrix (Nat.add_sub_cancel' hk) (Matrix.of fun i ↦ (P i).codeword) L_sub H
    let B' := recoveryRHS (Nat.add_sub_cancel' hk) (fun i ↦ (P i).codeEval)
      (fun j ↦ (P (σ j)).dualEval)
    IsUnit A ∧ IsFullRowRank A ∧ ∀ s' : Fin n → R, A *ᵥ s' = B' ↔ s' = s := by
  intro P L_sub A B'
  have hrec := recoverLeftMatrix hk hkn hLCD hG hH s l hInd
  have hmul : Matrix.of l * G = Matrix.of (fun i ↦ (P i).codeword) := (hrec.1 (Matrix.of l)).mpr rfl
  have hL : IsUnit (Matrix.of l) := hrec.2
  have hL_sub : IsUnit L_sub := (Matrix.isUnit_iff_isUnit_det L_sub).mpr hσ
  have hA_unit : IsUnit A := by
    dsimp only [A]
    rw [← hmul]
    exact recoveryMatrix_isUnit hk hLCD hG hH hL hL_sub
  have hA_rank : IsFullRowRank A := by
    rw [isFullRowRank_iff_exists_mul_eq_one]
    obtain ⟨u, hu⟩ := hA_unit
    exact ⟨↑u⁻¹, by rw [← hu, Units.mul_inv]⟩
  have hAs : A *ᵥ s = B' := by
    dsimp only [A, B']
    have h1 : (Matrix.of fun i ↦ (P i).codeword) *ᵥ s = fun i ↦ (P i).codeEval := by
      ext i
      simp [P, Matrix.mulVec, dotProduct]
    have h2 : (L_sub * H) *ᵥ s = fun j ↦ (P (σ j)).dualEval := by
      ext j
      have hrow : (L_sub * H).row j = truncatePrefix hkn (l (σ j)) ᵥ* H := by
        ext c
        simp [L_sub, Matrix.mul_apply, Matrix.vecMul, dotProduct, truncateMatrixColumns_apply]
      have hj : ((L_sub * H) *ᵥ s) j = (L_sub * H).row j ⬝ᵥ s := rfl
      rw [hj, hrow]
      rfl
    rw [recoveryMatrix_mulVec, recoveryRHS_def, h1, h2]
  refine ⟨hA_unit, hA_rank, fun s' ↦ ⟨fun hs' ↦ ?_, fun hs' ↦ hs' ▸ hAs⟩⟩
  obtain ⟨u, hu⟩ := hA_unit
  calc
    s' = (1 : Matrix (Fin n) (Fin n) R) *ᵥ s' := (Matrix.one_mulVec s').symm
    _ = (↑u⁻¹ * (u : Matrix (Fin n) (Fin n) R)) *ᵥ s' := by rw [Units.inv_mul]
    _ = ↑u⁻¹ *ᵥ (A *ᵥ s') := by rw [hu, Matrix.mulVec_mulVec]
    _ = ↑u⁻¹ *ᵥ (A *ᵥ s) := by rw [hs', hAs]
    _ = (↑u⁻¹ * (u : Matrix (Fin n) (Fin n) R)) *ᵥ s := by rw [hu, Matrix.mulVec_mulVec]
    _ = s := by rw [Units.inv_mul, Matrix.one_mulVec]

/-- Main secret-recovery theorem: under the scheme parameter hypotheses, `k` shares with
linearly independent codewords uniquely determine the invertible left factor `L = Matrix.of l`,
and admit an `(n - k)`-row minor `σ` whose recovery system is invertible and uniquely recovers the
secret `s`. -/
theorem secret_recover_correct {R : Type*} [CommRing R] [IsLocalRing R] [Finite R]
    {n k r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n / 2 - 1) (hk1 : (n + 1) / 2 ≤ k)
    (hk2 : k ≤ (n + 1) / 2 + r) {C : TauCeti.LinearCode R (Fin n)} (hLCD : C.IsLCD)
    {G : Matrix (Fin k) (Fin n) R} {H : Matrix (Fin (n - k)) (Fin n) R}
    (hG : IsGenMatrix C G) (hH : IsParCheckMatrix C H) (s : Fin n → R) (l : Fin k → Fin k → R)
    (hInd : LinearIndependent R
      (fun i ↦ (distributeShare (scheme_params_bounds hn hr hk1 hk2).2.1 G H s (l i)).codeword)) :
    let hbounds := scheme_params_bounds hn hr hk1 hk2
    let hk : k ≤ n := hbounds.1.le
    let hkn : n - k ≤ k := hbounds.2.1
    let P : Fin k → Share R n := fun i ↦ distributeShare hkn G H s (l i)
    ((∀ L : Matrix (Fin k) (Fin k) R,
        L * G = Matrix.of (fun i ↦ (P i).codeword) ↔ L = Matrix.of l) ∧
      IsUnit (Matrix.of l)) ∧
    ∃ σ : Fin (n - k) ↪ Fin k,
      let L_sub := (truncateMatrixColumns hkn (Matrix.of l)).submatrix σ id
      let A := recoveryMatrix (Nat.add_sub_cancel' hk) (Matrix.of fun i ↦ (P i).codeword) L_sub H
      let B' := recoveryRHS (Nat.add_sub_cancel' hk) (fun i ↦ (P i).codeEval)
        (fun j ↦ (P (σ j)).dualEval)
      IsUnit L_sub.det ∧ IsUnit A ∧ IsFullRowRank A ∧ ∀ s' : Fin n → R, A *ᵥ s' = B' ↔ s' = s := by
  intro hbounds hk hkn P
  have hrec := recoverLeftMatrix hk hkn hLCD hG hH s l hInd
  refine ⟨hrec, ?_⟩
  obtain ⟨σ, hσ⟩ := exists_nonsingular_submatrix_of_truncateMatrixColumns hkn hrec.2
  obtain ⟨hA_unit, hA_rank, hsol⟩ := secret_recover_of_minor hk hkn hLCD hG hH s l hInd σ hσ
  exact ⟨σ, hσ, hA_unit, hA_rank, hsol⟩

/-- In the balanced case `n = 2 * m` (`1 ≤ m`) with `r = 0` (`k = m`), the canonical identification
`σ₀` of `Fin (2 * m - m)` with `Fin m` directly produces a unit minor and unique secret
recovery without row selection. -/
theorem remark_even_r_zero {R : Type*} [CommRing R] [IsLocalRing R] [Finite R] {m : ℕ}
    (hm : 1 ≤ m) {C : TauCeti.LinearCode R (Fin (2 * m))} (hLCD : C.IsLCD)
    {G : Matrix (Fin m) (Fin (2 * m)) R} {H : Matrix (Fin (2 * m - m)) (Fin (2 * m)) R}
    (hG : IsGenMatrix C G) (hH : IsParCheckMatrix C H) (s : Fin (2 * m) → R)
    (l : Fin m → Fin m → R)
    (hInd : LinearIndependent R
      (fun i ↦ (distributeShare (by omega : 2 * m - m ≤ m) G H s (l i)).codeword)) :
    let hkn : 2 * m - m ≤ m := by omega
    let hk : m ≤ 2 * m := by omega
    let P : Fin m → Share R (2 * m) := fun i ↦ distributeShare hkn G H s (l i)
    let σ₀ : Fin (2 * m - m) ↪ Fin m := (finCongr (show 2 * m - m = m by omega)).toEmbedding
    let L_sub := (truncateMatrixColumns hkn (Matrix.of l)).submatrix σ₀ id
    let A := recoveryMatrix (Nat.add_sub_cancel' hk) (Matrix.of fun i ↦ (P i).codeword) L_sub H
    let B' := recoveryRHS (Nat.add_sub_cancel' hk) (fun i ↦ (P i).codeEval)
      (fun j ↦ (P (σ₀ j)).dualEval)
    IsUnit L_sub ∧ IsUnit A ∧ IsFullRowRank A ∧ ∀ s' : Fin (2 * m) → R, A *ᵥ s' = B' ↔ s' = s := by
  intro hkn hk P σ₀ L_sub A B'
  have hrec := recoverLeftMatrix hk hkn hLCD hG hH s l hInd
  have hL_sub_eq : L_sub = (Matrix.of l).submatrix
      (finCongr (show 2 * m - m = m by omega)) (finCongr (show 2 * m - m = m by omega)) := by
    ext i j
    simp only [L_sub, σ₀, Matrix.submatrix_apply, truncateMatrixColumns_apply, id_eq,
      Equiv.coe_toEmbedding, Matrix.of_apply, finCongr_apply]
    congr 2
  have hL_sub_unit : IsUnit L_sub := by
    rw [hL_sub_eq]
    exact (Matrix.isUnit_submatrix_equiv _ _).mpr hrec.2
  have hL_sub_det : IsUnit L_sub.det := (Matrix.isUnit_iff_isUnit_det L_sub).mp hL_sub_unit
  obtain ⟨hA_unit, hA_rank, hsol⟩ :=
    secret_recover_of_minor hk hkn hLCD hG hH s l hInd σ₀ hL_sub_det
  exact ⟨hL_sub_unit, hA_unit, hA_rank, hsol⟩

end Recovery

/-! ### 4. Authorized sets and access structure -/

section AccessStructure

/-- The collection of authorized participant subsets in the LCD multi-secret sharing scheme:
subsets `S` containing `k` participants whose assigned codewords are linearly independent over `R`.
-/
def schemeAuthorizedSets {R P : Type*} [Semiring R] {n : ℕ} (k : ℕ)
    (codewordOf : P → Fin n → R) : Set (Set P) :=
  { S : Set P | ∃ p : Fin k → P, (∀ i, p i ∈ S) ∧ LinearIndependent R (fun i ↦ codewordOf (p i)) }

/-- Definitional characterization of `schemeAuthorizedSets`. -/
theorem schemeAuthorizedSets_def {R P : Type*} [Semiring R] {n : ℕ} (k : ℕ)
    (codewordOf : P → Fin n → R) :
    schemeAuthorizedSets k codewordOf =
      { S : Set P |
        ∃ p : Fin k → P, (∀ i, p i ∈ S) ∧ LinearIndependent R (fun i ↦ codewordOf (p i)) } := by
  rfl

@[simp]
theorem mem_schemeAuthorizedSets_iff {R P : Type*} [Semiring R] {n : ℕ} (k : ℕ)
    (codewordOf : P → Fin n → R) (S : Set P) :
    S ∈ schemeAuthorizedSets k codewordOf ↔
      ∃ p : Fin k → P, (∀ i, p i ∈ S) ∧ LinearIndependent R (fun i ↦ codewordOf (p i)) :=
  Iff.rfl

/-- For `1 ≤ k`, the authorized coalitions of the scheme form an access structure. -/
theorem schemeAuthorizedSets_isAccessStructure {R P : Type*} [Semiring R] {n : ℕ} {k : ℕ}
    (hk : 1 ≤ k) (codewordOf : P → Fin n → R) :
    IsAccessStructure (schemeAuthorizedSets k codewordOf) := by
  rw [isAccessStructure_def]
  refine ⟨?_, ?_⟩
  · rw [isMonotoneCollection_def]
    intro B C hB hBC
    obtain ⟨p, hp, hli⟩ := (mem_schemeAuthorizedSets_iff k codewordOf B).mp hB
    exact (mem_schemeAuthorizedSets_iff k codewordOf C).mpr ⟨p, fun i ↦ hBC (hp i), hli⟩
  · intro B hB
    obtain ⟨p, hp, _⟩ := (mem_schemeAuthorizedSets_iff k codewordOf B).mp hB
    exact ⟨p ⟨0, hk⟩, hp ⟨0, hk⟩⟩

end AccessStructure

/-! ### 5. Section 3.1.2 errata counterexamples -/

section Errata

/-- Counterexample showing that deleting the last `2 * r` entries does not leave `n - k` entries
when `n` is odd: for `n = 5`, `r = 0`, `k = 3`, all scheme parameter bounds hold, yet
`k - 2 * r = 3 ≠ 2 = n - k`. -/
theorem counterexample_delete_last_two_mul_r :
    let n := 5
    let r := 0
    let k := 3
    2 ≤ n ∧ r ≤ n / 2 - 1 ∧ (n + 1) / 2 ≤ k ∧ k ≤ (n + 1) / 2 + r ∧ k - 2 * r ≠ n - k := by
  decide

/-- Counterexample showing that the first `n - k` rows of the column-truncated matrix `L'` need
not form an invertible minor even when `L` is invertible and `L'` has full column rank `n - k`:
for `n = 4`, `k = 3`, `L = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]` over `ZMod 2`, `L` is a unit and
`(truncateMatrixColumns (by decide : 1 ≤ 3) L)ᵀ` has full row rank `1`, yet the first-row
submatrix vanishes and is not a unit. -/
theorem counterexample_first_rows_dependent :
    let L : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
      Matrix.of ![![(0 : ZMod 2), 0, 1], ![1, 0, 0], ![0, 1, 0]]
    let L' := truncateMatrixColumns (by decide : 1 ≤ 3) L
    IsUnit L ∧ IsFullRowRank L'ᵀ ∧
      L'.submatrix (Fin.castLE (by decide : 1 ≤ 3)) id = 0 ∧
      ¬ IsUnit (L'.submatrix (Fin.castLE (by decide : 1 ≤ 3)) id) := by
  intro L L'
  have hL_det : L.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [L]
  have hL_unit : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr (by rw [hL_det]; exact isUnit_one)
  have hL'_rank : IsFullRowRank L'ᵀ := by
    rw [isFullRowRank_iff_exists_mul_eq_one]
    refine ⟨Matrix.of ![![(0 : ZMod 2)], ![1], ![0]], ?_⟩
    ext i j
    fin_cases i
    fin_cases j
    simp [L', L, Matrix.mul_apply, Fin.sum_univ_three]
  have hsub0 : L'.submatrix (Fin.castLE (by decide : 1 ≤ 3)) id = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [L', L]
  have hnot_unit : ¬ IsUnit (L'.submatrix (Fin.castLE (by decide : 1 ≤ 3)) id) := by
    rw [hsub0, Matrix.isUnit_iff_isUnit_det, Matrix.det_zero]
    exact not_isUnit_zero
  exact ⟨hL_unit, hL'_rank, hsub0, hnot_unit⟩

end Errata

end Papers.arxiv_2112_05469
