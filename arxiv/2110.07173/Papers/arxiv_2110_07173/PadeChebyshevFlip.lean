module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, S. Baskar, "Adaptive
   Pad\'e-Chebyshev Type Approximation of Piecewise Smooth Functions", arXiv:2110.07173,
   https://arxiv.org/abs/2110.07173. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07173.PadeChebyshev

import Mathlib.Algebra.Polynomial.Reverse

/-!
# Anti-Symmetric Toeplitz Flip Relations and Higher-to-Lower Degree PCT Reflection

Formalization under standard Lean axioms of Section 3.2 of Akansha and Baskar, *"Adaptive
Padé-Chebyshev Type Approximation of Piecewise Smooth Functions"* (`arXiv:2110.07173`,
`arXiv:2110.07173v1`), together with the diagonal degree-reflection specialization cited in
Section 5.3 and `2n` anti-periodicity rank collapse of `pctAMatrix`:

1. **Quadrature aliasing anti-symmetry (`lem:2`)**: `chebQuadCoeff_odd_mul_self_eq_zero`,
   `chebQuadCoeff_odd_mul_add_eq`, and `pctAMatrix_det_eq_zero_of_two_mul_lt`.
2. **Flip matrix and Toeplitz reflection (`prop:1`)**: `flipMatrix`, `pctTMatrix_flip_identity`,
   `pct_ker_flip_iff`, and `pctDenVec_add_last_eq`.
3. **Normalized denominator reflection**: `pctDenVec_sub_eq_inv_last_smul_flip`,
   `pctDenPoly_sub_eq_inv_last_smul`, `coeff_pctDenPoly_sub_eq`, and the diagonal specialization
   `pctDenVec_diag_eq_inv_last_smul_flip` relating `[m / m]` and `[(2n - m - 1) / m]`.

## Main declarations

* `Papers.arxiv_2110_07173.chebQuadCoeff_odd_mul_self_eq_zero`,
  `Papers.arxiv_2110_07173.chebQuadCoeff_odd_mul_add_eq`,
  `Papers.arxiv_2110_07173.pctAMatrix_det_eq_zero_of_two_mul_lt`
* `Papers.arxiv_2110_07173.flipMatrix`, `Papers.arxiv_2110_07173.pctTMatrix_flip_identity`,
  `Papers.arxiv_2110_07173.pct_ker_flip_iff`, `Papers.arxiv_2110_07173.pctDenVec_add_last_eq`
* `Papers.arxiv_2110_07173.pctDenVec_sub_eq_inv_last_smul_flip`,
  `Papers.arxiv_2110_07173.pctDenPoly_sub_eq_inv_last_smul`,
  `Papers.arxiv_2110_07173.coeff_pctDenPoly_sub_eq`,
  `Papers.arxiv_2110_07173.pctDenVec_diag_eq_inv_last_smul_flip`

## Source correspondence

`lpca_paper.tex`:
* `lem:2` (`eq:result1`): `chebQuadCoeff_odd_mul_self_eq_zero`, `chebQuadCoeff_odd_mul_add_eq`.
* `prop:1` (`eq:Denrelationgen`, `eq:prop1`): `flipMatrix`, `pctTMatrix_flip_identity`,
  `pct_ker_flip_iff`, `pctDenVec_sub_eq_inv_last_smul_flip`, `pctDenPoly_sub_eq_inv_last_smul`,
  `coeff_pctDenPoly_sub_eq`.
* `degree.adaptation.subs` (line 854): `pctDenVec_diag_eq_inv_last_smul_flip`.

## Formalization Notes

* `prop:1` (`eq:Denrelationgen`): under `q_0 = 1` normalization, flipping `q^{n+j}` gives
  `(R_{n_q+1} q^{n+j})_0 = q_{n_q}^{n+j}`, so `q^{n-j-1} = (q_{n_q}^{n+j})⁻¹ • R_{n_q+1} q^{n+j}`
  under nonvanishing of `det A_{n-j-1}^{(n_q)}` and `det A_{n+j}^{(n_q)}`.
-/

public section

open scoped Matrix Polynomial PowerSeries

namespace Papers.arxiv_2110_07173

/-- Quadrature aliasing zero at odd multiples `k * n` of the quadrature order. -/
theorem chebQuadCoeff_odd_mul_self_eq_zero (a b : ℝ) (f : ℝ → ℝ) {k n : ℕ}
    (hk : Odd k) (hn : 1 ≤ n) :
    Polynomial.Chebyshev.chebyshevQuadCoeff
      (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n (k * n) = 0 :=
  Polynomial.Chebyshev.chebyshevQuadCoeff_odd_mul_self _ hk hn

/-- Quadrature aliasing anti-symmetry around odd multiples `k * n`. -/
theorem chebQuadCoeff_odd_mul_add_eq (a b : ℝ) (f : ℝ → ℝ) {k n : ℕ}
    (hk : Odd k) (hn : 1 ≤ n) (j : ℕ) :
    Polynomial.Chebyshev.chebyshevQuadCoeff
        (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n (k * n + j) =
      -Polynomial.Chebyshev.chebyshevQuadCoeff
        (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n ((k * n : ℤ) - (j : ℤ)).natAbs :=
  Polynomial.Chebyshev.chebyshevQuadCoeff_odd_mul_add _ hk hn j

/-- By `2n` anti-periodicity of discrete Gauss–Chebyshev quadrature coefficients
(`c_{m + 2n, n} = -c_{m, n}`), row `2n` of `pctAMatrix a b f n n_p n_q` is the negation of row `0`,
so its determinant vanishes whenever `1 ≤ n`, `2 * n < n_q`, and `n_q ≤ n_p`. -/
theorem pctAMatrix_det_eq_zero_of_two_mul_lt (a b : ℝ) (f : ℝ → ℝ) {n n_p n_q : ℕ}
    (hn : 1 ≤ n) (hnq : 2 * n < n_q) (hnp : n_q ≤ n_p) :
    (pctAMatrix a b f n n_p n_q).det = 0 := by
  let A := pctAMatrix a b f n n_p n_q
  let i₀ : Fin n_q := ⟨0, by omega⟩
  let i₁ : Fin n_q := ⟨2 * n, hnq⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hrow : ∀ j : Fin n_q, A i₁ j = -A i₀ j := fun j ↦ by
    have hj : j.1 < n_q := j.isLt
    dsimp only [A]
    rw [pctAMatrix_apply, pctAMatrix_apply]
    have h0 : (n_p : ℤ) + (i₀.1 : ℤ) - (j.1 : ℤ) = ((n_p - j.1 : ℕ) : ℤ) := by
      dsimp [i₀]; omega
    have h1 : (n_p : ℤ) + (i₁.1 : ℤ) - (j.1 : ℤ) = ((n_p - j.1 + 2 * n : ℕ) : ℤ) := by
      dsimp [i₁]; omega
    rw [h0, h1, PowerSeries.seqCoeff_ofNat, PowerSeries.seqCoeff_ofNat,
      pctSeq_of_pos _ _ _ _ (by omega), pctSeq_of_pos _ _ _ _ (by omega)]
    exact Polynomial.Chebyshev.chebyshevQuadCoeff_add_two_mul
      (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) hn (n_p - j.1)
  let B := A.updateRow i₁ 0
  let c : Fin n_q → ℝ := fun i ↦ if i = i₁ then -1 else 0
  have hdet : A.det = B.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c i₀ (ite_eq_right hne) fun i j ↦ by
      by_cases hi : i = i₁
      · subst hi
        simp only [B, c, Matrix.updateRow_self, Pi.zero_apply, zero_add, ↓reduceIte,
          Matrix.updateRow_ne hne, hrow j, neg_one_mul]
      · simp only [B, c, Matrix.updateRow_ne hi, ite_eq_right hi, zero_mul, add_zero]
  exact hdet.trans (Matrix.det_eq_zero_of_row_eq_zero i₁ fun j ↦ by simp [B])

/-- The `m × m` anti-diagonal reversal ("flip") matrix with `1` on the anti-diagonal
`i + j + 1 = m` and `0` elsewhere. -/
@[expose] def flipMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = m then 1 else 0

/-- Definitional formula for `flipMatrix`. -/
theorem flipMatrix_def (m : ℕ) :
    flipMatrix m = Matrix.of fun i j ↦ if i.1 + j.1 + 1 = m then 1 else 0 := rfl

@[simp, grind =] theorem flipMatrix_apply (m : ℕ) (i j : Fin m) :
    flipMatrix m i j = if i.1 + j.1 + 1 = m then 1 else 0 := rfl

private lemma val_add_val_add_one_eq_iff_eq_rev {m : ℕ} (i j : Fin m) :
    i.1 + j.1 + 1 = m ↔ j = Fin.rev i := by
  constructor
  · intro h; ext; simp only [Fin.val_rev]; omega
  · intro h; subst h; simp only [Fin.val_rev]; omega

/-- Multiplying a vector on the left by `flipMatrix m` reverses its entries via `Fin.rev`. -/
theorem flipMatrix_mulVec (m : ℕ) (v : Fin m → ℝ) (i : Fin m) :
    (flipMatrix m *ᵥ v) i = v (Fin.rev i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.rev i)]
  · rw [flipMatrix_apply,
      ite_eq_left ((val_add_val_add_one_eq_iff_eq_rev i (Fin.rev i)).mpr rfl), one_mul]
  · intro j _ hj
    rw [flipMatrix_apply, ite_eq_right ((val_add_val_add_one_eq_iff_eq_rev i j).not.mpr hj),
      zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Multiplying a matrix on the left and right by `flipMatrix` reverses both rows and columns. -/
theorem flipMatrix_mul_mul_flipMatrix {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ)
    (i : Fin m) (k : Fin p) :
    (flipMatrix m * M * flipMatrix p) i k = M (Fin.rev i) (Fin.rev k) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev k)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
    · rw [flipMatrix_apply,
        ite_eq_left ((val_add_val_add_one_eq_iff_eq_rev i (Fin.rev i)).mpr rfl),
        flipMatrix_apply,
        ite_eq_left ((val_add_val_add_one_eq_iff_eq_rev (Fin.rev k) k).mpr (Fin.rev_rev k).symm),
        one_mul, mul_one]
    · intro r _ hr
      rw [flipMatrix_apply, ite_eq_right ((val_add_val_add_one_eq_iff_eq_rev i r).not.mpr hr),
        zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro l _ hl
    have hneg : ¬ l.1 + k.1 + 1 = p := by
      rw [val_add_val_add_one_eq_iff_eq_rev]; intro h; exact hl (by simp [h])
    rw [flipMatrix_apply, ite_eq_right hneg, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

@[simp] theorem flipMatrix_mul_flipMatrix (m : ℕ) : flipMatrix m * flipMatrix m = 1 := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · rw [flipMatrix_apply,
      ite_eq_left ((val_add_val_add_one_eq_iff_eq_rev i (Fin.rev i)).mpr rfl),
      one_mul, flipMatrix_apply, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      have hrev := (val_add_val_add_one_eq_iff_eq_rev (Fin.rev i) k).mp h1
      rw [Fin.rev_rev] at hrev; exact h2 hrev.symm
    · exfalso; subst h2
      exact h1 ((val_add_val_add_one_eq_iff_eq_rev (Fin.rev i) i).mpr (Fin.rev_rev i).symm)
    · rfl
  · intro j _ hj
    rw [flipMatrix_apply, ite_eq_right ((val_add_val_add_one_eq_iff_eq_rev i j).not.mpr hj),
      zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Anti-symmetric Toeplitz flip relation relating `T_{n + j}^{(n_q)}` and
`T_{n - j - 1}^{(n_q)}`. -/
theorem pctTMatrix_flip_identity (a b : ℝ) (f : ℝ → ℝ) {n n_q j : ℕ}
    (hnq : n_q + 1 < n) (hj : j ≤ n - n_q - 1) :
    pctTMatrix a b f n (n + j) n_q =
      -(flipMatrix n_q * pctTMatrix a b f n (n - j - 1) n_q * flipMatrix (n_q + 1)) := by
  have hn : 1 ≤ n := by omega
  ext i k
  rw [Matrix.neg_apply, flipMatrix_mul_mul_flipMatrix, pctTMatrix_apply, pctTMatrix_apply]
  let idx₁ : ℤ := ((n + j : ℕ) + 1 : ℤ) + (i.1 : ℤ) - (k.1 : ℤ)
  let idx₂ : ℤ := ((n - j - 1 : ℕ) + 1 : ℤ) + ((Fin.rev i).1 : ℤ) - ((Fin.rev k).1 : ℤ)
  change PowerSeries.seqCoeff (pctSeq a b f n) idx₁ =
    -PowerSeries.seqCoeff (pctSeq a b f n) idx₂
  have hi_lt : i.1 < n_q := i.isLt
  have hk_lt : k.1 < n_q + 1 := k.isLt
  have hrev_i : (Fin.rev i).1 = n_q - 1 - i.1 := by simp [Fin.val_rev]; omega
  have hrev_k : (Fin.rev k).1 = n_q - k.1 := by simp [Fin.val_rev]
  have h1_pos : 1 ≤ idx₁ := by dsimp only [idx₁]; omega
  have h2_pos : 1 ≤ idx₂ := by dsimp only [idx₂]; rw [hrev_i, hrev_k]; omega
  have hsum_idx : idx₁ + idx₂ = 2 * (n : ℤ) := by
    dsimp only [idx₁, idx₂]; rw [hrev_i, hrev_k]; omega
  by_cases hcmp : (n : ℤ) ≤ idx₁
  · let m : ℕ := (idx₁ - (n : ℤ)).toNat
    have hm_le : m ≤ 1 * n := by omega
    have h1_eq : idx₁ = ((1 * n + m : ℕ) : ℤ) := by dsimp only [m]; omega
    have h2_eq : idx₂ = ((1 * n - m : ℕ) : ℤ) := by dsimp only [m]; omega
    rw [h1_eq, h2_eq, PowerSeries.seqCoeff_ofNat, PowerSeries.seqCoeff_ofNat,
      pctSeq_of_pos _ _ _ _ (by omega), pctSeq_of_pos _ _ _ _ (by omega)]
    exact Polynomial.Chebyshev.chebyshevQuadCoeff_odd_mul_add_of_le _ odd_one hn hm_le
  · let m : ℕ := (idx₂ - (n : ℤ)).toNat
    have hm_le : m ≤ 1 * n := by omega
    have h1_eq : idx₁ = ((1 * n - m : ℕ) : ℤ) := by dsimp only [m]; omega
    have h2_eq : idx₂ = ((1 * n + m : ℕ) : ℤ) := by dsimp only [m]; omega
    rw [h1_eq, h2_eq, PowerSeries.seqCoeff_ofNat, PowerSeries.seqCoeff_ofNat,
      pctSeq_of_pos _ _ _ _ (by omega), pctSeq_of_pos _ _ _ _ (by omega)]
    have hal := Polynomial.Chebyshev.chebyshevQuadCoeff_odd_mul_add_of_le
      (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) odd_one hn hm_le
    linarith

/-- Kernel equivalence between `T_{n + j}^{(n_q)}` and `T_{n - j - 1}^{(n_q)}` under
`flipMatrix (n_q + 1)`. -/
theorem pct_ker_flip_iff (a b : ℝ) (f : ℝ → ℝ) {n n_q j : ℕ}
    (hnq : n_q + 1 < n) (hj : j ≤ n - n_q - 1) (v : Fin (n_q + 1) → ℝ) :
    pctTMatrix a b f n (n + j) n_q *ᵥ v = 0 ↔
      pctTMatrix a b f n (n - j - 1) n_q *ᵥ (flipMatrix (n_q + 1) *ᵥ v) = 0 := by
  rw [pctTMatrix_flip_identity a b f hnq hj, Matrix.neg_mulVec, neg_eq_zero,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have h' := congrArg (flipMatrix n_q *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, flipMatrix_mul_flipMatrix, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h'
  · intro h; rw [h, Matrix.mulVec_zero]

private lemma pctAMatrix_succ_flip_identity (a b : ℝ) (f : ℝ → ℝ) {n n_q j : ℕ}
    (hnq : n_q + 1 < n) (hj : j ≤ n - n_q - 1) :
    pctAMatrix a b f n (n + j + 1) n_q =
      -(flipMatrix n_q * pctAMatrix a b f n (n - j - 1) n_q * flipMatrix n_q) := by
  ext i k
  rw [pctAMatrix_def, ← PowerSeries.padeTMatrix_submatrix_castSucc, ← pctTMatrix_def,
    Matrix.submatrix_apply, id_eq, pctTMatrix_flip_identity a b f hnq hj,
    Matrix.neg_apply, flipMatrix_mul_mul_flipMatrix, Matrix.neg_apply,
    flipMatrix_mul_mul_flipMatrix]
  have hrev_cs : Fin.rev (Fin.castSucc k) = Fin.succ (Fin.rev k) := by
    ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
  rw [hrev_cs, pctAMatrix_def, ← PowerSeries.padeTMatrix_submatrix_succ, ← pctTMatrix_def,
    Matrix.submatrix_apply, id_eq]

private lemma det_pctAMatrix_add_succ (a b : ℝ) (f : ℝ → ℝ) {n n_q j : ℕ}
    (hnq : n_q + 1 < n) (hj : j ≤ n - n_q - 1) :
    (pctAMatrix a b f n (n + j + 1) n_q).det =
      (-1 : ℝ) ^ n_q * (pctAMatrix a b f n (n - j - 1) n_q).det := by
  rw [pctAMatrix_succ_flip_identity a b f hnq hj, Matrix.det_neg, Fintype.card_fin,
    Matrix.det_mul, Matrix.det_mul]
  have hdet_sq : (flipMatrix n_q).det * (flipMatrix n_q).det = 1 := by
    rw [← Matrix.det_mul, flipMatrix_mul_flipMatrix, Matrix.det_one]
  calc (-1 : ℝ) ^ n_q *
        ((flipMatrix n_q).det * (pctAMatrix a b f n (n - j - 1) n_q).det *
          (flipMatrix n_q).det)
      = (-1 : ℝ) ^ n_q * (((flipMatrix n_q).det * (flipMatrix n_q).det) *
          (pctAMatrix a b f n (n - j - 1) n_q).det) := by ring
    _ = (-1 : ℝ) ^ n_q * (pctAMatrix a b f n (n - j - 1) n_q).det := by rw [hdet_sq, one_mul]

/-- Exact formula for the top coefficient `q_{n_q}^{n+j}` of `pctDenVec a b f n (n + j) n_q`. -/
theorem pctDenVec_add_last_eq (a b : ℝ) (f : ℝ → ℝ) {n n_q j : ℕ}
    (hnq : n_q + 1 < n) (hj : j ≤ n - n_q - 1) :
    pctDenVec a b f n (n + j) n_q (Fin.last n_q) =
      (pctAMatrix a b f n (n - j - 1) n_q).det / (pctAMatrix a b f n (n + j) n_q).det := by
  rw [pctDenVec_def, PowerSeries.padeDenVec_last, ← pctAMatrix_def, ← pctAMatrix_def,
    det_pctAMatrix_add_succ a b f hnq hj]
  have hsq : (-1 : ℝ) ^ n_q * (-1 : ℝ) ^ n_q = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [← mul_assoc, hsq, one_mul]

/-- Repaired higher-to-lower degree PCT denominator vector relation: under nondegeneracy of both
square Toeplitz submatrices, `q^{n - j - 1} = (q_{n_q}^{n + j})⁻¹ • R_{n_q + 1} q^{n + j}`. -/
theorem pctDenVec_sub_eq_inv_last_smul_flip {a b : ℝ} {f : ℝ → ℝ} {n n_q j : ℕ}
    (hnq : n_q + 1 < n) (hj : j ≤ n - n_q - 1)
    (hA_sub : (pctAMatrix a b f n (n - j - 1) n_q).det ≠ 0)
    (hA_add : (pctAMatrix a b f n (n + j) n_q).det ≠ 0) :
    pctDenVec a b f n (n - j - 1) n_q =
      (pctDenVec a b f n (n + j) n_q (Fin.last n_q))⁻¹ •
        (flipMatrix (n_q + 1) *ᵥ pctDenVec a b f n (n + j) n_q) := by
  let q_add := pctDenVec a b f n (n + j) n_q
  let q_sub := pctDenVec a b f n (n - j - 1) n_q
  have hlast_ne : q_add (Fin.last n_q) ≠ 0 := by
    dsimp only [q_add]; rw [pctDenVec_add_last_eq a b f hnq hj]; exact div_ne_zero hA_sub hA_add
  let w : Fin (n_q + 1) → ℝ := (q_add (Fin.last n_q))⁻¹ • (flipMatrix (n_q + 1) *ᵥ q_add)
  have hw_ker : pctTMatrix a b f n (n - j - 1) n_q *ᵥ w = 0 := by
    have hker_add : pctTMatrix a b f n (n + j) n_q *ᵥ q_add = 0 := by
      dsimp only [q_add]; rw [pctTMatrix_def, pctDenVec_def]
      exact PowerSeries.padeTMatrix_mulVec_padeDenVec _ _ _
    have hker_flip := (pct_ker_flip_iff a b f hnq hj q_add).mp hker_add
    dsimp only [w]; rw [Matrix.mulVec_smul, hker_flip, smul_zero]
  have hsub_ker : pctTMatrix a b f n (n - j - 1) n_q *ᵥ q_sub = 0 := by
    dsimp only [q_sub]; rw [pctTMatrix_def, pctDenVec_def]
    exact PowerSeries.padeTMatrix_mulVec_padeDenVec _ _ _
  have hw0 : w 0 = 1 := by
    dsimp only [w]
    rw [Pi.smul_apply, flipMatrix_mulVec, Fin.rev_zero, smul_eq_mul, inv_mul_cancel₀ hlast_ne]
  have hsub0 : q_sub 0 = 1 := by
    dsimp only [q_sub]; rw [pctDenVec_def]; exact PowerSeries.padeDenVec_zero hA_sub
  let d : Fin (n_q + 1) → ℝ := q_sub - w
  have hd0 : d 0 = 0 := by simp [d, hsub0, hw0]
  have hd_ker : pctTMatrix a b f n (n - j - 1) n_q *ᵥ d = 0 := by
    dsimp only [d]; rw [Matrix.mulVec_sub, hsub_ker, hw_ker, sub_zero]
  have hdA : pctAMatrix a b f n (n - j - 1) n_q *ᵥ (fun k : Fin n_q ↦ d k.succ) = 0 := by
    ext i
    have hi := congrFun hd_ker i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hd0, mul_zero, zero_add] at hi
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hi
    rw [pctAMatrix_def, ← PowerSeries.padeTMatrix_submatrix_succ, ← pctTMatrix_def,
      Matrix.submatrix_apply, id_eq]
  have htail := Matrix.eq_zero_of_mulVec_eq_zero hA_sub hdA
  ext k
  refine Fin.cases ?_ (fun k' ↦ sub_eq_zero.mp (congrFun htail k')) k
  dsimp only [q_sub, w] at hsub0 hw0
  rw [hsub0, hw0]

/-- Repaired higher-to-lower degree PCT denominator polynomial identity: under nondegeneracy of
both square Toeplitz submatrices, `Q_{n_q}^{n - j - 1}` is the normalized reciprocal polynomial of
`Q_{n_q}^{n + j}`. -/
theorem pctDenPoly_sub_eq_inv_last_smul {a b : ℝ} {f : ℝ → ℝ} {n n_q j : ℕ}
    (hnq : n_q + 1 < n) (hj : j ≤ n - n_q - 1)
    (hA_sub : (pctAMatrix a b f n (n - j - 1) n_q).det ≠ 0)
    (hA_add : (pctAMatrix a b f n (n + j) n_q).det ≠ 0) :
    pctDenPoly a b f n (n - j - 1) n_q =
      ((pctDenPoly a b f n (n + j) n_q).coeff n_q)⁻¹ •
        (pctDenPoly a b f n (n + j) n_q).reverse := by
  let Q_add := pctDenPoly a b f n (n + j) n_q
  let Q_sub := pctDenPoly a b f n (n - j - 1) n_q
  have hA_add1 : (pctAMatrix a b f n (n + j + 1) n_q).det ≠ 0 := by
    rw [det_pctAMatrix_add_succ a b f hnq hj]
    exact mul_ne_zero (pow_ne_zero n_q (neg_ne_zero.mpr one_ne_zero)) hA_sub
  have hdeg_add : Q_add.natDegree = n_q := natDegree_pctDenPoly hA_add hA_add1
  have hlast_eq : Q_add.coeff n_q = pctDenVec a b f n (n + j) n_q (Fin.last n_q) := by
    dsimp only [Q_add]; rw [coeff_pctDenPoly, dite_eq_left (Nat.lt_succ_self n_q)]; rfl
  have hvec := pctDenVec_sub_eq_inv_last_smul_flip hnq hj hA_sub hA_add
  ext k
  rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_reverse, hdeg_add, smul_eq_mul]
  by_cases hk : k < n_q + 1
  · rw [Polynomial.revAt_le (by omega)]
    change (pctDenPoly a b f n (n - j - 1) n_q).coeff k =
      (Q_add.coeff n_q)⁻¹ * Q_add.coeff (n_q - k)
    rw [coeff_pctDenPoly, dite_eq_left hk]
    have hvk := congrFun hvec ⟨k, hk⟩
    rw [Pi.smul_apply, flipMatrix_mulVec, smul_eq_mul] at hvk
    rw [hvk, ← hlast_eq]
    congr 1
    dsimp only [Q_add]
    rw [coeff_pctDenPoly, dite_eq_left (by omega : n_q - k < n_q + 1)]
    congr 1; ext; simp [Fin.val_rev]
  · have hdeg_sub : Q_sub.natDegree ≤ n_q := natDegree_pctDenPoly_le a b f n (n - j - 1) n_q
    have hgt : n_q < k := by omega
    have hgt_add : (pctDenPoly a b f n (n + j) n_q).natDegree < k := by
      dsimp only [Q_add] at hdeg_add; rw [hdeg_add]; exact hgt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_sub hgt),
      Polynomial.revAt_eq_self_of_lt hgt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt_add, mul_zero]

/-- Coefficient-wise form of `pctDenPoly_sub_eq_inv_last_smul` for `k ≤ n_q`. -/
theorem coeff_pctDenPoly_sub_eq {a b : ℝ} {f : ℝ → ℝ} {n n_q j k : ℕ}
    (hnq : n_q + 1 < n) (hj : j ≤ n - n_q - 1) (hk : k ≤ n_q)
    (hA_sub : (pctAMatrix a b f n (n - j - 1) n_q).det ≠ 0)
    (hA_add : (pctAMatrix a b f n (n + j) n_q).det ≠ 0) :
    (pctDenPoly a b f n (n - j - 1) n_q).coeff k =
      ((pctDenPoly a b f n (n + j) n_q).coeff n_q)⁻¹ *
        (pctDenPoly a b f n (n + j) n_q).coeff (n_q - k) := by
  have hA_add1 : (pctAMatrix a b f n (n + j + 1) n_q).det ≠ 0 := by
    rw [det_pctAMatrix_add_succ a b f hnq hj]
    exact mul_ne_zero (pow_ne_zero n_q (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))) hA_sub
  have hpoly := congrArg (fun P : ℝ[X] ↦ P.coeff k)
    (pctDenPoly_sub_eq_inv_last_smul hnq hj hA_sub hA_add)
  simpa [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_reverse,
    natDegree_pctDenPoly hA_add hA_add1, Polynomial.revAt_le hk] using hpoly

/-- Diagonal specialization (`j = n - m - 1`) cited in Section 5.3 (`degree.adaptation.subs`,
line 854): for `m + 1 < n` under Toeplitz nondegeneracy, the denominator vector of the `[m / m]`
PCT approximant equals the normalized flipped denominator vector of the `[(2n - m - 1) / m]` PCT
approximant. -/
theorem pctDenVec_diag_eq_inv_last_smul_flip {a b : ℝ} {f : ℝ → ℝ} {n m : ℕ}
    (hm : m + 1 < n)
    (hA_diag : (pctAMatrix a b f n m m).det ≠ 0)
    (hA_high : (pctAMatrix a b f n (2 * n - m - 1) m).det ≠ 0) :
    pctDenVec a b f n m m =
      (pctDenVec a b f n (2 * n - m - 1) m (Fin.last m))⁻¹ •
        (flipMatrix (m + 1) *ᵥ pctDenVec a b f n (2 * n - m - 1) m) := by
  have hsub : n - (n - m - 1) - 1 = m := by omega
  have hadd : n + (n - m - 1) = 2 * n - m - 1 := by omega
  have h := pctDenVec_sub_eq_inv_last_smul_flip (a := a) (b := b) (f := f)
    (n := n) (n_q := m) (j := n - m - 1) hm le_rfl
    (by rwa [hsub]) (by rwa [hadd])
  simpa only [hsub, hadd] using h

end Papers.arxiv_2110_07173
