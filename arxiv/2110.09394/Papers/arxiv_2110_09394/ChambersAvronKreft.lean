module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09394.HofstadterMatrix

import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Tridiagonal Determinants and the Chambers--Avron--Kreft Formula

Formalization of the cyclic tridiagonal secular determinant formula (``), the
boundary-vanishing sharpness witness for umklapp terms, the modular-transformed secular
determinant (``), the Chambers--Avron--Kreft determinant identity (``,
``, ``), and the coprimality sharpness witness from Ouvry--Polychronakos,
*Signed area enumeration for lattice walks* (`arXiv:2110.09394v3`,
`OuvryPolychronakos.tex:295-304, 504-527`), proved under standard Lean axioms:

* **Open and cyclic tridiagonal determinants (``)**: identification of
  `openBandedSecularMatrix 2 f gfn q z` with `Matrix.tridiagonalMatrix` and its determinant with
  `kreftZ`, exact decomposition of `(periodicBandedSecularMatrix 2 f gfn q z).det` for `q ≥ 3`,
  vanishing of the umklapp term when `f q = 0 ∧ gfn q = 0`, and the `q = 3` boundary-vanishing
  sharpness witness for `OuvryPolychronakos.tex:527` when only `f q = 0`.
* **Hofstadter spectral function and ``**: `hofstadterSpectralFn p q k =
  4 * sin^2 (π k p / q)`, expansion `2 - Q^k - Q^{-k}`, complex factorization
  `(1 - Q^k)(1 - Q^{-k})`, and `det_periodicBandedSecularMatrix_cocobis` for all `q ≥ 1`.
* **Chambers--Avron--Kreft (``, ``)**: exact formula for `(1 - z • H_q(kx,
  ky)).det` for all `q ≥ 1` with `Nat.Coprime p.natAbs q`, proved via `q = 1, 2` explicit
  evaluations and, for `q ≥ 3`, `ky`-dependence extraction, DFT conjugation `(kx, ky) ↦ (ky,
  -kx)`, and eigenbasis conjugation at `(0, π / q)`, plus a non-coprime witness at `p = 0, q = 2`.
-/

public section

namespace Papers.arxiv_2110_09394

open Complex Matrix

/-! ### 1. Open and cyclic tridiagonal secular determinants (``) & umklapp sharpness -/

section CyclicTridiagonal

variable {R : Type*} [CommRing R]

private theorem openBandedSecularMatrix_eq_tridiagonalMatrix (f gfn : ℕ → R) (q : ℕ) (z : R) :
    openBandedSecularMatrix 2 f gfn q z =
      Matrix.tridiagonalMatrix (fun j ↦ -z * gfn (j + 1)) (fun _ ↦ 1) (fun i ↦ -z * f (i + 1))
        q := by
  ext i j
  rw [openBandedSecularMatrix_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    openBandedMatrixN_apply, Matrix.tridiagonalMatrix_apply, smul_eq_mul]
  simp only [Fin.ext_iff]
  split_ifs <;> try (exfalso; omega)
  all_goals ring

private theorem kreftZ_two_eq_zero_of_div_two_lt (s : ℕ → R) {m n : ℕ} (hn : m / 2 + 1 ≤ n) :
    kreftZ 2 s (m - 1) n = 0 := by
  cases n with
  | zero => omega
  | succ r =>
    cases m with
    | zero => simp [kreftZ_zero_site 2 s r]
    | succ k => exact kreftZ_eq_zero_of_lt s (by omega) (by omega)

/-- Determinant of the `q × q` open `2`-banded secular matrix in terms of `kreftZ`. -/
theorem det_openBandedSecularMatrix_eq_kreftZ (f gfn : ℕ → R) (q : ℕ) (z : R) :
    (openBandedSecularMatrix 2 f gfn q z).det =
      ∑ n ∈ Finset.range (q / 2 + 1),
        (-1 : R) ^ n * kreftZ 2 (fun k ↦ gfn k * f k) (q - 1) n * z ^ (2 * n) := by
  let s : ℕ → R := fun k ↦ gfn k * f k
  let K : ℕ → R := fun m ↦
    ∑ n ∈ Finset.range (m / 2 + 1), (-1 : R) ^ n * kreftZ 2 s (m - 1) n * z ^ (2 * n)
  change (openBandedSecularMatrix 2 f gfn q z).det = K q
  induction q using Nat.twoStepInduction with
  | zero =>
    rw [openBandedSecularMatrix_eq_tridiagonalMatrix, Matrix.det_tridiagonalMatrix_zero]
    simp [K]
  | one =>
    rw [openBandedSecularMatrix_eq_tridiagonalMatrix, Matrix.det_tridiagonalMatrix_one]
    simp [K]
  | more m ih0 ih1 =>
    rw [openBandedSecularMatrix_eq_tridiagonalMatrix, Matrix.det_tridiagonalMatrix_add_two]
    rw [← openBandedSecularMatrix_eq_tridiagonalMatrix,
      ← openBandedSecularMatrix_eq_tridiagonalMatrix, ih0, ih1]
    set M := m / 2 + 1
    have hM : (m + 2) / 2 = M := by omega
    have hM1 : (m + 1) / 2 + 1 ≤ M + 1 := by omega
    have hK1 : K (m + 1) =
        ∑ n ∈ Finset.range (M + 1), (-1 : R) ^ n * kreftZ 2 s m n * z ^ (2 * n) := by
      dsimp only [K]
      rw [Nat.add_sub_cancel]
      refine Finset.sum_subset (Finset.range_mono hM1) fun n _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot
      have hz := kreftZ_two_eq_zero_of_div_two_lt s (m := m + 1) hnot
      rw [Nat.add_sub_cancel] at hz
      rw [hz, mul_zero, zero_mul]
    have hK2 : K (m + 2) =
        1 + ∑ r ∈ Finset.range M,
          (-1 : R) ^ (r + 1) * kreftZ 2 s (m + 1) (r + 1) * z ^ (2 * (r + 1)) := by
      dsimp only [K]
      rw [hM, show m + 2 - 1 = m + 1 by omega, Finset.sum_range_succ']
      simp [add_comm]
    have hK1' : K (m + 1) =
        1 + ∑ r ∈ Finset.range M,
          (-1 : R) ^ (r + 1) * kreftZ 2 s m (r + 1) * z ^ (2 * (r + 1)) := by
      rw [hK1, Finset.sum_range_succ']
      simp [add_comm]
    rw [hK2, one_mul, hK1']
    have hrec : ∀ r ∈ Finset.range M,
        (-1 : R) ^ (r + 1) * kreftZ 2 s (m + 1) (r + 1) * z ^ (2 * (r + 1)) =
          (-1 : R) ^ (r + 1) * kreftZ 2 s m (r + 1) * z ^ (2 * (r + 1)) -
            (-z * gfn (m + 1)) * (-z * f (m + 1)) *
              ((-1 : R) ^ r * kreftZ 2 s (m - 1) r * z ^ (2 * r)) := by
      intro r _
      have hkz := kreftZ_succ_site 2 s m r
      rw [show m + 1 - 2 = m - 1 by omega] at hkz
      rw [hkz, mul_add, add_mul, show 2 * (r + 1) = 2 + 2 * r by omega, pow_succ, pow_add]
      dsimp only [s]
      ring
    rw [Finset.sum_congr rfl hrec, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hKm : K m =
        ∑ i ∈ Finset.range M, (-1 : R) ^ i * kreftZ 2 s (m - 1) i * z ^ (2 * i) := rfl
    rw [← hKm]
    ring

/-- When `1 ≤ q` and `gfn q * f q = 0`, the open secular determinant uses `kreftZ`
on `{1, ..., q}`. -/
theorem det_openBandedSecularMatrix_eq_kreftZ_of_vanish (f gfn : ℕ → R) {q : ℕ} (hq : 1 ≤ q)
    (hvan : gfn q * f q = 0) (z : R) :
    (openBandedSecularMatrix 2 f gfn q z).det =
      ∑ n ∈ Finset.range (q / 2 + 1),
        (-1 : R) ^ n * kreftZ 2 (fun k ↦ gfn k * f k) q n * z ^ (2 * n) := by
  rw [det_openBandedSecularMatrix_eq_kreftZ]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  cases n with
  | zero => simp
  | succ r =>
    have hqeq : q = (q - 1) + 1 := by omega
    conv_rhs => rw [hqeq]
    rw [kreftZ_succ_site, ← hqeq, hvan, zero_mul, add_zero]

end CyclicTridiagonal

section CyclicMatrixHelpers

private theorem matrix_updateRow_last_submatrix {R : Type*} {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (e : Fin (m + 2) → R) :
    (M.updateRow (Fin.last (m + 1)) e).submatrix
        (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove =
      M.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.updateRow_apply]

private theorem matrix_updateRow_zero_submatrix {R : Type*} {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (e : Fin (m + 2) → R) :
    (M.updateRow 0 e).submatrix Fin.succ (Fin.last (m + 1)).succAbove =
      M.submatrix (0 : Fin (m + 2)).succAbove (Fin.last (m + 1)).succAbove := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.updateRow_apply]

end CyclicMatrixHelpers

section CyclicTridiagonal

variable {R : Type*} [CommRing R]

private theorem det_cyclicTridiagonal_aux (a d c : ℕ → R) (α β : R) (m : ℕ) (_hm : 1 ≤ m) :
    (((Matrix.tridiagonalMatrix a d c (m + 2)).updateRow 0
          (Matrix.tridiagonalMatrix a d c (m + 2) 0 + α • Pi.single (Fin.last (m + 1)) 1)).updateRow
        (Fin.last (m + 1))
        (Matrix.tridiagonalMatrix a d c (m + 2) (Fin.last (m + 1)) + β • Pi.single 0 1)).det =
      (Matrix.tridiagonalMatrix a d c (m + 2)).det -
        α * β * (Matrix.tridiagonalMatrix (fun k ↦ a (k + 1)) (fun k ↦ d (k + 1))
          (fun k ↦ c (k + 1)) m).det +
        (-1 : R) ^ (m + 1) * (α * ∏ k : Fin (m + 1), a k + β * ∏ k : Fin (m + 1), c k) := by
  set T := Matrix.tridiagonalMatrix a d c (m + 2)
  set eLast : Fin (m + 2) → R := Pi.single (Fin.last (m + 1)) 1
  set eZero : Fin (m + 2) → R := Pi.single 0 1
  have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := Fin.ne_of_lt (Nat.zero_lt_succ m)
  have htri : T.IsTridiagonal := Matrix.isTridiagonal_tridiagonalMatrix a d c (m + 2)
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have hself1 :
      (T.updateRow 0 (T 0 + α • eLast)).updateRow (Fin.last (m + 1)) (T (Fin.last (m + 1))) =
        T.updateRow 0 (T 0 + α • eLast) := by
    ext i j
    by_cases hi : i = Fin.last (m + 1)
    · subst hi; simp [Matrix.updateRow_apply, hne.symm]
    · simp [Matrix.updateRow_apply, hi]
  rw [hself1, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have hupdate_comm :
      (T.updateRow 0 (T 0 + α • eLast)).updateRow (Fin.last (m + 1)) eZero =
        (T.updateRow (Fin.last (m + 1)) eZero).updateRow 0 (T 0 + α • eLast) := by
    ext i j
    by_cases hi0 : i = 0 <;> by_cases hil : i = Fin.last (m + 1)
    · exact (hne (hi0.symm.trans hil)).elim
    · simp [Matrix.updateRow_apply, hi0]
    · simp [Matrix.updateRow_apply, hil, hne.symm]
    · simp [Matrix.updateRow_apply, hi0, hil]
  rw [hupdate_comm, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have hself2 : (T.updateRow (Fin.last (m + 1)) eZero).updateRow 0 (T 0) =
      T.updateRow (Fin.last (m + 1)) eZero := by
    ext i j
    by_cases hi0 : i = 0
    · subst hi0; simp [Matrix.updateRow_apply, hne]
    · simp [Matrix.updateRow_apply, hi0]
  rw [hself2, Matrix.updateRow_eq_self]
  have hdet_0 : (T.updateRow 0 eLast).det = (-1 : R) ^ (m + 1) * ∏ k : Fin (m + 1), a k := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last (m + 1))]
    · simp only [Fin.val_last, mul_one, Matrix.updateRow_self, eLast, Pi.single_eq_same]
      rw [matrix_updateRow_zero_submatrix, htri.det_submatrix_zero_last]
      refine congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
      simp [T, Matrix.tridiagonalMatrix_apply, show (k : ℕ) + 1 + 1 ≠ (k : ℕ) by omega]
    · intro j _ hj; simp [Matrix.updateRow_self, eLast, Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet_last :
      (T.updateRow (Fin.last (m + 1)) eZero).det = (-1 : R) ^ (m + 1) * ∏ k : Fin (m + 1), c k := by
    rw [Matrix.det_succ_row _ (Fin.last (m + 1)), Finset.sum_eq_single 0]
    · simp only [Fin.val_last, Fin.val_zero, add_zero, mul_one, Matrix.updateRow_self, eZero,
        Pi.single_eq_same]
      rw [matrix_updateRow_last_submatrix, htri.det_submatrix_last_zero]
      refine congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
      simp [T, Matrix.tridiagonalMatrix_apply]
    · intro j _ hj; simp [Matrix.updateRow_self, eZero, Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet_both :
      ((T.updateRow (Fin.last (m + 1)) eZero).updateRow 0 eLast).det =
        -(Matrix.tridiagonalMatrix (fun k ↦ a (k + 1)) (fun k ↦ d (k + 1))
            (fun k ↦ c (k + 1)) m).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last (m + 1))]
    · simp only [Fin.val_last, mul_one, Matrix.updateRow_self, eLast, Pi.single_eq_same]
      set N := ((T.updateRow (Fin.last (m + 1)) eZero).updateRow 0 eLast).submatrix
        Fin.succ (Fin.last (m + 1)).succAbove
      have hN : N.det = (-1 : R) ^ m *
          (Matrix.tridiagonalMatrix (fun k ↦ a (k + 1)) (fun k ↦ d (k + 1))
            (fun k ↦ c (k + 1)) m).det := by
        rw [Matrix.det_succ_row N (Fin.last m), Finset.sum_eq_single 0]
        · simp only [Fin.val_last, Fin.val_zero, add_zero, N, Matrix.submatrix_apply,
            Fin.succ_last, Fin.succAbove_last, Fin.castSucc_zero, Matrix.updateRow_apply,
            hne.symm, ↓reduceIte, eZero, Pi.single_eq_same, mul_one]
          congr 1
          rw [← Matrix.interiorCore_tridiagonalMatrix a d c m]
          congr 1
          ext i j
          have hi0 : i.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
          have hil : i.castSucc.succ ≠ Fin.last (m + 1) := by
            intro h
            rw [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_last] at h
            omega
          rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.interiorCore_apply,
            Fin.zero_succAbove, ← Fin.succ_castSucc,
            Matrix.updateRow_apply, ite_eq_right_iff.mpr (fun h ↦ (hi0 h).elim),
            Matrix.updateRow_apply, ite_eq_right_iff.mpr (fun h ↦ (hil h).elim)]
        · intro j _ hj
          have hjc : j.castSucc ≠ 0 := by simp [Fin.ext_iff, hj]
          simp [N, Matrix.submatrix_apply, Matrix.updateRow_apply, hne.symm, eZero,
            Pi.single_eq_of_ne hjc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hN, ← mul_assoc, ← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_add, pow_mul]
      simp
    · intro j _ hj; simp [Matrix.updateRow_self, eLast, Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hdet_0, hdet_last, hdet_both]
  ring

private theorem mod_add_one_eq_ite {m k : ℕ} (hk : k < m + 2) :
    (k + 1) % (m + 2) = if k = m + 1 then 0 else k + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem periodicBandedSecularMatrix_eq_updateRow (f gfn : ℕ → R) (m : ℕ) (hm : 1 ≤ m)
    (z : R) :
    periodicBandedSecularMatrix 2 f gfn (m + 2) z =
      ((Matrix.tridiagonalMatrix (fun j ↦ -z * gfn (j + 1)) (fun _ ↦ 1)
          (fun i ↦ -z * f (i + 1)) (m + 2)).updateRow 0
          (Matrix.tridiagonalMatrix (fun j ↦ -z * gfn (j + 1)) (fun _ ↦ 1)
            (fun i ↦ -z * f (i + 1)) (m + 2) 0 +
            (-z * gfn (m + 2)) • Pi.single (Fin.last (m + 1)) 1)).updateRow
        (Fin.last (m + 1))
        (Matrix.tridiagonalMatrix (fun j ↦ -z * gfn (j + 1)) (fun _ ↦ 1)
          (fun i ↦ -z * f (i + 1)) (m + 2) (Fin.last (m + 1)) +
          (-z * f (m + 2)) • Pi.single 0 1) := by
  ext i j
  rw [periodicBandedSecularMatrix_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    periodicBandedMatrix_apply, smul_eq_mul, mod_add_one_eq_ite i.isLt,
    mod_add_one_eq_ite j.isLt]
  simp only [Matrix.updateRow_apply, Matrix.tridiagonalMatrix_apply, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  by_cases hi0 : i.val = 0 <;> by_cases hil : i.val = m + 1 <;> by_cases hjl : j.val = m + 1
  all_goals
    simp only [hi0, hil, hjl, ↓reduceIte, Nat.le_refl, true_and]
    split_ifs <;> try (exfalso; omega)
    all_goals ring

/-- **Cyclic tridiagonal secular determinant (``, `OuvryPolychronakos.tex:512-527`)**
for `q ≥ 3` over any commutative ring `R`. -/
theorem det_periodicBandedSecularMatrix_ca (f gfn : ℕ → R) {q : ℕ} (hq : 3 ≤ q) (z : R) :
    (periodicBandedSecularMatrix 2 f gfn q z).det =
      (openBandedSecularMatrix 2 f gfn q z).det -
        gfn q * f q * z ^ 2 *
          (openBandedSecularMatrix 2 (fun k ↦ f (k + 1)) (fun k ↦ gfn (k + 1)) (q - 2) z).det -
        (∏ i : Fin q, f (i.val + 1) + ∏ i : Fin q, gfn (i.val + 1)) * z ^ q := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [periodicBandedSecularMatrix_eq_updateRow f gfn m hm z,
    det_cyclicTridiagonal_aux _ _ _ _ _ m hm]
  rw [show m + 2 - 2 = m by omega, openBandedSecularMatrix_eq_tridiagonalMatrix,
    openBandedSecularMatrix_eq_tridiagonalMatrix]
  have hsplitf : (∏ i : Fin (m + 2), f (i.val + 1)) =
      (∏ k : Fin (m + 1), f (k.val + 1)) * f (m + 2) := by
    rw [Fin.prod_univ_castSucc]
    simp [Fin.val_castSucc, Fin.val_last]
  have hsplitg : (∏ i : Fin (m + 2), gfn (i.val + 1)) =
      (∏ k : Fin (m + 1), gfn (k.val + 1)) * gfn (m + 2) := by
    rw [Fin.prod_univ_castSucc]
    simp [Fin.val_castSucc, Fin.val_last]
  have hprodf :
      (-1 : R) ^ (m + 1) * ((-z * f (m + 2)) * ∏ k : Fin (m + 1), (-z * f (k.val + 1))) =
        -(∏ i : Fin (m + 2), f (i.val + 1)) * z ^ (m + 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hsplitf,
      show (-z) ^ (m + 1) = (-1 : R) ^ (m + 1) * z ^ (m + 1) by ring]
    calc (-1 : R) ^ (m + 1) * (-z * f (m + 2) * ((-1 : R) ^ (m + 1) * z ^ (m + 1) *
          ∏ k : Fin (m + 1), f (k.val + 1)))
        = ((-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1)) * (-(z * z ^ (m + 1))) *
            ((∏ k : Fin (m + 1), f (k.val + 1)) * f (m + 2)) := by ring
      _ = -((∏ k : Fin (m + 1), f (k.val + 1)) * f (m + 2)) * z ^ (m + 2) := by
            rw [← pow_add, show m + 1 + (m + 1) = 2 * (m + 1) by omega, pow_mul, neg_one_sq,
              one_pow, one_mul, ← pow_succ', show m + 1 + 1 = m + 2 by omega]
            ring
  have hprodg :
      (-1 : R) ^ (m + 1) * ((-z * gfn (m + 2)) * ∏ k : Fin (m + 1), (-z * gfn (k.val + 1))) =
        -(∏ i : Fin (m + 2), gfn (i.val + 1)) * z ^ (m + 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hsplitg,
      show (-z) ^ (m + 1) = (-1 : R) ^ (m + 1) * z ^ (m + 1) by ring]
    calc (-1 : R) ^ (m + 1) * (-z * gfn (m + 2) * ((-1 : R) ^ (m + 1) * z ^ (m + 1) *
          ∏ k : Fin (m + 1), gfn (k.val + 1)))
        = ((-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1)) * (-(z * z ^ (m + 1))) *
            ((∏ k : Fin (m + 1), gfn (k.val + 1)) * gfn (m + 2)) := by ring
      _ = -((∏ k : Fin (m + 1), gfn (k.val + 1)) * gfn (m + 2)) * z ^ (m + 2) := by
            rw [← pow_add, show m + 1 + (m + 1) = 2 * (m + 1) by omega, pow_mul, neg_one_sq,
              one_pow, one_mul, ← pow_succ', show m + 1 + 1 = m + 2 by omega]
            ring
  rw [mul_add, hprodf, hprodg]
  simp only [show ∀ k, k + 1 + 1 = k + 2 by intro; omega]
  ring

/-- When `3 ≤ q` and both boundary wrap entries vanish (`f q = 0 ∧ gfn q = 0`), the periodic
secular determinant coincides with the `kreftZ` polynomial (`OuvryPolychronakos.tex:525-527`). -/
theorem det_periodicBandedSecularMatrix_eq_kreftZ_of_vanish (f gfn : ℕ → R) {q : ℕ}
    (hq : 3 ≤ q) (hf : f q = 0) (hg : gfn q = 0) (z : R) :
    (periodicBandedSecularMatrix 2 f gfn q z).det =
      ∑ n ∈ Finset.range (q / 2 + 1),
        (-1 : R) ^ n * kreftZ 2 (fun k ↦ gfn k * f k) q n * z ^ (2 * n) := by
  rw [det_periodicBandedSecularMatrix_ca f gfn hq z, hf, hg, mul_zero, zero_mul, zero_mul,
    sub_zero]
  have hpf : ∏ i : Fin q, f (i.val + 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨q - 1, by omega⟩)
      (by simp [show q - 1 + 1 = q by omega, hf])
  have hpg : ∏ i : Fin q, gfn (i.val + 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨q - 1, by omega⟩)
      (by simp [show q - 1 + 1 = q by omega, hg])
  rw [hpf, hpg, add_zero, zero_mul, sub_zero]
  exact det_openBandedSecularMatrix_eq_kreftZ_of_vanish f gfn (by omega) (by rw [hf, mul_zero]) z

/-- **Boundary-vanishing sharpness witness (`OuvryPolychronakos.tex:525-527`)**: demonstrates the
necessity of requiring both `f q = 0` and `gfn q = 0` (`OuvryPolychronakos.tex:527` corrected the
earlier `"either"` phrasing): when only `f 3 = 0` vanishes (`gfn = 1`), the `- z^3` umklapp term
survives at `q = 3`. -/
theorem umklapp_counterexample_fin_three :
    let f : ℕ → ℤ := fun k ↦ if k = 3 then 0 else 1
    let gfn : ℕ → ℤ := fun _ ↦ 1
    f 3 = 0 ∧
      (periodicBandedSecularMatrix 2 f gfn 3 1).det = -2 ∧
      (∑ n ∈ Finset.range (3 / 2 + 1),
          (-1 : ℤ) ^ n * kreftZ 2 (fun k ↦ gfn k * f k) 3 n * (1 : ℤ) ^ (2 * n)) = -1 := by
  dsimp only
  let f : ℕ → ℤ := fun k ↦ if k = 3 then 0 else 1
  let gfn : ℕ → ℤ := fun _ ↦ 1
  have hz1 : kreftZ 2 (fun k ↦ gfn k * f k) 3 1 = 2 := by
    rw [kreftZ_succ_site 2 _ 2 0, kreftZ_succ_site 2 _ 1 0, kreftZ_succ_site 2 _ 0 0,
      kreftZ_zero_site, kreftZ_zero]
    norm_num [f, gfn]
  refine ⟨rfl, ?_, ?_⟩
  · rw [det_periodicBandedSecularMatrix_ca f gfn (by decide) 1,
      det_openBandedSecularMatrix_eq_kreftZ_of_vanish f gfn (by decide) (by simp [f]) 1]
    have hpf : ∏ i : Fin 3, f (i.val + 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) (by simp [f])
    have hpg : ∏ i : Fin 3, gfn (i.val + 1) = 1 := by simp [gfn]
    rw [hpf, hpg, show f 3 = 0 from rfl, mul_zero, zero_mul, zero_mul, sub_zero, zero_add,
      one_pow, one_mul, Finset.sum_range_succ, Finset.sum_range_one, kreftZ_zero, hz1]
    norm_num
  · rw [Finset.sum_range_succ, Finset.sum_range_one, kreftZ_zero, hz1]
    norm_num

end CyclicTridiagonal

/-! ### 2. Hofstadter spectral function (``) and `` -/

/-- The Hofstadter `1`-body spectral function `s_k = 4 sin^2(π k p / q)` (``,
`OuvryPolychronakos.tex:303`). -/
noncomputable def hofstadterSpectralFn (p : ℤ) (q k : ℕ) : ℝ :=
  4 * Real.sin (Real.pi * k * p / q) ^ 2

theorem hofstadterSpectralFn_def (p : ℤ) (q k : ℕ) :
    hofstadterSpectralFn p q k = 4 * Real.sin (Real.pi * k * p / q) ^ 2 := by rfl

/-- Complex factorization `s_k = (1 - Q^k)(1 - Q^{-k}) = 2 - Q^k - Q^{-k}`
(`OuvryPolychronakos.tex:303, 506-509`). -/
theorem hofstadterSpectralFn_apply_cast (p : ℤ) (q k : ℕ) :
    ((hofstadterSpectralFn p q k : ℝ) : ℂ) =
      (1 - ((hofstadterQ p q ^ k : ℂˣ) : ℂ)) *
        (1 - ((hofstadterQ p q ^ (-(k : ℤ)) : ℂˣ) : ℂ)) := by
  rw [hofstadterSpectralFn_def, hofstadterQ_pow, hofstadterQ_zpow]
  set θ : ℂ := Real.pi * k * p / q
  have h1 : 2 * Real.pi * Complex.I * (k : ℂ) * p / q = 2 * Complex.I * θ := by
    dsimp only [θ]; ring
  have h2 : 2 * Real.pi * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * p / q = -(2 * Complex.I * θ) := by
    dsimp only [θ]; push_cast; ring
  rw [h1, h2]
  have hcos : Complex.exp (2 * Complex.I * θ) + Complex.exp (-(2 * Complex.I * θ)) =
      2 * Complex.cos (2 * θ) := by
    rw [Complex.cos]; simp only [neg_mul, mul_assoc]; ring
  calc ((4 * Real.sin (Real.pi * k * p / q) ^ 2 : ℝ) : ℂ)
      = 4 * Complex.sin θ ^ 2 := by push_cast; rfl
    _ = 2 - 2 * (1 - 2 * Complex.sin θ ^ 2) := by ring
    _ = 2 - 2 * Complex.cos (2 * θ) := by rw [Complex.cos_two_mul, Complex.sin_sq]; ring
    _ = 2 - (Complex.exp (2 * Complex.I * θ) + Complex.exp (-(2 * Complex.I * θ))) := by rw [hcos]
    _ = 1 - Complex.exp (2 * Complex.I * θ) - Complex.exp (-(2 * Complex.I * θ)) +
          Complex.exp (2 * Complex.I * θ + -(2 * Complex.I * θ)) := by
          rw [add_neg_cancel, Complex.exp_zero]; ring
    _ = (1 - Complex.exp (2 * Complex.I * θ)) * (1 - Complex.exp (-(2 * Complex.I * θ))) := by
          rw [Complex.exp_add]; ring

/-- Expansion `s_k = 2 - Q^k - Q^{-k}` (``, `OuvryPolychronakos.tex:303`). -/
theorem hofstadterSpectralFn_eq_two_sub (p : ℤ) (q k : ℕ) :
    (hofstadterSpectralFn p q k : ℂ) =
      2 - ((hofstadterQ p q ^ k : ℂˣ) : ℂ) - ((hofstadterQ p q ^ (-(k : ℤ)) : ℂˣ) : ℂ) := by
  have hinv :
      ((hofstadterQ p q ^ k : ℂˣ) : ℂ) * ((hofstadterQ p q ^ (-(k : ℤ)) : ℂˣ) : ℂ) = 1 := by
    rw [← _root_.zpow_natCast, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, _root_.zpow_zero,
      Units.val_one]
  rw [hofstadterSpectralFn_apply_cast]; linear_combination hinv

/-- Modular-transformed secular determinant (``,
`OuvryPolychronakos.tex:497-509`) for all `p : ℤ`, `q ≥ 1`, and `z : ℂ`. -/
theorem det_periodicBandedSecularMatrix_cocobis (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (z : ℂ) :
    (periodicBandedSecularMatrix 2
        (fun k ↦ 1 - ((hofstadterQ p q ^ k : ℂˣ) : ℂ))
        (fun k ↦ 1 - ((hofstadterQ p q ^ (-(k : ℤ)) : ℂˣ) : ℂ)) q z).det =
      ∑ n ∈ Finset.range (q / 2 + 1),
        (-1 : ℂ) ^ n * kreftZ 2 (fun k ↦ (hofstadterSpectralFn p q k : ℂ)) q n * z ^ (2 * n) := by
  let f : ℕ → ℂ := fun k ↦ 1 - ((hofstadterQ p q ^ k : ℂˣ) : ℂ)
  let gfn : ℕ → ℂ := fun k ↦ 1 - ((hofstadterQ p q ^ (-(k : ℤ)) : ℂˣ) : ℂ)
  have hfq : f q = 0 := by
    dsimp [f]
    rw [hofstadterQ_val_pow_q p hq, sub_self]
  have hgq : gfn q = 0 := by
    simp only [gfn, _root_.zpow_neg, _root_.zpow_natCast, hofstadterQ_pow_q p hq, inv_one,
      Units.val_one, sub_self]
  have hs : (fun k ↦ gfn k * f k) = fun k ↦ (hofstadterSpectralFn p q k : ℂ) := by
    ext k; rw [hofstadterSpectralFn_apply_cast]; dsimp [f, gfn]; ring
  rcases Nat.lt_trichotomy q 2 with hlt | rfl | hgt
  · have hq1 : q = 1 := by omega
    subst hq1
    rw [Matrix.det_fin_one, periodicBandedSecularMatrix_def, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, periodicBandedMatrix_apply, smul_eq_mul]
    simp only [Fin.val_zero, zero_add, Nat.mod_self, ↓reduceIte, Nat.le_refl, true_and,
      Nat.reduceDiv, Finset.range_one, Finset.sum_singleton, pow_zero, kreftZ_zero, mul_one]
    change 1 - z * (f 1 + gfn 1) = 1 * z ^ (2 * 0)
    rw [hfq, hgq]
    ring
  · have hs_apply (k : ℕ) : (hofstadterSpectralFn p 2 k : ℂ) = gfn k * f k :=
      (congrFun hs k).symm
    have hsum : (∑ n ∈ Finset.range (2 / 2 + 1),
        (-1 : ℂ) ^ n * kreftZ 2 (fun k ↦ (hofstadterSpectralFn p 2 k : ℂ)) 2 n * z ^ (2 * n)) =
        1 - (hofstadterSpectralFn p 2 1 : ℂ) * z ^ 2 := by
      have hz1 : kreftZ 2 (fun k ↦ (hofstadterSpectralFn p 2 k : ℂ)) 2 1 =
          (hofstadterSpectralFn p 2 1 : ℂ) := by
        rw [kreftZ_succ_site 2 _ 1 0, kreftZ_succ_site 2 _ 0 0, kreftZ_zero_site,
          kreftZ_zero, zero_add, mul_one, mul_one, hs_apply 2, hgq, zero_mul, add_zero]
      rw [show 2 / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hz1, sub_eq_add_neg]
    rw [hsum, Matrix.det_fin_two]
    simp only [periodicBandedSecularMatrix_def, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, periodicBandedMatrix_apply, smul_eq_mul, Fin.val_zero, Fin.val_one]
    have h00 : (0 : Fin 2) ≠ 1 := by decide
    simp only [↓reduceIte, h00, h00.symm, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, zero_add,
      Nat.le_refl, true_and, show (1 = 0) ↔ False by decide, show (0 = 1) ↔ False by decide]
    change (1 - z * 0) * (1 - z * 0) -
      (0 - z * (f 1 + gfn 2)) * (0 - z * (f 2 + gfn 1)) =
        1 - (hofstadterSpectralFn p 2 1 : ℂ) * z ^ 2
    rw [hfq, hgq, hs_apply 1]
    ring
  · rw [det_periodicBandedSecularMatrix_eq_kreftZ_of_vanish f gfn hgt hfq hgq z, hs]

/-! ### 3. Chambers--Avron--Kreft formula (``, ``) -/

private theorem det_tridiagonalMatrix_eq_of_prod_eq {R : Type*} [CommRing R]
    {a₁ a₂ c₁ c₂ d : ℕ → R} (hprod : ∀ k, a₁ k * c₁ k = a₂ k * c₂ k) (n : ℕ) :
    (Matrix.tridiagonalMatrix a₁ d c₁ n).det = (Matrix.tridiagonalMatrix a₂ d c₂ n).det := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_add_two,
      ih0, ih1, hprod k]

private theorem one_sub_smul_hofstadter_eq_cyclic (p : ℤ) (m : ℕ) (hm : 1 ≤ m) (kx ky : ℝ)
    (z : ℂ) :
    1 - z • hofstadterMatrix p (m + 2) kx ky =
      ((Matrix.tridiagonalMatrix (fun _ ↦ -z * Complex.exp (-Complex.I * ky))
          (fun i ↦ 1 - z * (((hofstadterQ p (m + 2) ^ (i + 1) : ℂˣ) : ℂ) *
              Complex.exp (Complex.I * kx) +
            ((hofstadterQ p (m + 2) ^ (-((i + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) *
              Complex.exp (-Complex.I * kx)))
          (fun _ ↦ -z * Complex.exp (Complex.I * ky)) (m + 2)).updateRow 0
          (Matrix.tridiagonalMatrix (fun _ ↦ -z * Complex.exp (-Complex.I * ky))
            (fun i ↦ 1 - z * (((hofstadterQ p (m + 2) ^ (i + 1) : ℂˣ) : ℂ) *
                Complex.exp (Complex.I * kx) +
              ((hofstadterQ p (m + 2) ^ (-((i + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) *
                Complex.exp (-Complex.I * kx)))
            (fun _ ↦ -z * Complex.exp (Complex.I * ky)) (m + 2) 0 +
            (-z * Complex.exp (-Complex.I * ky)) • Pi.single (Fin.last (m + 1)) 1)).updateRow
        (Fin.last (m + 1))
        (Matrix.tridiagonalMatrix (fun _ ↦ -z * Complex.exp (-Complex.I * ky))
          (fun i ↦ 1 - z * (((hofstadterQ p (m + 2) ^ (i + 1) : ℂˣ) : ℂ) *
              Complex.exp (Complex.I * kx) +
            ((hofstadterQ p (m + 2) ^ (-((i + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) *
              Complex.exp (-Complex.I * kx)))
          (fun _ ↦ -z * Complex.exp (Complex.I * ky)) (m + 2) (Fin.last (m + 1)) +
          (-z * Complex.exp (Complex.I * ky)) • Pi.single 0 1) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    hofstadterMatrix_apply_of_three_le p (by omega : 3 ≤ m + 2), mod_add_one_eq_ite i.isLt,
    mod_add_one_eq_ite j.isLt]
  simp only [Matrix.updateRow_apply, Matrix.tridiagonalMatrix_apply, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  by_cases hi0 : i.val = 0 <;> by_cases hil : i.val = m + 1 <;> by_cases hjl : j.val = m + 1
  all_goals
    simp only [hi0, hil, hjl, ↓reduceIte]
    split_ifs <;> try (exfalso; omega)
    all_goals ring

private theorem det_one_sub_smul_hofstadter_add_cos_ky_eq (p : ℤ) {q : ℕ} (hq : 3 ≤ q)
    (kx ky : ℝ) (z : ℂ) :
    (1 - z • hofstadterMatrix p q kx ky).det + 2 * Complex.cos (q * ky) * z ^ q =
      (1 - z • hofstadterMatrix p q kx 0).det + 2 * z ^ q := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  let d : ℕ → ℂ := fun i ↦
    1 - z * (((hofstadterQ p (m + 2) ^ (i + 1) : ℂˣ) : ℂ) * Complex.exp (Complex.I * kx) +
      ((hofstadterQ p (m + 2) ^ (-((i + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) * Complex.exp (-Complex.I * kx))
  have hdet (θ : ℝ) :
      (1 - z • hofstadterMatrix p (m + 2) kx θ).det =
        (Matrix.tridiagonalMatrix (fun _ ↦ -z) d (fun _ ↦ -z) (m + 2)).det -
          z ^ 2 * (Matrix.tridiagonalMatrix (fun _ ↦ -z) (fun k ↦ d (k + 1)) (fun _ ↦ -z) m).det -
          2 * Complex.cos (((m + 2 : ℕ) : ℂ) * θ) * z ^ (m + 2) := by
    rw [one_sub_smul_hofstadter_eq_cyclic p m hm kx θ z,
      det_cyclicTridiagonal_aux _ d _ _ _ m hm]
    have ht1 :
        (Matrix.tridiagonalMatrix (fun _ ↦ -z * Complex.exp (-Complex.I * θ)) d
            (fun _ ↦ -z * Complex.exp (Complex.I * θ)) (m + 2)).det =
          (Matrix.tridiagonalMatrix (fun _ ↦ -z) d (fun _ ↦ -z) (m + 2)).det := by
      refine det_tridiagonalMatrix_eq_of_prod_eq (fun _ ↦ ?_) (m + 2)
      rw [mul_mul_mul_comm, ← Complex.exp_add,
        show (-Complex.I * (θ : ℂ) + Complex.I * θ) = 0 by ring, Complex.exp_zero, mul_one]
    have ht2 :
        (Matrix.tridiagonalMatrix (fun _ ↦ -z * Complex.exp (-Complex.I * θ)) (fun k ↦ d (k + 1))
            (fun _ ↦ -z * Complex.exp (Complex.I * θ)) m).det =
          (Matrix.tridiagonalMatrix (fun _ ↦ -z) (fun k ↦ d (k + 1)) (fun _ ↦ -z) m).det := by
      refine det_tridiagonalMatrix_eq_of_prod_eq (fun _ ↦ ?_) m
      rw [mul_mul_mul_comm, ← Complex.exp_add,
        show (-Complex.I * (θ : ℂ) + Complex.I * θ) = 0 by ring, Complex.exp_zero, mul_one]
    have hαβ : (-z * Complex.exp (-Complex.I * θ)) * (-z * Complex.exp (Complex.I * θ)) =
        z ^ 2 := by
      rw [mul_mul_mul_comm, ← Complex.exp_add,
        show (-Complex.I * (θ : ℂ) + Complex.I * θ) = 0 by ring, Complex.exp_zero, mul_one]
      ring
    have hcos_term :
        (-1 : ℂ) ^ (m + 1) *
            ((-z * Complex.exp (-Complex.I * θ)) *
                ∏ _k : Fin (m + 1), (-z * Complex.exp (-Complex.I * θ)) +
              (-z * Complex.exp (Complex.I * θ)) *
                ∏ _k : Fin (m + 1), (-z * Complex.exp (Complex.I * θ))) =
          -(2 * Complex.cos (((m + 2 : ℕ) : ℂ) * θ) * z ^ (m + 2)) := by
      simp only [Finset.prod_const, Finset.card_fin]
      have hpow (w : ℂ) : (-1 : ℂ) ^ (m + 1) * ((-z * w) * (-z * w) ^ (m + 1)) =
          -(w ^ (m + 2) * z ^ (m + 2)) := by
        calc (-1 : ℂ) ^ (m + 1) * ((-z * w) * (-z * w) ^ (m + 1))
            = (-1 : ℂ) ^ (m + 1) * ((-1 : ℂ) * (z * w) *
                ((-1 : ℂ) ^ (m + 1) * (z * w) ^ (m + 1))) := by
                congr 1; ring_nf
          _ = -(((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) * (w * w ^ (m + 1)) *
                (z * z ^ (m + 1))) := by ring
          _ = -(w ^ (m + 2) * z ^ (m + 2)) := by
                rw [← pow_add, show m + 1 + (m + 1) = 2 * (m + 1) by omega, pow_mul, neg_one_sq,
                  one_pow, one_mul, ← pow_succ', ← pow_succ']
      rw [mul_add, hpow, hpow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.cos]
      have harg1 :
          (((m + 2 : ℕ) : ℂ) * (-Complex.I * θ)) = -(Complex.I * (((m + 2 : ℕ) : ℂ) * θ)) := by
        ring
      have harg2 :
          (((m + 2 : ℕ) : ℂ) * (Complex.I * θ)) = Complex.I * (((m + 2 : ℕ) : ℂ) * θ) := by
        ring
      have hneg : -((((m + 2 : ℕ) : ℂ) * θ) * Complex.I) =
          (-(((m + 2 : ℕ) : ℂ) * θ)) * Complex.I := by ring
      rw [harg1, harg2, mul_comm Complex.I (((m + 2 : ℕ) : ℂ) * θ), hneg]
      ring
    rw [ht1, ht2, hαβ, hcos_term]
    ring
  rw [hdet ky, hdet 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.cos_zero]
  ring

private noncomputable def dftMatrix (p : ℤ) (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun j k ↦ ((hofstadterQ p q ^ ((j.val + 1) * (k.val + 1)) : ℂˣ) : ℂ)

private theorem dftMatrix_mul_conjTranspose {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) :
    dftMatrix p q * (dftMatrix p q)ᴴ = (q : ℂ) • 1 := by
  have hprim := isPrimitiveRoot_hofstadterQ hq hcop
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, mul_one, dftMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hterm : ∀ k : Fin q,
        ((hofstadterQ p q ^ ((j₁.val + 1) * (k.val + 1)) : ℂˣ) : ℂ) *
          star ((hofstadterQ p q ^ ((j₁.val + 1) * (k.val + 1)) : ℂˣ) : ℂ) = 1 := by
      intro k
      rw [← _root_.zpow_natCast (hofstadterQ p q), star_hofstadterQ_zpow, ← Units.val_mul,
        ← _root_.zpow_add, add_neg_cancel, _root_.zpow_zero, Units.val_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  · simp only [hj, ↓reduceIte, mul_zero, dftMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
    let d : ℤ := (j₁.val : ℤ) - j₂.val
    let ζ : ℂ := ((hofstadterQ p q ^ d : ℂˣ) : ℂ)
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · have hd_pos : 0 < j₂.val - j₁.val := by omega
        have hpow : (hofstadterQ p q : ℂ) ^ (j₂.val - j₁.val) = 1 := by
          have hinv : ((hofstadterQ p q ^ (-d) : ℂˣ) : ℂ) = 1 := by
            rw [_root_.zpow_neg, Units.val_inv_eq_inv_val]
            change ζ⁻¹ = 1
            rw [hζ1, inv_one]
          have hnd : (-d) = ((j₂.val - j₁.val : ℕ) : ℤ) := by dsimp [d]; omega
          rwa [hnd, _root_.zpow_natCast, Units.val_pow_eq_pow_val] at hinv
        have hdvd := (hprim.pow_eq_one_iff_dvd (j₂.val - j₁.val)).mp hpow
        have hle := Nat.le_of_dvd hd_pos hdvd
        omega
      · have hd_pos : 0 < j₁.val - j₂.val := by omega
        have hpow : (hofstadterQ p q : ℂ) ^ (j₁.val - j₂.val) = 1 := by
          have hd' : d = ((j₁.val - j₂.val : ℕ) : ℤ) := by dsimp [d]; omega
          simpa [ζ, hd', _root_.zpow_natCast, Units.val_pow_eq_pow_val] using hζ1
        have hdvd := (hprim.pow_eq_one_iff_dvd (j₁.val - j₂.val)).mp hpow
        have hle := Nat.le_of_dvd hd_pos hdvd
        omega
    have hζ_q : ζ ^ q = 1 := by
      dsimp only [ζ]
      rw [← Units.val_pow_eq_pow_val, ← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm d (q : ℤ),
        _root_.zpow_mul, _root_.zpow_natCast, hofstadterQ_pow_q p hq, _root_.one_zpow,
        Units.val_one]
    have hfactor : ∀ k : Fin q,
        ((hofstadterQ p q ^ ((j₁.val + 1) * (k.val + 1)) : ℂˣ) : ℂ) *
          star ((hofstadterQ p q ^ ((j₂.val + 1) * (k.val + 1)) : ℂˣ) : ℂ) =
          ζ * ζ ^ k.val := by
      intro k
      rw [← _root_.zpow_natCast (hofstadterQ p q), ← _root_.zpow_natCast (hofstadterQ p q),
        star_hofstadterQ_zpow, ← Units.val_mul, ← _root_.zpow_add]
      dsimp only [ζ]
      rw [← Units.val_pow_eq_pow_val, ← _root_.zpow_natCast (hofstadterQ p q ^ d),
        ← Units.val_mul, ← _root_.zpow_mul, ← _root_.zpow_add]
      congr 2
      dsimp only [d]
      push_cast
      ring
    simp_rw [hfactor, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    have hgeom : (∑ k ∈ Finset.range q, ζ ^ k) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_q, sub_self]
    have hsum0 : ∑ k ∈ Finset.range q, ζ ^ k = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
    rw [hsum0, mul_zero]

private theorem dftMatrix_det_ne_zero {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) : (dftMatrix p q).det ≠ 0 := by
  intro hdet
  have hmul : (dftMatrix p q * (dftMatrix p q)ᴴ).det = 0 := by
    rw [Matrix.det_mul, hdet, zero_mul]
  rw [dftMatrix_mul_conjTranspose hq hcop, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
    mul_one] at hmul
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact pow_ne_zero q hq0 hmul

private theorem hofstadterQ_zpow_mod_q (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    ((hofstadterQ p q ^ (m % q : ℕ) : ℂˣ) : ℂ) = ((hofstadterQ p q ^ m : ℂˣ) : ℂ) := by
  conv_rhs => rw [← Nat.div_add_mod m q]
  rw [_root_.pow_add, _root_.pow_mul, hofstadterQ_pow_q p hq, one_pow, one_mul]

private theorem shiftX_mul_dftMatrix (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    shiftX q * dftMatrix p q = dftMatrix p q * diagY p q := by
  ext j k
  let r₀ : Fin q := ⟨(j.val + 1) % q, Nat.mod_lt _ (Fin.pos j)⟩
  rw [Matrix.mul_apply, diagY_def, Matrix.mul_diagonal, Finset.sum_eq_single r₀]
  · simp only [shiftX_apply, r₀, ↓reduceIte, one_mul, dftMatrix, Matrix.of_apply]
    rw [← Units.val_mul, ← _root_.pow_add]
    rw [← hofstadterQ_zpow_mod_q p hq (((j.val + 1) % q + 1) * (k.val + 1)),
      ← hofstadterQ_zpow_mod_q p hq ((j.val + 1) * (k.val + 1) + (k.val + 1)),
      Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod,
      show (j.val + 1 + 1) * (k.val + 1) = (j.val + 1) * (k.val + 1) + (k.val + 1) by ring]
  · intro r _ hr
    simp [shiftX_apply, show (j.val + 1) % q ≠ r.val from fun h ↦ hr (Fin.ext h.symm)]
  · intro h; exact (h (Finset.mem_univ r₀)).elim

private theorem shiftXInv_mul_dftMatrix (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    shiftXInv q * dftMatrix p q = dftMatrix p q * diagYInv p q := by
  have h := congrArg (fun M ↦ shiftXInv q * M * diagYInv p q) (shiftX_mul_dftMatrix p hq)
  simp only [Matrix.mul_assoc] at h
  rw [diagY_mul_diagYInv, mul_one, ← Matrix.mul_assoc (shiftXInv q), shiftXInv_mul_shiftX,
    one_mul] at h
  exact h.symm

private theorem diagY_mul_dftMatrix (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    diagY p q * dftMatrix p q = dftMatrix p q * shiftXInv q := by
  ext j k
  let r₀ : Fin q := ⟨(k.val + 1) % q, Nat.mod_lt _ (Fin.pos k)⟩
  rw [diagY_def, Matrix.diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single r₀]
  · simp only [r₀, shiftXInv_apply, ↓reduceIte, mul_one, dftMatrix, Matrix.of_apply]
    rw [← Units.val_mul, ← _root_.pow_add]
    rw [← hofstadterQ_zpow_mod_q p hq ((j.val + 1) + (j.val + 1) * (k.val + 1)),
      ← hofstadterQ_zpow_mod_q p hq ((j.val + 1) * ((k.val + 1) % q + 1)),
      Nat.mul_mod ((j.val + 1)), Nat.add_mod ((k.val + 1) % q) 1, Nat.mod_mod,
      ← Nat.add_mod, ← Nat.mul_mod,
      show (j.val + 1) + (j.val + 1) * (k.val + 1) = (j.val + 1) * (k.val + 1 + 1) by ring]
  · intro r _ hr
    simp [shiftXInv_apply, show (k.val + 1) % q ≠ r.val from fun h ↦ hr (Fin.ext h.symm)]
  · intro h; exact (h (Finset.mem_univ r₀)).elim

private theorem diagYInv_mul_dftMatrix (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    diagYInv p q * dftMatrix p q = dftMatrix p q * shiftX q := by
  have h := congrArg (fun M ↦ diagYInv p q * M * shiftX q) (diagY_mul_dftMatrix p hq)
  rw [← Matrix.mul_assoc (diagYInv p q) (diagY p q) (dftMatrix p q), diagYInv_mul_diagY, one_mul,
    Matrix.mul_assoc (diagYInv p q) (dftMatrix p q * shiftXInv q) (shiftX q),
    Matrix.mul_assoc (dftMatrix p q) (shiftXInv q) (shiftX q), shiftXInv_mul_shiftX,
    mul_one] at h
  exact h.symm

private theorem det_one_sub_smul_hofstadter_swap {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (kx ky : ℝ) (z : ℂ) :
    (1 - z • hofstadterMatrix p q kx ky).det =
      (1 - z • hofstadterMatrix p q ky (-kx)).det := by
  have hH : hofstadterMatrix p q kx ky * dftMatrix p q =
      dftMatrix p q * hofstadterMatrix p q ky (-kx) := by
    simp only [hofstadterMatrix_def, val_hofstadterU, val_inv_hofstadterU, val_hofstadterV,
      val_inv_hofstadterV, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      shiftXInv_mul_dftMatrix p hq, shiftX_mul_dftMatrix p hq, diagY_mul_dftMatrix p hq,
      diagYInv_mul_dftMatrix p hq]
    have e1 : Complex.exp (-Complex.I * ((-kx : ℝ) : ℂ)) = Complex.exp (Complex.I * kx) := by
      push_cast; congr 1; ring
    have e2 : Complex.exp (Complex.I * ((-kx : ℝ) : ℂ)) = Complex.exp (-Complex.I * kx) := by
      push_cast; congr 1; ring
    rw [e1, e2]
    abel
  have hM : (1 - z • hofstadterMatrix p q kx ky) * dftMatrix p q =
      dftMatrix p q * (1 - z • hofstadterMatrix p q ky (-kx)) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hH]
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (dftMatrix p q).det] at hdet
  exact mul_right_cancel₀ (dftMatrix_det_ne_zero hq hcop) hdet

private theorem shiftX_pow_apply {q : ℕ} (hq : 1 ≤ q) (r : ℕ) (i j : Fin q) :
    (shiftX q ^ r) i j = if (i.val + r) % q = j.val then 1 else 0 := by
  induction r generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt i.isLt]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show i.val ≠ j.val from fun h ↦ hij (Fin.ext h)]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    let k₀ : Fin q := ⟨(i.val + r) % q, Nat.mod_lt _ (by omega)⟩
    rw [Finset.sum_eq_single k₀]
    · rw [ih, shiftX_apply]
      simp only [k₀, ↓reduceIte, one_mul]
      rw [Nat.mod_add_mod, show i.val + r + 1 = i.val + (r + 1) by omega]
    · intro k _ hk
      rw [ih]
      simp [show (i.val + r) % q ≠ k.val from fun h ↦ hk (Fin.ext h.symm)]
    · intro h; exact (h (Finset.mem_univ k₀)).elim

private theorem shiftX_pow_q {q : ℕ} (hq : 1 ≤ q) : shiftX q ^ q = 1 := by
  ext i j
  rw [shiftX_pow_apply hq q i j, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, show i.val ≠ j.val from fun h ↦ hij (Fin.ext h)]

private theorem diagY_pow_q (p : ℤ) {q : ℕ} (hq : 1 ≤ q) : diagY p q ^ q = 1 := by
  rw [diagY_def, Matrix.diagonal_pow]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.one_apply_eq, ← Units.val_pow_eq_pow_val,
      ← _root_.pow_mul, mul_comm (i.val + 1) q, _root_.pow_mul, hofstadterQ_pow_q p hq,
      one_pow, Units.val_one]
  · simp [hij]

private theorem diagYInv_pow_q (p : ℤ) {q : ℕ} (hq : 1 ≤ q) : diagYInv p q ^ q = 1 := by
  have h := congrArg (fun M ↦ M * diagYInv p q ^ q) (diagY_pow_q p hq)
  have hcomm : Commute (diagY p q) (diagYInv p q) := by
    rw [diagY_def, diagYInv_def]
    exact Matrix.commute_diagonal _ _
  rw [one_mul, ← hcomm.mul_pow, diagY_mul_diagYInv, one_pow] at h
  exact h.symm

private theorem diagY_pow_mul_shiftX (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    diagY p q ^ k * shiftX q =
      ((hofstadterQ p q ^ (-(k : ℤ)) : ℂˣ) : ℂ) • (shiftX q * diagY p q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : diagY p q * shiftX q =
        ((hofstadterQ p q ^ (-1 : ℤ) : ℂˣ) : ℂ) • (shiftX q * diagY p q) := by
      have h := congrArg (fun M ↦ ((hofstadterQ p q ^ (-1 : ℤ) : ℂˣ) : ℂ) • M)
        (shiftX_mul_diagY p hq)
      rw [smul_smul, ← Units.val_mul, _root_.zpow_neg_one, inv_mul_cancel, Units.val_one,
        one_smul] at h
      rw [← _root_.zpow_neg_one] at h
      exact h.symm
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, hstep,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc, ← pow_succ']
    congr 1
    rw [← Units.val_mul, ← _root_.zpow_add]
    congr 2; omega

private theorem shiftX_mul_diagY_pow (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    (shiftX q * diagY p q) ^ k =
      ((hofstadterQ p q ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) : ℂˣ) : ℂ) •
        (shiftX q ^ k * diagY p q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (diagY p q ^ k),
      diagY_pow_mul_shiftX p hq k, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc (shiftX q), ← Matrix.mul_assoc (shiftX q ^ k), ← pow_succ, ← pow_succ]
    congr 1
    rw [← Units.val_mul, ← _root_.zpow_add]
    congr 2
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases k with
      | zero => simp
      | succ m =>
        have hdiv : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.add_sub_cancel, hdiv, Nat.add_mul_div_left _ _ (by decide)]
    rw [Nat.add_sub_cancel, htri]
    push_cast; ring

private theorem hofstadterW_pow_q {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) :
    ((-Complex.exp (Complex.I * (Real.pi / q)) • (shiftX q * diagY p q)) ^ q) = 1 := by
  rw [smul_pow, shiftX_mul_diagY_pow p hq q, shiftX_pow_q hq, diagY_pow_q p hq, mul_one,
    smul_smul]
  have hc : (-Complex.exp (Complex.I * ((Real.pi / q : ℝ) : ℂ))) ^ q = (-1 : ℂ) ^ (q + 1) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (q : ℂ) * (Complex.I * ((Real.pi / q : ℝ) : ℂ)) = (Real.pi : ℂ) * Complex.I by
      push_cast; field_simp]
    rw [Complex.exp_pi_mul_I, pow_succ]
  rw [show (Complex.I * ((Real.pi : ℂ) / q)) = (Complex.I * ((Real.pi / q : ℝ) : ℂ)) by
    push_cast; rfl, hc]
  rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have hp_odd : Odd p := by
      have hcop2 : Nat.Coprime p.natAbs 2 := hcop.coprime_dvd_right ⟨m, by ring⟩
      have hndvd : ¬ 2 ∣ p.natAbs := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2.symm
      exact Int.odd_iff.mpr (by omega)
    have hQm : ((hofstadterQ p (m + m) ^ m : ℂˣ) : ℂ) = -1 := by
      rw [hofstadterQ_pow]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show 2 * Real.pi * Complex.I * (m : ℂ) * p / ↑(m + m) = (p : ℂ) * (Real.pi * Complex.I) by
        push_cast; field_simp; ring]
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
      exact hp_odd.neg_one_zpow
    have hq2 : (m + m) * (m + m - 1) / 2 = m * (m + m - 1) := by
      rw [show (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [hq2, Nat.cast_mul, ← mul_neg, _root_.zpow_mul, _root_.zpow_natCast,
      Units.val_zpow_eq_zpow_val, hQm]
    have hexp_odd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
    rw [_root_.zpow_neg, _root_.zpow_natCast, hexp_odd.neg_one_pow, inv_neg, inv_one]
    have hsign : (-1 : ℂ) ^ (m + m + 1) = -1 :=
      (show Odd (m + m + 1) from ⟨m, by ring⟩).neg_one_pow
    rw [hsign]; simp
  · have hq2 : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
      rw [Nat.add_sub_cancel, show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [hq2, Nat.cast_mul, ← mul_neg, _root_.zpow_mul, _root_.zpow_natCast,
      hofstadterQ_pow_q p hq, _root_.one_zpow, Units.val_one, mul_one]
    have hsign : (-1 : ℂ) ^ (2 * m + 1 + 1) = 1 :=
      (show Even (2 * m + 1 + 1) from ⟨m + 1, by ring⟩).neg_one_pow
    rw [hsign, one_smul]

private theorem mod_add_one_eq_iff {q a b : ℕ} (ha : a < q) (hb : b < q) :
    (a + 1) % q = (b + 1) % q ↔ a = b := by
  constructor
  · intro h
    by_cases ha' : a + 1 < q <;> by_cases hb' : b + 1 < q
    · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; omega
    · have : b + 1 = q := by omega
      rw [Nat.mod_eq_of_lt ha', this, Nat.mod_self] at h; omega
    · have : a + 1 = q := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb'] at h; omega
    · omega
  · intro h; subst h; rfl

private theorem det_one_sub_smul_hofstadter_pi_div_q {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (z : ℂ) :
    (1 - z • hofstadterMatrix p q 0 (Real.pi / q)).det =
      (periodicBandedSecularMatrix 2
        (fun k ↦ 1 - ((hofstadterQ p q ^ k : ℂˣ) : ℂ))
        (fun k ↦ 1 - ((hofstadterQ p q ^ (-(k : ℤ)) : ℂˣ) : ℂ)) q z).det := by
  let Q := hofstadterQ p q
  let c : ℂ := -Complex.exp (Complex.I * ((Real.pi / q : ℝ) : ℂ))
  let cInv : ℂ := -Complex.exp (-Complex.I * ((Real.pi / q : ℝ) : ℂ))
  let w : Matrix (Fin q) (Fin q) ℂ := c • (shiftX q * diagY p q)
  let wInv : Matrix (Fin q) (Fin q) ℂ := cInv • (diagYInv p q * shiftXInv q)
  have hccInv : c * cInv = 1 := by
    dsimp [c, cInv]
    rw [neg_mul_neg, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hw_inv : w * wInv = 1 := by
    dsimp [w, wInv]
    rw [smul_mul_smul_comm, hccInv, one_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (diagY p q),
      diagY_mul_diagYInv, one_mul, shiftX_mul_shiftXInv]
  have hwInv_w : wInv * w = 1 := by
    dsimp [w, wInv]
    rw [smul_mul_smul_comm, mul_comm cInv c, hccInv, one_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (shiftXInv q), shiftXInv_mul_shiftX, one_mul, diagYInv_mul_diagY]
  have hwq : w ^ q = 1 := by
    change (-Complex.exp (Complex.I * ((Real.pi / q : ℝ) : ℂ)) • (shiftX q * diagY p q)) ^ q = 1
    have hpi : Complex.I * ((Real.pi / q : ℝ) : ℂ) = Complex.I * ((Real.pi : ℂ) / q) := by
      push_cast; rfl
    rw [hpi]
    exact hofstadterW_pow_q hq hcop
  have hw_diagYInv : w * diagYInv p q = ((Q⁻¹ : ℂˣ) : ℂ) • (diagYInv p q * w) := by
    dsimp [w, Q]
    rw [Matrix.smul_mul, Matrix.mul_assoc, diagY_mul_diagYInv, mul_one]
    have h := congrArg (fun M ↦ ((hofstadterQ p q : ℂ)⁻¹) • (diagYInv p q * M))
      (shiftX_mul_diagY p hq)
    rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (Units.ne_zero (hofstadterQ p q)), one_smul,
      ← Matrix.mul_assoc (diagYInv p q) (diagY p q), diagYInv_mul_diagY, one_mul] at h
    rw [Units.val_inv_eq_inv_val, Matrix.mul_smul, smul_smul, mul_comm _ c, ← smul_smul, h]
  have hw_diagYInv_pow (k : ℕ) :
      w * diagYInv p q ^ k = ((Q ^ (-(k : ℤ)) : ℂˣ) : ℂ) • (diagYInv p q ^ k * w) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, hw_diagYInv,
        Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← pow_succ]
      congr 1
      rw [← Units.val_mul, ← _root_.zpow_neg_one Q, ← _root_.zpow_add]
      congr 2; omega
  have hH_decomp :
      hofstadterMatrix p q 0 (Real.pi / q) = (1 - w) * diagYInv p q + diagY p q * (1 - wInv) := by
    have hu : (hofstadterU p q 0 : Matrix (Fin q) (Fin q) ℂ) = diagY p q := by simp
    have huInv : (((hofstadterU p q 0)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) :
        Matrix (Fin q) (Fin q) ℂ) = diagYInv p q := by
      rw [val_inv_hofstadterU]; simp
    have hv : (hofstadterV q (Real.pi / q) : Matrix (Fin q) (Fin q) ℂ) = -(w * diagYInv p q) := by
      dsimp [w]
      rw [val_hofstadterV, Matrix.smul_mul, Matrix.mul_assoc, diagY_mul_diagYInv, mul_one,
        ← neg_smul]
      simp [c]
    have hvInv : (((hofstadterV q (Real.pi / q))⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) :
        Matrix (Fin q) (Fin q) ℂ) = -(diagY p q * wInv) := by
      dsimp [wInv]
      rw [val_inv_hofstadterV, Matrix.mul_smul, ← Matrix.mul_assoc, diagY_mul_diagYInv, one_mul,
        ← neg_smul]
      simp [cInv]
    rw [hofstadterMatrix_def, hu, huInv, hv, hvInv, sub_mul, mul_sub, one_mul, mul_one]
    abel
  let e₀ : Fin q → ℂ := Pi.single ⟨0, by omega⟩ 1
  let ψ₀ : Fin q → ℂ := ∑ r : Fin q, (w ^ r.val) *ᵥ e₀
  let ψ : Fin q → (Fin q → ℂ) := fun k ↦ (diagYInv p q ^ k.val) *ᵥ ψ₀
  let Ψ : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i k ↦ ψ k i
  have hwψ₀ : w *ᵥ ψ₀ = ψ₀ := by
    dsimp [ψ₀]
    rw [Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_mulVec, ← pow_succ']
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ (w ^ (r + 1)) *ᵥ e₀),
      Fin.sum_univ_eq_sum_range (fun r ↦ (w ^ r) *ᵥ e₀),
      Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, hwq]
  have hwψ (k : Fin q) : w *ᵥ ψ k = ((Q ^ (-((k.val : ℕ) : ℤ)) : ℂˣ) : ℂ) • ψ k := by
    dsimp [ψ]
    rw [Matrix.mulVec_mulVec, hw_diagYInv_pow, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hwψ₀]
  have hwInvψ (k : Fin q) : wInv *ᵥ ψ k = ((Q ^ k.val : ℂˣ) : ℂ) • ψ k := by
    have h := congrArg (fun u ↦ wInv *ᵥ u) (hwψ k)
    rw [Matrix.mulVec_mulVec, hwInv_w, Matrix.one_mulVec, Matrix.mulVec_smul] at h
    have h2 := congrArg (fun u ↦ ((Q ^ k.val : ℂˣ) : ℂ) • u) h
    rw [smul_smul, ← Units.val_mul, ← _root_.zpow_natCast Q k.val, ← _root_.zpow_add,
      add_neg_cancel, _root_.zpow_zero, Units.val_one, one_smul] at h2
    exact h2.symm
  have hYInvψ (k : Fin q) :
      diagYInv p q *ᵥ ψ k = ψ ⟨(k.val + 1) % q, Nat.mod_lt _ (by omega)⟩ := by
    dsimp [ψ]
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    conv_lhs => rw [← Nat.div_add_mod (k.val + 1) q, pow_add, pow_mul, diagYInv_pow_q p hq,
      one_pow, one_mul]
  have hYψ (k : Fin q) :
      diagY p q *ᵥ ψ k = ψ ⟨(k.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩ := by
    have hk' : ((⟨(k.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q).val + 1) % q = k.val := by
      simp only
      rw [Nat.mod_add_mod, show k.val + q - 1 + 1 = k.val + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt k.isLt]
    have h := congrArg (fun u ↦ diagY p q *ᵥ u)
      (hYInvψ ⟨(k.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩)
    rw [Matrix.mulVec_mulVec, diagY_mul_diagYInv, Matrix.one_mulVec] at h
    have hidx : (⟨((⟨(k.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩ : Fin q).val + 1) % q,
        Nat.mod_lt _ (by omega)⟩ : Fin q) = k := Fin.ext hk'
    rw [hidx] at h
    exact h.symm
  have hH_mul_Ψ :
      hofstadterMatrix p q 0 (Real.pi / q) * Ψ =
        Ψ * periodicBandedMatrix 2
          (fun k ↦ 1 - ((Q ^ k : ℂˣ) : ℂ))
          (fun k ↦ 1 - ((Q ^ (-(k : ℤ)) : ℂˣ) : ℂ)) q := by
    ext i k
    have hcolL : (hofstadterMatrix p q 0 (Real.pi / q) * Ψ) i k =
        (hofstadterMatrix p q 0 (Real.pi / q) *ᵥ ψ k) i := by
      rw [Matrix.mul_apply, Matrix.mulVec]; rfl
    have t1 : ((1 - w) * diagYInv p q) *ᵥ ψ k = (1 - w) *ᵥ (diagYInv p q *ᵥ ψ k) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    have t2 : (diagY p q * (1 - wInv)) *ᵥ ψ k = diagY p q *ᵥ ((1 - wInv) *ᵥ ψ k) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    rw [hcolL, hH_decomp, Matrix.add_mulVec, t1, t2, hYInvψ k, Matrix.sub_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, hwψ, hwInvψ,
      Matrix.mulVec_sub, Matrix.mulVec_smul, hYψ k]
    let kPrev : Fin q := ⟨(k.val + q - 1) % q, Nat.mod_lt _ (by omega)⟩
    let kNext : Fin q := ⟨(k.val + 1) % q, Nat.mod_lt _ (by omega)⟩
    have hkPrev : (kPrev.val + 1) % q = k.val := by
      simp only [kPrev]
      rw [Nat.mod_add_mod, show k.val + q - 1 + 1 = k.val + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt k.isLt]
    have hQnext : ((Q ^ (-(((k.val + 1) % q : ℕ) : ℤ)) : ℂˣ) : ℂ) =
        ((Q ^ (-((k.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) := by
      have h := hofstadterQ_zpow_mod_q p hq (k.val + 1)
      have hinv := congrArg Inv.inv h
      simpa only [← Units.val_inv_eq_inv_val, ← _root_.zpow_natCast, ← _root_.zpow_neg] using hinv
    have hQprev : ((Q ^ (kPrev.val + 1) : ℂˣ) : ℂ) = ((Q ^ k.val : ℂˣ) : ℂ) := by
      rw [← hofstadterQ_zpow_mod_q p hq (kPrev.val + 1), hkPrev]
    rw [Matrix.mul_apply]
    simp_rw [periodicBandedMatrix_apply, mul_add, Finset.sum_add_distrib]
    have hsum1 :
        (∑ r : Fin q, Ψ i r *
            (if (r.val + 1) % q = k.val then 1 - ((Q ^ (r.val + 1) : ℂˣ) : ℂ) else 0)) =
          (1 - ((Q ^ k.val : ℂˣ) : ℂ)) * ψ kPrev i := by
      rw [Finset.sum_eq_single kPrev]
      · simp only [hkPrev, ↓reduceIte, Ψ, Matrix.of_apply, hQprev]; ring
      · intro r _ hr
        have hne : (r.val + 1) % q ≠ k.val := fun h ↦ by
          rw [← hkPrev] at h
          exact hr (Fin.ext ((mod_add_one_eq_iff r.isLt kPrev.isLt).mp h))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ kPrev)).elim
    have hsum2 :
        (∑ r : Fin q, Ψ i r * (if 2 ≤ 2 ∧ (k.val + (2 - 1)) % q = r.val then
            1 - ((Q ^ (-((k.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) else 0)) =
          (1 - ((Q ^ (-((k.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ)) * ψ kNext i := by
      rw [Finset.sum_eq_single kNext]
      · simp only [kNext, Nat.reduceSub, Nat.le_refl, true_and, ↓reduceIte, Ψ, Matrix.of_apply]
        ring
      · intro r _ hr
        have hne : (k.val + 1) % q ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ kNext)).elim
    rw [hsum1, hsum2]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hQnext]
    change (ψ kNext i - ((Q ^ (-((kNext.val : ℕ) : ℤ)) : ℂˣ) : ℂ) * ψ kNext i) +
        (ψ kPrev i - ((Q ^ k.val : ℂˣ) : ℂ) * ψ kPrev i) = _
    dsimp only [kNext, kPrev]
    ring
  have hψ₀_ne : ∀ i : Fin q, ψ₀ i ≠ 0 := by
    have hpow_single : ∀ r : ℕ, ∃ α : ℂ, α ≠ 0 ∧
        (w ^ r) *ᵥ e₀ = α • Pi.single ⟨(q - r % q) % q, Nat.mod_lt _ (by omega)⟩ 1 := by
      intro r
      induction r with
      | zero =>
        refine ⟨1, one_ne_zero, ?_⟩
        rw [pow_zero, Matrix.one_mulVec, one_smul]
        simp [e₀]
      | succ r ih =>
        obtain ⟨α, hα, hr⟩ := ih
        rw [pow_succ', ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_smul]
        let cur : Fin q := ⟨(q - r % q) % q, Nat.mod_lt _ (by omega)⟩
        let nxt : Fin q := ⟨(q - (r + 1) % q) % q, Nat.mod_lt _ (by omega)⟩
        have hc0 : c ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
        have hQcur : ((Q ^ (cur.val + 1) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
        refine ⟨α * (c * ((Q ^ (cur.val + 1) : ℂˣ) : ℂ)),
          mul_ne_zero hα (mul_ne_zero hc0 hQcur), ?_⟩
        rw [← smul_smul]
        congr 1
        ext t
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single cur]
        · have hnxt_mod : (nxt.val + 1) % q = cur.val := by
            dsimp only [nxt, cur]
            by_cases hr0 : r % q = 0
            · have hq1 : (r + 1) % q = 1 % q := by rw [Nat.add_mod, hr0, zero_add, Nat.mod_mod]
              rw [hr0, Nat.sub_zero, Nat.mod_self, hq1]
              by_cases hq1' : q = 1
              · subst hq1'; simp
              · rw [Nat.mod_eq_of_lt (by omega : 1 < q), Nat.mod_eq_of_lt (by omega : q - 1 < q),
                  Nat.sub_add_cancel (by omega), Nat.mod_self]
            · have hle : r % q < q := Nat.mod_lt r (by omega)
              have hr1 : (r + 1) % q = if r % q + 1 = q then 0 else r % q + 1 := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
                by_cases hq2 : q = 1
                · subst hq2; omega
                · split_ifs with h
                  · rw [h, Nat.mod_self]
                  · rw [Nat.mod_eq_of_lt (by omega)]
              by_cases hlast : r % q + 1 = q
              · rw [hr1, ite_eq_left_iff.mpr (fun hn ↦ (hn hlast).elim), Nat.sub_zero,
                  Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : q - r % q < q),
                  Nat.mod_eq_of_lt (by omega : 1 < q), show q - r % q = 1 by omega]
              · rw [hr1, ite_eq_right_iff.mpr (fun hp ↦ (hlast hp).elim),
                  Nat.mod_eq_of_lt (by omega : q - (r % q + 1) < q),
                  Nat.mod_eq_of_lt (by omega : q - r % q < q),
                  show q - (r % q + 1) + 1 = q - r % q by omega,
                  Nat.mod_eq_of_lt (by omega : q - r % q < q)]
          dsimp [w]
          rw [diagY_def, Matrix.mul_diagonal, shiftX_apply]
          change c * ((if (t.val + 1) % q = cur.val then 1 else 0) *
              ((Q ^ (cur.val + 1) : ℂˣ) : ℂ)) * (Pi.single (M := fun _ ↦ ℂ) cur 1) cur =
            c * ((Q ^ (cur.val + 1) : ℂˣ) : ℂ) * (Pi.single (M := fun _ ↦ ℂ) nxt 1) t
          rw [Pi.single_eq_same, mul_one]
          by_cases ht : t = nxt
          · subst ht; simp [hnxt_mod]
          · have hne : (t.val + 1) % q ≠ cur.val := fun h ↦ by
              rw [← hnxt_mod] at h
              exact ht (Fin.ext ((mod_add_one_eq_iff t.isLt nxt.isLt).mp h))
            simp [ht, hne]
        · intro k _ hk
          have hk' : k ≠ ⟨(q - r % q) % q, Nat.mod_lt _ (by omega)⟩ := hk
          simp [Pi.single_eq_of_ne hk']
        · intro h; exact (h (Finset.mem_univ cur)).elim
    choose α hα hvec using hpow_single
    intro i
    let r₀ : Fin q := ⟨(q - i.val) % q, Nat.mod_lt _ (by omega)⟩
    have hr₀ : (q - r₀.val % q) % q = i.val := by
      dsimp [r₀]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · rw [Nat.mod_eq_of_lt (by omega : q - i.val < q),
          Nat.mod_eq_of_lt (by omega : q - i.val < q),
          show q - (q - i.val) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
    have hsum : ψ₀ i = α r₀.val := by
      dsimp [ψ₀]
      rw [Finset.sum_apply, Finset.sum_eq_single r₀]
      · rw [hvec r₀.val]
        simp [show (⟨(q - r₀.val % q) % q, _⟩ : Fin q) = i from Fin.ext hr₀]
      · intro r _ hr
        rw [hvec r.val, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        have hne : (⟨(q - r.val % q) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) ≠ i := by
          intro heq
          apply hr
          ext
          have hv := congrArg Fin.val heq
          dsimp at hv
          by_cases hi0 : i.val = 0
          · rw [hi0] at hv
            have hr0' : r.val = 0 := by
              by_contra hne0
              rw [Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt (by omega : q - r.val < q)] at hv
              omega
            dsimp [r₀]
            simp [hi0, hr0']
          · have hrne0 : r.val ≠ 0 := by
              intro hz; rw [hz, Nat.zero_mod, Nat.sub_zero, Nat.mod_self] at hv; exact hi0 hv.symm
            rw [Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt (by omega : q - r.val < q)] at hv
            dsimp [r₀]
            rw [Nat.mod_eq_of_lt (by omega : q - i.val < q)]
            omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hne.symm h).elim), mul_zero]
      · intro h; exact (h (Finset.mem_univ r₀)).elim
    rw [hsum]
    exact hα r₀.val
  have hΨ_fact :
      Ψ = Matrix.diagonal ψ₀ *
        Matrix.vandermonde (fun i : Fin q ↦ ((Q ^ (-((i.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ)) := by
    ext i k
    rw [Matrix.diagonal_mul, Matrix.vandermonde_apply]
    simp only [Ψ, Matrix.of_apply, ψ, diagYInv_def, Matrix.diagonal_pow, Matrix.mulVec_diagonal,
      Pi.pow_apply]
    rw [← Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    ring
  have hvand_inj : Function.Injective
      (fun i : Fin q ↦ ((Q ^ (-((i.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ)) := by
    intro i j heq
    dsimp only at heq
    have hprim := isPrimitiveRoot_hofstadterQ hq hcop
    rcases lt_trichotomy i.val j.val with hlt | heqv | hgt
    · have hpow : (Q : ℂ) ^ (j.val - i.val) = 1 := by
        have h1 : ((Q ^ (j.val + 1) : ℂˣ) : ℂ) * ((Q ^ (-((j.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) =
            ((Q ^ (j.val + 1) : ℂˣ) : ℂ) * ((Q ^ (-((i.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) := by
          rw [heq]
        rw [← _root_.zpow_natCast Q (j.val + 1), ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel,
          _root_.zpow_zero, Units.val_one, ← Units.val_mul, ← _root_.zpow_add,
          show ((j.val + 1 : ℕ) : ℤ) + -((i.val + 1 : ℕ) : ℤ) = ((j.val - i.val : ℕ) : ℤ) by omega,
          _root_.zpow_natCast, Units.val_pow_eq_pow_val] at h1
        exact h1.symm
      have hdvd := (hprim.pow_eq_one_iff_dvd (j.val - i.val)).mp hpow
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · exact Fin.ext heqv
    · have hpow : (Q : ℂ) ^ (i.val - j.val) = 1 := by
        have h1 : ((Q ^ (i.val + 1) : ℂˣ) : ℂ) * ((Q ^ (-((i.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) =
            ((Q ^ (i.val + 1) : ℂˣ) : ℂ) * ((Q ^ (-((j.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) := by
          rw [heq]
        rw [← _root_.zpow_natCast Q (i.val + 1), ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel,
          _root_.zpow_zero, Units.val_one, ← Units.val_mul, ← _root_.zpow_add,
          show ((i.val + 1 : ℕ) : ℤ) + -((j.val + 1 : ℕ) : ℤ) = ((i.val - j.val : ℕ) : ℤ) by omega,
          _root_.zpow_natCast, Units.val_pow_eq_pow_val] at h1
        exact h1.symm
      have hdvd := (hprim.pow_eq_one_iff_dvd (i.val - j.val)).mp hpow
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  have hΨ_det : Ψ.det ≠ 0 := by
    rw [hΨ_fact, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hψ₀_ne i)
      (Matrix.det_vandermonde_ne_zero_iff.mpr hvand_inj)
  have hsec :
      (1 - z • hofstadterMatrix p q 0 (Real.pi / q)) * Ψ =
        Ψ * periodicBandedSecularMatrix 2
          (fun k ↦ 1 - ((Q ^ k : ℂˣ) : ℂ))
          (fun k ↦ 1 - ((Q ^ (-(k : ℤ)) : ℂˣ) : ℂ)) q z := by
    rw [periodicBandedSecularMatrix_def, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hH_mul_Ψ]
  have hdet := congrArg Matrix.det hsec
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm Ψ.det] at hdet
  exact mul_right_cancel₀ hΨ_det hdet

/-- **Chambers--Avron--Kreft theorem (``, ``,
`OuvryPolychronakos.tex:295-303`)**: for all `p : ℤ`, `q ≥ 1` with `Nat.Coprime p.natAbs q`,
`kx ky : ℝ`, and `z : ℂ`:
`det(I_q - z H_q) = ∑_{n=0}^{⌊q/2⌋} (-1)^n Z(n) z^{2n} - 2(cos(q k_x) + cos(q k_y)) z^q`. -/
theorem det_one_sub_smul_hofstadterMatrix (p : ℤ) {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (kx ky : ℝ) (z : ℂ) :
    (1 - z • hofstadterMatrix p q kx ky).det =
      (∑ n ∈ Finset.range (q / 2 + 1),
          (-1 : ℂ) ^ n * kreftZ 2 (fun k ↦ (hofstadterSpectralFn p q k : ℂ)) q n * z ^ (2 * n)) -
        2 * (Complex.cos (q * kx) + Complex.cos (q * ky)) * z ^ q := by
  rcases Nat.lt_or_ge q 3 with hsmall | hge3
  · have hq12 : q = 1 ∨ q = 2 := by omega
    rcases hq12 with rfl | rfl
    · rw [hofstadterMatrix_one, Matrix.det_fin_one]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Nat.reduceDiv, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
        pow_zero, kreftZ_zero, mul_one, Nat.cast_one, one_mul, pow_one]
      ring
    · have hp_odd : Odd p := by
        have hndvd : ¬ 2 ∣ p.natAbs := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop.symm
        exact Int.odd_iff.mpr (by omega)
      rw [Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.isValue, ↓reduceIte, Fin.reduceEq]
      rw [hofstadterMatrix_two_of_odd hp_odd]
      have hz1 : kreftZ 2 (fun k ↦ (hofstadterSpectralFn p 2 k : ℂ)) 2 1 = 4 := by
        rw [kreftZ_succ_site 2 _ 1 0, kreftZ_succ_site 2 _ 0 0, kreftZ_zero_site, kreftZ_zero,
          zero_add, mul_one, mul_one]
        have hs1 : (hofstadterSpectralFn p 2 1 : ℂ) = 4 := by
          rw [hofstadterSpectralFn_apply_cast]
          have hQ : (hofstadterQ p 2 : ℂ) = -1 := by
            rw [hofstadterQ_val, show 2 * Real.pi * Complex.I * p / (2 : ℕ) =
              (p : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
              Complex.exp_int_mul, Complex.exp_pi_mul_I]
            exact hp_odd.neg_one_zpow
          have hQi : ((hofstadterQ p 2 ^ (-(1 : ℕ) : ℤ) : ℂˣ) : ℂ) = -1 := by
            rw [Nat.cast_one, _root_.zpow_neg_one, Units.val_inv_eq_inv_val, hQ, inv_neg, inv_one]
          simp only [pow_one, hQi, hQ]
          norm_num
        have hs2 : (hofstadterSpectralFn p 2 2 : ℂ) = 0 := by
          rw [hofstadterSpectralFn_apply_cast]
          have hQ2 : (hofstadterQ p 2 ^ 2 : ℂˣ) = 1 := hofstadterQ_pow_q p (by decide)
          simp [hQ2]
        rw [hs1, hs2, add_zero]
      rw [show 2 / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one, hz1,
        kreftZ_zero]
      have hcosx : Complex.cos ((2 : ℕ) * (kx : ℂ)) = 2 * Complex.cos kx ^ 2 - 1 := by
        rw [Nat.cast_ofNat, Complex.cos_two_mul]
      have hcosy : Complex.cos ((2 : ℕ) * (ky : ℂ)) = 2 * Complex.cos ky ^ 2 - 1 := by
        rw [Nat.cast_ofNat, Complex.cos_two_mul]
      rw [hcosx, hcosy]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      ring
  · have hpi0 :
        (1 - z • hofstadterMatrix p q 0 (Real.pi / q)).det =
          ∑ n ∈ Finset.range (q / 2 + 1),
            (-1 : ℂ) ^ n * kreftZ 2 (fun k ↦ (hofstadterSpectralFn p q k : ℂ)) q n *
              z ^ (2 * n) := by
      rw [det_one_sub_smul_hofstadter_pi_div_q hq hcop z,
        det_periodicBandedSecularMatrix_cocobis p hq z]
    have hky := det_one_sub_smul_hofstadter_add_cos_ky_eq p hge3 kx ky z
    have hswap : (1 - z • hofstadterMatrix p q kx 0).det =
        (1 - z • hofstadterMatrix p q 0 (-kx)).det := by
      simpa using det_one_sub_smul_hofstadter_swap hq hcop kx 0 z
    have hkx := det_one_sub_smul_hofstadter_add_cos_ky_eq p hge3 0 (-kx) z
    have hpi := det_one_sub_smul_hofstadter_add_cos_ky_eq p hge3 0 (Real.pi / q) z
    have hcos_pi : Complex.cos ((q : ℂ) * ((Real.pi / q : ℝ) : ℂ)) = -1 := by
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show (q : ℂ) * ((Real.pi / q : ℝ) : ℂ) = (Real.pi : ℂ) by push_cast; field_simp,
        Complex.cos_pi]
    rw [hcos_pi] at hpi
    have hcos_neg : Complex.cos ((q : ℂ) * (-kx : ℝ)) = Complex.cos ((q : ℂ) * kx) := by
      rw [Complex.ofReal_neg, mul_neg, Complex.cos_neg]
    rw [hcos_neg] at hkx
    have hfinal :
        (1 - z • hofstadterMatrix p q kx ky).det +
            2 * (Complex.cos (q * kx) + Complex.cos (q * ky)) * z ^ q =
          (1 - z • hofstadterMatrix p q 0 (Real.pi / q)).det := by
      linear_combination hky + hswap + hkx - hpi
    rw [hpi0] at hfinal
    exact eq_sub_of_add_eq hfinal

/-- Nested-sum (``) version of the Chambers--Avron--Kreft formula via `kreftZNested`. -/
theorem det_one_sub_smul_hofstadterMatrix_nested (p : ℤ) {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (kx ky : ℝ) (z : ℂ) :
    (1 - z • hofstadterMatrix p q kx ky).det =
      (∑ n ∈ Finset.range (q / 2 + 1),
          (-1 : ℂ) ^ n * kreftZNested 2 (fun k ↦ (hofstadterSpectralFn p q k : ℂ)) q n *
            z ^ (2 * n)) -
        2 * (Complex.cos (q * kx) + Complex.cos (q * ky)) * z ^ q := by
  simp_rw [← kreftZ_eq_kreftZNested]
  exact det_one_sub_smul_hofstadterMatrix p hq hcop kx ky z

/-- **Sharpness of `Nat.Coprime p.natAbs q`**: when `p = 0, q = 2`, coprimality fails,
`Tr(H_2(0, 0)) = 4 ≠ 0`, and `` fails at `kx = ky = 0, z = -1` (`5 ≠ -3`). -/
theorem chambersAvronKreft_nonCoprime_witness :
    ¬ Nat.Coprime (0 : ℤ).natAbs 2 ∧
      (hofstadterMatrix 0 2 0 0).trace = 4 ∧
      (1 - (-1 : ℂ) • hofstadterMatrix 0 2 0 0).det ≠
        (∑ n ∈ Finset.range (2 / 2 + 1),
            (-1 : ℂ) ^ n * kreftZ 2 (fun k ↦ (hofstadterSpectralFn 0 2 k : ℂ)) 2 n *
              (-1 : ℂ) ^ (2 * n)) -
          2 * (Complex.cos (2 * (0 : ℝ)) + Complex.cos (2 * (0 : ℝ))) * (-1 : ℂ) ^ 2 := by
  have hQ : (hofstadterQ 0 2 : ℂ) = 1 := by simp [hofstadterQ_val]
  have hQm1 : ((hofstadterQ 0 2 ^ (-(1 : ℕ) : ℤ) : ℂˣ) : ℂ) = 1 := by simp
  have hQ2 : ((hofstadterQ 0 2 ^ 2 : ℂˣ) : ℂ) = 1 := by simp
  have hQm2 : ((hofstadterQ 0 2 ^ (-(2 : ℕ) : ℤ) : ℂˣ) : ℂ) = 1 := by simp
  refine ⟨by decide, ?_, ?_⟩
  · rw [Matrix.trace_fin_two, hofstadterMatrix_apply, hofstadterMatrix_apply]
    simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, pow_one, ↓reduceIte,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Nat.reduceMod]
    rw [hQ, hQm1, hQ2, hQm2]
    norm_num
  · have hmat : hofstadterMatrix 0 2 0 0 = ![![2, 2], ![2, 2]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hofstadterMatrix_apply] <;> norm_num
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [hmat]
    have hs : ∀ k, (hofstadterSpectralFn 0 2 k : ℂ) = 0 := fun k ↦ by
      simp [hofstadterSpectralFn_def]
    have hz1 : kreftZ 2 (fun k ↦ (hofstadterSpectralFn 0 2 k : ℂ)) 2 1 = 0 := by
      simp [hs, kreftZ_def]
    rw [show 2 / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one, hz1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      kreftZ_zero, Complex.ofReal_zero, mul_zero, Complex.cos_zero]
    norm_num

end Papers.arxiv_2110_09394
