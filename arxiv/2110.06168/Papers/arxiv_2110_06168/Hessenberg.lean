module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.Defs

import Mathlib.LinearAlgebra.Lagrange

/-!
# Principal Hessenberg Matrices, Fundamental Solutions, and TV-ARMA Representations

Algebraic foundations for TV-ARMA models over a commutative ring `R` (specializing to `ℝ` and
`Ω → ℝ`): principal Hessenberg matrices (`principalMatrix`, `principalDet`) and recurrences;
Widom's Toeplitz formula; fundamental solutions (`fundamentalSol`, `fundamentalMatrix`, linear
independence), `homSol`, `parSol`, `maHessenbergCoeff`, `obsMaHessenbergCoeff`, and the four-part
explicit TV-ARMA($p, q$) representation; dual MA Hessenbergian (`maPrincipalMatrix`,
`maPrincipalDet`, `arMaHessenbergCoeff`); and companion matrix form (`companionMatrix`,
`companionProd`, state-space iteration, and entrywise identification with `fundamentalSol`).

## Main declarations (in `Papers.arxiv_2110_06168`)

- `principalMatrix`, `principalDet`, `principalDet_forward_rec`, `principalDet_backward_rec`,
  `homRec_unique`, `eq_principalDet_of_homRec`, `abs_arCoeff_le_of_abs_principalDet_le`,
  `abs_arCoeff_le_of_sum_abs_principalDet_le`, `principalDet_const_eq_widom`.
- `fundamentalSol`, `fundamentalSol_rec`, `linearIndependent_fundamentalSol`, `fundamentalMatrix`,
  `det_fundamentalMatrix_eq_fundamentalSol`, `homSol`, `parSol`, `eq_homSol_add_parSol`.
- `maHessenbergCoeff`, `obsMaHessenbergCoeff`, `sum_principalDet_mul_ma_eq`, `arma_explicit_rep`,
  `arma_explicit_rep_pred`, `arma_greens_rep`, `arma_explicit_rep_pi`,
  `arma_explicit_rep_eventually`.
- `maPrincipalMatrix`, `maPrincipalDet`, `arMaHessenbergCoeff`, `sum_maPrincipalDet_mul_ar_eq`.
- `stateVec`, `e0Vec`, `companionMatrix`, `companionProd`,
  `stateVec_eq_companionMatrix_mulVec_add`, `stateVec_eq_companionProd_mulVec_add_sum`,
  `companionProd_apply_eq_fundamentalSol`.

## Source correspondence & errata

Corresponds to `TimeVarying_Sept21.tex` (arXiv:2110.06168v1):
Sections 2.2 (`TVAR(P)1`, `ksi`, `Initial values`, `HOMOGEN`, `ex. Widom's formula`, `Toeplitz`),
3.1–3.3 (`Unified homogeneous solution`, `Exdef:xi^m1`, `PARTICULAR SOLUION`, `KSIq`, `KSIsq`,
`PROPDECOMP`, `TheoGenSol`, `TVAR(p)SOL1`, `CORk=1`, `Green's function representation`), 6.1
(`Theta`), and 7.1 (`STVAR`, `COMPFORM`, `COMPMATR`, `GSCOMPFORM`). Two source typos in v1:
(1) in $\mathbf{C}_{t,s}$ (Section 7.1, line 1016), entry $(2,1)$ reads $\xi^{(1)}(t-1, s-1)$ for
$\xi^{(1)}(t-1, s)$ (line 1024 has $\xi^{(m)}(t - n, s)$); (2) in $\mathbf{\Theta}(t, s)$ (Section
6.1, line 825), $-\theta_{q-1}(t-1)$ is printed without its minus sign as $\theta_{q-1}(t-1)$.
-/

@[expose] public section

namespace Papers.arxiv_2110_06168
open scoped BigOperators Matrix

/-! ### 1. Principal Hessenberg Matrix and Principal Determinant -/

section PrincipalMatrix
variable {R : Type*} [Zero R] [One R] [Neg R]

/-- The banded lower-Hessenberg principal matrix $\mathbf{\Phi}_{t,s}$ of order $(t - s)_+$
associated with autoregressive coefficients `φ m r` ($1 \le m \le p$). -/
def principalMatrix (p : ℕ) (φ : ℕ → ℤ → R) (t s : ℤ) :
    Matrix (Fin (t - s).toNat) (Fin (t - s).toNat) R :=
  Matrix.of fun i j ↦
    if (j : ℕ) = (i : ℕ) + 1 then -1
    else if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) + 1 ≤ p then
      φ ((i : ℕ) - (j : ℕ) + 1) (s + 1 + (i : ℕ))
    else 0
/-- Definitional formula for `principalMatrix`. -/
theorem principalMatrix_def (p : ℕ) (φ : ℕ → ℤ → R) (t s : ℤ) :
    principalMatrix p φ t s = Matrix.of fun i j : Fin (t - s).toNat ↦
      if (j : ℕ) = (i : ℕ) + 1 then -1
      else if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) + 1 ≤ p then
        φ ((i : ℕ) - (j : ℕ) + 1) (s + 1 + (i : ℕ))
      else 0 := rfl
@[simp, grind =]
theorem principalMatrix_apply (p : ℕ) (φ : ℕ → ℤ → R) (t s : ℤ) (i j : Fin (t - s).toNat) :
    principalMatrix p φ t s i j =
      if (j : ℕ) = (i : ℕ) + 1 then -1
      else if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) + 1 ≤ p then
        φ ((i : ℕ) - (j : ℕ) + 1) (s + 1 + (i : ℕ))
      else 0 := rfl
/-- Congruence of `principalMatrix` when coefficients agree on `1 ≤ m ≤ p` and `s + 1 ≤ r ≤ t`. -/
theorem principalMatrix_congr {p : ℕ} {φ₁ φ₂ : ℕ → ℤ → R} {t s : ℤ}
    (h : ∀ m ∈ Finset.Icc 1 p, ∀ r ∈ Finset.Icc (s + 1) t, φ₁ m r = φ₂ m r) :
    principalMatrix p φ₁ t s = principalMatrix p φ₂ t s := by
  ext i j; simp only [principalMatrix_apply]; split_ifs with _ h2
  · rfl
  · refine h _ (Finset.mem_Icc.mpr ⟨by omega, h2.2⟩) _ (Finset.mem_Icc.mpr ⟨by omega, ?_⟩)
    have hi : (i : ℕ) < (t - s).toNat := i.isLt; omega
  · rfl
end PrincipalMatrix

section PrincipalMatrixRing
variable {R : Type*} [Ring R] {S : Type*} [Ring S]
@[simp, grind =]
theorem map_principalMatrix (f : R →+* S) (p : ℕ) (φ : ℕ → ℤ → R) (t s : ℤ) :
    (principalMatrix p φ t s).map f = principalMatrix p (fun m r ↦ f (φ m r)) t s := by
  ext i j; simp only [Matrix.map_apply, principalMatrix_apply]; split_ifs <;> simp
end PrincipalMatrixRing

section PrincipalDet
variable {R : Type*} [CommRing R]
private def hessMat (p : ℕ) (φ : ℕ → ℤ → R) (s : ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (j : ℕ) = (i : ℕ) + 1 then -1
    else if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) + 1 ≤ p then
      φ ((i : ℕ) - (j : ℕ) + 1) (s + 1 + (i : ℕ))
    else 0
private lemma hessMat_eq_principalMatrix (p : ℕ) (φ : ℕ → ℤ → R) (t s : ℤ) :
    hessMat p φ s (t - s).toNat = principalMatrix p φ t s := rfl
/-- The principal determinant $\xi(t, s)$: `1` for `t = s`, `0` for `t < s`, and
`det (principalMatrix p φ t s)` for `s < t`. -/
noncomputable def principalDet (p : ℕ) (φ : ℕ → ℤ → R) (t s : ℤ) : R :=
  if t < s then 0 else (principalMatrix p φ t s).det
/-- Definitional formula for `principalDet`. -/
theorem principalDet_def (p : ℕ) (φ : ℕ → ℤ → R) (t s : ℤ) :
    principalDet p φ t s = if t < s then 0 else (principalMatrix p φ t s).det := rfl
@[simp, grind =]
theorem principalDet_self (p : ℕ) (φ : ℕ → ℤ → R) (s : ℤ) : principalDet p φ s s = 1 := by
  rw [principalDet_def]; simp only [lt_irrefl, ↓reduceIte]
  exact Matrix.det_eq_one_of_card_eq_zero (by simp)
@[simp, grind =]
theorem principalDet_of_lt (p : ℕ) (φ : ℕ → ℤ → R) {t s : ℤ} (h : t < s) :
    principalDet p φ t s = 0 := by
  rw [principalDet_def]; exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)
/-- Explicit determinant representation of `principalDet` when `s ≤ t`. -/
theorem principalDet_eq_det_of_le (p : ℕ) (φ : ℕ → ℤ → R) {t s : ℤ} (h : s ≤ t) :
    principalDet p φ t s = (principalMatrix p φ t s).det := by
  rw [principalDet_def]; exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt_of_ge h hlt)
@[simp, grind =]
theorem map_principalDet {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ)
    (φ : ℕ → ℤ → R) (t s : ℤ) :
    f (principalDet p φ t s) = principalDet p (fun m r ↦ f (φ m r)) t s := by
  rw [principalDet_def, principalDet_def]; split_ifs
  · exact map_zero f
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, map_principalMatrix]
/-- Congruence of `principalDet` when coefficients agree on `1 ≤ m ≤ p` and `s + 1 ≤ r ≤ t`. -/
theorem principalDet_congr {p : ℕ} {φ₁ φ₂ : ℕ → ℤ → R} {t s : ℤ}
    (h : ∀ m ∈ Finset.Icc 1 p, ∀ r ∈ Finset.Icc (s + 1) t, φ₁ m r = φ₂ m r) :
    principalDet p φ₁ t s = principalDet p φ₂ t s := by
  by_cases hlt : t < s
  · simp [principalDet_of_lt _ _ hlt]
  · rw [principalDet_eq_det_of_le _ _ (not_lt.mp hlt),
      principalDet_eq_det_of_le _ _ (not_lt.mp hlt), principalMatrix_congr h]
/-- Time-shift invariance of `principalDet`. -/
theorem principalDet_shift (p : ℕ) (φ : ℕ → ℤ → R) (t s d : ℤ) :
    principalDet p (fun m r ↦ φ m (r + d)) t s = principalDet p φ (t + d) (s + d) := by
  rw [principalDet_def, principalDet_def]
  by_cases hlt : t < s
  · simp [hlt, show t + d < s + d by omega]
  · have hge : ¬ t + d < s + d := by omega
    simp only [hlt, ↓reduceIte, hge]
    let e : Fin (t + d - (s + d)).toNat ≃ Fin (t - s).toNat := finCongr (by congr 1; omega)
    rw [← Matrix.det_submatrix_equiv_self e.symm]; congr 1; ext i j
    have hi : ((e.symm i : Fin _) : ℕ) = (i : ℕ) := rfl
    have hj : ((e.symm j : Fin _) : ℕ) = (j : ℕ) := rfl
    simp only [Matrix.submatrix_apply, principalMatrix_apply]; rw [hi, hj]
    split_ifs <;> first | rfl | exact congrArg₂ (φ · ·) rfl (by ring)
private lemma hessMat_det_eq_principalDet {p : ℕ} {φ : ℕ → ℤ → R} {t s : ℤ}
    (h : s ≤ t) {n : ℕ} (hn : n = (t - s).toNat) :
    (hessMat p φ s n).det = principalDet p φ t s := by
  subst hn; rw [principalDet_eq_det_of_le _ _ h, hessMat_eq_principalMatrix]
private def finLtEquiv {k : ℕ} (j : Fin (k + 1)) :
    Fin (j : ℕ) ≃ {a : Fin k // (a : ℕ) < (j : ℕ)} :=
  ⟨fun x ↦ ⟨⟨x.1, Nat.lt_of_lt_of_le x.isLt (Nat.le_of_lt_succ j.isLt)⟩, x.isLt⟩,
    fun a ↦ ⟨a.1.1, a.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
private def finGeEquiv {k : ℕ} (j : Fin (k + 1)) :
    Fin (k - (j : ℕ)) ≃ {a : Fin k // ¬ (a : ℕ) < (j : ℕ)} :=
  ⟨fun x ↦ ⟨⟨(j : ℕ) + x.1, by omega⟩, by simp⟩,
    fun a ↦ ⟨a.1.1 - (j : ℕ), by have := a.1.isLt; have := a.2; omega⟩,
    fun x ↦ Fin.ext (by simp), fun a ↦ Subtype.ext (Fin.ext (by have := a.2; simp; omega))⟩
private lemma det_lowerTri_negOne {n : ℕ} (B : Matrix (Fin n) (Fin n) R)
    (htri : B.IsLowerTriangular) (hdiag : ∀ x : Fin n, B x x = -1) : B.det = (-1 : R) ^ n := by
  rw [Matrix.det_of_isLowerTriangular B htri]; simp [hdiag]
private lemma hessMat_det_succ_forward (p : ℕ) (φ : ℕ → ℤ → R) (s : ℤ) (k : ℕ) :
    (hessMat p φ s (k + 1)).det = ∑ j : Fin (k + 1),
      (if k - (j : ℕ) + 1 ≤ p then φ (k - (j : ℕ) + 1) (s + 1 + (k : ℤ)) else 0) *
        (hessMat p φ s (j : ℕ)).det := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) R := hessMat p φ s (k + 1)
  rw [Matrix.det_succ_row M (Fin.last k)]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrow : M (Fin.last k) j =
      if k - (j : ℕ) + 1 ≤ p then φ (k - (j : ℕ) + 1) (s + 1 + (k : ℤ)) else 0 := by
    have hjne : (j : ℕ) ≠ k + 1 := by omega
    simp [M, hessMat, hjne, Fin.le_last j]
  let N : Matrix (Fin k) (Fin k) R := M.submatrix (Fin.last k).succAbove j.succAbove
  have hcol_ge : ∀ b : Fin k, ¬ (b : ℕ) < (j : ℕ) → (j.succAbove b : ℕ) = (b : ℕ) + 1 :=
    fun b hb ↦ by rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (Nat.le_of_not_lt hb)),
      Fin.val_succ]
  have hN_block : N.det = (N.toSquareBlockProp (fun a : Fin k ↦ (a : ℕ) < (j : ℕ))).det *
      (N.toSquareBlockProp (fun a : Fin k ↦ ¬ (a : ℕ) < (j : ℕ))).det := by
    refine Matrix.twoBlockTriangular_det' N _ fun a _ b hb ↦ ?_
    simp only [N, Matrix.submatrix_apply, M, hessMat, Matrix.of_apply, Fin.succAbove_last,
      Fin.val_castSucc, hcol_ge b hb]; split_ifs <;> first | rfl | omega
  have hdet1 : (N.toSquareBlockProp (fun a : Fin k ↦ (a : ℕ) < (j : ℕ))).det =
      (hessMat p φ s (j : ℕ)).det := by
    rw [← Matrix.det_submatrix_equiv_self (finLtEquiv j)]; congr 1; ext a b
    have hcol : (j.succAbove (finLtEquiv j b).1 : ℕ) = (b : ℕ) := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [finLtEquiv]))]; rfl
    simp only [Matrix.submatrix_apply, Matrix.toSquareBlockProp_def, N, M, hessMat,
      Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc, hcol]; rfl
  have hdet2 : (N.toSquareBlockProp (fun a : Fin k ↦ ¬ (a : ℕ) < (j : ℕ))).det =
      (-1 : R) ^ (k - (j : ℕ)) := by
    rw [← Matrix.det_submatrix_equiv_self (finGeEquiv j)]
    refine det_lowerTri_negOne _ (fun a b hab ↦ ?_) (fun x ↦ ?_)
    · have hab' : ((finGeEquiv j a).1 : ℕ) < ((finGeEquiv j b).1 : ℕ) := by
        dsimp [finGeEquiv]; have : (a : ℕ) < (b : ℕ) := hab; omega
      simp only [Matrix.submatrix_apply, Matrix.toSquareBlockProp_def, N, M, hessMat,
        Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc,
        hcol_ge (finGeEquiv j b).1 (finGeEquiv j b).2]
      split_ifs <;> first | rfl | omega
    · simp only [Matrix.submatrix_apply, Matrix.toSquareBlockProp_def, N, M, hessMat,
        Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc,
        hcol_ge (finGeEquiv j x).1 (finGeEquiv j x).2, ↓reduceIte]
  have hsign : (-1 : R) ^ ((Fin.last k : ℕ) + (j : ℕ)) * (-1 : R) ^ (k - (j : ℕ)) = 1 := by
    have hjle : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    rw [Fin.val_last, ← pow_add, show k + (j : ℕ) + (k - (j : ℕ)) = 2 * k by omega, pow_mul]; simp
  rw [hrow, hN_block, hdet1, hdet2, show (-1 : R) ^ ((Fin.last k : ℕ) + (j : ℕ)) *
    (if k - (j : ℕ) + 1 ≤ p then φ (k - (j : ℕ) + 1) (s + 1 + (k : ℤ)) else 0) *
    ((hessMat p φ s (j : ℕ)).det * (-1 : R) ^ (k - (j : ℕ))) =
    ((-1 : R) ^ ((Fin.last k : ℕ) + (j : ℕ)) * (-1 : R) ^ (k - (j : ℕ))) *
      ((if k - (j : ℕ) + 1 ≤ p then φ (k - (j : ℕ) + 1) (s + 1 + (k : ℤ)) else 0) *
        (hessMat p φ s (j : ℕ)).det) by ring, hsign, one_mul]
private lemma hessMat_det_replaceColZero (p : ℕ) (φ : ℕ → ℤ → R) (s : ℤ) (k : ℕ)
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (hcols : ∀ i : Fin (k + 1), ∀ j : Fin k, A i j.succ = hessMat p φ s (k + 1) i j.succ) :
    A.det = ∑ i : Fin (k + 1), A i 0 * (hessMat p φ (s + 1 + (i : ℤ)) (k - (i : ℕ))).det := by
  rw [Matrix.det_succ_column_zero A]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show A.submatrix i.succAbove Fin.succ =
    (hessMat p φ s (k + 1)).submatrix i.succAbove Fin.succ from by ext a b; exact hcols _ b]
  let N : Matrix (Fin k) (Fin k) R := (hessMat p φ s (k + 1)).submatrix i.succAbove Fin.succ
  have hrow_lt : ∀ a : Fin k, (a : ℕ) < (i : ℕ) → (i.succAbove a : ℕ) = (a : ℕ) := fun a ha ↦ by
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr ha)]; rfl
  have hN_block : N.det = (N.toSquareBlockProp (fun a : Fin k ↦ (a : ℕ) < (i : ℕ))).det *
      (N.toSquareBlockProp (fun a : Fin k ↦ ¬ (a : ℕ) < (i : ℕ))).det := by
    refine Matrix.twoBlockTriangular_det' N _ fun a ha b _ ↦ ?_
    simp only [N, Matrix.submatrix_apply, hessMat, Matrix.of_apply, hrow_lt a ha, Fin.val_succ]
    split_ifs <;> first | rfl | omega
  have hdet1 : (N.toSquareBlockProp (fun a : Fin k ↦ (a : ℕ) < (i : ℕ))).det =
      (-1 : R) ^ (i : ℕ) := by
    rw [← Matrix.det_submatrix_equiv_self (finLtEquiv i)]
    refine det_lowerTri_negOne _ (fun a b hab ↦ ?_) (fun x ↦ ?_)
    · have hab' : ((finLtEquiv i a).1 : ℕ) < ((finLtEquiv i b).1 : ℕ) := by
        dsimp [finLtEquiv]; exact hab
      simp only [Matrix.submatrix_apply, Matrix.toSquareBlockProp_def, N, hessMat, Matrix.of_apply,
        hrow_lt (finLtEquiv i a).1 (finLtEquiv i a).2, Fin.val_succ]
      split_ifs <;> first | rfl | omega
    · simp only [Matrix.submatrix_apply, Matrix.toSquareBlockProp_def, N, hessMat, Matrix.of_apply,
        hrow_lt (finLtEquiv i x).1 (finLtEquiv i x).2, Fin.val_succ, ↓reduceIte]
  have hdet2 : (N.toSquareBlockProp (fun a : Fin k ↦ ¬ (a : ℕ) < (i : ℕ))).det =
      (hessMat p φ (s + 1 + (i : ℤ)) (k - (i : ℕ))).det := by
    rw [← Matrix.det_submatrix_equiv_self (finGeEquiv i)]; congr 1; ext a b
    have hrow : (i.succAbove (finGeEquiv i a).1 : ℕ) = (i : ℕ) + (a : ℕ) + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [finGeEquiv])),
        Fin.val_succ]; simp [finGeEquiv]
    have hcol : ((finGeEquiv i b).1.succ : ℕ) = (i : ℕ) + (b : ℕ) + 1 := rfl
    simp only [Matrix.submatrix_apply, Matrix.toSquareBlockProp_def, Matrix.of_apply, N, hessMat,
      hrow, hcol]
    split_ifs <;> first | rfl | (exfalso; omega) |
      exact congrArg₂ (φ · ·) (by omega) (by push_cast; ring)
  have hsign : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [hN_block, hdet1, hdet2, show (-1 : R) ^ (i : ℕ) * A i 0 *
    ((-1 : R) ^ (i : ℕ) * (hessMat p φ (s + 1 + (i : ℤ)) (k - (i : ℕ))).det) =
    ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ)) *
      (A i 0 * (hessMat p φ (s + 1 + (i : ℤ)) (k - (i : ℕ))).det) by ring, hsign, one_mul]

private lemma sum_fin_eq_sum_Icc {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ j : Fin n, f ((j : ℕ) + 1)) = ∑ m ∈ Finset.Icc 1 n, f m := by
  rcases n with _ | n
  · simp
  · exact Finset.sum_nbij' (fun j : Fin (n + 1) ↦ (j : ℕ) + 1) (fun m ↦ ⟨min n (m - 1), by omega⟩)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ Fin.ext (by simp; omega))
      (fun m hm ↦ by have := Finset.mem_Icc.mp hm; simp; omega) (fun _ _ ↦ rfl)

private lemma sum_Icc_ite_le_eq (p k : ℕ) (f : ℕ → R)
    (hzero : ∀ m, min p (k + 1) < m → m ≤ p → f m = 0) :
    (∑ m ∈ Finset.Icc 1 (k + 1), if m ≤ p then f m else 0) = ∑ m ∈ Finset.Icc 1 p, f m := by
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right p (k + 1)))
      (f := fun m ↦ if m ≤ p then f m else 0) (fun m hm hnot ↦ by
        simp only [Finset.mem_Icc, not_and, not_le] at hm hnot
        exact ite_eq_right_iff.mpr fun _ ↦ False.elim (by have := hnot hm.1; omega)),
    Finset.sum_congr rfl (fun m hm ↦ ite_eq_left_iff.mpr fun h ↦
      False.elim (h (le_trans (Finset.mem_Icc.mp hm).2 (min_le_left _ _)))),
    Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left p (k + 1))) (f := f)
      (fun m hm hnot ↦ by
        simp only [Finset.mem_Icc, not_and, not_le] at hm hnot; exact hzero m (hnot hm.1) hm.2)]

/-- **Forward recurrence in `t`** for `principalDet`: for `s < t`,
$\xi(t, s) = \sum_{m=1}^p \phi_m(t)\, \xi(t - m, s)$. -/
theorem principalDet_forward_rec (p : ℕ) (φ : ℕ → ℤ → R) {t s : ℤ} (hst : s < t) :
    principalDet p φ t s = ∑ m ∈ Finset.Icc 1 p, φ m t * principalDet p φ (t - m) s := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (t - s).toNat = k + 1 := ⟨(t - s).toNat - 1, by omega⟩
  have ht : t = s + 1 + (k : ℤ) := by omega
  rw [← hessMat_det_eq_principalDet hst.le hk.symm, hessMat_det_succ_forward]
  have hrange : (∑ j : Fin (k + 1),
        (if k - (j : ℕ) + 1 ≤ p then φ (k - (j : ℕ) + 1) (s + 1 + (k : ℤ)) else 0) *
          (hessMat p φ s (j : ℕ)).det) =
      ∑ m ∈ Finset.Icc 1 (k + 1), if m ≤ p then φ m t * principalDet p φ (t - m) s else 0 := by
    refine Finset.sum_nbij' (fun j : Fin (k + 1) ↦ k + 1 - (j : ℕ))
      (fun m ↦ ⟨k + 1 - max 1 m, by omega⟩)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ Fin.ext (by simp; omega))
      (fun m hm ↦ by have := Finset.mem_Icc.mp hm; simp; omega) (fun j _ ↦ ?_)
    have hsub := hessMat_det_eq_principalDet (p := p) (φ := φ)
      (t := t - ((k + 1 - (j : ℕ) : ℕ) : ℤ)) (s := s) (by omega) (n := (j : ℕ)) (by omega)
    rw [show k - (j : ℕ) + 1 = k + 1 - (j : ℕ) by omega, ← ht, hsub]; split_ifs <;> simp
  rw [hrange]
  exact sum_Icc_ite_le_eq p k (fun m ↦ φ m t * principalDet p φ (t - m) s) fun m hm _ ↦ by
    rw [principalDet_of_lt _ _ (by omega), mul_zero]

/-- **Backward recurrence in `s`** for `principalDet`: for `s < t`,
$\xi(t, s) = \sum_{m=1}^p \phi_m(s + m)\, \xi(t, s + m)$. -/
theorem principalDet_backward_rec (p : ℕ) (φ : ℕ → ℤ → R) {t s : ℤ} (hst : s < t) :
    principalDet p φ t s = ∑ m ∈ Finset.Icc 1 p, φ m (s + m) * principalDet p φ t (s + m) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (t - s).toNat = k + 1 := ⟨(t - s).toNat - 1, by omega⟩
  rw [← hessMat_det_eq_principalDet hst.le hk.symm,
    hessMat_det_replaceColZero p φ s k (hessMat p φ s (k + 1)) (fun _ _ ↦ rfl)]
  have hrew : (∑ i : Fin (k + 1),
        hessMat p φ s (k + 1) i 0 * (hessMat p φ (s + 1 + (i : ℤ)) (k - (i : ℕ))).det) =
      ∑ i : Fin (k + 1), if (i : ℕ) + 1 ≤ p then
        φ ((i : ℕ) + 1) (s + (((i : ℕ) + 1 : ℕ) : ℤ)) *
          principalDet p φ t (s + (((i : ℕ) + 1 : ℕ) : ℤ)) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; have h0 : (0 : ℕ) ≠ (i : ℕ) + 1 := by omega
    have hcol : hessMat p φ s (k + 1) i 0 =
        if (i : ℕ) + 1 ≤ p then φ ((i : ℕ) + 1) (s + (((i : ℕ) + 1 : ℕ) : ℤ)) else 0 := by
      simp only [hessMat, Matrix.of_apply, Fin.val_zero, h0, ↓reduceIte, Nat.zero_le, tsub_zero,
        true_and]
      split_ifs <;> first | rfl | exact congrArg₂ (φ · ·) rfl (by push_cast; ring)
    rw [show s + 1 + (i : ℤ) = s + (((i : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring, hcol,
      hessMat_det_eq_principalDet (t := t) (by omega) (by omega)]; split_ifs <;> simp
  rw [hrew, sum_fin_eq_sum_Icc (k + 1)
    (fun m ↦ if m ≤ p then φ m (s + m) * principalDet p φ t (s + m) else 0)]
  exact sum_Icc_ite_le_eq p k (fun m ↦ φ m (s + m) * principalDet p φ t (s + m)) fun m hm _ ↦ by
    rw [principalDet_of_lt _ _ (by omega), mul_zero]
@[simp, grind =]
theorem principalDet_one_step (p : ℕ) (φ : ℕ → ℤ → R) (s : ℤ) :
    principalDet p φ (s + 1) s = if 1 ≤ p then φ 1 (s + 1) else 0 := by
  rw [principalDet_forward_rec p φ (lt_add_one s)]
  by_cases hp : 1 ≤ p
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp)), Finset.sum_eq_single 1
      (fun m hm hm1 ↦ by
        have := (Finset.mem_Icc.mp hm).1; rw [principalDet_of_lt _ _ (by omega), mul_zero])
      (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨le_rfl, hp⟩)))]; simp
  · have hp0 : p = 0 := by omega
    subst hp0; simp
/-- Pure AR(1) specialization of `principalDet`: $\xi(t, s) = \prod_{r=s+1}^t \phi_1(r)$. -/
theorem principalDet_arOne (φ : ℕ → ℤ → R) {t s : ℤ} (hst : s ≤ t) :
    principalDet 1 φ t s = ∏ r ∈ Finset.Icc (s + 1) t, φ 1 r := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t = s + k := ⟨(t - s).toNat, by omega⟩; subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [principalDet_forward_rec 1 φ (by omega), Finset.Icc_self, Finset.sum_singleton,
      show s + ((k + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = s + (k : ℤ) by push_cast; ring, ih (by omega),
      show Finset.Icc (s + 1) (s + ((k + 1 : ℕ) : ℤ)) =
        insert (s + ((k + 1 : ℕ) : ℤ)) (Finset.Icc (s + 1) (s + (k : ℤ))) from by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp)]
private lemma rec_unique_Icc {p : ℕ} {φ : ℕ → ℤ → R} {v y₁ y₂ : ℤ → R} {s T : ℤ}
    (hinit : ∀ r ∈ Finset.Icc (s + 1 - (p : ℤ)) s, y₁ r = y₂ r)
    (hrec₁ : ∀ t ∈ Finset.Icc (s + 1) T, y₁ t = (∑ m ∈ Finset.Icc 1 p, φ m t * y₁ (t - m)) + v t)
    (hrec₂ : ∀ t ∈ Finset.Icc (s + 1) T, y₂ t = (∑ m ∈ Finset.Icc 1 p, φ m t * y₂ (t - m)) + v t) :
    ∀ t ∈ Finset.Icc (s + 1 - (p : ℤ)) T, y₁ t = y₂ t := by
  intro t ht; obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht; clear ht
  by_cases hle : t ≤ s
  · exact hinit t (Finset.mem_Icc.mpr ⟨ht1, hle⟩)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, t = s + k := ⟨(t - s).toNat, by omega⟩; subst hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [Nat.cast_zero, add_zero]; exact hinit s (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      · have hmem : s + (k : ℤ) ∈ Finset.Icc (s + 1) T := Finset.mem_Icc.mpr ⟨by omega, ht2⟩
        rw [hrec₁ _ hmem, hrec₂ _ hmem]; congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
        obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm; congr 1
        by_cases hsub : s + (k : ℤ) - (m : ℤ) ≤ s
        · exact hinit _ (Finset.mem_Icc.mpr ⟨by omega, hsub⟩)
        · have hm_lt : m < k := by omega
          have h1 : s + 1 - (p : ℤ) ≤ s + ((k - m : ℕ) : ℤ) := by
            rw [Nat.cast_sub hm_lt.le]; omega
          have h2 : s + ((k - m : ℕ) : ℤ) ≤ T := by rw [Nat.cast_sub hm_lt.le]; omega
          rw [show s + (k : ℤ) - (m : ℤ) = s + ((k - m : ℕ) : ℤ) by omega]
          exact ih (k - m) (by omega) h1 h2 (by rw [Nat.cast_sub hm_lt.le]; omega)
/-- **Uniqueness of homogeneous TV-LDE(`p`) solutions** on `{t : ℤ | s + 1 - p ≤ t}` given
agreement on `[s + 1 - p, s]`. -/
theorem homRec_unique {p : ℕ} {φ : ℕ → ℤ → R} {s : ℤ} {y₁ y₂ : ℤ → R}
    (hinit : ∀ r ∈ Finset.Icc (s + 1 - (p : ℤ)) s, y₁ r = y₂ r)
    (hrec₁ : ∀ t, s < t → y₁ t = ∑ m ∈ Finset.Icc 1 p, φ m t * y₁ (t - m))
    (hrec₂ : ∀ t, s < t → y₂ t = ∑ m ∈ Finset.Icc 1 p, φ m t * y₂ (t - m)) :
    ∀ t, s + 1 - (p : ℤ) ≤ t → y₁ t = y₂ t :=
  fun t ht ↦ rec_unique_Icc (v := 0) hinit
    (fun r hr ↦ by rw [hrec₁ r (Finset.mem_Icc.mp hr).1, Pi.zero_apply, add_zero])
    (fun r hr ↦ by rw [hrec₂ r (Finset.mem_Icc.mp hr).1, Pi.zero_apply, add_zero])
    t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)
/-- Identification of `principalDet p φ t s` as the unique homogeneous solution on
`{t : ℤ | s + 1 - p ≤ t}` satisfying `y s = 1` and `y r = 0` on `[s + 1 - p, s - 1]`. -/
theorem eq_principalDet_of_homRec {p : ℕ} {φ : ℕ → ℤ → R} {s : ℤ} {y : ℤ → R}
    (hs : y s = 1) (hzero : ∀ r, s + 1 - (p : ℤ) ≤ r → r < s → y r = 0)
    (hrec : ∀ t, s < t → y t = ∑ m ∈ Finset.Icc 1 p, φ m t * y (t - m)) :
    ∀ t, s + 1 - (p : ℤ) ≤ t → y t = principalDet p φ t s := by
  refine homRec_unique (φ := φ) (s := s) ?_ hrec (fun t ht ↦ principalDet_forward_rec p φ ht)
  intro r hr; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  rcases eq_or_lt_of_le hr2 with rfl | hlt
  · simp [hs]
  · simp [hzero r hr1 hlt, principalDet_of_lt _ _ hlt]
end PrincipalDet

section CoeffRecovery
/-- Exact algebraic recovery of `φ m t` from `principalDet` (`1 ≤ m ≤ p`). -/
theorem arCoeff_eq_principalDet_sub {R : Type*} [CommRing R] (p : ℕ) (φ : ℕ → ℤ → R)
    (t : ℤ) {m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p) :
    φ m t = principalDet p φ t (t - m) -
      ∑ j ∈ Finset.Ico 1 m, φ j t * principalDet p φ (t - j) (t - m) := by
  have hrec := principalDet_forward_rec p φ (t := t) (s := t - m) (by omega)
  have hIcc : (∑ j ∈ Finset.Icc 1 m, φ j t * principalDet p φ (t - j) (t - m)) =
      ∑ j ∈ Finset.Icc 1 p, φ j t * principalDet p φ (t - j) (t - m) :=
    Finset.sum_subset (Finset.Icc_subset_Icc_right hmp) fun j hj hnot ↦ by
      simp only [Finset.mem_Icc, not_and, not_le] at hj hnot
      rw [principalDet_of_lt _ _ (by have := hnot hj.1; omega), mul_zero]
  rw [← hIcc, ← Finset.insert_right_Ico hm1, Finset.sum_insert Finset.right_notMem_Ico,
    principalDet_self, mul_one, add_comm] at hrec; rw [hrec]; ring
/-- **Real-valued AR coefficient recovery bound**: if `|principalDet p φ t (t - k)| ≤ C` for all
`t : ℤ` and `1 ≤ k ≤ p`, then `|φ m t| ≤ C * (1 + C) ^ (m - 1)` for all `1 ≤ m ≤ p` and `t : ℤ`.
-/
theorem abs_arCoeff_le_of_abs_principalDet_le {p : ℕ} {φ : ℕ → ℤ → ℝ} {C : ℝ}
    (hC : ∀ t : ℤ, ∀ k : ℕ, 1 ≤ k → k ≤ p → |principalDet p φ t (t - k)| ≤ C) :
    ∀ m : ℕ, 1 ≤ m → m ≤ p → ∀ t : ℤ, |φ m t| ≤ C * (1 + C) ^ (m - 1) := by
  intro m hm1 hmp
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 1 le_rfl (le_trans hm1 hmp))
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t
    have hstep : |principalDet p φ t (t - m) -
          ∑ j ∈ Finset.Ico 1 m, φ j t * principalDet p φ (t - j) (t - m)| ≤
        C + ∑ j ∈ Finset.Ico 1 m, |φ j t| * C := by
      refine (abs_sub _ _).trans (add_le_add (hC t m hm1 hmp)
        ((Finset.abs_sum_le_sum_abs _ (Finset.Ico 1 m)).trans (Finset.sum_le_sum fun j hj ↦ ?_)))
      obtain ⟨_, hjm⟩ := Finset.mem_Ico.mp hj; rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [show t - (m : ℤ) = (t - (j : ℤ)) - ((m - j : ℕ) : ℤ) by have := le_of_lt hjm; omega]
      exact hC (t - j) (m - j) (by omega) (by omega)
    have hsum : (∑ j ∈ Finset.Ico 1 m, |φ j t| * C) ≤
        (∑ j ∈ Finset.Ico 1 m, C * (1 + C) ^ (j - 1)) * C := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j hj ↦ by
        obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
        exact mul_le_mul_of_nonneg_right (ih j hjm hj1 (le_trans (le_of_lt hjm) hmp) t) hC0
    have htel : (∑ j ∈ Finset.Ico 1 m, C * (1 + C) ^ (j - 1)) = (1 + C) ^ (m - 1) - 1 := by
      rw [show (∑ j ∈ Finset.Ico 1 m, C * (1 + C) ^ (j - 1)) =
          ∑ k ∈ Finset.range (m - 1), ((1 + C) ^ (k + 1) - (1 + C) ^ k) from
        Finset.sum_nbij' (fun j ↦ j - 1) (fun k ↦ k + 1)
          (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
          (fun k hk ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
          (fun j hj ↦ by have := Finset.mem_Ico.mp hj; omega) (fun _ _ ↦ by omega) fun j hj ↦ by
            obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by
              have := (Finset.mem_Ico.mp hj).1; omega)
            subst hj'; simp [pow_succ]; ring,
        Finset.sum_range_sub (fun k ↦ (1 + C) ^ k) (m - 1), pow_zero]
    calc |φ m t|
      _ = |principalDet p φ t (t - m) -
            ∑ j ∈ Finset.Ico 1 m, φ j t * principalDet p φ (t - j) (t - m)| := by
          rw [arCoeff_eq_principalDet_sub p φ t hm1 hmp]
      _ ≤ C + ∑ j ∈ Finset.Ico 1 m, |φ j t| * C := hstep
      _ ≤ C + ((1 + C) ^ (m - 1) - 1) * C := add_le_add_right (htel ▸ hsum) C
      _ = C * (1 + C) ^ (m - 1) := by ring
/-- Uniform AR coefficient bound deduced from bounded partial sums of `|principalDet p φ t r|`
on `r ∈ [t - p, t]`. -/
theorem abs_arCoeff_le_of_sum_abs_principalDet_le {p : ℕ} {φ : ℕ → ℤ → ℝ} {C : ℝ}
    (hsum : ∀ t : ℤ, ∑ r ∈ Finset.Icc (t - (p : ℤ)) t, |principalDet p φ t r| ≤ C) :
    ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, |φ m t| ≤ C * (1 + C) ^ (p - 1) := by
  intro m hm t; obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
  have hC : ∀ u : ℤ, ∀ k : ℕ, 1 ≤ k → k ≤ p → |principalDet p φ u (u - k)| ≤ C :=
    fun u k hk1 hkp ↦ le_trans (Finset.single_le_sum (f := fun r ↦ |principalDet p φ u r|)
      (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : u - (k : ℤ) ∈ Finset.Icc (u - (p : ℤ)) u))
      (hsum u)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC t 1 le_rfl (le_trans hm1 hmp))
  exact (abs_arCoeff_le_of_abs_principalDet_le hC m hm1 hmp t).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le_sub_right hmp 1)) hC0)
end CoeffRecovery

/-! ### 2. Widom's Toeplitz Determinant Formula -/

section Widom

private lemma coeff_prod_X_sub_C_eq_coeff_prod_one_sub_C_mul_X {R : Type*} [CommRing R]
    {ι : Type*} (s : Finset ι) (lam : ι → R) :
    ∀ r ≤ s.card,
      (∏ j ∈ s, (Polynomial.X - Polynomial.C (lam j))).coeff (s.card - r) =
        (∏ j ∈ s, (1 - Polynomial.C (lam j) * Polynomial.X)).coeff r := by
  classical
  induction s using Finset.induction with
  | empty => intro r hr; obtain rfl : r = 0 := Nat.le_zero.mp hr; simp
  | @insert a s ha ih =>
    intro r hr; rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    set P : Polynomial R := ∏ j ∈ s, (Polynomial.X - Polynomial.C (lam j))
    set Q : Polynomial R := ∏ j ∈ s, (1 - Polynomial.C (lam j) * Polynomial.X)
    have hPdeg : P.natDegree ≤ s.card := (Polynomial.natDegree_prod_le s _).trans
      ((Finset.sum_le_sum fun j _ ↦ (Polynomial.natDegree_sub_le _ _).trans
        (max_le Polynomial.natDegree_X_le (by simp))).trans (by simp))
    have hQdeg : Q.natDegree ≤ s.card := (Polynomial.natDegree_prod_le s _).trans
      ((Finset.sum_le_sum fun j _ ↦ (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))).trans (by simp))
    have hlhs : ∀ d, ((Polynomial.X - Polynomial.C (lam a)) * P).coeff d =
        (Polynomial.X * P).coeff d - lam a * P.coeff d := fun d ↦ by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hrhs : ∀ d, ((1 - Polynomial.C (lam a) * Polynomial.X) * Q).coeff d =
        Q.coeff d - lam a * (Polynomial.X * Q).coeff d := fun d ↦ by
      rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
    rcases r with _ | r
    · rw [Nat.sub_zero, hlhs, hrhs, Polynomial.coeff_X_mul_zero, mul_zero, sub_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg (Nat.lt_succ_self _)),
        mul_zero, sub_zero, Polynomial.coeff_X_mul, ← ih 0 (Nat.zero_le _), Nat.sub_zero]
    · have hrs : r ≤ s.card := by rw [Finset.card_insert_of_notMem ha] at hr; omega
      rw [Nat.succ_sub_succ_eq_sub, hlhs, hrhs, Polynomial.coeff_X_mul]
      rcases eq_or_lt_of_le hrs with rfl | hlt
      · rw [Nat.sub_self,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg (Nat.lt_succ_self _)),
          zero_sub, Polynomial.coeff_X_mul_zero, zero_sub]
        have hbase : P.coeff 0 = Q.coeff s.card := by simpa [Nat.sub_self] using ih s.card le_rfl
        rw [hbase]
      · have hsub : s.card - r = (s.card - (r + 1)) + 1 := by omega
        rw [hsub, Polynomial.coeff_X_mul, ← hsub, ih (r + 1) hlt, ih r hrs]
private lemma reciprocal_charpoly_eq_prod {K : Type*} [Field K] {p : ℕ} (c : ℕ → K)
    (lam : Fin p → K)
    (hfac : (1 : Polynomial K) - ∑ m ∈ Finset.Icc 1 p, Polynomial.C (c m) * Polynomial.X ^ m =
      ∏ m : Fin p, (1 - Polynomial.C (lam m) * Polynomial.X)) :
    Polynomial.X ^ p - ∑ m ∈ Finset.Icc 1 p, Polynomial.C (c m) * Polynomial.X ^ (p - m) =
      ∏ m : Fin p, (Polynomial.X - Polynomial.C (lam m)) := by
  set P : Polynomial K := ∏ m : Fin p, (Polynomial.X - Polynomial.C (lam m))
  set Q : Polynomial K := ∏ m : Fin p, (1 - Polynomial.C (lam m) * Polynomial.X)
  have hc_coeff : ∀ m ∈ Finset.Icc 1 p, Q.coeff m = -c m := fun m hm ↦ by
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    rw [← hfac, Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right_iff.mpr (fun _ ↦ by omega),
      zero_sub, Polynomial.finsetSum_coeff]; congr 1
    rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [hkm.symm]) (fun h ↦ False.elim (h hm))]
    simp
  have hPmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hPdeg : P.natDegree = p := by
    rw [Polynomial.natDegree_prod_of_monic (h := fun _ _ ↦ Polynomial.monic_X_sub_C _)]; simp
  ext n; rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rcases lt_trichotomy n p with hlt | hnp | hgt
  · rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), zero_sub, Finset.sum_eq_single (p - n)
      (fun m hm _ ↦ ite_eq_right_iff.mpr fun _ ↦ by
        exfalso; have := (Finset.mem_Icc.mp hm).2; omega)
      (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))]
    have hcp : P.coeff n = Q.coeff (p - n) := by
      have := coeff_prod_X_sub_C_eq_coeff_prod_one_sub_C_mul_X
        Finset.univ lam (p - n) (by simp)
      simpa [P, Q, Nat.sub_sub_self hlt.le] using this
    rw [Nat.sub_sub_self hlt.le, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      ← neg_eq_iff_eq_neg.mpr (hc_coeff (p - n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)),
      ← hcp, neg_neg]
  · subst hnp; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      Finset.sum_eq_zero (fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hm; exfalso; omega), sub_zero, ← hPdeg]
    exact hPmonic.coeff_natDegree.symm
  · rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), Finset.sum_eq_zero (fun m hm ↦
      ite_eq_right_iff.mpr fun h ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hm; exfalso; omega), sub_zero]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPdeg]; exact hgt)).symm
private lemma sum_pow_div_prod_sub_eq {K : Type*} [Field K] {p : ℕ} (lam : Fin p → K)
    (hinj : Function.Injective lam) {d : ℕ} (hd : d < p) :
    (∑ m : Fin p, lam m ^ d / ∏ n ∈ Finset.univ.erase m, (lam m - lam n)) =
      if d = p - 1 then 1 else 0 := by
  have hlag := Lagrange.coeff_eq_sum (s := Finset.univ) (v := lam) hinj.injOn
    (P := (Polynomial.X : Polynomial K) ^ d) (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (Polynomial.degree_X_pow_le d) (WithBot.coe_lt_coe.mpr hd))
  simp only [Finset.card_univ, Fintype.card_fin, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.coeff_X_pow] at hlag; rw [← hlag]; split_ifs <;> first | rfl | (exfalso; omega)
/-- Shift-invariance of `principalDet` for time-invariant coefficients. -/
theorem principalDet_const_eq {R : Type*} [CommRing R] (p : ℕ) (c : ℕ → R) (s k : ℤ) :
    principalDet p (fun m _ ↦ c m) (s + k) s = principalDet p (fun m _ ↦ c m) k 0 := by
  simpa [add_comm] using (principalDet_shift p (fun m _ ↦ c m) k 0 s).symm
/-- **Widom's determinant formula** for time-invariant AR($p$) coefficients over a field `K`: if
$1 - \sum_{m=1}^p c_m B^m = \prod_{m=1}^p (1 - \lambda_m B)$ with distinct $\lambda_m$, then for
all $s \in \mathbb{Z}$ and $k \in \mathbb{N}$, $\xi(s + k, s)$ equals
$\sum_{m : \mathrm{Fin}\,p} \lambda_m^{k+p-1} / \prod_{n \neq m} (\lambda_m - \lambda_n)$. -/
theorem principalDet_const_eq_widom {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p) (c : ℕ → K)
    (lam : Fin p → K) (hinj : Function.Injective lam)
    (hfac : (1 : Polynomial K) - ∑ m ∈ Finset.Icc 1 p, Polynomial.C (c m) * Polynomial.X ^ m =
      ∏ m : Fin p, (1 - Polynomial.C (lam m) * Polynomial.X)) (s : ℤ) (k : ℕ) :
    principalDet p (fun m _ ↦ c m) (s + k) s =
      ∑ m : Fin p, lam m ^ (k + p - 1) / ∏ n ∈ Finset.univ.erase m, (lam m - lam n) := by
  rw [principalDet_const_eq]
  let w : ℤ → K := fun z ↦ if z + (p : ℤ) - 1 < 0 then 0 else
    ∑ m : Fin p, lam m ^ (z + (p : ℤ) - 1).toNat / ∏ n ∈ Finset.univ.erase m, (lam m - lam n)
  have hrec_root : ∀ m : Fin p, lam m ^ p = ∑ j ∈ Finset.Icc 1 p, c j * lam m ^ (p - j) := by
    intro m
    have heval := congrArg (Polynomial.eval (lam m)) (reciprocal_charpoly_eq_prod c lam hfac)
    rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ m) (by simp),
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ← Polynomial.coe_evalRingHom, map_sum] at heval
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at heval; exact sub_eq_zero.mp heval
  have hw_init : ∀ r ∈ Finset.Icc (0 + 1 - (p : ℤ)) 0,
      principalDet p (fun m _ ↦ c m) r 0 = w r := by
    intro r hr; obtain ⟨_, hr2⟩ := Finset.mem_Icc.mp hr; dsimp [w]
    rw [ite_eq_right_iff.mpr (fun _ ↦ by omega),
      sum_pow_div_prod_sub_eq lam hinj (d := (r + (p : ℤ) - 1).toNat) (by omega)]
    rcases eq_or_lt_of_le hr2 with rfl | hlt
    · simp
    · rw [principalDet_of_lt _ _ hlt, ite_eq_right_iff.mpr (fun _ ↦ by omega)]
  have hw_rec : ∀ t : ℤ, 0 < t → w t = ∑ m ∈ Finset.Icc 1 p, c m * w (t - m) := by
    intro t ht; dsimp [w]; rw [ite_eq_right_iff.mpr (fun _ ↦ by omega)]
    have hrhs : ∀ m ∈ Finset.Icc 1 p, c m * (if t - (m : ℤ) + (p : ℤ) - 1 < 0 then 0 else
          ∑ i : Fin p, lam i ^ (t - (m : ℤ) + (p : ℤ) - 1).toNat /
            ∏ n ∈ Finset.univ.erase i, (lam i - lam n)) =
        ∑ i : Fin p, (c m * lam i ^ (t + (p : ℤ) - 1 - m).toNat) /
          ∏ n ∈ Finset.univ.erase i, (lam i - lam n) := by
      intro m hm; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hm
      rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_div_assoc', show (t - (m : ℤ) + (p : ℤ) - 1).toNat =
          (t + (p : ℤ) - 1 - m).toNat by congr 1; ring]
    rw [Finset.sum_congr rfl hrhs, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]; congr 1
    rw [show (t + (p : ℤ) - 1).toNat = (t - 1).toNat + p by omega, pow_add, hrec_root i,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hm
    rw [show (t + (p : ℤ) - 1 - m).toNat = (t - 1).toNat + (p - m) by omega, pow_add]; ring
  rw [homRec_unique (φ := fun m _ ↦ c m) (s := 0) hw_init
    (fun t ht ↦ principalDet_forward_rec p (fun m _ ↦ c m) ht) hw_rec (k : ℤ) (by omega)]
  dsimp [w]; rw [ite_eq_right_iff.mpr (fun _ ↦ by omega),
    show ((k : ℤ) + (p : ℤ) - 1).toNat = k + p - 1 by omega]
end Widom

/-! ### 3. Fundamental Solutions, Homogeneous and Particular Solutions, and Theorem 1 -/

section FundamentalSolutions
variable {R : Type*} [CommRing R]

/-- The $m$-th fundamental solution $\xi^{(m)}(t, s)$ ($1 \le m \le p$): $\delta_{t, s+1-m}$ for
$t \le s$ and $\sum_{r=1}^{p+1-m} \phi_{m-1+r}(s+r)\, \xi(t, s+r)$ for $s < t$. -/
noncomputable def fundamentalSol (p : ℕ) (φ : ℕ → ℤ → R) (m : ℕ) (t s : ℤ) : R :=
  if t ≤ s then (if t = s + 1 - (m : ℤ) then 1 else 0)
  else ∑ r ∈ Finset.Icc 1 (p + 1 - m), φ (m - 1 + r) (s + r) * principalDet p φ t (s + r)
/-- Definitional formula for `fundamentalSol`. -/
theorem fundamentalSol_def (p : ℕ) (φ : ℕ → ℤ → R) (m : ℕ) (t s : ℤ) :
    fundamentalSol p φ m t s =
      if t ≤ s then (if t = s + 1 - (m : ℤ) then 1 else 0)
      else ∑ r ∈ Finset.Icc 1 (p + 1 - m), φ (m - 1 + r) (s + r) * principalDet p φ t (s + r) :=
  rfl
/-- Evaluation of `fundamentalSol` on the initial window `t ≤ s`. -/
theorem fundamentalSol_of_le (p : ℕ) (φ : ℕ → ℤ → R) (m : ℕ) {t s : ℤ} (h : t ≤ s) :
    fundamentalSol p φ m t s = if t = s + 1 - (m : ℤ) then 1 else 0 := by
  rw [fundamentalSol_def]; exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)
/-- Evaluation of `fundamentalSol` strictly after `s`. -/
theorem fundamentalSol_of_lt (p : ℕ) (φ : ℕ → ℤ → R) (m : ℕ) {t s : ℤ} (h : s < t) :
    fundamentalSol p φ m t s =
      ∑ r ∈ Finset.Icc 1 (p + 1 - m), φ (m - 1 + r) (s + r) * principalDet p φ t (s + r) := by
  rw [fundamentalSol_def]; exact ite_eq_right_iff.mpr fun hle ↦ False.elim (not_le_of_gt h hle)
@[simp, grind =]
theorem fundamentalSol_one (p : ℕ) (φ : ℕ → ℤ → R) (t s : ℤ) :
    fundamentalSol p φ 1 t s = principalDet p φ t s := by
  by_cases hle : t ≤ s
  · rw [fundamentalSol_of_le p φ 1 hle]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · rw [principalDet_of_lt _ _ hlt, ite_eq_right_iff.mpr (fun _ ↦ by omega)]
  · have hlt : s < t := not_le.mp hle
    rw [fundamentalSol_of_lt p φ 1 hlt, principalDet_backward_rec p φ hlt]; simp
/-- One-step value of `fundamentalSol`: $\xi^{(m)}(t, t - 1) = \phi_m(t)$ for $1 \le m \le p$. -/
theorem fundamentalSol_pred {p : ℕ} (φ : ℕ → ℤ → R) {m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p)
    (t : ℤ) : fundamentalSol p φ m t (t - 1) = φ m t := by
  rw [fundamentalSol_of_lt p φ m (sub_one_lt t), Finset.sum_eq_single 1
    (fun r hr _ ↦ by
      have := (Finset.mem_Icc.mp hr).1; rw [principalDet_of_lt _ _ (by omega), mul_zero])
    (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)))]
  simp [Nat.sub_add_cancel hm1]
@[simp, grind =]
theorem map_fundamentalSol {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ)
    (φ : ℕ → ℤ → R) (m : ℕ) (t s : ℤ) :
    f (fundamentalSol p φ m t s) = fundamentalSol p (fun j r ↦ f (φ j r)) m t s := by
  rw [fundamentalSol_def, fundamentalSol_def]; split_ifs <;> simp

/-- **Homogeneous recurrence for `fundamentalSol`**: for `1 ≤ m ≤ p` and `s < t`,
$\xi^{(m)}(t, s) = \sum_{j=1}^p \phi_j(t)\, \xi^{(m)}(t - j, s)$. -/
theorem fundamentalSol_rec {p : ℕ} (φ : ℕ → ℤ → R) {m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p)
    {t s : ℤ} (hst : s < t) :
    fundamentalSol p φ m t s =
      ∑ j ∈ Finset.Icc 1 p, φ j t * fundamentalSol p φ m (t - j) s := by
  have h1 : ∀ r ∈ Finset.Icc 1 (p + 1 - m),
      φ (m - 1 + r) (s + r) * principalDet p φ t (s + r) =
        (if t = s + r then φ (m - 1 + r) t else 0) + ∑ j ∈ Finset.Icc 1 p,
          φ j t * (φ (m - 1 + r) (s + r) * principalDet p φ (t - j) (s + r)) := by
    intro r _; rcases lt_trichotomy (s + (r : ℤ)) t with hlt | heq | hgt
    · rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), zero_add, principalDet_forward_rec p φ hlt,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [← heq, principalDet_self, mul_one, ite_eq_left_iff.mpr (fun _ ↦ by omega),
        Finset.sum_eq_zero (fun j hj ↦ by
          rw [principalDet_of_lt _ _ (by have := (Finset.mem_Icc.mp hj).1; omega),
            mul_zero, mul_zero]), add_zero]
    · rw [principalDet_of_lt _ _ hgt, mul_zero, ite_eq_right_iff.mpr (fun _ ↦ by omega), zero_add]
      exact (Finset.sum_eq_zero fun j hj ↦ by
        rw [principalDet_of_lt _ _ (by have := (Finset.mem_Icc.mp hj).1; omega),
          mul_zero, mul_zero]).symm
  rw [fundamentalSol_of_lt p φ m hst, Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_comm]
  have htermA : (∑ r ∈ Finset.Icc 1 (p + 1 - m), if t = s + r then φ (m - 1 + r) t else 0) =
      ∑ j ∈ Finset.Icc 1 p,
        φ j t * (if t - j ≤ s then (if t - j = s + 1 - m then 1 else 0) else 0) := by
    by_cases hle : t - s ≤ (p + 1 - m : ℤ)
    · rw [Finset.sum_eq_single (t - s).toNat
          (fun r _ hr ↦ ite_eq_right_iff.mpr fun _ ↦ False.elim (hr (by omega)))
          (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))),
        Finset.sum_eq_single (m - 1 + (t - s).toNat)
          (fun j _ hj ↦ by split_ifs <;> first | (exfalso; apply hj; omega) | exact mul_zero _)
          (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))]
      rw [ite_eq_left_iff.mpr (fun _ ↦ by omega), ite_eq_left_iff.mpr (fun _ ↦ by omega),
        ite_eq_left_iff.mpr (fun _ ↦ by omega), mul_one]
    · rw [Finset.sum_eq_zero (fun r hr ↦ ite_eq_right_iff.mpr fun _ ↦ by
          exfalso; have := (Finset.mem_Icc.mp hr).2; omega),
        Finset.sum_eq_zero (fun j hj ↦ by
          have := (Finset.mem_Icc.mp hj).2
          split_ifs <;> first | (exfalso; omega) | exact mul_zero _)]
  have htermB : (∑ j ∈ Finset.Icc 1 p, ∑ r ∈ Finset.Icc 1 (p + 1 - m),
        φ j t * (φ (m - 1 + r) (s + r) * principalDet p φ (t - j) (s + r))) =
      ∑ j ∈ Finset.Icc 1 p, φ j t * (if t - j ≤ s then 0 else
        ∑ r ∈ Finset.Icc 1 (p + 1 - m),
          φ (m - 1 + r) (s + r) * principalDet p φ (t - j) (s + r)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.mul_sum]; split_ifs
    · rw [Finset.sum_eq_zero (fun r hr ↦ by
        rw [principalDet_of_lt _ _ (by have := (Finset.mem_Icc.mp hr).1; omega), mul_zero]),
        mul_zero]
    · rfl
  rw [htermA, htermB, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [fundamentalSol_def]; split_ifs <;> ring
/-- **Linear independence of the fundamental solution basis** on `{t : ℤ // s + 1 - p ≤ t}`. -/
theorem linearIndependent_fundamentalSol_on (p : ℕ) (φ : ℕ → ℤ → R) (s : ℤ) :
    LinearIndependent R (fun m : Fin p ↦ fun t : {t : ℤ // s + 1 - (p : ℤ) ≤ t} ↦
      fundamentalSol p φ ((m : ℕ) + 1) t.1 s) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hval := congrFun hc ⟨s + 1 - (((j : ℕ) + 1 : ℕ) : ℤ), by have := j.isLt; omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single j
    (fun m _ hm ↦ by rw [fundamentalSol_of_le _ _ _ (by omega),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hm (Fin.ext (by omega)))), mul_zero])
    (fun h ↦ False.elim (h (Finset.mem_univ j))),
    fundamentalSol_of_le _ _ _ (by omega), ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
    mul_one] at hval; exact hval
/-- **Linear independence of the fundamental solution basis** on `ℤ`. -/
theorem linearIndependent_fundamentalSol (p : ℕ) (φ : ℕ → ℤ → R) (s : ℤ) :
    LinearIndependent R (fun m : Fin p ↦ fun t : ℤ ↦ fundamentalSol p φ ((m : ℕ) + 1) t s) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hc' : ∑ m : Fin p, c m • (fun t : {t : ℤ // s + 1 - (p : ℤ) ≤ t} ↦
      fundamentalSol p φ ((m : ℕ) + 1) t.1 s) = 0 := by
    ext ⟨t, _⟩; simpa [Finset.sum_apply] using congrFun hc t
  exact (Fintype.linearIndependent_iff.mp (linearIndependent_fundamentalSol_on p φ s)) c hc' j

/-- The single banded lower-Hessenberg matrix whose determinant equals $\xi^{(m)}(t, s)$ for
$s < t$ and $1 \le m \le p$, obtained from `principalMatrix p φ t s` by replacing column `0`. -/
def fundamentalMatrix {S : Type*} [Zero S] [One S] [Neg S]
    (p : ℕ) (φ : ℕ → ℤ → S) (m : ℕ) (t s : ℤ) :
    Matrix (Fin (t - s).toNat) (Fin (t - s).toNat) S :=
  Matrix.of fun i j ↦
    if (j : ℕ) = 0 then
      if 1 ≤ m ∧ (i : ℕ) + m ≤ p then φ (m + (i : ℕ)) (s + 1 + (i : ℕ)) else 0
    else principalMatrix p φ t s i j
/-- Definitional formula for `fundamentalMatrix`. -/
theorem fundamentalMatrix_def {S : Type*} [Zero S] [One S] [Neg S]
    (p : ℕ) (φ : ℕ → ℤ → S) (m : ℕ) (t s : ℤ) :
    fundamentalMatrix p φ m t s = Matrix.of fun i j : Fin (t - s).toNat ↦
      if (j : ℕ) = 0 then
        if 1 ≤ m ∧ (i : ℕ) + m ≤ p then φ (m + (i : ℕ)) (s + 1 + (i : ℕ)) else 0
      else principalMatrix p φ t s i j := rfl
@[simp, grind =]
theorem fundamentalMatrix_apply {S : Type*} [Zero S] [One S] [Neg S]
    (p : ℕ) (φ : ℕ → ℤ → S) (m : ℕ) (t s : ℤ) (i j : Fin (t - s).toNat) :
    fundamentalMatrix p φ m t s i j =
      if (j : ℕ) = 0 then
        if 1 ≤ m ∧ (i : ℕ) + m ≤ p then φ (m + (i : ℕ)) (s + 1 + (i : ℕ)) else 0
      else principalMatrix p φ t s i j := rfl

/-- Single-Hessenbergian representation of `fundamentalSol`: for $s < t$ and $1 \le m$,
$\det(\mathrm{fundamentalMatrix}\,p\,\phi\,m\,t\,s) = \xi^{(m)}(t, s)$. -/
theorem det_fundamentalMatrix_eq_fundamentalSol {p : ℕ} (φ : ℕ → ℤ → R) {m : ℕ} (hm1 : 1 ≤ m)
    {t s : ℤ} (hst : s < t) : (fundamentalMatrix p φ m t s).det = fundamentalSol p φ m t s := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (t - s).toNat = k + 1 := ⟨(t - s).toNat - 1, by omega⟩
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    (fundamentalMatrix p φ m t s).submatrix (finCongr hk.symm) (finCongr hk.symm)
  have hcols : ∀ i : Fin (k + 1), ∀ j : Fin k, A i j.succ = hessMat p φ s (k + 1) i j.succ :=
    fun i j ↦ by
      simp only [A, Matrix.submatrix_apply, fundamentalMatrix_apply]
      have h0 : ((finCongr hk.symm j.succ : Fin _) : ℕ) ≠ 0 := by simp
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h0 h))]; rfl
  rw [← Matrix.det_submatrix_equiv_self (finCongr hk.symm) _,
    hessMat_det_replaceColZero p φ s k A hcols, fundamentalSol_of_lt p φ m hst]
  have hrew : (∑ i : Fin (k + 1), A i 0 * (hessMat p φ (s + 1 + (i : ℤ)) (k - (i : ℕ))).det) =
      ∑ i : Fin (k + 1), if (i : ℕ) + 1 ≤ p + 1 - m then
        φ (m - 1 + ((i : ℕ) + 1)) (s + (((i : ℕ) + 1 : ℕ) : ℤ)) *
          principalDet p φ t (s + (((i : ℕ) + 1 : ℕ) : ℤ)) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : ((finCongr hk.symm (0 : Fin (k + 1)) : Fin _) : ℕ) = 0 := rfl
    have hi : ((finCongr hk.symm i : Fin _) : ℕ) = (i : ℕ) := rfl
    have hcol : A i 0 = if (i : ℕ) + 1 ≤ p + 1 - m then
        φ (m - 1 + ((i : ℕ) + 1)) (s + (((i : ℕ) + 1 : ℕ) : ℤ)) else 0 := by
      simp only [A, Matrix.submatrix_apply, fundamentalMatrix_apply]; rw [h0, hi]
      split_ifs <;> first | rfl | (exfalso; omega) |
        exact congrArg₂ (φ · ·) (by omega) (by push_cast; ring)
    rw [show s + 1 + (i : ℤ) = s + (((i : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring, hcol,
      hessMat_det_eq_principalDet (t := t) (by omega) (by omega)]; split_ifs <;> simp
  rw [hrew, sum_fin_eq_sum_Icc (k + 1) (fun r ↦ if r ≤ p + 1 - m then
    φ (m - 1 + r) (s + r) * principalDet p φ t (s + r) else 0)]
  exact sum_Icc_ite_le_eq (p + 1 - m) k
    (fun r ↦ φ (m - 1 + r) (s + r) * principalDet p φ t (s + r)) fun r hr _ ↦ by
      rw [principalDet_of_lt _ _ (by omega), mul_zero]
/-- Homogeneous solution $y_{t,s}^{\mathrm{hom}} = \sum_{m=1}^p \xi^{(m)}(t, s)\, y_{s+1-m}$
generated by initial values $\{y_{s+1-p}, \dots, y_s\}$. -/
noncomputable def homSol (p : ℕ) (φ : ℕ → ℤ → R) (y : ℤ → R) (t s : ℤ) : R :=
  ∑ m ∈ Finset.Icc 1 p, fundamentalSol p φ m t s * y (s + 1 - m)
/-- Definitional formula for `homSol`. -/
theorem homSol_def (p : ℕ) (φ : ℕ → ℤ → R) (y : ℤ → R) (t s : ℤ) :
    homSol p φ y t s = ∑ m ∈ Finset.Icc 1 p, fundamentalSol p φ m t s * y (s + 1 - m) := rfl
@[simp, grind =]
theorem map_homSol {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ)
    (φ : ℕ → ℤ → R) (y : ℤ → R) (t s : ℤ) :
    f (homSol p φ y t s) = homSol p (fun m r ↦ f (φ m r)) (fun r ↦ f (y r)) t s := by
  simp [homSol_def]
/-- Expanded double-sum form of `homSol` in terms of `principalDet` for `s < t`. -/
theorem homSol_eq_double_sum (p : ℕ) (φ : ℕ → ℤ → R) (y : ℤ → R) {t s : ℤ} (hst : s < t) :
    homSol p φ y t s = ∑ m ∈ Finset.Icc 1 p, ∑ r ∈ Finset.Icc 1 (p + 1 - m),
      φ (m - 1 + r) (s + r) * principalDet p φ t (s + r) * y (s + 1 - m) := by
  rw [homSol_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [fundamentalSol_of_lt p φ m hst, Finset.sum_mul]
/-- Agreement of `homSol p φ y t s` with `y t` on the initial window `s + 1 - p ≤ t ≤ s`. -/
theorem homSol_of_le (p : ℕ) (φ : ℕ → ℤ → R) (y : ℤ → R) {t s : ℤ}
    (ht1 : s + 1 - (p : ℤ) ≤ t) (ht2 : t ≤ s) : homSol p φ y t s = y t := by
  rw [homSol_def, Finset.sum_eq_single (s + 1 - t).toNat
    (fun m _ hm ↦ by rw [fundamentalSol_of_le _ _ _ ht2,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hm (by omega))), zero_mul])
    (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))),
    fundamentalSol_of_le _ _ _ ht2, ite_eq_left_iff.mpr (fun _ ↦ by omega), one_mul]
  congr 1; omega
/-- Homogeneous recurrence satisfied by `homSol` for all `s < t`. -/
theorem homSol_rec (p : ℕ) (φ : ℕ → ℤ → R) (y : ℤ → R) {t s : ℤ} (hst : s < t) :
    homSol p φ y t s = ∑ j ∈ Finset.Icc 1 p, φ j t * homSol p φ y (t - j) s := by
  simp_rw [homSol_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
  rw [fundamentalSol_rec φ hm1 hmp hst, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
/-- One-step value of `homSol`: `homSol p φ y t (t - 1) = ∑ m ∈ Finset.Icc 1 p, φ m t * y (t - m)`.
-/
theorem homSol_pred (p : ℕ) (φ : ℕ → ℤ → R) (y : ℤ → R) (t : ℤ) :
    homSol p φ y t (t - 1) = ∑ m ∈ Finset.Icc 1 p, φ m t * y (t - m) := by
  rw [homSol_def]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm; rw [fundamentalSol_pred φ hm1 hmp t]; congr 2; ring
/-- Particular solution $y_{t,s}^{\mathrm{par}} = \sum_{r=s+1}^t \xi(t, r)\, v_r$ of the
nonhomogeneous TV-LDE($p$) with forcing term `v` and zero initial values on `[s + 1 - p, s]`. -/
noncomputable def parSol (p : ℕ) (φ : ℕ → ℤ → R) (v : ℤ → R) (t s : ℤ) : R :=
  ∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * v r
/-- Definitional formula for `parSol`. -/
theorem parSol_def (p : ℕ) (φ : ℕ → ℤ → R) (v : ℤ → R) (t s : ℤ) :
    parSol p φ v t s = ∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * v r := rfl
@[simp, grind =]
theorem map_parSol {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ)
    (φ : ℕ → ℤ → R) (v : ℤ → R) (t s : ℤ) :
    f (parSol p φ v t s) = parSol p (fun m r ↦ f (φ m r)) (fun r ↦ f (v r)) t s := by
  simp [parSol_def]
@[simp, grind =]
theorem parSol_of_le (p : ℕ) (φ : ℕ → ℤ → R) (v : ℤ → R) {t s : ℤ} (h : t ≤ s) :
    parSol p φ v t s = 0 := by rw [parSol_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
@[simp, grind =]
theorem parSol_pred (p : ℕ) (φ : ℕ → ℤ → R) (v : ℤ → R) (t : ℤ) :
    parSol p φ v t (t - 1) = v t := by
  rw [parSol_def, show t - 1 + 1 = t by ring, Finset.Icc_self, Finset.sum_singleton,
    principalDet_self, one_mul]
/-- Nonhomogeneous recurrence satisfied by `parSol` for all `s < t`. -/
theorem parSol_rec (p : ℕ) (φ : ℕ → ℤ → R) (v : ℤ → R) {t s : ℤ} (hst : s < t) :
    parSol p φ v t s = (∑ m ∈ Finset.Icc 1 p, φ m t * parSol p φ v (t - m) s) + v t := by
  have hsplit : Finset.Icc (s + 1) t = insert t (Finset.Icc (s + 1) (t - 1)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [parSol_def, hsplit, Finset.sum_insert (by simp), principalDet_self, one_mul,
    add_comm (v t)]; congr 1
  have hrew : (∑ r ∈ Finset.Icc (s + 1) (t - 1), principalDet p φ t r * v r) =
      ∑ r ∈ Finset.Icc (s + 1) (t - 1),
        ∑ m ∈ Finset.Icc 1 p, φ m t * (principalDet p φ (t - m) r * v r) :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [principalDet_forward_rec p φ (by have := (Finset.mem_Icc.mp hr).2; omega),
        Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hrew, Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := (Finset.mem_Icc.mp hm).1
  rw [parSol_def, Finset.mul_sum]; rcases le_or_gt (t - (m : ℤ)) s with hle | hlt
  · rw [Finset.Icc_eq_empty (a := s + 1) (b := t - (m : ℤ)) (by omega), Finset.sum_empty]
    exact Finset.sum_eq_zero fun r hr ↦ by
      rw [principalDet_of_lt _ _ (by have := (Finset.mem_Icc.mp hr).1; omega), zero_mul, mul_zero]
  · symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnot ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hr hnot
    rw [principalDet_of_lt _ _ (by have := hnot hr.1; omega), zero_mul, mul_zero]
/-- Finite-horizon decomposition of a TV-LDE($p$) solution `y` on `[s + 1 - p, T]` into
homogeneous plus particular solution. -/
theorem eq_homSol_add_parSol_Icc {p : ℕ} {φ : ℕ → ℤ → R} {v y : ℤ → R} {s T : ℤ}
    (hy : ∀ r ∈ Finset.Icc (s + 1) T, y r = (∑ m ∈ Finset.Icc 1 p, φ m r * y (r - m)) + v r) :
    ∀ t ∈ Finset.Icc (s + 1 - (p : ℤ)) T, y t = homSol p φ y t s + parSol p φ v t s := by
  refine rec_unique_Icc (p := p) (φ := φ) (v := v)
    (y₂ := fun t ↦ homSol p φ y t s + parSol p φ v t s) ?_ hy (fun t ht ↦ ?_)
  · intro r hr; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    rw [homSol_of_le p φ y hr1 hr2, parSol_of_le p φ v hr2, add_zero]
  · have hst : s < t := (Finset.mem_Icc.mp ht).1
    rw [homSol_rec p φ y hst, parSol_rec p φ v hst, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
/-- Decomposition of any TV-LDE($p$) solution `y` into homogeneous plus particular solution for
all `t ≥ s + 1 - p`. -/
theorem eq_homSol_add_parSol {p : ℕ} {φ : ℕ → ℤ → R} {v y : ℤ → R} {s : ℤ}
    (hy : ∀ t, s < t → y t = (∑ m ∈ Finset.Icc 1 p, φ m t * y (t - m)) + v t) :
    ∀ t, s + 1 - (p : ℤ) ≤ t → y t = homSol p φ y t s + parSol p φ v t s :=
  fun t ht ↦ eq_homSol_add_parSol_Icc (fun r hr ↦ hy r (Finset.mem_Icc.mp hr).1) t
    (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)

/-- The banded Hessenbergian moving-average coefficient
$\xi_q(t, r) = \xi(t, r) + \sum_{l=1}^q \xi(t, r + l)\, \theta_l(r + l)$. -/
noncomputable def maHessenbergCoeff (p q : ℕ) (φ θ : ℕ → ℤ → R) (t r : ℤ) : R :=
  principalDet p φ t r + ∑ l ∈ Finset.Icc 1 q, principalDet p φ t (r + l) * θ l (r + l)
/-- Definitional formula for `maHessenbergCoeff`. -/
theorem maHessenbergCoeff_def (p q : ℕ) (φ θ : ℕ → ℤ → R) (t r : ℤ) :
    maHessenbergCoeff p q φ θ t r =
      principalDet p φ t r + ∑ l ∈ Finset.Icc 1 q, principalDet p φ t (r + l) * θ l (r + l) := rfl
@[simp, grind =]
theorem maHessenbergCoeff_self (p q : ℕ) (φ θ : ℕ → ℤ → R) (t : ℤ) :
    maHessenbergCoeff p q φ θ t t = 1 := by
  rw [maHessenbergCoeff_def, principalDet_self, Finset.sum_eq_zero, add_zero]
  intro l hl; rw [principalDet_of_lt _ _ (by have := (Finset.mem_Icc.mp hl).1; omega), zero_mul]
@[simp, grind =]
theorem maHessenbergCoeff_of_lt (p q : ℕ) (φ θ : ℕ → ℤ → R) {t r : ℤ} (h : t < r) :
    maHessenbergCoeff p q φ θ t r = 0 := by
  rw [maHessenbergCoeff_def, principalDet_of_lt _ _ h, Finset.sum_eq_zero, add_zero]
  intro l hl; rw [principalDet_of_lt _ _ (by have := (Finset.mem_Icc.mp hl).1; omega), zero_mul]
@[simp, grind =]
theorem maHessenbergCoeff_zero_ma (p : ℕ) (φ θ : ℕ → ℤ → R) (t r : ℤ) :
    maHessenbergCoeff p 0 φ θ t r = principalDet p φ t r := by simp [maHessenbergCoeff_def]
@[simp, grind =]
theorem map_maHessenbergCoeff {S : Type*} [CommRing S] (f : R →+* S) (p q : ℕ)
    (φ θ : ℕ → ℤ → R) (t r : ℤ) :
    f (maHessenbergCoeff p q φ θ t r) =
      maHessenbergCoeff p q (fun m k ↦ f (φ m k)) (fun l k ↦ f (θ l k)) t r := by
  simp [maHessenbergCoeff_def]

/-- The observable banded Hessenbergian moving-average coefficient
$\xi_{s,q}(t, r) = \sum_{l = s + 1 - r}^q \mathbf{1}_{l \ge 1}\, \xi(t, r + l)\, \theta_l(r + l)$.
-/
noncomputable def obsMaHessenbergCoeff (p q : ℕ) (φ θ : ℕ → ℤ → R) (s t r : ℤ) : R :=
  ∑ l ∈ Finset.Icc (s + 1 - r) (q : ℤ),
    if 1 ≤ l then principalDet p φ t (r + l) * θ l.toNat (r + l) else 0
/-- Definitional formula for `obsMaHessenbergCoeff`. -/
theorem obsMaHessenbergCoeff_def (p q : ℕ) (φ θ : ℕ → ℤ → R) (s t r : ℤ) :
    obsMaHessenbergCoeff p q φ θ s t r =
      ∑ l ∈ Finset.Icc (s + 1 - r) (q : ℤ),
        if 1 ≤ l then principalDet p φ t (r + l) * θ l.toNat (r + l) else 0 := rfl
/-- Natural-number index form of `obsMaHessenbergCoeff` on the observable range `r ≤ s`. -/
theorem obsMaHessenbergCoeff_of_le (p q : ℕ) (φ θ : ℕ → ℤ → R) {s t r : ℤ} (h : r ≤ s) :
    obsMaHessenbergCoeff p q φ θ s t r =
      ∑ l ∈ Finset.Icc (s + 1 - r).toNat q,
        principalDet p φ t (r + (l : ℤ)) * θ l (r + (l : ℤ)) := by
  rw [obsMaHessenbergCoeff_def]
  refine Finset.sum_nbij' (fun l : ℤ ↦ l.toNat) (fun l : ℕ ↦ (l : ℤ))
    (fun l hl ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hl; omega,
      by have := Finset.mem_Icc.mp hl; omega⟩)
    (fun l hl ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hl; omega,
      by have := Finset.mem_Icc.mp hl; omega⟩)
    (fun l hl ↦ by have := Finset.mem_Icc.mp hl; omega) (fun l _ ↦ Int.toNat_natCast l)
    fun l hl ↦ ?_
  have h1 : 1 ≤ l := by have := (Finset.mem_Icc.mp hl).1; omega
  rw [ite_eq_left_iff.mpr (fun _ ↦ by omega), Int.toNat_of_nonneg (by omega)]
@[simp, grind =]
theorem obsMaHessenbergCoeff_of_lt (p q : ℕ) (φ θ : ℕ → ℤ → R) {s t r : ℤ}
    (h : r < s + 1 - (q : ℤ)) : obsMaHessenbergCoeff p q φ θ s t r = 0 := by
  rw [obsMaHessenbergCoeff_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
@[simp, grind =]
theorem obsMaHessenbergCoeff_zero_ma (p : ℕ) (φ θ : ℕ → ℤ → R) (s t r : ℤ) :
    obsMaHessenbergCoeff p 0 φ θ s t r = 0 := by
  rw [obsMaHessenbergCoeff_def]
  exact Finset.sum_eq_zero fun l hl ↦ ite_eq_right_iff.mpr fun _ ↦ by
    exfalso; have := (Finset.mem_Icc.mp hl).2; omega
@[simp, grind =]
theorem map_obsMaHessenbergCoeff {S : Type*} [CommRing S] (f : R →+* S) (p q : ℕ)
    (φ θ : ℕ → ℤ → R) (s t r : ℤ) :
    f (obsMaHessenbergCoeff p q φ θ s t r) =
      obsMaHessenbergCoeff p q (fun m k ↦ f (φ m k)) (fun l k ↦ f (θ l k)) s t r := by
  rw [obsMaHessenbergCoeff_def, obsMaHessenbergCoeff_def, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp

/-- **Innovation decomposition**: decomposes the moving-average part of the particular solution
into unobservable innovations over `[s + 1, t]` weighted by `maHessenbergCoeff` and observable
innovations over `[s + 1 - q, s]` weighted by `obsMaHessenbergCoeff`. -/
theorem sum_principalDet_mul_ma_eq (p q : ℕ) (φ θ : ℕ → ℤ → R) (ε : ℤ → R) {t s : ℤ}
    (hst : s ≤ t) :
    (∑ r ∈ Finset.Icc (s + 1) t,
      principalDet p φ t r * (ε r + ∑ l ∈ Finset.Icc 1 q, θ l r * ε (r - l))) =
      (∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r * ε r) +
        (∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, obsMaHessenbergCoeff p q φ θ s t r * ε r) := by
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  let term (k : ℤ) (l : ℕ) : R :=
    if s + 1 ≤ k + (l : ℤ) then principalDet p φ t (k + (l : ℤ)) * θ l (k + (l : ℤ)) * ε k else 0
  have hdouble : (∑ r ∈ Finset.Icc (s + 1) t, ∑ l ∈ Finset.Icc 1 q,
        principalDet p φ t r * (θ l r * ε (r - l))) =
      ∑ k ∈ Finset.Icc (s + 1 - (q : ℤ)) t, ∑ l ∈ Finset.Icc 1 q, term k l := by
    rw [Finset.sum_comm, ← (Finset.sum_comm : (∑ l ∈ Finset.Icc 1 q,
      ∑ k ∈ Finset.Icc (s + 1 - (q : ℤ)) t, term k l) = _)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl
    rw [show (∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * (θ l r * ε (r - l))) =
        ∑ k ∈ Finset.Icc (s + 1 - (l : ℤ)) (t - (l : ℤ)), term k l from
      Finset.sum_nbij' (fun r ↦ r - (l : ℤ)) (fun k ↦ k + (l : ℤ))
        (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hr; omega,
          by have := Finset.mem_Icc.mp hr; omega⟩)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
          by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) fun r hr ↦ by
          have hr1 := (Finset.mem_Icc.mp hr).1; dsimp [term]
          rw [ite_eq_left_iff.mpr (fun _ ↦ by omega), sub_add_cancel]; ring]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hnot ↦ ?_
    rw [Finset.mem_Icc, not_and, not_le] at hnot; dsimp [term]; split_ifs with hle
    · rw [principalDet_of_lt _ _ (by have := hnot (by omega); omega), zero_mul, zero_mul]
    · rfl
  rw [hdouble, show Finset.Icc (s + 1 - (q : ℤ)) t =
      Finset.Icc (s + 1 - (q : ℤ)) s ∪ Finset.Icc (s + 1) t from by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
  have hpart1 : (∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * ε r) +
      (∑ k ∈ Finset.Icc (s + 1) t, ∑ l ∈ Finset.Icc 1 q, term k l) =
      ∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r * ε r := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 := (Finset.mem_Icc.mp hr).1
    rw [show (∑ l ∈ Finset.Icc 1 q, term r l) = (∑ l ∈ Finset.Icc 1 q,
        principalDet p φ t (r + (l : ℤ)) * θ l (r + (l : ℤ))) * ε r from by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l hl ↦ by
        have := (Finset.mem_Icc.mp hl).1; dsimp [term]; exact ite_eq_left_iff.mpr fun _ ↦ by omega,
      maHessenbergCoeff_def, add_mul]
  have hpart2 : (∑ k ∈ Finset.Icc (s + 1 - (q : ℤ)) s, ∑ l ∈ Finset.Icc 1 q, term k l) =
      ∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, obsMaHessenbergCoeff p q φ θ s t r * ε r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    have hsub : (∑ l ∈ Finset.Icc (s + 1 - r).toNat q,
        principalDet p φ t (r + (l : ℤ)) * θ l (r + (l : ℤ)) * ε r) =
        ∑ l ∈ Finset.Icc (s + 1 - r).toNat q, term r l := Finset.sum_congr rfl fun l hl ↦ by
      have := (Finset.mem_Icc.mp hl).1; dsimp [term]
      exact (ite_eq_left_iff.mpr fun _ ↦ by omega).symm
    rw [obsMaHessenbergCoeff_of_le p q φ θ hr2, Finset.sum_mul, hsub]
    symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun l hl hnot ↦ ?_
    obtain ⟨hl1, hlq⟩ := Finset.mem_Icc.mp hl; simp only [Finset.mem_Icc, not_and, not_le] at hnot
    dsimp [term]; exact ite_eq_right_iff.mpr fun hle ↦ by exfalso; have := hnot (by omega); omega
  rw [← add_assoc, add_right_comm _ (∑ k ∈ Finset.Icc (s + 1 - (q : ℤ)) s, _), hpart1, hpart2]
/-- One-step specialization (`s = t - 1`) of the innovation decomposition. -/
theorem sum_principalDet_mul_ma_pred (p q : ℕ) (φ θ : ℕ → ℤ → R) (ε : ℤ → R) (t : ℤ) :
    (∑ r ∈ Finset.Icc t t, maHessenbergCoeff p q φ θ t r * ε r) = ε t ∧
      (∑ r ∈ Finset.Icc (t - (q : ℤ)) (t - 1),
        obsMaHessenbergCoeff p q φ θ (t - 1) t r * ε r) =
        ∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - l) := by
  refine ⟨by simp, ?_⟩
  rw [Finset.sum_congr rfl (fun r hr ↦ by
    obtain ⟨_, hr2⟩ := Finset.mem_Icc.mp hr
    rw [obsMaHessenbergCoeff_of_le p q φ θ hr2, Finset.sum_eq_single (t - r).toNat
      (fun l hl _ ↦ by
        rw [principalDet_of_lt _ _ (by have := (Finset.mem_Icc.mp hl).1; omega), zero_mul])
      (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))),
      show r + ((t - r).toNat : ℤ) = t by omega, principalDet_self, one_mul])]
  exact Finset.sum_nbij' (fun r ↦ (t - r).toNat) (fun l ↦ t - (l : ℤ))
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hr; omega,
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun l hl ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hl; omega,
      by have := Finset.mem_Icc.mp hl; omega⟩)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun _ _ ↦ by omega) fun r hr ↦ by
      have := Finset.mem_Icc.mp hr; rw [show t - ((t - r).toNat : ℤ) = r by omega]
/-- Finite-horizon explicit four-part TV-ARMA($p, q$) solution representation on `[s + 1, t]`. -/
theorem arma_explicit_rep_Icc {p q : ℕ} {φ θ : ℕ → ℤ → R} {y drift ε : ℤ → R} {s t : ℤ}
    (hy : ∀ r ∈ Finset.Icc (s + 1) t,
      y r = drift r + (∑ m ∈ Finset.Icc 1 p, φ m r * y (r - m)) +
        (ε r + ∑ l ∈ Finset.Icc 1 q, θ l r * ε (r - l))) (hst : s < t) :
    y t = homSol p φ y t s +
      (∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) +
      (∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r * ε r) +
      (∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, obsMaHessenbergCoeff p q φ θ s t r * ε r) := by
  have hy' : ∀ r ∈ Finset.Icc (s + 1) t,
      y r = (∑ m ∈ Finset.Icc 1 p, φ m r * y (r - m)) +
        (drift r + (ε r + ∑ l ∈ Finset.Icc 1 q, θ l r * ε (r - l))) := fun r hr ↦ by
    rw [hy r hr]; ring
  have hma := sum_principalDet_mul_ma_eq p q φ θ ε hst.le
  simp_rw [mul_add, Finset.sum_add_distrib] at hma
  rw [eq_homSol_add_parSol_Icc hy' t (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), parSol_def]
  simp_rw [mul_add, Finset.sum_add_distrib]; rw [hma]; ring
/-- **Explicit four-part TV-ARMA($p, q$) solution representation**: any process `y` satisfying
the TV-ARMA($p, q$) recurrence after `s` admits the exact decomposition into homogeneous, drift,
unobservable innovation, and observable innovation parts for `s < t`. -/
theorem arma_explicit_rep {p q : ℕ} {φ θ : ℕ → ℤ → R} {y drift ε : ℤ → R} {s : ℤ}
    (hy : ∀ r, s < r →
      y r = drift r + (∑ m ∈ Finset.Icc 1 p, φ m r * y (r - m)) +
        (ε r + ∑ l ∈ Finset.Icc 1 q, θ l r * ε (r - l))) {t : ℤ} (hst : s < t) :
    y t = homSol p φ y t s +
      (∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) +
      (∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r * ε r) +
      (∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, obsMaHessenbergCoeff p q φ θ s t r * ε r) :=
  arma_explicit_rep_Icc (fun r hr ↦ hy r (Finset.mem_Icc.mp hr).1) hst
/-- One-step specialization (`s = t - 1`) of the explicit TV-ARMA($p, q$) representation,
recovering the defining TV-ARMA($p, q$) equation at `t`. -/
theorem arma_explicit_rep_pred (p q : ℕ) (φ θ : ℕ → ℤ → R) (y drift ε : ℤ → R) (t : ℤ) :
    homSol p φ y t (t - 1) +
      (∑ r ∈ Finset.Icc (t - 1 + 1) t, principalDet p φ t r * drift r) +
      (∑ r ∈ Finset.Icc (t - 1 + 1) t, maHessenbergCoeff p q φ θ t r * ε r) +
      (∑ r ∈ Finset.Icc (t - 1 + 1 - (q : ℤ)) (t - 1),
        obsMaHessenbergCoeff p q φ θ (t - 1) t r * ε r) =
      drift t + (∑ m ∈ Finset.Icc 1 p, φ m t * y (t - m)) +
        (ε t + ∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - l)) := by
  have hpred := sum_principalDet_mul_ma_pred p q φ θ ε t
  rw [homSol_pred, show t - 1 + 1 = t by ring, hpred.2]
  nth_rw 1 [Finset.Icc_self, Finset.sum_singleton, principalDet_self, one_mul]; rw [hpred.1]; ring
/-- Pure Green's-function representation of `y t` (`s < t`), expressing both the homogeneous and
innovation parts solely as linear combinations of `principalDet p φ t ·`. -/
theorem arma_greens_rep {p q : ℕ} {φ θ : ℕ → ℤ → R} {y drift ε : ℤ → R} {s : ℤ}
    (hy : ∀ t, s < t →
      y t = drift t + (∑ m ∈ Finset.Icc 1 p, φ m t * y (t - m)) +
        (ε t + ∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - l))) {t : ℤ} (hst : s < t) :
    y t = (∑ m ∈ Finset.Icc 1 p, ∑ r ∈ Finset.Icc 1 (p + 1 - m),
        φ (m - 1 + r) (s + r) * principalDet p φ t (s + r) * y (s + 1 - m)) +
      ∑ r ∈ Finset.Icc (s + 1) t,
        principalDet p φ t r * (drift r + ε r + ∑ l ∈ Finset.Icc 1 q, θ l r * ε (r - l)) := by
  have hy' : ∀ r, s < r →
      y r = (∑ m ∈ Finset.Icc 1 p, φ m r * y (r - m)) +
        (drift r + ε r + ∑ l ∈ Finset.Icc 1 q, θ l r * ε (r - l)) := fun r hr ↦ by
    rw [hy r hr]; ring
  rw [eq_homSol_add_parSol hy' t (by omega), homSol_eq_double_sum p φ y hst, parSol_def]
end FundamentalSolutions

section StochasticSpecializations
@[simp]
theorem principalDet_eval {Ω R : Type*} [CommRing R] (p : ℕ) (φ : ℕ → ℤ → Ω → R)
    (t s : ℤ) (ω : Ω) : principalDet p φ t s ω = principalDet p (fun m r ↦ φ m r ω) t s :=
  map_principalDet (Pi.evalRingHom (fun _ : Ω ↦ R) ω) p φ t s
@[simp]
theorem fundamentalSol_eval {Ω R : Type*} [CommRing R] (p : ℕ) (φ : ℕ → ℤ → Ω → R)
    (m : ℕ) (t s : ℤ) (ω : Ω) :
    fundamentalSol p φ m t s ω = fundamentalSol p (fun j r ↦ φ j r ω) m t s :=
  map_fundamentalSol (Pi.evalRingHom (fun _ : Ω ↦ R) ω) p φ m t s
@[simp]
theorem maHessenbergCoeff_eval {Ω R : Type*} [CommRing R] (p q : ℕ)
    (φ θ : ℕ → ℤ → Ω → R) (t r : ℤ) (ω : Ω) :
    maHessenbergCoeff p q φ θ t r ω =
      maHessenbergCoeff p q (fun m k ↦ φ m k ω) (fun l k ↦ θ l k ω) t r :=
  map_maHessenbergCoeff (Pi.evalRingHom (fun _ : Ω ↦ R) ω) p q φ θ t r
@[simp]
theorem obsMaHessenbergCoeff_eval {Ω R : Type*} [CommRing R] (p q : ℕ)
    (φ θ : ℕ → ℤ → Ω → R) (s t r : ℤ) (ω : Ω) :
    obsMaHessenbergCoeff p q φ θ s t r ω =
      obsMaHessenbergCoeff p q (fun m k ↦ φ m k ω) (fun l k ↦ θ l k ω) s t r :=
  map_obsMaHessenbergCoeff (Pi.evalRingHom (fun _ : Ω ↦ R) ω) p q φ θ s t r
/-- Pointwise (sample-path) TV-ARMA($p, q$) representation for processes with possibly stochastic
coefficients `φ θ : ℕ → ℤ → Ω → R`. -/
theorem arma_explicit_rep_pi {Ω R : Type*} [CommRing R] {p q : ℕ}
    {φ θ : ℕ → ℤ → Ω → R} {y drift ε : ℤ → Ω → R} {s t : ℤ} {ω : Ω}
    (hy : ∀ r ∈ Finset.Icc (s + 1) t,
      y r ω = drift r ω + (∑ m ∈ Finset.Icc 1 p, φ m r ω * y (r - m) ω) +
        (ε r ω + ∑ l ∈ Finset.Icc 1 q, θ l r ω * ε (r - l) ω)) (hst : s < t) :
    y t ω =
      (∑ m ∈ Finset.Icc 1 p, fundamentalSol p φ m t s ω * y (s + 1 - m) ω) +
      (∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r ω * drift r ω) +
      (∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r ω * ε r ω) +
      (∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, obsMaHessenbergCoeff p q φ θ s t r ω * ε r ω) := by
  simpa [homSol_def] using arma_explicit_rep_Icc
    (φ := fun m r ↦ φ m r ω) (θ := fun l r ↦ θ l r ω)
    (y := fun r ↦ y r ω) (drift := fun r ↦ drift r ω) (ε := fun r ↦ ε r ω) hy hst
private lemma eventually_all_finset_mem {Ω ι : Type*} {F : Filter Ω}
    (S : Finset ι) (P : ι → Ω → Prop) (h : ∀ r ∈ S, ∀ᶠ ω in F, P r ω) :
    ∀ᶠ ω in F, ∀ r ∈ S, P r ω := by
  classical
  induction S using Finset.induction with
  | empty => exact Filter.univ_mem' fun _ _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)
  | @insert a s _ ih =>
    exact ((h a (Finset.mem_insert_self a s)).and
      (ih fun r hr ↦ h r (Finset.mem_insert_of_mem hr))).mono fun _ ⟨h1, h2⟩ r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hrs
      · exact h1
      · exact h2 r hrs
/-- Filter-eventually (e.g. almost-sure) TV-ARMA($p, q$) representation for stochastic processes
satisfying the TV-ARMA equation along a filter `F : Filter Ω`. -/
theorem arma_explicit_rep_eventually {Ω R : Type*} [CommRing R] {F : Filter Ω} {p q : ℕ}
    {φ θ : ℕ → ℤ → Ω → R} {y drift ε : ℤ → Ω → R} {s t : ℤ}
    (hy : ∀ r ∈ Finset.Icc (s + 1) t, ∀ᶠ ω in F,
      y r ω = drift r ω + (∑ m ∈ Finset.Icc 1 p, φ m r ω * y (r - m) ω) +
        (ε r ω + ∑ l ∈ Finset.Icc 1 q, θ l r ω * ε (r - l) ω)) (hst : s < t) :
    ∀ᶠ ω in F, y t ω =
      (∑ m ∈ Finset.Icc 1 p, fundamentalSol p φ m t s ω * y (s + 1 - m) ω) +
      (∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r ω * drift r ω) +
      (∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r ω * ε r ω) +
      (∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, obsMaHessenbergCoeff p q φ θ s t r ω * ε r ω) :=
  (eventually_all_finset_mem (Finset.Icc (s + 1) t) _ hy).mono fun _ hω ↦
    arma_explicit_rep_pi hω hst
end StochasticSpecializations

/-! ### 4. Dual MA Hessenbergian -/

section DualMA
/-- The moving-average principal matrix $\mathbf{\Theta}(t, s)$ of order $(t - s)_+$. -/
def maPrincipalMatrix {R : Type*} [Zero R] [One R] [Neg R]
    (q : ℕ) (θ : ℕ → ℤ → R) (t s : ℤ) : Matrix (Fin (t - s).toNat) (Fin (t - s).toNat) R :=
  principalMatrix q (fun l r ↦ -θ l r) t s
/-- Definitional formula for `maPrincipalMatrix`. -/
theorem maPrincipalMatrix_def {R : Type*} [Zero R] [One R] [Neg R]
    (q : ℕ) (θ : ℕ → ℤ → R) (t s : ℤ) :
    maPrincipalMatrix q θ t s = principalMatrix q (fun l r ↦ -θ l r) t s := rfl
@[simp, grind =]
theorem maPrincipalMatrix_apply {R : Type*} [Zero R] [One R] [Neg R]
    (q : ℕ) (θ : ℕ → ℤ → R) (t s : ℤ) (i j : Fin (t - s).toNat) :
    maPrincipalMatrix q θ t s i j =
      if (j : ℕ) = (i : ℕ) + 1 then -1
      else if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) + 1 ≤ q then
        -θ ((i : ℕ) - (j : ℕ) + 1) (s + 1 + (i : ℕ))
      else 0 := rfl
variable {R : Type*} [CommRing R]
/-- The dual MA principal determinant $\vartheta(t, s)$. -/
noncomputable def maPrincipalDet (q : ℕ) (θ : ℕ → ℤ → R) (t s : ℤ) : R :=
  principalDet q (fun l r ↦ -θ l r) t s
/-- Definitional duality equation `maPrincipalDet q θ t s = principalDet q (fun l r ↦ -θ l r) t s`.
-/
theorem maPrincipalDet_def (q : ℕ) (θ : ℕ → ℤ → R) (t s : ℤ) :
    maPrincipalDet q θ t s = principalDet q (fun l r ↦ -θ l r) t s := rfl
@[simp, grind =]
theorem maPrincipalDet_self (q : ℕ) (θ : ℕ → ℤ → R) (s : ℤ) : maPrincipalDet q θ s s = 1 :=
  principalDet_self q (fun l r ↦ -θ l r) s
@[simp, grind =]
theorem maPrincipalDet_of_lt (q : ℕ) (θ : ℕ → ℤ → R) {t s : ℤ} (h : t < s) :
    maPrincipalDet q θ t s = 0 := principalDet_of_lt q (fun l r ↦ -θ l r) h
/-- Forward recurrence in `t` for `maPrincipalDet`. -/
theorem maPrincipalDet_forward_rec (q : ℕ) (θ : ℕ → ℤ → R) {t s : ℤ} (hst : s < t) :
    maPrincipalDet q θ t s = -∑ l ∈ Finset.Icc 1 q, θ l t * maPrincipalDet q θ (t - l) s := by
  rw [maPrincipalDet_def, principalDet_forward_rec q (fun l r ↦ -θ l r) hst,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [neg_mul]; rfl
/-- Backward recurrence in `s` for `maPrincipalDet`. -/
theorem maPrincipalDet_backward_rec (q : ℕ) (θ : ℕ → ℤ → R) {t s : ℤ} (hst : s < t) :
    maPrincipalDet q θ t s =
      -∑ l ∈ Finset.Icc 1 q, θ l (s + l) * maPrincipalDet q θ t (s + l) := by
  rw [maPrincipalDet_def, principalDet_backward_rec q (fun l r ↦ -θ l r) hst,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [neg_mul]; rfl
/-- Dual AR-weighted MA Hessenbergian coefficient
$\vartheta_p(t, r) = \vartheta(t, r) - \sum_{m=1}^p \vartheta(t, r + m)\, \phi_m(r + m)$. -/
noncomputable def arMaHessenbergCoeff (q p : ℕ) (θ φ : ℕ → ℤ → R) (t r : ℤ) : R :=
  maPrincipalDet q θ t r - ∑ m ∈ Finset.Icc 1 p, maPrincipalDet q θ t (r + m) * φ m (r + m)
/-- Definitional formula for `arMaHessenbergCoeff`. -/
theorem arMaHessenbergCoeff_def (q p : ℕ) (θ φ : ℕ → ℤ → R) (t r : ℤ) :
    arMaHessenbergCoeff q p θ φ t r =
      maPrincipalDet q θ t r - ∑ m ∈ Finset.Icc 1 p, maPrincipalDet q θ t (r + m) * φ m (r + m) :=
  rfl
/-- Duality identification `arMaHessenbergCoeff q p θ φ = maHessenbergCoeff q p (-θ) (-φ)`. -/
theorem arMaHessenbergCoeff_eq_maHessenbergCoeff (q p : ℕ) (θ φ : ℕ → ℤ → R) (t r : ℤ) :
    arMaHessenbergCoeff q p θ φ t r =
      maHessenbergCoeff q p (fun l k ↦ -θ l k) (fun m k ↦ -φ m k) t r := by
  simp [arMaHessenbergCoeff_def, maHessenbergCoeff_def, maPrincipalDet_def, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
@[simp, grind =]
theorem arMaHessenbergCoeff_self (q p : ℕ) (θ φ : ℕ → ℤ → R) (t : ℤ) :
    arMaHessenbergCoeff q p θ φ t t = 1 := by
  rw [arMaHessenbergCoeff_eq_maHessenbergCoeff, maHessenbergCoeff_self]
@[simp, grind =]
theorem arMaHessenbergCoeff_of_lt (q p : ℕ) (θ φ : ℕ → ℤ → R) {t r : ℤ} (h : t < r) :
    arMaHessenbergCoeff q p θ φ t r = 0 := by
  rw [arMaHessenbergCoeff_eq_maHessenbergCoeff, maHessenbergCoeff_of_lt _ _ _ _ h]
@[simp, grind =]
theorem arMaHessenbergCoeff_zero_ar (q : ℕ) (θ φ : ℕ → ℤ → R) (t r : ℤ) :
    arMaHessenbergCoeff q 0 θ φ t r = maPrincipalDet q θ t r := by simp [arMaHessenbergCoeff_def]
/-- Observable dual AR-weighted MA Hessenbergian coefficient $\vartheta_{s,p}(t, r)$. -/
noncomputable def obsArMaHessenbergCoeff (q p : ℕ) (θ φ : ℕ → ℤ → R) (s t r : ℤ) : R :=
  obsMaHessenbergCoeff q p (fun l k ↦ -θ l k) (fun m k ↦ -φ m k) s t r
/-- Definitional formula for `obsArMaHessenbergCoeff`. -/
theorem obsArMaHessenbergCoeff_def (q p : ℕ) (θ φ : ℕ → ℤ → R) (s t r : ℤ) :
    obsArMaHessenbergCoeff q p θ φ s t r =
      obsMaHessenbergCoeff q p (fun l k ↦ -θ l k) (fun m k ↦ -φ m k) s t r := rfl
/-- Dual innovation decomposition transferring `sum_principalDet_mul_ma_eq` by duality. -/
theorem sum_maPrincipalDet_mul_ar_eq (q p : ℕ) (θ φ : ℕ → ℤ → R) (y : ℤ → R) {t s : ℤ}
    (hst : s ≤ t) :
    (∑ r ∈ Finset.Icc (s + 1) t,
      maPrincipalDet q θ t r * (y r - ∑ m ∈ Finset.Icc 1 p, φ m r * y (r - m))) =
      (∑ r ∈ Finset.Icc (s + 1) t, arMaHessenbergCoeff q p θ φ t r * y r) +
        (∑ r ∈ Finset.Icc (s + 1 - (p : ℤ)) s, obsArMaHessenbergCoeff q p θ φ s t r * y r) := by
  have hdual := sum_principalDet_mul_ma_eq q p (fun l k ↦ -θ l k) (fun m k ↦ -φ m k) y hst
  have h1 : (∑ r ∈ Finset.Icc (s + 1) t, principalDet q (fun l k ↦ -θ l k) t r *
        (y r + ∑ m ∈ Finset.Icc 1 p, -φ m r * y (r - m))) =
      ∑ r ∈ Finset.Icc (s + 1) t,
        maPrincipalDet q θ t r * (y r - ∑ m ∈ Finset.Icc 1 p, φ m r * y (r - m)) :=
    Finset.sum_congr rfl fun r _ ↦ by
      simp [maPrincipalDet_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have h2 : (∑ r ∈ Finset.Icc (s + 1) t,
        maHessenbergCoeff q p (fun l k ↦ -θ l k) (fun m k ↦ -φ m k) t r * y r) =
      ∑ r ∈ Finset.Icc (s + 1) t, arMaHessenbergCoeff q p θ φ t r * y r :=
    Finset.sum_congr rfl fun r _ ↦ by rw [arMaHessenbergCoeff_eq_maHessenbergCoeff]
  rw [← h1, ← h2]; exact hdual
/-- Dual explicit representation of `ε t` in terms of past innovations `ε_{s+1-q..s}`, drift, and
observations `y` (the finite-horizon precursor to invertibility). -/
theorem dual_arma_explicit_rep {p q : ℕ} {φ θ : ℕ → ℤ → R} {y drift ε : ℤ → R} {s : ℤ}
    (hy : ∀ t, s < t →
      y t = drift t + (∑ m ∈ Finset.Icc 1 p, φ m t * y (t - m)) +
        (ε t + ∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - l))) {t : ℤ} (hst : s < t) :
    ε t = homSol q (fun l r ↦ -θ l r) ε t s -
      (∑ r ∈ Finset.Icc (s + 1) t, maPrincipalDet q θ t r * drift r) +
      (∑ r ∈ Finset.Icc (s + 1) t, arMaHessenbergCoeff q p θ φ t r * y r) +
      (∑ r ∈ Finset.Icc (s + 1 - (p : ℤ)) s, obsArMaHessenbergCoeff q p θ φ s t r * y r) := by
  have heps : ∀ r, s < r →
      ε r = (-drift r) + (∑ l ∈ Finset.Icc 1 q, (-θ l r) * ε (r - l)) +
        (y r + ∑ m ∈ Finset.Icc 1 p, (-φ m r) * y (r - m)) := fun r hr ↦ by
    have h := hy r hr; simp only [neg_mul, Finset.sum_neg_distrib]; rw [h]; ring
  have hrep := arma_explicit_rep heps hst
  simp only [← maPrincipalDet_def, ← arMaHessenbergCoeff_eq_maHessenbergCoeff,
    ← obsArMaHessenbergCoeff_def, mul_neg, Finset.sum_neg_distrib] at hrep; rw [hrep]; ring
end DualMA

/-! ### 5. Companion Matrix Form -/

section CompanionMatrix
/-- State vector $\mathbf{x}_t = (x_t, x_{t-1}, \dots, x_{t-p+1})^\prime \in R^p$. -/
def stateVec {R : Type*} (p : ℕ) (x : ℤ → R) (t : ℤ) : Fin p → R := fun n ↦ x (t - (n : ℕ))
/-- Definitional formula for `stateVec`. -/
theorem stateVec_def {R : Type*} (p : ℕ) (x : ℤ → R) (t : ℤ) :
    stateVec p x t = fun n : Fin p ↦ x (t - (n : ℕ)) := rfl
@[simp, grind =]
theorem stateVec_apply {R : Type*} (p : ℕ) (x : ℤ → R) (t : ℤ) (n : Fin p) :
    stateVec p x t n = x (t - (n : ℕ)) := rfl
/-- First coordinate vector $(a, 0, \dots, 0)^\prime \in R^p$. -/
def e0Vec {R : Type*} [Zero R] (p : ℕ) (a : R) : Fin p → R :=
  fun i ↦ if (i : ℕ) = 0 then a else 0
/-- Definitional formula for `e0Vec`. -/
theorem e0Vec_def {R : Type*} [Zero R] (p : ℕ) (a : R) :
    e0Vec p a = fun i : Fin p ↦ if (i : ℕ) = 0 then a else 0 := rfl
@[simp, grind =]
theorem e0Vec_apply {R : Type*} [Zero R] (p : ℕ) (a : R) (i : Fin p) :
    e0Vec p a i = if (i : ℕ) = 0 then a else 0 := rfl
/-- The `p × p` AR($p$) companion matrix $\mathbf{\Phi}_t$ with top row
$(\phi_1(t), \dots, \phi_p(t))$ and unit subdiagonal. -/
def companionMatrix {R : Type*} [Zero R] [One R] (p : ℕ) (φ : ℕ → ℤ → R) (t : ℤ) :
    Matrix (Fin p) (Fin p) R := Matrix.of fun i j ↦
  if (i : ℕ) = 0 then φ ((j : ℕ) + 1) t else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0
/-- Definitional formula for `companionMatrix`. -/
theorem companionMatrix_def {R : Type*} [Zero R] [One R] (p : ℕ) (φ : ℕ → ℤ → R) (t : ℤ) :
    companionMatrix p φ t = Matrix.of fun i j : Fin p ↦
      if (i : ℕ) = 0 then φ ((j : ℕ) + 1) t else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := rfl
@[simp, grind =]
theorem companionMatrix_apply {R : Type*} [Zero R] [One R]
    (p : ℕ) (φ : ℕ → ℤ → R) (t : ℤ) (i j : Fin p) : companionMatrix p φ t i j =
      if (i : ℕ) = 0 then φ ((j : ℕ) + 1) t else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := rfl
variable {R : Type*} [CommRing R]
/-- Ordered companion matrix product
$\mathbf{C}_{t, s} = \mathbf{\Phi}_t \mathbf{\Phi}_{t-1} \cdots \mathbf{\Phi}_{s+1}$ (with
$\mathbf{C}_{t, s} = I_p$ for $t \le s$). -/
def companionProd (p : ℕ) (φ : ℕ → ℤ → R) (t s : ℤ) : Matrix (Fin p) (Fin p) R :=
  Nat.rec (1 : Matrix (Fin p) (Fin p) R)
    (fun k acc ↦ companionMatrix p φ (s + (k + 1 : ℕ)) * acc) (t - s).toNat
/-- Definitional formula for `companionProd`. -/
theorem companionProd_def (p : ℕ) (φ : ℕ → ℤ → R) (t s : ℤ) :
    companionProd p φ t s = Nat.rec (1 : Matrix (Fin p) (Fin p) R)
      (fun k acc ↦ companionMatrix p φ (s + (k + 1 : ℕ)) * acc) (t - s).toNat := rfl
@[simp, grind =]
theorem companionProd_of_le (p : ℕ) (φ : ℕ → ℤ → R) {t s : ℤ} (h : t ≤ s) :
    companionProd p φ t s = 1 := by simp [companionProd_def, Int.toNat_of_nonpos (sub_nonpos.mpr h)]
/-- Step relation for `companionProd` when `s < t`:
$\mathbf{C}_{t, s} = \mathbf{\Phi}_t \mathbf{C}_{t - 1, s}$. -/
theorem companionProd_succ (p : ℕ) (φ : ℕ → ℤ → R) {t s : ℤ} (hst : s < t) :
    companionProd p φ t s = companionMatrix p φ t * companionProd p φ (t - 1) s := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (t - s).toNat = k + 1 := ⟨(t - s).toNat - 1, by omega⟩
  rw [companionProd_def, companionProd_def, hk, show (t - 1 - s).toNat = k by omega]
  dsimp only; rw [show s + ((k + 1 : ℕ) : ℤ) = t by omega]
/-- Multiplicative splitting of `companionProd`: for `s ≤ r ≤ t`,
$\mathbf{C}_{t, r} \mathbf{C}_{r, s} = \mathbf{C}_{t, s}$. -/
theorem companionProd_mul_companionProd (p : ℕ) (φ : ℕ → ℤ → R) {t r s : ℤ}
    (hsr : s ≤ r) (hrt : r ≤ t) :
    companionProd p φ t r * companionProd p φ r s = companionProd p φ t s := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t = r + k := ⟨(t - r).toNat, by omega⟩; subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : r < r + ((k + 1 : ℕ) : ℤ) := by omega
    have h2 : s < r + ((k + 1 : ℕ) : ℤ) := by omega
    have hsub : r + ((k + 1 : ℕ) : ℤ) - 1 = r + (k : ℤ) := by push_cast; ring
    rw [companionProd_succ p φ h1, Matrix.mul_assoc, hsub, ih (by omega),
      ← hsub, ← companionProd_succ p φ h2]
/-- One-step companion-matrix state equation: if `y t = drift t + ∑_{m=1}^p φ_m(t) y_{t-m} + u t`,
then `stateVec p y t = companionMatrix p φ t *ᵥ stateVec p y (t - 1) + e0Vec p (drift t + u t)`. -/
theorem stateVec_eq_companionMatrix_mulVec_add {p : ℕ} {φ : ℕ → ℤ → R} {y drift u : ℤ → R}
    {t : ℤ} (hy : y t = drift t + (∑ m ∈ Finset.Icc 1 p, φ m t * y (t - m)) + u t) :
    stateVec p y t =
      companionMatrix p φ t *ᵥ stateVec p y (t - 1) + e0Vec p (drift t + u t) := by
  ext i; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, stateVec_apply,
    companionMatrix_apply, e0Vec_apply]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · simp only [hi0, ↓reduceIte, Nat.cast_zero, sub_zero]; rw [hy]
    rw [show (∑ j : Fin p, φ ((j : ℕ) + 1) t * y (t - 1 - (j : ℕ))) =
        ∑ j : Fin p, φ ((j : ℕ) + 1) t * y (t - ((j : ℕ) + 1 : ℕ)) from
      Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring,
      sum_fin_eq_sum_Icc p (fun m ↦ φ m t * y (t - m))]; ring
  · have hi0' : (i : ℕ) ≠ 0 := Nat.ne_of_gt hipos; simp only [hi0', ↓reduceIte, add_zero]
    let j₀ : Fin p := ⟨(i : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj (Fin.ext (by simp [j₀]; omega)))),
          zero_mul]) (fun h ↦ False.elim (h (Finset.mem_univ j₀))),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by simp [j₀]; omega))), one_mul]
    congr 1; simp [j₀]; omega
/-- Iterated companion-matrix state-space representation for `s ≤ t`:
$\mathbf{y}_t = \mathbf{C}_{t,s}\mathbf{y}_s + \sum_{r=s+1}^t \mathbf{C}_{t,r}
(\boldsymbol{\phi}_{0r} + \mathbf{u}_r)$. -/
theorem stateVec_eq_companionProd_mulVec_add_sum {p : ℕ} {φ : ℕ → ℤ → R}
    {y drift u : ℤ → R} {t s : ℤ} (hst : s ≤ t)
    (hy : ∀ r ∈ Finset.Icc (s + 1) t,
      y r = drift r + (∑ m ∈ Finset.Icc 1 p, φ m r * y (r - m)) + u r) :
    stateVec p y t = companionProd p φ t s *ᵥ stateVec p y s +
      ∑ r ∈ Finset.Icc (s + 1) t, companionProd p φ t r *ᵥ e0Vec p (drift r + u r) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t = s + k := ⟨(t - s).toNat, by omega⟩; subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : s < s + ((k + 1 : ℕ) : ℤ) := by omega
    have hsub : s + ((k + 1 : ℕ) : ℤ) - 1 = s + (k : ℤ) := by push_cast; ring
    have hyk := ih (by omega) fun r hr ↦ hy r (by simp only [Finset.mem_Icc] at hr ⊢; omega)
    rw [stateVec_eq_companionMatrix_mulVec_add
        (hy (s + ((k + 1 : ℕ) : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)),
      hsub, hyk, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hsub, ← companionProd_succ p φ hlt,
      Matrix.mulVec_sum, show Finset.Icc (s + 1) (s + ((k + 1 : ℕ) : ℤ)) =
        insert (s + ((k + 1 : ℕ) : ℤ)) (Finset.Icc (s + 1) (s + (k : ℤ))) from by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), companionProd_of_le p φ le_rfl, Matrix.one_mulVec, add_assoc]
    congr 1; rw [add_comm (e0Vec p (drift (s + ((k + 1 : ℕ) : ℤ)) + u (s + ((k + 1 : ℕ) : ℤ))))]
    congr 1; simp_rw [hsub]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Matrix.mulVec_mulVec, ← hsub,
      ← companionProd_succ p φ (by have := (Finset.mem_Icc.mp hr).2; omega)]
/-- Exact entrywise identification of the companion matrix product for all `s ≤ t` and
`n m : Fin p`: $(\mathbf{C}_{t, s})_{n, m} = \xi^{(m + 1)}(t - n, s)$. -/
theorem companionProd_apply_eq_fundamentalSol (p : ℕ) (φ : ℕ → ℤ → R) {t s : ℤ}
    (hst : s ≤ t) (n m : Fin p) :
    companionProd p φ t s n m = fundamentalSol p φ ((m : ℕ) + 1) (t - (n : ℕ)) s := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t = s + k := ⟨(t - s).toNat, by omega⟩; subst hk
  induction k generalizing n with
  | zero =>
    rw [Nat.cast_zero, add_zero, companionProd_of_le p φ le_rfl, Matrix.one_apply,
      fundamentalSol_of_le p φ ((m : ℕ) + 1) (by omega)]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; apply h2; subst h1; push_cast; ring) |
      (exfalso; apply h1; exact Fin.ext (by omega))
  | succ k ih =>
    have hlt : s < s + ((k + 1 : ℕ) : ℤ) := by omega
    have hsub : s + ((k + 1 : ℕ) : ℤ) - 1 = s + (k : ℤ) := by push_cast; ring
    rw [companionProd_succ p φ hlt, hsub, Matrix.mul_apply]
    rcases Nat.eq_zero_or_pos (n : ℕ) with hn0 | hnpos
    · have hrow : ∀ j : Fin p, companionMatrix p φ (s + ((k + 1 : ℕ) : ℤ)) n j =
          φ ((j : ℕ) + 1) (s + ((k + 1 : ℕ) : ℤ)) := fun j ↦ by simp [companionMatrix_apply, hn0]
      have hih : ∀ j : Fin p, companionProd p φ (s + (k : ℤ)) s j m =
          fundamentalSol p φ ((m : ℕ) + 1) (s + (k : ℤ) - (j : ℕ)) s := fun j ↦ ih j (by omega)
      simp_rw [hrow, hih]
      rw [show (s + ((k + 1 : ℕ) : ℤ) - (n : ℕ)) = s + ((k + 1 : ℕ) : ℤ) by
          simp only [hn0, Nat.cast_zero, sub_zero],
        fundamentalSol_rec φ (by omega) m.isLt hlt, ← sum_fin_eq_sum_Icc p]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 2; rw [← hsub]; push_cast; ring
    · have hn0' : (n : ℕ) ≠ 0 := Nat.ne_of_gt hnpos; let j₀ : Fin p := ⟨(n : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [companionMatrix_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hn0' h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hj (Fin.ext (by simp [j₀]; omega)))),
          zero_mul]) (fun h ↦ False.elim (h (Finset.mem_univ j₀))),
        companionMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn0' h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by simp [j₀]; omega))),
        ih j₀ (by omega), one_mul]; congr 1; simp [j₀]; omega
/-- Recovery of `homSol` and `parSol` from row `0` of the companion-matrix solution when `1 ≤ p`.
-/
theorem companionProd_zero_eq_homSol_parSol {p : ℕ} (hp : 1 ≤ p) (φ : ℕ → ℤ → R)
    (y v : ℤ → R) {t s : ℤ} (hst : s ≤ t) :
    (companionProd p φ t s *ᵥ stateVec p y s +
        ∑ r ∈ Finset.Icc (s + 1) t, companionProd p φ t r *ᵥ e0Vec p (v r)) ⟨0, hp⟩ =
      homSol p φ y t s + parSol p φ v t s := by
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, stateVec_apply,
    e0Vec_apply]; congr 1
  · rw [homSol_def, ← sum_fin_eq_sum_Icc p]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [companionProd_apply_eq_fundamentalSol p φ hst ⟨0, hp⟩ m]
    simp only [Nat.cast_zero, sub_zero]; congr 2; push_cast; ring
  · rw [parSol_def]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.sum_eq_single ⟨0, hp⟩
      (fun j _ hj ↦ by simp [show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [companionProd_apply_eq_fundamentalSol p φ (Finset.mem_Icc.mp hr).2 ⟨0, hp⟩ ⟨0, hp⟩]
end CompanionMatrix
end Papers.arxiv_2110_06168
