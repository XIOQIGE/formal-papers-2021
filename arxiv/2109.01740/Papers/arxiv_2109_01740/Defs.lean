module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly V. Kocharovsky, Vladimir V.
   Kocharovsky, Vladimir Yu. Martyanov, Sergey V. Tarasov, "Exact recursive calculation of
   circulant permanents: A band of different diagonals inside a uniform matrix",
   arXiv:2109.01740 (v1), https://arxiv.org/abs/2109.01740, DOI:
   https://doi.org/10.3390/e23111423. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

import PaperLib.KnotTheory.QuandleCohomology.KasteleynDimer
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Fin

/-!
# Definitions for Circulant Permanents with a Band of Diagonals

Core matrix definitions, defect operators, column-defect sums, star conjugation, and submatrix
minors from Section 2 (Definitions 1–9) of Kocharovsky, Kocharovsky, Martyanov, and Tarasov,
*Exact recursive calculation of circulant permanents: A band of different diagonals inside a
uniform matrix* (`arXiv:2109.01740v1`).

## Main declarations

* `perm`, `det`, `perm_eq_sum_perm_row`, `det_eq_sum_perm_row`: permanent and determinant of
  square matrices (Definition 1, ``).
* `circulant`, `circulantEigenvalue`, `circulant_dft_eq`, `bandRow`, `bandCirc`, `allOnesMat`:
  row-circulant matrices, DFT eigenvalue representation, and uniform matrices with a band of
  `k` any-value diagonals (Definition 2, ``).
* `matA`: lower-left corner-truncated band matrix (Definition 3, ``).
* `shiftedBandRow`, `shiftedBandCirc`, `matB`: shifted circulant and corner-truncated matrix `B`
  (Definition 4, ``).
* `matAPrime`, `matR`: auxiliary matrices `A'` and `R` for `k = 3` (Definition 5, ``).
* `colOnes`: matrix with its `l`-th column replaced by ones (Definition 6).
* `sumColOnes`: sum of permanents over unity-column defects (Definition 7, ``).
* `starTuple`: parameter-reversal conjugation `(*)` (Definition 8).
* `minor1`, `delIdx`, `minor2`: single-row/column and double-row/column submatrix minors
  (Definition 9).

## Source correspondence

Corresponds to `main.tex`, Section 2 (`Definitions`, lines 67–139):
* `` (Definition 1): `perm`, `det`, `perm_eq_sum_perm_row`,
  `det_eq_sum_perm_row`.
* `` (Definition 2): `circulant`, `circulantEigenvalue`,
  `circulant_dft_eq`, `bandRow`, `bandCirc`, `allOnesMat`.
* `` (Definition 3): `matA`.
* `` (Definition 4): `shiftedBandRow`, `shiftedBandCirc`, `matB`.
* `` (Definition 5): `matAPrime`, `matR`.
* Definition 6: `colOnes`.
* `` (Definition 7): `sumColOnes`.
* Definition 8: `starTuple`.
* Definition 9: `minor1`, `delIdx`, `minor2`.

## Formalization Notes

* In Eq. (``, line 79), the eigenvalue formula prints `+2\pi i j(l-1)/n` in the
  exponent; matching the row-circulant convention `c_p^q = c_{q-p \bmod n}` requires `-2\pi i
  j(l-1)/n` in `\lambda_l` (`circulantEigenvalue` and `circulant_dft_eq`).
* In Eq. (``, line 120), `(1 - c_l^1)` is a typographical slip for `(1 - \tilde{c}_l^1)`,
  as stated in prose on line 123 (`matR`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2109_01740

/-! ### Definition 1: Permanent and determinant -/

section PermDet

/-- The permanent `per M = ∑ σ, ∏ p, M p (σ p)` of a square matrix `M` over a commutative
semiring (``). -/
def perm {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommSemiring R] (M : Matrix ι ι R) : R :=
  M.permanent

theorem perm_def {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommSemiring R] (M : Matrix ι ι R) :
    perm M = M.permanent := rfl

/-- The determinant `det M` of a square matrix `M` over a commutative ring (``). -/
def det {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] (M : Matrix ι ι R) : R :=
  M.det

theorem det_def {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] (M : Matrix ι ι R) :
    det M = M.det := rfl

/-- Row-indexed permutation expansion `per M = ∑ σ : Perm ι, ∏ p, M p (σ p)` (``). -/
theorem perm_eq_sum_perm_row {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommSemiring R]
    (M : Matrix ι ι R) : perm M = ∑ σ : Equiv.Perm ι, ∏ p : ι, M p (σ p) :=
  Matrix.permanent_eq_sum_perm_row M

/-- Row-indexed Leibniz expansion `det M = ∑ σ : Perm ι, sign σ * ∏ p, M p (σ p)`
(``). -/
theorem det_eq_sum_perm_row {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    (M : Matrix ι ι R) :
    det M = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : R) * ∏ p : ι, M p (σ p) :=
  Matrix.det_eq_sum_perm_row M

@[simp]
theorem perm_transpose {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommSemiring R]
    (M : Matrix ι ι R) : perm (Matrix.transpose M) = perm M :=
  Matrix.permanent_transpose M

/-- Reindexing both rows and columns of a square matrix by an equivalence preserves `perm`. -/
theorem perm_reindex {ι₁ ι₂ R : Type*} [DecidableEq ι₁] [Fintype ι₁]
    [DecidableEq ι₂] [Fintype ι₂] [CommSemiring R] (e : ι₁ ≃ ι₂) (M : Matrix ι₂ ι₂ R) :
    perm (M.submatrix e e) = perm M := by
  simp only [perm_def, Matrix.permanent, Matrix.submatrix_apply]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.permCongr e)
    (fun ρ : Equiv.Perm ι₂ ↦ ∏ j : ι₂, M (ρ j) j))
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Fintype.prod_equiv e (fun i : ι₁ ↦ M (e (σ i)) (e i))
    (fun j : ι₂ ↦ M (Equiv.permCongr e σ j) j) fun i ↦ ?_
  simp [Equiv.permCongr_apply]

/-- Anti-diagonal transposition `(i, j) ↦ (rev j, rev i)` preserves `perm`. -/
theorem perm_antiTranspose {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) :
    perm (Matrix.of fun i j ↦ M (Fin.rev j) (Fin.rev i)) = perm M := by
  have h : (Matrix.of fun i j : Fin n ↦ M (Fin.rev j) (Fin.rev i)) =
      Matrix.transpose (M.submatrix Fin.revPerm Fin.revPerm) := by
    ext i j
    rfl
  rw [h, perm_transpose, perm_reindex]

@[simp]
theorem perm_fin_zero {R : Type*} [CommSemiring R] (M : Matrix (Fin 0) (Fin 0) R) :
    perm M = 1 :=
  Matrix.permanent_isEmpty

@[simp]
theorem perm_fin_one {R : Type*} [CommSemiring R] (M : Matrix (Fin 1) (Fin 1) R) :
    perm M = M 0 0 :=
  Matrix.permanent_unique M

theorem perm_fin_two {R : Type*} [CommSemiring R] (M : Matrix (Fin 2) (Fin 2) R) :
    perm M = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [perm_eq_sum_perm_row, huniv, Finset.sum_pair (by decide), Fin.prod_univ_two,
    Fin.prod_univ_two]
  simp

end PermDet

/-! ### Definition 2: Circulant matrices and uniform matrices with a band of diagonals -/

section Circulant

/-- The `n × n` row-circulant matrix `Circ(v_0, ..., v_{n-1})` with `(p, q)`-entry
`v (q - p)` (``). -/
def circulant {R : Type*} {n : ℕ} (v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.rowCirculant v

theorem circulant_def {R : Type*} {n : ℕ} (v : Fin n → R) :
    circulant v = Matrix.rowCirculant v := rfl

@[simp]
theorem circulant_apply {R : Type*} {n : ℕ} (v : Fin n → R) (p q : Fin n) :
    circulant v p q = v (q - p) := rfl

/-- The `l`-th discrete Fourier eigenvalue `λ_l = ∑_{j=0}^{n-1} v_j exp(-2π i j l / n)`
of a row-circulant vector `v : Fin n → ℂ` (``). -/
noncomputable def circulantEigenvalue {n : ℕ} (v : Fin n → ℂ) (l : Fin n) : ℂ :=
  ∑ j : Fin n,
    v j * Complex.exp (-2 * Real.pi * Complex.I * ((j : ℕ) * (l : ℕ) : ℂ) / (n : ℂ))

theorem circulantEigenvalue_def {n : ℕ} (v : Fin n → ℂ) (l : Fin n) :
    circulantEigenvalue v l =
      ∑ j : Fin n,
        v j * Complex.exp (-2 * Real.pi * Complex.I * ((j : ℕ) * (l : ℕ) : ℂ) / (n : ℂ)) :=
  rfl

private lemma sum_exp_root_of_unity {n : ℕ} (hn : 0 < n) (m : ℤ) :
    (∑ l : Fin n, Complex.exp (2 * Real.pi * Complex.I * (m * (l : ℕ) : ℂ) / (n : ℂ))) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ))
  have hterm : ∀ l : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (m * (l : ℕ) : ℂ) / (n : ℂ)) = ζ ^ (l : ℕ) := by
    intro l
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have hζ : ζ = 1 := by
      dsimp [ζ]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) * k : ℤ) : ℂ) / (n : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hn_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hmul : (m : ℂ) = (k : ℂ) * (n : ℂ) := by
        have h1' : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) := by
          calc
            2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
              = (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (n : ℂ)) * (n : ℂ) := by
                  field_simp [hn_ne]
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) := by rw [hk]
        have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) * (n : ℂ)) := by linear_combination h1'
        exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) h2
      have hInt : m = k * (n : ℤ) := by exact_mod_cast hmul
      exact hdvd ⟨k, by linarith⟩
    rw [geom_sum_eq hζ_ne]
    have hζn : ζ ^ n = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hn_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hζn, sub_self, zero_div]

/-- Discrete Fourier transform reconstruction of the circulant matrix entries
`c_p^q = (1 / n) ∑_{l=0}^{n-1} λ_l exp(2π i (q - p) l / n)` (``). -/
theorem circulant_dft_eq {n : ℕ} (hn : 0 < n) (v : Fin n → ℂ) (p q : Fin n) :
    circulant v p q =
      (1 / (n : ℂ)) * ∑ l : Fin n,
        circulantEigenvalue v l *
          Complex.exp
            (2 * Real.pi * Complex.I * (((q - p : Fin n) : ℕ) * (l : ℕ) : ℂ) / (n : ℂ)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [circulantEigenvalue, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin n,
      (∑ l : Fin n,
        v j * Complex.exp (-2 * Real.pi * Complex.I * ((j : ℕ) * (l : ℕ) : ℂ) / (n : ℂ)) *
          Complex.exp
            (2 * Real.pi * Complex.I * (((q - p : Fin n) : ℕ) * (l : ℕ) : ℂ) / (n : ℂ))) =
        if j = q - p then v (q - p) * (n : ℂ) else 0 := by
    intro j
    have hterm : ∀ l : Fin n,
        v j * Complex.exp (-2 * Real.pi * Complex.I * ((j : ℕ) * (l : ℕ) : ℂ) / (n : ℂ)) *
          Complex.exp
            (2 * Real.pi * Complex.I * (((q - p : Fin n) : ℕ) * (l : ℕ) : ℂ) / (n : ℂ)) =
          v j * Complex.exp (2 * Real.pi * Complex.I *
            ((((q - p : Fin n) : ℤ) - (j : ℤ)) * (l : ℕ) : ℂ) / (n : ℂ)) := by
      intro l
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hterm]
    have hsum :
        (∑ l : Fin n, Complex.exp (2 * Real.pi * Complex.I *
          (((((q - p : Fin n) : ℤ) : ℂ) - ((j : ℤ) : ℂ)) * ((l : ℕ) : ℂ)) / (n : ℂ))) =
          if (n : ℤ) ∣ (((q - p : Fin n) : ℤ) - (j : ℤ)) then (n : ℂ) else 0 := by
      simpa [Int.cast_sub, Int.cast_natCast] using
        sum_exp_root_of_unity hn (m := (((q - p : Fin n) : ℤ) - (j : ℤ)))
    rw [← Finset.mul_sum, hsum]
    have hdvd_iff : ((n : ℤ) ∣ (((q - p : Fin n) : ℤ) - (j : ℤ))) ↔ j = q - p := by
      rw [← Int.modEq_iff_dvd, Int.ModEq, Int.emod_eq_of_lt (Nat.cast_nonneg _)
        (Nat.cast_lt.2 (q - p).isLt), Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.2 j.isLt)]
      exact ⟨fun h ↦ Fin.ext (Int.ofNat.inj h), fun h ↦ congrArg (fun x : Fin n ↦ (x : ℤ)) h⟩
    simp only [hdvd_iff]
    split_ifs with h1
    · subst h1
      rfl
    · simp
  simp_rw [hinner]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, circulant_apply]
  field_simp [hn_ne]

/-- First row `(c_0, ..., c_{k-1}, 1, ..., 1)` of a uniform circulant matrix with a band of `k`
any-value diagonals (``). -/
def bandRow {R : Type*} [One R] {k n : ℕ} (c : Fin k → R) : Fin n → R :=
  fun j ↦ if h : j.1 < k then c ⟨j.1, h⟩ else 1

theorem bandRow_def {R : Type*} [One R] {k n : ℕ} (c : Fin k → R) (j : Fin n) :
    bandRow c j = if h : j.1 < k then c ⟨j.1, h⟩ else 1 := rfl

@[simp]
theorem bandRow_of_lt {R : Type*} [One R] {k n : ℕ} (c : Fin k → R) {j : Fin n} (hj : j.1 < k) :
    bandRow c j = c ⟨j.1, hj⟩ :=
  dite_eq_left hj

@[simp]
theorem bandRow_of_ge {R : Type*} [One R] {k n : ℕ} (c : Fin k → R) {j : Fin n} (hj : k ≤ j.1) :
    bandRow c j = 1 :=
  dite_eq_right (not_lt.2 hj)

/-- Uniform `n × n` circulant matrix `C = Circ(c_0, ..., c_{k-1}, 1, ..., 1)` with a band of `k`
any-value diagonals (``). -/
def bandCirc {R : Type*} [One R] {k n : ℕ} (c : Fin k → R) : Matrix (Fin n) (Fin n) R :=
  circulant (bandRow c)

theorem bandCirc_def {R : Type*} [One R] {k n : ℕ} (c : Fin k → R) :
    bandCirc (n := n) c = circulant (bandRow c) := rfl

@[simp]
theorem bandCirc_apply {R : Type*} [One R] {k n : ℕ} (c : Fin k → R) (p q : Fin n) :
    bandCirc c p q = bandRow c (q - p) := rfl

/-- The `n × n` uniform all-ones matrix `J` (``). -/
def allOnesMat (R : Type*) [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ _ ↦ 1

theorem allOnesMat_def (R : Type*) [One R] (n : ℕ) :
    allOnesMat R n = Matrix.of fun _ _ ↦ 1 := rfl

@[simp]
theorem allOnesMat_apply (R : Type*) [One R] (n : ℕ) (p q : Fin n) :
    allOnesMat R n p q = 1 := rfl

theorem bandCirc_zero_band {R : Type*} [One R] (n : ℕ) (c : Fin 0 → R) :
    bandCirc c = allOnesMat R n := by
  ext p q
  simp

end Circulant

/-! ### Definitions 3–5: Auxiliary defect matrices `A`, `B`, `A'`, `R` -/

section AuxiliaryMatrices

/-- Matrix `A` obtained from `bandCirc c` by replacing all entries in the lower-left triangle
`p - q > n - k` (`n - k + q < p` in 0-indexed coordinates) with `1` (``). -/
def matA {R : Type*} [One R] {k n : ℕ} (c : Fin k → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun p q ↦ if n - k + q.1 < p.1 then 1 else bandCirc c p q

theorem matA_def {R : Type*} [One R] {k n : ℕ} (c : Fin k → R) (p q : Fin n) :
    matA c p q = if n - k + q.1 < p.1 then 1 else bandCirc c p q := rfl

@[simp]
theorem matA_apply_of_lt {R : Type*} [One R] {k n : ℕ} (c : Fin k → R) {p q : Fin n}
    (h : n - k + q.1 < p.1) : matA c p q = 1 :=
  ite_eq_left h

@[simp]
theorem matA_apply_of_le {R : Type*} [One R] {k n : ℕ} (c : Fin k → R) {p q : Fin n}
    (h : p.1 ≤ n - k + q.1) : matA c p q = bandCirc c p q :=
  ite_eq_right (not_lt.2 h)

/-- First row `(c_1, ..., c_{k-1}, 1, ..., 1, c_0)` of the shifted circulant matrix `\tilde{C}`
for `1 ≤ k ≤ n` (``). -/
def shiftedBandRow {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (c : Fin k → R) : Fin n → R :=
  fun j ↦
    if h : j.1 < k - 1 then c ⟨j.1 + 1, by omega⟩
    else if j.1 = n - 1 then c ⟨0, by omega⟩
    else 1

theorem shiftedBandRow_def {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (c : Fin k → R)
    (j : Fin n) :
    shiftedBandRow hk c j =
      if h : j.1 < k - 1 then c ⟨j.1 + 1, by omega⟩
      else if j.1 = n - 1 then c ⟨0, by omega⟩
      else 1 := rfl

@[simp]
theorem shiftedBandRow_of_lt {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (c : Fin k → R)
    {j : Fin n} (hj : j.1 < k - 1) :
    shiftedBandRow hk c j = c ⟨j.1 + 1, by omega⟩ :=
  dite_eq_left hj

@[simp]
theorem shiftedBandRow_last {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (c : Fin k → R) {j : Fin n} (hj : j.1 = n - 1) :
    shiftedBandRow hk c j = c ⟨0, by omega⟩ := by
  have hnot : ¬ j.1 < k - 1 := by omega
  rw [shiftedBandRow_def, dite_eq_right hnot, ite_eq_left hj]

@[simp]
theorem shiftedBandRow_middle {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (c : Fin k → R)
    {j : Fin n} (hj1 : k - 1 ≤ j.1) (hj2 : j.1 ≠ n - 1) :
    shiftedBandRow hk c j = 1 := by
  rw [shiftedBandRow_def, dite_eq_right (not_lt.2 hj1), ite_eq_right hj2]

/-- The shifted circulant matrix `\tilde{C} = Circ(c_1, ..., c_{k-1}, 1, ..., 1, c_0)`
(``). -/
def shiftedBandCirc {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (c : Fin k → R) :
    Matrix (Fin n) (Fin n) R :=
  circulant (shiftedBandRow hk c)

theorem shiftedBandCirc_def {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (c : Fin k → R) :
    shiftedBandCirc (n := n) hk c = circulant (shiftedBandRow hk c) := rfl

@[simp]
theorem shiftedBandCirc_apply {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (c : Fin k → R)
    (p q : Fin n) : shiftedBandCirc hk c p q = shiftedBandRow hk c (q - p) := rfl

/-- Matrix `B` obtained from `\tilde{C}` by replacing the upper-rightmost entry `(0, n - 1)` and
lower-leftmost entry `(n - 1, 0)` with `1` (``). -/
def matB {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (c : Fin k → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun p q ↦
    if (p.1 = 0 ∧ q.1 = n - 1) ∨ (p.1 = n - 1 ∧ q.1 = 0) then 1 else shiftedBandCirc hk c p q

theorem matB_def {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (c : Fin k → R) (p q : Fin n) :
    matB hk c p q =
      if (p.1 = 0 ∧ q.1 = n - 1) ∨ (p.1 = n - 1 ∧ q.1 = 0) then 1 else shiftedBandCirc hk c p q :=
  rfl

@[simp]
theorem matB_apply_topRight {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (c : Fin k → R)
    {p q : Fin n} (hp : p.1 = 0) (hq : q.1 = n - 1) :
    matB hk c p q = 1 :=
  ite_eq_left (Or.inl ⟨hp, hq⟩)

@[simp]
theorem matB_apply_botLeft {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (c : Fin k → R)
    {p q : Fin n} (hp : p.1 = n - 1) (hq : q.1 = 0) :
    matB hk c p q = 1 :=
  ite_eq_left (Or.inr ⟨hp, hq⟩)

@[simp]
theorem matB_apply_of_ne {R : Type*} [One R] {k n : ℕ} (hk : 1 ≤ k) (c : Fin k → R)
    {p q : Fin n} (h : ¬ ((p.1 = 0 ∧ q.1 = n - 1) ∨ (p.1 = n - 1 ∧ q.1 = 0))) :
    matB hk c p q = shiftedBandCirc hk c p q :=
  ite_eq_right h

/-- Auxiliary matrix `A'` for `k = 3`, differing from `A` only by setting the lower-left corner
entry `(n - 1, 0)` to `c_2` (``). -/
def matAPrime {R : Type*} [One R] {n : ℕ} (c : Fin 3 → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun p q ↦ if p.1 = n - 1 ∧ q.1 = 0 then c 2 else matA c p q

theorem matAPrime_def {R : Type*} [One R] {n : ℕ} (c : Fin 3 → R) (p q : Fin n) :
    matAPrime c p q = if p.1 = n - 1 ∧ q.1 = 0 then c 2 else matA c p q := rfl

@[simp]
theorem matAPrime_apply_botLeft {R : Type*} [One R] {n : ℕ} (c : Fin 3 → R)
    {p q : Fin n} (hp : p.1 = n - 1) (hq : q.1 = 0) :
    matAPrime c p q = c 2 :=
  ite_eq_left ⟨hp, hq⟩

@[simp]
theorem matAPrime_apply_of_ne {R : Type*} [One R] {n : ℕ} (c : Fin 3 → R)
    {p q : Fin n} (h : ¬ (p.1 = n - 1 ∧ q.1 = 0)) :
    matAPrime c p q = matA c p q :=
  ite_eq_right h

/-- Auxiliary matrix `R` for `k = 3`, obtained from `\tilde{C}` by replacing all entries in
column `0` below row `0` (`0 < p`) with `1` (``). -/
def matR {R : Type*} [One R] {n : ℕ} (c : Fin 3 → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun p q ↦
    if 0 < p.1 ∧ q.1 = 0 then 1 else shiftedBandCirc (by decide : 1 ≤ 3) c p q

theorem matR_def {R : Type*} [One R] {n : ℕ} (c : Fin 3 → R) (p q : Fin n) :
    matR c p q = if 0 < p.1 ∧ q.1 = 0 then 1 else shiftedBandCirc (by decide : 1 ≤ 3) c p q := rfl

@[simp]
theorem matR_apply_colZero_pos {R : Type*} [One R] {n : ℕ} (c : Fin 3 → R)
    {p q : Fin n} (hp : 0 < p.1) (hq : q.1 = 0) :
    matR c p q = 1 :=
  ite_eq_left ⟨hp, hq⟩

@[simp]
theorem matR_apply_of_ne {R : Type*} [One R] {n : ℕ} (c : Fin 3 → R)
    {p q : Fin n} (h : ¬ (0 < p.1 ∧ q.1 = 0)) :
    matR c p q = shiftedBandCirc (by decide : 1 ≤ 3) c p q :=
  ite_eq_right h

end AuxiliaryMatrices

/-! ### Definitions 6–9: Column defects, defect sums, star conjugation, and minors -/

section DefectsStarMinors

/-- Matrix `M^{(l)}` obtained from `M` by replacing the `l`-th column with all ones
(Definition 6). -/
def colOnes {ι R : Type*} [DecidableEq ι] [One R] (M : Matrix ι ι R) (l : ι) : Matrix ι ι R :=
  Matrix.updateCol M l (fun _ ↦ 1)

theorem colOnes_def {ι R : Type*} [DecidableEq ι] [One R] (M : Matrix ι ι R) (l : ι) :
    colOnes M l = Matrix.updateCol M l (fun _ ↦ 1) := rfl

@[simp]
theorem colOnes_apply_self {ι R : Type*} [DecidableEq ι] [One R] (M : Matrix ι ι R) (p l : ι) :
    colOnes M l p l = 1 :=
  Matrix.updateCol_self

@[simp]
theorem colOnes_apply_ne {ι R : Type*} [DecidableEq ι] [One R] (M : Matrix ι ι R)
    (p : ι) {q l : ι} (hq : q ≠ l) :
    colOnes M l p q = M p q :=
  Matrix.updateCol_ne hq

/-- Sum of permanents `M_{(n)} = ∑_{l=1}^{n-1} M^{(l)}_{n-1}` over unity-column defects at size
`n - 1` (``, Definition 7). -/
def sumColOnes {R : Type*} [CommSemiring R] (f : (m : ℕ) → Matrix (Fin m) (Fin m) R) (n : ℕ) : R :=
  ∑ l : Fin (n - 1), perm (colOnes (f (n - 1)) l)

theorem sumColOnes_def {R : Type*} [CommSemiring R]
    (f : (m : ℕ) → Matrix (Fin m) (Fin m) R) (n : ℕ) :
    sumColOnes f n = ∑ l : Fin (n - 1), perm (colOnes (f (n - 1)) l) := rfl

@[simp]
theorem sumColOnes_one {R : Type*} [CommSemiring R]
    (f : (m : ℕ) → Matrix (Fin m) (Fin m) R) :
    sumColOnes f 1 = 0 := by
  simp [sumColOnes]

/-- Star `(*)`-conjugation of a `k`-tuple of diagonal parameters:
`(c_0, ..., c_{k-1}) ↦ (c_{k-1}, ..., c_0)` (Definition 8). -/
def starTuple {R : Type*} {k : ℕ} (c : Fin k → R) : Fin k → R :=
  fun i ↦ c (Fin.rev i)

theorem starTuple_def {R : Type*} {k : ℕ} (c : Fin k → R) (i : Fin k) :
    starTuple c i = c (Fin.rev i) := rfl

@[simp]
theorem starTuple_apply {R : Type*} {k : ℕ} (c : Fin k → R) (i : Fin k) :
    starTuple c i = c (Fin.rev i) := rfl

@[simp]
theorem starTuple_starTuple {R : Type*} {k : ℕ} (c : Fin k → R) :
    starTuple (starTuple c) = c := by
  ext i
  simp

/-- Cyclic column-shift invariance of `perm (colOnes (circulant v) l)` for any row-circulant
matrix: replacing any column `l` with ones gives the same permanent as replacing column `0`. -/
theorem perm_colOnes_circulant_eq_zero {R : Type*} [CommSemiring R] {m : ℕ} (hm : 0 < m)
    (v : Fin m → R) (l : Fin m) :
    perm (colOnes (circulant v) l) = perm (colOnes (circulant v) ⟨0, hm⟩) := by
  have : NeZero m := ⟨hm.ne'⟩
  let σ : Equiv.Perm (Fin m) := Equiv.addRight l
  have hmat : (colOnes (circulant v) l).submatrix σ σ = colOnes (circulant v) ⟨0, hm⟩ := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.coe_addRight, σ]
    by_cases hj : j = ⟨0, hm⟩
    · subst hj
      simp
    · have hjl : j + l ≠ l := by
        intro h
        apply hj
        have h1 : j + l = (⟨0, hm⟩ : Fin m) + l := by
          rw [h]
          ext
          simp
        exact add_right_cancel h1
      rw [colOnes_apply_ne _ _ hjl, colOnes_apply_ne _ _ hj]
      simp [add_sub_add_right_eq_sub]
  rw [← hmat, perm_reindex]

/-- For a row-circulant matrix `C`, `C_{(n)} = (n - 1) * C^{(1)}_{n-1}` for `2 ≤ n`
(``). -/
theorem sumColOnes_circulant_eq {R : Type*} [CommSemiring R]
    (v : (m : ℕ) → Fin m → R) {n : ℕ} (hn : 2 ≤ n) :
    sumColOnes (fun m ↦ circulant (v m)) n =
      ((n - 1 : ℕ) : R) * perm (colOnes (circulant (v (n - 1))) ⟨0, by omega⟩) := by
  have hm : 0 < n - 1 := by omega
  rw [sumColOnes_def]
  simp_rw [perm_colOnes_circulant_eq_zero hm (v (n - 1))]
  simp

private lemma fin_sub_val {n : ℕ} (a b : Fin n) :
    (a - b).1 = if b.1 ≤ a.1 then a.1 - b.1 else n + a.1 - b.1 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.val_sub]
  split_ifs with hba
  · have heq : n - b.1 + a.1 = (a.1 - b.1) + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private lemma fin_add_val {n : ℕ} (a b : Fin n) :
    (a + b).1 = if a.1 + b.1 < n then a.1 + b.1 else a.1 + b.1 - n := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.val_add]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (not_lt.1 hlt), Nat.mod_eq_of_lt (by omega)]

private lemma fin_sub_add_cancel_band {k n : ℕ} (hkn : k ≤ n) [NeZero n]
    (i j : Fin n) (d : Fin n) (hd : d.1 = k - 1) :
    ((j - i).1 < k ↔ (i + d - j).1 < k) ∧
      (∀ (h1 : (j - i).1 < k) (h2 : (i + d - j).1 < k),
        Fin.rev (⟨(j - i).1, h1⟩ : Fin k) = ⟨(i + d - j).1, h2⟩) := by
  have hidj : i + d - j = d - (j - i) := by
    rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq]
    abel
  simp only [hidj]
  set x : Fin n := j - i
  have hx_lt : x.1 < n := x.isLt
  have hdx : (d - x).1 = if x.1 ≤ d.1 then d.1 - x.1 else n + d.1 - x.1 := fin_sub_val d x
  refine ⟨?_, ?_⟩
  · rw [hdx]
    split_ifs <;> omega
  · intro h1 h2
    ext
    simp only [Fin.val_rev]
    rw [hdx] at h2 ⊢
    split_ifs at h2 ⊢ <;> omega

/-- Invariance of `bandCirc` under `(*)`-conjugation for `k ≤ n` (``). -/
theorem perm_bandCirc_star {R : Type*} [CommSemiring R] {k n : ℕ} (hkn : k ≤ n)
    (c : Fin k → R) :
    perm (bandCirc (n := n) (starTuple c)) = perm (bandCirc (n := n) c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    let d : Fin n := ⟨k - 1, by omega⟩
    let σ : Equiv.Perm (Fin n) := Equiv.addRight d
    have hmat :
        Matrix.submatrix (Matrix.transpose (bandCirc (n := n) c)) σ id =
          bandCirc (n := n) (starTuple c) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Equiv.coe_addRight, id_eq,
        bandCirc_apply, bandRow_def, starTuple_apply, σ]
      rcases fin_sub_add_cancel_band hkn i j d rfl with ⟨hiff, heq⟩
      by_cases h1 : (i + d - j).1 < k
      · have h2 : (j - i).1 < k := hiff.2 h1
        rw [dite_eq_left h1, dite_eq_left h2, heq h2 h1]
      · have h2 : ¬ (j - i).1 < k := fun h ↦ h1 (hiff.1 h)
        rw [dite_eq_right h1, dite_eq_right h2]
    rw [← hmat, perm_def, Matrix.permanent_permute_cols, ← perm_def, perm_transpose]

private lemma fin_rev_sub_fin_rev {n : ℕ} (a b : Fin n) :
    Fin.rev a - Fin.rev b = b - a := by
  have ha := a.isLt
  have hb := b.isLt
  ext
  simp only [fin_sub_val, Fin.val_rev]
  split_ifs <;> omega

/-- Invariance of `C^{(1)}_n` under `(*)`-conjugation for `k ≤ n` (``, Remark 3.1). -/
theorem perm_colOnes_bandCirc_star {R : Type*} [CommSemiring R] {k n : ℕ} (hkn : k ≤ n)
    (c : Fin k → R) (l : Fin n) :
    perm (colOnes (bandCirc (n := n) (starTuple c)) l) =
      perm (colOnes (bandCirc (n := n) c) l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 l
  · have : NeZero n := ⟨hn.ne'⟩
    rw [bandCirc_def (starTuple c), bandCirc_def c,
      perm_colOnes_circulant_eq_zero hn (bandRow (n := n) (starTuple c)) l,
      perm_colOnes_circulant_eq_zero hn (bandRow (n := n) c) l]
    let d : Fin n := ⟨k - 1, by omega⟩
    let σ : Equiv.Perm (Fin n) := Equiv.addRight d
    let row0 : Matrix (Fin n) (Fin n) R :=
      Matrix.updateRow (circulant (bandRow (n := n) c)) ⟨0, hn⟩ (fun _ ↦ 1)
    have hmat1 :
        Matrix.submatrix (Matrix.transpose row0) σ id =
          colOnes (circulant (bandRow (n := n) (starTuple c))) ⟨0, hn⟩ := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Equiv.coe_addRight, id_eq,
        colOnes_def, Matrix.updateCol_apply, Matrix.updateRow_apply, σ, row0]
      by_cases hj : j = ⟨0, hn⟩
      · subst hj
        simp
      · simp only [hj, ↓reduceIte, circulant_apply, bandRow_def, starTuple_apply]
        rcases fin_sub_add_cancel_band hkn i j d rfl with ⟨hiff, heq⟩
        by_cases h1 : (i + d - j).1 < k
        · have h2 : (j - i).1 < k := hiff.2 h1
          rw [dite_eq_left h1, dite_eq_left h2, heq h2 h1]
        · have h2 : ¬ (j - i).1 < k := fun h ↦ h1 (hiff.1 h)
          rw [dite_eq_right h1, dite_eq_right h2]
    have hmat2 :
        Matrix.transpose (row0.submatrix Fin.revPerm Fin.revPerm) =
          colOnes (circulant (bandRow (n := n) c)) ⟨n - 1, by omega⟩ := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Fin.revPerm_apply,
        Matrix.updateRow_apply, colOnes_def, Matrix.updateCol_apply, row0]
      have hrev_eq : (Fin.rev j = ⟨0, hn⟩) ↔ (j = ⟨n - 1, by omega⟩) := by
        simp only [Fin.ext_iff, Fin.val_rev]
        have hj := j.isLt
        omega
      by_cases hj : j = ⟨n - 1, by omega⟩
      · have hj' : Fin.rev j = ⟨0, hn⟩ := hrev_eq.2 hj
        rw [ite_eq_left hj', ite_eq_left hj]
      · have hj' : Fin.rev j ≠ ⟨0, hn⟩ := fun h ↦ hj (hrev_eq.1 h)
        rw [ite_eq_right hj', ite_eq_right hj]
        simp only [circulant_apply, fin_rev_sub_fin_rev]
    calc
      perm (colOnes (circulant (bandRow (n := n) (starTuple c))) ⟨0, hn⟩)
        = perm (Matrix.submatrix (Matrix.transpose row0) σ id) := by rw [hmat1]
      _ = perm row0 := by
          rw [perm_def, Matrix.permanent_permute_cols, ← perm_def, perm_transpose]
      _ = perm (row0.submatrix Fin.revPerm Fin.revPerm) := by
          rw [perm_reindex Fin.revPerm row0]
      _ = perm (Matrix.transpose (row0.submatrix Fin.revPerm Fin.revPerm)) := by
          rw [perm_transpose]
      _ = perm (colOnes (circulant (bandRow (n := n) c)) ⟨n - 1, by omega⟩) := by rw [hmat2]
      _ = perm (colOnes (circulant (bandRow (n := n) c)) ⟨0, hn⟩) :=
          perm_colOnes_circulant_eq_zero hn (bandRow (n := n) c) ⟨n - 1, by omega⟩

/-- For `k = 3`, `B_n(c*)` is obtained from `B_n(c)` by simultaneously reversing rows and
columns (`Fin.rev`), so `B(*)_n = B_n` (Remark 3.1). -/
theorem matB_star_k3 {R : Type*} [CommSemiring R] {n : ℕ} (hn : 3 ≤ n) (c : Fin 3 → R) :
    matB (n := n) (by omega : 1 ≤ 3) (starTuple c) =
      (matB (n := n) (by omega : 1 ≤ 3) c).submatrix Fin.revPerm Fin.revPerm := by
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  ext i j
  simp only [matB_def, Matrix.submatrix_apply, Fin.revPerm_apply, shiftedBandCirc_apply,
    shiftedBandRow_def, starTuple_apply, fin_rev_sub_fin_rev]
  have hi := i.isLt
  have hj := j.isLt
  have hcorner :
      ((i.1 = 0 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = 0)) ↔
        (((Fin.rev i).1 = 0 ∧ (Fin.rev j).1 = n - 1) ∨
          ((Fin.rev i).1 = n - 1 ∧ (Fin.rev j).1 = 0)) := by
    simp only [Fin.val_rev]
    omega
  by_cases hc : (i.1 = 0 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = 0)
  · rw [ite_eq_left hc, ite_eq_left (hcorner.1 hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc (hcorner.2 h))]
    set d1 : Fin n := j - i
    set d2 : Fin n := i - j
    have hd12 : d2.1 = if d1.1 = 0 then 0 else n - d1.1 := by
      have hd1 : d1.1 = if i.1 ≤ j.1 then j.1 - i.1 else n + j.1 - i.1 := fin_sub_val j i
      have hd2 : d2.1 = if j.1 ≤ i.1 then i.1 - j.1 else n + i.1 - j.1 := fin_sub_val i j
      rw [hd1, hd2]
      split_ifs <;> omega
    have hd1_lt : d1.1 < n := d1.isLt
    simp only [hd12]
    split_ifs <;> first | rfl | (congr 1; ext; simp only [Fin.val_rev]; omega) | omega

/-- Invariance of `B_n` under `(*)`-conjugation for `k = 3` (`B(*)_n = B_n`, Remark 3.1). -/
theorem perm_matB_star_k3 {R : Type*} [CommSemiring R] {n : ℕ} (hn : 3 ≤ n) (c : Fin 3 → R) :
    perm (matB (n := n) (by omega : 1 ≤ 3) (starTuple c)) =
      perm (matB (n := n) (by omega : 1 ≤ 3) c) := by
  rw [matB_star_k3 hn c, perm_reindex Fin.revPerm]

/-- Invariance of `B_{(n)}` under `(*)`-conjugation for `k = 3` (`B(*)_{(n)} = B_{(n)}`,
Remark 3.1). -/
theorem perm_sumColOnes_matB_star_k3 {R : Type*} [CommSemiring R] {n : ℕ} (hn : 4 ≤ n)
    (c : Fin 3 → R) :
    sumColOnes (fun m ↦ if _hm : 3 ≤ m then
      matB (n := m) (by omega : 1 ≤ 3) (starTuple c) else 0) n =
      sumColOnes (fun m ↦ if _hm : 3 ≤ m then
        matB (n := m) (by omega : 1 ≤ 3) c else 0) n := by
  have hn1 : 3 ≤ n - 1 := by omega
  rw [sumColOnes_def, sumColOnes_def]
  refine Finset.sum_bij (fun l _ ↦ Fin.rev l) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro l₁ _ l₂ _ h
    exact Fin.rev_injective h
  · intro l _
    exact ⟨Fin.rev l, Finset.mem_univ _, Fin.rev_rev l⟩
  · intro l _
    have hmat :
        colOnes (if _hm : 3 ≤ n - 1 then
          matB (n := n - 1) (by omega : 1 ≤ 3) (starTuple c) else 0) l =
          (colOnes (if _hm : 3 ≤ n - 1 then
            matB (n := n - 1) (by omega : 1 ≤ 3) c else 0) (Fin.rev l)).submatrix
            Fin.revPerm Fin.revPerm := by
      rw [dite_eq_left hn1, dite_eq_left hn1]
      ext i j
      simp only [colOnes_def, Matrix.updateCol_apply, Matrix.submatrix_apply, Fin.revPerm_apply,
        matB_star_k3 hn1 c]
      by_cases hj : j = l
      · subst hj
        simp
      · have hj' : Fin.rev j ≠ Fin.rev l := fun h ↦ hj (Fin.rev_injective h)
        rw [ite_eq_right hj, ite_eq_right hj']
    rw [hmat, perm_reindex Fin.revPerm]

/-- First minor `M(i|j)` obtained by deleting row `i` and column `j` from an
`(m + 1) × (n + 1)` matrix `M` (Definition 9). -/
def minor1 {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + 1)) (Fin (n + 1)) R)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : Matrix (Fin m) (Fin n) R :=
  M.submatrix i.succAbove j.succAbove

theorem minor1_def {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + 1)) (Fin (n + 1)) R)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    minor1 M i j = M.submatrix i.succAbove j.succAbove := rfl

@[simp]
theorem minor1_apply {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + 1)) (Fin (n + 1)) R)
    (i : Fin (m + 1)) (j : Fin (n + 1)) (r : Fin m) (c : Fin n) :
    minor1 M i j r c = M (i.succAbove r) (j.succAbove c) := rfl

/-- The index in `Fin (k + 1)` corresponding to `i₂ : Fin (k + 2)` after deleting `i₁`
(satisfying `i₁.succAbove (delIdx i₁ i₂) = i₂` whenever `i₁ ≠ i₂`). -/
def delIdx {k : ℕ} (i₁ i₂ : Fin (k + 2)) : Fin (k + 1) :=
  if h : i₁.1 < i₂.1 then ⟨i₂.1 - 1, by omega⟩
  else if h2 : i₂.1 < k + 1 then ⟨i₂.1, h2⟩
  else ⟨0, Nat.succ_pos k⟩

theorem delIdx_def {k : ℕ} (i₁ i₂ : Fin (k + 2)) :
    delIdx i₁ i₂ = if h : i₁.1 < i₂.1 then ⟨i₂.1 - 1, by omega⟩
      else if h2 : i₂.1 < k + 1 then ⟨i₂.1, h2⟩
      else ⟨0, Nat.succ_pos k⟩ := rfl

@[simp]
theorem succAbove_delIdx {k : ℕ} {i₁ i₂ : Fin (k + 2)} (hne : i₁ ≠ i₂) :
    i₁.succAbove (delIdx i₁ i₂) = i₂ := by
  have hne_val : i₁.1 ≠ i₂.1 := fun hv ↦ hne (Fin.ext hv)
  by_cases h1 : i₁.1 < i₂.1
  · let p : Fin (k + 1) := ⟨i₂.1 - 1, by omega⟩
    have hle : i₁ ≤ p.castSucc := by
      rw [Fin.le_def, Fin.val_castSucc]
      dsimp [p]
      omega
    ext
    rw [delIdx_def, dite_eq_left h1]
    change (i₁.succAbove p).1 = i₂.1
    rw [Fin.succAbove_of_le_castSucc i₁ p hle, Fin.val_succ]
    dsimp [p]
    omega
  · have h2 : i₂.1 < k + 1 := by omega
    let p : Fin (k + 1) := ⟨i₂.1, h2⟩
    have hlt : p.castSucc < i₁ := by
      rw [Fin.lt_def, Fin.val_castSucc]
      dsimp [p]
      omega
    ext
    rw [delIdx_def, dite_eq_right h1, dite_eq_left h2]
    change (i₁.succAbove p).1 = i₂.1
    rw [Fin.succAbove_of_castSucc_lt i₁ p hlt, Fin.val_castSucc]

/-- Second minor `M(i₁ i₂ | j₁ j₂)` obtained by deleting rows `i₁, i₂` and columns `j₁, j₂`
from an `(m + 2) × (n + 2)` matrix `M` (Definition 9). -/
def minor2 {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + 2)) (Fin (n + 2)) R)
    (i₁ i₂ : Fin (m + 2)) (j₁ j₂ : Fin (n + 2)) : Matrix (Fin m) (Fin n) R :=
  minor1 (minor1 M i₁ j₁) (delIdx i₁ i₂) (delIdx j₁ j₂)

theorem minor2_def {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + 2)) (Fin (n + 2)) R)
    (i₁ i₂ : Fin (m + 2)) (j₁ j₂ : Fin (n + 2)) :
    minor2 M i₁ i₂ j₁ j₂ = minor1 (minor1 M i₁ j₁) (delIdx i₁ i₂) (delIdx j₁ j₂) := rfl

@[simp]
theorem minor2_apply {m n : ℕ} {R : Type*} (M : Matrix (Fin (m + 2)) (Fin (n + 2)) R)
    (i₁ i₂ : Fin (m + 2)) (j₁ j₂ : Fin (n + 2)) (r : Fin m) (c : Fin n) :
    minor2 M i₁ i₂ j₁ j₂ r c =
      M (i₁.succAbove ((delIdx i₁ i₂).succAbove r)) (j₁.succAbove ((delIdx j₁ j₂).succAbove c)) :=
  rfl

end DefectsStarMinors

end Papers.arxiv_2109_01740
