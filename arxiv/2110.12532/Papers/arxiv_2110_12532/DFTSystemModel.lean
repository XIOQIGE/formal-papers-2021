module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswathylakshmi P, Radha Krishna Ganti,
   "Fronthaul Compression for Uplink Massive MIMO using Matrix Decomposition", arXiv:2110.12532
   (v1), https://arxiv.org/abs/2110.12532, DOI: https://doi.org/10.1109/WCNC51071.2022.9771783.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# OFDM Circular Convolution, Truncated DFT Matrix, and Frobenius Least Squares

Formalizes the uplink massive MIMO OFDM system model from Section II and Section III.A of
Aswathylakshmi P and Radha Krishna Ganti, *Fronthaul Compression for Uplink Massive MIMO using
Matrix Decomposition* (`arXiv:2110.12532v1`).

## Main declarations

- `Papers.arxiv_2110_12532.dftRoot` & `isPrimitiveRoot_dftRoot`: the primitive `N`-th root of
  unity `exp (-2πi / N)` for `N ≠ 0`.
- `Papers.arxiv_2110_12532.dftMatrixRaw` & `truncatedDFT`: the unnormalized `N × N` DFT matrix
  and its first `L` columns `F_L`, bridged to `Matrix.dftMatrix N`.
- `Papers.arxiv_2110_12532.isUnit_submatrix_truncatedDFT`, `isUnit_topLeft_truncatedDFT`,
  `mulVec_truncatedDFT_injective`, and `rank_truncatedDFT`: Vandermonde invertibility of any
  `L × L` row submatrix of `F_L` and full column rank `rank(F_L) = L` for `L ≤ N`.
- `Papers.arxiv_2110_12532.circularConv` & `dft_receivedSignalMatrix`: time-domain circular
  convolution and the frequency-domain diagonalization `F_N Y_sig = diag(F_N x) F_L H_t`.
- `Papers.arxiv_2110_12532.frobenius_norm_sq_sub_pinv_mul_le` &
  `frobenius_norm_sq_sub_mul_pinv_le`: left and right global Frobenius least-squares optimality of
  the Moore–Penrose pseudoinverse.

## Source correspondence

- Section II (unnumbered time-domain model): `circularConv`, `receivedSignalMatrix`.
- Section III.A, Eqs. (1)–(2): `dftMatrixRaw`, `truncatedDFT`, `dft_receivedSignalMatrix`.
- Appendix (full column rank `rank(F_L) = L` and `L × L` row submatrices):
  `isUnit_submatrix_truncatedDFT`, `mulVec_truncatedDFT_injective`, `rank_truncatedDFT`.

## Formalization Notes

None for the system-model identities in this module; see `README.md#formalization-notes` for
the missing rank and dimension hypotheses in Appendix Lemma 1.
-/

@[expose] public section

namespace Papers.arxiv_2110_12532

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### DFT Root of Unity and Truncated DFT Matrix -/

/-- The `N`-th DFT root of unity `ω_N = exp (-2πi / N)`. -/
noncomputable def dftRoot (N : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))

/-- Definitional unfolding of `dftRoot`. -/
theorem dftRoot_def (N : ℕ) :
    dftRoot N = Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)) := rfl

/-- For `N ≠ 0`, `dftRoot N` is a primitive `N`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_dftRoot (N : ℕ) [NeZero N] : IsPrimitiveRoot (dftRoot N) N := by
  have h := Complex.isPrimitiveRoot_exp_of_isCoprime (-1 : ℤ) N (NeZero.ne N) ⟨-1, 0, by ring⟩
  have heq : Complex.exp (2 * Real.pi * Complex.I * (((-1 : ℤ) : ℂ) / (N : ℂ))) = dftRoot N := by
    rw [dftRoot_def]
    congr 1
    push_cast
    ring
  rwa [heq] at h

/-- Powers of `dftRoot N` are injective on `Fin N` when `N ≠ 0`. -/
theorem dftRoot_pow_injective (N : ℕ) [NeZero N] :
    Function.Injective (fun k : Fin N ↦ dftRoot N ^ (k : ℕ)) := by
  intro i j hij
  exact Fin.ext ((isPrimitiveRoot_dftRoot N).injOn_pow
    (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2)) hij)

/-- Unnormalized `N × N` discrete Fourier transform matrix `(F_N)_{m, n} = ω_N^{m n}`. -/
noncomputable def dftMatrixRaw (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (m : Fin N) (n : Fin N) ↦ dftRoot N ^ ((m : ℕ) * (n : ℕ))

/-- Definitional unfolding of `dftMatrixRaw`. -/
theorem dftMatrixRaw_def (N : ℕ) :
    dftMatrixRaw N = Matrix.of fun (m : Fin N) (n : Fin N) ↦ dftRoot N ^ ((m : ℕ) * (n : ℕ)) := rfl

/-- Entrywise evaluation of `dftMatrixRaw`. -/
@[simp, grind =]
theorem dftMatrixRaw_apply (N : ℕ) (m n : Fin N) :
    dftMatrixRaw N m n = dftRoot N ^ ((m : ℕ) * (n : ℕ)) := rfl

/-- `dftMatrixRaw N` equals `√N` times the unitary `Matrix.dftMatrix N`. -/
theorem dftMatrixRaw_eq_sqrt_smul_dftMatrix (N : ℕ) [NeZero N] :
    dftMatrixRaw N = (Real.sqrt N : ℂ) • Matrix.dftMatrix N := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
  ext m n
  rw [dftMatrixRaw_apply, Matrix.smul_apply, Matrix.dftMatrix_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul, dftRoot_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The `N × L` truncated DFT matrix `F_L` consisting of the first `L` columns of `F_N`. -/
noncomputable def truncatedDFT (N L : ℕ) : Matrix (Fin N) (Fin L) ℂ :=
  Matrix.of fun (m : Fin N) (l : Fin L) ↦ dftRoot N ^ ((m : ℕ) * (l : ℕ))

/-- Definitional unfolding of `truncatedDFT`. -/
theorem truncatedDFT_def (N L : ℕ) :
    truncatedDFT N L = Matrix.of fun (m : Fin N) (l : Fin L) ↦ dftRoot N ^ ((m : ℕ) * (l : ℕ)) :=
  rfl

/-- Entrywise evaluation of `truncatedDFT`. -/
@[simp, grind =]
theorem truncatedDFT_apply (N L : ℕ) (m : Fin N) (l : Fin L) :
    truncatedDFT N L m l = dftRoot N ^ ((m : ℕ) * (l : ℕ)) := rfl

/-- For `L ≤ N`, `truncatedDFT N L` is the column submatrix of `dftMatrixRaw N` indexed by
`Fin.castLE hLN`. -/
theorem truncatedDFT_eq_submatrix {N L : ℕ} (hLN : L ≤ N) :
    truncatedDFT N L = (dftMatrixRaw N).submatrix id (Fin.castLE hLN) := by
  ext m l
  rfl

/-- Any `L × L` row submatrix of `truncatedDFT N L` indexed by `r : Fin L → Fin N` is the
Vandermonde matrix generated by `i ↦ (dftRoot N) ^ (r i)`. -/
theorem submatrix_truncatedDFT_eq_vandermonde (N L : ℕ) (r : Fin L → Fin N) :
    (truncatedDFT N L).submatrix r id =
      Matrix.vandermonde (fun i : Fin L ↦ dftRoot N ^ (r i : ℕ)) := by
  ext i j
  simp [pow_mul]

/-- For `L ≤ N` and any injective row selection `r : Fin L → Fin N`, the `L × L` submatrix
`(truncatedDFT N L).submatrix r id` is a unit in `Matrix (Fin L) (Fin L) ℂ`. -/
theorem isUnit_submatrix_truncatedDFT {N L : ℕ} (hLN : L ≤ N)
    {r : Fin L → Fin N} (hr : Function.Injective r) :
    IsUnit ((truncatedDFT N L).submatrix r id) := by
  by_cases hL : L = 0
  · subst hL
    have heq : (truncatedDFT N 0).submatrix r id =
        (1 : Matrix (Fin 0) (Fin 0) ℂ) := Subsingleton.elim _ _
    rw [heq]
    exact isUnit_one
  · have : NeZero N := ⟨by omega⟩
    rw [submatrix_truncatedDFT_eq_vandermonde, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    exact hr (dftRoot_pow_injective N hij)

/-- The leading `L × L` submatrix of `truncatedDFT N L` is the Vandermonde matrix generated by
`i ↦ (dftRoot N) ^ i`. -/
theorem topLeft_truncatedDFT_eq_vandermonde {N L : ℕ} (hLN : L ≤ N) :
    (truncatedDFT N L).submatrix (Fin.castLE hLN) id =
      Matrix.vandermonde (fun i : Fin L ↦ dftRoot N ^ (i : ℕ)) :=
  submatrix_truncatedDFT_eq_vandermonde N L (Fin.castLE hLN)

/-- For `L ≤ N`, the leading `L × L` submatrix of `truncatedDFT N L` is a unit in `Matrix (Fin L)
(Fin L) ℂ`. -/
theorem isUnit_topLeft_truncatedDFT {N L : ℕ} (hLN : L ≤ N) :
    IsUnit ((truncatedDFT N L).submatrix (Fin.castLE hLN) id) :=
  isUnit_submatrix_truncatedDFT hLN (Fin.castLE_injective hLN)

/-- For `L ≤ N`, `(truncatedDFT N L).mulVec` is injective. -/
theorem mulVec_truncatedDFT_injective {N L : ℕ} (hLN : L ≤ N) :
    Function.Injective (truncatedDFT N L).mulVec := by
  intro u v huv
  have htop : ((truncatedDFT N L).submatrix (Fin.castLE hLN) id) *ᵥ u =
      ((truncatedDFT N L).submatrix (Fin.castLE hLN) id) *ᵥ v := by
    ext i
    exact congrFun huv (Fin.castLE hLN i)
  exact (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_topLeft_truncatedDFT hLN)) htop

/-- For `L ≤ N`, `truncatedDFT N L` has full column rank `L`. -/
theorem rank_truncatedDFT {N L : ℕ} (hLN : L ≤ N) :
    (truncatedDFT N L).rank = L := by
  rw [(truncatedDFT N L).rank_eq_card_iff_mulVec_injective.mpr (mulVec_truncatedDFT_injective hLN),
    Fintype.card_fin]

/-! ### Time-Domain Circular Convolution and Frequency-Domain Diagonalization -/

/-- Cyclic shift index `(n - k) mod N` on `Fin N` for `0 < N`. -/
def cyclicSubIndex {N : ℕ} (hN : 0 < N) (n k : Fin N) : Fin N :=
  ⟨((n : ℕ) + N - (k : ℕ)) % N, Nat.mod_lt _ hN⟩

/-- Circular convolution `(x ⊛ h)[n] = ∑_{k=0}^{N-1} x[(n - k) mod N] h[k]` on `Fin N → ℂ`. -/
def circularConv {N : ℕ} (hN : 0 < N) (x h : Fin N → ℂ) (n : Fin N) : ℂ :=
  ∑ k : Fin N, x (cyclicSubIndex hN n k) * h k

/-- Zero-padding an `L`-tap time-domain channel vector `h : Fin L → ℂ` to length `N ≥ L`. -/
def zeroPadVec {N L : ℕ} (_hLN : L ≤ N) (h : Fin L → ℂ) (k : Fin N) : ℂ :=
  if hk : (k : ℕ) < L then h ⟨k, hk⟩ else 0

/-- Noise-free time-domain received matrix `Y_sig ∈ ℂ^{N × N_r}` generated by user symbol vector
`x : Fin N → ℂ` and `L`-tap multi-path channel matrix `H_t ∈ ℂ^{L × N_r}`. -/
def receivedSignalMatrix {N L Nr : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (x : Fin N → ℂ) (Ht : Matrix (Fin L) (Fin Nr) ℂ) : Matrix (Fin N) (Fin Nr) ℂ :=
  Matrix.of fun n r ↦ circularConv hN x (zeroPadVec hLN (fun l ↦ Ht l r)) n

private lemma dftRoot_pow_mod {N : ℕ} [NeZero N] (a : ℕ) :
    dftRoot N ^ (a % N) = dftRoot N ^ a := by
  have hpowN : dftRoot N ^ N = 1 := (isPrimitiveRoot_dftRoot N).pow_eq_one
  conv_rhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, hpowN, one_pow, one_mul]

private lemma dft_circularConv_apply {N : ℕ} (hN : 0 < N) (x h : Fin N → ℂ) (m : Fin N) :
    (dftMatrixRaw N *ᵥ circularConv hN x h) m =
      (dftMatrixRaw N *ᵥ x) m * (dftMatrixRaw N *ᵥ h) m := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  simp only [Matrix.mulVec, dotProduct, dftMatrixRaw_apply, circularConv]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hleft : ∀ n : Fin N, (((cyclicSubIndex hN n k : Fin N) : ℕ) + (k : ℕ)) % N = (n : ℕ) := by
    intro n
    dsimp [cyclicSubIndex]
    have h1 : ((n : ℕ) + N - (k : ℕ) + (k : ℕ)) = (n : ℕ) + N := by omega
    rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt n.2]
  have hinj : Function.Injective (fun n : Fin N ↦ cyclicSubIndex hN n k) := by
    intro n₁ n₂ h12
    have h := congrArg (fun j : Fin N ↦ ((j : ℕ) + (k : ℕ)) % N) h12
    dsimp only at h
    rw [hleft n₁, hleft n₂] at h
    exact Fin.ext h
  let σ : Fin N ≃ Fin N := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  refine Fintype.sum_equiv σ _ _ fun n ↦ ?_
  have hphase : dftRoot N ^ ((m : ℕ) * (n : ℕ)) =
      dftRoot N ^ ((m : ℕ) * ((cyclicSubIndex hN n k : Fin N) : ℕ)) *
        dftRoot N ^ ((m : ℕ) * (k : ℕ)) := by
    rw [← pow_add, ← Nat.mul_add,
      ← dftRoot_pow_mod ((m : ℕ) * (((cyclicSubIndex hN n k : Fin N) : ℕ) + (k : ℕ))),
      ← Nat.mul_mod_mod, hleft n, dftRoot_pow_mod]
  have hσ : σ n = cyclicSubIndex hN n k := rfl
  rw [hσ, hphase]
  ring

private lemma dft_zeroPadVec_apply {N L : ℕ} (hLN : L ≤ N) (h : Fin L → ℂ) (m : Fin N) :
    (dftMatrixRaw N *ᵥ zeroPadVec hLN h) m = (truncatedDFT N L *ᵥ h) m := by
  simp only [Matrix.mulVec, dotProduct, dftMatrixRaw_apply, truncatedDFT_apply]
  have himg : (∑ l : Fin L, dftRoot N ^ ((m : ℕ) * (l : ℕ)) * h l) =
      ∑ k ∈ Finset.univ.image (Fin.castLE hLN),
        dftRoot N ^ ((m : ℕ) * (k : ℕ)) * zeroPadVec hLN h k := by
    rw [Finset.sum_image (fun _ _ _ _ h1 ↦ Fin.castLE_injective hLN h1)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [zeroPadVec, l.2]
  rw [himg]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  have hnotlt : ¬ (k : ℕ) < L := by
    intro hlt
    exact hk (Finset.mem_image.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simp [zeroPadVec, hnotlt]

/-- **DFT Circular-Convolution Diagonalization (Eqs. (1)–(2))**: Applying the `N × N` DFT matrix
`F_N` to the time-domain received matrix `Y_sig` yields `diag(F_N x) * F_L * H_t`. -/
theorem dft_receivedSignalMatrix {N L Nr : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (x : Fin N → ℂ) (Ht : Matrix (Fin L) (Fin Nr) ℂ) :
    dftMatrixRaw N * receivedSignalMatrix hN hLN x Ht =
      Matrix.diagonal (dftMatrixRaw N *ᵥ x) * truncatedDFT N L * Ht := by
  ext m r
  have hcol : (dftMatrixRaw N * receivedSignalMatrix hN hLN x Ht) m r =
      (dftMatrixRaw N *ᵥ circularConv hN x (zeroPadVec hLN (fun l ↦ Ht l r))) m := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, receivedSignalMatrix]
  rw [hcol, dft_circularConv_apply, dft_zeroPadVec_apply, Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.diagonal, Matrix.mulVec, dotProduct]

/-! ### Frobenius Norm Orthogonality and Matrix Least Squares -/

/-- Complex Frobenius inner product `⟪A, B⟫_F = ∑ i, ∑ j, star (A i j) * B i j`. -/
def frobeniusInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) : ℂ :=
  ∑ i, ∑ j, star (A i j) * B i j

/-- Polarization expansion `‖A + B‖_F^2 = ‖A‖_F^2 + ‖B‖_F^2 + 2 Re ⟪A, B⟫_F`. -/
theorem frobenius_norm_sq_add {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * (frobeniusInner A B).re := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
    Matrix.frobenius_norm_sq_eq_sum_normSq, frobeniusInner, Complex.re_sum]
  simp_rw [Complex.re_sum, Matrix.add_apply, Complex.normSq_add, Finset.sum_add_distrib]
  have hterm : ∀ i j, (A i j * (starRingEnd ℂ) (B i j)).re = (star (A i j) * B i j).re := by
    intro i j
    rw [← Complex.conj_re, map_mul, starRingEnd_self_apply]
    rfl
  simp_rw [hterm, ← Finset.mul_sum]

/-- Pythagorean identity for orthogonal matrices under the Frobenius inner product. -/
theorem frobenius_norm_sq_add_of_inner_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A B : Matrix m n ℂ} (h : frobeniusInner A B = 0) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_add, h, Complex.zero_re, mul_zero, add_zero]

/-- Trace formula for `frobeniusInner`: `frobeniusInner A B = (Aᴴ * B).trace`. -/
theorem frobeniusInner_eq_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    frobeniusInner A B = (Aᴴ * B).trace := by
  simp only [frobeniusInner, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  exact Finset.sum_comm

/-- **Global Left Frobenius Least-Squares Optimality of `A.pinv * Y`**: for any complex matrices
`A : Matrix m n ℂ`, `Y : Matrix m p ℂ`, and `H : Matrix n p ℂ`, `H* = A.pinv * Y` globally
minimizes `‖Y - A * H‖_F^2`. -/
theorem frobenius_norm_sq_sub_pinv_mul_le {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℂ) (Y : Matrix m p ℂ) (H : Matrix n p ℂ) :
    ‖Y - A * (A.pinv * Y)‖ ^ 2 ≤ ‖Y - A * H‖ ^ 2 := by
  set R₀ := Y - A * (A.pinv * Y)
  set D := A * (A.pinv * Y - H)
  have hdecomp : Y - A * H = R₀ + D := by
    dsimp [R₀, D]
    rw [Matrix.mul_sub]
    abel
  have horth : frobeniusInner R₀ D = 0 := by
    rw [frobeniusInner_eq_trace_conjTranspose_mul]
    have hprod : R₀ᴴ * D = 0 := by
      have hherm : (A * A.pinv)ᴴ = A * A.pinv := A.isHermitian_mul_pinv.eq
      calc R₀ᴴ * D
          = (Yᴴ - Yᴴ * (A * A.pinv)ᴴ) * (A * (A.pinv * Y - H)) := by
              simp only [R₀, D, Matrix.conjTranspose_sub, ← Matrix.mul_assoc A A.pinv Y,
                Matrix.conjTranspose_mul]
        _ = (Yᴴ * A - Yᴴ * (A * A.pinv) * A) * (A.pinv * Y - H) := by
              rw [hherm, Matrix.sub_mul, ← Matrix.mul_assoc Yᴴ A,
                ← Matrix.mul_assoc (Yᴴ * (A * A.pinv)) A, ← Matrix.sub_mul]
        _ = 0 := by
              rw [Matrix.mul_assoc Yᴴ (A * A.pinv) A, A.mul_pinv_mul_self, sub_self,
                Matrix.zero_mul]
    rw [hprod, Matrix.trace_zero]
  rw [hdecomp, frobenius_norm_sq_add_of_inner_eq_zero horth]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma frobenius_norm_sq_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : ‖Mᴴ‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
    Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.normSq_conj]

/-- **Global Right Frobenius Least-Squares Optimality of `Y * B.pinv`**: for any complex matrices
`Y : Matrix m p ℂ`, `B : Matrix n p ℂ`, and `X : Matrix m n ℂ`, `X* = Y * B.pinv` globally
minimizes `‖Y - X * B‖_F^2`. -/
theorem frobenius_norm_sq_sub_mul_pinv_le {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p]
    (Y : Matrix m p ℂ) (B : Matrix n p ℂ) (X : Matrix m n ℂ) :
    ‖Y - (Y * B.pinv) * B‖ ^ 2 ≤ ‖Y - X * B‖ ^ 2 := by
  have h := frobenius_norm_sq_sub_pinv_mul_le Bᴴ Yᴴ Xᴴ
  have hlhs : ‖Y - (Y * B.pinv) * B‖ ^ 2 = ‖Yᴴ - Bᴴ * (Bᴴ.pinv * Yᴴ)‖ ^ 2 := by
    rw [← frobenius_norm_sq_conjTranspose]
    congr 2
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.pinv_conjTranspose]
  have hrhs : ‖Y - X * B‖ ^ 2 = ‖Yᴴ - Bᴴ * Xᴴ‖ ^ 2 := by
    rw [← frobenius_norm_sq_conjTranspose]
    congr 2
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  rw [hlhs, hrhs]
  exact h

end Papers.arxiv_2110_12532
