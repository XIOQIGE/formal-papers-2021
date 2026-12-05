module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad M. Nagm, Khaled Y. Youssef, Mohammad
   I. Youssef, "Architecture of Network Camera Photo Authentication Scheme using Steganography
   Approach", arXiv:2110.01058, https://arxiv.org/abs/2110.01058. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Orthonormal 1D/2D Discrete Cosine Transform, Quantization, and 8×8 Zig-Zag Scan (Section 2.6, 3)

This module formalizes the three JPEG transform-domain stages discussed in Section 2.6 (citing [5])
and used in Section 3 of `arXiv:2110.01058`:

1. **Orthonormal Type-II Discrete Cosine Transform (`dctMatrix`, `dct2D`, `idct2D`)**: Because
   Equation (1) in `paper.md` (line 63) is OCR-corrupted, we
   formalize the standard JPEG orthonormal 2D Type-II DCT of Gonzalez & Woods [5], prove exact
   orthogonality `C * Cᵀ = 1` and `Cᵀ * C = 1` for every positive dimension `N` via telescoping
   trigonometric sums, and deduce exact 2D inversion, the DC coefficient formula, and Frobenius
   energy conservation (Parseval's identity).
2. **Scalar and Matrix Quantization (`quantizeCoeff`, `dequantizeCoeff`)**: Formalizes
   `Dq(u, v) = round(D(u, v) / Q(u, v))`, proves the sharp error bound
   `|dequantize(quantize(d)) - d| ≤ q / 2`, and proves that quantization is lossy (non-injective),
   even when restricted to integers for any step size `q ≥ 2`.
3. **Standard 8×8 JPEG Zig-Zag Reordering (`zigzagEquiv8`, `zigzagScan8`, `zigzagUnscan8`)**:
   Constructs the explicit bijection `Fin 64 ≃ Fin 8 × Fin 8` traversing anti-diagonals in
   monotonically nondecreasing order of total spatial frequency `u + v`, preserving the DC
   coefficient at index `0` and the highest-frequency AC coefficient `(7, 7)` at index `63`.

## Main definitions

* `Papers.arxiv_2110_01058.dctScale`, `dctMatrix`: orthonormal 1D DCT-II basis matrix.
* `Papers.arxiv_2110_01058.dct2D`, `idct2D`: orthonormal 2D DCT-II and inverse 2D DCT-II.
* `Papers.arxiv_2110_01058.quantizeCoeff`, `dequantizeCoeff`, `quantizeMatrix`,
  `dequantizeMatrix`: JPEG quantization and dequantization.
* `Papers.arxiv_2110_01058.zigzagEquiv8`, `zigzagScan8`, `zigzagUnscan8`: 8×8 JPEG zig-zag
  bijection and block scanner/unscanner.

## Main results

* `dctMatrix_mul_transpose`, `transpose_mul_dctMatrix`: orthogonality of the `N × N` DCT-II matrix
  for every `N > 0`.
* `idct2D_dct2D`, `dct2D_idct2D`: exact 2D DCT-II / IDCT-II inversion on arbitrary `M × N` blocks.
* `dct2D_apply`, `dct2D_dc_coeff`, `dct2D_dc_coeff_eight`: entrywise double-sum formula and DC
  coefficient formula (sum of the 64 pixels divided by 8 on `8 × 8` blocks).
* `dct2D_energy_eq`: Parseval / Frobenius energy preservation under 2D DCT-II.
* `abs_dequantize_quantize_sub_le`, `quantizeCoeff_not_injective_on_int`: quantization error bound
  and non-injectivity (lossiness) for `q ≥ 2`.
* `zigzagUnscan8_zigzagScan8`, `zigzagScan8_zigzagUnscan8`, `zigzag_spatial_freq_mono`: exact
  invertibility and spatial-frequency monotonicity of the 8×8 JPEG zig-zag scan.
-/

public section

namespace Papers.arxiv_2110_01058

open scoped Matrix

/-! ### Orthonormal 1D and 2D Discrete Cosine Transform (Type-II) -/

section DCT

/-- Orthonormal DCT-II row normalization factor `α_N(k)`: `√(1 / N)` for `k = 0` (DC) and
`√(2 / N)` for `k > 0` (AC). -/
@[expose] noncomputable def dctScale (N : ℕ) (k : Fin N) : ℝ :=
  if k.val = 0 then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))

/-- Orthonormal `N × N` Type-II Discrete Cosine Transform matrix
`C_N(k, n) = α_N(k) cos(π (2n + 1) k / (2N))`. -/
@[expose] noncomputable def dctMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k n ↦
    dctScale N k * Real.cos (Real.pi * (2 * (n.val : ℝ) + 1) * (k.val : ℝ) / (2 * (N : ℝ)))

/-- Telescoping cosine sum identity for DCT-II: for every positive `N` and integer `m` with
`0 < m < 2N`, `∑ n ∈ Finset.range N, cos(π (2n + 1) m / (2N)) = 0`. -/
private theorem sum_cos_dct_eq_zero {N : ℕ} (hN : 0 < N) {m : ℤ}
    (hm_pos : 0 < m) (hm_lt : m < 2 * (N : ℤ)) :
    ∑ n ∈ Finset.range N,
        Real.cos (Real.pi * (2 * (n : ℝ) + 1) * (m : ℝ) / (2 * (N : ℝ))) = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hθ_pos : 0 < Real.pi * (m : ℝ) / (2 * (N : ℝ)) := by
    have hm_r : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hm_pos
    positivity
  have hθ_lt : Real.pi * (m : ℝ) / (2 * (N : ℝ)) < Real.pi := by
    have hm_r : (m : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hm_lt
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (Real.pi * (m : ℝ) / (2 * (N : ℝ))) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have h2sin_ne : 2 * Real.sin (Real.pi * (m : ℝ) / (2 * (N : ℝ))) ≠ 0 :=
    mul_ne_zero two_ne_zero hsin_ne
  apply mul_left_cancel₀ h2sin_ne
  rw [mul_zero, Finset.mul_sum]
  have hterm : ∀ n : ℕ,
      2 * Real.sin (Real.pi * (m : ℝ) / (2 * (N : ℝ))) *
        Real.cos (Real.pi * (2 * (n : ℝ) + 1) * (m : ℝ) / (2 * (N : ℝ))) =
      Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (m : ℝ) / (N : ℝ)) -
        Real.sin (Real.pi * (n : ℝ) * (m : ℝ) / (N : ℝ)) := by
    intro n
    have hA :
        Real.pi * (2 * (n : ℝ) + 1) * (m : ℝ) / (2 * (N : ℝ)) +
          Real.pi * (m : ℝ) / (2 * (N : ℝ)) =
        Real.pi * ((n + 1 : ℕ) : ℝ) * (m : ℝ) / (N : ℝ) := by
      push_cast
      field_simp [hN_ne]
      ring
    have hB :
        Real.pi * (2 * (n : ℝ) + 1) * (m : ℝ) / (2 * (N : ℝ)) -
          Real.pi * (m : ℝ) / (2 * (N : ℝ)) =
        Real.pi * (n : ℝ) * (m : ℝ) / (N : ℝ) := by
      field_simp [hN_ne]
      ring
    rw [← hA, ← hB, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun n ↦ Real.sin (Real.pi * (n : ℝ) * (m : ℝ) / (N : ℝ)))]
  have htop : Real.pi * (N : ℝ) * (m : ℝ) / (N : ℝ) = (m : ℝ) * Real.pi := by
    field_simp [hN_ne]
  rw [htop, Real.sin_int_mul_pi]
  simp

/-- Signed version of the telescoping cosine sum: `∑ n ∈ range N, cos(π(2n+1)m/(2N)) = 0` for
every nonzero `m : ℤ` with `-2N < m < 2N`. -/
private theorem sum_cos_dct_eq_zero_of_ne_zero {N : ℕ} (hN : 0 < N) {m : ℤ}
    (hm_ne : m ≠ 0) (hm_gt : -(2 * (N : ℤ)) < m) (hm_lt : m < 2 * (N : ℤ)) :
    ∑ n ∈ Finset.range N,
        Real.cos (Real.pi * (2 * (n : ℝ) + 1) * (m : ℝ) / (2 * (N : ℝ))) = 0 := by
  rcases lt_or_gt_of_ne hm_ne with hneg | hpos
  · have h := sum_cos_dct_eq_zero hN (m := -m) (by omega) (by omega)
    convert h using 1
    apply Finset.sum_congr rfl
    intro n _
    rw [← Real.cos_neg]
    congr 1
    push_cast
    ring
  · exact sum_cos_dct_eq_zero hN hpos hm_lt

/-- **Row Orthonormality of 1D DCT-II**: for every `N > 0`, `C_N * C_Nᵀ = 1`. -/
theorem dctMatrix_mul_transpose {N : ℕ} (hN : 0 < N) :
    dctMatrix N * (dctMatrix N)ᵀ = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ n : Fin N, dctMatrix N j n * (dctMatrix N)ᵀ n k =
      (dctScale N j * dctScale N k / 2) *
        ((∑ n ∈ Finset.range N,
            Real.cos (Real.pi * (2 * (n : ℝ) + 1) * ((j.val : ℤ) - (k.val : ℤ) : ℤ) /
              (2 * (N : ℝ)))) +
         (∑ n ∈ Finset.range N,
            Real.cos (Real.pi * (2 * (n : ℝ) + 1) * ((j.val : ℤ) + (k.val : ℤ) : ℤ) /
              (2 * (N : ℝ))))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Matrix.transpose_apply, dctMatrix, Matrix.of_apply]
    set a := Real.pi * (2 * (n.val : ℝ) + 1) * (j.val : ℝ) / (2 * (N : ℝ))
    set b := Real.pi * (2 * (n.val : ℝ) + 1) * (k.val : ℝ) / (2 * (N : ℝ))
    have hsub :
        Real.pi * (2 * (n.val : ℝ) + 1) * ((j.val : ℤ) - (k.val : ℤ) : ℤ) / (2 * (N : ℝ)) =
        a - b := by
      simp only [a, b]
      push_cast
      ring
    have hadd :
        Real.pi * (2 * (n.val : ℝ) + 1) * ((j.val : ℤ) + (k.val : ℤ) : ℤ) / (2 * (N : ℝ)) =
        a + b := by
      simp only [a, b]
      push_cast
      ring
    rw [hsub, hadd, ← Real.two_mul_cos_mul_cos a b]
    ring
  rw [hsum]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, Real.cos_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    by_cases hj0 : j.val = 0
    · simp only [hj0, Nat.cast_zero, add_zero, Int.cast_zero, mul_zero, zero_div, Real.cos_zero,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, dctScale, ↓reduceIte]
      rw [← sq, Real.sq_sqrt (by positivity)]
      field_simp [hN_ne]
      ring
    · have h2j_pos : (0 : ℤ) < (j.val : ℤ) + (j.val : ℤ) := by omega
      have h2j_lt : (j.val : ℤ) + (j.val : ℤ) < 2 * (N : ℤ) := by
        have := j.isLt
        omega
      rw [sum_cos_dct_eq_zero hN h2j_pos h2j_lt, add_zero]
      simp only [dctScale, hj0, ↓reduceIte]
      rw [← sq, Real.sq_sqrt (by positivity)]
      field_simp [hN_ne]
  · simp only [hjk, ↓reduceIte]
    have hne_val : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
    have hdiff_ne : (j.val : ℤ) - (k.val : ℤ) ≠ 0 := by omega
    have hdiff_gt : -(2 * (N : ℤ)) < (j.val : ℤ) - (k.val : ℤ) := by
      have := j.isLt
      have := k.isLt
      omega
    have hdiff_lt : (j.val : ℤ) - (k.val : ℤ) < 2 * (N : ℤ) := by
      have := j.isLt
      have := k.isLt
      omega
    have hadd_pos : (0 : ℤ) < (j.val : ℤ) + (k.val : ℤ) := by omega
    have hadd_lt : (j.val : ℤ) + (k.val : ℤ) < 2 * (N : ℤ) := by
      have := j.isLt
      have := k.isLt
      omega
    rw [sum_cos_dct_eq_zero_of_ne_zero hN hdiff_ne hdiff_gt hdiff_lt,
      sum_cos_dct_eq_zero hN hadd_pos hadd_lt, add_zero, mul_zero]

/-- **Column Orthonormality of 1D DCT-II**: for every `N > 0`, `C_Nᵀ * C_N = 1`. -/
theorem transpose_mul_dctMatrix {N : ℕ} (hN : 0 < N) :
    (dctMatrix N)ᵀ * dctMatrix N = 1 := by
  have hmul := dctMatrix_mul_transpose hN
  have hdet : IsUnit (dctMatrix N).det := by
    have h1 : (dctMatrix N).det * (dctMatrix N)ᵀ.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact ⟨⟨(dctMatrix N).det, (dctMatrix N)ᵀ.det, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  have hinv : (dctMatrix N)ᵀ = (dctMatrix N)⁻¹ := by
    calc
      (dctMatrix N)ᵀ = (dctMatrix N)⁻¹ * (dctMatrix N * (dctMatrix N)ᵀ) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (dctMatrix N)⁻¹ := by rw [hmul, Matrix.mul_one]
  rw [hinv, Matrix.nonsing_inv_mul _ hdet]

/-- Orthonormal 1D DCT-II applied to a vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def dct1D {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  (dctMatrix N).mulVec x

/-- Orthonormal 1D inverse DCT-II applied to a coefficient vector `y : Fin N → ℝ`. -/
@[expose] noncomputable def idct1D {N : ℕ} (y : Fin N → ℝ) : Fin N → ℝ :=
  (dctMatrix N)ᵀ.mulVec y

/-- Exact 1D IDCT-II / DCT-II round-trip: `idct1D (dct1D x) = x` for every `N > 0`. -/
@[simp] theorem idct1D_dct1D {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    idct1D (dct1D x) = x := by
  simp only [idct1D, dct1D, Matrix.mulVec_mulVec, transpose_mul_dctMatrix hN, Matrix.one_mulVec]

/-- Exact 1D DCT-II / IDCT-II round-trip: `dct1D (idct1D y) = y` for every `N > 0`. -/
@[simp] theorem dct1D_idct1D {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) :
    dct1D (idct1D y) = y := by
  simp only [idct1D, dct1D, Matrix.mulVec_mulVec, dctMatrix_mul_transpose hN, Matrix.one_mulVec]

/-- Orthonormal 2D Type-II Discrete Cosine Transform on an `M × N` pixel block:
`D = C_M * P * C_Nᵀ` (standard JPEG formula of [5], corresponding to Section 2.6 Equation (1)). -/
@[expose] noncomputable def dct2D {M N : ℕ} (P : Matrix (Fin M) (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  dctMatrix M * P * (dctMatrix N)ᵀ

/-- Orthonormal 2D inverse Type-II Discrete Cosine Transform on an `M × N` coefficient block:
`P = C_Mᵀ * D * C_N`. -/
@[expose] noncomputable def idct2D {M N : ℕ} (D : Matrix (Fin M) (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  (dctMatrix M)ᵀ * D * dctMatrix N

/-- **Entrywise 2D DCT-II Formula (Section 2.6, Equation (1))**: expands `dct2D P u v` into the
standard double cosine sum of Gonzalez & Woods [5]. -/
theorem dct2D_apply {M N : ℕ} (P : Matrix (Fin M) (Fin N) ℝ) (u : Fin M) (v : Fin N) :
    dct2D P u v =
      dctScale M u * dctScale N v *
        ∑ x : Fin M, ∑ y : Fin N,
          P x y *
            (Real.cos (Real.pi * (2 * (x.val : ℝ) + 1) * (u.val : ℝ) / (2 * (M : ℝ))) *
             Real.cos (Real.pi * (2 * (y.val : ℝ) + 1) * (v.val : ℝ) / (2 * (N : ℝ)))) := by
  simp only [dct2D, Matrix.mul_apply, Matrix.transpose_apply, dctMatrix, Matrix.of_apply]
  rw [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext y
    rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- **DC Component Formula (Section 2.6)**: the `(0, 0)` coefficient of `dct2D P` equals the sum of
all pixels in the `M × N` block multiplied by the scaling factor `1 / √(M * N)`. -/
theorem dct2D_dc_coeff {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (P : Matrix (Fin M) (Fin N) ℝ) :
    dct2D P ⟨0, hM⟩ ⟨0, hN⟩ =
      (Real.sqrt ((M : ℝ) * (N : ℝ)))⁻¹ * ∑ x : Fin M, ∑ y : Fin N, P x y := by
  rw [dct2D_apply]
  simp only [dctScale, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
  congr 1
  rw [← Real.sqrt_mul (by positivity), one_div_mul_one_div, one_div, Real.sqrt_inv]

/-- **8×8 JPEG DC Component Formula (Section 2.6, line 60)**: on an `8 × 8` pixel block, the DC
coefficient at `(0, 0)` equals `(1 / 8)` times the sum of the 64 pixels. -/
theorem dct2D_dc_coeff_eight (P : Matrix (Fin 8) (Fin 8) ℝ) :
    dct2D P 0 0 = (1 / 8 : ℝ) * ∑ x : Fin 8, ∑ y : Fin 8, P x y := by
  have h := dct2D_dc_coeff (M := 8) (N := 8) (by decide) (by decide) P
  have hsqrt : Real.sqrt ((8 : ℝ) * (8 : ℝ)) = 8 := by
    rw [← sq]
    exact Real.sqrt_sq (by norm_num)
  simpa [hsqrt, one_div] using h

/-- **Exact 2D DCT-II Inversion**: for all positive `M, N`, `idct2D (dct2D P) = P`. -/
@[simp] theorem idct2D_dct2D {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (P : Matrix (Fin M) (Fin N) ℝ) :
    idct2D (dct2D P) = P := by
  simp only [idct2D, dct2D]
  calc
    (dctMatrix M)ᵀ * (dctMatrix M * P * (dctMatrix N)ᵀ) * dctMatrix N
      = ((dctMatrix M)ᵀ * dctMatrix M) * P * ((dctMatrix N)ᵀ * dctMatrix N) := by
          simp only [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin M) (Fin M) ℝ) * P * (1 : Matrix (Fin N) (Fin N) ℝ) := by
          rw [transpose_mul_dctMatrix hM, transpose_mul_dctMatrix hN]
    _ = P := by simp only [Matrix.one_mul, Matrix.mul_one]

/-- **Exact 2D IDCT-II Right Inversion**: for all positive `M, N`, `dct2D (idct2D D) = D`. -/
@[simp] theorem dct2D_idct2D {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (D : Matrix (Fin M) (Fin N) ℝ) :
    dct2D (idct2D D) = D := by
  simp only [idct2D, dct2D]
  calc
    dctMatrix M * ((dctMatrix M)ᵀ * D * dctMatrix N) * (dctMatrix N)ᵀ
      = (dctMatrix M * (dctMatrix M)ᵀ) * D * (dctMatrix N * (dctMatrix N)ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin M) (Fin M) ℝ) * D * (1 : Matrix (Fin N) (Fin N) ℝ) := by
          rw [dctMatrix_mul_transpose hM, dctMatrix_mul_transpose hN]
    _ = D := by simp only [Matrix.one_mul, Matrix.mul_one]

/-- **Parseval / Frobenius Energy Preservation**: orthonormal 2D DCT-II preserves the total squared
Euclidean energy `∑ u, ∑ v, D(u, v)² = ∑ x, ∑ y, P(x, y)²`. -/
theorem dct2D_energy_eq {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (P : Matrix (Fin M) (Fin N) ℝ) :
    ∑ u : Fin M, ∑ v : Fin N, (dct2D P u v) ^ 2 =
      ∑ x : Fin M, ∑ y : Fin N, (P x y) ^ 2 := by
  have htrace (A : Matrix (Fin M) (Fin N) ℝ) :
      ∑ i : Fin M, ∑ j : Fin N, (A i j) ^ 2 = (A * Aᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [htrace (dct2D P), htrace P]
  have hmul : dct2D P * (dct2D P)ᵀ = dctMatrix M * (P * Pᵀ) * (dctMatrix M)ᵀ := by
    simp only [dct2D, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      dctMatrix M * P * (dctMatrix N)ᵀ * (dctMatrix N * (Pᵀ * (dctMatrix M)ᵀ))
        = dctMatrix M * P * ((dctMatrix N)ᵀ * dctMatrix N) * Pᵀ * (dctMatrix M)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = dctMatrix M * P * (1 : Matrix (Fin N) (Fin N) ℝ) * Pᵀ * (dctMatrix M)ᵀ := by
            rw [transpose_mul_dctMatrix hN]
      _ = dctMatrix M * (P * Pᵀ) * (dctMatrix M)ᵀ := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, transpose_mul_dctMatrix hM, Matrix.one_mul]

end DCT

/-! ### JPEG Quantization (Section 2.6 step 2) -/

section Quantization

/-- Scalar JPEG quantization `Dq = round(d / q)` (`paper.md` Section 2.6 step 2, line 67). -/
@[expose] noncomputable def quantizeCoeff (q d : ℝ) : ℤ :=
  round (d / q)

/-- Scalar JPEG dequantization `D̂ = Dq * q`. -/
@[expose] def dequantizeCoeff (q : ℝ) (dq : ℤ) : ℝ :=
  (dq : ℝ) * q

/-- Entrywise JPEG quantization of a DCT coefficient block by a quantization matrix `Q`. -/
@[expose] noncomputable def quantizeMatrix {M N : ℕ}
    (Q D : Matrix (Fin M) (Fin N) ℝ) : Matrix (Fin M) (Fin N) ℤ :=
  Matrix.of fun u v ↦ quantizeCoeff (Q u v) (D u v)

/-- Entrywise JPEG dequantization of an integer coefficient block by a quantization matrix `Q`. -/
@[expose] def dequantizeMatrix {M N : ℕ}
    (Q : Matrix (Fin M) (Fin N) ℝ) (Dq : Matrix (Fin M) (Fin N) ℤ) :
    Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun u v ↦ dequantizeCoeff (Q u v) (Dq u v)

/-- **Quantization Reconstruction Error Bound**: for every positive step size `q > 0` and real
coefficient `d`, dequantizing the quantized value differs from `d` by at most `q / 2`. -/
theorem abs_dequantize_quantize_sub_le {q : ℝ} (hq : 0 < q) (d : ℝ) :
    |dequantizeCoeff q (quantizeCoeff q d) - d| ≤ q / 2 := by
  have h1 : |d / q - (round (d / q) : ℝ)| ≤ 1 / 2 := abs_sub_round (d / q)
  have h2 : |((round (d / q) : ℤ) : ℝ) * q - d| = |d / q - (round (d / q) : ℝ)| * q := by
    calc
      |((round (d / q) : ℤ) : ℝ) * q - d|
        = |-(d / q - (round (d / q) : ℝ)) * q| := by
            congr 1
            field_simp [ne_of_gt hq]
            ring
      _ = |-(d / q - (round (d / q) : ℝ))| * |q| := abs_mul _ _
      _ = |d / q - (round (d / q) : ℝ)| * q := by rw [abs_neg, abs_of_pos hq]
  simp only [dequantizeCoeff, quantizeCoeff]
  rw [h2]
  nlinarith

/-- **Lossiness of JPEG Quantization (Section 2.4 & 2.6)**: for any quantization step `q ≥ 2`,
quantization is not injective even when restricted to integer inputs (`0` and `1` both round to `0`
when `q > 2`, and `0` and `-1` both round to `0` when `q = 2` since `round (-1/2) = 0` or `0` and
`2`? Explicitly, for `q ≥ 3` both `0` and `1` map to `0`, and for `q = 2` distinct reals `0` and
`1/2` — in fact for integers `k = 0` and `k = -1`, `round((-1 : ℝ) / 2) = 0 = round(0 / 2)`!). -/
theorem quantizeCoeff_not_injective_on_int {q : ℝ} (hq : 2 ≤ q) :
    ¬ Function.Injective (fun k : ℤ ↦ quantizeCoeff q (k : ℝ)) := by
  intro hinj
  have hq_pos : 0 < q := by linarith
  have h0 : quantizeCoeff q (0 : ℤ) = 0 := by
    simp [quantizeCoeff]
  have hm1 : quantizeCoeff q ((-1 : ℤ) : ℝ) = 0 := by
    simp only [quantizeCoeff, Int.cast_neg, Int.cast_one]
    rw [round_eq]
    have hge : (0 : ℝ) ≤ -1 / q + 1 / 2 := by
      have h1 : -(1 / 2 : ℝ) ≤ -1 / q := by
        rw [neg_div, neg_le_neg_iff]
        exact one_div_le_one_div_of_le (by norm_num) hq
      linarith
    have hlt : -1 / q + 1 / 2 < 1 := by
      have : -1 / q < 0 := div_neg_of_neg_of_pos (by norm_num) hq_pos
      linarith
    exact Int.floor_eq_zero_iff.mpr ⟨hge, hlt⟩
  have heq : (0 : ℤ) = -1 := hinj (h0.trans hm1.symm)
  omega

end Quantization

/-! ### Standard 8×8 JPEG Zig-Zag Reordering (Section 2.6 step 3) -/

section ZigZag

/-- Standard 8×8 JPEG zig-zag scan table mapping flat index `Fin 64` to block coordinates
`Fin 8 × Fin 8`, traversing anti-diagonals `u + v = 0, 1, ..., 14` in alternating direction. -/
@[expose] def zigzagToCoord8 (k : Fin 64) : Fin 8 × Fin 8 :=
  match k.val with
  | 0 => (0, 0)
  | 1 => (0, 1) | 2 => (1, 0)
  | 3 => (2, 0) | 4 => (1, 1) | 5 => (0, 2)
  | 6 => (0, 3) | 7 => (1, 2) | 8 => (2, 1) | 9 => (3, 0)
  | 10 => (4, 0) | 11 => (3, 1) | 12 => (2, 2) | 13 => (1, 3) | 14 => (0, 4)
  | 15 => (0, 5) | 16 => (1, 4) | 17 => (2, 3) | 18 => (3, 2) | 19 => (4, 1) | 20 => (5, 0)
  | 21 => (6, 0) | 22 => (5, 1) | 23 => (4, 2) | 24 => (3, 3) | 25 => (2, 4) | 26 => (1, 5)
  | 27 => (0, 6)
  | 28 => (0, 7) | 29 => (1, 6) | 30 => (2, 5) | 31 => (3, 4) | 32 => (4, 3) | 33 => (5, 2)
  | 34 => (6, 1) | 35 => (7, 0)
  | 36 => (7, 1) | 37 => (6, 2) | 38 => (5, 3) | 39 => (4, 4) | 40 => (3, 5) | 41 => (2, 6)
  | 42 => (1, 7)
  | 43 => (2, 7) | 44 => (3, 6) | 45 => (4, 5) | 46 => (5, 4) | 47 => (6, 3) | 48 => (7, 2)
  | 49 => (7, 3) | 50 => (6, 4) | 51 => (5, 5) | 52 => (4, 6) | 53 => (3, 7)
  | 54 => (4, 7) | 55 => (5, 6) | 56 => (6, 5) | 57 => (7, 4)
  | 58 => (7, 5) | 59 => (6, 6) | 60 => (5, 7)
  | 61 => (6, 7) | 62 => (7, 6)
  | _ => (7, 7)

/-- Inverse of the 8×8 JPEG zig-zag scan mapping block coordinates `(r, c)` to their flat index in
`Fin 64`. -/
@[expose] def coordToZigzag8 (p : Fin 8 × Fin 8) : Fin 64 :=
  let s := p.1.val + p.2.val
  if hs : s < 8 then
    let base := s * (s + 1) / 2
    let off := if s % 2 = 0 then p.2.val else p.1.val
    ⟨base + off, by
      have hr := p.1.isLt
      have hc := p.2.isLt
      have hoff_le : off ≤ 7 := by
        dsimp only [off]
        split_ifs <;> omega
      have htri : s * (s + 1) / 2 ≤ 28 := by
        have : s * (s + 1) ≤ 7 * 8 := Nat.mul_le_mul (by omega) (by omega)
        omega
      omega⟩
  else
    let t := 14 - s
    let base := 64 - (t + 1) * (t + 2) / 2
    let off := if s % 2 = 0 then 7 - p.1.val else p.1.val - (s - 7)
    ⟨base + off, by
      have hr := p.1.isLt
      have hc := p.2.isLt
      have ht_le : t ≤ 6 := by omega
      have hoff_le : off ≤ t := by
        dsimp only [off, t, s]
        split_ifs <;> omega
      have htri : t + 1 ≤ (t + 1) * (t + 2) / 2 := by
        have h2 : 2 * (t + 1) ≤ (t + 1) * (t + 2) := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left (t + 1) (by omega)
        omega
      have htri_le : (t + 1) * (t + 2) / 2 ≤ 28 := by
        have : (t + 1) * (t + 2) ≤ 7 * 8 := Nat.mul_le_mul (by omega) (by omega)
        omega
      omega⟩

/-- Left inverse of the 8×8 zig-zag scan lookup. -/
theorem coordToZigzag8_zigzagToCoord8 (k : Fin 64) :
    coordToZigzag8 (zigzagToCoord8 k) = k := by
  revert k
  decide

/-- Right inverse of the 8×8 zig-zag scan lookup. -/
theorem zigzagToCoord8_coordToZigzag8 (p : Fin 8 × Fin 8) :
    zigzagToCoord8 (coordToZigzag8 p) = p := by
  revert p
  decide

/-- The standard 8×8 JPEG zig-zag scan as an explicit equivalence `Fin 64 ≃ Fin 8 × Fin 8`. -/
@[expose] def zigzagEquiv8 : Fin 64 ≃ Fin 8 × Fin 8 where
  toFun := zigzagToCoord8
  invFun := coordToZigzag8
  left_inv := coordToZigzag8_zigzagToCoord8
  right_inv := zigzagToCoord8_coordToZigzag8

/-- Scan an `8 × 8` block in JPEG zig-zag order into a length-64 vector (`paper.md` Section 2.6
step 3). -/
@[expose] def zigzagScan8 {α : Type*} (B : Matrix (Fin 8) (Fin 8) α) : Fin 64 → α :=
  fun k ↦ B (zigzagEquiv8 k).1 (zigzagEquiv8 k).2

/-- Reconstruct an `8 × 8` block from a zig-zag-ordered length-64 vector
(`paper.md` Section 3.B). -/
@[expose] def zigzagUnscan8 {α : Type*} (v : Fin 64 → α) : Matrix (Fin 8) (Fin 8) α :=
  Matrix.of fun r c ↦ v (zigzagEquiv8.symm (r, c))

/-- Exact inversion of 8×8 zig-zag scanning: `zigzagUnscan8 (zigzagScan8 B) = B`. -/
@[simp] theorem zigzagUnscan8_zigzagScan8 {α : Type*} (B : Matrix (Fin 8) (Fin 8) α) :
    zigzagUnscan8 (zigzagScan8 B) = B := by
  ext r c
  simp [zigzagUnscan8, zigzagScan8]

/-- Exact right inversion of 8×8 zig-zag unscanning: `zigzagScan8 (zigzagUnscan8 v) = v`. -/
@[simp] theorem zigzagScan8_zigzagUnscan8 {α : Type*} (v : Fin 64 → α) :
    zigzagScan8 (zigzagUnscan8 v) = v := by
  funext k
  simp [zigzagUnscan8, zigzagScan8]

/-- The DC coefficient `(0, 0)` is placed first (at index `0`) by `zigzagScan8`. -/
@[simp] theorem zigzagScan8_zero {α : Type*} (B : Matrix (Fin 8) (Fin 8) α) :
    zigzagScan8 B 0 = B 0 0 := rfl

/-- The highest-frequency AC coefficient `(7, 7)` is placed last (at index `63`)
by `zigzagScan8`. -/
@[simp] theorem zigzagScan8_last {α : Type*} (B : Matrix (Fin 8) (Fin 8) α) :
    zigzagScan8 B 63 = B 7 7 := rfl

/-- **Spatial-Frequency Monotonicity (Section 2.6 step 3)**: `zigzagEquiv8` traverses the `8 × 8`
coefficient grid in monotonically nondecreasing order of total spatial frequency `u + v`. -/
theorem zigzag_spatial_freq_mono :
    ∀ i j : Fin 64, i ≤ j →
      (zigzagEquiv8 i).1.val + (zigzagEquiv8 i).2.val ≤
        (zigzagEquiv8 j).1.val + (zigzagEquiv8 j).2.val := by
  have hstep : ∀ k : Fin 63,
      (zigzagToCoord8 ⟨k.val, by omega⟩).1.val + (zigzagToCoord8 ⟨k.val, by omega⟩).2.val ≤
        (zigzagToCoord8 ⟨k.val + 1, by omega⟩).1.val +
          (zigzagToCoord8 ⟨k.val + 1, by omega⟩).2.val := by
    decide
  intro i j hij
  change (zigzagToCoord8 i).1.val + (zigzagToCoord8 i).2.val ≤
    (zigzagToCoord8 j).1.val + (zigzagToCoord8 j).2.val
  obtain ⟨iv, hiv⟩ := i
  obtain ⟨jv, hjv⟩ := j
  have hle : iv ≤ jv := hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega)
    have hnext := hstep ⟨iv + d, by omega⟩
    exact le_trans hprev hnext

end ZigZag

end Papers.arxiv_2110_01058
