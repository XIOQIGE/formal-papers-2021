module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Baddoo, Benjamin Herrmann,
   Beverley J. McKeon, J. Nathan Kutz, Steven L. Brunton, "Physics-informed dynamic mode
   decomposition (piDMD)", arXiv:2112.04307 (v1), https://arxiv.org/abs/2112.04307. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04307.Defs
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Analysis.Approximation.PronyMethod.Hankel
public import PaperLib.Analysis.SignRegularity.Basic
import Mathlib.Analysis.Matrix.Order

/-!
# Toeplitz and Hankel piDMD (`arXiv:2112.04307v1`, Appendix A.5)

This module formalizes Appendix A.5 (`Ap:toeplitz`) of Baddoo et al.,
"Physics-informed dynamic mode decomposition (piDMD)" (`arXiv:2112.04307v1`):
- Embedding of every `n × n` Toeplitz matrix as the top-left `n × n` block of a `2n × 2n`
  circulant matrix and exact Fourier parameterization via the unitary `2n × 2n` DFT matrix.
- The Fourier-domain Toeplitz objective (`Eq:costToeplitz`), its exact quadratic expansion in terms
  of the Hadamard Gram matrix `H = (IHat * IHatᴴ) ⊙ (XHat * XHatᴴ).map star` and right-hand side
  `d = diag (IHat * Y * XHatᴴ)`, positive semidefiniteness of `H`, the normal-equation optimality
  characterization `H *ᵥ aHat = d` (`Eq:toeplitzSol`), and an explicit minimizer via `H.pinv`.
- Reduction of the Hankel piDMD problem to Toeplitz piDMD via the unitary exchange matrix `J`.
- Concrete `2 × 2` nontrivial Toeplitz and Hankel piDMD non-vacuity witnesses.
-/

namespace Papers.arxiv_2112_04307

open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

public section

/-! ### 1. Circulant Embedding and Fourier Parameterization of Toeplitz Matrices -/

/-- The `n × 2n` selection matrix `[I_n, 0]` extracting the leading `n` rows or columns of a
`2n × 2n` matrix. -/
def toeplitzPad (n : ℕ) (𝕜 : Type*) [Zero 𝕜] [One 𝕜] : Matrix (Fin n) (Fin (2 * n)) 𝕜 :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Definitional unfolding of `toeplitzPad`. -/
theorem toeplitzPad_def (n : ℕ) (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    toeplitzPad n 𝕜 = Matrix.of fun (i : Fin n) (j : Fin (2 * n)) ↦
      if i.1 = j.1 then (1 : 𝕜) else 0 := by rfl

/-- Entry formula for `toeplitzPad`. -/
@[simp]
theorem toeplitzPad_apply (n : ℕ) (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (i : Fin n) (j : Fin (2 * n)) :
    toeplitzPad n 𝕜 i j = if i.1 = j.1 then 1 else 0 := by rfl

/-- Left multiplication by `toeplitzPad n 𝕜` selects the first `n` rows. -/
theorem toeplitzPad_mul_apply {n : ℕ} {m 𝕜 : Type*} [Semiring 𝕜]
    (B : Matrix (Fin (2 * n)) m 𝕜) (i : Fin n) (k : m) :
    (toeplitzPad n 𝕜 * B) i k = B ⟨i.1, by omega⟩ k := by
  rw [Matrix.mul_apply]
  have hsum :
      ∑ l : Fin (2 * n), toeplitzPad n 𝕜 i l * B l k =
        ∑ l : Fin (2 * n), if l = ⟨i.1, by omega⟩ then B l k else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [toeplitzPad_apply]
    by_cases h : l = ⟨i.1, by omega⟩
    · subst h; simp
    · have hne : i.1 ≠ l.1 := fun heq ↦ h (Fin.ext heq.symm)
      simp [h, hne]
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Right multiplication by `(toeplitzPad n 𝕜)ᴴ` selects the first `n` columns. -/
theorem mul_toeplitzPad_conjTranspose_apply {n : ℕ} {m 𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (B : Matrix m (Fin (2 * n)) 𝕜) (k : m) (j : Fin n) :
    (B * (toeplitzPad n 𝕜)ᴴ) k j = B k ⟨j.1, by omega⟩ := by
  rw [Matrix.mul_apply]
  have hsum :
      ∑ l : Fin (2 * n), B k l * (toeplitzPad n 𝕜)ᴴ l j =
        ∑ l : Fin (2 * n), if l = ⟨j.1, by omega⟩ then B k l else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.conjTranspose_apply, toeplitzPad_apply]
    by_cases h : l = ⟨j.1, by omega⟩
    · subst h; simp
    · have hne : j.1 ≠ l.1 := fun heq ↦ h (Fin.ext heq.symm)
      simp [h, hne]
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Sandwiching a `2n × 2n` matrix `C` by `toeplitzPad` extracts its top-left `n × n` block. -/
theorem toeplitzPad_mul_mul_conjTranspose_apply {n : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (C : Matrix (Fin (2 * n)) (Fin (2 * n)) 𝕜) (i j : Fin n) :
    (toeplitzPad n 𝕜 * C * (toeplitzPad n 𝕜)ᴴ) i j = C ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  rw [mul_toeplitzPad_conjTranspose_apply, toeplitzPad_mul_apply]

private lemma fin_sub_val_of_le {N : ℕ} {a b : Fin N} (h : b.1 ≤ a.1) :
    (a - b).1 = a.1 - b.1 := by
  rw [Fin.val_sub]
  have hmod : N - b.1 + a.1 = (a.1 - b.1) + N := by omega
  rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma fin_sub_val_of_lt {N : ℕ} {a b : Fin N} (h : a.1 < b.1) :
    (a - b).1 = N + a.1 - b.1 := by
  rw [Fin.val_sub]
  have heq : N - b.1 + a.1 = N + a.1 - b.1 := by omega
  rw [heq, Nat.mod_eq_of_lt (by omega)]

/-- Every `n × n` matrix is Toeplitz if and only if it is the top-left `n × n` block of a
`2n × 2n` circulant matrix (Appendix A.5, `appendices.tex:355-371`). -/
theorem isToeplitz_iff_exists_circulant {n : ℕ} {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    A.IsToeplitz ↔ ∃ c : Fin (2 * n) → 𝕜,
      A = toeplitzPad n 𝕜 * Matrix.circulant c * (toeplitzPad n 𝕜)ᴴ := by
  constructor
  · intro hA
    rcases (Matrix.isToeplitz_iff_exists_toeplitz A).mp hA with ⟨t, rfl⟩
    refine ⟨fun k ↦ if k.1 < n then t (k.1 : ℤ)
      else if k.1 = n then 0 else t ((k.1 : ℤ) - (2 * n : ℤ)), ?_⟩
    ext i j
    rw [toeplitzPad_mul_mul_conjTranspose_apply, Matrix.circulant_apply, Matrix.toeplitz_apply]
    by_cases hji : j.1 ≤ i.1
    · have hsub : ((⟨i.1, by omega⟩ : Fin (2 * n)) - ⟨j.1, by omega⟩).1 = i.1 - j.1 :=
        fin_sub_val_of_le (a := ⟨i.1, by omega⟩) (b := ⟨j.1, by omega⟩) hji
      rw [hsub, ite_eq_left_iff.mpr fun h ↦ by omega]
      congr 1
      rw [Nat.cast_sub hji]
    · have hij : i.1 < j.1 := by omega
      have hsub : ((⟨i.1, by omega⟩ : Fin (2 * n)) - ⟨j.1, by omega⟩).1 = 2 * n + i.1 - j.1 :=
        fin_sub_val_of_lt (a := ⟨i.1, by omega⟩) (b := ⟨j.1, by omega⟩) hij
      rw [hsub, ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
      congr 1
      have hle : j.1 ≤ 2 * n + i.1 := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]
      push_cast
      ring
  · rintro ⟨c, rfl⟩ i j i' j' hij
    rw [toeplitzPad_mul_mul_conjTranspose_apply, toeplitzPad_mul_mul_conjTranspose_apply,
      Matrix.circulant_apply, Matrix.circulant_apply]
    congr 1
    apply Fin.ext
    by_cases hji : j.1 ≤ i.1
    · have hji' : j'.1 ≤ i'.1 := by omega
      have h1 : ((⟨i.1, by omega⟩ : Fin (2 * n)) - ⟨j.1, by omega⟩).1 = i.1 - j.1 :=
        fin_sub_val_of_le (a := ⟨i.1, by omega⟩) (b := ⟨j.1, by omega⟩) hji
      have h2 : ((⟨i'.1, by omega⟩ : Fin (2 * n)) - ⟨j'.1, by omega⟩).1 = i'.1 - j'.1 :=
        fin_sub_val_of_le (a := ⟨i'.1, by omega⟩) (b := ⟨j'.1, by omega⟩) hji'
      rw [h1, h2]
      omega
    · have hij_lt : i.1 < j.1 := by omega
      have hij' : i'.1 < j'.1 := by omega
      have h1 : ((⟨i.1, by omega⟩ : Fin (2 * n)) - ⟨j.1, by omega⟩).1 = 2 * n + i.1 - j.1 :=
        fin_sub_val_of_lt (a := ⟨i.1, by omega⟩) (b := ⟨j.1, by omega⟩) hij_lt
      have h2 : ((⟨i'.1, by omega⟩ : Fin (2 * n)) - ⟨j'.1, by omega⟩).1 = 2 * n + i'.1 - j'.1 :=
        fin_sub_val_of_lt (a := ⟨i'.1, by omega⟩) (b := ⟨j'.1, by omega⟩) hij'
      rw [h1, h2]
      omega

private lemma dftMatrix_conjTranspose_apply (N : ℕ) (i j : Fin N) :
    (Matrix.dftMatrix N)ᴴ i j =
      ((Real.sqrt N : ℂ)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (i : ℂ) / (N : ℂ)) := by
  rw [Matrix.conjTranspose_apply, Matrix.dftMatrix_apply, star_mul', RCLike.star_def,
    ← Complex.exp_conj]
  simp only [map_inv₀, Complex.conj_ofReal, map_div₀, map_mul, map_neg, map_ofNat,
    Complex.conj_I, Complex.conj_natCast]
  ring_nf

private lemma exp_dft_sub (N : ℕ) [NeZero N] (i j k : Fin N) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((i - j : Fin N) : ℂ) / (N : ℂ)) := by
  rw [← Complex.exp_add]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hji : j.1 ≤ i.1
  · have hcast : ((i - j : Fin N).1 : ℂ) = (i : ℂ) - (j : ℂ) := by
      rw [fin_sub_val_of_le hji, Nat.cast_sub hji]
    congr 1; rw [hcast]; ring
  · have hij : i.1 < j.1 := by omega
    have hcast : (i : ℂ) - (j : ℂ) = ((i - j : Fin N).1 : ℂ) - (N : ℂ) := by
      have hle : j.1 ≤ N + i.1 := by omega
      rw [fin_sub_val_of_lt hij, Nat.cast_sub hle, Nat.cast_add]; ring
    have hexp :
        2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ) +
            -2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ) =
          2 * Real.pi * Complex.I * (k : ℂ) * ((i - j : Fin N).1 : ℂ) / (N : ℂ) +
            ((-((k.1 : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hdiff :
          2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ) +
              -2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ) =
            2 * Real.pi * Complex.I * (k : ℂ) * ((i : ℂ) - (j : ℂ)) / (N : ℂ) := by ring
      rw [hdiff, hcast]
      field_simp [hN0]
      simp only [Int.cast_neg, Int.cast_natCast]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Conjugating any diagonal matrix by the unitary DFT matrix produces a circulant matrix. -/
theorem dftMatrix_conjTranspose_mul_diagonal_mul_dftMatrix (N : ℕ) [NeZero N] (d : Fin N → ℂ) :
    (Matrix.dftMatrix N)ᴴ * Matrix.diagonal d * Matrix.dftMatrix N =
      Matrix.circulant (fun r ↦ ((Real.sqrt N : ℂ)⁻¹) * ((Matrix.dftMatrix N)ᴴ *ᵥ d) r) := by
  ext i j
  rw [Matrix.circulant_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, dftMatrix_conjTranspose_apply, Matrix.dftMatrix_apply,
    dftMatrix_conjTranspose_apply]
  have hexp := exp_dft_sub N i j k
  calc
    (Real.sqrt N : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ)) *
          d k *
          ((Real.sqrt N : ℂ)⁻¹ *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)))
      = (Real.sqrt N : ℂ)⁻¹ * ((Real.sqrt N : ℂ)⁻¹ *
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ))) * d k) := by
        ring
    _ = (Real.sqrt N : ℂ)⁻¹ * ((Real.sqrt N : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((i - j : Fin N) : ℂ) / (N : ℂ)) *
          d k) := by rw [hexp]

/-- Every circulant matrix is diagonalized by the unitary DFT matrix:
`circulant c = (dftMatrix N)ᴴ * diagonal ((√N) • (dftMatrix N *ᵥ c)) * dftMatrix N`. -/
theorem circulant_eq_dftMatrix_conjTranspose_mul_diagonal_mul_dftMatrix (N : ℕ) [NeZero N]
    (c : Fin N → ℂ) :
    Matrix.circulant c =
      (Matrix.dftMatrix N)ᴴ *
        Matrix.diagonal ((Real.sqrt N : ℂ) • (Matrix.dftMatrix N *ᵥ c)) *
        Matrix.dftMatrix N := by
  rw [dftMatrix_conjTranspose_mul_diagonal_mul_dftMatrix]
  congr 1
  ext r
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))).ne'
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec,
    Matrix.dftMatrix_conjTranspose_mul_self, Matrix.one_mulVec]
  field_simp [hsqrt]

/-- The `2n × n` Fourier-padded selection matrix `IHat = dftMatrix (2 * n) * (toeplitzPad n ℂ)ᴴ`
(Appendix A.5, `appendices.tex:385`). -/
noncomputable def toeplitzIHat (n : ℕ) : Matrix (Fin (2 * n)) (Fin n) ℂ :=
  Matrix.dftMatrix (2 * n) * (toeplitzPad n ℂ)ᴴ

/-- Definitional unfolding of `toeplitzIHat`. -/
theorem toeplitzIHat_def (n : ℕ) :
    toeplitzIHat n = Matrix.dftMatrix (2 * n) * (toeplitzPad n ℂ)ᴴ := by rfl

/-- The `2n × m` Fourier-padded snapshot matrix `XHat = dftMatrix (2 * n) * (toeplitzPad n ℂ)ᴴ * X`
(Appendix A.5, `appendices.tex:386`). -/
noncomputable def toeplitzXHat {n : ℕ} {m : Type*} (X : Matrix (Fin n) m ℂ) :
    Matrix (Fin (2 * n)) m ℂ :=
  toeplitzIHat n * X

/-- Definitional unfolding of `toeplitzXHat`. -/
theorem toeplitzXHat_def {n : ℕ} {m : Type*} (X : Matrix (Fin n) m ℂ) :
    toeplitzXHat X = toeplitzIHat n * X := by rfl

/-- Applying the Fourier-parameterized Toeplitz operator to `X` yields
`(toeplitzIHat n)ᴴ * diagonal aHat * toeplitzXHat X` (Appendix A.5, `Eq:costToeplitz`). -/
theorem toeplitzIHat_conjTranspose_mul_diagonal_mul_toeplitzIHat_mul {n : ℕ} {m : Type*}
    (aHat : Fin (2 * n) → ℂ) (X : Matrix (Fin n) m ℂ) :
    ((toeplitzIHat n)ᴴ * Matrix.diagonal aHat * toeplitzIHat n) * X =
      (toeplitzIHat n)ᴴ * Matrix.diagonal aHat * toeplitzXHat X := by
  rw [toeplitzXHat_def]
  simp only [Matrix.mul_assoc]

/-- Exact Fourier parameterization of complex `n × n` Toeplitz matrices for `n ≥ 1`:
`A` is Toeplitz if and only if `A = (toeplitzIHat n)ᴴ * diagonal aHat * toeplitzIHat n` for some
`aHat : Fin (2 * n) → ℂ` (Appendix A.5, `appendices.tex:373-386`). -/
theorem isToeplitz_iff_exists_fourier {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) :
    A.IsToeplitz ↔ ∃ aHat : Fin (2 * n) → ℂ,
      A = (toeplitzIHat n)ᴴ * Matrix.diagonal aHat * toeplitzIHat n := by
  have : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
  rw [isToeplitz_iff_exists_circulant]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨(Real.sqrt ((2 * n : ℕ) : ℝ) : ℂ) • (Matrix.dftMatrix (2 * n) *ᵥ c), ?_⟩
    rw [circulant_eq_dftMatrix_conjTranspose_mul_diagonal_mul_dftMatrix (2 * n) c,
      toeplitzIHat_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  · rintro ⟨aHat, rfl⟩
    refine ⟨fun r ↦ ((Real.sqrt ((2 * n : ℕ) : ℝ) : ℂ)⁻¹) *
      ((Matrix.dftMatrix (2 * n))ᴴ *ᵥ aHat) r, ?_⟩
    rw [← dftMatrix_conjTranspose_mul_diagonal_mul_dftMatrix (2 * n) aHat,
      toeplitzIHat_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]

/-! ### 2. Fourier-Domain Toeplitz Objective and Hadamard Normal Equations -/

/-- The linear evaluation map `aHat ↦ IHatᴴ * diagonal aHat * XHat` appearing in the Fourier-domain
Toeplitz Procrustes objective (`Eq:costToeplitz`). -/
def toeplitzEval {k n m : Type*} [Fintype k] [DecidableEq k]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (aHat : k → ℂ) : Matrix n m ℂ :=
  IHatᴴ * Matrix.diagonal aHat * XHat

/-- Definitional unfolding of `toeplitzEval`. -/
theorem toeplitzEval_def {k n m : Type*} [Fintype k] [DecidableEq k]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (aHat : k → ℂ) :
    toeplitzEval IHat XHat aHat = IHatᴴ * Matrix.diagonal aHat * XHat := by rfl

/-- The Hadamard Gram matrix `H = (IHat * IHatᴴ) ⊙ (XHat * XHatᴴ).map star` (`Eq:toeplitzSol`). -/
def toeplitzGram {k n m : Type*} [Fintype n] [Fintype m]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) : Matrix k k ℂ :=
  (IHat * IHatᴴ) ⊙ (XHat * XHatᴴ).map star

/-- Definitional unfolding of `toeplitzGram`. -/
theorem toeplitzGram_def {k n m : Type*} [Fintype n] [Fintype m]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) :
    toeplitzGram IHat XHat = (IHat * IHatᴴ) ⊙ (XHat * XHatᴴ).map star := by rfl

/-- Entry formula for `toeplitzGram`. -/
@[simp]
theorem toeplitzGram_apply {k n m : Type*} [Fintype n] [Fintype m]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (p q : k) :
    toeplitzGram IHat XHat p q = (IHat * IHatᴴ) p q * star ((XHat * XHatᴴ) p q) := by rfl

/-- The right-hand side vector `d = diag (IHat * Y * XHatᴴ)` (`Eq:toeplitzSol`). -/
def toeplitzRhs {k n m : Type*} [Fintype n] [Fintype m]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (Y : Matrix n m ℂ) : k → ℂ :=
  Matrix.diag (IHat * Y * XHatᴴ)

/-- Definitional unfolding of `toeplitzRhs`. -/
theorem toeplitzRhs_def {k n m : Type*} [Fintype n] [Fintype m]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (Y : Matrix n m ℂ) :
    toeplitzRhs IHat XHat Y = Matrix.diag (IHat * Y * XHatᴴ) := by rfl

/-- Entry formula for `toeplitzRhs`. -/
@[simp]
theorem toeplitzRhs_apply {k n m : Type*} [Fintype n] [Fintype m]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (Y : Matrix n m ℂ) (p : k) :
    toeplitzRhs IHat XHat Y p = (IHat * Y * XHatᴴ) p p := by rfl

private lemma toeplitzEval_add {k n m : Type*} [Fintype k] [DecidableEq k]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (a b : k → ℂ) :
    toeplitzEval IHat XHat (a + b) =
      toeplitzEval IHat XHat a + toeplitzEval IHat XHat b := by
  rw [toeplitzEval_def, toeplitzEval_def, toeplitzEval_def,
    show Matrix.diagonal (a + b) = Matrix.diagonal a + Matrix.diagonal b from
      (Matrix.diagonal_add a b).symm,
    Matrix.mul_add, Matrix.add_mul]

private lemma toeplitzEval_smul {k n m : Type*} [Fintype k] [DecidableEq k]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (c : ℂ) (a : k → ℂ) :
    toeplitzEval IHat XHat (c • a) = c • toeplitzEval IHat XHat a := by
  simp only [toeplitzEval_def, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

private lemma conjTranspose_diagonal_eq {k : Type*} [DecidableEq k] (a : k → ℂ) :
    (Matrix.diagonal a)ᴴ = Matrix.diagonal (star a) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]

private lemma trace_toeplitzEval_conjTranspose_mul_Y {k n m : Type*}
    [Fintype k] [Fintype n] [Fintype m] [DecidableEq k]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (Y : Matrix n m ℂ) (v : k → ℂ) :
    ((toeplitzEval IHat XHat v)ᴴ * Y).trace = star v ⬝ᵥ toeplitzRhs IHat XHat Y := by
  rw [toeplitzEval_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, conjTranspose_diagonal_eq]
  have hcyc :
      (XHatᴴ * (Matrix.diagonal (star v) * IHat) * Y).trace =
        (Matrix.diagonal (star v) * (IHat * Y * XHatᴴ)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, toeplitzRhs_apply]

private lemma trace_toeplitzEval_conjTranspose_mul_toeplitzEval {k n m : Type*}
    [Fintype k] [Fintype n] [Fintype m] [DecidableEq k]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (v a : k → ℂ) :
    ((toeplitzEval IHat XHat v)ᴴ * toeplitzEval IHat XHat a).trace =
      star v ⬝ᵥ (toeplitzGram IHat XHat *ᵥ a) := by
  rw [toeplitzEval_def, toeplitzEval_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, conjTranspose_diagonal_eq]
  have hcyc :
      (XHatᴴ * (Matrix.diagonal (star v) * IHat) * (IHatᴴ * Matrix.diagonal a * XHat)).trace =
        (Matrix.diagonal (star v) * (IHat * IHatᴴ) * Matrix.diagonal a * (XHat * XHatᴴ)).trace := by
    calc
      (XHatᴴ * (Matrix.diagonal (star v) * IHat) * (IHatᴴ * Matrix.diagonal a * XHat)).trace
        = (XHatᴴ *
            (Matrix.diagonal (star v) * (IHat * IHatᴴ) * Matrix.diagonal a * XHat)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal (star v) * (IHat * IHatᴴ) * Matrix.diagonal a * XHat) *
            XHatᴴ).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (star v) * (IHat * IHatᴴ) * Matrix.diagonal a *
            (XHat * XHatᴴ)).trace := by
          simp only [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, toeplitzGram_apply]
  have hHerm : star ((XHat * XHatᴴ) p q) = (XHat * XHatᴴ) q p := by
    have h := (Matrix.posSemidef_self_mul_conjTranspose XHat).isHermitian.apply q p
    simpa [Matrix.conjTranspose_apply] using h
  rw [hHerm]
  ring

/-- The Hadamard Gram matrix `toeplitzGram IHat XHat` is positive semidefinite. -/
theorem posSemidef_toeplitzGram {k n m : Type*} [Finite k] [Fintype n] [Fintype m]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) :
    (toeplitzGram IHat XHat).PosSemidef := by
  have := Fintype.ofFinite k
  rw [toeplitzGram_def]
  have h1 : (IHat * IHatᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose IHat
  have hmap : (XHat * XHatᴴ).map star = (XHat.map star) * (XHat.map star)ᴴ := by
    ext p q
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
      star_star]
  have h2 : ((XHat * XHatᴴ).map star).PosSemidef := by
    rw [hmap]
    exact Matrix.posSemidef_self_mul_conjTranspose (XHat.map star)
  exact h1.hadamard h2

/-- Squared Frobenius norm of `toeplitzEval IHat XHat aHat` as the Hermitian quadratic form of
`toeplitzGram IHat XHat`. -/
theorem frobenius_norm_sq_toeplitzEval {k n m : Type*}
    [Fintype k] [Fintype n] [Fintype m] [DecidableEq k]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (aHat : k → ℂ) :
    ‖toeplitzEval IHat XHat aHat‖ ^ 2 =
      RCLike.re (star aHat ⬝ᵥ (toeplitzGram IHat XHat *ᵥ aHat)) := by
  rw [frobenius_norm_sq_eq_re_trace, trace_toeplitzEval_conjTranspose_mul_toeplitzEval]

/-- Exact quadratic expansion of the Fourier-domain Toeplitz objective (`Eq:costToeplitz`). -/
theorem frobenius_norm_sq_toeplitzEval_sub {k n m : Type*}
    [Fintype k] [Fintype n] [Fintype m] [DecidableEq k]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (Y : Matrix n m ℂ) (aHat : k → ℂ) :
    ‖toeplitzEval IHat XHat aHat - Y‖ ^ 2 =
      RCLike.re (star aHat ⬝ᵥ (toeplitzGram IHat XHat *ᵥ aHat)) -
        2 * RCLike.re (star aHat ⬝ᵥ toeplitzRhs IHat XHat Y) + ‖Y‖ ^ 2 := by
  rw [frobenius_norm_sq_sub, frobenius_norm_sq_toeplitzEval,
    trace_toeplitzEval_conjTranspose_mul_Y]

private lemma frobenius_norm_sq_toeplitzEval_perturb {k n m : Type*}
    [Fintype k] [Fintype n] [Fintype m] [DecidableEq k]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (Y : Matrix n m ℂ) (a v : k → ℂ) :
    ‖toeplitzEval IHat XHat (a + v) - Y‖ ^ 2 =
      ‖toeplitzEval IHat XHat a - Y‖ ^ 2 +
        2 * RCLike.re (star v ⬝ᵥ (toeplitzGram IHat XHat *ᵥ a - toeplitzRhs IHat XHat Y)) +
        ‖toeplitzEval IHat XHat v‖ ^ 2 := by
  have hsplit : toeplitzEval IHat XHat (a + v) - Y =
      toeplitzEval IHat XHat v + (toeplitzEval IHat XHat a - Y) := by
    rw [toeplitzEval_add]; abel
  rw [hsplit, frobenius_norm_sq_add, Matrix.mul_sub, Matrix.trace_sub,
    trace_toeplitzEval_conjTranspose_mul_toeplitzEval,
    trace_toeplitzEval_conjTranspose_mul_Y, ← dotProduct_sub]
  ring

private lemma re_star_dotProduct_self_eq_sum_norm_sq {k : Type*} [Fintype k] (r : k → ℂ) :
    RCLike.re (star r ⬝ᵥ r) = ∑ p : k, ‖r p‖ ^ 2 := by
  rw [dotProduct, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, mul_comm, RCLike.mul_conj, ← map_pow, RCLike.ofReal_re]

/-- Variational optimality characterization (`Eq:toeplitzSol`): `aHat` minimizes
`b ↦ ‖toeplitzEval IHat XHat b - Y‖` over all `b : k → ℂ` if and only if it solves the Hadamard
normal equation `toeplitzGram IHat XHat *ᵥ aHat = toeplitzRhs IHat XHat Y`. -/
theorem toeplitzEval_isMin_iff_normalEq {k n m : Type*}
    [Fintype k] [Fintype n] [Fintype m] [DecidableEq k]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (Y : Matrix n m ℂ) (aHat : k → ℂ) :
    (∀ b : k → ℂ, ‖toeplitzEval IHat XHat aHat - Y‖ ≤ ‖toeplitzEval IHat XHat b - Y‖) ↔
      toeplitzGram IHat XHat *ᵥ aHat = toeplitzRhs IHat XHat Y := by
  constructor
  · intro hmin
    set r : k → ℂ := toeplitzGram IHat XHat *ᵥ aHat - toeplitzRhs IHat XHat Y
    set S : ℝ := ∑ p : k, ‖r p‖ ^ 2
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS_zero : S = 0 := by
      by_contra hne
      have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hne)
      set t : ℝ := S / (‖toeplitzEval IHat XHat r‖ ^ 2 + 1)
      have hden_pos : 0 < ‖toeplitzEval IHat XHat r‖ ^ 2 + 1 := by positivity
      have ht_pos : 0 < t := div_pos hS_pos hden_pos
      have hle := hmin (aHat + (-(t : ℂ)) • r)
      have hsq : ‖toeplitzEval IHat XHat aHat - Y‖ ^ 2 ≤
          ‖toeplitzEval IHat XHat (aHat + (-(t : ℂ)) • r) - Y‖ ^ 2 := by
        nlinarith [norm_nonneg (toeplitzEval IHat XHat aHat - Y),
          norm_nonneg (toeplitzEval IHat XHat (aHat + (-(t : ℂ)) • r) - Y)]
      rw [frobenius_norm_sq_toeplitzEval_perturb] at hsq
      have hdot : RCLike.re (star ((-(t : ℂ)) • r) ⬝ᵥ r) = -t * S := by
        rw [star_smul, smul_dotProduct, smul_eq_mul, star_neg, RCLike.star_def, Complex.conj_ofReal,
          neg_mul, map_neg, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
          re_star_dotProduct_self_eq_sum_norm_sq]
        ring
      have hnorm_v :
          ‖toeplitzEval IHat XHat ((-(t : ℂ)) • r)‖ ^ 2 =
            t ^ 2 * ‖toeplitzEval IHat XHat r‖ ^ 2 := by
        rw [toeplitzEval_smul, norm_smul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le, mul_pow]
      rw [hdot, hnorm_v] at hsq
      have hmul : 2 * t * S ≤ t ^ 2 * ‖toeplitzEval IHat XHat r‖ ^ 2 := by linarith
      have hdiv : 2 * S ≤ t * ‖toeplitzEval IHat XHat r‖ ^ 2 := by nlinarith
      have hbound : t * ‖toeplitzEval IHat XHat r‖ ^ 2 < S := by
        rw [show t * ‖toeplitzEval IHat XHat r‖ ^ 2 =
            S * ‖toeplitzEval IHat XHat r‖ ^ 2 / (‖toeplitzEval IHat XHat r‖ ^ 2 + 1) by
          dsimp [t]; ring, div_lt_iff₀ hden_pos]
        nlinarith
      linarith
    have hr_zero : r = 0 := by
      ext p
      have hle : ‖r p‖ ^ 2 ≤ S :=
        Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖r q‖) (Finset.mem_univ p)
      have hsq0 : ‖r p‖ ^ 2 = 0 := le_antisymm (hS_zero ▸ hle) (sq_nonneg _)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (r p)])
    exact sub_eq_zero.mp hr_zero
  · intro heq b
    have hsq : ‖toeplitzEval IHat XHat aHat - Y‖ ^ 2 ≤ ‖toeplitzEval IHat XHat b - Y‖ ^ 2 := by
      have hb : b = aHat + (b - aHat) := by abel
      conv_rhs => rw [hb]
      rw [frobenius_norm_sq_toeplitzEval_perturb, heq, sub_self, dotProduct_zero, map_zero]
      nlinarith [sq_nonneg ‖toeplitzEval IHat XHat (b - aHat)‖]
    nlinarith [norm_nonneg (toeplitzEval IHat XHat aHat - Y),
      norm_nonneg (toeplitzEval IHat XHat b - Y)]

/-- The Moore–Penrose pseudoinverse solution `H.pinv *ᵥ d` always solves the Hadamard normal
equations `H *ᵥ (H.pinv *ᵥ d) = d`, even when `H` is singular. -/
theorem toeplitzGram_mulVec_pinv_mulVec_toeplitzRhs {k n m : Type*}
    [Fintype k] [Fintype n] [Fintype m]
    (IHat : Matrix k n ℂ) (XHat : Matrix k m ℂ) (Y : Matrix n m ℂ) :
    toeplitzGram IHat XHat *ᵥ
        ((toeplitzGram IHat XHat).pinv *ᵥ toeplitzRhs IHat XHat Y) =
      toeplitzRhs IHat XHat Y := by
  classical
  set H := toeplitzGram IHat XHat
  set d := toeplitzRhs IHat XHat Y
  set r : k → ℂ := d - H *ᵥ (H.pinv *ᵥ d)
  have hHerm : Hᴴ = H := (posSemidef_toeplitzGram IHat XHat).isHermitian.eq
  have hHr : H *ᵥ r = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hHH : H * H * H.pinv = H := by
      have h := Matrix.conjTranspose_mul_self_mul_pinv H
      simpa [hHerm] using h
    rw [hHH, sub_self]
  have hLr : toeplitzEval IHat XHat r = 0 := by
    have hnorm : ‖toeplitzEval IHat XHat r‖ ^ 2 = 0 := by
      rw [frobenius_norm_sq_toeplitzEval, hHr, dotProduct_zero, map_zero]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (toeplitzEval IHat XHat r)])
  have hrd : star r ⬝ᵥ d = 0 := by
    rw [← trace_toeplitzEval_conjTranspose_mul_Y, hLr, Matrix.conjTranspose_zero,
      Matrix.zero_mul, Matrix.trace_zero]
  have hrHx : star r ⬝ᵥ (H *ᵥ (H.pinv *ᵥ d)) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    have hvec : star r ᵥ* H = 0 := by
      ext j
      have h0 := congrFun hHr j
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
      have hconj : star (∑ i : k, H j i * r i) = 0 := by rw [h0, star_zero]
      rw [star_sum] at hconj
      refine Eq.trans ?_ hconj
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : H i j = star (H j i) := by
        have h := congrFun (congrFun hHerm i) j
        simpa [Matrix.conjTranspose_apply] using h.symm
      rw [Pi.star_apply, star_mul', hij, mul_comm]
    rw [hvec, zero_dotProduct]
  have hrr : star r ⬝ᵥ r = 0 := by
    dsimp only [r]
    rw [dotProduct_sub, hrd, hrHx, sub_self]
  have hS : ∑ p : k, ‖r p‖ ^ 2 = 0 := by
    rw [← re_star_dotProduct_self_eq_sum_norm_sq, hrr, map_zero]
  have hr0 : r = 0 := by
    ext p
    have hle : ‖r p‖ ^ 2 ≤ ∑ q : k, ‖r q‖ ^ 2 :=
      Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖r q‖) (Finset.mem_univ p)
    have hsq0 : ‖r p‖ ^ 2 = 0 := le_antisymm (hS ▸ hle) (sq_nonneg _)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (r p)])
  exact (sub_eq_zero.mp hr0).symm

/-- When `toeplitzGram IHat XHat` is positive definite, the unique minimizer of
`b ↦ ‖toeplitzEval IHat XHat b - Y‖` is `(toeplitzGram IHat XHat)⁻¹ *ᵥ toeplitzRhs IHat XHat Y`. -/
theorem toeplitzEval_isMin_iff_eq_inv_mulVec_of_posDef {k n m : Type*}
    [Fintype k] [Fintype n] [Fintype m] [DecidableEq k]
    {IHat : Matrix k n ℂ} {XHat : Matrix k m ℂ} (Y : Matrix n m ℂ)
    (hH : (toeplitzGram IHat XHat).PosDef) (aHat : k → ℂ) :
    (∀ b : k → ℂ, ‖toeplitzEval IHat XHat aHat - Y‖ ≤ ‖toeplitzEval IHat XHat b - Y‖) ↔
      aHat = (toeplitzGram IHat XHat)⁻¹ *ᵥ toeplitzRhs IHat XHat Y := by
  rw [toeplitzEval_isMin_iff_normalEq]
  have hunit : IsUnit (toeplitzGram IHat XHat) := hH.isUnit
  have hdet : IsUnit (toeplitzGram IHat XHat).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hpinv : (toeplitzGram IHat XHat).pinv = (toeplitzGram IHat XHat)⁻¹ := hunit.pinv_eq_inv
  constructor
  · intro heq
    have hmul := congrArg ((toeplitzGram IHat XHat)⁻¹ *ᵥ ·) heq
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
    exact hmul
  · rintro rfl
    rw [← hpinv]
    exact toeplitzGram_mulVec_pinv_mulVec_toeplitzRhs IHat XHat Y

/-- Optimal Fourier coefficient vector `H.pinv *ᵥ d` for complex Toeplitz piDMD
(`Eq:toeplitzSol`). -/
noncomputable def toeplitzCoeffSol {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) : Fin (2 * n) → ℂ :=
  (toeplitzGram (toeplitzIHat n) (toeplitzXHat X)).pinv *ᵥ
    toeplitzRhs (toeplitzIHat n) (toeplitzXHat X) Y

/-- Definitional unfolding of `toeplitzCoeffSol`. -/
theorem toeplitzCoeffSol_def {n : ℕ} {m : Type*} [Fintype m] (X Y : Matrix (Fin n) m ℂ) :
    toeplitzCoeffSol X Y =
      (toeplitzGram (toeplitzIHat n) (toeplitzXHat X)).pinv *ᵥ
        toeplitzRhs (toeplitzIHat n) (toeplitzXHat X) Y := by rfl

/-- Explicit Toeplitz piDMD solution constructed from `toeplitzCoeffSol` (`Eq:toeplitzSol`). -/
noncomputable def toeplitzPiDMDSol {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (toeplitzIHat n)ᴴ * Matrix.diagonal (toeplitzCoeffSol X Y) * toeplitzIHat n

/-- Definitional unfolding of `toeplitzPiDMDSol`. -/
theorem toeplitzPiDMDSol_def {n : ℕ} {m : Type*} [Fintype m] (X Y : Matrix (Fin n) m ℂ) :
    toeplitzPiDMDSol X Y =
      (toeplitzIHat n)ᴴ * Matrix.diagonal (toeplitzCoeffSol X Y) * toeplitzIHat n := by rfl

/-- Optimality characterization for complex Toeplitz piDMD (`Eq:costToeplitz`, `Eq:toeplitzSol`):
a Fourier-parameterized Toeplitz matrix `A = (toeplitzIHat n)ᴴ * diagonal aHat * toeplitzIHat n`
is a Toeplitz piDMD minimizer if and only if `aHat` solves the Hadamard normal equation. -/
theorem isPiDMDMin_toeplitz_fourier_iff {n : ℕ} [NeZero n] {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) (aHat : Fin (2 * n) → ℂ) :
    IsPiDMDMin {B : Matrix (Fin n) (Fin n) ℂ | B.IsToeplitz} X Y
        ((toeplitzIHat n)ᴴ * Matrix.diagonal aHat * toeplitzIHat n) ↔
      toeplitzGram (toeplitzIHat n) (toeplitzXHat X) *ᵥ aHat =
        toeplitzRhs (toeplitzIHat n) (toeplitzXHat X) Y := by
  rw [isPiDMDMin_iff, ← toeplitzEval_isMin_iff_normalEq]
  have hmem : ((toeplitzIHat n)ᴴ * Matrix.diagonal aHat * toeplitzIHat n).IsToeplitz :=
    (isToeplitz_iff_exists_fourier _).mpr ⟨aHat, rfl⟩
  constructor
  · intro ⟨_, hmin⟩ b
    have hle := hmin _ ((isToeplitz_iff_exists_fourier _).mpr ⟨b, rfl⟩)
    rw [toeplitzIHat_conjTranspose_mul_diagonal_mul_toeplitzIHat_mul,
      toeplitzIHat_conjTranspose_mul_diagonal_mul_toeplitzIHat_mul,
      ← toeplitzEval_def, ← toeplitzEval_def, norm_sub_rev Y, norm_sub_rev Y] at hle
    exact hle
  · intro hmin
    refine ⟨hmem, fun B hB ↦ ?_⟩
    rcases (isToeplitz_iff_exists_fourier B).mp hB with ⟨b, rfl⟩
    have hle := hmin b
    rw [toeplitzIHat_conjTranspose_mul_diagonal_mul_toeplitzIHat_mul,
      toeplitzIHat_conjTranspose_mul_diagonal_mul_toeplitzIHat_mul,
      ← toeplitzEval_def, ← toeplitzEval_def, norm_sub_rev Y, norm_sub_rev Y]
    exact hle

/-- `toeplitzPiDMDSol X Y` is an explicit Toeplitz piDMD minimizer for all data matrices `X, Y`
(Appendix A.5, `Eq:toeplitzSol`). -/
theorem isPiDMDMin_toeplitzPiDMDSol {n : ℕ} [NeZero n] {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) :
    IsPiDMDMin {B : Matrix (Fin n) (Fin n) ℂ | B.IsToeplitz} X Y (toeplitzPiDMDSol X Y) := by
  rw [toeplitzPiDMDSol_def, isPiDMDMin_toeplitz_fourier_iff, toeplitzCoeffSol_def]
  exact toeplitzGram_mulVec_pinv_mulVec_toeplitzRhs (toeplitzIHat n) (toeplitzXHat X) Y

/-! ### 3. Hankel piDMD Reduction via the Exchange Matrix -/

open PaperLib

private lemma exchangeMatrix_mem_unitaryGroup (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Matrix.exchangeMatrix n 𝕜 ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hH : (Matrix.exchangeMatrix n 𝕜)ᴴ = Matrix.exchangeMatrix n 𝕜 := by
    ext i j
    rw [Matrix.conjTranspose_apply,
      show Matrix.exchangeMatrix n 𝕜 j i = (Matrix.exchangeMatrix n 𝕜)ᵀ i j from rfl,
      Matrix.exchangeMatrix_transpose, Matrix.exchangeMatrix_apply]
    split_ifs <;> simp
  rw [hH, Matrix.exchangeMatrix_mul_exchangeMatrix]

/-- A square matrix `A` is Hankel if and only if `Matrix.exchangeMatrix n 𝕜 * A` is Toeplitz
(Appendix A.5, `appendices.tex:418`). -/
theorem exists_hankel_iff_isToeplitz_exchangeMatrix_mul {n : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (∃ b : ℕ → 𝕜, A = Matrix.hankel n n b) ↔ (Matrix.exchangeMatrix n 𝕜 * A).IsToeplitz := by
  constructor
  · rintro ⟨b, rfl⟩ i j i' j' hij
    rw [Matrix.exchangeMatrix_mul, Matrix.submatrix_apply, Matrix.submatrix_apply,
      Matrix.hankel_apply, Matrix.hankel_apply]
    congr 1; simp only [Fin.val_rev, id_eq]; omega
  · intro hT
    rcases (Matrix.isToeplitz_iff_exists_toeplitz (Matrix.exchangeMatrix n 𝕜 * A)).mp hT with
      ⟨t, ht⟩
    refine ⟨fun k ↦ t ((n - 1 : ℤ) - (k : ℤ)), ?_⟩
    ext i j
    have hA : A i j = (Matrix.exchangeMatrix n 𝕜 * A) i.rev j := by
      rw [Matrix.exchangeMatrix_mul, Matrix.submatrix_apply, id_eq, Fin.rev_rev]
    rw [hA, ht, Matrix.toeplitz_apply, Matrix.hankel_apply]
    congr 1; simp only [Fin.val_rev, Nat.cast_add]; have := i.2; omega

/-- Exact Hankel-to-Toeplitz piDMD reduction (Appendix A.5, `appendices.tex:418-420`):
`A` minimizes the Hankel piDMD problem for `(X, Y)` if and only if `J * A` minimizes the Toeplitz
piDMD problem for `(X, J * Y)`. -/
theorem isPiDMDMin_hankel_iff_toeplitz {n : ℕ} {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    (X Y : Matrix (Fin n) m 𝕜) (A : Matrix (Fin n) (Fin n) 𝕜) :
    IsPiDMDMin {B : Matrix (Fin n) (Fin n) 𝕜 | ∃ b : ℕ → 𝕜, B = Matrix.hankel n n b} X Y A ↔
      IsPiDMDMin {T : Matrix (Fin n) (Fin n) 𝕜 | T.IsToeplitz} X
        (Matrix.exchangeMatrix n 𝕜 * Y) (Matrix.exchangeMatrix n 𝕜 * A) := by
  have hU := exchangeMatrix_mem_unitaryGroup n 𝕜
  have hnorm : ∀ B : Matrix (Fin n) (Fin n) 𝕜,
      ‖Matrix.exchangeMatrix n 𝕜 * Y - (Matrix.exchangeMatrix n 𝕜 * B) * X‖ = ‖Y - B * X‖ :=
    fun B ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mul_sub]
      exact frobenius_norm_mul_unitary_left hU (Y - B * X)
  rw [isPiDMDMin_iff, isPiDMDMin_iff]
  simp only [Set.mem_ofPred_eq]
  rw [exists_hankel_iff_isToeplitz_exchangeMatrix_mul A]
  constructor
  · rintro ⟨hTA, hmin⟩
    refine ⟨hTA, fun T hT ↦ ?_⟩
    set B : Matrix (Fin n) (Fin n) 𝕜 := Matrix.exchangeMatrix n 𝕜 * T
    have hJB : Matrix.exchangeMatrix n 𝕜 * B = T := by
      rw [← Matrix.mul_assoc, Matrix.exchangeMatrix_mul_exchangeMatrix, Matrix.one_mul]
    have hB : ∃ b : ℕ → 𝕜, B = Matrix.hankel n n b :=
      (exists_hankel_iff_isToeplitz_exchangeMatrix_mul B).mpr (hJB ▸ hT)
    rw [hnorm A, ← hJB, hnorm B]
    exact hmin B hB
  · rintro ⟨hTA, hmin⟩
    refine ⟨hTA, fun B hB ↦ ?_⟩
    have hTB : (Matrix.exchangeMatrix n 𝕜 * B).IsToeplitz :=
      (exists_hankel_iff_isToeplitz_exchangeMatrix_mul B).mp hB
    rw [← hnorm A, ← hnorm B]
    exact hmin (Matrix.exchangeMatrix n 𝕜 * B) hTB

/-- Explicit Hankel piDMD solution obtained by applying the exchange matrix to the Toeplitz piDMD
solution on row-reversed target data `J * Y` (Appendix A.5, `appendices.tex:418-420`). -/
noncomputable def hankelPiDMDSol {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.exchangeMatrix n ℂ * toeplitzPiDMDSol X (Matrix.exchangeMatrix n ℂ * Y)

/-- Definitional unfolding of `hankelPiDMDSol`. -/
theorem hankelPiDMDSol_def {n : ℕ} {m : Type*} [Fintype m] (X Y : Matrix (Fin n) m ℂ) :
    hankelPiDMDSol X Y =
      Matrix.exchangeMatrix n ℂ * toeplitzPiDMDSol X (Matrix.exchangeMatrix n ℂ * Y) := by rfl

/-- `hankelPiDMDSol X Y` is an explicit Hankel piDMD minimizer for all complex data matrices
`X, Y` (Appendix A.5, `appendices.tex:418-420`). -/
theorem isPiDMDMin_hankelPiDMDSol {n : ℕ} [NeZero n] {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) :
    IsPiDMDMin {B : Matrix (Fin n) (Fin n) ℂ | ∃ b : ℕ → ℂ, B = Matrix.hankel n n b} X Y
      (hankelPiDMDSol X Y) := by
  rw [isPiDMDMin_hankel_iff_toeplitz, hankelPiDMDSol_def, ← Matrix.mul_assoc,
    Matrix.exchangeMatrix_mul_exchangeMatrix, Matrix.one_mul]
  exact isPiDMDMin_toeplitzPiDMDSol X (Matrix.exchangeMatrix n ℂ * Y)

/-! ### 4. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Toeplitz piDMD: on `2 × 2` complex matrices, `X = 1` and the nontrivial
non-symmetric Toeplitz matrix `Y = !![2, 3; 1, 2]` satisfy `toeplitzPiDMDSol 1 Y = Y`, witnessing
a nonzero Toeplitz piDMD minimizer. -/
theorem exists_toeplitz_piDMD_witness :
    ∃ (X Y A : Matrix (Fin 2) (Fin 2) ℂ),
      X ≠ 0 ∧ Y ≠ 0 ∧ A ≠ 0 ∧ A.IsToeplitz ∧ A = toeplitzPiDMDSol X Y ∧
        IsPiDMDMin {B : Matrix (Fin 2) (Fin 2) ℂ | B.IsToeplitz} X Y A := by
  let Y : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.toeplitz 2 (fun d ↦ if d = 0 then (2 : ℂ) else if d = 1 then 1 else 3)
  have hsol := isPiDMDMin_toeplitzPiDMDSol (1 : Matrix (Fin 2) (Fin 2) ℂ) Y
  have heq : toeplitzPiDMDSol (1 : Matrix (Fin 2) (Fin 2) ℂ) Y = Y := by
    have hle := (isPiDMDMin_iff.mp hsol).2 Y (Matrix.isToeplitz_toeplitz 2 _)
    rw [Matrix.mul_one, Matrix.mul_one, sub_self, norm_zero] at hle
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm
  have hmin : IsPiDMDMin {B : Matrix (Fin 2) (Fin 2) ℂ | B.IsToeplitz} 1 Y Y := by
    rwa [heq] at hsol
  have h1ne : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  have hYne : Y ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Y, Matrix.toeplitz_apply] at h00
  exact ⟨1, Y, Y, h1ne, hYne, hYne, Matrix.isToeplitz_toeplitz 2 _, heq.symm, hmin⟩

/-- Non-vacuity witness for Hankel piDMD: on `2 × 2` complex matrices, `X = 1` and the nontrivial
Hankel matrix `Y = !![1, 2; 2, 3]` satisfy `hankelPiDMDSol 1 Y = Y`, witnessing both Hankel piDMD
optimality and its exact Toeplitz reduction via `Matrix.exchangeMatrix 2 ℂ`. -/
theorem exists_hankel_piDMD_witness :
    ∃ (X Y A : Matrix (Fin 2) (Fin 2) ℂ),
      X ≠ 0 ∧ Y ≠ 0 ∧ A ≠ 0 ∧ (∃ b : ℕ → ℂ, A = Matrix.hankel 2 2 b) ∧
        A = hankelPiDMDSol X Y ∧
        IsPiDMDMin {B : Matrix (Fin 2) (Fin 2) ℂ | ∃ b : ℕ → ℂ, B = Matrix.hankel 2 2 b} X Y A ∧
        IsPiDMDMin {T : Matrix (Fin 2) (Fin 2) ℂ | T.IsToeplitz} X
          (Matrix.exchangeMatrix 2 ℂ * Y) (Matrix.exchangeMatrix 2 ℂ * A) := by
  let b : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ)
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.hankel 2 2 b
  have hsol := isPiDMDMin_hankelPiDMDSol (1 : Matrix (Fin 2) (Fin 2) ℂ) Y
  have heq : hankelPiDMDSol (1 : Matrix (Fin 2) (Fin 2) ℂ) Y = Y := by
    have hle := (isPiDMDMin_iff.mp hsol).2 Y ⟨b, rfl⟩
    rw [Matrix.mul_one, Matrix.mul_one, sub_self, norm_zero] at hle
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm
  have hmin : IsPiDMDMin
      {B : Matrix (Fin 2) (Fin 2) ℂ | ∃ b' : ℕ → ℂ, B = Matrix.hankel 2 2 b'} 1 Y Y := by
    rwa [heq] at hsol
  have h1ne : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  have hYne : Y ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Y, b, Matrix.hankel_apply] at h00
  exact ⟨1, Y, Y, h1ne, hYne, hYne, ⟨b, rfl⟩, heq.symm, hmin,
    (isPiDMDMin_hankel_iff_toeplitz 1 Y Y).mp hmin⟩

end

end Papers.arxiv_2112_04307
