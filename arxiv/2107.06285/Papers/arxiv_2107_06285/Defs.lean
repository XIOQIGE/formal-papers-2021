module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "T product
   Tensors Part I: Inequalities", arXiv:2107.06285 (arXiv:2107.06285v2),
   https://arxiv.org/abs/2107.06285. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockCyclicBand
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# T-Product Tensor Algebra, Circulant Vectors, Trace, and Determinant

This module formalizes the foundational definitions and algebraic structures from Section 1.2
and Section 2.1 of Shih Yu Chang and Yimin Wei, *T-product Tensors—Part I: Inequalities*
(`arXiv:2107.06285v2`, `T-Product_I_Inequalities_0810.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_06285.circ`, `Papers.arxiv_2107_06285.circInv`,
  `Papers.arxiv_2107_06285.vecOdot`, `Papers.arxiv_2107_06285.vecUnit`,
  `Papers.arxiv_2107_06285.dftMatrix`, `Papers.arxiv_2107_06285.vecDFT`,
  `Papers.arxiv_2107_06285.vecIDFT`, `Papers.arxiv_2107_06285.vecExpOdot`,
  `Papers.arxiv_2107_06285.IsVecInvertible`, `Papers.arxiv_2107_06285.vecInvOdot`,
  `Papers.arxiv_2107_06285.vecDivOdot`.
- `Papers.arxiv_2107_06285.TTensor`, `Papers.arxiv_2107_06285.bcirc`,
  `Papers.arxiv_2107_06285.bcircInv`, `Papers.arxiv_2107_06285.unfold`,
  `Papers.arxiv_2107_06285.fold`, `Papers.arxiv_2107_06285.tprod`,
  `Papers.arxiv_2107_06285.TTensor.conjTranspose`,
  `Papers.arxiv_2107_06285.TTensor.transpose`, `Papers.arxiv_2107_06285.idTensor`,
  `Papers.arxiv_2107_06285.zeroTensor`, `Papers.arxiv_2107_06285.TTensor.IsTHermitian`,
  `Papers.arxiv_2107_06285.TTensor.IsTSymmetric`, `Papers.arxiv_2107_06285.TTensor.IsTUnitary`,
  `Papers.arxiv_2107_06285.TTensor.IsTPSD`, `Papers.arxiv_2107_06285.TTensor.IsTPD`.
- `Papers.arxiv_2107_06285.TTensor.IsFDiagonal`, `Papers.arxiv_2107_06285.TTensor.diagTube`,
  `Papers.arxiv_2107_06285.fourierLE`, `Papers.arxiv_2107_06285.fourierLT`,
  `Papers.arxiv_2107_06285.elementwiseLE`, `Papers.arxiv_2107_06285.TTensor.IsStandardForm`,
  `Papers.arxiv_2107_06285.TTensor.IsStandardFormElementwise`,
  `Papers.arxiv_2107_06285.TTensor.trace`, `Papers.arxiv_2107_06285.TTensor.frontalSumTrace`,
  `Papers.arxiv_2107_06285.trace_linear`, `Papers.arxiv_2107_06285.trace_transpose`,
  `Papers.arxiv_2107_06285.trace_tprod_comm`, `Papers.arxiv_2107_06285.fourierSlice`,
  `Papers.arxiv_2107_06285.TTensor.det`, `Papers.arxiv_2107_06285.TTensor.tubalDet`.

## Source correspondence

- Section 1.2 circulant vector algebra: `circ`, `circInv`, `vecOdot`,
  `vecExpOdot`, `vecDivOdot`.
- Section 2.1 block-circulant and T-product operations: `bcirc`, `bcircInv`,
  `TTensor.conjTranspose`, `TTensor.transpose`, `idTensor`, `zeroTensor`, `unfold`, `fold`,
  `tprod`.
- Definition 1 (standard form of a real f-diagonal tensor, Section 2.1):
  `TTensor.IsFDiagonal`, `TTensor.diagTube`, `TTensor.IsStandardForm`,
  `TTensor.IsStandardFormElementwise`.
- Lemma 1 (T-product trace properties, Section 2.1):
  `TTensor.trace`, `TTensor.frontalSumTrace`, `trace_linear`, `trace_transpose`,
  `trace_tprod_comm`, `frontalSumTrace_linear`, `frontalSumTrace_transpose`,
  `frontalSumTrace_tprod_comm`.
- Section 2.1 determinant identities: `TTensor.det`, `det_tprod`, `TTensor.tubalDet`.

## Formalization Notes

- The T-product definition in Section 2.1 writes
  $\mathrm{bcirc}(\mathcal{D})\,\mathrm{unfold}(\mathcal{D})$;
  `tprod` uses the standard first factor $\mathrm{bcirc}(\mathcal{C})$, matching the slice
  expansion in Lemma 1.
- Both the canonical block-circulant trace `TTensor.trace`
  ($\mathrm{tr}(\mathrm{bcirc}\,\mathcal{C})$) and the literal frontal-sum trace
  `TTensor.frontalSumTrace` ($\sum_{i,k} c_{iik}$, Section 2.1) satisfy Lemma 1;
  downstream spectral and tail-bound discrepancies of `frontalSumTrace` and spatial vs. Fourier
  tube ordering are documented in `README.md#formalization-notes`.
-/

public section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2107_06285

/-! ### 1. Circulant Vectors and Discrete Fourier Transform on `Fin p → ℂ` -/

/-- Circulant matrix associated to `a : Fin p → ℂ` with `(i, j)`-entry `a (i - j)`. -/
def circ {p : ℕ} (a : Fin p → ℂ) : Matrix (Fin p) (Fin p) ℂ := Matrix.circulant a

/-- Definitional unfolding of `circ` as `Matrix.circulant`. -/
theorem circ_def {p : ℕ} (a : Fin p → ℂ) : circ a = Matrix.circulant a := by rfl
@[simp, grind =] theorem circ_apply {p : ℕ} (a : Fin p → ℂ) (i j : Fin p) :
    circ a i j = a (i - j) := by rfl
/-- `circ` is injective on `Fin p → ℂ`. -/
theorem circ_injective (p : ℕ) : Function.Injective (circ (p := p)) := by
  exact Matrix.Fin.circulant_injective p
@[simp] theorem circ_inj {p : ℕ} {a b : Fin p → ℂ} : circ a = circ b ↔ a = b :=
  (circ_injective p).eq_iff
@[simp] theorem circ_zero (p : ℕ) : circ (0 : Fin p → ℂ) = 0 := by
  exact Matrix.circulant_zero ℂ (Fin p)
@[simp] theorem circ_add {p : ℕ} (a b : Fin p → ℂ) : circ (a + b) = circ a + circ b := by
  exact Matrix.circulant_add a b
@[simp] theorem circ_sub {p : ℕ} (a b : Fin p → ℂ) : circ (a - b) = circ a - circ b := by
  exact Matrix.circulant_sub a b
@[simp] theorem circ_neg {p : ℕ} (a : Fin p → ℂ) : circ (-a) = -circ a := by
  exact Matrix.circulant_neg a
@[simp] theorem circ_smul {p : ℕ} {R : Type*} [SMul R ℂ] (c : R) (a : Fin p → ℂ) :
    circ (c • a) = c • circ a := by exact Matrix.circulant_smul c a

/-- Extraction of the generating first column from a `p × p` matrix. -/
def circInv {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) : Fin p → ℂ := fun i ↦ M i ⟨0, i.pos⟩

/-- Definitional unfolding of `circInv`. -/
theorem circInv_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    circInv M = fun i ↦ M i ⟨0, i.pos⟩ := by rfl

@[simp, grind =] theorem circInv_apply_zero_col {p : ℕ} [NeZero p]
    (M : Matrix (Fin p) (Fin p) ℂ) (i : Fin p) : circInv M i = M i 0 := by
  have h0 : (⟨0, i.pos⟩ : Fin p) = 0 := Fin.ext rfl
  simp [circInv_def, h0]

@[simp, grind =] theorem circInv_circ {p : ℕ} (a : Fin p → ℂ) : circInv (circ a) = a := by
  ext i
  have : NeZero p := ⟨Nat.ne_of_gt i.pos⟩
  have h0 : (⟨0, i.pos⟩ : Fin p) = 0 := Fin.ext rfl
  rw [circInv_def]; dsimp only; rw [h0, circ_apply, sub_zero]

/-- Circular convolution product `a ⊙ b = circ(a) b` on `Fin p → ℂ`. -/
def vecOdot {p : ℕ} (a b : Fin p → ℂ) : Fin p → ℂ := circ a *ᵥ b

/-- Definitional unfolding of `vecOdot`. -/
theorem vecOdot_def {p : ℕ} (a b : Fin p → ℂ) : vecOdot a b = circ a *ᵥ b := by rfl
@[simp, grind =] theorem vecOdot_apply {p : ℕ} (a b : Fin p → ℂ) (i : Fin p) :
    vecOdot a b i = ∑ j : Fin p, a (i - j) * b j := by
  simp [vecOdot_def, Matrix.mulVec, dotProduct]
@[simp, grind =] theorem circ_vecOdot {p : ℕ} (a b : Fin p → ℂ) :
    circ (vecOdot a b) = circ a * circ b := by exact (Matrix.Fin.circulant_mul a b).symm

/-- Multiplicative identity vector `(1, 0, ..., 0)` for `vecOdot`. -/
def vecUnit (p : ℕ) : Fin p → ℂ := fun i : Fin p ↦ if (i : ℕ) = 0 then 1 else 0

/-- Definitional unfolding of `vecUnit`. -/
theorem vecUnit_def (p : ℕ) :
    vecUnit p = fun i : Fin p ↦ if (i : ℕ) = 0 then 1 else 0 := by rfl
@[simp, grind =] theorem vecUnit_apply (p : ℕ) (i : Fin p) :
    vecUnit p i = if (i : ℕ) = 0 then 1 else 0 := by rfl
@[simp, grind =] theorem circ_vecUnit (p : ℕ) : circ (vecUnit p) = 1 := by
  exact Matrix.Fin.circulant_ite ℂ p
@[simp] theorem vecOdot_vecUnit {p : ℕ} (a : Fin p → ℂ) : vecOdot a (vecUnit p) = a :=
  circ_injective p (by simp)
@[simp] theorem vecUnit_vecOdot {p : ℕ} (a : Fin p → ℂ) : vecOdot (vecUnit p) a = a :=
  circ_injective p (by simp)
/-- Circular convolution `vecOdot` is commutative. -/
theorem vecOdot_comm {p : ℕ} (a b : Fin p → ℂ) : vecOdot a b = vecOdot b a :=
  circ_injective p (by rw [circ_vecOdot, circ_vecOdot, circ_def, circ_def,
    Matrix.Fin.circulant_mul_comm])
/-- Circular convolution `vecOdot` is associative. -/
theorem vecOdot_assoc {p : ℕ} (a b c : Fin p → ℂ) :
    vecOdot (vecOdot a b) c = vecOdot a (vecOdot b c) :=
  circ_injective p (by simp [Matrix.mul_assoc])
/-- Circular convolution `vecOdot` distributes over addition on the right. -/
theorem vecOdot_add {p : ℕ} (a b c : Fin p → ℂ) : vecOdot a (b + c) = vecOdot a b + vecOdot a c :=
  circ_injective p (by simp [mul_add])
/-- Circular convolution `vecOdot` distributes over addition on the left. -/
theorem add_vecOdot {p : ℕ} (a b c : Fin p → ℂ) : vecOdot (a + b) c = vecOdot a c + vecOdot b c :=
  circ_injective p (by simp [add_mul])
@[simp] theorem vecOdot_zero {p : ℕ} (a : Fin p → ℂ) : vecOdot a 0 = 0 :=
  circ_injective p (by simp)
@[simp] theorem zero_vecOdot {p : ℕ} (a : Fin p → ℂ) : vecOdot 0 a = 0 :=
  circ_injective p (by simp)
/-- Left scalar multiplication commutes with `vecOdot`. -/
theorem smul_vecOdot {p : ℕ} (c : ℂ) (a b : Fin p → ℂ) : vecOdot (c • a) b = c • vecOdot a b :=
  circ_injective p (by simp)
/-- Right scalar multiplication commutes with `vecOdot`. -/
theorem vecOdot_smul {p : ℕ} (c : ℂ) (a b : Fin p → ℂ) : vecOdot a (c • b) = c • vecOdot a b :=
  circ_injective p (by simp)

/-- Unitary discrete Fourier transform matrix of order `p`, with `(r, k)`-entry
`(√p)⁻¹ exp(2πi r k / p)` so that `(dftMatrix p)ᴴ * circ a * dftMatrix p` is diagonal. -/
noncomputable def dftMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun (r k : Fin p) ↦
    ((Real.sqrt p : ℂ))⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ))

/-- Definitional unfolding of `dftMatrix`. -/
theorem dftMatrix_def (p : ℕ) :
    dftMatrix p = Matrix.of fun (r k : Fin p) ↦ ((Real.sqrt p : ℂ))⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) := by rfl
@[simp, grind =] theorem dftMatrix_apply (p : ℕ) (r k : Fin p) :
    dftMatrix p r k = ((Real.sqrt p : ℂ))⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) := by rfl

private theorem star_exp_dft_arg {p : ℕ} (r k : Fin p) :
    star (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring

private theorem exp_dft_sub_left {p : ℕ} [NeZero p] (r u k : Fin p) :
    Complex.exp (2 * Real.pi * Complex.I * ((r - u : Fin p) : ℂ) * (k : ℂ) / (p : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (k : ℂ) / (p : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hadd : ∀ a b : Fin p,
      Complex.exp (2 * Real.pi * Complex.I * ((a + b : Fin p) : ℂ) * (k : ℂ) / (p : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (p : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (k : ℂ) / (p : ℂ)) := fun a b ↦ by
    rw [← Complex.exp_add]
    have hcast : ((a : ℂ) + (b : ℂ)) =
        ((a + b : Fin p) : ℂ) + (p : ℂ) * ((((a : ℕ) + (b : ℕ)) / p : ℕ) : ℂ) := by
      exact_mod_cast (Fin.val_add a b ▸ Nat.mod_add_div ((a : ℕ) + (b : ℕ)) p).symm
    have hexp :
        2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (p : ℂ) +
            2 * Real.pi * Complex.I * (b : ℂ) * (k : ℂ) / (p : ℂ) =
          2 * Real.pi * Complex.I * ((a + b : Fin p) : ℂ) * (k : ℂ) / (p : ℂ) +
            (((((a : ℕ) + (b : ℕ)) / p) * (k : ℕ) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [show 2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * (b : ℂ) * (k : ℂ) / (p : ℂ) =
        2 * Real.pi * Complex.I * ((a : ℂ) + (b : ℂ)) * (k : ℂ) / (p : ℂ) by ring, hcast]
      push_cast; field_simp [hp]
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  apply mul_right_cancel₀ (Complex.exp_ne_zero
    (2 * Real.pi * Complex.I * (u : ℂ) * (k : ℂ) / (p : ℂ)))
  rw [← hadd (r - u) u, sub_add_cancel, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

private theorem sum_dft_orthog {p : ℕ} [NeZero p] (k l : Fin p) :
    (∑ r : Fin p,
        Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (l : ℂ) / (p : ℂ))) =
      if k = l then (p : ℂ) else 0 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  by_cases hkl : k = l
  · subst hkl
    have hterm : ∀ r : Fin p,
        Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) = 1 := fun r ↦ by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    simp_rw [hterm]; simp
  · simp only [hkl, ↓reduceIte]
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) - (k : ℂ)) / (p : ℂ))
    have hterm : ∀ r : Fin p,
        Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (l : ℂ) / (p : ℂ)) = w ^ (r : ℕ) := by
      intro r; rw [← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hterm, Fin.sum_univ_eq_sum_range]
    have hw1 : w ≠ 1 := by
      intro hw
      rcases Complex.exp_eq_one_iff.mp hw with ⟨m, hm⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : ((l : ℂ) - (k : ℂ)) = (m : ℂ) * (p : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc
          2 * Real.pi * Complex.I * ((l : ℂ) - (k : ℂ))
            = (2 * Real.pi * Complex.I * ((l : ℂ) - (k : ℂ)) / (p : ℂ)) * (p : ℂ) := by
                field_simp [hp]
          _ = (↑m * (2 * Real.pi * Complex.I)) * (p : ℂ) := by rw [hm]
          _ = 2 * Real.pi * Complex.I * ((m : ℂ) * (p : ℂ)) := by ring
      have hint : ((l : ℕ) : ℤ) - ((k : ℕ) : ℤ) = m * (p : ℤ) := by exact_mod_cast hdiv
      have hlt1 : (l : ℕ) < p := l.isLt
      have hlt2 : (k : ℕ) < p := k.isLt
      have hkneq : (k : ℕ) ≠ (l : ℕ) := fun h ↦ hkl (Fin.ext h)
      have hm0 : m = 0 := by nlinarith
      subst hm0; omega
    rw [geom_sum_eq hw1 p]
    have hwp : w ^ p = 1 := by
      dsimp only [w]; rw [← Complex.exp_nat_mul]
      rw [show (p : ℂ) * (2 * Real.pi * Complex.I * ((l : ℂ) - (k : ℂ)) / (p : ℂ)) =
          (((l : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [hp]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [hwp]

@[simp] theorem conjTranspose_dftMatrix_mul_self (p : ℕ) [NeZero p] :
    (dftMatrix p)ᴴ * dftMatrix p = 1 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hsq : star ((Real.sqrt p : ℂ)⁻¹) * ((Real.sqrt p : ℂ)⁻¹) = (p : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv]
    congr 1; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg p)
  ext k l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftMatrix_apply, Matrix.one_apply]
  have hfactor : ∀ r : Fin p,
      star (((Real.sqrt p : ℂ))⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ))) *
        (((Real.sqrt p : ℂ))⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (l : ℂ) / (p : ℂ))) =
      (p : ℂ)⁻¹ *
        (Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (l : ℂ) / (p : ℂ))) := fun r ↦ by
    rw [star_mul, star_exp_dft_arg]
    linear_combination (Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (l : ℂ) / (p : ℂ))) * hsq
  simp_rw [hfactor, ← Finset.mul_sum, sum_dft_orthog]
  split_ifs <;> simp [hp]

@[simp] theorem dftMatrix_mul_conjTranspose_self (p : ℕ) [NeZero p] :
    dftMatrix p * (dftMatrix p)ᴴ = 1 := by
  have hsymm : (dftMatrix p)ᵀ = dftMatrix p := by ext r k; simp [dftMatrix_apply, mul_right_comm]
  have hct : ((dftMatrix p)ᴴ)ᵀ = (dftMatrix p)ᴴ := by
    ext r k; simp [Matrix.conjTranspose_apply, dftMatrix_apply, mul_right_comm]
  have h := congrArg Matrix.transpose (conjTranspose_dftMatrix_mul_self p)
  rwa [Matrix.transpose_mul, Matrix.transpose_one, hsymm, hct] at h

/-- `dftMatrix p` belongs to the unitary group `U(p)` when `p ≠ 0`. -/
theorem dftMatrix_mem_unitaryGroup (p : ℕ) [NeZero p] :
    dftMatrix p ∈ Matrix.unitaryGroup (Fin p) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (dftMatrix_mul_conjTranspose_self p)

/-- Unnormalized discrete Fourier transform of `a : Fin p → ℂ`. -/
noncomputable def vecDFT {p : ℕ} (a : Fin p → ℂ) : Fin p → ℂ :=
  fun k : Fin p ↦ ∑ r : Fin p,
    a r * Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ))

/-- Definitional unfolding of `vecDFT`. -/
theorem vecDFT_def {p : ℕ} (a : Fin p → ℂ) :
    vecDFT a = fun k : Fin p ↦ ∑ r : Fin p,
      a r * Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) := by rfl
/-- Evaluation of `vecDFT a` at frequency `k`. -/
theorem vecDFT_apply {p : ℕ} (a : Fin p → ℂ) (k : Fin p) :
    vecDFT a k = ∑ r : Fin p,
      a r * Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) := by rfl
@[simp] theorem vecDFT_zero (p : ℕ) : vecDFT (0 : Fin p → ℂ) = 0 := by ext k; simp [vecDFT_apply]
/-- `vecDFT` is additive. -/
theorem vecDFT_add {p : ℕ} (a b : Fin p → ℂ) : vecDFT (a + b) = vecDFT a + vecDFT b := by
  ext k; simp [vecDFT_apply, add_mul, Finset.sum_add_distrib]
/-- `vecDFT` preserves subtraction. -/
theorem vecDFT_sub {p : ℕ} (a b : Fin p → ℂ) : vecDFT (a - b) = vecDFT a - vecDFT b := by
  ext k; simp [vecDFT_apply, sub_mul, Finset.sum_sub_distrib]
/-- `vecDFT` commutes with scalar multiplication. -/
theorem vecDFT_smul {p : ℕ} (c : ℂ) (a : Fin p → ℂ) : vecDFT (c • a) = c • vecDFT a := by
  ext k; simp [vecDFT_apply, mul_assoc, Finset.mul_sum]

/-- Inverse discrete Fourier transform on `Fin p → ℂ`. -/
noncomputable def vecIDFT {p : ℕ} (f : Fin p → ℂ) : Fin p → ℂ :=
  fun r : Fin p ↦ (p : ℂ)⁻¹ * ∑ k : Fin p,
    f k * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ))

/-- Definitional unfolding of `vecIDFT`. -/
theorem vecIDFT_def {p : ℕ} (f : Fin p → ℂ) :
    vecIDFT f = fun r : Fin p ↦ (p : ℂ)⁻¹ * ∑ k : Fin p,
      f k * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) := by rfl
/-- Evaluation of `vecIDFT f` at index `r`. -/
theorem vecIDFT_apply {p : ℕ} (f : Fin p → ℂ) (r : Fin p) :
    vecIDFT f r = (p : ℂ)⁻¹ * ∑ k : Fin p,
      f k * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ)) := by rfl

private theorem vecDFT_eq_smul_mulVec {p : ℕ} [NeZero p] (a : Fin p → ℂ) :
    vecDFT a = (Real.sqrt p : ℂ) • ((dftMatrix p)ᴴ *ᵥ a) := by
  have hsq : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  ext k
  simp only [vecDFT_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, dftMatrix_apply, star_mul, star_exp_dft_arg, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  calc
    a r * Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ))
      = ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)⁻¹) *
          (a r * Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (p : ℂ))) := by
        rw [mul_inv_cancel₀ hsq, one_mul]
    _ = _ := by ring

private theorem vecIDFT_eq_smul_mulVec {p : ℕ} (f : Fin p → ℂ) :
    vecIDFT f = ((Real.sqrt p : ℂ))⁻¹ • (dftMatrix p *ᵥ f) := by
  have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg p)
  ext r
  simp only [vecIDFT_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    dftMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← hsq, mul_inv]; ring

@[simp] theorem vecIDFT_vecDFT {p : ℕ} [NeZero p] (a : Fin p → ℂ) : vecIDFT (vecDFT a) = a := by
  have hsq : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  rw [vecDFT_eq_smul_mulVec, vecIDFT_eq_smul_mulVec, Matrix.mulVec_smul, smul_smul,
    inv_mul_cancel₀ hsq, one_smul, Matrix.mulVec_mulVec, dftMatrix_mul_conjTranspose_self,
    Matrix.one_mulVec]

@[simp] theorem vecDFT_vecIDFT {p : ℕ} [NeZero p] (f : Fin p → ℂ) : vecDFT (vecIDFT f) = f := by
  have hsq : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  rw [vecIDFT_eq_smul_mulVec, vecDFT_eq_smul_mulVec, Matrix.mulVec_smul, smul_smul,
    mul_inv_cancel₀ hsq, one_smul, Matrix.mulVec_mulVec, conjTranspose_dftMatrix_mul_self,
    Matrix.one_mulVec]

/-- `vecDFT` is injective when `p ≠ 0`. -/
theorem vecDFT_injective (p : ℕ) [NeZero p] : Function.Injective (vecDFT (p := p)) :=
  Function.LeftInverse.injective vecIDFT_vecDFT

/-- `dftMatrix p` intertwines `circ a` with `diagonal (vecDFT a)`. -/
theorem circ_mul_dftMatrix {p : ℕ} [NeZero p] (a : Fin p → ℂ) :
    circ a * dftMatrix p = dftMatrix p * Matrix.diagonal (vecDFT a) := by
  ext r l
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, circ_apply, dftMatrix_apply, vecDFT_apply]
  have hbij : Function.Bijective (fun u : Fin p ↦ r - u) :=
    ⟨fun u v h ↦ by simpa using congrArg (r - ·) h, fun s ↦ ⟨r - s, by simp⟩⟩
  rw [← Fintype.sum_bijective (fun u : Fin p ↦ r - u) hbij _ _ fun u ↦ rfl]
  simp_rw [sub_sub_cancel, exp_dft_sub_left]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Unitary diagonalization `(dftMatrix p)ᴴ * circ a * dftMatrix p = diagonal (vecDFT a)`. -/
theorem dftMatrix_conj_circ {p : ℕ} [NeZero p] (a : Fin p → ℂ) :
    (dftMatrix p)ᴴ * circ a * dftMatrix p = Matrix.diagonal (vecDFT a) := by
  rw [Matrix.mul_assoc, circ_mul_dftMatrix, ← Matrix.mul_assoc,
    conjTranspose_dftMatrix_mul_self, Matrix.one_mul]

/-- Spectral reconstruction `circ a = dftMatrix p * diagonal (vecDFT a) * (dftMatrix p)ᴴ`. -/
theorem circ_eq_dftMatrix_conj_diagonal {p : ℕ} [NeZero p] (a : Fin p → ℂ) :
    circ a = dftMatrix p * Matrix.diagonal (vecDFT a) * (dftMatrix p)ᴴ := by
  rw [← dftMatrix_conj_circ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    dftMatrix_mul_conjTranspose_self, Matrix.one_mul, Matrix.mul_assoc,
    dftMatrix_mul_conjTranspose_self, Matrix.mul_one]

/-- Circulant matrix of `vecIDFT f` is `dftMatrix p * diagonal f * (dftMatrix p)ᴴ`. -/
theorem circ_vecIDFT {p : ℕ} [NeZero p] (f : Fin p → ℂ) :
    circ (vecIDFT f) = dftMatrix p * Matrix.diagonal f * (dftMatrix p)ᴴ := by
  rw [circ_eq_dftMatrix_conj_diagonal, vecDFT_vecIDFT]

@[simp] theorem vecDFT_vecOdot {p : ℕ} [NeZero p] (a b : Fin p → ℂ) :
    vecDFT (vecOdot a b) = vecDFT a * vecDFT b := by
  apply Matrix.diagonal_injective
  rw [← dftMatrix_conj_circ, circ_vecOdot]
  calc
    (dftMatrix p)ᴴ * (circ a * circ b) * dftMatrix p
      = ((dftMatrix p)ᴴ * circ a * dftMatrix p) * ((dftMatrix p)ᴴ * circ b * dftMatrix p) := by
        calc
          (dftMatrix p)ᴴ * (circ a * circ b) * dftMatrix p
            = (dftMatrix p)ᴴ * circ a * (dftMatrix p * (dftMatrix p)ᴴ) * circ b *
                dftMatrix p := by
              rw [dftMatrix_mul_conjTranspose_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = ((dftMatrix p)ᴴ * circ a * dftMatrix p) *
                ((dftMatrix p)ᴴ * circ b * dftMatrix p) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (vecDFT a * vecDFT b) := by
        rw [dftMatrix_conj_circ, dftMatrix_conj_circ, Matrix.diagonal_mul_diagonal]; rfl

@[simp] theorem vecDFT_vecUnit (p : ℕ) [NeZero p] : vecDFT (vecUnit p) = 1 := by
  apply Matrix.diagonal_injective
  rw [← dftMatrix_conj_circ, circ_vecUnit, Matrix.mul_one, conjTranspose_dftMatrix_mul_self]
  ext k l; simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Vector exponential with respect to `vecOdot`, induced by `NormedSpace.exp (circ b)`. -/
noncomputable def vecExpOdot {p : ℕ} (b : Fin p → ℂ) : Fin p → ℂ :=
  circInv (NormedSpace.exp (circ b))

/-- Definitional unfolding of `vecExpOdot`. -/
theorem vecExpOdot_def {p : ℕ} (b : Fin p → ℂ) :
    vecExpOdot b = circInv (NormedSpace.exp (circ b)) := by rfl

private theorem exp_circ_eq_circ_vecIDFT {p : ℕ} [NeZero p] (b : Fin p → ℂ) :
    NormedSpace.exp (circ b) = circ (vecIDFT fun l ↦ Complex.exp (vecDFT b l)) := by
  let φ : (Fin p → ℂ) →ₐ[ℂ] Matrix (Fin p) (Fin p) ℂ :=
    { toFun := fun f ↦ dftMatrix p * Matrix.diagonal f * (dftMatrix p)ᴴ
      map_one' := by simp
      map_mul' := fun f g ↦ (calc
          (dftMatrix p * Matrix.diagonal f * (dftMatrix p)ᴴ) *
              (dftMatrix p * Matrix.diagonal g * (dftMatrix p)ᴴ)
            = dftMatrix p * Matrix.diagonal f * ((dftMatrix p)ᴴ * dftMatrix p) *
                Matrix.diagonal g * (dftMatrix p)ᴴ := by simp only [Matrix.mul_assoc]
          _ = dftMatrix p * (Matrix.diagonal f * Matrix.diagonal g) * (dftMatrix p)ᴴ := by
                rw [conjTranspose_dftMatrix_mul_self, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = dftMatrix p * Matrix.diagonal (f * g) * (dftMatrix p)ᴴ := by
                rw [Matrix.diagonal_mul_diagonal]; rfl).symm
      map_zero' := by simp
      map_add' := fun f g ↦ by
        rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]; rfl
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one, Matrix.diagonal_smul] }
  have hφ : Continuous φ := ContinuousLinearMap.continuous φ.toLinearMap.toContinuousLinearMap
  have hmap := (NormedSpace.map_exp φ hφ (vecDFT b)).symm
  have hpi : NormedSpace.exp (vecDFT b) = fun l ↦ Complex.exp (vecDFT b l) := by
    ext l
    let ev : (Fin p → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom ℂ (fun _ ↦ ℂ) l
    have hev := NormedSpace.map_exp ev (continuous_apply l) (vecDFT b)
    change NormedSpace.exp (vecDFT b) l = NormedSpace.exp (vecDFT b l) at hev
    rw [hev, ← Complex.exp_eq_exp_ℂ]
  change NormedSpace.exp (dftMatrix p * Matrix.diagonal (vecDFT b) * (dftMatrix p)ᴴ) =
    dftMatrix p * Matrix.diagonal (NormedSpace.exp (vecDFT b)) * (dftMatrix p)ᴴ at hmap
  rwa [← circ_eq_dftMatrix_conj_diagonal, hpi, ← circ_vecIDFT] at hmap

@[simp, grind =] theorem circ_vecExpOdot {p : ℕ} (b : Fin p → ℂ) :
    circ (vecExpOdot b) = NormedSpace.exp (circ b) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Subsingleton.elim _ _
  · have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    rw [vecExpOdot_def, exp_circ_eq_circ_vecIDFT, circInv_circ]

@[simp] theorem vecDFT_vecExpOdot {p : ℕ} [NeZero p] (b : Fin p → ℂ) (k : Fin p) :
    vecDFT (vecExpOdot b) k = Complex.exp (vecDFT b k) := by
  rw [vecExpOdot_def, exp_circ_eq_circ_vecIDFT, circInv_circ, vecDFT_vecIDFT]

/-- Invertibility of `b : Fin p → ℂ` under `vecOdot`, defined by `IsUnit (circ b)`. -/
def IsVecInvertible {p : ℕ} (b : Fin p → ℂ) : Prop := IsUnit (circ b)

/-- Definitional unfolding of `IsVecInvertible`. -/
theorem isVecInvertible_def {p : ℕ} (b : Fin p → ℂ) :
    IsVecInvertible b ↔ IsUnit (circ b) := by rfl
@[simp, grind =] theorem isVecInvertible_iff {p : ℕ} (b : Fin p → ℂ) :
    IsVecInvertible b ↔ IsUnit (circ b) := by rfl

/-- Inverse of `b : Fin p → ℂ` under `vecOdot`, extracted from `(circ b)⁻¹`. -/
noncomputable def vecInvOdot {p : ℕ} (b : Fin p → ℂ) : Fin p → ℂ := circInv (circ b)⁻¹

/-- Definitional unfolding of `vecInvOdot`. -/
theorem vecInvOdot_def {p : ℕ} (b : Fin p → ℂ) : vecInvOdot b = circInv (circ b)⁻¹ := by rfl

@[simp, grind =] theorem circ_vecInvOdot {p : ℕ} (b : Fin p → ℂ) :
    circ (vecInvOdot b) = (circ b)⁻¹ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Subsingleton.elim _ _
  · have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    by_cases hu : IsUnit (circ b)
    · have hdiag : IsUnit (Matrix.diagonal (vecDFT b)) := by
        rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
        rwa [← dftMatrix_conj_circ, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
          ← Matrix.det_mul, conjTranspose_dftMatrix_mul_self, Matrix.det_one, one_mul]
      have hinv : (circ b)⁻¹ = dftMatrix p * (Matrix.diagonal (vecDFT b))⁻¹ * (dftMatrix p)ᴴ := by
        apply Matrix.inv_eq_left_inv
        rw [circ_eq_dftMatrix_conj_diagonal b]
        calc
          (dftMatrix p * (Matrix.diagonal (vecDFT b))⁻¹ * (dftMatrix p)ᴴ) *
              (dftMatrix p * Matrix.diagonal (vecDFT b) * (dftMatrix p)ᴴ)
            = dftMatrix p * ((Matrix.diagonal (vecDFT b))⁻¹ *
                (((dftMatrix p)ᴴ * dftMatrix p) * Matrix.diagonal (vecDFT b))) *
                (dftMatrix p)ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [conjTranspose_dftMatrix_mul_self, Matrix.one_mul,
                Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hdiag),
                Matrix.mul_one, dftMatrix_mul_conjTranspose_self]
      rw [vecInvOdot_def, hinv, Matrix.inv_diagonal, ← circ_vecIDFT, circInv_circ]
    · have hinv0 : (circ b)⁻¹ = 0 :=
        Matrix.nonsing_inv_apply_not_isUnit (circ b)
          (mt (Matrix.isUnit_iff_isUnit_det (circ b)).mpr hu)
      rw [vecInvOdot_def, hinv0, ← circ_zero p, circInv_circ]

/-- Division `a /_⊙ b = a ⊙ b⁻¹` on `Fin p → ℂ` with respect to `vecOdot`. -/
noncomputable def vecDivOdot {p : ℕ} (a b : Fin p → ℂ) : Fin p → ℂ := vecOdot a (vecInvOdot b)

/-- Definitional unfolding of `vecDivOdot`. -/
theorem vecDivOdot_def {p : ℕ} (a b : Fin p → ℂ) :
    vecDivOdot a b = vecOdot a (vecInvOdot b) := by rfl
@[simp, grind =] theorem circ_vecDivOdot {p : ℕ} (a b : Fin p → ℂ) :
    circ (vecDivOdot a b) = circ a * (circ b)⁻¹ := by
  rw [vecDivOdot_def, circ_vecOdot, circ_vecInvOdot]

/-- `b` is `vecOdot`-invertible iff every DFT mode `vecDFT b k` is nonzero. -/
theorem isVecInvertible_iff_forall_vecDFT_ne_zero {p : ℕ} [NeZero p] (b : Fin p → ℂ) :
    IsVecInvertible b ↔ ∀ k : Fin p, vecDFT b k ≠ 0 := by
  rw [isVecInvertible_iff, Matrix.isUnit_iff_isUnit_det, circ_eq_dftMatrix_conj_diagonal,
    Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    dftMatrix_mul_conjTranspose_self, Matrix.det_one, one_mul, Matrix.det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]; simp

/-- Right inverse identity `b ⊙ b⁻¹ = vecUnit p` for `vecOdot`-invertible `b`. -/
theorem vecOdot_vecInvOdot {p : ℕ} {b : Fin p → ℂ} (hb : IsVecInvertible b) :
    vecOdot b (vecInvOdot b) = vecUnit p := by
  apply circ_injective p; rw [circ_vecOdot, circ_vecInvOdot, circ_vecUnit]
  exact Matrix.mul_nonsing_inv (circ b)
    ((Matrix.isUnit_iff_isUnit_det (circ b)).mp ((isVecInvertible_iff b).mp hb))

/-- Left inverse identity `b⁻¹ ⊙ b = vecUnit p` for `vecOdot`-invertible `b`. -/
theorem vecInvOdot_vecOdot {p : ℕ} {b : Fin p → ℂ} (hb : IsVecInvertible b) :
    vecOdot (vecInvOdot b) b = vecUnit p := vecOdot_comm _ _ ▸ vecOdot_vecInvOdot hb

/-- DFT of the `vecOdot`-inverse is entrywise reciprocal. -/
theorem vecDFT_vecInvOdot {p : ℕ} [NeZero p] {b : Fin p → ℂ} (hb : IsVecInvertible b)
    (k : Fin p) : vecDFT (vecInvOdot b) k = (vecDFT b k)⁻¹ := by
  have hne : vecDFT b k ≠ 0 := (isVecInvertible_iff_forall_vecDFT_ne_zero b).mp hb k
  have hmul := congrFun (vecDFT_vecOdot b (vecInvOdot b)) k
  rw [vecOdot_vecInvOdot hb, vecDFT_vecUnit, Pi.mul_apply, Pi.one_apply] at hmul
  exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne]; exact hmul.symm)

/-- DFT of `vecDivOdot` is entrywise quotient. -/
theorem vecDFT_vecDivOdot {p : ℕ} [NeZero p] (a : Fin p → ℂ) {b : Fin p → ℂ}
    (hb : IsVecInvertible b) (k : Fin p) :
    vecDFT (vecDivOdot a b) k = vecDFT a k / vecDFT b k := by
  rw [vecDivOdot_def, div_eq_mul_inv, ← vecDFT_vecInvOdot hb k]
  exact congrFun (vecDFT_vecOdot a (vecInvOdot b)) k

/-! ### 2. Third-Order T-Product Tensor Carrier `TTensor m n p` -/

/-- Third-order complex tensor `ℂ^{m × n × p}` for the T-product algebra. -/
@[ext]
structure TTensor (m n p : ℕ) where
  /-- Entry `(i, j, k)` of the third-order tensor. -/
  entry : Fin m → Fin n → Fin p → ℂ

/-- Coercion of `TTensor m n p` to entry functions `Fin m → Fin n → Fin p → ℂ`. -/
instance instCoeFunTTensor (m n p : ℕ) :
    CoeFun (TTensor m n p) (fun _ ↦ Fin m → Fin n → Fin p → ℂ) where
  coe := TTensor.entry

@[simp] theorem TTensor.mk_apply {m n p : ℕ} (f : Fin m → Fin n → Fin p → ℂ)
    (i : Fin m) (j : Fin n) (k : Fin p) : (⟨f⟩ : TTensor m n p) i j k = f i j k := by rfl

/-- Pointwise extensionality for `TTensor m n p`. -/
theorem TTensor.ext_apply {m n p : ℕ} {C D : TTensor m n p}
    (h : ∀ i j k, C i j k = D i j k) : C = D :=
  TTensor.ext (funext fun i ↦ funext fun j ↦ funext fun k ↦ h i j k)

/-- Entrywise additive commutative group on `TTensor m n p`. -/
instance instAddCommGroupTTensor (m n p : ℕ) : AddCommGroup (TTensor m n p) where
  zero := ⟨0⟩
  add C D := ⟨C.entry + D.entry⟩
  neg C := ⟨-C.entry⟩
  sub C D := ⟨C.entry - D.entry⟩
  nsmul k C := ⟨k • C.entry⟩
  zsmul k C := ⟨k • C.entry⟩
  add_assoc _ _ _ := by apply TTensor.ext; exact add_assoc _ _ _
  zero_add _ := by apply TTensor.ext; exact zero_add _
  add_zero _ := by apply TTensor.ext; exact add_zero _
  add_comm _ _ := by apply TTensor.ext; exact add_comm _ _
  neg_add_cancel _ := by apply TTensor.ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply TTensor.ext; exact sub_eq_add_neg _ _
  nsmul_zero _ := by apply TTensor.ext; exact zero_smul ℕ _
  nsmul_succ _ _ := by apply TTensor.ext; exact succ_nsmul _ _
  zsmul_zero' _ := by apply TTensor.ext; exact zero_smul ℤ _
  zsmul_succ' _ _ := by apply TTensor.ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by apply TTensor.ext; exact SubNegMonoid.zsmul_neg' _ _

/-- Complex vector space structure on `TTensor m n p`. -/
instance instModuleComplexTTensor (m n p : ℕ) : Module ℂ (TTensor m n p) where
  smul c C := ⟨c • C.entry⟩
  one_smul _ := by apply TTensor.ext; exact one_smul ℂ _
  mul_smul _ _ _ := by apply TTensor.ext; exact mul_smul _ _ _
  smul_zero _ := by apply TTensor.ext; exact smul_zero _
  smul_add _ _ _ := by apply TTensor.ext; exact smul_add _ _ _
  add_smul _ _ _ := by apply TTensor.ext; exact add_smul _ _ _
  zero_smul _ := by apply TTensor.ext; exact zero_smul ℂ _

/-- Real vector space structure on `TTensor m n p`. -/
instance instModuleRealTTensor (m n p : ℕ) : Module ℝ (TTensor m n p) where
  smul c C := ⟨(c : ℂ) • C.entry⟩
  one_smul _ := by apply TTensor.ext; simp
  mul_smul _ _ _ := by apply TTensor.ext; simp [mul_smul]
  smul_zero _ := by apply TTensor.ext; simp
  smul_add _ _ _ := by apply TTensor.ext; simp [smul_add]
  add_smul _ _ _ := by apply TTensor.ext; simp [add_smul]
  zero_smul _ := by apply TTensor.ext; simp

@[simp, grind =] theorem zero_apply {m n p : ℕ} (i : Fin m) (j : Fin n) (k : Fin p) :
    (0 : TTensor m n p) i j k = 0 := by rfl
@[simp, grind =] theorem add_apply {m n p : ℕ} (C D : TTensor m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) : (C + D) i j k = C i j k + D i j k := by rfl
@[simp, grind =] theorem sub_apply {m n p : ℕ} (C D : TTensor m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) : (C - D) i j k = C i j k - D i j k := by rfl
@[simp, grind =] theorem neg_apply {m n p : ℕ} (C : TTensor m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) : (-C) i j k = -C i j k := by rfl
@[simp, grind =] theorem smul_complex_apply {m n p : ℕ} (c : ℂ) (C : TTensor m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) : (c • C) i j k = c * C i j k := by rfl
@[simp, grind =] theorem smul_real_apply {m n p : ℕ} (c : ℝ) (C : TTensor m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) : (c • C) i j k = (c : ℂ) * C i j k := by rfl

/-- Scalar tower compatibility between `ℝ` and `ℂ` on `TTensor m n p`. -/
instance instIsScalarTowerRealComplexTTensor (m n p : ℕ) :
    IsScalarTower ℝ ℂ (TTensor m n p) where
  smul_assoc r c C := TTensor.ext_apply fun _ _ _ ↦ by simp [mul_assoc]

/-- Commuting scalar actions of `ℝ` and `ℂ` on `TTensor m n p`. -/
instance instSMulCommClassRealComplexTTensor (m n p : ℕ) :
    SMulCommClass ℝ ℂ (TTensor m n p) where
  smul_comm r c C := TTensor.ext_apply fun _ _ _ ↦ by simp; ring

@[simp] theorem sum_apply {ι : Type*} {m n p : ℕ} (s : Finset ι) (f : ι → TTensor m n p)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    (∑ x ∈ s, f x) i j k = ∑ x ∈ s, f x i j k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Block-circulant matrix unfolding `bcirc(C)` of `C : TTensor m n p`. -/
def bcirc {m n p : ℕ} (C : TTensor m n p) : Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ :=
  Matrix.of fun ri sj ↦ C ri.2 sj.2 (ri.1 - sj.1)

/-- Definitional unfolding of `bcirc`. -/
theorem bcirc_def {m n p : ℕ} (C : TTensor m n p) :
    bcirc C = Matrix.of fun ri sj ↦ C ri.2 sj.2 (ri.1 - sj.1) := by rfl
@[simp, grind =] theorem bcirc_apply {m n p : ℕ} (C : TTensor m n p)
    (ri : Fin p × Fin m) (sj : Fin p × Fin n) :
    bcirc C ri sj = C ri.2 sj.2 (ri.1 - sj.1) := by rfl

/-- Left-inverse `bcirc⁻¹` extracting the `0`-th block column of a block matrix. -/
def bcircInv {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ) : TTensor m n p :=
  ⟨fun i j r ↦ M (r, i) (⟨0, r.pos⟩, j)⟩

/-- Definitional unfolding of `bcircInv`. -/
theorem bcircInv_def {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ) :
    bcircInv M = ⟨fun i j r ↦ M (r, i) (⟨0, r.pos⟩, j)⟩ := by rfl

@[simp, grind =] theorem bcircInv_apply_zero {m n p : ℕ} [NeZero p]
    (M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ) (i : Fin m) (j : Fin n) (r : Fin p) :
    bcircInv M i j r = M (r, i) (0, j) := by
  have h0 : (⟨0, r.pos⟩ : Fin p) = 0 := Fin.ext rfl
  simp [bcircInv_def, h0]

@[simp, grind =] theorem bcircInv_bcirc {m n p : ℕ} (C : TTensor m n p) :
    bcircInv (bcirc C) = C := by
  apply TTensor.ext_apply; intro i j r
  have : NeZero p := ⟨Nat.ne_of_gt r.pos⟩
  have h0 : (⟨0, r.pos⟩ : Fin p) = 0 := Fin.ext rfl
  rw [bcircInv_def]; dsimp only; rw [h0, bcirc_apply, sub_zero]

/-- `bcirc` is injective on `TTensor m n p`. -/
theorem bcirc_injective {m n p : ℕ} :
    Function.Injective (bcirc (m := m) (n := n) (p := p)) :=
  Function.LeftInverse.injective bcircInv_bcirc

@[simp] theorem bcirc_inj {m n p : ℕ} {C D : TTensor m n p} : bcirc C = bcirc D ↔ C = D :=
  bcirc_injective.eq_iff

/-- Every `bcirc C` is block-circulant in the sense of `Matrix.IsBlockCirculant`. -/
theorem isBlockCirculant_bcirc {m n p : ℕ} (C : TTensor m n p) :
    Matrix.IsBlockCirculant (bcirc C) := fun r s k i j ↦ by
  have : NeZero p := ⟨Nat.ne_of_gt r.pos⟩
  simp [bcirc_apply, add_sub_add_right_eq_sub]

/-- Right inverse of `bcirc` on block-circulant matrices. -/
theorem bcirc_bcircInv_of_isBlockCirculant {m n p : ℕ}
    {M : Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ} (hM : Matrix.IsBlockCirculant M) :
    bcirc (bcircInv M) = M := by
  ext ⟨r, i⟩ ⟨s, j⟩
  have : NeZero p := ⟨Nat.ne_of_gt r.pos⟩
  have h0 : (⟨0, (r - s).pos⟩ : Fin p) = 0 := Fin.ext rfl
  simp only [bcirc_apply, bcircInv_def, h0]
  exact ((Matrix.isBlockCirculant_iff_sub.mp hM) r s i j).symm

@[simp] theorem bcirc_zero (m n p : ℕ) : bcirc (0 : TTensor m n p) = 0 := by ext; rfl
@[simp] theorem bcirc_add {m n p : ℕ} (C D : TTensor m n p) : bcirc (C + D) = bcirc C + bcirc D :=
  by ext; rfl
@[simp] theorem bcirc_sub {m n p : ℕ} (C D : TTensor m n p) : bcirc (C - D) = bcirc C - bcirc D :=
  by ext; rfl
@[simp] theorem bcirc_neg {m n p : ℕ} (C : TTensor m n p) : bcirc (-C) = -bcirc C := by ext; rfl
@[simp] theorem bcirc_smul_complex {m n p : ℕ} (c : ℂ) (C : TTensor m n p) :
    bcirc (c • C) = c • bcirc C := by ext; rfl
@[simp] theorem bcirc_smul_real {m n p : ℕ} (c : ℝ) (C : TTensor m n p) :
    bcirc (c • C) = c • bcirc C := by ext; rfl
@[simp] theorem bcirc_sum {ι : Type*} {m n p : ℕ} (s : Finset ι) (f : ι → TTensor m n p) :
    bcirc (∑ x ∈ s, f x) = ∑ x ∈ s, bcirc (f x) := by ext ⟨r, i⟩ ⟨t, j⟩; simp [Matrix.sum_apply]

/-- Block-column unfolding `unfold(C) : Matrix (Fin p × Fin m) (Fin n) ℂ`. -/
def unfold {m n p : ℕ} (C : TTensor m n p) : Matrix (Fin p × Fin m) (Fin n) ℂ :=
  Matrix.of fun ri j ↦ C ri.2 j ri.1

/-- Definitional unfolding of `unfold`. -/
theorem unfold_def {m n p : ℕ} (C : TTensor m n p) :
    unfold C = Matrix.of fun ri j ↦ C ri.2 j ri.1 := by rfl
@[simp, grind =] theorem unfold_apply {m n p : ℕ} (C : TTensor m n p)
    (ri : Fin p × Fin m) (j : Fin n) : unfold C ri j = C ri.2 j ri.1 := by rfl

/-- Inverse `fold` of `unfold`. -/
def fold {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℂ) : TTensor m n p :=
  ⟨fun i j r ↦ M (r, i) j⟩

/-- Definitional unfolding of `fold`. -/
theorem fold_def {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℂ) :
    fold M = ⟨fun i j r ↦ M (r, i) j⟩ := by rfl
@[simp, grind =] theorem fold_apply {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) (r : Fin p) : fold M i j r = M (r, i) j := by rfl
@[simp, grind =] theorem fold_unfold {m n p : ℕ} (C : TTensor m n p) : fold (unfold C) = C := by
  apply TTensor.ext_apply; intro _ _ _; rfl
@[simp, grind =] theorem unfold_fold {m n p : ℕ} (M : Matrix (Fin p × Fin m) (Fin n) ℂ) :
    unfold (fold M) = M := by ext ⟨r, i⟩ j; rfl

/-- Third-order T-product `C ⋆ D = fold(bcirc(C) * unfold(D))`. -/
def tprod {m n k p : ℕ} (C : TTensor m n p) (D : TTensor n k p) : TTensor m k p :=
  fold (bcirc C * unfold D)

/-- Definitional unfolding of `tprod`. -/
theorem tprod_def {m n k p : ℕ} (C : TTensor m n p) (D : TTensor n k p) :
    tprod C D = fold (bcirc C * unfold D) := by rfl
@[simp, grind =] theorem tprod_apply {m n k p : ℕ} (C : TTensor m n p) (D : TTensor n k p)
    (i : Fin m) (l : Fin k) (r : Fin p) :
    tprod C D i l r = ∑ s : Fin p, ∑ j : Fin n, C i j (r - s) * D j l s := by
  simp [tprod_def, Matrix.mul_apply, Fintype.sum_prod_type]

@[simp, grind =] theorem bcirc_tprod {m n k p : ℕ} (C : TTensor m n p) (D : TTensor n k p) :
    bcirc (tprod C D) = bcirc C * bcirc D := by
  ext ⟨r, i⟩ ⟨t, l⟩
  have : NeZero p := ⟨Nat.ne_of_gt r.pos⟩
  simp only [bcirc_apply, tprod_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hbij : Function.Bijective (fun s : Fin p ↦ s - t) :=
    ⟨fun a b h ↦ sub_left_injective h, fun u ↦ ⟨u + t, add_sub_cancel_right u t⟩⟩
  rw [← Fintype.sum_bijective (fun s : Fin p ↦ s - t) hbij _ _ fun s ↦ rfl]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (r - t - (s - t) : Fin p) = r - s := by abel
  rw [hsub]

/-- Associativity of the T-product `tprod`. -/
theorem tprod_assoc {m n k l p : ℕ} (A : TTensor m n p) (B : TTensor n k p) (C : TTensor k l p) :
    tprod (tprod A B) C = tprod A (tprod B C) := bcirc_injective (by simp [Matrix.mul_assoc])
/-- Right distributivity of `tprod` over addition. -/
theorem tprod_add {m n k p : ℕ} (A : TTensor m n p) (B C : TTensor n k p) :
    tprod A (B + C) = tprod A B + tprod A C := bcirc_injective (by simp [Matrix.mul_add])
/-- Left distributivity of `tprod` over addition. -/
theorem add_tprod {m n k p : ℕ} (A B : TTensor m n p) (C : TTensor n k p) :
    tprod (A + B) C = tprod A C + tprod B C := bcirc_injective (by simp [Matrix.add_mul])
@[simp] theorem tprod_zero {m n k p : ℕ} (A : TTensor m n p) :
    tprod A (0 : TTensor n k p) = 0 := bcirc_injective (by simp)
@[simp] theorem zero_tprod {m n k p : ℕ} (A : TTensor n k p) :
    tprod (0 : TTensor m n p) A = 0 := bcirc_injective (by simp)
/-- Left scalar multiplication commutes with `tprod`. -/
theorem smul_tprod {m n k p : ℕ} (c : ℂ) (A : TTensor m n p) (B : TTensor n k p) :
    tprod (c • A) B = c • tprod A B := bcirc_injective (by simp)
/-- Right scalar multiplication commutes with `tprod`. -/
theorem tprod_smul {m n k p : ℕ} (c : ℂ) (A : TTensor m n p) (B : TTensor n k p) :
    tprod A (c • B) = c • tprod A B := bcirc_injective (by simp)

/-- Conjugate transpose `Cᴴ = bcirc⁻¹(bcirc(C)ᴴ)` of a T-product tensor. -/
def TTensor.conjTranspose {m n p : ℕ} (C : TTensor m n p) : TTensor n m p :=
  bcircInv (bcirc C)ᴴ

/-- Definitional unfolding of `TTensor.conjTranspose`. -/
theorem TTensor.conjTranspose_def {m n p : ℕ} (C : TTensor m n p) :
    C.conjTranspose = bcircInv (bcirc C)ᴴ := by rfl
@[simp, grind =] theorem TTensor.conjTranspose_apply {m n p : ℕ} (C : TTensor m n p)
    (j : Fin n) (i : Fin m) (r : Fin p) : C.conjTranspose j i r = star (C i j (-r)) := by
  have : NeZero p := ⟨Nat.ne_of_gt r.pos⟩
  have h0 : (⟨0, r.pos⟩ : Fin p) = 0 := Fin.ext rfl
  rw [TTensor.conjTranspose_def, bcircInv_def]; dsimp only
  rw [h0, Matrix.conjTranspose_apply, bcirc_apply, zero_sub]
@[simp, grind =] theorem bcirc_conjTranspose {m n p : ℕ} (C : TTensor m n p) :
    bcirc C.conjTranspose = (bcirc C)ᴴ :=
  bcirc_bcircInv_of_isBlockCirculant (isBlockCirculant_bcirc C).conjTranspose
@[simp] theorem TTensor.conjTranspose_conjTranspose {m n p : ℕ} (C : TTensor m n p) :
    C.conjTranspose.conjTranspose = C := bcirc_injective (by simp)
@[simp] theorem TTensor.conjTranspose_tprod {m n k p : ℕ} (C : TTensor m n p) (D : TTensor n k p) :
    (tprod C D).conjTranspose = tprod D.conjTranspose C.conjTranspose := bcirc_injective (by simp)

/-- Non-conjugate transpose `Cᵀ = bcirc⁻¹(bcirc(C)ᵀ)` of a T-product tensor. -/
def TTensor.transpose {m n p : ℕ} (C : TTensor m n p) : TTensor n m p := bcircInv (bcirc C)ᵀ

/-- Definitional unfolding of `TTensor.transpose`. -/
theorem TTensor.transpose_def {m n p : ℕ} (C : TTensor m n p) :
    C.transpose = bcircInv (bcirc C)ᵀ := by rfl
@[simp, grind =] theorem TTensor.transpose_apply {m n p : ℕ} (C : TTensor m n p)
    (j : Fin n) (i : Fin m) (r : Fin p) : C.transpose j i r = C i j (-r) := by
  have : NeZero p := ⟨Nat.ne_of_gt r.pos⟩
  have h0 : (⟨0, r.pos⟩ : Fin p) = 0 := Fin.ext rfl
  rw [TTensor.transpose_def, bcircInv_def]; dsimp only
  rw [h0, Matrix.transpose_apply, bcirc_apply, zero_sub]
@[simp, grind =] theorem bcirc_transpose {m n p : ℕ} (C : TTensor m n p) :
    bcirc C.transpose = (bcirc C)ᵀ :=
  bcirc_bcircInv_of_isBlockCirculant (isBlockCirculant_bcirc C).transpose
@[simp] theorem TTensor.transpose_transpose {m n p : ℕ} (C : TTensor m n p) :
    C.transpose.transpose = C := bcirc_injective (by simp)

/-- Identity T-product tensor `I_{mmp} = bcirc⁻¹(I_{mp})`. -/
def idTensor (m p : ℕ) : TTensor m m p := bcircInv 1

/-- Definitional unfolding of `idTensor`. -/
theorem idTensor_def (m p : ℕ) : idTensor m p = bcircInv 1 := by rfl
@[simp, grind =] theorem idTensor_apply (m p : ℕ) (i j : Fin m) (r : Fin p) :
    idTensor m p i j r = if (r : ℕ) = 0 ∧ i = j then 1 else 0 := by
  have : NeZero p := ⟨Nat.ne_of_gt r.pos⟩
  have h0 : (⟨0, r.pos⟩ : Fin p) = 0 := Fin.ext rfl
  rw [idTensor_def, bcircInv_def]; dsimp only
  rw [h0, Matrix.one_apply]
  have hr : (r = (0 : Fin p)) ↔ (r : ℕ) = 0 := ⟨congrArg Fin.val, fun h ↦ Fin.ext h⟩
  simp only [Prod.mk.injEq, hr]
@[simp, grind =] theorem bcirc_idTensor (m p : ℕ) : bcirc (idTensor m p) = 1 :=
  bcirc_bcircInv_of_isBlockCirculant Matrix.isBlockCirculant_one
@[simp] theorem tprod_idTensor {m n p : ℕ} (C : TTensor m n p) : tprod C (idTensor n p) = C :=
  bcirc_injective (by simp)
@[simp] theorem idTensor_tprod {m n p : ℕ} (C : TTensor m n p) : tprod (idTensor m p) C = C :=
  bcirc_injective (by simp)

/-- Zero T-product tensor `O_{mnp}`. -/
def zeroTensor (m n p : ℕ) : TTensor m n p := 0

/-- Definitional unfolding of `zeroTensor`. -/
theorem zeroTensor_def (m n p : ℕ) : zeroTensor m n p = 0 := by rfl
@[simp, grind =] theorem zeroTensor_apply (m n p : ℕ) (i : Fin m) (j : Fin n) (k : Fin p) :
    zeroTensor m n p i j k = 0 := by rfl

/-- Hermitian T-product tensor predicate `Cᴴ = C`. -/
def TTensor.IsTHermitian {m p : ℕ} (C : TTensor m m p) : Prop := C.conjTranspose = C

/-- Definitional unfolding of `TTensor.IsTHermitian`. -/
theorem TTensor.isTHermitian_def {m p : ℕ} (C : TTensor m m p) :
    C.IsTHermitian ↔ C.conjTranspose = C := by rfl
@[simp, grind =] theorem TTensor.isTHermitian_iff_bcirc {m p : ℕ} (C : TTensor m m p) :
    C.IsTHermitian ↔ (bcirc C).IsHermitian := by
  rw [TTensor.isTHermitian_def, ← bcirc_inj, bcirc_conjTranspose, Matrix.IsHermitian]
/-- The identity tensor `idTensor m p` is Hermitian. -/
theorem isTHermitian_idTensor (m p : ℕ) : (idTensor m p).IsTHermitian := by
  simp [Matrix.isHermitian_one]

/-- Symmetric T-product tensor predicate `Cᵀ = C`. -/
def TTensor.IsTSymmetric {m p : ℕ} (C : TTensor m m p) : Prop := C.transpose = C

/-- Definitional unfolding of `TTensor.IsTSymmetric`. -/
theorem TTensor.isTSymmetric_def {m p : ℕ} (C : TTensor m m p) :
    C.IsTSymmetric ↔ C.transpose = C := by rfl
@[simp, grind =] theorem TTensor.isTSymmetric_iff_bcirc {m p : ℕ} (C : TTensor m m p) :
    C.IsTSymmetric ↔ (bcirc C).IsSymm := by
  rw [TTensor.isTSymmetric_def, ← bcirc_inj, bcirc_transpose, Matrix.IsSymm]

/-- Unitary T-product tensor predicate `Uᴴ ⋆ U = I_{mmp} ∧ U ⋆ Uᴴ = I_{mmp}`. -/
def TTensor.IsTUnitary {m p : ℕ} (U : TTensor m m p) : Prop :=
  tprod U.conjTranspose U = idTensor m p ∧ tprod U U.conjTranspose = idTensor m p

/-- Definitional unfolding of `TTensor.IsTUnitary`. -/
theorem TTensor.isTUnitary_def {m p : ℕ} (U : TTensor m m p) :
    U.IsTUnitary ↔
      tprod U.conjTranspose U = idTensor m p ∧ tprod U U.conjTranspose = idTensor m p := by rfl
@[simp, grind =] theorem TTensor.isTUnitary_iff_bcirc {m p : ℕ} (U : TTensor m m p) :
    U.IsTUnitary ↔ (bcirc U)ᴴ * bcirc U = 1 ∧ bcirc U * (bcirc U)ᴴ = 1 := by
  rw [TTensor.isTUnitary_def, ← bcirc_inj, ← bcirc_inj]; simp
/-- The identity tensor `idTensor m p` is unitary. -/
theorem isTUnitary_idTensor (m p : ℕ) : (idTensor m p).IsTUnitary := by simp

/-! ### 3. C*-Algebra, Normed Space, Borel Space, and Loewner Order on `TTensor` -/

/-- Ring structure on square T-product tensors `TTensor m m p` under `tprod`. -/
instance instRingTTensor (m p : ℕ) : Ring (TTensor m m p) where
  one := idTensor m p
  mul := tprod
  mul_assoc := tprod_assoc
  one_mul := idTensor_tprod
  mul_one := tprod_idTensor
  left_distrib := tprod_add
  right_distrib := add_tprod
  zero_mul := zero_tprod
  mul_zero := tprod_zero

@[simp] theorem one_eq_idTensor (m p : ℕ) : (1 : TTensor m m p) = idTensor m p := by rfl
/-- Multiplication in `Ring (TTensor m m p)` is `tprod`. -/
theorem mul_eq_tprod {m p : ℕ} (C D : TTensor m m p) : C * D = tprod C D := by rfl
/-- `bcirc` maps `1` to `1`. -/
theorem bcirc_one (m p : ℕ) : bcirc (1 : TTensor m m p) = 1 := bcirc_idTensor m p
@[simp, grind =] theorem bcirc_mul {m p : ℕ} (C D : TTensor m m p) :
    bcirc (C * D) = bcirc C * bcirc D := bcirc_tprod C D
@[simp, grind =] theorem bcirc_pow {m p : ℕ} (C : TTensor m m p) (k : ℕ) :
    bcirc (C ^ k) = (bcirc C) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, bcirc_mul, ih]

/-- Involutive `StarRing` structure on `TTensor m m p` via `TTensor.conjTranspose`. -/
instance instStarRingTTensor (m p : ℕ) : StarRing (TTensor m m p) where
  star := TTensor.conjTranspose
  star_involutive := TTensor.conjTranspose_conjTranspose
  star_mul := TTensor.conjTranspose_tprod
  star_add C D := bcirc_injective (by simp)

/-- `star` on `TTensor m m p` coincides with `TTensor.conjTranspose`. -/
theorem star_eq_conjTranspose {m p : ℕ} (C : TTensor m m p) : star C = C.conjTranspose := by rfl
@[simp, grind =] theorem bcirc_star {m p : ℕ} (C : TTensor m m p) : bcirc (star C) = (bcirc C)ᴴ :=
  bcirc_conjTranspose C

/-- Complex algebra structure on `TTensor m m p`. -/
instance instAlgebraComplexTTensor (m p : ℕ) : Algebra ℂ (TTensor m m p) :=
  Algebra.ofModule smul_tprod tprod_smul

/-- Real algebra structure on `TTensor m m p`. -/
instance instAlgebraRealTTensor (m p : ℕ) : Algebra ℝ (TTensor m m p) :=
  Algebra.ofModule (fun _ _ _ ↦ bcirc_injective (by simp))
    (fun _ _ _ ↦ bcirc_injective (by simp))

/-- Complex `StarModule` structure on `TTensor m m p`. -/
instance instStarModuleComplexTTensor (m p : ℕ) : StarModule ℂ (TTensor m m p) where
  star_smul c C := bcirc_injective (by simp)

/-- Real `StarModule` structure on `TTensor m m p`. -/
instance instStarModuleRealTTensor (m p : ℕ) : StarModule ℝ (TTensor m m p) where
  star_smul c C := bcirc_injective (by simp)

/-- Spectral operator norm on `TTensor m n p` induced from `bcirc` in the L2 operator norm. -/
noncomputable instance instNormedAddCommGroupTTensor (m n p : ℕ) :
    NormedAddCommGroup (TTensor m n p) :=
  NormedAddCommGroup.induced (TTensor m n p) (Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ)
    (AddMonoidHom.mk' bcirc fun _ _ ↦ bcirc_add _ _) bcirc_injective

@[simp, grind =] theorem norm_bcirc {m n p : ℕ} (C : TTensor m n p) : ‖bcirc C‖ = ‖C‖ := by rfl
/-- Definitional unfolding of the spectral norm on `TTensor m n p`. -/
theorem norm_def {m n p : ℕ} (C : TTensor m n p) : ‖C‖ = ‖bcirc C‖ := by rfl
/-- `bcirc` is an isometric embedding. -/
theorem isometry_bcirc (m n p : ℕ) : Isometry (bcirc (m := m) (n := n) (p := p)) :=
  fun _ _ ↦ by rfl
/-- `bcirc` is continuous. -/
theorem continuous_bcirc (m n p : ℕ) : Continuous (bcirc (m := m) (n := n) (p := p)) :=
  (isometry_bcirc m n p).continuous

/-- Complex `NormedSpace` structure on `TTensor m n p`. -/
noncomputable instance instNormedSpaceComplexTTensor (m n p : ℕ) :
    NormedSpace ℂ (TTensor m n p) :=
  { instModuleComplexTTensor m n p with
    norm_smul_le c C := by
      change ‖bcirc (c • C)‖ ≤ ‖c‖ * ‖bcirc C‖
      rw [bcirc_smul_complex]; exact norm_smul_le c (bcirc C) }

/-- Real `NormedSpace` structure on `TTensor m n p`. -/
noncomputable instance instNormedSpaceRealTTensor (m n p : ℕ) :
    NormedSpace ℝ (TTensor m n p) :=
  { instModuleRealTTensor m n p with
    norm_smul_le c C := by
      change ‖bcirc (c • C)‖ ≤ ‖c‖ * ‖bcirc C‖
      rw [bcirc_smul_real]; exact norm_smul_le c (bcirc C) }

/-- Finite-dimensionality of `TTensor m n p` over `ℂ`. -/
instance instFiniteDimensionalComplexTTensor (m n p : ℕ) :
    FiniteDimensional ℂ (TTensor m n p) :=
  Module.Finite.equiv
    ({ toFun := fun f ↦ (⟨f⟩ : TTensor m n p)
       invFun := TTensor.entry
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (Fin m → Fin n → Fin p → ℂ) ≃ₗ[ℂ] TTensor m n p)

/-- Finite-dimensionality of `TTensor m n p` over `ℝ`. -/
instance instFiniteDimensionalRealTTensor (m n p : ℕ) :
    FiniteDimensional ℝ (TTensor m n p) :=
  Module.Finite.trans ℂ (TTensor m n p)

/-- Borel measurable space structure on `TTensor m n p`. -/
noncomputable instance instMeasurableSpaceTTensor (m n p : ℕ) :
    MeasurableSpace (TTensor m n p) := borel (TTensor m n p)
/-- `TTensor m n p` is a `BorelSpace`. -/
instance instBorelSpaceTTensor (m n p : ℕ) : BorelSpace (TTensor m n p) := ⟨rfl⟩

/-- Coordinate projection `(i, j, k)` on `TTensor m n p` is continuous. -/
theorem continuous_apply_ttensor {m n p : ℕ} (i : Fin m) (j : Fin n) (k : Fin p) :
    Continuous (fun C : TTensor m n p ↦ C i j k) := by
  have : NeZero p := ⟨Nat.ne_of_gt k.pos⟩
  have h0 : (⟨0, k.pos⟩ : Fin p) = 0 := Fin.ext rfl
  have heq : (fun C : TTensor m n p ↦ C i j k) = fun C ↦ bcirc C (k, i) (⟨0, k.pos⟩, j) := by
    ext C; simp [bcirc_apply, h0]
  rw [heq]; exact (continuous_apply_apply (k, i) (⟨0, k.pos⟩, j)).comp (continuous_bcirc m n p)

/-- `bcircInv` is continuous. -/
theorem continuous_bcircInv (m n p : ℕ) : Continuous (bcircInv (m := m) (n := n) (p := p)) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := bcircInv
       map_add' := fun _ _ ↦ TTensor.ext_apply fun _ _ _ ↦ by simp [bcircInv_def]
       map_smul' := fun _ _ ↦ TTensor.ext_apply fun _ _ _ ↦ by simp [bcircInv_def] } :
      Matrix (Fin p × Fin m) (Fin p × Fin n) ℂ →ₗ[ℂ] TTensor m n p)

/-- `NormedRing` structure on square T-product tensors `TTensor m m p`. -/
noncomputable instance instNormedRingTTensor (m p : ℕ) : NormedRing (TTensor m m p) :=
  { instRingTTensor m p, instNormedAddCommGroupTTensor m m p with
    norm_mul_le C D := by
      change ‖bcirc (C * D)‖ ≤ ‖bcirc C‖ * ‖bcirc D‖
      rw [bcirc_mul]; exact norm_mul_le (bcirc C) (bcirc D) }

/-- Complex `NormedAlgebra` structure on `TTensor m m p`. -/
noncomputable instance instNormedAlgebraComplexTTensor (m p : ℕ) :
    NormedAlgebra ℂ (TTensor m m p) :=
  { instAlgebraComplexTTensor m p with norm_smul_le := norm_smul_le }

/-- Real `NormedAlgebra` structure on `TTensor m m p`. -/
noncomputable instance instNormedAlgebraRealTTensor (m p : ℕ) :
    NormedAlgebra ℝ (TTensor m m p) :=
  { instAlgebraRealTTensor m p with norm_smul_le := norm_smul_le }

/-- `CStarRing` structure on `TTensor m m p`. -/
instance instCStarRingTTensor (m p : ℕ) : CStarRing (TTensor m m p) where
  norm_mul_self_le C := by
    change ‖bcirc C‖ * ‖bcirc C‖ ≤ ‖bcirc (star C * C)‖
    rw [bcirc_mul, bcirc_star, Matrix.l2_opNorm_conjTranspose_mul_self]

/-- Unital `CStarAlgebra` structure on `TTensor m m p`. -/
noncomputable instance instCStarAlgebraTTensor (m p : ℕ) : CStarAlgebra (TTensor m m p) :=
  { instNormedAlgebraComplexTTensor m p, instStarModuleComplexTTensor m p with }

/-- T-positive semidefinite predicate `IsTPSD`, defined by `(bcirc C).PosSemidef`. -/
def TTensor.IsTPSD {m p : ℕ} (C : TTensor m m p) : Prop := (bcirc C).PosSemidef

/-- Definitional unfolding of `TTensor.IsTPSD`. -/
theorem TTensor.isTPSD_def {m p : ℕ} (C : TTensor m m p) :
    C.IsTPSD ↔ (bcirc C).PosSemidef := by rfl
@[simp, grind =] theorem TTensor.isTPSD_iff_bcirc {m p : ℕ} (C : TTensor m m p) :
    C.IsTPSD ↔ (bcirc C).PosSemidef := by rfl
/-- Every TPSD tensor is Hermitian. -/
theorem TTensor.IsTPSD.isTHermitian {m p : ℕ} {C : TTensor m m p} (hC : C.IsTPSD) :
    C.IsTHermitian :=
  (TTensor.isTHermitian_iff_bcirc C).mpr ((TTensor.isTPSD_iff_bcirc C).mp hC).isHermitian

/-- T-positive definite predicate `IsTPD`, defined by `(bcirc C).PosDef`. -/
def TTensor.IsTPD {m p : ℕ} (C : TTensor m m p) : Prop := (bcirc C).PosDef

/-- Definitional unfolding of `TTensor.IsTPD`. -/
theorem TTensor.isTPD_def {m p : ℕ} (C : TTensor m m p) :
    C.IsTPD ↔ (bcirc C).PosDef := by rfl
@[simp, grind =] theorem TTensor.isTPD_iff_bcirc {m p : ℕ} (C : TTensor m m p) :
    C.IsTPD ↔ (bcirc C).PosDef := by rfl
/-- Every TPD tensor is TPSD. -/
theorem TTensor.IsTPD.isTPSD {m p : ℕ} {C : TTensor m m p} (hC : C.IsTPD) : C.IsTPSD :=
  (TTensor.isTPSD_iff_bcirc C).mpr ((TTensor.isTPD_iff_bcirc C).mp hC).posSemidef
/-- Every TPD tensor is Hermitian. -/
theorem TTensor.IsTPD.isTHermitian {m p : ℕ} {C : TTensor m m p} (hC : C.IsTPD) :
    C.IsTHermitian := hC.isTPSD.isTHermitian

/-- Loewner partial order on square T-product tensors `TTensor m m p`. -/
noncomputable instance instPartialOrderTTensor (m p : ℕ) : PartialOrder (TTensor m m p) :=
  PartialOrder.lift (bcirc (m := m) (n := m) (p := p)) bcirc_injective

@[simp, grind =] theorem le_iff_bcirc_le {m p : ℕ} {C D : TTensor m m p} :
    C ≤ D ↔ bcirc C ≤ bcirc D := by rfl
/-- `C ≤ D` holds iff `D - C` is TPSD. -/
theorem le_iff_sub_isTPSD {m p : ℕ} {C D : TTensor m m p} : C ≤ D ↔ (D - C).IsTPSD := by
  rw [le_iff_bcirc_le, Matrix.le_iff, ← bcirc_sub, TTensor.isTPSD_iff_bcirc]
/-- `0 ≤ C` holds iff `C` is TPSD. -/
theorem nonneg_iff_isTPSD {m p : ℕ} {C : TTensor m m p} : 0 ≤ C ↔ C.IsTPSD := by
  rw [le_iff_sub_isTPSD, sub_zero]

/-- Translation invariance of the Loewner partial order on `TTensor m m p`. -/
instance instIsOrderedAddMonoidTTensor (m p : ℕ) : IsOrderedAddMonoid (TTensor m m p) where
  add_le_add_left C D hCD E := by
    rw [le_iff_bcirc_le] at hCD ⊢
    simpa only [bcirc_add] using add_le_add_left hCD (bcirc E)

/-- Topological closedness of the Loewner partial order on `TTensor m m p`. -/
instance instOrderClosedTopologyTTensor (m p : ℕ) : OrderClosedTopology (TTensor m m p) where
  isClosed_le' :=
    isClosed_le_prod.preimage
      (((continuous_bcirc m m p).comp continuous_fst).prodMk
        ((continuous_bcirc m m p).comp continuous_snd))

/-! ### 4. Definition 1: f-Diagonal Tensors and Standard Form -/

/-- A tensor `S : TTensor m n p` is **f-diagonal** if every frontal slice is diagonal. -/
def TTensor.IsFDiagonal {m n p : ℕ} (S : TTensor m n p) : Prop :=
  ∀ (i : Fin m) (j : Fin n) (k : Fin p), (i : ℕ) ≠ (j : ℕ) → S i j k = 0

/-- Definitional unfolding of `TTensor.IsFDiagonal`. -/
theorem TTensor.isFDiagonal_def {m n p : ℕ} (S : TTensor m n p) :
    S.IsFDiagonal ↔
      ∀ (i : Fin m) (j : Fin n) (k : Fin p), (i : ℕ) ≠ (j : ℕ) → S i j k = 0 := by rfl
@[simp, grind =] theorem TTensor.isFDiagonal_iff {m n p : ℕ} (S : TTensor m n p) :
    S.IsFDiagonal ↔
      ∀ (i : Fin m) (j : Fin n) (k : Fin p), (i : ℕ) ≠ (j : ℕ) → S i j k = 0 := by rfl
/-- Square f-diagonal characterization via `i ≠ j → S i j k = 0`. -/
theorem TTensor.isFDiagonal_square_iff {m p : ℕ} (S : TTensor m m p) :
    S.IsFDiagonal ↔ ∀ (i j : Fin m) (k : Fin p), i ≠ j → S i j k = 0 := by
  simp [TTensor.isFDiagonal_iff, Fin.ext_iff]

/-- The `i`-th diagonal tube `(S i i 0, ..., S i i (p-1))` for `i : Fin (min m n)`. -/
def TTensor.diagTube {m n p : ℕ} (S : TTensor m n p) (i : Fin (min m n)) : Fin p → ℂ :=
  fun k ↦ S ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩
    ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right m n)⟩ k

/-- Definitional unfolding of `TTensor.diagTube`. -/
theorem TTensor.diagTube_def {m n p : ℕ} (S : TTensor m n p) (i : Fin (min m n)) :
    S.diagTube i = fun k ↦ S ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right m n)⟩ k := by rfl
@[simp, grind =] theorem TTensor.diagTube_apply {m n p : ℕ} (S : TTensor m n p)
    (i : Fin (min m n)) (k : Fin p) :
    S.diagTube i k = S ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right m n)⟩ k := by rfl

/-- Fourier-domain real comparison `a ≤_F b` on `Fin p → ℂ`. -/
def fourierLE {p : ℕ} (a b : Fin p → ℂ) : Prop :=
  (∀ k : Fin p, (vecDFT a k).im = 0 ∧ (vecDFT b k).im = 0) ∧
    ∀ k : Fin p, (vecDFT a k).re ≤ (vecDFT b k).re

/-- Definitional unfolding of `fourierLE`. -/
theorem fourierLE_def {p : ℕ} (a b : Fin p → ℂ) :
    fourierLE a b ↔ (∀ k : Fin p, (vecDFT a k).im = 0 ∧ (vecDFT b k).im = 0) ∧
      ∀ k : Fin p, (vecDFT a k).re ≤ (vecDFT b k).re := by rfl
@[simp, grind =] theorem fourierLE_iff {p : ℕ} (a b : Fin p → ℂ) :
    fourierLE a b ↔ (∀ k : Fin p, (vecDFT a k).im = 0 ∧ (vecDFT b k).im = 0) ∧
      ∀ k : Fin p, (vecDFT a k).re ≤ (vecDFT b k).re := by rfl

/-- Strict Fourier-domain real comparison `a <_F b` on `Fin p → ℂ`. -/
def fourierLT {p : ℕ} (a b : Fin p → ℂ) : Prop :=
  (∀ k : Fin p, (vecDFT a k).im = 0 ∧ (vecDFT b k).im = 0) ∧
    ∀ k : Fin p, (vecDFT a k).re < (vecDFT b k).re

/-- Definitional unfolding of `fourierLT`. -/
theorem fourierLT_def {p : ℕ} (a b : Fin p → ℂ) :
    fourierLT a b ↔ (∀ k : Fin p, (vecDFT a k).im = 0 ∧ (vecDFT b k).im = 0) ∧
      ∀ k : Fin p, (vecDFT a k).re < (vecDFT b k).re := by rfl
@[simp, grind =] theorem fourierLT_iff {p : ℕ} (a b : Fin p → ℂ) :
    fourierLT a b ↔ (∀ k : Fin p, (vecDFT a k).im = 0 ∧ (vecDFT b k).im = 0) ∧
      ∀ k : Fin p, (vecDFT a k).re < (vecDFT b k).re := by rfl
/-- Strict Fourier comparison implies non-strict Fourier comparison. -/
theorem fourierLT.fourierLE {p : ℕ} {a b : Fin p → ℂ} (h : fourierLT a b) : fourierLE a b :=
  ⟨fun k ↦ (fourierLT_iff a b |>.mp h).1 k, fun k ↦ ((fourierLT_iff a b |>.mp h).2 k).le⟩

/-- Literal spatial elementwise real comparison on `Fin p → ℂ`. -/
def elementwiseLE {p : ℕ} (a b : Fin p → ℂ) : Prop :=
  (∀ k : Fin p, (a k).im = 0 ∧ (b k).im = 0) ∧ ∀ k : Fin p, (a k).re ≤ (b k).re

/-- Definitional unfolding of `elementwiseLE`. -/
theorem elementwiseLE_def {p : ℕ} (a b : Fin p → ℂ) :
    elementwiseLE a b ↔
      (∀ k : Fin p, (a k).im = 0 ∧ (b k).im = 0) ∧ ∀ k : Fin p, (a k).re ≤ (b k).re := by rfl
@[simp, grind =] theorem elementwiseLE_iff {p : ℕ} (a b : Fin p → ℂ) :
    elementwiseLE a b ↔
      (∀ k : Fin p, (a k).im = 0 ∧ (b k).im = 0) ∧ ∀ k : Fin p, (a k).re ≤ (b k).re := by rfl

/-- Standard form of an f-diagonal tensor in the Fourier domain (`s_1 ≥_F s_2 ≥_F ...`). -/
def TTensor.IsStandardForm {m n p : ℕ} (S : TTensor m n p) : Prop :=
  ∀ i j : Fin (min m n), i ≤ j → fourierLE (S.diagTube j) (S.diagTube i)

/-- Definitional unfolding of `TTensor.IsStandardForm`. -/
theorem TTensor.isStandardForm_def {m n p : ℕ} (S : TTensor m n p) :
    S.IsStandardForm ↔
      ∀ i j : Fin (min m n), i ≤ j → fourierLE (S.diagTube j) (S.diagTube i) := by rfl
@[simp, grind =] theorem TTensor.isStandardForm_iff {m n p : ℕ} (S : TTensor m n p) :
    S.IsStandardForm ↔
      ∀ i j : Fin (min m n), i ≤ j → fourierLE (S.diagTube j) (S.diagTube i) := by rfl

/-- Literal spatial elementwise standard form from Definition 1. -/
def TTensor.IsStandardFormElementwise {m n p : ℕ} (S : TTensor m n p) : Prop :=
  ∀ i j : Fin (min m n), i ≤ j → elementwiseLE (S.diagTube j) (S.diagTube i)

/-- Definitional unfolding of `TTensor.IsStandardFormElementwise`. -/
theorem TTensor.isStandardFormElementwise_def {m n p : ℕ} (S : TTensor m n p) :
    S.IsStandardFormElementwise ↔
      ∀ i j : Fin (min m n), i ≤ j → elementwiseLE (S.diagTube j) (S.diagTube i) := by rfl
@[simp, grind =] theorem TTensor.isStandardFormElementwise_iff {m n p : ℕ} (S : TTensor m n p) :
    S.IsStandardFormElementwise ↔
      ∀ i j : Fin (min m n), i ≤ j → elementwiseLE (S.diagTube j) (S.diagTube i) := by rfl

/-! ### 5. Traces, Lemma 1, Fourier Slices, and Determinants -/

/-- Literal frontal-sum trace `∑_{i=1}^m ∑_{k=1}^p C_{i,i,k}` from Section 2.1. -/
def TTensor.frontalSumTrace {m p : ℕ} (C : TTensor m m p) : ℂ :=
  ∑ i : Fin m, ∑ k : Fin p, C i i k

/-- Definitional unfolding of `TTensor.frontalSumTrace`. -/
theorem TTensor.frontalSumTrace_def {m p : ℕ} (C : TTensor m m p) :
    C.frontalSumTrace = ∑ i : Fin m, ∑ k : Fin p, C i i k := by rfl

/-- Canonical block-circulant trace `trace(bcirc C)` on `TTensor m m p`. -/
def TTensor.trace {m p : ℕ} (C : TTensor m m p) : ℂ := (bcirc C).trace

/-- Definitional unfolding of `TTensor.trace`. -/
theorem TTensor.trace_def {m p : ℕ} (C : TTensor m m p) : C.trace = (bcirc C).trace := by rfl

/-- When `p ≠ 0`, `C.trace` equals `p` times the trace of the `0`-th frontal slice. -/
theorem TTensor.trace_eq_mul_sum_slice_zero {m p : ℕ} [NeZero p] (C : TTensor m m p) :
    C.trace = (p : ℂ) * ∑ i : Fin m, C i i 0 := by
  simp [TTensor.trace_def, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

/-- **Lemma 1 (linearity, canonical trace)**: `trace(c C + d D) = c trace(C) + d trace(D)`. -/
theorem trace_linear {m p : ℕ} (c d : ℂ) (C D : TTensor m m p) :
    (c • C + d • D).trace = c * C.trace + d * D.trace := by simp [TTensor.trace_def]

@[simp] theorem trace_zero (m p : ℕ) : (0 : TTensor m m p).trace = 0 := by simp [TTensor.trace_def]
/-- Additivity of `TTensor.trace`. -/
theorem trace_add {m p : ℕ} (C D : TTensor m m p) : (C + D).trace = C.trace + D.trace := by
  simp [TTensor.trace_def]
/-- Subtraction law for `TTensor.trace`. -/
theorem trace_sub {m p : ℕ} (C D : TTensor m m p) : (C - D).trace = C.trace - D.trace := by
  simp [TTensor.trace_def]
/-- Complex homogeneity of `TTensor.trace`. -/
theorem trace_smul {m p : ℕ} (c : ℂ) (C : TTensor m m p) : (c • C).trace = c * C.trace := by
  simp [TTensor.trace_def]

/-- **Lemma 1 (transpose invariance, canonical trace)**: `trace(Cᵀ) = trace(C)`. -/
@[simp] theorem trace_transpose {m p : ℕ} (C : TTensor m m p) : C.transpose.trace = C.trace := by
  simp [TTensor.trace_def]

@[simp] theorem trace_conjTranspose {m p : ℕ} (C : TTensor m m p) :
    C.conjTranspose.trace = star C.trace := by simp [TTensor.trace_def]

/-- **Lemma 1 (cyclicity, canonical trace)**: `trace(C ⋆ D) = trace(D ⋆ C)`. -/
theorem trace_tprod_comm {m n p : ℕ} (C : TTensor m n p) (D : TTensor n m p) :
    (tprod C D).trace = (tprod D C).trace := by
  rw [TTensor.trace_def, TTensor.trace_def, bcirc_tprod, bcirc_tprod, Matrix.trace_mul_comm]

/-- Ring-multiplication cyclicity `(C * D).trace = (D * C).trace`. -/
theorem trace_mul_comm {m p : ℕ} (C D : TTensor m m p) : (C * D).trace = (D * C).trace :=
  trace_tprod_comm C D

/-- **Lemma 1 (linearity, frontal-sum trace)**: Eq. (11) for `frontalSumTrace`. -/
theorem frontalSumTrace_linear {m p : ℕ} (c d : ℂ) (C D : TTensor m m p) :
    (c • C + d • D).frontalSumTrace = c * C.frontalSumTrace + d * D.frontalSumTrace := by
  simp [TTensor.frontalSumTrace_def, Finset.mul_sum, Finset.sum_add_distrib]

@[simp] theorem frontalSumTrace_zero (m p : ℕ) : (0 : TTensor m m p).frontalSumTrace = 0 := by
  simp [TTensor.frontalSumTrace_def]

/-- **Lemma 1 (transpose invariance, frontal-sum trace)**: Eq. (12) for `frontalSumTrace`. -/
@[simp] theorem frontalSumTrace_transpose {m p : ℕ} (C : TTensor m m p) :
    C.transpose.frontalSumTrace = C.frontalSumTrace := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [TTensor.frontalSumTrace_def]
  · have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    simp only [TTensor.frontalSumTrace_def, TTensor.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦
      Fintype.sum_bijective (fun r : Fin p ↦ -r) neg_involutive.bijective _ _ fun _ ↦ rfl

private theorem frontalSumTrace_tprod_eq {m n p : ℕ} [NeZero p]
    (C : TTensor m n p) (D : TTensor n m p) :
    (tprod C D).frontalSumTrace =
      ∑ i : Fin m, ∑ j : Fin n, ∑ s : Fin p, ∑ r : Fin p, C i j r * D j i s := by
  simp only [TTensor.frontalSumTrace_def, tprod_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    (∑ k : Fin p, ∑ s : Fin p, ∑ j : Fin n, C i j (k - s) * D j i s)
      = ∑ s : Fin p, ∑ j : Fin n, ∑ k : Fin p, C i j (k - s) * D j i s := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
    _ = ∑ j : Fin n, ∑ s : Fin p, ∑ r : Fin p, C i j r * D j i s := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        exact Fintype.sum_bijective (fun k : Fin p ↦ k - s)
          ⟨fun a b h ↦ by simpa using congrArg (· + s) h,
           fun r ↦ ⟨r + s, add_sub_cancel_right r s⟩⟩ _ _ fun _ ↦ rfl

/-- **Lemma 1 (cyclicity, frontal-sum trace)**: Eq. (13) for `frontalSumTrace`. -/
theorem frontalSumTrace_tprod_comm {m n p : ℕ} (C : TTensor m n p) (D : TTensor n m p) :
    (tprod C D).frontalSumTrace = (tprod D C).frontalSumTrace := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [TTensor.frontalSumTrace_def]
  · have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    rw [frontalSumTrace_tprod_eq, frontalSumTrace_tprod_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- The `k`-th Fourier frontal slice `Ĉ^{(k)} : Matrix (Fin m) (Fin n) ℂ` of `C`. -/
noncomputable def fourierSlice {m n p : ℕ} (C : TTensor m n p) (k : Fin p) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ vecDFT (fun r ↦ C i j r) k

/-- Definitional unfolding of `fourierSlice`. -/
theorem fourierSlice_def {m n p : ℕ} (C : TTensor m n p) (k : Fin p) :
    fourierSlice C k = Matrix.of fun i j ↦ vecDFT (fun r ↦ C i j r) k := by rfl
@[simp, grind =] theorem fourierSlice_apply {m n p : ℕ} (C : TTensor m n p) (k : Fin p)
    (i : Fin m) (j : Fin n) : fourierSlice C k i j = vecDFT (fun r ↦ C i j r) k := by rfl

/-- Scalar determinant `det(bcirc C)` of a square T-product tensor. -/
noncomputable def TTensor.det {m p : ℕ} (C : TTensor m m p) : ℂ := (bcirc C).det

/-- Definitional unfolding of `TTensor.det`. -/
theorem TTensor.det_def {m p : ℕ} (C : TTensor m m p) : C.det = (bcirc C).det := by rfl
@[simp] theorem det_idTensor (m p : ℕ) : (idTensor m p).det = 1 := by simp [TTensor.det_def]
/-- Determinant of `1 : TTensor m m p` equals `1`. -/
theorem det_one (m p : ℕ) : (1 : TTensor m m p).det = 1 := det_idTensor m p
/-- Multiplicativity of `TTensor.det` under `tprod` (Eq. (18)). -/
theorem det_tprod {m p : ℕ} (C D : TTensor m m p) : (tprod C D).det = C.det * D.det := by
  simp [TTensor.det_def, Matrix.det_mul]
/-- Multiplicativity of `TTensor.det` under `*`. -/
theorem det_mul {m p : ℕ} (C D : TTensor m m p) : (C * D).det = C.det * D.det := det_tprod C D

/-- Tubal determinant `tubalDet C : Fin p → ℂ` whose DFT at mode `k` is `(fourierSlice C k).det`. -/
noncomputable def TTensor.tubalDet {m p : ℕ} (C : TTensor m m p) : Fin p → ℂ :=
  vecIDFT fun k ↦ (fourierSlice C k).det

/-- Definitional unfolding of `TTensor.tubalDet`. -/
theorem TTensor.tubalDet_def {m p : ℕ} (C : TTensor m m p) :
    C.tubalDet = vecIDFT fun k ↦ (fourierSlice C k).det := by rfl
@[simp, grind =] theorem vecDFT_tubalDet {m p : ℕ} [NeZero p] (C : TTensor m m p) (k : Fin p) :
    vecDFT C.tubalDet k = (fourierSlice C k).det := by
  rw [TTensor.tubalDet_def, vecDFT_vecIDFT]

end Papers.arxiv_2107_06285
