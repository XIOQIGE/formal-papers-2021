module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Discrete nonlinear Fourier
   transforms and their inverses", arXiv:2112.08257, https://arxiv.org/abs/2112.08257, DOI:
   https://doi.org/10.1088/1361-6420/ac73ae. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import TauCeti.Algebra.Quaternion.ComplexMatrix

/-!
# Quaternionic $2 \times 2$ Blocks, $\mathrm{SU}(2)$, and $\mathfrak{su}(2)$ Exponentials

Algebraic and Lie-theoretic matrix foundations for the AKNS-ZS nonlinear Fourier transform and its
discretizations $\mathcal{F}^E$, $\mathcal{F}^D$, and $\mathcal{F}^D_d$ studied in Pavle Saksida,
*Discrete nonlinear Fourier transforms and their inverses*, `arXiv:2112.08257`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Quaternionic $\mathrm{SU}(2)$ blocks**: `qsuMatrix`, `qsuSubalgebra`,
  `isClosed_qsuSubalgebra`, `qsuMatrix_mem_specialUnitaryGroup_iff`,
  `mem_qsuSubalgebra_of_mem_specialUnitaryGroup`, `eq_qsuMatrix_of_mem_specialUnitaryGroup`,
  `norm_sq_add_norm_sq_eq_one_of_mem_specialUnitaryGroup`.
- **Phase, off-diagonal, conjugation, rotation, and $\mathfrak{su}(2)$ exponential**:
  `phaseMatrix`, `offDiagMatrix`, `offDiagMatrix_mul_phaseMatrix`, `adPhase`,
  `adPhase_offDiagMatrix`, `rotMatrix`, `rotMatrix_polar`, `adPhase_neg_rotMatrix`,
  `aknsLax`, `exp_qsuMatrix_imag`, `exp_smul_aknsLax_zero`, `exp_aknsLax_spike`,
  `exp_aknsLax_zero_freq`.

## Source correspondence

- Section 2, $L\mathrm{SU}(2)$ matrix form and AKNS Lax matrix (`main.tex` lines 244--268).
- Section 3, phase/off-diagonal commutation (, lines 347--358)
  and $\mathfrak{su}(2)$ matrix exponential closed forms (,
  lines 420--465).

## Formalization Notes

None.
-/

public section

open Function Set
open scoped Matrix Matrix.Norms.L2Operator Quaternion Real

namespace Papers.arxiv_2112_08257

/-! ### 1. Quaternionic `2 × 2` Matrix Blocks and `SU(2)` -/

section QsuMatrix

/-- The quaternionic `2 × 2` complex matrix `[[a, b], [-star b, star a]]` associated with a pair of
complex entries `(a, b)`. When `‖a‖ ^ 2 + ‖b‖ ^ 2 = 1`, these matrices form `SU(2)`. -/
def qsuMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => -star b
    | 1, 1 => star a

/-- Definitional unfolding of `qsuMatrix`. -/
theorem qsuMatrix_def (a b : ℂ) :
    qsuMatrix a b = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => -star b
      | 1, 1 => star a := by rfl

@[simp, grind =] theorem qsuMatrix_zero_zero (a b : ℂ) : qsuMatrix a b 0 0 = a := by rfl
@[simp, grind =] theorem qsuMatrix_zero_one (a b : ℂ) : qsuMatrix a b 0 1 = b := by rfl
@[simp, grind =] theorem qsuMatrix_one_zero (a b : ℂ) : qsuMatrix a b 1 0 = -star b := by rfl
@[simp, grind =] theorem qsuMatrix_one_one (a b : ℂ) : qsuMatrix a b 1 1 = star a := by rfl

@[simp] theorem qsuMatrix_one_zero_eq : qsuMatrix 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem qsuMatrix_zero_zero_eq : qsuMatrix 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `qsuMatrix` is jointly injective in its two complex entries. -/
theorem qsuMatrix_injective : Injective2 qsuMatrix := fun _ _ _ _ h ↦
  ⟨by simpa using congrArg (fun M ↦ M 0 0) h, by simpa using congrArg (fun M ↦ M 0 1) h⟩

@[simp, grind =] theorem qsuMatrix_eq_iff {a₁ b₁ a₂ b₂ : ℂ} :
    qsuMatrix a₁ b₁ = qsuMatrix a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ qsuMatrix_injective h, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩

theorem qsuMatrix_add (a₁ b₁ a₂ b₂ : ℂ) :
    qsuMatrix a₁ b₁ + qsuMatrix a₂ b₂ = qsuMatrix (a₁ + a₂) (b₁ + b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
theorem qsuMatrix_neg (a b : ℂ) : -qsuMatrix a b = qsuMatrix (-a) (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem qsuMatrix_sub (a₁ b₁ a₂ b₂ : ℂ) :
    qsuMatrix a₁ b₁ - qsuMatrix a₂ b₂ = qsuMatrix (a₁ - a₂) (b₁ - b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_comm]
theorem qsuMatrix_real_smul (r : ℝ) (a b : ℂ) :
    r • qsuMatrix a b = qsuMatrix (r • a) (r • b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]
theorem qsuMatrix_mul (a₁ b₁ a₂ b₂ : ℂ) :
    qsuMatrix a₁ b₁ * qsuMatrix a₂ b₂ =
      qsuMatrix (a₁ * a₂ - b₁ * star b₂) (a₁ * b₂ + b₁ * star a₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
@[simp] theorem conjTranspose_qsuMatrix (a b : ℂ) : (qsuMatrix a b)ᴴ = qsuMatrix (star a) (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_eq_norm_sq]

/-- The determinant of `qsuMatrix a b` equals the nonnegative real `‖a‖ ^ 2 + ‖b‖ ^ 2`. -/
@[simp]
theorem det_qsuMatrix (a b : ℂ) : (qsuMatrix a b).det = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [qsuMatrix_zero_zero, qsuMatrix_one_one, qsuMatrix_zero_one, qsuMatrix_one_zero,
    mul_neg, sub_neg_eq_add, mul_star_self_eq_norm_sq, Complex.ofReal_add]

theorem conjTranspose_mul_qsuMatrix (a b : ℂ) :
    (qsuMatrix a b)ᴴ * qsuMatrix a b = (‖a‖ ^ 2 + ‖b‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [conjTranspose_qsuMatrix, qsuMatrix_mul]
  have h1 : star a * a - -b * star b = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [neg_mul, sub_neg_eq_add, star_mul_self_eq_norm_sq, mul_star_self_eq_norm_sq,
      Complex.ofReal_add]
  have h2 : star a * b + -b * star a = 0 := by ring
  rw [h1, h2, ← qsuMatrix_one_zero_eq, qsuMatrix_real_smul]
  simp [Complex.real_smul]

theorem mul_conjTranspose_qsuMatrix (a b : ℂ) :
    qsuMatrix a b * (qsuMatrix a b)ᴴ = (‖a‖ ^ 2 + ‖b‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [conjTranspose_qsuMatrix, qsuMatrix_mul]
  have h1 : a * star a - b * star (-b) = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [star_neg, mul_neg, sub_neg_eq_add, mul_star_self_eq_norm_sq, Complex.ofReal_add]
  have h2 : a * -b + b * star (star a) = 0 := by rw [star_star]; ring
  rw [h1, h2, ← qsuMatrix_one_zero_eq, qsuMatrix_real_smul]
  simp [Complex.real_smul]

private lemma norm_sq_add_norm_sq_pos_iff {a b : ℂ} :
    0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 ↔ a ≠ 0 ∨ b ≠ 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩; simp at h
  · rintro (ha | hb)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr ha)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hb))

/-- `qsuMatrix a b` is invertible in `M₂(ℂ)` if and only if `(a, b) ≠ (0, 0)`. -/
theorem isUnit_qsuMatrix_iff (a b : ℂ) : IsUnit (qsuMatrix a b) ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_qsuMatrix, ne_eq,
    Complex.ofReal_eq_zero, ← norm_sq_add_norm_sq_pos_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (by positivity) (Ne.symm h), ne_of_gt⟩

/-- Explicit inverse formula `(qsuMatrix a b)⁻¹ = (‖a‖ ^ 2 + ‖b‖ ^ 2)⁻¹ • (qsuMatrix a b)ᴴ`
for nonzero `(a, b)`. -/
theorem inv_qsuMatrix {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    (qsuMatrix a b)⁻¹ = (‖a‖ ^ 2 + ‖b‖ ^ 2)⁻¹ • (qsuMatrix a b)ᴴ := by
  have hpos : (‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) ≠ 0 := (norm_sq_add_norm_sq_pos_iff.mpr h).ne'
  refine Matrix.inv_eq_left_inv ?_
  rw [smul_mul_assoc, conjTranspose_mul_qsuMatrix, smul_smul, inv_mul_cancel₀ hpos, one_smul]

/-- The four-dimensional real subalgebra `{M ∈ M₂(ℂ) | M₁₁ = star M₀₀ ∧ M₁₀ = -star M₀₁}` of
quaternionic `2 × 2` complex matrices. -/
def qsuSubalgebra : Subalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1)}
  mul_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two] at hM hN ⊢
    rw [hM.1, hM.2, hN.1, hN.2]
    exact ⟨by simp [add_comm], by simp [add_comm]⟩
  one_mem' := by simp
  add_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq, Matrix.add_apply] at hM hN ⊢
    rw [hM.1, hM.2, hN.1, hN.2]
    exact ⟨by simp, by simp [add_comm]⟩
  zero_mem' := by simp
  algebraMap_mem' r := by simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]

@[simp, grind =]
theorem mem_qsuSubalgebra_iff {M : Matrix (Fin 2) (Fin 2) ℂ} :
    M ∈ qsuSubalgebra ↔ M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1) := Iff.rfl

/-- Every matrix `qsuMatrix a b` belongs to `qsuSubalgebra`. -/
theorem qsuMatrix_mem_qsuSubalgebra (a b : ℂ) : qsuMatrix a b ∈ qsuSubalgebra := by simp

/-- Every matrix in `qsuSubalgebra` is determined by its top row `(M 0 0, M 0 1)`. -/
theorem eq_qsuMatrix_of_mem_qsuSubalgebra {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ qsuSubalgebra) : M = qsuMatrix (M 0 0) (M 0 1) := by
  rcases mem_qsuSubalgebra_iff.mp hM with ⟨h11, h10⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h11, h10]

theorem mem_qsuSubalgebra_iff_exists {M : Matrix (Fin 2) (Fin 2) ℂ} :
    M ∈ qsuSubalgebra ↔ ∃ a b : ℂ, M = qsuMatrix a b :=
  ⟨fun hM ↦ ⟨M 0 0, M 0 1, eq_qsuMatrix_of_mem_qsuSubalgebra hM⟩,
    fun ⟨a, b, h⟩ ↦ h ▸ qsuMatrix_mem_qsuSubalgebra a b⟩

/-- `qsuSubalgebra` is a topologically closed real subalgebra of `M₂(ℂ)`. -/
theorem isClosed_qsuSubalgebra : IsClosed (qsuSubalgebra : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  change IsClosed {M : Matrix (Fin 2) (Fin 2) ℂ | M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1)}
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

/-- `qsuMatrix a b` belongs to `SU(2)` if and only if `‖a‖ ^ 2 + ‖b‖ ^ 2 = 1`. -/
@[simp]
theorem qsuMatrix_mem_specialUnitaryGroup_iff (a b : ℂ) :
    qsuMatrix a b ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, det_qsuMatrix]
  refine ⟨fun ⟨_, hdet⟩ ↦ Complex.ofReal_inj.mp (by simpa using hdet), fun h1 ↦ ⟨?_, by simp [h1]⟩⟩
  rw [Matrix.star_eq_conjTranspose, mul_conjTranspose_qsuMatrix, h1, one_smul]

/-- Every matrix in `SU(2)` lies in `qsuSubalgebra`. -/
theorem mem_qsuSubalgebra_of_mem_specialUnitaryGroup {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : M ∈ qsuSubalgebra := by
  obtain ⟨q, _, rfl⟩ := Quaternion.exists_eq_toComplexMatrix_of_mem_specialUnitaryGroup hM
  exact mem_qsuSubalgebra_iff.mpr (Quaternion.mem_range_toComplexMatrix_iff.mp ⟨q, rfl⟩)

/-- Every matrix `M ∈ SU(2)` has the explicit block form `qsuMatrix (M 0 0) (M 0 1)`. -/
theorem eq_qsuMatrix_of_mem_specialUnitaryGroup {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : M = qsuMatrix (M 0 0) (M 0 1) :=
  eq_qsuMatrix_of_mem_qsuSubalgebra (mem_qsuSubalgebra_of_mem_specialUnitaryGroup hM)

/-- The top-row entries of any `M ∈ SU(2)` satisfy `‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 = 1`. -/
theorem norm_sq_add_norm_sq_eq_one_of_mem_specialUnitaryGroup {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 = 1 := by
  rw [← qsuMatrix_mem_specialUnitaryGroup_iff, ← eq_qsuMatrix_of_mem_specialUnitaryGroup hM]
  exact hM

end QsuMatrix

/-! ### 2. Phase, Off-Diagonal, Conjugation, Rotation, and `𝔰𝔲(2)` Matrix Exponential -/

section MatrixBlocks

/-- The diagonal spectral phase matrix `E(x, z) = diag(e^{π i x z}, e^{-π i x z})`. -/
noncomputable def phaseMatrix (x z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  qsuMatrix (Complex.exp (Real.pi * Complex.I * x * z)) 0

theorem phaseMatrix_def (x z : ℝ) :
    phaseMatrix x z = qsuMatrix (Complex.exp (Real.pi * Complex.I * x * z)) 0 := by rfl

@[simp, grind =] theorem phaseMatrix_zero_zero (x z : ℝ) :
    phaseMatrix x z 0 0 = Complex.exp (Real.pi * Complex.I * x * z) := by rfl
@[simp, grind =] theorem phaseMatrix_zero_one (x z : ℝ) : phaseMatrix x z 0 1 = 0 := by rfl
@[simp, grind =] theorem phaseMatrix_one_zero (x z : ℝ) : phaseMatrix x z 1 0 = 0 := by
  simp [phaseMatrix]
@[simp, grind =] theorem phaseMatrix_one_one (x z : ℝ) :
    phaseMatrix x z 1 1 = Complex.exp (-Real.pi * Complex.I * x * z) := by
  simp only [phaseMatrix, qsuMatrix_one_one, RCLike.star_def, ← Complex.exp_conj]
  congr 1; simp [mul_comm, mul_left_comm]
@[simp] theorem phaseMatrix_zero_left (z : ℝ) : phaseMatrix 0 z = 1 := by simp [phaseMatrix]
@[simp] theorem phaseMatrix_zero_right (x : ℝ) : phaseMatrix x 0 = 1 := by simp [phaseMatrix]

@[simp] theorem phaseMatrix_mul_phaseMatrix (x y z : ℝ) :
    phaseMatrix x z * phaseMatrix y z = phaseMatrix (x + y) z := by
  rw [phaseMatrix_def, phaseMatrix_def, phaseMatrix_def, qsuMatrix_mul]
  congr 1
  · simp only [star_zero, mul_zero, sub_zero, ← Complex.exp_add]; congr 1; push_cast; ring
  · simp

theorem phaseMatrix_add_left (x y z : ℝ) :
    phaseMatrix (x + y) z = phaseMatrix x z * phaseMatrix y z :=
  (phaseMatrix_mul_phaseMatrix x y z).symm
theorem phaseMatrix_add_right (x z w : ℝ) :
    phaseMatrix x (z + w) = phaseMatrix x z * phaseMatrix x w := by
  rw [phaseMatrix_def, phaseMatrix_def, phaseMatrix_def, qsuMatrix_mul]
  congr 1
  · simp only [star_zero, mul_zero, sub_zero, ← Complex.exp_add]; congr 1; push_cast; ring
  · simp
@[simp] theorem conjTranspose_phaseMatrix (x z : ℝ) : (phaseMatrix x z)ᴴ = phaseMatrix (-x) z := by
  simp only [phaseMatrix, conjTranspose_qsuMatrix, neg_zero, RCLike.star_def, ← Complex.exp_conj]
  congr 2; push_cast; simp [mul_comm, mul_left_comm]
@[simp] theorem phaseMatrix_mem_specialUnitaryGroup (x z : ℝ) :
    phaseMatrix x z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [phaseMatrix, qsuMatrix_mem_specialUnitaryGroup_iff]
  have hnorm : ‖Complex.exp (Real.pi * Complex.I * x * z)‖ = 1 := by
    rw [show Real.pi * Complex.I * x * z = ((Real.pi * x * z : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (Real.pi * x * z)
  simp [hnorm]
@[simp] theorem inv_phaseMatrix (x z : ℝ) : (phaseMatrix x z)⁻¹ = phaseMatrix (-x) z := by
  refine Matrix.inv_eq_left_inv ?_
  rw [phaseMatrix_mul_phaseMatrix, neg_add_cancel, phaseMatrix_zero_left]
theorem phaseMatrix_neg_left (x z : ℝ) : phaseMatrix (-x) z = (phaseMatrix x z)⁻¹ :=
  (inv_phaseMatrix x z).symm
theorem phaseMatrix_sub_left (x y z : ℝ) :
    phaseMatrix (x - y) z = phaseMatrix x z * phaseMatrix (-y) z := by
  rw [sub_eq_add_neg, phaseMatrix_add_left]

/-- At integer frequencies `n : ℤ`, `phaseMatrix 1 n = (-1) ^ n • 1`. -/
theorem phaseMatrix_one_int (n : ℤ) :
    phaseMatrix 1 (n : ℝ) = (-1 : ℂ) ^ n • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hexp : Complex.exp (Real.pi * Complex.I * ((1 : ℝ) : ℂ) * ((n : ℝ) : ℂ)) =
      (-1 : ℂ) ^ n := by
    rw [show Real.pi * Complex.I * ((1 : ℝ) : ℂ) * ((n : ℝ) : ℂ) =
      (n : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hstar : star ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
    rw [RCLike.star_def, map_zpow₀, map_neg, map_one]
  rw [phaseMatrix_def, hexp]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hstar]

/-- At integer frequencies `n : ℤ`, `phaseMatrix (-1) n = (-1) ^ n • 1`. -/
theorem phaseMatrix_neg_one_int (n : ℤ) :
    phaseMatrix (-1) (n : ℝ) = (-1 : ℂ) ^ n • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hexp : phaseMatrix (-1) (n : ℝ) = phaseMatrix 1 ((-n : ℤ) : ℝ) := by
    simp only [phaseMatrix, Int.cast_neg]; congr 2; push_cast; ring
  rw [hexp, phaseMatrix_one_int (-n), zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- The skew-Hermitian off-diagonal matrix `[[0, u], [-star u, 0]]`. -/
def offDiagMatrix (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := qsuMatrix 0 u

theorem offDiagMatrix_def (u : ℂ) : offDiagMatrix u = qsuMatrix 0 u := by rfl

@[simp, grind =] theorem offDiagMatrix_zero_zero (u : ℂ) : offDiagMatrix u 0 0 = 0 := by rfl
@[simp, grind =] theorem offDiagMatrix_zero_one (u : ℂ) : offDiagMatrix u 0 1 = u := by rfl
@[simp, grind =] theorem offDiagMatrix_one_zero (u : ℂ) : offDiagMatrix u 1 0 = -star u := by rfl
@[simp, grind =] theorem offDiagMatrix_one_one (u : ℂ) : offDiagMatrix u 1 1 = 0 := by
  simp [offDiagMatrix]

@[simp, grind =] theorem offDiagMatrix_eq_iff {u v : ℂ} :
    offDiagMatrix u = offDiagMatrix v ↔ u = v := by simp [offDiagMatrix]
@[simp] theorem offDiagMatrix_zero : offDiagMatrix 0 = 0 := by simp [offDiagMatrix]
theorem offDiagMatrix_add (u v : ℂ) :
    offDiagMatrix (u + v) = offDiagMatrix u + offDiagMatrix v := by
  simp [offDiagMatrix, qsuMatrix_add]
theorem offDiagMatrix_neg (u : ℂ) : offDiagMatrix (-u) = -offDiagMatrix u := by
  simp [offDiagMatrix, qsuMatrix_neg]
theorem offDiagMatrix_real_smul (r : ℝ) (u : ℂ) :
    offDiagMatrix (r • u) = r • offDiagMatrix u := by simp [offDiagMatrix, qsuMatrix_real_smul]
theorem offDiagMatrix_mul_offDiagMatrix (u v : ℂ) :
    offDiagMatrix u * offDiagMatrix v = qsuMatrix (-u * star v) 0 := by
  simp [offDiagMatrix, qsuMatrix_mul]

theorem offDiagMatrix_sq (u : ℂ) :
    offDiagMatrix u ^ 2 = -(‖u‖ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [sq, offDiagMatrix_mul_offDiagMatrix, neg_mul, mul_star_self_eq_norm_sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]

/-- Phase-inversion commutation `offDiagMatrix u * E(x, z) = E(-x, z) * offDiagMatrix u`. -/
theorem offDiagMatrix_mul_phaseMatrix (u : ℂ) (x z : ℝ) :
    offDiagMatrix u * phaseMatrix x z = phaseMatrix (-x) z * offDiagMatrix u := by
  rw [offDiagMatrix_def, phaseMatrix_def, phaseMatrix_def, qsuMatrix_mul, qsuMatrix_mul]
  congr 1
  · simp
  · simp only [zero_mul, zero_add, add_zero, RCLike.star_def, ← Complex.exp_conj]
    rw [mul_comm u]; congr 2; push_cast; simp [mul_comm, mul_left_comm]

/-- Left multiplication of `offDiagMatrix u` by `E(x, z)` shifts `u` by `e^{2 π i x z}`. -/
theorem phaseMatrix_mul_offDiagMatrix (x z : ℝ) (u : ℂ) :
    phaseMatrix x z * offDiagMatrix u =
      offDiagMatrix (Complex.exp (2 * Real.pi * Complex.I * x * z) * u) * phaseMatrix x z := by
  rw [phaseMatrix_def, offDiagMatrix_def, offDiagMatrix_def, qsuMatrix_mul, qsuMatrix_mul]
  congr 1
  · simp
  · simp only [star_zero, mul_zero, add_zero, zero_add, RCLike.star_def, ← Complex.exp_conj]
    rw [mul_right_comm _ u, ← Complex.exp_add]; congr 2; simp; ring

theorem phaseMatrix_mul_offDiagMatrix_eq_mul_neg (x z : ℝ) (u : ℂ) :
    phaseMatrix x z * offDiagMatrix u = offDiagMatrix u * phaseMatrix (-x) z := by
  simpa using (offDiagMatrix_mul_phaseMatrix u (-x) z).symm

/-- Adjoint conjugation `Ad_{E(x, z)} M = E(x, z) M E(-x, z)` by the spectral phase matrix. -/
noncomputable def adPhase (x z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseMatrix x z * M * phaseMatrix (-x) z

theorem adPhase_def (x z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    adPhase x z M = phaseMatrix x z * M * phaseMatrix (-x) z := by rfl

@[simp] theorem adPhase_zero_left (z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : adPhase 0 z M = M := by
  simp [adPhase]

@[simp] theorem adPhase_zero_right (x : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : adPhase x 0 M = M := by
  simp [adPhase]

@[simp] theorem adPhase_one (x z : ℝ) : adPhase x z 1 = 1 := by simp [adPhase]
@[simp] theorem adPhase_zero (x z : ℝ) : adPhase x z 0 = 0 := by simp [adPhase]
theorem adPhase_add_left (x y z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    adPhase (x + y) z M = adPhase x z (adPhase y z M) := by
  simp only [adPhase, neg_add_rev, phaseMatrix_add_left, mul_assoc]
theorem adPhase_add (x z : ℝ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    adPhase x z (M + N) = adPhase x z M + adPhase x z N := by simp [adPhase, mul_add, add_mul]
theorem adPhase_mul (x z : ℝ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    adPhase x z (M * N) = adPhase x z M * adPhase x z N := by
  simp only [adPhase, mul_assoc]; congr 2
  rw [← mul_assoc (phaseMatrix (-x) z), phaseMatrix_mul_phaseMatrix, neg_add_cancel,
    phaseMatrix_zero_left, one_mul]
theorem adPhase_list_prod (x z : ℝ) (L : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    adPhase x z L.prod = (L.map (adPhase x z)).prod := by
  induction L with
  | nil => simp
  | cons M L ih => rw [List.prod_cons, adPhase_mul, ih, List.map_cons, List.prod_cons]
theorem adPhase_inv (x z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    adPhase x z M⁻¹ = (adPhase x z M)⁻¹ := by
  simp only [adPhase, Matrix.mul_inv_rev, inv_phaseMatrix, neg_neg, mul_assoc]

theorem adPhase_qsuMatrix (x z : ℝ) (a b : ℂ) :
    adPhase x z (qsuMatrix a b) =
      qsuMatrix a (Complex.exp (2 * Real.pi * Complex.I * x * z) * b) := by
  rw [adPhase_def, phaseMatrix_def, phaseMatrix_def, qsuMatrix_mul, qsuMatrix_mul]
  congr 1
  · simp only [star_zero, mul_zero, sub_zero, zero_mul]
    rw [mul_right_comm _ a, ← Complex.exp_add]
    have h0 : Real.pi * Complex.I * x * z + Real.pi * Complex.I * (-x : ℝ) * z = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  · simp only [mul_zero, add_zero, zero_mul, zero_add, RCLike.star_def, ← Complex.exp_conj]
    rw [mul_right_comm _ b, ← Complex.exp_add]
    congr 2; push_cast; simp; ring

/-- Adjoint phase action on an off-diagonal block multiplies the entry by `e^{2 π i x z}`. -/
theorem adPhase_offDiagMatrix (x z : ℝ) (u : ℂ) :
    adPhase x z (offDiagMatrix u) =
      offDiagMatrix (Complex.exp (2 * Real.pi * Complex.I * x * z) * u) :=
  adPhase_qsuMatrix x z 0 u

theorem adPhase_offDiagMatrix_eq_phaseMatrix_mul (x z : ℝ) (u : ℂ) :
    adPhase x z (offDiagMatrix u) = phaseMatrix (2 * x) z * offDiagMatrix u := by
  rw [adPhase, mul_assoc, offDiagMatrix_mul_phaseMatrix, neg_neg, ← mul_assoc,
    phaseMatrix_mul_phaseMatrix, two_mul]

theorem adPhase_mem_specialUnitaryGroup (x z : ℝ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    adPhase x z M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (phaseMatrix_mem_specialUnitaryGroup x z) hM)
    (phaseMatrix_mem_specialUnitaryGroup (-x) z)

private lemma mul_sinc_self (r : ℝ) : r * Real.sinc r = Real.sin r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [Real.sinc_of_ne_zero hr, mul_div_cancel₀ _ hr]

private lemma sinc_abs (r : ℝ) : Real.sinc |r| = Real.sinc r := by
  rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

/-- The `SU(2)` spike rotation matrix `R(u) = qsuMatrix (cos ‖u‖) (u * sinc ‖u‖)`. -/
noncomputable def rotMatrix (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  qsuMatrix (Real.cos ‖u‖) (u * Real.sinc ‖u‖)

theorem rotMatrix_def (u : ℂ) : rotMatrix u = qsuMatrix (Real.cos ‖u‖) (u * Real.sinc ‖u‖) := by
  rfl
@[simp, grind =] theorem rotMatrix_zero_zero (u : ℂ) : rotMatrix u 0 0 = Real.cos ‖u‖ := by rfl
@[simp, grind =] theorem rotMatrix_zero_one (u : ℂ) : rotMatrix u 0 1 = u * Real.sinc ‖u‖ := by rfl
@[simp, grind =] theorem rotMatrix_one_zero (u : ℂ) :
    rotMatrix u 1 0 = -star u * Real.sinc ‖u‖ := by
  simp [rotMatrix, RCLike.star_def, Complex.conj_ofReal, neg_mul]
@[simp, grind =] theorem rotMatrix_one_one (u : ℂ) : rotMatrix u 1 1 = Real.cos ‖u‖ := by
  simp [rotMatrix, -Complex.ofReal_cos, RCLike.star_def, Complex.conj_ofReal]
@[simp] theorem rotMatrix_zero : rotMatrix 0 = 1 := by simp [rotMatrix]

/-- Polar-coordinate representation `R(r e^{i φ}) = qsuMatrix (cos r) (e^{i φ} sin r)` for
`0 ≤ r`. -/
theorem rotMatrix_polar {r φ : ℝ} (hr : 0 ≤ r) :
    rotMatrix ((r : ℂ) * Complex.exp (Complex.I * φ)) =
      qsuMatrix (Real.cos r) (Complex.exp (Complex.I * φ) * Real.sin r) := by
  have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * φ)‖ = r := by
    rw [norm_mul, Complex.norm_of_nonneg hr, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  rw [rotMatrix, hnorm]; congr 1
  calc (r : ℂ) * Complex.exp (Complex.I * φ) * (Real.sinc r : ℂ)
    _ = Complex.exp (Complex.I * φ) * (((r * Real.sinc r : ℝ) : ℂ)) := by push_cast; ring
    _ = Complex.exp (Complex.I * φ) * Real.sin r := by rw [mul_sinc_self]

/-- Real specialization `R(v) = qsuMatrix (cos v) (sin v)` for all `v : ℝ` (regardless of sign). -/
theorem rotMatrix_ofReal (v : ℝ) : rotMatrix (v : ℂ) = qsuMatrix (Real.cos v) (Real.sin v) := by
  rw [rotMatrix, Complex.norm_real, Real.norm_eq_abs, Real.cos_abs, sinc_abs]
  congr 1; exact_mod_cast mul_sinc_self v

theorem rotMatrix_eq_cos_add_offDiag (u : ℂ) :
    rotMatrix u = (Real.cos ‖u‖ : ℂ) • 1 + offDiagMatrix (u * Real.sinc ‖u‖) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMatrix, offDiagMatrix, -Complex.ofReal_cos, RCLike.star_def, Complex.conj_ofReal]

/-- Decomposition `Ad_{E(-x, z)} R(u) = cos ‖u‖ • 1 + E(-2 x, z) * offDiagMatrix (u * sinc ‖u‖)`. -/
theorem adPhase_neg_rotMatrix (x z : ℝ) (u : ℂ) :
    adPhase (-x) z (rotMatrix u) =
      (Real.cos ‖u‖ : ℂ) • 1 + phaseMatrix (-2 * x) z * offDiagMatrix (u * Real.sinc ‖u‖) := by
  rw [rotMatrix_eq_cos_add_offDiag, adPhase_add, adPhase_offDiagMatrix_eq_phaseMatrix_mul]
  have hscalar : adPhase (-x) z ((Real.cos ‖u‖ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (Real.cos ‖u‖ : ℂ) • 1 := by rw [adPhase, mul_smul_comm, smul_mul_assoc]; simp
  rw [hscalar, show (2 : ℝ) * -x = -2 * x by ring]

@[simp] theorem rotMatrix_mem_specialUnitaryGroup (u : ℂ) :
    rotMatrix u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [rotMatrix, qsuMatrix_mem_specialUnitaryGroup_iff, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_pow, sq_abs, ← mul_pow,
    mul_sinc_self]
  exact Real.cos_sq_add_sin_sq ‖u‖
@[simp] theorem conjTranspose_rotMatrix (u : ℂ) : (rotMatrix u)ᴴ = rotMatrix (-u) := by
  rw [rotMatrix_def, rotMatrix_def, conjTranspose_qsuMatrix]
  simp [-Complex.ofReal_cos, RCLike.star_def, Complex.conj_ofReal]
@[simp] theorem rotMatrix_neg_mul (u : ℂ) : rotMatrix (-u) * rotMatrix u = 1 := by
  rw [← conjTranspose_rotMatrix, ← Matrix.star_eq_conjTranspose]
  exact ((Matrix.mem_specialUnitaryGroup_iff.mp (rotMatrix_mem_specialUnitaryGroup u)).1).1
@[simp] theorem mul_rotMatrix_neg (u : ℂ) : rotMatrix u * rotMatrix (-u) = 1 := by
  simpa using rotMatrix_neg_mul (-u)
@[simp] theorem inv_rotMatrix (u : ℂ) : (rotMatrix u)⁻¹ = rotMatrix (-u) :=
  Matrix.inv_eq_left_inv (rotMatrix_neg_mul u)
theorem rotMatrix_inv_mul (u : ℂ) : (rotMatrix u)⁻¹ * rotMatrix u = 1 := by simp
theorem mul_rotMatrix_inv (u : ℂ) : rotMatrix u * (rotMatrix u)⁻¹ = 1 := by simp

/-- The AKNS-ZS Lax matrix `L(u, z) = [[π i z, u], [-star u, -π i z]]`. -/
noncomputable def aknsLax (u : ℂ) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  qsuMatrix (Real.pi * Complex.I * z) u

theorem aknsLax_def (u : ℂ) (z : ℝ) : aknsLax u z = qsuMatrix (Real.pi * Complex.I * z) u := by rfl
@[simp, grind =] theorem aknsLax_zero_zero (u : ℂ) (z : ℝ) :
    aknsLax u z 0 0 = Real.pi * Complex.I * z := by rfl
@[simp, grind =] theorem aknsLax_zero_one (u : ℂ) (z : ℝ) : aknsLax u z 0 1 = u := by rfl
@[simp, grind =] theorem aknsLax_one_zero (u : ℂ) (z : ℝ) : aknsLax u z 1 0 = -star u := by rfl
@[simp, grind =] theorem aknsLax_one_one (u : ℂ) (z : ℝ) :
    aknsLax u z 1 1 = -Real.pi * Complex.I * z := by simp [aknsLax, mul_comm, mul_left_comm]
theorem aknsLax_eq_add_offDiag (u : ℂ) (z : ℝ) : aknsLax u z = aknsLax 0 z + offDiagMatrix u := by
  simp [aknsLax, offDiagMatrix, qsuMatrix_add]
@[simp] theorem conjTranspose_aknsLax (u : ℂ) (z : ℝ) : (aknsLax u z)ᴴ = -aknsLax u z := by
  simp [aknsLax, qsuMatrix_neg, mul_comm, mul_left_comm]
/-- Every AKNS Lax matrix `aknsLax u z` belongs to `qsuSubalgebra`. -/
theorem aknsLax_mem_qsuSubalgebra (u : ℂ) (z : ℝ) : aknsLax u z ∈ qsuSubalgebra :=
  qsuMatrix_mem_qsuSubalgebra _ _

/-- **Closed-form matrix exponential on `𝔰𝔲(2)`.** For every `α : ℝ` and `u : ℂ`,
`exp [[i α, u], [-star u, -i α]] = qsuMatrix (cos A + i α sinc A) (u sinc A)` with
`A = √(‖u‖ ^ 2 + α ^ 2)`. -/
theorem exp_qsuMatrix_imag (α : ℝ) (u : ℂ) :
    NormedSpace.exp (qsuMatrix (Complex.I * α) u) =
      qsuMatrix
        ((Real.cos (Real.sqrt (‖u‖ ^ 2 + α ^ 2)) : ℂ) +
          Complex.I * α * Real.sinc (Real.sqrt (‖u‖ ^ 2 + α ^ 2)))
        (u * Real.sinc (Real.sqrt (‖u‖ ^ 2 + α ^ 2))) := by
  let q : ℍ[ℝ] := ⟨0, α, u.re, u.im⟩
  have hcont : Continuous Quaternion.toComplexMatrix :=
    Quaternion.toComplexMatrix.toLinearMap.continuous_of_finiteDimensional
  have hqM : Quaternion.toComplexMatrix q = qsuMatrix (Complex.I * α) u := by
    ext i j; rw [Quaternion.toComplexMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [q, Complex.ext_iff]
  have hnorm : ‖q‖ = Real.sqrt (‖u‖ ^ 2 + α ^ 2) := by
    have hsq : ‖q‖ ^ 2 = ‖u‖ ^ 2 + α ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm,
        Complex.normSq_apply]
      simp [q]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg q)]
  have hsinc : (Real.sin ‖q‖ / ‖q‖) • q = Real.sinc ‖q‖ • q := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [Real.sinc_of_ne_zero (norm_ne_zero_iff.mpr hq0)]
  let +nondep : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  have hmap : Quaternion.toComplexMatrix (NormedSpace.exp q) =
      NormedSpace.exp (Quaternion.toComplexMatrix q) :=
    NormedSpace.map_exp Quaternion.toComplexMatrix hcont q
  rw [← hqM, ← hmap, Quaternion.exp_of_re_eq_zero q rfl, hsinc, hnorm]
  set A := Real.sqrt (‖u‖ ^ 2 + α ^ 2)
  change Quaternion.toComplexMatrix (algebraMap ℝ ℍ[ℝ] (Real.cos A) + Real.sinc A • q) = _
  rw [Algebra.algebraMap_eq_smul_one, map_add, map_smul, map_smul, map_one, hqM,
    ← qsuMatrix_one_zero_eq, qsuMatrix_real_smul, qsuMatrix_real_smul, qsuMatrix_add]
  congr 1
  · simp [Complex.real_smul]; ring
  · simp [Complex.real_smul]; ring

/-- Free propagation exponential `exp (t • L(0, z)) = E(t, z)`. -/
theorem exp_smul_aknsLax_zero (t z : ℝ) :
    NormedSpace.exp (t • aknsLax 0 z) = phaseMatrix t z := by
  have hsmul : t • aknsLax 0 z = qsuMatrix (Complex.I * ((Real.pi * t * z : ℝ) : ℂ)) 0 := by
    rw [aknsLax, qsuMatrix_real_smul]; congr 1
    · simp [Complex.real_smul]; ring
    · simp
  rw [hsmul, exp_qsuMatrix_imag]
  have hsqrt : Real.sqrt (‖(0 : ℂ)‖ ^ 2 + (Real.pi * t * z) ^ 2) = |Real.pi * t * z| := by
    simp [Real.sqrt_sq_eq_abs]
  rw [hsqrt, Real.cos_abs, sinc_abs, zero_mul, phaseMatrix]; congr 1
  have hsin : ((Real.pi * t * z : ℝ) : ℂ) * (Real.sinc (Real.pi * t * z) : ℂ) =
      Real.sin (Real.pi * t * z) := by exact_mod_cast mul_sinc_self (Real.pi * t * z)
  calc (Real.cos (Real.pi * t * z) : ℂ) +
        Complex.I * ((Real.pi * t * z : ℝ) : ℂ) * Real.sinc (Real.pi * t * z)
    _ = Real.cos (Real.pi * t * z) +
        (((Real.pi * t * z : ℝ) : ℂ) * Real.sinc (Real.pi * t * z)) * Complex.I := by ring
    _ = Real.cos (Real.pi * t * z) + Real.sin (Real.pi * t * z) * Complex.I := by rw [hsin]
    _ = Complex.exp (((Real.pi * t * z : ℝ) : ℂ) * Complex.I) := (Complex.exp_ofReal_mul_I _).symm
    _ = Complex.exp (Real.pi * Complex.I * t * z) := by congr 1; push_cast; ring

/-- Closed-form spike factor `exp [[ε π i z, u], [-star u, -ε π i z]]`. -/
theorem exp_aknsLax_spike (ε z : ℝ) (u : ℂ) :
    NormedSpace.exp (qsuMatrix (ε * Real.pi * Complex.I * z) u) =
      qsuMatrix
        ((Real.cos (Real.sqrt (‖u‖ ^ 2 + (ε * Real.pi * z) ^ 2)) : ℂ) +
          Complex.I * (ε * Real.pi * z) * Real.sinc (Real.sqrt (‖u‖ ^ 2 + (ε * Real.pi * z) ^ 2)))
        (u * Real.sinc (Real.sqrt (‖u‖ ^ 2 + (ε * Real.pi * z) ^ 2))) := by
  have h1 : (ε : ℂ) * Real.pi * Complex.I * z = Complex.I * ((ε * Real.pi * z : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, exp_qsuMatrix_imag (ε * Real.pi * z) u]; congr 1; push_cast; ring

/-- Zero-frequency or `ε → 0` matrix exponential `exp [[0, u], [-star u, 0]] = R(u)`. -/
theorem exp_aknsLax_zero_freq (u : ℂ) : NormedSpace.exp (qsuMatrix 0 u) = rotMatrix u := by
  simpa [rotMatrix, Real.sqrt_sq (norm_nonneg u)] using exp_qsuMatrix_imag 0 u

end MatrixBlocks

end Papers.arxiv_2112_08257

end
