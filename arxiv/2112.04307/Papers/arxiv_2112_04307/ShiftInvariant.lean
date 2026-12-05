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
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.Matrix.Spark

/-!
# Shift-Invariant (Circulant) piDMD and Spectral Variants (`arXiv:2112.04307v1`)

This module formalizes Section 4.1 (`shiftinvariant.tex`) and Appendices A.1–A.2
(`appendices.tex`, `Ap:circulantSymmetric` and `Ap:circulantLowRank`) of `arXiv:2112.04307v1`,
all under standard Lean axioms:

1. Continuous shift-invariance (`Eq:shift`): every linear operator commuting with all real
   translations has all exponentials `ξ ↦ exp (λ * ξ)` as eigenfunctions.
2. Discrete DFT diagonalization of circulant matrices (`Eq:circulantDiag`) via the unitary
   Fourier matrix `fourierMatrix n = (Matrix.dftMatrix n)ᴴ`.
3. Circulant piDMD (`Eq:circulant2`–`Eq:circulantSol`): exact row-decoupled Pythagorean residual
   decomposition and proof that the wavenumber-wise pseudoinverse solution is a minimum-Frobenius-
   norm circulant piDMD minimizer.
4. Appendix A.1 (`Ap:circulantSymmetric`): spectral characterizations and exact piDMD minimizers
   for Hermitian, skew-Hermitian, and unitary circulant matrices.
5. Appendix A.2 (`Ap:circulantLowRank`): concrete counterexample to the literal real-part
   residual reduction formula and typographical `XHat` term in `appendices.tex:134-136`, together
   with the sharp modulus-based repair and optimality proof for best rank-`≤ r` circulant piDMD.
-/

namespace Papers.arxiv_2112_04307

open Matrix
open scoped Matrix.Norms.Frobenius

public section

/-! ### Section 4.1: Continuous Shift-Invariance (`Eq:shift`) -/

/-- The `φ`-shift operator `(S_φ f)(ξ) = f(ξ + φ)` on complex-valued functions on `ℝ`. -/
def shiftOp (φ : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun ξ ↦ f (ξ + φ)

/-- Definitional unfolding of `shiftOp`. -/
theorem shiftOp_def (φ : ℝ) (f : ℝ → ℂ) :
    shiftOp φ f = fun ξ ↦ f (ξ + φ) := by
  rfl

/-- Pointwise evaluation of `shiftOp`. -/
@[simp]
theorem shiftOp_apply (φ : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    shiftOp φ f ξ = f (ξ + φ) := by
  rfl

/-- A `ℂ`-linear operator `𝒜` on `ℝ → ℂ` is shift-invariant if it commutes with `shiftOp φ` for
every real shift `φ` (`Eq:shift`). -/
def IsShiftInvariant (𝒜 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)) : Prop :=
  ∀ (φ : ℝ) (f : ℝ → ℂ), 𝒜 (shiftOp φ f) = shiftOp φ (𝒜 f)

/-- Definitional unfolding of `IsShiftInvariant`. -/
theorem isShiftInvariant_def (𝒜 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)) :
    IsShiftInvariant 𝒜 ↔ ∀ (φ : ℝ) (f : ℝ → ℂ), 𝒜 (shiftOp φ f) = shiftOp φ (𝒜 f) :=
  Iff.rfl

/-- Characterization of `IsShiftInvariant`. -/
@[simp]
theorem isShiftInvariant_iff {𝒜 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)} :
    IsShiftInvariant 𝒜 ↔ ∀ (φ : ℝ) (f : ℝ → ℂ), 𝒜 (shiftOp φ f) = shiftOp φ (𝒜 f) :=
  Iff.rfl

/-- For a shift-invariant linear operator `𝒜` and any `lam : ℂ`, the exponential
`ξ ↦ Complex.exp (lam * ξ)` is an eigenfunction of `𝒜` with eigenvalue
`𝒜 (fun ξ ↦ Complex.exp (lam * ξ)) 0`. -/
theorem shiftInvariant_exp_eigenfunction {𝒜 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)}
    (h𝒜 : IsShiftInvariant 𝒜) (lam : ℂ) :
    𝒜 (fun ξ : ℝ ↦ Complex.exp (lam * (ξ : ℂ))) =
      (𝒜 (fun ξ : ℝ ↦ Complex.exp (lam * (ξ : ℂ))) 0) •
        (fun ξ : ℝ ↦ Complex.exp (lam * (ξ : ℂ))) := by
  let e : ℝ → ℂ := fun ξ ↦ Complex.exp (lam * (ξ : ℂ))
  ext ξ
  have hshift : shiftOp ξ e = Complex.exp (lam * (ξ : ℂ)) • e := by
    ext t
    simp only [shiftOp_apply, Pi.smul_apply, smul_eq_mul, e]
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]
  have hcomm := congrFun (h𝒜 ξ e) 0
  rw [hshift, map_smul] at hcomm
  simp only [Pi.smul_apply, smul_eq_mul, shiftOp_apply, zero_add] at hcomm
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← hcomm, mul_comm]

/-- For a shift-invariant linear operator `𝒜`, the quantity `exp (-lam * ξ) * 𝒜(exp (lam ·))(ξ)`
is constant in `ξ` (`shiftinvariant.tex:25-26`). -/
theorem exp_neg_mul_shiftInvariant_const {𝒜 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)}
    (h𝒜 : IsShiftInvariant 𝒜) (lam : ℂ) (ξ : ℝ) :
    Complex.exp (-(lam * (ξ : ℂ))) * 𝒜 (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ))) ξ =
      𝒜 (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ))) 0 := by
  have heig := congrFun (shiftInvariant_exp_eigenfunction h𝒜 lam) ξ
  simp only [Pi.smul_apply, smul_eq_mul] at heig
  rw [heig, ← mul_assoc, mul_comm (Complex.exp (-(lam * (ξ : ℂ)))), mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, mul_one]

/-- Non-vacuity witness for `IsShiftInvariant`: the unit shift operator `f ↦ shiftOp 1 f` is a
nonzero, non-scalar `ℂ`-linear shift-invariant operator satisfying
`shiftInvariant_exp_eigenfunction`. -/
theorem shiftInvariant_nonvacuous :
    ∃ 𝒜 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ),
      𝒜 ≠ 0 ∧ (∀ c : ℂ, 𝒜 ≠ c • LinearMap.id) ∧ IsShiftInvariant 𝒜 ∧
        ∀ lam : ℂ,
          𝒜 (fun ξ : ℝ ↦ Complex.exp (lam * (ξ : ℂ))) =
            (𝒜 (fun ξ : ℝ ↦ Complex.exp (lam * (ξ : ℂ))) 0) •
              (fun ξ : ℝ ↦ Complex.exp (lam * (ξ : ℂ))) := by
  let 𝒜 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
    { toFun := shiftOp 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h𝒜 : ∀ (f : ℝ → ℂ) (ξ : ℝ), 𝒜 f ξ = f (ξ + 1) := fun _ _ ↦ rfl
  have hshift : IsShiftInvariant 𝒜 := by
    intro φ f
    ext ξ
    rw [h𝒜, shiftOp_apply, shiftOp_apply, h𝒜, add_right_comm]
  refine ⟨𝒜, ?_, ?_, hshift, fun lam ↦ shiftInvariant_exp_eigenfunction hshift lam⟩
  · intro h0
    have hval : 𝒜 (fun _ ↦ (1 : ℂ)) 0 = 0 := by rw [h0]; rfl
    rw [h𝒜] at hval
    exact one_ne_zero hval
  · intro c hc
    have h0 :=
      congrFun (congrArg (fun T : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) ↦ T (fun ξ : ℝ ↦ (ξ : ℂ))) hc) 0
    rw [h𝒜] at h0
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_zero, mul_zero, zero_add, Complex.ofReal_one] at h0
    exact one_ne_zero h0

/-! ### Discrete Circulant DFT Diagonalization (`Eq:circulantDiag`) -/

/-- The unitary discrete Fourier matrix `ℱ = (Matrix.dftMatrix n)ᴴ` with entries
`ℱ_{j,k} = (√n)⁻¹ exp (+2πi j k / n)` (`Eq:circulantDiag`). -/
noncomputable def fourierMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.dftMatrix n)ᴴ

/-- Definitional unfolding of `fourierMatrix`. -/
theorem fourierMatrix_def (n : ℕ) :
    fourierMatrix n = (Matrix.dftMatrix n)ᴴ := by
  rfl

/-- Conjugate transpose of `fourierMatrix n` is `Matrix.dftMatrix n`. -/
@[simp]
theorem fourierMatrix_conjTranspose (n : ℕ) :
    (fourierMatrix n)ᴴ = Matrix.dftMatrix n := by
  rw [fourierMatrix_def, Matrix.conjTranspose_conjTranspose]

/-- Explicit entry formula for `fourierMatrix n`. -/
theorem fourierMatrix_apply (n : ℕ) (i j : Fin n) :
    fourierMatrix n i j =
      ((Real.sqrt n : ℂ)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (n : ℂ)) := by
  rw [fourierMatrix_def, Matrix.conjTranspose_apply, Matrix.dftMatrix_apply]
  simp only [star_mul', star_inv₀, Complex.star_def, ← Complex.exp_conj, map_div₀, map_mul,
    map_neg, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  congr 1
  congr 1
  ring

/-- `fourierMatrix n` is unitary for `n ≠ 0`. -/
theorem fourierMatrix_mem_unitaryGroup (n : ℕ) [NeZero n] :
    fourierMatrix n ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, fourierMatrix_conjTranspose,
    fourierMatrix_def]
  exact Matrix.dftMatrix_conjTranspose_mul_self n

/-- `fourierMatrix n * (fourierMatrix n)ᴴ = 1` for `n ≠ 0`. -/
theorem fourierMatrix_mul_conjTranspose (n : ℕ) [NeZero n] :
    fourierMatrix n * (fourierMatrix n)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (fourierMatrix_mem_unitaryGroup n)

/-- `(fourierMatrix n)ᴴ * fourierMatrix n = 1` for `n ≠ 0`. -/
theorem fourierMatrix_conjTranspose_mul (n : ℕ) [NeZero n] :
    (fourierMatrix n)ᴴ * fourierMatrix n = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (fourierMatrix_mem_unitaryGroup n)

/-- Eigenvalues of `Matrix.circulant a` in the Fourier basis `fourierMatrix n`. -/
noncomputable def circulantEigenvalues {n : ℕ} (a : Fin n → ℂ) (j : Fin n) : ℂ :=
  ∑ k : Fin n, a k * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ))

/-- Definitional unfolding of `circulantEigenvalues`. -/
theorem circulantEigenvalues_def {n : ℕ} (a : Fin n → ℂ) :
    circulantEigenvalues a = fun j : Fin n ↦
      ∑ k : Fin n, a k * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)) := by
  rfl

/-- Evaluation of `circulantEigenvalues`. -/
@[simp]
theorem circulantEigenvalues_apply {n : ℕ} (a : Fin n → ℂ) (j : Fin n) :
    circulantEigenvalues a j =
      ∑ k : Fin n, a k * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)) := by
  rfl

private lemma exp_two_pi_I_fin_sub {n : ℕ} [NeZero n] (i k j : Fin n) :
    Complex.exp (2 * Real.pi * Complex.I * ((i - k : Fin n) : ℂ) * (j : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((i : ℂ) - (k : ℂ)) * (j : ℂ) / (n : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hval : ((i - k : Fin n) : ℕ) = (i.val + (n - k.val)) % n := by
    simp [Fin.sub_def, Nat.add_comm]
  have hlt : k.val < n := k.isLt
  have hcast : (((i - k : Fin n) : ℕ) : ℂ) =
      if k.val ≤ i.val then (i : ℂ) - (k : ℂ) else (i : ℂ) - (k : ℂ) + (n : ℂ) := by
    rw [hval]
    split_ifs with hle
    · have hmod : (i.val + (n - k.val)) % n = i.val - k.val := by
        have h1 : i.val + (n - k.val) = (i.val - k.val) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Nat.cast_sub hle]
    · have hmod : (i.val + (n - k.val)) % n = i.val + n - k.val := by
        have h1 : i.val + (n - k.val) = i.val + n - k.val := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Nat.cast_sub (by omega), Nat.cast_add]
      ring
  rw [hcast]
  split_ifs with hle
  · rfl
  · have hsplit :
        2 * Real.pi * Complex.I * ((i : ℂ) - (k : ℂ) + (n : ℂ)) * (j : ℂ) / (n : ℂ) =
          2 * Real.pi * Complex.I * ((i : ℂ) - (k : ℂ)) * (j : ℂ) / (n : ℂ) +
            (j.val : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hn]
    rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Every circulant matrix is diagonalized by `fourierMatrix n` (`Eq:circulantDiag`). -/
theorem circulant_eq_fourier_diagonal (n : ℕ) [NeZero n] (a : Fin n → ℂ) :
    Matrix.circulant a =
      fourierMatrix n * Matrix.diagonal (circulantEigenvalues a) * (fourierMatrix n)ᴴ := by
  have hmul : Matrix.circulant a * fourierMatrix n =
      fourierMatrix n * Matrix.diagonal (circulantEigenvalues a) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    rw [Fintype.sum_equiv (Equiv.subLeft i) _ (fun k ↦ a k * fourierMatrix n (i - k) j)
      (fun l ↦ by simp [Matrix.circulant_apply])]
    simp only [fourierMatrix_apply, circulantEigenvalues_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [exp_two_pi_I_fin_sub i k j]
    have hexp :
        2 * Real.pi * Complex.I * ((i : ℂ) - (k : ℂ)) * (j : ℂ) / (n : ℂ) =
          2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (n : ℂ) +
            -2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ) := by
      ring
    rw [hexp, Complex.exp_add]
    ring
  calc
    Matrix.circulant a
      = Matrix.circulant a * (fourierMatrix n * (fourierMatrix n)ᴴ) := by
        rw [fourierMatrix_mul_conjTranspose, Matrix.mul_one]
    _ = (Matrix.circulant a * fourierMatrix n) * (fourierMatrix n)ᴴ := by
        rw [Matrix.mul_assoc]
    _ = fourierMatrix n * Matrix.diagonal (circulantEigenvalues a) * (fourierMatrix n)ᴴ := by
        rw [hmul]

/-- Conversely, every matrix diagonalized by `fourierMatrix n` is circulant
(`Eq:circulantDiag`). -/
theorem fourier_diagonal_eq_circulant (n : ℕ) [NeZero n] (aHat : Fin n → ℂ) :
    fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ =
      Matrix.circulant (fun r : Fin n ↦
        (n : ℂ)⁻¹ * ∑ j : Fin n,
          aHat j * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (n : ℂ))) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.circulant_apply, Finset.mul_sum]
  have hsqrt : ((Real.sqrt n : ℂ)⁻¹) * ((Real.sqrt n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, fourierMatrix_conjTranspose, fourierMatrix_apply,
    Matrix.dftMatrix_apply, exp_two_pi_I_fin_sub i k j]
  have hexp :
      2 * Real.pi * Complex.I * ((i : ℂ) - (k : ℂ)) * (j : ℂ) / (n : ℂ) =
        2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (n : ℂ) +
          -2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ) := by
    ring
  rw [hexp, Complex.exp_add]
  calc
    (Real.sqrt n : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (n : ℂ)) * aHat j *
        ((Real.sqrt n : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)))
      = ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹) *
          (aHat j * (Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (n : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)))) := by
        ring
    _ = (n : ℂ)⁻¹ *
          (aHat j * (Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (n : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)))) := by
        rw [hsqrt]

/-- A matrix `A : Matrix (Fin n) (Fin n) ℂ` is circulant iff it is diagonalized by
`fourierMatrix n` (`Eq:circulantDiag`). -/
theorem mem_range_circulant_iff_fourier_diagonal (n : ℕ) [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℂ) :
    A ∈ Set.range (Matrix.circulant : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) ↔
      ∃ aHat : Fin n → ℂ, A = fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨circulantEigenvalues a, circulant_eq_fourier_diagonal n a⟩
  · rintro ⟨aHat, rfl⟩
    exact ⟨_, (fourier_diagonal_eq_circulant n aHat).symm⟩

/-- Uniqueness of Fourier eigenvalues: `aHat ↦ fourierMatrix n * diagonal aHat * (fourierMatrix n)ᴴ`
is injective for `n ≠ 0`. -/
theorem fourier_diagonal_inj (n : ℕ) [NeZero n] {d₁ d₂ : Fin n → ℂ}
    (h : fourierMatrix n * Matrix.diagonal d₁ * (fourierMatrix n)ᴴ =
      fourierMatrix n * Matrix.diagonal d₂ * (fourierMatrix n)ᴴ) :
    d₁ = d₂ := by
  have hdiag : Matrix.diagonal d₁ = Matrix.diagonal d₂ := by
    have h1 := congrArg (fun M ↦ (fourierMatrix n)ᴴ * M * fourierMatrix n) h
    simp only [Matrix.mul_assoc, fourierMatrix_conjTranspose_mul, Matrix.mul_one] at h1
    simpa only [← Matrix.mul_assoc, fourierMatrix_conjTranspose_mul, Matrix.one_mul] using h1
  ext j
  simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M j j) hdiag

/-! ### Circulant piDMD (`Eq:circulant2`–`Eq:circulantSol`) -/

/-- Optimal Fourier eigenvalue for mode `j` (`Eq:circulantSol`):
`aHat_j = (∑_k YHat_{j,k} * conj(XHat_{j,k})) / (∑_k ‖XHat_{j,k}‖ ^ 2)`.
When row `j` of `XHat` vanishes, division by `0` evaluates to `0`, yielding the minimum-norm
solution. -/
noncomputable def circulantOptEig {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) (j : Fin n) : ℂ :=
  (∑ k : m, YHat j k * star (XHat j k)) / ((∑ k : m, ‖XHat j k‖ ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `circulantOptEig`. -/
theorem circulantOptEig_def {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) :
    circulantOptEig XHat YHat = fun j : Fin n ↦
      (∑ k : m, YHat j k * star (XHat j k)) / ((∑ k : m, ‖XHat j k‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Evaluation of `circulantOptEig`. -/
@[simp]
theorem circulantOptEig_apply {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) (j : Fin n) :
    circulantOptEig XHat YHat j =
      (∑ k : m, YHat j k * star (XHat j k)) / ((∑ k : m, ‖XHat j k‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Shift-invariant (circulant) piDMD operator (`Eq:circulantDiag` + `Eq:circulantSol`). -/
noncomputable def circulantPiDMD {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fourierMatrix n *
    Matrix.diagonal (circulantOptEig ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y)) *
    (fourierMatrix n)ᴴ

/-- Definitional unfolding of `circulantPiDMD`. -/
theorem circulantPiDMD_def {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) :
    circulantPiDMD X Y =
      fourierMatrix n *
        Matrix.diagonal (circulantOptEig ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y)) *
        (fourierMatrix n)ᴴ := by
  rfl

/-- Row-decoupled squared Frobenius residual for a Fourier-diagonal matrix (`Eq:circulant2`,
`Eq:circulant2b`). -/
theorem frobenius_norm_sq_sub_fourier_diagonal_mul {n : ℕ} {m : Type*} [NeZero n] [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) (aHat : Fin n → ℂ) :
    ‖Y - (fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ) * X‖ ^ 2 =
      ∑ j : Fin n, ∑ k : m,
        ‖((fourierMatrix n)ᴴ * Y) j k - aHat j * ((fourierMatrix n)ᴴ * X) j k‖ ^ 2 := by
  have hU : (fourierMatrix n)ᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [fourierMatrix_conjTranspose]
    exact Matrix.dftMatrix_mem_unitaryGroup n
  rw [← frobenius_norm_sq_mul_unitary_left hU]
  have hmul :
      (fourierMatrix n)ᴴ * (Y - (fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ) * X) =
        (fourierMatrix n)ᴴ * Y - Matrix.diagonal aHat * ((fourierMatrix n)ᴴ * X) := by
    rw [Matrix.mul_sub]
    congr 1
    simp only [← Matrix.mul_assoc, fourierMatrix_conjTranspose_mul, Matrix.one_mul]
  rw [hmul, frobenius_norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.diagonal_mul]

/-- Squared Frobenius norm of a Fourier-diagonal matrix equals the sum of squared eigenvalue
moduli. -/
theorem frobenius_norm_sq_fourier_diagonal {n : ℕ} [NeZero n] (aHat : Fin n → ℂ) :
    ‖fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ‖ ^ 2 =
      ∑ j : Fin n, ‖aHat j‖ ^ 2 := by
  have hF : fourierMatrix n ∈ Matrix.unitaryGroup (Fin n) ℂ := fourierMatrix_mem_unitaryGroup n
  have hFH : (fourierMatrix n)ᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [fourierMatrix_conjTranspose]
    exact Matrix.dftMatrix_mem_unitaryGroup n
  rw [frobenius_norm_sq_mul_unitary_right _ hFH, frobenius_norm_sq_mul_unitary_left hF,
    frobenius_norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hkj)]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma sum_norm_sq_sub_mul_eq {m : Type*} [Fintype m] (x y : m → ℂ) (α : ℂ) :
    ∑ k : m, ‖y k - α * x k‖ ^ 2 =
      (∑ k : m, ‖y k‖ ^ 2) - 2 * (α * star (∑ k : m, y k * star (x k))).re +
        ‖α‖ ^ 2 * ∑ k : m, ‖x k‖ ^ 2 := by
  have hterm : ∀ k : m,
      ‖y k - α * x k‖ ^ 2 =
        ‖y k‖ ^ 2 - 2 * (α * star (y k * star (x k))).re + ‖α‖ ^ 2 * ‖x k‖ ^ 2 := by
    intro k
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul]
    have hre : (y k * (starRingEnd ℂ) (α * x k)).re = (α * star (y k * star (x k))).re := by
      rw [← Complex.conj_re (y k * (starRingEnd ℂ) (α * x k))]
      simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring_nf
    linarith [hre]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 2
  rw [star_sum]
  congr 1
  rw [Finset.mul_sum, Complex.re_sum]

private lemma sum_norm_sq_eq_zero_iff {m : Type*} [Fintype m] (x : m → ℂ) :
    (∑ k : m, ‖x k‖ ^ 2) = 0 ↔ ∀ k : m, x k = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg ‖x k‖)]
  simp

private lemma row_opt_residual_eq {m : Type*} [Fintype m] (x y : m → ℂ) :
    let z : ℂ := ∑ k : m, y k * star (x k)
    let s : ℝ := ∑ k : m, ‖x k‖ ^ 2
    ∑ k : m, ‖y k - (z / (s : ℂ)) * x k‖ ^ 2 = (∑ k : m, ‖y k‖ ^ 2) - ‖z‖ ^ 2 / s := by
  intro z s
  by_cases hs : s = 0
  · have hx : ∀ k, x k = 0 := (sum_norm_sq_eq_zero_iff x).mp hs
    simp [hs, hx]
  · rw [sum_norm_sq_sub_mul_eq]
    have h1 : (z / (s : ℂ) * star z).re = ‖z‖ ^ 2 / s := by
      have hmul : z / (s : ℂ) * star z = ((‖z‖ ^ 2 / s : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.mul_conj', Complex.ofReal_div,
          Complex.ofReal_pow]
      rw [hmul, Complex.ofReal_re]
    have h2 : ‖z / (s : ℂ)‖ ^ 2 * s = ‖z‖ ^ 2 / s := by
      have hsnn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsnn, div_pow]
      field_simp [hs]
    change (∑ k : m, ‖y k‖ ^ 2) - 2 * (z / (s : ℂ) * star z).re + ‖z / (s : ℂ)‖ ^ 2 * s = _
    rw [h1, h2]
    ring

/-- Per-row completion of the square for wavenumber least squares (`Eq:circulant2b`,
`Eq:circulantSol`). -/
theorem row_sq_residual_complete_square {m : Type*} [Fintype m] (x y : m → ℂ) (α : ℂ) :
    let α₀ : ℂ := (∑ k : m, y k * star (x k)) / ((∑ k : m, ‖x k‖ ^ 2 : ℝ) : ℂ)
    ∑ k : m, ‖y k - α * x k‖ ^ 2 =
      (∑ k : m, ‖y k - α₀ * x k‖ ^ 2) + ‖α - α₀‖ ^ 2 * ∑ k : m, ‖x k‖ ^ 2 := by
  intro α₀
  set z : ℂ := ∑ k : m, y k * star (x k)
  set s : ℝ := ∑ k : m, ‖x k‖ ^ 2
  by_cases hs : s = 0
  · have hx : ∀ k, x k = 0 := (sum_norm_sq_eq_zero_iff x).mp hs
    simp [hs, hx]
  · have hsnn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [sum_norm_sq_sub_mul_eq x y α, row_opt_residual_eq x y]
    have hdiff : ‖α - α₀‖ ^ 2 = ‖α‖ ^ 2 - 2 * (α * star α₀).re + ‖α₀‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub]
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hcross : (α * star α₀).re * s = (α * star z).re := by
      have hstar : star α₀ = star z / (s : ℂ) := by
        change star (z / (s : ℂ)) = star z / (s : ℂ)
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [hstar, ← mul_div_assoc, Complex.div_ofReal_re]
      field_simp [hs]
    have hnorm0 : ‖α₀‖ ^ 2 * s = ‖z‖ ^ 2 / s := by
      rw [show α₀ = z / (s : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_of_nonneg hsnn,
        div_pow]
      field_simp [hs]
    rw [hdiff]
    have hlin : (‖α‖ ^ 2 - 2 * (α * star α₀).re + ‖α₀‖ ^ 2) * s =
        ‖α‖ ^ 2 * s - 2 * ((α * star α₀).re * s) + ‖α₀‖ ^ 2 * s := by
      ring
    rw [hlin, hcross, hnorm0]
    ring

/-- Shift-invariant (circulant) piDMD optimality (`Eq:circulant2`–`Eq:circulantSol`):
`circulantPiDMD X Y` is a minimum-Frobenius-norm minimizer of `‖Y - A * X‖` over all circulant
matrices `A`. -/
theorem isMinNormPiDMDMin_circulantPiDMD {n : ℕ} {m : Type*} [NeZero n] [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) :
    IsMinNormPiDMDMin (Set.range (Matrix.circulant : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ))
      X Y (circulantPiDMD X Y) := by
  set XHat := (fourierMatrix n)ᴴ * X
  set YHat := (fourierMatrix n)ᴴ * Y
  set aOpt := circulantOptEig XHat YHat
  have hmem : circulantPiDMD X Y ∈
      Set.range (Matrix.circulant : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) :=
    (mem_range_circulant_iff_fourier_diagonal n _).mpr ⟨aOpt, rfl⟩
  have hmin : IsPiDMDMin (Set.range Matrix.circulant) X Y (circulantPiDMD X Y) := by
    rw [isPiDMDMin_iff]
    refine ⟨hmem, fun B hB ↦ ?_⟩
    rcases (mem_range_circulant_iff_fourier_diagonal n B).mp hB with ⟨bHat, rfl⟩
    have hsq : ‖Y - circulantPiDMD X Y * X‖ ^ 2 ≤
        ‖Y - (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ) * X‖ ^ 2 := by
      rw [circulantPiDMD_def, frobenius_norm_sq_sub_fourier_diagonal_mul,
        frobenius_norm_sq_sub_fourier_diagonal_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [row_sq_residual_complete_square (XHat j) (YHat j) (bHat j)]
      have hnn : 0 ≤ ‖bHat j - aOpt j‖ ^ 2 * ∑ k : m, ‖XHat j k‖ ^ 2 :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp only [aOpt, circulantOptEig_apply] at hnn ⊢
      linarith
    nlinarith [norm_nonneg (Y - circulantPiDMD X Y * X),
      norm_nonneg (Y - (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ) * X)]
  rw [isMinNormPiDMDMin_iff]
  refine ⟨hmin, fun B hB ↦ ?_⟩
  have hB' := isPiDMDMin_iff.mp hB
  have hmin' := isPiDMDMin_iff.mp hmin
  rcases (mem_range_circulant_iff_fourier_diagonal n B).mp hB'.1 with ⟨bHat, rfl⟩
  have hresEq :
      ‖Y - (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ) * X‖ =
        ‖Y - circulantPiDMD X Y * X‖ :=
    le_antisymm (hB'.2 _ hmem) (hmin'.2 _ hB'.1)
  have hsumZero :
      ∑ j : Fin n, ‖bHat j - aOpt j‖ ^ 2 * (∑ k : m, ‖XHat j k‖ ^ 2) = 0 := by
    have hsqEq := congrArg (fun t : ℝ ↦ t ^ 2) hresEq
    rw [circulantPiDMD_def, frobenius_norm_sq_sub_fourier_diagonal_mul,
      frobenius_norm_sq_sub_fourier_diagonal_mul] at hsqEq
    have hexp :
        ∑ j : Fin n, ∑ k : m, ‖YHat j k - bHat j * XHat j k‖ ^ 2 =
          (∑ j : Fin n, ∑ k : m, ‖YHat j k - aOpt j * XHat j k‖ ^ 2) +
            ∑ j : Fin n, ‖bHat j - aOpt j‖ ^ 2 * ∑ k : m, ‖XHat j k‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa only [aOpt, circulantOptEig_apply] using
        row_sq_residual_complete_square (XHat j) (YHat j) (bHat j)
    linarith
  have htermZero : ∀ j : Fin n,
      ‖bHat j - aOpt j‖ ^ 2 * (∑ k : m, ‖XHat j k‖ ^ 2) = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).mp hsumZero
    exact fun j ↦ h j (Finset.mem_univ j)
  have hnormSq : ‖circulantPiDMD X Y‖ ^ 2 ≤
      ‖fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ‖ ^ 2 := by
    rw [circulantPiDMD_def, frobenius_norm_sq_fourier_diagonal, frobenius_norm_sq_fourier_diagonal]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases mul_eq_zero.mp (htermZero j) with hdiff | hs
    · have hb : bHat j = aOpt j := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
      rw [hb]
    · have ha : circulantOptEig XHat YHat j = 0 := by
        rw [circulantOptEig_apply, hs, Complex.ofReal_zero, div_zero]
      change ‖circulantOptEig XHat YHat j‖ ^ 2 ≤ _
      rw [ha, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  nlinarith [norm_nonneg (circulantPiDMD X Y),
    norm_nonneg (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ)]

/-! ### Appendix A.1: Hermitian, Skew-Hermitian, and Unitary Circulant piDMD -/

private lemma fourier_diagonal_conjTranspose {n : ℕ} (aHat : Fin n → ℂ) :
    (fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ)ᴴ =
      fourierMatrix n * Matrix.diagonal (star aHat) * (fourierMatrix n)ᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]

/-- Spectral characterization of Hermitian circulant matrices (`Ap:circulantSymmetric`):
`F * diagonal aHat * Fᴴ` is Hermitian iff every eigenvalue `aHat j` is real (`(aHat j).im = 0`). -/
theorem fourier_diagonal_isHermitian_iff {n : ℕ} [NeZero n] (aHat : Fin n → ℂ) :
    (fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ).IsHermitian ↔
      ∀ j : Fin n, (aHat j).im = 0 := by
  rw [Matrix.IsHermitian, fourier_diagonal_conjTranspose]
  constructor
  · intro h j
    have hstar := congrFun (fourier_diagonal_inj n h) j
    exact Complex.conj_eq_iff_im.mp hstar
  · intro him
    have hstar : star aHat = aHat := by
      ext j
      exact Complex.conj_eq_iff_im.mpr (him j)
    rw [hstar]

/-- Spectral characterization of skew-Hermitian circulant matrices (`Ap:circulantSymmetric`):
`(F * diagonal aHat * Fᴴ)ᴴ = -(F * diagonal aHat * Fᴴ)` iff every eigenvalue `aHat j` is purely
imaginary (`(aHat j).re = 0`). -/
theorem fourier_diagonal_skewHermitian_iff {n : ℕ} [NeZero n] (aHat : Fin n → ℂ) :
    (fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ)ᴴ =
        -(fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ) ↔
      ∀ j : Fin n, (aHat j).re = 0 := by
  have hneg :
      -(fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ) =
        fourierMatrix n * Matrix.diagonal (-aHat) * (fourierMatrix n)ᴴ := by
    rw [← Matrix.neg_mul, ← Matrix.mul_neg, Matrix.diagonal_neg]
    rfl
  rw [fourier_diagonal_conjTranspose, hneg]
  constructor
  · intro h j
    have hstar := congrFun (fourier_diagonal_inj n h) j
    have hre := congrArg Complex.re hstar
    simp only [Pi.star_apply, Pi.neg_apply, Complex.star_def, Complex.conj_re, Complex.neg_re]
      at hre
    linarith
  · intro hre
    have hstar : star aHat = -aHat := by
      ext j
      apply Complex.ext
      · simp [hre j]
      · simp
    rw [hstar]

/-- Spectral characterization of unitary circulant matrices (`Ap:circulantSymmetric`):
`F * diagonal aHat * Fᴴ` is unitary iff every eigenvalue lies on the unit circle
(`‖aHat j‖ = 1`). -/
theorem fourier_diagonal_mem_unitaryGroup_iff {n : ℕ} [NeZero n] (aHat : Fin n → ℂ) :
    fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ ∈
        Matrix.unitaryGroup (Fin n) ℂ ↔
      ∀ j : Fin n, ‖aHat j‖ = 1 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hprod :
      (fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ) *
          (fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ)ᴴ =
        fourierMatrix n * Matrix.diagonal (fun j ↦ aHat j * star (aHat j)) *
          (fourierMatrix n)ᴴ := by
    rw [fourier_diagonal_conjTranspose]
    calc
      fourierMatrix n * Matrix.diagonal aHat * (fourierMatrix n)ᴴ *
          (fourierMatrix n * Matrix.diagonal (star aHat) * (fourierMatrix n)ᴴ)
        = fourierMatrix n * Matrix.diagonal aHat * ((fourierMatrix n)ᴴ * fourierMatrix n) *
            Matrix.diagonal (star aHat) * (fourierMatrix n)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = fourierMatrix n * (Matrix.diagonal aHat * Matrix.diagonal (star aHat)) *
            (fourierMatrix n)ᴴ := by
          rw [fourierMatrix_conjTranspose_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = fourierMatrix n * Matrix.diagonal (fun j ↦ aHat j * star (aHat j)) *
            (fourierMatrix n)ᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          rfl
  have hone :
      (1 : Matrix (Fin n) (Fin n) ℂ) =
        fourierMatrix n * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * (fourierMatrix n)ᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, fourierMatrix_mul_conjTranspose]
  rw [hprod, hone]
  constructor
  · intro h j
    have hj := congrFun (fourier_diagonal_inj n h) j
    have hsq : ‖aHat j‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hj
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg (aHat j)]
  · intro hnorm
    have heq : (fun j ↦ aHat j * star (aHat j)) = fun _ ↦ (1 : ℂ) := by
      ext j
      rw [Complex.star_def, Complex.mul_conj', hnorm j]
      simp
    rw [heq]

/-- Optimal Fourier eigenvalues for Hermitian circulant piDMD (`Ap:circulantSymmetric`). -/
noncomputable def hermitianCirculantOptEig {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) (j : Fin n) : ℂ :=
  (((∑ k : m, YHat j k * star (XHat j k)).re / ∑ k : m, ‖XHat j k‖ ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `hermitianCirculantOptEig`. -/
theorem hermitianCirculantOptEig_def {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) :
    hermitianCirculantOptEig XHat YHat = fun j : Fin n ↦
      (((∑ k : m, YHat j k * star (XHat j k)).re / ∑ k : m, ‖XHat j k‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Evaluation of `hermitianCirculantOptEig`. -/
@[simp]
theorem hermitianCirculantOptEig_apply {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) (j : Fin n) :
    hermitianCirculantOptEig XHat YHat j =
      (((∑ k : m, YHat j k * star (XHat j k)).re / ∑ k : m, ‖XHat j k‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Hermitian circulant piDMD solution (`Ap:circulantSymmetric`). -/
noncomputable def hermitianCirculantPiDMD {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fourierMatrix n *
    Matrix.diagonal (hermitianCirculantOptEig ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y)) *
    (fourierMatrix n)ᴴ

/-- Definitional unfolding of `hermitianCirculantPiDMD`. -/
theorem hermitianCirculantPiDMD_def {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) :
    hermitianCirculantPiDMD X Y =
      fourierMatrix n *
        Matrix.diagonal
          (hermitianCirculantOptEig ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y)) *
        (fourierMatrix n)ᴴ := by
  rfl

/-- Optimal Fourier eigenvalues for skew-Hermitian circulant piDMD (`Ap:circulantSymmetric`). -/
noncomputable def skewHermitianCirculantOptEig {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) (j : Fin n) : ℂ :=
  Complex.I * (((∑ k : m, YHat j k * star (XHat j k)).im / ∑ k : m, ‖XHat j k‖ ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `skewHermitianCirculantOptEig`. -/
theorem skewHermitianCirculantOptEig_def {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) :
    skewHermitianCirculantOptEig XHat YHat = fun j : Fin n ↦
      Complex.I *
        (((∑ k : m, YHat j k * star (XHat j k)).im / ∑ k : m, ‖XHat j k‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Evaluation of `skewHermitianCirculantOptEig`. -/
@[simp]
theorem skewHermitianCirculantOptEig_apply {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) (j : Fin n) :
    skewHermitianCirculantOptEig XHat YHat j =
      Complex.I *
        (((∑ k : m, YHat j k * star (XHat j k)).im / ∑ k : m, ‖XHat j k‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Skew-Hermitian circulant piDMD solution (`Ap:circulantSymmetric`). -/
noncomputable def skewHermitianCirculantPiDMD {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fourierMatrix n *
    Matrix.diagonal
      (skewHermitianCirculantOptEig ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y)) *
    (fourierMatrix n)ᴴ

/-- Definitional unfolding of `skewHermitianCirculantPiDMD`. -/
theorem skewHermitianCirculantPiDMD_def {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) :
    skewHermitianCirculantPiDMD X Y =
      fourierMatrix n *
        Matrix.diagonal
          (skewHermitianCirculantOptEig ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y)) *
        (fourierMatrix n)ᴴ := by
  rfl

/-- Optimal Fourier eigenvalues for unitary circulant piDMD (`Ap:circulantSymmetric`).
When the cross-correlation `z_j = ∑_k YHat_{j,k} * conj(XHat_{j,k})` vanishes, every unit-modulus
eigenvalue attains the same residual, and `1` is chosen canonically. -/
noncomputable def unitaryCirculantOptEig {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) (j : Fin n) : ℂ :=
  let _ : DecidableEq ℂ := Classical.decEq ℂ
  let z := ∑ k : m, YHat j k * star (XHat j k)
  if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- Definitional unfolding of `unitaryCirculantOptEig`. -/
theorem unitaryCirculantOptEig_def {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) :
    unitaryCirculantOptEig XHat YHat = fun j : Fin n ↦
      let _ : DecidableEq ℂ := Classical.decEq ℂ
      let z := ∑ k : m, YHat j k * star (XHat j k)
      if z = 0 then 1 else z / (‖z‖ : ℂ) := by
  rfl

/-- Evaluation of `unitaryCirculantOptEig` when the cross-correlation is nonzero. -/
theorem unitaryCirculantOptEig_apply_of_ne_zero {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) {j : Fin n}
    (hz : (∑ k : m, YHat j k * star (XHat j k)) ≠ 0) :
    unitaryCirculantOptEig XHat YHat j =
      (∑ k : m, YHat j k * star (XHat j k)) / (‖∑ k : m, YHat j k * star (XHat j k)‖ : ℂ) := by
  rw [unitaryCirculantOptEig_def]
  simp only [hz, ↓reduceIte]

/-- Evaluation of `unitaryCirculantOptEig` when the cross-correlation vanishes. -/
theorem unitaryCirculantOptEig_apply_of_eq_zero {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) {j : Fin n}
    (hz : (∑ k : m, YHat j k * star (XHat j k)) = 0) :
    unitaryCirculantOptEig XHat YHat j = 1 := by
  rw [unitaryCirculantOptEig_def]
  simp only [hz, ↓reduceIte]

/-- Unitary circulant piDMD solution (`Ap:circulantSymmetric`). -/
noncomputable def unitaryCirculantPiDMD {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fourierMatrix n *
    Matrix.diagonal (unitaryCirculantOptEig ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y)) *
    (fourierMatrix n)ᴴ

/-- Definitional unfolding of `unitaryCirculantPiDMD`. -/
theorem unitaryCirculantPiDMD_def {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) :
    unitaryCirculantPiDMD X Y =
      fourierMatrix n *
        Matrix.diagonal
          (unitaryCirculantOptEig ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y)) *
        (fourierMatrix n)ᴴ := by
  rfl

private lemma row_real_opt_le {m : Type*} [Fintype m] (x y : m → ℂ) {α : ℂ} (hα : α.im = 0) :
    let r₀ : ℝ := (∑ k : m, y k * star (x k)).re / ∑ k : m, ‖x k‖ ^ 2
    ∑ k : m, ‖y k - (r₀ : ℂ) * x k‖ ^ 2 ≤ ∑ k : m, ‖y k - α * x k‖ ^ 2 := by
  intro r₀
  set z : ℂ := ∑ k : m, y k * star (x k)
  set s : ℝ := ∑ k : m, ‖x k‖ ^ 2
  have hαeq : α = (α.re : ℂ) := Complex.ext rfl (by simp [hα])
  rw [hαeq, sum_norm_sq_sub_mul_eq, sum_norm_sq_sub_mul_eq]
  have hre : ∀ r : ℝ, ((r : ℂ) * star z).re = r * z.re := fun r ↦ by
    simp
  have hnorm : ∀ r : ℝ, ‖(r : ℂ)‖ ^ 2 = r ^ 2 := fun r ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change (∑ k : m, ‖y k‖ ^ 2) - 2 * ((r₀ : ℂ) * star z).re + ‖(r₀ : ℂ)‖ ^ 2 * s ≤
    (∑ k : m, ‖y k‖ ^ 2) - 2 * ((α.re : ℂ) * star z).re + ‖(α.re : ℂ)‖ ^ 2 * s
  rw [hre r₀, hre α.re, hnorm r₀, hnorm α.re]
  by_cases hs : s = 0
  · have hx : ∀ k, x k = 0 := (sum_norm_sq_eq_zero_iff x).mp hs
    have hz : z = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [hx k]
    simp [hs, hz]
  · have hsnn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : 0 ≤ (α.re - r₀) ^ 2 * s := mul_nonneg (sq_nonneg _) hsnn
    have hr : r₀ * s = z.re := div_mul_cancel₀ z.re hs
    have hid : (α.re - r₀) ^ 2 * s =
        (α.re ^ 2 * s - 2 * (α.re * z.re)) - (r₀ ^ 2 * s - 2 * (r₀ * z.re)) := by
      linear_combination 2 * (r₀ - α.re) * hr
    linarith

private lemma row_imag_opt_le {m : Type*} [Fintype m] (x y : m → ℂ) {α : ℂ} (hα : α.re = 0) :
    let t₀ : ℝ := (∑ k : m, y k * star (x k)).im / ∑ k : m, ‖x k‖ ^ 2
    ∑ k : m, ‖y k - (Complex.I * (t₀ : ℂ)) * x k‖ ^ 2 ≤ ∑ k : m, ‖y k - α * x k‖ ^ 2 := by
  intro t₀
  set z : ℂ := ∑ k : m, y k * star (x k)
  set s : ℝ := ∑ k : m, ‖x k‖ ^ 2
  have hαeq : α = Complex.I * (α.im : ℂ) := Complex.ext (by simp [hα]) (by simp)
  rw [hαeq, sum_norm_sq_sub_mul_eq, sum_norm_sq_sub_mul_eq]
  have hre : ∀ t : ℝ, ((Complex.I * (t : ℂ)) * star z).re = t * z.im := fun t ↦ by
    simp
  have hnorm : ∀ t : ℝ, ‖Complex.I * (t : ℂ)‖ ^ 2 = t ^ 2 := fun t ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change (∑ k : m, ‖y k‖ ^ 2) - 2 * ((Complex.I * (t₀ : ℂ)) * star z).re +
      ‖Complex.I * (t₀ : ℂ)‖ ^ 2 * s ≤
    (∑ k : m, ‖y k‖ ^ 2) - 2 * ((Complex.I * (α.im : ℂ)) * star z).re +
      ‖Complex.I * (α.im : ℂ)‖ ^ 2 * s
  rw [hre t₀, hre α.im, hnorm t₀, hnorm α.im]
  by_cases hs : s = 0
  · have hx : ∀ k, x k = 0 := (sum_norm_sq_eq_zero_iff x).mp hs
    have hz : z = 0 := Finset.sum_eq_zero fun k _ ↦ by simp [hx k]
    simp [hs, hz]
  · have hsnn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : 0 ≤ (α.im - t₀) ^ 2 * s := mul_nonneg (sq_nonneg _) hsnn
    have ht : t₀ * s = z.im := div_mul_cancel₀ z.im hs
    have hid : (α.im - t₀) ^ 2 * s =
        (α.im ^ 2 * s - 2 * (α.im * z.im)) - (t₀ ^ 2 * s - 2 * (t₀ * z.im)) := by
      linear_combination 2 * (t₀ - α.im) * ht
    linarith

private lemma row_unit_opt_le {m : Type*} [Fintype m] (x y : m → ℂ) {α α₀ : ℂ} (hα : ‖α‖ = 1)
    (hα₀ : α₀ = if _ : (∑ k : m, y k * star (x k)) = 0 then 1
      else (∑ k : m, y k * star (x k)) / (‖∑ k : m, y k * star (x k)‖ : ℂ)) :
    ∑ k : m, ‖y k - α₀ * x k‖ ^ 2 ≤ ∑ k : m, ‖y k - α * x k‖ ^ 2 := by
  classical
  set z : ℂ := ∑ k : m, y k * star (x k)
  rw [sum_norm_sq_sub_mul_eq, sum_norm_sq_sub_mul_eq]
  have hnorm0 : ‖α₀‖ = 1 := by
    rw [hα₀]
    split_ifs with hz
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
      exact div_self (norm_ne_zero_iff.mpr hz)
  have hre0 : (α₀ * star z).re = ‖z‖ := by
    rw [hα₀]
    split_ifs with hz
    · simp [hz]
    · have hmul : z / (‖z‖ : ℂ) * star z = ((‖z‖ : ℝ) : ℂ) := by
        have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.mul_conj', sq]
        exact mul_div_cancel_left₀ (‖z‖ : ℂ) hnz
      rw [hmul, Complex.ofReal_re]
  have hre_le : (α * star z).re ≤ ‖z‖ := by
    calc
      (α * star z).re ≤ ‖α * star z‖ := Complex.re_le_norm _
      _ = ‖α‖ * ‖star z‖ := norm_mul _ _
      _ = ‖z‖ := by rw [hα, one_mul, norm_star]
  change (∑ k : m, ‖y k‖ ^ 2) - 2 * (α₀ * star z).re + ‖α₀‖ ^ 2 * ∑ k : m, ‖x k‖ ^ 2 ≤
    (∑ k : m, ‖y k‖ ^ 2) - 2 * (α * star z).re + ‖α‖ ^ 2 * ∑ k : m, ‖x k‖ ^ 2
  rw [hnorm0, hα, hre0]
  linarith

/-- Hermitian circulant piDMD optimality (`Ap:circulantSymmetric`). -/
theorem isPiDMDMin_hermitianCirculantPiDMD {n : ℕ} {m : Type*} [NeZero n] [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) :
    IsPiDMDMin
      {A : Matrix (Fin n) (Fin n) ℂ | A ∈ Set.range Matrix.circulant ∧ A.IsHermitian}
      X Y (hermitianCirculantPiDMD X Y) := by
  rw [isPiDMDMin_iff]
  refine ⟨⟨?_, ?_⟩, fun B hB ↦ ?_⟩
  · exact (mem_range_circulant_iff_fourier_diagonal n _).mpr ⟨_, rfl⟩
  · exact (fourier_diagonal_isHermitian_iff _).mpr fun j ↦ by
      rw [hermitianCirculantOptEig_apply, Complex.ofReal_im]
  · rcases (mem_range_circulant_iff_fourier_diagonal n B).mp hB.1 with ⟨bHat, rfl⟩
    have him := (fourier_diagonal_isHermitian_iff bHat).mp hB.2
    have hsq : ‖Y - hermitianCirculantPiDMD X Y * X‖ ^ 2 ≤
        ‖Y - (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ) * X‖ ^ 2 := by
      rw [hermitianCirculantPiDMD_def, frobenius_norm_sq_sub_fourier_diagonal_mul,
        frobenius_norm_sq_sub_fourier_diagonal_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact row_real_opt_le (((fourierMatrix n)ᴴ * X) j) (((fourierMatrix n)ᴴ * Y) j) (him j)
    nlinarith [norm_nonneg (Y - hermitianCirculantPiDMD X Y * X),
      norm_nonneg (Y - (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ) * X)]

/-- Skew-Hermitian circulant piDMD optimality (`Ap:circulantSymmetric`). -/
theorem isPiDMDMin_skewHermitianCirculantPiDMD {n : ℕ} {m : Type*} [NeZero n] [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) :
    IsPiDMDMin
      {A : Matrix (Fin n) (Fin n) ℂ | A ∈ Set.range Matrix.circulant ∧ Aᴴ = -A}
      X Y (skewHermitianCirculantPiDMD X Y) := by
  rw [isPiDMDMin_iff]
  refine ⟨⟨?_, ?_⟩, fun B hB ↦ ?_⟩
  · exact (mem_range_circulant_iff_fourier_diagonal n _).mpr ⟨_, rfl⟩
  · exact (fourier_diagonal_skewHermitian_iff _).mpr fun j ↦ by
      simp only [skewHermitianCirculantOptEig_apply, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_self]
  · rcases (mem_range_circulant_iff_fourier_diagonal n B).mp hB.1 with ⟨bHat, rfl⟩
    have hre := (fourier_diagonal_skewHermitian_iff bHat).mp hB.2
    have hsq : ‖Y - skewHermitianCirculantPiDMD X Y * X‖ ^ 2 ≤
        ‖Y - (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ) * X‖ ^ 2 := by
      rw [skewHermitianCirculantPiDMD_def, frobenius_norm_sq_sub_fourier_diagonal_mul,
        frobenius_norm_sq_sub_fourier_diagonal_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact row_imag_opt_le (((fourierMatrix n)ᴴ * X) j) (((fourierMatrix n)ᴴ * Y) j) (hre j)
    nlinarith [norm_nonneg (Y - skewHermitianCirculantPiDMD X Y * X),
      norm_nonneg (Y - (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ) * X)]

/-- Unitary circulant piDMD optimality (`Ap:circulantSymmetric`). -/
theorem isPiDMDMin_unitaryCirculantPiDMD {n : ℕ} {m : Type*} [NeZero n] [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) :
    IsPiDMDMin
      {A : Matrix (Fin n) (Fin n) ℂ |
        A ∈ Set.range Matrix.circulant ∧ A ∈ Matrix.unitaryGroup (Fin n) ℂ}
      X Y (unitaryCirculantPiDMD X Y) := by
  classical
  rw [isPiDMDMin_iff]
  refine ⟨⟨?_, ?_⟩, fun B hB ↦ ?_⟩
  · exact (mem_range_circulant_iff_fourier_diagonal n _).mpr ⟨_, rfl⟩
  · refine (fourier_diagonal_mem_unitaryGroup_iff _).mpr fun j ↦ ?_
    by_cases hz : (∑ k : m, ((fourierMatrix n)ᴴ * Y) j k * star (((fourierMatrix n)ᴴ * X) j k)) = 0
    · rw [unitaryCirculantOptEig_apply_of_eq_zero _ _ hz, norm_one]
    · rw [unitaryCirculantOptEig_apply_of_ne_zero _ _ hz, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hz)
  · rcases (mem_range_circulant_iff_fourier_diagonal n B).mp hB.1 with ⟨bHat, rfl⟩
    have hunit := (fourier_diagonal_mem_unitaryGroup_iff bHat).mp hB.2
    have hsq : ‖Y - unitaryCirculantPiDMD X Y * X‖ ^ 2 ≤
        ‖Y - (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ) * X‖ ^ 2 := by
      rw [unitaryCirculantPiDMD_def, frobenius_norm_sq_sub_fourier_diagonal_mul,
        frobenius_norm_sq_sub_fourier_diagonal_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine row_unit_opt_le (((fourierMatrix n)ᴴ * X) j) (((fourierMatrix n)ᴴ * Y) j)
        (hunit j) ?_
      by_cases hz :
          (∑ k : m, ((fourierMatrix n)ᴴ * Y) j k * star (((fourierMatrix n)ᴴ * X) j k)) = 0
      · rw [unitaryCirculantOptEig_apply_of_eq_zero _ _ hz]
        simp only [hz, ↓reduceDIte]
      · rw [unitaryCirculantOptEig_apply_of_ne_zero _ _ hz]
        simp only [hz, ↓reduceDIte]
    nlinarith [norm_nonneg (Y - unitaryCirculantPiDMD X Y * X),
      norm_nonneg (Y - (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ) * X)]

/-! ### Appendix A.2: Low-Rank Circulant Approximant & Note #1 (`Ap:circulantLowRank`) -/

/-- Exact rank of a Fourier-diagonal (circulant) matrix equals the number of nonzero Fourier
eigenvalues (`Ap:circulantLowRank`). -/
theorem rank_fourier_diagonal {n : ℕ} [NeZero n] [DecidableEq ℂ] (d : Fin n → ℂ) :
    (fourierMatrix n * Matrix.diagonal d * (fourierMatrix n)ᴴ).rank =
      (Finset.univ.filter (fun j : Fin n ↦ d j ≠ 0)).card := by
  have hdetF : (fourierMatrix n).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det (fourierMatrix_mul_conjTranspose n)
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hdetFH : ((fourierMatrix n)ᴴ).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det (fourierMatrix_mul_conjTranspose n)
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hdetFH,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdetF,
    Matrix.rank_diagonal, Fintype.card_subtype]

/-- Counterexample to the literal residual reduction formula in Appendix A.2
(`appendices.tex:134-136`): for `XHat = !![(1 : ℂ)]` and `YHat = !![Complex.I]`, the optimal
eigenvalue is `aHat_0 = I`, giving zero row residual and true squared reduction `1`, whereas
the paper's literal real-part formula `Re[YHat_0 XHat_0ᴴ] / ‖XHat_0‖` evaluates to `0` (and
the typographical term `‖YHat_0‖^2 - ‖XHat_0 - aHat_0 XHat_0‖^2` equals `-1 < 0`). -/
theorem erratum_circulantLowRank_literal_counterexample :
    let XHat : Matrix (Fin 1) (Fin 1) ℂ := !![1]
    let YHat : Matrix (Fin 1) (Fin 1) ℂ := !![Complex.I]
    let a0 : ℂ := circulantOptEig XHat YHat 0
    let trueRedSq : ℝ :=
      (∑ k : Fin 1, ‖YHat 0 k‖ ^ 2) - ∑ k : Fin 1, ‖YHat 0 k - a0 * XHat 0 k‖ ^ 2
    let litRho : ℝ :=
      (∑ k : Fin 1, YHat 0 k * star (XHat 0 k)).re / Real.sqrt (∑ k : Fin 1, ‖XHat 0 k‖ ^ 2)
    let typoDiff : ℝ :=
      (∑ k : Fin 1, ‖YHat 0 k‖ ^ 2) - ∑ k : Fin 1, ‖XHat 0 k - a0 * XHat 0 k‖ ^ 2
    a0 = Complex.I ∧ trueRedSq = 1 ∧ litRho = 0 ∧ litRho ^ 2 ≠ trueRedSq ∧ typoDiff < 0 := by
  dsimp only
  have ha0 : circulantOptEig (!![(1 : ℂ)]) (!![Complex.I]) 0 = Complex.I := by
    simp [circulantOptEig_apply]
  rw [ha0]
  have h1I : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, mul_one, Complex.norm_I, one_pow]
    linarith [h1I]

/-- Sharp repaired mode residual reduction (`Ap:circulantLowRank`):
`ρ_j = ‖∑_k YHat_{j,k} * conj(XHat_{j,k})‖ / √(∑_k ‖XHat_{j,k}‖ ^ 2)`, with `0` when row `j` of
`XHat` vanishes. -/
noncomputable def circulantModeReduction {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) (j : Fin n) : ℝ :=
  ‖∑ k : m, YHat j k * star (XHat j k)‖ / Real.sqrt (∑ k : m, ‖XHat j k‖ ^ 2)

/-- Definitional unfolding of `circulantModeReduction`. -/
theorem circulantModeReduction_def {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) :
    circulantModeReduction XHat YHat = fun j : Fin n ↦
      ‖∑ k : m, YHat j k * star (XHat j k)‖ / Real.sqrt (∑ k : m, ‖XHat j k‖ ^ 2) := by
  rfl

/-- Evaluation of `circulantModeReduction`. -/
@[simp]
theorem circulantModeReduction_apply {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) (j : Fin n) :
    circulantModeReduction XHat YHat j =
      ‖∑ k : m, YHat j k * star (XHat j k)‖ / Real.sqrt (∑ k : m, ‖XHat j k‖ ^ 2) := by
  rfl

/-- `circulantModeReduction` is always nonnegative. -/
theorem circulantModeReduction_nonneg {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) (j : Fin n) :
    0 ≤ circulantModeReduction XHat YHat j :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Exact squared residual reduction achieved by keeping mode `j` at its optimal eigenvalue
`circulantOptEig XHat YHat j` rather than `0` (sharp repair of `appendices.tex:134-136`). -/
theorem row_opt_residual_eq_sub_modeReduction_sq {n : ℕ} {m : Type*} [Fintype m]
    (XHat YHat : Matrix (Fin n) m ℂ) (j : Fin n) :
    ∑ k : m, ‖YHat j k - circulantOptEig XHat YHat j * XHat j k‖ ^ 2 =
      (∑ k : m, ‖YHat j k‖ ^ 2) - (circulantModeReduction XHat YHat j) ^ 2 := by
  rw [circulantOptEig_apply, row_opt_residual_eq (XHat j) (YHat j), circulantModeReduction_apply,
    div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Low-rank circulant piDMD operator retaining only the Fourier modes in `S`
(`Ap:circulantLowRank`). -/
noncomputable def circulantLowRankPiDMD {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  fourierMatrix n *
    Matrix.diagonal (fun j : Fin n ↦
      if j ∈ S then circulantOptEig ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y) j else 0) *
    (fourierMatrix n)ᴴ

/-- Definitional unfolding of `circulantLowRankPiDMD`. -/
theorem circulantLowRankPiDMD_def {n : ℕ} {m : Type*} [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) (S : Finset (Fin n)) :
    circulantLowRankPiDMD X Y S =
      fourierMatrix n *
        Matrix.diagonal (fun j : Fin n ↦
          if j ∈ S then circulantOptEig ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y) j
          else 0) *
        (fourierMatrix n)ᴴ := by
  rfl

/-- `circulantLowRankPiDMD X Y S` has rank at most `S.card`. -/
theorem rank_circulantLowRankPiDMD_le {n : ℕ} {m : Type*} [NeZero n] [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) (S : Finset (Fin n)) :
    (circulantLowRankPiDMD X Y S).rank ≤ S.card := by
  classical
  rw [circulantLowRankPiDMD_def, rank_fourier_diagonal]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  by_contra hnot
  simp [hnot] at hj

private lemma sum_sq_le_of_top_subset {n : ℕ} {f : Fin n → ℝ} (hf : ∀ j, 0 ≤ f j)
    {S T : Finset (Fin n)} (hcard : T.card ≤ S.card)
    (htop : ∀ j ∈ S, ∀ l ∉ S, f l ≤ f j) :
    ∑ l ∈ T, f l ^ 2 ≤ ∑ j ∈ S, f j ^ 2 := by
  have hsplitT : ∑ l ∈ T, f l ^ 2 = (∑ l ∈ T \ S, f l ^ 2) + ∑ l ∈ T ∩ S, f l ^ 2 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  have hsplitS : ∑ j ∈ S, f j ^ 2 = (∑ j ∈ S \ T, f j ^ 2) + ∑ j ∈ T ∩ S, f j ^ 2 := by
    rw [Finset.inter_comm T S, ← Finset.sum_union (Finset.disjoint_sdiff_inter S T),
      Finset.sdiff_union_inter]
  have hdiff : ∑ l ∈ T \ S, f l ^ 2 ≤ ∑ j ∈ S \ T, f j ^ 2 := by
    have hcardDiff : (T \ S).card ≤ (S \ T).card := by
      have hT := Finset.card_sdiff_add_card_inter T S
      have hS := Finset.card_sdiff_add_card_inter S T
      rw [Finset.inter_comm] at hS
      omega
    by_cases hne : (T \ S).Nonempty
    · obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image (T \ S) (fun l ↦ f l ^ 2) hne
      have hl₀not : l₀ ∉ S := (Finset.mem_sdiff.mp hl₀).2
      have hle1 : ∑ l ∈ T \ S, f l ^ 2 ≤ ((T \ S).card : ℝ) * f l₀ ^ 2 := by
        calc
          ∑ l ∈ T \ S, f l ^ 2 ≤ ∑ _l ∈ T \ S, f l₀ ^ 2 := Finset.sum_le_sum hmax
          _ = ((T \ S).card : ℝ) * f l₀ ^ 2 := by simp
      have hle2 : ((T \ S).card : ℝ) * f l₀ ^ 2 ≤ ((S \ T).card : ℝ) * f l₀ ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardDiff) (sq_nonneg _)
      have hle3 : ((S \ T).card : ℝ) * f l₀ ^ 2 ≤ ∑ j ∈ S \ T, f j ^ 2 := by
        calc
          ((S \ T).card : ℝ) * f l₀ ^ 2 = ∑ _j ∈ S \ T, f l₀ ^ 2 := by simp
          _ ≤ ∑ j ∈ S \ T, f j ^ 2 := Finset.sum_le_sum fun j hj ↦ by
            have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
            exact sq_le_sq' (by linarith [hf l₀, hf j]) (htop j hjS l₀ hl₀not)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Existence of a size-`r` subset of Fourier modes maximizing `circulantModeReduction` for every
`r ≤ n`. -/
theorem exists_top_mode_subset {n : ℕ} (f : Fin n → ℝ) {r : ℕ} (hr : r ≤ n) :
    ∃ S : Finset (Fin n), S.card = r ∧ ∀ j ∈ S, ∀ l ∉ S, f l ≤ f j := by
  induction r with
  | zero =>
    exact ⟨∅, by simp, fun j hj ↦ absurd hj (Finset.notMem_empty j)⟩
  | succ r ih =>
    obtain ⟨S, hScard, hStop⟩ := ih (Nat.le_of_succ_le hr)
    have hne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, hScard]
      omega
    obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.univ \ S) f hne
    have hj₀not : j₀ ∉ S := (Finset.mem_sdiff.mp hj₀).2
    refine ⟨insert j₀ S, by rw [Finset.card_insert_of_notMem hj₀not, hScard], fun j hj l hl ↦ ?_⟩
    have hlnotS : l ∉ S := fun h ↦ hl (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · exact hmax l (Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, hlnotS⟩)
    · exact hStop j hjS l hlnotS

/-- Optimality of the repaired rank-`≤ r` circulant piDMD approximant (`Ap:circulantLowRank`):
if `S` is a size-`r` subset of modes with largest `circulantModeReduction` values, then
`circulantLowRankPiDMD X Y S` minimizes `‖Y - A * X‖` over all circulant matrices `A` of rank at
most `r`. -/
theorem isPiDMDMin_circulantLowRankPiDMD {n : ℕ} {m : Type*} [NeZero n] [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) {r : ℕ} {S : Finset (Fin n)} (hScard : S.card = r)
    (htop : ∀ j ∈ S, ∀ l ∉ S,
      circulantModeReduction ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y) l ≤
        circulantModeReduction ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y) j) :
    IsPiDMDMin
      {A : Matrix (Fin n) (Fin n) ℂ | A ∈ Set.range Matrix.circulant ∧ A.rank ≤ r}
      X Y (circulantLowRankPiDMD X Y S) := by
  classical
  set XHat := (fourierMatrix n)ᴴ * X
  set YHat := (fourierMatrix n)ᴴ * Y
  set ρ := circulantModeReduction XHat YHat
  rw [isPiDMDMin_iff]
  refine ⟨⟨?_, ?_⟩, fun B hB ↦ ?_⟩
  · exact (mem_range_circulant_iff_fourier_diagonal n _).mpr ⟨_, rfl⟩
  · simpa [hScard] using rank_circulantLowRankPiDMD_le X Y S
  · rcases (mem_range_circulant_iff_fourier_diagonal n B).mp hB.1 with ⟨bHat, rfl⟩
    set T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ bHat j ≠ 0)
    have hTcard : T.card ≤ S.card := by
      have hrank := hB.2
      rw [rank_fourier_diagonal] at hrank
      dsimp only [T]
      omega
    have hA_eq :
        ‖Y - circulantLowRankPiDMD X Y S * X‖ ^ 2 =
          (∑ j : Fin n, ∑ k : m, ‖YHat j k‖ ^ 2) - ∑ j ∈ S, ρ j ^ 2 := by
      rw [circulantLowRankPiDMD_def, frobenius_norm_sq_sub_fourier_diagonal_mul]
      have hsplit :
          ∑ j : Fin n, ∑ k : m,
              ‖YHat j k - (if j ∈ S then circulantOptEig XHat YHat j else 0) * XHat j k‖ ^ 2 =
            ∑ j : Fin n, ((∑ k : m, ‖YHat j k‖ ^ 2) - if j ∈ S then ρ j ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · exact row_opt_residual_eq_sub_modeReduction_sq XHat YHat j
        · simp
      rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    have hB_ge :
        (∑ j : Fin n, ∑ k : m, ‖YHat j k‖ ^ 2) - ∑ j ∈ T, ρ j ^ 2 ≤
          ‖Y - (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ) * X‖ ^ 2 := by
      rw [frobenius_norm_sq_sub_fourier_diagonal_mul]
      have hsum :
          (∑ j : Fin n, ∑ k : m, ‖YHat j k‖ ^ 2) - ∑ j ∈ T, ρ j ^ 2 =
            ∑ j : Fin n, ((∑ k : m, ‖YHat j k‖ ^ 2) - if j ∈ T then ρ j ^ 2 else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j ∈ T
      · simp only [hj, ↓reduceIte]
        rw [← row_opt_residual_eq_sub_modeReduction_sq XHat YHat j,
          row_sq_residual_complete_square (XHat j) (YHat j) (bHat j), circulantOptEig_apply]
        have hnn : 0 ≤ ‖bHat j - circulantOptEig XHat YHat j‖ ^ 2 * ∑ k : m, ‖XHat j k‖ ^ 2 :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [circulantOptEig_apply] at hnn
        linarith
      · have hbj : bHat j = 0 := by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
          exact hj
        simp only [hj, ↓reduceIte, sub_zero, hbj, zero_mul]
        exact le_rfl
    have hred_le : ∑ j ∈ T, ρ j ^ 2 ≤ ∑ j ∈ S, ρ j ^ 2 :=
      sum_sq_le_of_top_subset (circulantModeReduction_nonneg XHat YHat) hTcard htop
    have _hsq : ‖Y - circulantLowRankPiDMD X Y S * X‖ ^ 2 ≤
        ‖Y - (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ) * X‖ ^ 2 := by
      linarith
    nlinarith [norm_nonneg (Y - circulantLowRankPiDMD X Y S * X),
      norm_nonneg (Y - (fourierMatrix n * Matrix.diagonal bHat * (fourierMatrix n)ᴴ) * X)]

/-- Existence of an optimal rank-`≤ r` circulant piDMD approximant for every `r ≤ n`
(`Ap:circulantLowRank`). -/
theorem exists_isPiDMDMin_circulantLowRank {n : ℕ} {m : Type*} [NeZero n] [Fintype m]
    (X Y : Matrix (Fin n) m ℂ) {r : ℕ} (hr : r ≤ n) :
    ∃ S : Finset (Fin n), S.card = r ∧
      IsPiDMDMin
        {A : Matrix (Fin n) (Fin n) ℂ | A ∈ Set.range Matrix.circulant ∧ A.rank ≤ r}
        X Y (circulantLowRankPiDMD X Y S) := by
  obtain ⟨S, hScard, htop⟩ :=
    exists_top_mode_subset
      (circulantModeReduction ((fourierMatrix n)ᴴ * X) ((fourierMatrix n)ᴴ * Y)) hr
  exact ⟨S, hScard, isPiDMDMin_circulantLowRankPiDMD X Y hScard htop⟩

end

end Papers.arxiv_2112_04307
