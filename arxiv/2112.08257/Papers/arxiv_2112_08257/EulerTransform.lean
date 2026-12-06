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

public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2112_08257.SU2Blocks
public import Papers.arxiv_2112_08257.SimplexStrata

/-!
# Euler Discrete Nonlinear Fourier Transform, Dyson Polynomial, and Stratum Sum

Discrete Euler phase matrices $E_N(m, z)$, gauge Lax matrices $L^G(n, z)$, difference propagator
$\Phi(n, z)$, forward Euler nonlinear Fourier transform $\mathcal{F}^E[u](z)$, noncommutative
Dyson polynomial expansion, and alternating-sum stratum reorganization in Sections 3 and 5 of Pavle
Saksida, *Discrete nonlinear Fourier transforms and their inverses*, `arXiv:2112.08257`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Discrete Euler phase matrices**: `eulerPhaseMatrix`, `offDiagMatrix_mul_eulerPhaseMatrix`,
  `eulerPhaseMatrix_mul_offDiagMatrix`, `eulerPhaseMatrix_N`, `eulerPhaseMatrix_neg_N`,
  `eulerPhaseMatrix_neg_N_add`, `conj_eulerPhaseMatrix_sub_one_offDiagMatrix`,
  `eulerPhaseMatrix_neg_two_mul`.
- **Forward Euler transform & difference IVP**: `eulerGaugeLax`, `eulerStepMatrix`,
  `det_eulerStepMatrix`, `isUnit_eulerStepMatrix`, `eulerPropagator`,
  `eulerPropagator_sub_div_apply`, `eulerTransform`, `eulerTransform_eq_eulerPropagator`,
  `det_eulerTransform`, `isUnit_eulerTransform`,
  `exists_eulerTransform_notMem_specialUnitaryGroup`.
- **Dyson & stratum expansions**: `eulerOrderedLaxProd`, `eulerOrderedOffDiagProd`,
  `eulerTransform_eq_dyson`, `eulerOrderedLaxProd_eq_altSum`, `eulerTransform_eq_altSum_dyson`,
  `eulerTransform_eq_stratum_sum`.

## Source correspondence

- Section 3 (, ,
  , , , lines 313--372).
- Section 5 (, , lines 891--933).

## Formalization Notes

None.
-/

public section

open Complex Finset Function
open scoped Matrix Real

namespace Papers.arxiv_2112_08257

/-! ### 1. Discrete Euler Phase Matrices -/

section EulerPhaseMatrix

/-- The discrete spectral phase matrix
$E_N(m, z) = \mathrm{diag}(e^{\pi i m z / N}, e^{-\pi i m z / N})$ for `m : ℤ` and `z : ZMod N`. -/
noncomputable def eulerPhaseMatrix (N : ℕ) (m : ℤ) (z : ZMod N) : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseMatrix ((m : ℝ) / (N : ℝ)) ((z.val : ℕ) : ℝ)

/-- Definitional unfolding of `eulerPhaseMatrix`. -/
theorem eulerPhaseMatrix_def (N : ℕ) (m : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N m z = phaseMatrix ((m : ℝ) / (N : ℝ)) ((z.val : ℕ) : ℝ) := by rfl

@[simp, grind =] theorem eulerPhaseMatrix_zero_zero (N : ℕ) (m : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N m z 0 0 =
      Complex.exp (Real.pi * Complex.I * ((m : ℝ) / (N : ℝ)) * ((z.val : ℕ) : ℝ)) := by
  simp [eulerPhaseMatrix_def]
@[simp, grind =] theorem eulerPhaseMatrix_zero_one (N : ℕ) (m : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N m z 0 1 = 0 := by simp [eulerPhaseMatrix_def]
@[simp, grind =] theorem eulerPhaseMatrix_one_zero (N : ℕ) (m : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N m z 1 0 = 0 := by simp [eulerPhaseMatrix_def]
@[simp, grind =] theorem eulerPhaseMatrix_one_one (N : ℕ) (m : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N m z 1 1 =
      Complex.exp (-Real.pi * Complex.I * ((m : ℝ) / (N : ℝ)) * ((z.val : ℕ) : ℝ)) := by
  simp [eulerPhaseMatrix_def]
@[simp] theorem eulerPhaseMatrix_zero_left (N : ℕ) (z : ZMod N) : eulerPhaseMatrix N 0 z = 1 := by
  simp [eulerPhaseMatrix_def]
@[simp] theorem eulerPhaseMatrix_zero_right (N : ℕ) (m : ℤ) :
    eulerPhaseMatrix N m 0 = 1 := by simp [eulerPhaseMatrix_def]
@[simp] theorem eulerPhaseMatrix_mul_eulerPhaseMatrix (N : ℕ) (m₁ m₂ : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N m₁ z * eulerPhaseMatrix N m₂ z = eulerPhaseMatrix N (m₁ + m₂) z := by
  rw [eulerPhaseMatrix_def, eulerPhaseMatrix_def, eulerPhaseMatrix_def,
    phaseMatrix_mul_phaseMatrix]
  congr 1; push_cast; ring

/-- Addition law $E_N(m_1 + m_2, z) = E_N(m_1, z) E_N(m_2, z)$ in the integer spatial index. -/
theorem eulerPhaseMatrix_add_left (N : ℕ) (m₁ m₂ : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N (m₁ + m₂) z = eulerPhaseMatrix N m₁ z * eulerPhaseMatrix N m₂ z :=
  (eulerPhaseMatrix_mul_eulerPhaseMatrix N m₁ m₂ z).symm

/-- Subtraction law $E_N(m_1 - m_2, z) = E_N(m_1, z) E_N(-m_2, z)$ in the integer spatial index. -/
theorem eulerPhaseMatrix_sub_left (N : ℕ) (m₁ m₂ : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N (m₁ - m₂) z = eulerPhaseMatrix N m₁ z * eulerPhaseMatrix N (-m₂) z := by
  rw [sub_eq_add_neg, eulerPhaseMatrix_add_left]

@[simp] theorem conjTranspose_eulerPhaseMatrix (N : ℕ) (m : ℤ) (z : ZMod N) :
    (eulerPhaseMatrix N m z)ᴴ = eulerPhaseMatrix N (-m) z := by
  rw [eulerPhaseMatrix_def, eulerPhaseMatrix_def, conjTranspose_phaseMatrix, Int.cast_neg, neg_div]
@[simp] theorem inv_eulerPhaseMatrix (N : ℕ) (m : ℤ) (z : ZMod N) :
    (eulerPhaseMatrix N m z)⁻¹ = eulerPhaseMatrix N (-m) z := by
  rw [eulerPhaseMatrix_def, eulerPhaseMatrix_def, inv_phaseMatrix, Int.cast_neg, neg_div]

/-- Inversion identity $E_N(-m, z) = E_N(m, z)^{-1}$. -/
theorem eulerPhaseMatrix_neg_left (N : ℕ) (m : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N (-m) z = (eulerPhaseMatrix N m z)⁻¹ := (inv_eulerPhaseMatrix N m z).symm

@[simp] theorem eulerPhaseMatrix_mem_specialUnitaryGroup (N : ℕ) (m : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N m z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [eulerPhaseMatrix_def]; exact phaseMatrix_mem_specialUnitaryGroup _ _

/-- Every discrete Euler phase matrix belongs to `qsuSubalgebra`. -/
theorem eulerPhaseMatrix_mem_qsuSubalgebra (N : ℕ) (m : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N m z ∈ qsuSubalgebra :=
  mem_qsuSubalgebra_of_mem_specialUnitaryGroup (eulerPhaseMatrix_mem_specialUnitaryGroup N m z)

/-- Sign-flipping commutation $U_u E_N(m, z) = E_N(-m, z) U_u$. -/
theorem offDiagMatrix_mul_eulerPhaseMatrix (u : ℂ) (N : ℕ) (m : ℤ) (z : ZMod N) :
    offDiagMatrix u * eulerPhaseMatrix N m z = eulerPhaseMatrix N (-m) z * offDiagMatrix u := by
  rw [eulerPhaseMatrix_def, eulerPhaseMatrix_def, offDiagMatrix_mul_phaseMatrix, Int.cast_neg,
    neg_div]

/-- Symmetric sign-flipping commutation $E_N(m, z) U_u = U_u E_N(-m, z)$. -/
theorem eulerPhaseMatrix_mul_offDiagMatrix (N : ℕ) (m : ℤ) (z : ZMod N) (u : ℂ) :
    eulerPhaseMatrix N m z * offDiagMatrix u = offDiagMatrix u * eulerPhaseMatrix N (-m) z := by
  simpa using (offDiagMatrix_mul_eulerPhaseMatrix u N (-m) z).symm

/-- At $m = N$ (`N ≠ 0`), $E_N(N, z) = (-1)^{z.\mathrm{val}} I$. -/
theorem eulerPhaseMatrix_N {N : ℕ} [NeZero N] (z : ZMod N) :
    eulerPhaseMatrix N (N : ℤ) z = (-1 : ℂ) ^ z.val • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [eulerPhaseMatrix_def, Int.cast_natCast, div_self (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  have h1 := phaseMatrix_one_int (z.val : ℤ); rwa [Int.cast_natCast, zpow_natCast] at h1

/-- At $m = -N$ (`N ≠ 0`), $E_N(-N, z) = (-1)^{z.\mathrm{val}} I$. -/
theorem eulerPhaseMatrix_neg_N {N : ℕ} [NeZero N] (z : ZMod N) :
    eulerPhaseMatrix N (-(N : ℤ)) z = (-1 : ℂ) ^ z.val • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [eulerPhaseMatrix_def, Int.cast_neg, Int.cast_natCast, neg_div,
    div_self (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  have h1 := phaseMatrix_neg_one_int (z.val : ℤ); rwa [Int.cast_natCast, zpow_natCast] at h1

/-- Half-period sign law $E_N(m + N, z) = (-1)^{z.\mathrm{val}} E_N(m, z)$ for `N ≠ 0`. -/
theorem eulerPhaseMatrix_add_N {N : ℕ} [NeZero N] (m : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N (m + N) z = (-1 : ℂ) ^ z.val • eulerPhaseMatrix N m z := by
  rw [eulerPhaseMatrix_add_left, eulerPhaseMatrix_N, mul_smul_comm, mul_one]

/-- Half-period sign law $E_N(m - N, z) = (-1)^{z.\mathrm{val}} E_N(m, z)$ for `N ≠ 0`. -/
theorem eulerPhaseMatrix_neg_N_add {N : ℕ} [NeZero N] (m : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N (m - N) z = (-1 : ℂ) ^ z.val • eulerPhaseMatrix N m z := by
  rw [eulerPhaseMatrix_sub_left, eulerPhaseMatrix_neg_N, mul_smul_comm, mul_one]

/-- Boundary conjugation $E_N(-(N - 1), z) U_u E_N(N - 1, z) = E_N(1, z) U_u E_N(-1, z)$. -/
theorem conj_eulerPhaseMatrix_sub_one_offDiagMatrix {N : ℕ} [NeZero N] (u : ℂ) (z : ZMod N) :
    eulerPhaseMatrix N (-(N - 1 : ℤ)) z * offDiagMatrix u * eulerPhaseMatrix N (N - 1 : ℤ) z =
      eulerPhaseMatrix N 1 z * offDiagMatrix u * eulerPhaseMatrix N (-1) z := by
  rw [show (-(N - 1 : ℤ)) = 1 - (N : ℤ) by ring, show (N - 1 : ℤ) = -1 + (N : ℤ) by ring,
    eulerPhaseMatrix_neg_N_add, eulerPhaseMatrix_add_N, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- Bridge $E_N(-2l, z) = \mathrm{qsuMatrix}(\psi(-l z), 0)$ via `ZMod.stdAddChar`. -/
theorem eulerPhaseMatrix_neg_two_mul {N : ℕ} [NeZero N] (l : ℤ) (z : ZMod N) :
    eulerPhaseMatrix N (-2 * l) z = qsuMatrix (ZMod.stdAddChar (-((l : ZMod N) * z))) 0 := by
  have hz : -((l : ZMod N) * z) = (((-l * (z.val : ℤ)) : ℤ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val, neg_mul]
  rw [hz, ZMod.stdAddChar_coe, eulerPhaseMatrix_def, phaseMatrix_def]; congr 2; push_cast; ring

/-- Left multiplication of `offDiagMatrix u` by $E_N(-2l, z)$ scales `u` by $\psi(-l z)$. -/
theorem eulerPhaseMatrix_neg_two_mul_mul_offDiagMatrix {N : ℕ} [NeZero N] (l : ℤ) (z : ZMod N)
    (u : ℂ) : eulerPhaseMatrix N (-2 * l) z * offDiagMatrix u =
      offDiagMatrix (ZMod.stdAddChar (-((l : ZMod N) * z)) * u) := by
  rw [eulerPhaseMatrix_neg_two_mul, offDiagMatrix_def, offDiagMatrix_def, qsuMatrix_mul]; simp

end EulerPhaseMatrix

/-! ### 2. Euler Lax Matrix, Step Factor, Difference Propagator, and Forward Transform -/

section EulerForward

/-- Discrete gauge-transformed AKNS Lax matrix $L^G(n, z) = E_N(-2n, z) U_{u_n}$ at grid index
`n : Fin N` and discrete frequency `z : ZMod N`. -/
noncomputable def eulerGaugeLax {N : ℕ} (u : Fin N → ℂ) (n : Fin N) (z : ZMod N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  eulerPhaseMatrix N (-2 * (n : ℤ)) z * offDiagMatrix (u n)

/-- Definitional unfolding of `eulerGaugeLax`. -/
theorem eulerGaugeLax_def {N : ℕ} (u : Fin N → ℂ) (n : Fin N) (z : ZMod N) :
    eulerGaugeLax u n z = eulerPhaseMatrix N (-2 * (n : ℤ)) z * offDiagMatrix (u n) := by rfl

@[simp] theorem eulerGaugeLax_zero_vec {N : ℕ} (n : Fin N) (z : ZMod N) :
    eulerGaugeLax (0 : Fin N → ℂ) n z = 0 := by simp [eulerGaugeLax_def]

/-- At grid index `0`, $L^G(0, z) = U_{u_0}$ because $E_N(0, z) = I$. -/
theorem eulerGaugeLax_zero_index {N : ℕ} (u : Fin N → ℂ) (hN : 0 < N) (z : ZMod N) :
    eulerGaugeLax u ⟨0, hN⟩ z = offDiagMatrix (u ⟨0, hN⟩) := by simp [eulerGaugeLax_def]

/-- Explicit off-diagonal block form of $L^G(n, z)$ via `ZMod.stdAddChar`. -/
theorem eulerGaugeLax_eq_offDiagMatrix {N : ℕ} [NeZero N] (u : Fin N → ℂ) (n : Fin N)
    (z : ZMod N) :
    eulerGaugeLax u n z =
      offDiagMatrix (ZMod.stdAddChar (-(((n : ℕ) : ZMod N) * z)) * u n) := by
  simpa [eulerGaugeLax_def] using eulerPhaseMatrix_neg_two_mul_mul_offDiagMatrix (n : ℤ) z (u n)

/-- Every discrete gauge Lax matrix $L^G(n, z)$ lies in `qsuSubalgebra`. -/
theorem eulerGaugeLax_mem_qsuSubalgebra {N : ℕ} (u : Fin N → ℂ) (n : Fin N) (z : ZMod N) :
    eulerGaugeLax u n z ∈ qsuSubalgebra := by
  rw [eulerGaugeLax_def, offDiagMatrix_def]
  exact qsuSubalgebra.mul_mem (eulerPhaseMatrix_mem_qsuSubalgebra N (-2 * (n : ℤ)) z)
    (qsuMatrix_mem_qsuSubalgebra 0 (u n))

/-- Single Euler transfer factor $I + N^{-1} L^G(n, z)$ at grid index `n : Fin N` and discrete
frequency `z : ZMod N`. -/
noncomputable def eulerStepMatrix {N : ℕ} (u : Fin N → ℂ) (n : Fin N) (z : ZMod N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  1 + (N : ℂ)⁻¹ • eulerGaugeLax u n z

/-- Definitional unfolding of `eulerStepMatrix`. -/
theorem eulerStepMatrix_def {N : ℕ} (u : Fin N → ℂ) (n : Fin N) (z : ZMod N) :
    eulerStepMatrix u n z = 1 + (N : ℂ)⁻¹ • eulerGaugeLax u n z := by rfl

@[simp] theorem eulerStepMatrix_zero_vec {N : ℕ} (n : Fin N) (z : ZMod N) :
    eulerStepMatrix (0 : Fin N → ℂ) n z = 1 := by simp [eulerStepMatrix_def]

/-- Explicit `qsuMatrix` representation of `eulerStepMatrix u n z`. -/
theorem eulerStepMatrix_eq_qsuMatrix {N : ℕ} [NeZero N] (u : Fin N → ℂ) (n : Fin N) (z : ZMod N) :
    eulerStepMatrix u n z =
      qsuMatrix 1 ((N : ℂ)⁻¹ * (ZMod.stdAddChar (-(((n : ℕ) : ZMod N) * z)) * u n)) := by
  rw [eulerStepMatrix_def, eulerGaugeLax_eq_offDiagMatrix, ← qsuMatrix_one_zero_eq,
    offDiagMatrix_def]
  have hreal : (N : ℂ)⁻¹ • qsuMatrix 0 (ZMod.stdAddChar (-(((n : ℕ) : ZMod N) * z)) * u n) =
      (N : ℝ)⁻¹ • qsuMatrix 0 (ZMod.stdAddChar (-(((n : ℕ) : ZMod N) * z)) * u n) := by
    ext i j; simp [Complex.real_smul]
  rw [hreal, qsuMatrix_real_smul, qsuMatrix_add]
  congr 1 <;> simp [Complex.real_smul]

/-- Every Euler step matrix `eulerStepMatrix u n z` belongs to `qsuSubalgebra`. -/
theorem eulerStepMatrix_mem_qsuSubalgebra {N : ℕ} (u : Fin N → ℂ) (n : Fin N) (z : ZMod N) :
    eulerStepMatrix u n z ∈ qsuSubalgebra := by
  have : NeZero N := ⟨n.pos.ne'⟩
  rw [eulerStepMatrix_eq_qsuMatrix]; exact qsuMatrix_mem_qsuSubalgebra _ _

/-- Determinant identity $\det(I + N^{-1} L^G(n, z)) = 1 + \|u_n\|^2 / N^2$. -/
theorem det_eulerStepMatrix {N : ℕ} (u : Fin N → ℂ) (n : Fin N) (z : ZMod N) :
    (eulerStepMatrix u n z).det = ((1 + ‖u n‖ ^ 2 / (N : ℝ) ^ 2 : ℝ) : ℂ) := by
  have : NeZero N := ⟨n.pos.ne'⟩
  rw [eulerStepMatrix_eq_qsuMatrix, det_qsuMatrix]
  congr 1
  have hchar : ‖ZMod.stdAddChar (-(((n : ℕ) : ZMod N) * z))‖ = 1 := by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  simp only [norm_one, one_pow, norm_mul, norm_inv, Complex.norm_natCast, hchar, one_mul]; ring

/-- Every Euler step matrix `eulerStepMatrix u n z` is invertible in $M_2(\mathbb{C})$. -/
theorem isUnit_eulerStepMatrix {N : ℕ} (u : Fin N → ℂ) (n : Fin N) (z : ZMod N) :
    IsUnit (eulerStepMatrix u n z) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_eulerStepMatrix, ne_eq,
    Complex.ofReal_eq_zero]
  positivity

/-- Discrete propagator $\Phi(n, z)$ of the Euler difference equation on $\{0, \dots, N\}$,
with $\Phi(0, z) = I$ and $\Phi(n + 1, z) = (I + N^{-1} L^G(n, z)) \Phi(n, z)$ for $n < N$. -/
noncomputable def eulerPropagator {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 =>
      if hn : n < N then eulerStepMatrix u ⟨n, hn⟩ z * eulerPropagator u z n
      else eulerPropagator u z n

@[simp] theorem eulerPropagator_zero {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    eulerPropagator u z 0 = 1 := by rfl

/-- One-step recurrence for `eulerPropagator`. -/
theorem eulerPropagator_succ {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) (n : ℕ) :
    eulerPropagator u z (n + 1) =
      if hn : n < N then eulerStepMatrix u ⟨n, hn⟩ z * eulerPropagator u z n
      else eulerPropagator u z n := by rfl

/-- Active step recurrence $\Phi(n + 1, z) = (I + N^{-1} L^G(n, z)) \Phi(n, z)$ for `n < N`. -/
theorem eulerPropagator_succ_of_lt {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) {n : ℕ} (hn : n < N) :
    eulerPropagator u z (n + 1) = eulerStepMatrix u ⟨n, hn⟩ z * eulerPropagator u z n := by
  simp [eulerPropagator_succ, hn]

/-- Stabilization of `eulerPropagator` for `N ≤ n`. -/
theorem eulerPropagator_succ_of_ge {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) {n : ℕ} (hn : N ≤ n) :
    eulerPropagator u z (n + 1) = eulerPropagator u z n := by
  simp [eulerPropagator_succ, not_lt.mpr hn]

/-- Forward finite-difference equation
$(1 / N)^{-1} (\Phi(n + 1, z) - \Phi(n, z)) = L^G(n, z) \Phi(n, z)$ in matrix form for `n < N`. -/
theorem eulerPropagator_diff_smul {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) {n : ℕ} (hn : n < N) :
    (1 / (N : ℂ))⁻¹ • (eulerPropagator u z (n + 1) - eulerPropagator u z n) =
      eulerGaugeLax u ⟨n, hn⟩ z * eulerPropagator u z n := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [eulerPropagator_succ_of_lt u z hn, eulerStepMatrix_def, add_mul, one_mul,
    add_sub_cancel_left, smul_mul_assoc, one_div, inv_inv, smul_smul, mul_inv_cancel₀ hN, one_smul]

/-- Entrywise finite-difference initial value problem
$(\Phi(n + 1, z)_{i, j} - \Phi(n, z)_{i, j}) / (1 / N) = (L^G(n, z) \Phi(n, z))_{i, j}$ for
`n < N`. -/
theorem eulerPropagator_sub_div_apply {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) {n : ℕ} (hn : n < N)
    (i j : Fin 2) :
    (eulerPropagator u z (n + 1) i j - eulerPropagator u z n i j) / (1 / (N : ℂ)) =
      (eulerGaugeLax u ⟨n, hn⟩ z * eulerPropagator u z n) i j := by
  simpa [div_eq_inv_mul] using congrArg (fun M ↦ M i j) (eulerPropagator_diff_smul u z hn)

/-- Every propagator value `eulerPropagator u z n` lies in `qsuSubalgebra`. -/
theorem eulerPropagator_mem_qsuSubalgebra {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) (n : ℕ) :
    eulerPropagator u z n ∈ qsuSubalgebra := by
  induction n with
  | zero => exact qsuSubalgebra.one_mem
  | succ n ih =>
    by_cases hn : n < N
    · rw [eulerPropagator_succ_of_lt u z hn]
      exact qsuSubalgebra.mul_mem (eulerStepMatrix_mem_qsuSubalgebra u ⟨n, hn⟩ z) ih
    · rw [eulerPropagator_succ_of_ge u z (not_lt.mp hn)]; exact ih

/-- The Euler discrete nonlinear Fourier transform
$\mathcal{F}^E[u](z) = \prod_{n = N - 1}^0 (I + N^{-1} L^G(n, z))$ of a discrete potential
`u : Fin N → ℂ` at frequency `z : ZMod N`. -/
noncomputable def eulerTransform {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.finRange N).reverse.map fun n ↦ eulerStepMatrix u n z).prod

/-- Definitional unfolding of `eulerTransform`. -/
theorem eulerTransform_def {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    eulerTransform u z = ((List.finRange N).reverse.map fun n ↦ eulerStepMatrix u n z).prod := by
  rfl

@[simp] theorem eulerTransform_zero_len (u : Fin 0 → ℂ) (z : ZMod 0) : eulerTransform u z = 1 := by
  simp [eulerTransform_def]

private lemma eulerPropagator_eq_take_prod {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    ∀ k : ℕ, k ≤ N →
      eulerPropagator u z k =
        (((List.finRange N).take k).reverse.map fun n ↦ eulerStepMatrix u n z).prod
  | 0, _ => by simp
  | k + 1, hk => by
    have hklt : k < (List.finRange N).length := by rw [List.length_finRange]; omega
    rw [List.take_succ_eq_append_getElem hklt, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.prod_cons, List.getElem_finRange]
    rw [eulerPropagator_succ_of_lt u z (by omega), eulerPropagator_eq_take_prod u z k (by omega)]
    rfl

/-- `eulerTransform u z` coincides with the terminal propagator value `eulerPropagator u z N`. -/
theorem eulerTransform_eq_eulerPropagator {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    eulerTransform u z = eulerPropagator u z N := by
  rw [eulerPropagator_eq_take_prod u z N le_rfl, eulerTransform_def]
  have hlen : N = (List.finRange N).length := List.length_finRange.symm
  conv_lhs => rw [← List.take_length (l := List.finRange N)]
  rw [← hlen]

@[simp] theorem eulerTransform_zero_vec {N : ℕ} (z : ZMod N) :
    eulerTransform (0 : Fin N → ℂ) z = 1 := by
  rw [eulerTransform_def]
  suffices ∀ L : List (Fin N), (L.map fun n ↦ eulerStepMatrix (0 : Fin N → ℂ) n z).prod = 1 from
    this _
  intro L; induction L with
  | nil => simp
  | cons n L ih => rw [List.map_cons, List.prod_cons, eulerStepMatrix_zero_vec, one_mul, ih]

/-- For every discrete potential `u` and frequency `z`, `eulerTransform u z` belongs to
`qsuSubalgebra`. -/
theorem eulerTransform_mem_qsuSubalgebra {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    eulerTransform u z ∈ qsuSubalgebra := by
  rw [eulerTransform_eq_eulerPropagator]; exact eulerPropagator_mem_qsuSubalgebra u z N

private lemma det_list_prod :
    ∀ L : List (Matrix (Fin 2) (Fin 2) ℂ), L.prod.det = (L.map Matrix.det).prod
  | [] => by simp
  | A :: L => by rw [List.prod_cons, Matrix.det_mul, det_list_prod L, List.map_cons, List.prod_cons]

/-- Determinant product formula
$\det \mathcal{F}^E[u](z) = \prod_{n=0}^{N-1} (1 + \|u_n\|^2 / N^2)$. -/
theorem det_eulerTransform {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    (eulerTransform u z).det = ∏ n : Fin N, ((1 + ‖u n‖ ^ 2 / (N : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [eulerTransform_def, det_list_prod, List.map_map, List.map_reverse, List.prod_reverse]
  have heq : (List.map (Matrix.det ∘ fun n ↦ eulerStepMatrix u n z) (List.finRange N)).prod =
      (List.map (fun n : Fin N ↦ ((1 + ‖u n‖ ^ 2 / (N : ℝ) ^ 2 : ℝ) : ℂ))
        (List.finRange N)).prod := by
    congr 1; ext n; simp [Function.comp_apply, det_eulerStepMatrix]
  rw [heq, Fin.prod_univ_def]

/-- For every discrete potential `u` and frequency `z`, `eulerTransform u z` is invertible in
$M_2(\mathbb{C})$. -/
theorem isUnit_eulerTransform {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    IsUnit (eulerTransform u z) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_eulerTransform]
  refine Finset.prod_ne_zero_iff.mpr fun n _ ↦ ?_
  rw [ne_eq, Complex.ofReal_eq_zero]; positivity

/-- Concrete witness that `eulerTransform u z` need not belong to $\mathrm{SU}(2)$ because
$\det \mathcal{F}^E[u](z) > 1$ whenever $u \ne 0$. -/
theorem exists_eulerTransform_notMem_specialUnitaryGroup :
    ∃ u : Fin 2 → ℂ, ∀ z : ZMod 2,
      eulerTransform u z ∉ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨![1, 0], fun z hmem ↦ ?_⟩
  have hdet1 : (eulerTransform (![1, 0] : Fin 2 → ℂ) z).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp hmem).2
  rw [det_eulerTransform, Fin.prod_univ_two] at hdet1
  simp only [Matrix.cons_val_zero, norm_one, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, norm_zero] at hdet1
  norm_num at hdet1

end EulerForward

/-! ### 3. Dyson Polynomial and Alternating-Sum Stratum Expansions -/

section DysonAndStrata

private lemma finRange_succ_reverse (m : ℕ) :
    (List.finRange (m + 1)).reverse =
      Fin.last m :: ((List.finRange m).reverse.map Fin.castSucc) := by
  suffices List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] by
    rw [this, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_reverse]
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_finRange]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using h₁)) with hi | rfl
  · rw [List.getElem_append_left (by simpa using hi)]; simp
  · rw [List.getElem_append_right (by simp)]; simp [Fin.last]

private lemma filter_last_eq_image_snoc (m d : ℕ) :
    (simplexDomain (m + 1) (d + 1)).filter (fun f ↦ f (Fin.last d) = Fin.last m) =
      (simplexDomain m d).image (fun g ↦ Fin.snoc (fun k ↦ (g k).castSucc) (Fin.last m)) := by
  ext f; simp only [Finset.mem_filter, mem_simplexDomain_iff, Finset.mem_image]
  constructor
  · rintro ⟨hf, hlast⟩
    have hlt : ∀ k : Fin d, (f k.castSucc : ℕ) < m := fun k ↦ by
      have hk : f k.castSucc < f (Fin.last d) := hf (Fin.castSucc_lt_last k)
      rwa [hlast] at hk
    refine ⟨fun k ↦ ⟨(f k.castSucc : ℕ), hlt k⟩,
      fun a b hab ↦ hf (Fin.castSucc_lt_castSucc_iff.mpr hab), ?_⟩
    ext k; rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl <;> simp [hlast]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun a b hab ↦ ?_, Fin.snoc_last _ _⟩
    rcases Fin.eq_castSucc_or_eq_last b with ⟨jb, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨ja, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]
        exact hg (Fin.castSucc_lt_castSucc_iff.mp hab)
      · exact absurd hab (not_lt_of_gt (Fin.castSucc_lt_last jb))
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨ja, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact Fin.castSucc_lt_last (g ja)
      · exact absurd rfl hab.ne

private lemma filter_last_ne_image_castSucc (m d : ℕ) :
    (simplexDomain (m + 1) (d + 1)).filter (fun f ↦ ¬ f (Fin.last d) = Fin.last m) =
      (simplexDomain m (d + 1)).image (fun g k ↦ (g k).castSucc) := by
  ext f; simp only [Finset.mem_filter, mem_simplexDomain_iff, Finset.mem_image]
  constructor
  · rintro ⟨hf, hne⟩
    have hlast : f (Fin.last d) < Fin.last m := lt_of_le_of_ne (Fin.le_last (f (Fin.last d))) hne
    have hlt : ∀ k : Fin (d + 1), (f k : ℕ) < m := fun k ↦
      lt_of_le_of_lt (hf.monotone (Fin.le_last k)) hlast
    refine ⟨fun k ↦ ⟨(f k : ℕ), hlt k⟩, fun a b hab ↦ hf hab, ?_⟩
    ext k; simp
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun a b hab ↦ Fin.castSucc_lt_castSucc_iff.mpr (hg hab),
      (Fin.castSucc_lt_last (g (Fin.last d))).ne⟩

private lemma noncomm_finRange_reverse_one_add_prod {R : Type*} [Ring R] :
    ∀ (m : ℕ) (M : Fin m → R),
      ((List.finRange m).reverse.map fun n ↦ 1 + M n).prod =
        ∑ d ∈ Finset.range (m + 1),
          ∑ f ∈ simplexDomain m d, ((List.finRange d).reverse.map fun k ↦ M (f k)).prod
  | 0, _ => by simp
  | m + 1, M => by
    rw [finRange_succ_reverse, List.map_cons, List.prod_cons, List.map_map]
    have hcomp : ((fun n ↦ 1 + M n) ∘ Fin.castSucc) = fun n : Fin m ↦ 1 + M n.castSucc := rfl
    rw [hcomp, noncomm_finRange_reverse_one_add_prod m (fun n ↦ M n.castSucc), add_mul, one_mul,
      Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [simplexDomain_zero, Finset.sum_singleton, List.finRange_zero, List.reverse_nil,
      List.map_nil, List.prod_nil]
    have hp0 :
        ∑ d ∈ Finset.range (m + 1),
          ∑ f ∈ simplexDomain m d, ((List.finRange d).reverse.map fun k ↦ M (f k).castSucc).prod =
        (∑ d ∈ Finset.range (m + 1),
          ∑ f ∈ simplexDomain m (d + 1),
            ((List.finRange (d + 1)).reverse.map fun k ↦ M (f k).castSucc).prod) + 1 := by
      conv_lhs => rw [Finset.sum_range_succ']
      rw [Finset.sum_range_succ _ m, simplexDomain_eq_empty_of_gt (Nat.lt_succ_self m),
        Finset.sum_empty, add_zero]
      simp
    rw [hp0]
    have hsplit : ∀ d ∈ Finset.range (m + 1),
        ∑ f ∈ simplexDomain (m + 1) (d + 1),
          ((List.finRange (d + 1)).reverse.map fun k ↦ M (f k)).prod =
        (∑ g ∈ simplexDomain m d,
          M (Fin.last m) * ((List.finRange d).reverse.map fun k ↦ M (g k).castSucc).prod) +
        (∑ g ∈ simplexDomain m (d + 1),
          ((List.finRange (d + 1)).reverse.map fun k ↦ M (g k).castSucc).prod) := by
      intro d _
      rw [← Finset.sum_filter_add_sum_filter_not (simplexDomain (m + 1) (d + 1))
        (fun f ↦ f (Fin.last d) = Fin.last m),
        filter_last_eq_image_snoc, filter_last_ne_image_castSucc]
      congr 1
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [finRange_succ_reverse, List.map_cons, List.prod_cons, Fin.snoc_last, List.map_map]
          congr 2
          exact List.map_congr_left fun k _ ↦ by simp
        · intro g₁ _ g₂ _ heq; ext k
          have hk := congrFun heq k.castSucc
          simp only [Fin.snoc_castSucc, Fin.castSucc_inj] at hk
          exact congrArg Fin.val hk
      · rw [Finset.sum_image]
        intro g₁ _ g₂ _ heq; ext k
        exact congrArg Fin.val (Fin.castSucc_inj.mp (congrFun heq k))
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hmul :
        ∑ x ∈ Finset.range (m + 1), M (Fin.last m) *
          ∑ f ∈ simplexDomain m x, ((List.finRange x).reverse.map fun k ↦ M (f k).castSucc).prod =
        ∑ x ∈ Finset.range (m + 1), ∑ g ∈ simplexDomain m x,
          M (Fin.last m) * ((List.finRange x).reverse.map fun k ↦ M (g k).castSucc).prod :=
      Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
    rw [hmul]; abel

/-- Ordered descending product $L^G(f(d-1), z) \cdots L^G(f(0), z)$ of discrete gauge Lax matrices
along a tuple `f : Fin d → Fin N`. -/
noncomputable def eulerOrderedLaxProd {N d : ℕ} (u : Fin N → ℂ) (z : ZMod N)
    (f : Fin d → Fin N) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.finRange d).reverse.map fun k ↦ eulerGaugeLax u (f k) z).prod

/-- Definitional unfolding of `eulerOrderedLaxProd`. -/
theorem eulerOrderedLaxProd_def {N d : ℕ} (u : Fin N → ℂ) (z : ZMod N) (f : Fin d → Fin N) :
    eulerOrderedLaxProd u z f =
      ((List.finRange d).reverse.map fun k ↦ eulerGaugeLax u (f k) z).prod := by rfl

@[simp, grind =] theorem eulerOrderedLaxProd_zero {N : ℕ} (u : Fin N → ℂ) (z : ZMod N)
    (f : Fin 0 → Fin N) : eulerOrderedLaxProd u z f = 1 := by simp [eulerOrderedLaxProd_def]

@[simp, grind =] theorem eulerOrderedLaxProd_one {N : ℕ} (u : Fin N → ℂ) (z : ZMod N)
    (f : Fin 1 → Fin N) : eulerOrderedLaxProd u z f = eulerGaugeLax u (f 0) z := by
  rw [eulerOrderedLaxProd_def, List.finRange_succ, List.finRange_zero]; simp

@[simp, grind =] theorem eulerOrderedLaxProd_snoc {N d : ℕ} (u : Fin N → ℂ) (z : ZMod N)
    (g : Fin d → Fin N) (a : Fin N) :
    eulerOrderedLaxProd u z (Fin.snoc g a) =
      eulerGaugeLax u a z * eulerOrderedLaxProd u z g := by
  rw [eulerOrderedLaxProd_def, eulerOrderedLaxProd_def, finRange_succ_reverse, List.map_cons,
    List.prod_cons, Fin.snoc_last, List.map_map]
  congr 2
  exact List.map_congr_left fun k _ ↦ by simp

/-- Ordered descending product $U_{u(f(d-1))} \cdots U_{u(f(0))}$ of off-diagonal potential
matrices along a tuple `f : Fin d → Fin N`. -/
def eulerOrderedOffDiagProd {N d : ℕ} (u : Fin N → ℂ) (f : Fin d → Fin N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.finRange d).reverse.map fun k ↦ offDiagMatrix (u (f k))).prod

/-- Definitional unfolding of `eulerOrderedOffDiagProd`. -/
theorem eulerOrderedOffDiagProd_def {N d : ℕ} (u : Fin N → ℂ) (f : Fin d → Fin N) :
    eulerOrderedOffDiagProd u f =
      ((List.finRange d).reverse.map fun k ↦ offDiagMatrix (u (f k))).prod := by rfl

@[simp, grind =] theorem eulerOrderedOffDiagProd_zero {N : ℕ} (u : Fin N → ℂ)
    (f : Fin 0 → Fin N) : eulerOrderedOffDiagProd u f = 1 := by simp [eulerOrderedOffDiagProd_def]

@[simp, grind =] theorem eulerOrderedOffDiagProd_one {N : ℕ} (u : Fin N → ℂ)
    (f : Fin 1 → Fin N) : eulerOrderedOffDiagProd u f = offDiagMatrix (u (f 0)) := by
  rw [eulerOrderedOffDiagProd_def, List.finRange_succ, List.finRange_zero]; simp

/-- Reindexing `eulerOrderedOffDiagProd` along `Fin.cast` preserves its value. -/
theorem eulerOrderedOffDiagProd_comp_cast {N d₁ d₂ : ℕ} (h : d₁ = d₂) (u : Fin N → ℂ)
    (f : Fin d₂ → Fin N) :
    eulerOrderedOffDiagProd u (f ∘ Fin.cast h) = eulerOrderedOffDiagProd u f := by
  subst h; rfl

@[simp, grind =] theorem eulerOrderedOffDiagProd_snoc {N d : ℕ} (u : Fin N → ℂ)
    (g : Fin d → Fin N) (a : Fin N) :
    eulerOrderedOffDiagProd u (Fin.snoc g a) =
      offDiagMatrix (u a) * eulerOrderedOffDiagProd u g := by
  rw [eulerOrderedOffDiagProd_def, eulerOrderedOffDiagProd_def, finRange_succ_reverse,
    List.map_cons, List.prod_cons, Fin.snoc_last, List.map_map]
  congr 2
  exact List.map_congr_left fun k _ ↦ by simp

private lemma list_prod_smul_matrix (c : ℂ) :
    ∀ L : List (Matrix (Fin 2) (Fin 2) ℂ),
      (L.map fun A ↦ c • A).prod = (c ^ L.length) • L.prod
  | [] => by simp
  | A :: L => by
    rw [List.map_cons, List.prod_cons, list_prod_smul_matrix c L, List.length_cons, pow_succ',
      smul_mul_assoc, mul_smul_comm, smul_smul, List.prod_cons]

/-- Polynomial Dyson expansion of `eulerTransform u z` over the discrete ordered simplices
`simplexDomain N d` for $1 \le d \le N$. -/
theorem eulerTransform_eq_dyson {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    eulerTransform u z =
      1 + ∑ d ∈ Finset.Icc 1 N, ((N : ℂ)⁻¹) ^ d •
        ∑ f ∈ simplexDomain N d, eulerOrderedLaxProd u z f := by
  rw [eulerTransform_def]
  have hstep := noncomm_finRange_reverse_one_add_prod N (fun n ↦ (N : ℂ)⁻¹ • eulerGaugeLax u n z)
  simp only [eulerStepMatrix_def]; rw [hstep]
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [simplexDomain_zero, Finset.sum_singleton, List.finRange_zero, List.reverse_nil,
    List.map_nil, List.prod_nil]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hmap : ((List.finRange d).reverse.map fun k ↦ (N : ℂ)⁻¹ • eulerGaugeLax u (f k) z) =
      ((List.finRange d).reverse.map fun k ↦ eulerGaugeLax u (f k) z).map
        (fun A ↦ (N : ℂ)⁻¹ • A) := by rw [List.map_map]; rfl
  rw [hmap, list_prod_smul_matrix, List.length_map, List.length_reverse, List.length_finRange,
    eulerOrderedLaxProd_def]

/-- Collecting all discrete phase factors to the left of an ordered Lax product produces
$E_N(-2\,\mathrm{altSum}(f), z)$ times `eulerOrderedOffDiagProd u f`. -/
theorem eulerOrderedLaxProd_eq_altSum {N d : ℕ} (u : Fin N → ℂ) (z : ZMod N)
    (f : Fin d → Fin N) :
    eulerOrderedLaxProd u z f =
      eulerPhaseMatrix N (-2 * altSum (fun k ↦ (f k : ℤ))) z * eulerOrderedOffDiagProd u f := by
  induction d with
  | zero => simp
  | succ d ih =>
    conv_lhs => rw [← Fin.snoc_init_self f]
    conv_rhs => rw [← Fin.snoc_init_self f]
    rw [eulerOrderedLaxProd_snoc, eulerOrderedOffDiagProd_snoc, ih (Fin.init f), eulerGaugeLax_def]
    have hinit : (fun k : Fin (d + 1) ↦ ((Fin.snoc (Fin.init f) (f (Fin.last d)) k : Fin N) : ℤ)) =
        Fin.snoc (fun k : Fin d ↦ (Fin.init f k : ℤ)) (f (Fin.last d) : ℤ) := by
      ext k; rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl <;> simp
    rw [hinit, altSum_snoc]
    set S : ℤ := altSum (fun k ↦ (Fin.init f k : ℤ))
    calc
      eulerPhaseMatrix N (-2 * (f (Fin.last d) : ℤ)) z * offDiagMatrix (u (f (Fin.last d))) *
          (eulerPhaseMatrix N (-2 * S) z * eulerOrderedOffDiagProd u (Fin.init f))
        = eulerPhaseMatrix N (-2 * (f (Fin.last d) : ℤ)) z *
            (offDiagMatrix (u (f (Fin.last d))) * eulerPhaseMatrix N (-2 * S) z) *
            eulerOrderedOffDiagProd u (Fin.init f) := by simp only [mul_assoc]
      _ = eulerPhaseMatrix N (-2 * (f (Fin.last d) : ℤ)) z *
            (eulerPhaseMatrix N (-(-2 * S)) z * offDiagMatrix (u (f (Fin.last d)))) *
            eulerOrderedOffDiagProd u (Fin.init f) := by rw [offDiagMatrix_mul_eulerPhaseMatrix]
      _ = eulerPhaseMatrix N (-2 * ((f (Fin.last d) : ℤ) - S)) z *
            (offDiagMatrix (u (f (Fin.last d))) * eulerOrderedOffDiagProd u (Fin.init f)) := by
            rw [← mul_assoc (eulerPhaseMatrix N (-2 * (f (Fin.last d) : ℤ)) z),
              eulerPhaseMatrix_mul_eulerPhaseMatrix, mul_assoc]
            congr 2; ring

/-- Unified alternating-sum Dyson expansion of `eulerTransform u z` over $d \in \{1, \dots, N\}$. -/
theorem eulerTransform_eq_Icc_altSum {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    eulerTransform u z =
      1 + ∑ d ∈ Finset.Icc 1 N, ((N : ℂ)⁻¹) ^ d •
        ∑ f ∈ simplexDomain N d,
          eulerPhaseMatrix N (-2 * altSum (fun k ↦ (f k : ℤ))) z *
            eulerOrderedOffDiagProd u f := by
  rw [eulerTransform_eq_dyson]; congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun f _ ↦ eulerOrderedLaxProd_eq_altSum u z f

/-- Alternating-sum Dyson expansion splitting off the first-order linear discrete Fourier term
($d = 1$) from the higher-order nonlinear terms ($2 \le d \le N$). -/
theorem eulerTransform_eq_altSum_dyson {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    eulerTransform u z =
      1 + (N : ℂ)⁻¹ • ∑ n : Fin N, eulerPhaseMatrix N (-2 * (n : ℤ)) z * offDiagMatrix (u n) +
        ∑ d ∈ Finset.Icc 2 N, ((N : ℂ)⁻¹) ^ d •
          ∑ f ∈ simplexDomain N d,
            eulerPhaseMatrix N (-2 * altSum (fun k ↦ (f k : ℤ))) z *
              eulerOrderedOffDiagProd u f := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [eulerTransform_eq_Icc_altSum]
    have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), pow_one, sum_simplexDomain_one, add_assoc]; simp

/-- Reorganization of `eulerTransform u z` across the alternating-sum strata `simplexStratum N d l`
for $l \in \{0, \dots, N - 1\}$. -/
theorem eulerTransform_eq_stratum_sum {N : ℕ} (u : Fin N → ℂ) (z : ZMod N) :
    eulerTransform u z =
      1 + ∑ l ∈ Finset.range N, eulerPhaseMatrix N (-2 * (l : ℤ)) z *
        ∑ d ∈ Finset.Icc 1 N, ((N : ℂ)⁻¹) ^ d •
          ∑ f ∈ simplexStratum N d (l : ℤ), eulerOrderedOffDiagProd u f := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN : 0 < N := Nat.pos_of_ne_zero hN0
    rw [eulerTransform_eq_Icc_altSum]; congr 1
    have h1 :
        ∑ d ∈ Finset.Icc 1 N, ((N : ℂ)⁻¹) ^ d •
          ∑ f ∈ simplexDomain N d,
            eulerPhaseMatrix N (-2 * altSum (fun k ↦ (f k : ℤ))) z *
              eulerOrderedOffDiagProd u f =
        ∑ d ∈ Finset.Icc 1 N, ∑ l ∈ Finset.range N,
          eulerPhaseMatrix N (-2 * (l : ℤ)) z *
            (((N : ℂ)⁻¹) ^ d • ∑ f ∈ simplexStratum N d (l : ℤ), eulerOrderedOffDiagProd u f) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [sum_simplexDomain_eq_sum_simplexStratum hN (Finset.mem_Icc.mp hd).1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hconst :
          ∑ f ∈ simplexStratum N d (l : ℤ),
            eulerPhaseMatrix N (-2 * altSum (fun k ↦ (f k : ℤ))) z * eulerOrderedOffDiagProd u f =
          eulerPhaseMatrix N (-2 * (l : ℤ)) z *
            ∑ f ∈ simplexStratum N d (l : ℤ), eulerOrderedOffDiagProd u f := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun f hf ↦ by rw [(mem_simplexStratum_iff.mp hf).2]
      rw [hconst, mul_smul_comm]
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm

end DysonAndStrata

end Papers.arxiv_2112_08257

end
