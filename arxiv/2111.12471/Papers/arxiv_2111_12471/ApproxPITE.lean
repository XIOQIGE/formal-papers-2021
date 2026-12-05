module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichi Kosugi, Yusuke Nishiya, Hirofumi
   Nishi, Yu-ichiro Matsushita, "Probabilistic imaginary-time evolution by using forward and
   backward real-time evolution with a single ancilla: first-quantized eigensolver of quantum
   chemistry for ground states", arXiv:2111.12471, https://arxiv.org/abs/2111.12471. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12471.ExactPITE
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# First-Order Approximate PITE Circuit (`C_PITE^(1)`)

This module formalizes Section 2.1.2 (`sec:methods:PITE_for_generic`, "Approximate circuit") of
Kosugi, Nishiya, Nishi, and Matsushita, `arXiv:2111.12471`, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2111_12471.thetaZero`: Constant angle
  `θ₀ = κ arccos ((m₀ + √(1 - m₀²)) / √2)` (line 386).
* `Papers.arxiv_2111_12471.sOne`: Time-rescaling factor `s₁ = m₀ / √(1 - m₀²)` (line 392).
* `Papers.arxiv_2111_12471.rteOp`: Forward real-time evolution operator `U_RTE(Δt) = exp(-i H Δt)`
  (line 429).
* `Papers.arxiv_2111_12471.approxAngleOp`: Linearized angle operator `θ₀ I - s₁ Δτ H`.
* `Papers.arxiv_2111_12471.approxCtrlOp`: Approximate controlled-RTE block
  `(I ⊗ R_z(-2 θ₀)) (U_RTE(s₁ Δτ) ⊗ |0⟩⟨0| + U_RTE(s₁ Δτ)† ⊗ |1⟩⟨1|)` (Eq. (4)).
* `Papers.arxiv_2111_12471.approxPiteCircuit`: First-order approximate single-ancilla PITE
  circuit `C_PITE^(1)` (Fig. 1(b)).

## Main results

* `thetaZero_eq_arcsin_sub`: `θ₀ = arcsin(m₀) - π/4` for `m₀ ∈ (0, 1) \ {1/√2}`.
* `one_add_tan_thetaZero_div_one_sub`: `(1 + tan θ₀) / (1 - tan θ₀) = s₁`.
* `approxCtrlOp_eq_ctrlUnitary_exp`, `approxPiteCircuit_apply`: Exact unitary decomposition and
  pre-measurement state of `C_PITE^(1)`.
* `kappa_thetaOp_isBigO_sq`: First-order Taylor expansion
  `κ Θ = θ₀ I - s₁ Δτ H + O(Δτ²)` (line 373).
* `ctrl_exact_vs_approx_isBigO_sq`: Eq. (4) (`C_ITE_is_approximate_C_ITE_1`),
  `ctrl(e^{iκΘ}, e^{-iκΘ}) = approxCtrlOp + O(Δτ²)`.
* `approxPiteCircuit_state_isBigO_sq`: Eq. (5) (`whole_state_before_measurement_tau_1`) and
  `O(Δτ²)` agreement with Eq. (3).
-/

public section

noncomputable section

open Complex Matrix Cslib.Quantum Filter Asymptotics
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2111_12471

/-! ### Constants `θ₀` and `s₁` and scalar trigonometry -/

/-- Constant angle `θ₀ = κ arccos ((m₀ + √(1 - m₀²)) / √2)` (Section 2.1.2, line 386). -/
def thetaZero (m₀ : ℝ) : ℝ :=
  kappa m₀ * thetaScalar m₀

/-- Rescaling factor `s₁ = m₀ / √(1 - m₀²)` (Section 2.1.2, line 392). -/
def sOne (m₀ : ℝ) : ℝ :=
  m₀ / Real.sqrt (1 - m₀ ^ 2)

/-- `sOne m₀ > 0` for `0 < m₀ < 1`. -/
theorem sOne_pos {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1) : 0 < sOne m₀ := by
  unfold sOne
  have hsq : 0 < 1 - m₀ ^ 2 := by nlinarith
  exact div_pos h0 (Real.sqrt_pos.mpr hsq)

/-- Fundamental rescaling relation `s₁ * √(1 - m₀²) = m₀` for `m₀² < 1`. -/
theorem sOne_mul_sqrt {m₀ : ℝ} (h1 : m₀ ^ 2 < 1) :
    sOne m₀ * Real.sqrt (1 - m₀ ^ 2) = m₀ := by
  unfold sOne
  exact div_mul_cancel₀ m₀ (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))

/-- Strict same-side inequality `0 < κ(m₀) * (m₀ - √(1 - m₀²))` for `m₀ ∈ (0, 1) \ {1/√2}`. -/
private lemma kappa_mul_sub_sqrt_pos {m₀ : ℝ} (h0 : 0 < m₀)
    (hne : m₀ ≠ 1 / Real.sqrt 2) :
    0 < kappa m₀ * (m₀ - Real.sqrt (1 - m₀ ^ 2)) := by
  have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hpos : 0 ≤ 1 / Real.sqrt 2 := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [kappa_eq_neg_one_of_le hlt.le, neg_one_mul, neg_pos, sub_neg, Real.lt_sqrt h0.le]
    nlinarith [hlt, h2, h0, hpos]
  · rw [kappa_eq_one_of_gt hgt, one_mul, sub_pos, Real.sqrt_lt' h0]
    nlinarith [hgt, h2, h0, hpos]

/-- Identity `θ₀ = arcsin m₀ - π / 4` for all `m₀ ∈ (0, 1)` with `m₀ ≠ 1 / √2`. -/
theorem thetaZero_eq_arcsin_sub {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1) (hne : m₀ ≠ 1 / Real.sqrt 2) :
    thetaZero m₀ = Real.arcsin m₀ - Real.pi / 4 := by
  unfold thetaZero
  rw [← signedThetaScalar_eq]
  exact (signedThetaScalar_eq_kappa_mul_thetaScalar h0.le h1.le (kappa_eq_one_or_neg_one m₀)
    (kappa_mul_sub_sqrt_pos h0 hne).le).symm

/-- `cos θ₀ = (m₀ + √(1 - m₀²)) / √2` for `m₀ ∈ (0, 1) \ {1/√2}`. -/
theorem cos_thetaZero {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1) (hne : m₀ ≠ 1 / Real.sqrt 2) :
    Real.cos (thetaZero m₀) = (m₀ + Real.sqrt (1 - m₀ ^ 2)) / Real.sqrt 2 := by
  rw [thetaZero_eq_arcsin_sub h0 h1 hne, ← signedThetaScalar_eq]
  exact cos_signedThetaScalar (by linarith) h1.le

/-- `sin θ₀ = (m₀ - √(1 - m₀²)) / √2` for `m₀ ∈ (0, 1) \ {1/√2}`. -/
theorem sin_thetaZero {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1) (hne : m₀ ≠ 1 / Real.sqrt 2) :
    Real.sin (thetaZero m₀) = (m₀ - Real.sqrt (1 - m₀ ^ 2)) / Real.sqrt 2 := by
  rw [thetaZero_eq_arcsin_sub h0 h1 hne, ← signedThetaScalar_eq]
  exact sin_signedThetaScalar (by linarith) h1.le

/-- `(cos θ₀ + sin θ₀) / √2 = m₀` for `m₀ ∈ (0, 1) \ {1/√2}`. -/
theorem cos_add_sin_thetaZero_div_sqrt_two {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1)
    (hne : m₀ ≠ 1 / Real.sqrt 2) :
    (Real.cos (thetaZero m₀) + Real.sin (thetaZero m₀)) / Real.sqrt 2 = m₀ := by
  rw [cos_thetaZero h0 h1 hne, sin_thetaZero h0 h1 hne]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne2]
  rw [h2]
  ring

/-- `(cos θ₀ - sin θ₀) / √2 = √(1 - m₀²)` for `m₀ ∈ (0, 1) \ {1/√2}`. -/
theorem cos_sub_sin_thetaZero_div_sqrt_two {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1)
    (hne : m₀ ≠ 1 / Real.sqrt 2) :
    (Real.cos (thetaZero m₀) - Real.sin (thetaZero m₀)) / Real.sqrt 2 = Real.sqrt (1 - m₀ ^ 2) := by
  rw [cos_thetaZero h0 h1 hne, sin_thetaZero h0 h1 hne]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne2]
  rw [h2]
  ring

/-- `cos θ₀ > 0` for `m₀ ∈ (0, 1) \ {1/√2}`. -/
theorem cos_thetaZero_pos {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1) (hne : m₀ ≠ 1 / Real.sqrt 2) :
    0 < Real.cos (thetaZero m₀) := by
  rw [cos_thetaZero h0 h1 hne]
  have hsq : 0 < 1 - m₀ ^ 2 := by nlinarith
  have hnum : 0 < m₀ + Real.sqrt (1 - m₀ ^ 2) := add_pos h0 (Real.sqrt_pos.mpr hsq)
  exact div_pos hnum (Real.sqrt_pos.mpr (by norm_num))

/-- Tangent-rescaling identity `(1 + tan θ₀) / (1 - tan θ₀) = s₁` for `m₀ ∈ (0, 1) \ {1/√2}`. -/
theorem one_add_tan_thetaZero_div_one_sub {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1)
    (hne : m₀ ≠ 1 / Real.sqrt 2) :
    (1 + Real.tan (thetaZero m₀)) / (1 - Real.tan (thetaZero m₀)) = sOne m₀ := by
  have hcpos : 0 < Real.cos (thetaZero m₀) := cos_thetaZero_pos h0 h1 hne
  have hcne : Real.cos (thetaZero m₀) ≠ 0 := ne_of_gt hcpos
  have hsqpos : 0 < Real.sqrt (1 - m₀ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsub : Real.cos (thetaZero m₀) - Real.sin (thetaZero m₀) =
      Real.sqrt 2 * Real.sqrt (1 - m₀ ^ 2) :=
    ((div_eq_iff hne2).mp (cos_sub_sin_thetaZero_div_sqrt_two h0 h1 hne)).trans (mul_comm _ _)
  have hadd : Real.cos (thetaZero m₀) + Real.sin (thetaZero m₀) = Real.sqrt 2 * m₀ :=
    ((div_eq_iff hne2).mp (cos_add_sin_thetaZero_div_sqrt_two h0 h1 hne)).trans (mul_comm _ _)
  have hsub_ne : Real.cos (thetaZero m₀) - Real.sin (thetaZero m₀) ≠ 0 := by
    rw [hsub]
    exact mul_ne_zero hne2 (ne_of_gt hsqpos)
  rw [Real.tan_eq_sin_div_cos, sOne]
  have hfrac : (1 + Real.sin (thetaZero m₀) / Real.cos (thetaZero m₀)) /
      (1 - Real.sin (thetaZero m₀) / Real.cos (thetaZero m₀)) =
      (Real.cos (thetaZero m₀) + Real.sin (thetaZero m₀)) /
      (Real.cos (thetaZero m₀) - Real.sin (thetaZero m₀)) := by
    field_simp [hcne, hsub_ne]
  rw [hfrac, hadd, hsub]
  field_simp [hne2, ne_of_gt hsqpos]

/-! ### Real-time evolution operator and approximate PITE circuit `C_PITE^(1)` -/

section ApproxCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-time evolution (RTE) operator `U_RTE(Δt) = exp(-i H Δt)` (Section 2.1.2, line 429). -/
def rteOp (H : Matrix ι ι ℂ) (Δt : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp (-(Complex.I • (Δt • H)))

/-- Linearized Hermitian angle operator `Φ₁ = θ₀ I - s₁ Δτ H` (Section 2.1.2, line 376). -/
def approxAngleOp (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) : Matrix ι ι ℂ :=
  thetaZero m₀ • (1 : Matrix ι ι ℂ) - (sOne m₀ * Δτ) • H

/-- Approximate controlled-RTE block from Eq. (4) (`C_ITE_is_approximate_C_ITE_1`):
`(I ⊗ R_z(-2 θ₀)) (U_RTE(s₁ Δτ) ⊗ |0⟩⟨0| + U_RTE(s₁ Δτ)† ⊗ |1⟩⟨1|)`. -/
def approxCtrlOp (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  ((1 : Matrix ι ι ℂ) ⊗ₖ gateRz (-2 * thetaZero m₀)) *
    ctrlUnitary (rteOp H (sOne m₀ * Δτ)) (rteOp H (sOne m₀ * Δτ))ᴴ

/-- First-order approximate single-ancilla PITE circuit `C_PITE^(1)` (Fig. 1(b), Section 2.1.2). -/
def approxPiteCircuit (H : Matrix ι ι ℂ) (m₀ Δτ : ℝ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  ((1 : Matrix ι ι ℂ) ⊗ₖ gateWᴴ) * approxCtrlOp H m₀ Δτ *
    ((1 : Matrix ι ι ℂ) ⊗ₖ (gateW * Gate.hadamardMatrix))

/-- `rteOp H Δt` is unitary whenever `H` is Hermitian. -/
theorem rteOp_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (Δt : ℝ) :
    rteOp H Δt ∈ unitaryGroup ι ℂ := by
  unfold rteOp
  exact exp_neg_I_smul_mem_unitaryGroup (hH.smul (IsSelfAdjoint.all Δt))

/-- Adjoint of `U_RTE(Δt)` is `exp(i H Δt)`. -/
theorem rteOp_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (Δt : ℝ) :
    (rteOp H Δt)ᴴ = NormedSpace.exp (Complex.I • (Δt • H)) := by
  unfold rteOp
  rw [← Matrix.exp_conjTranspose, conjTranspose_neg, conjTranspose_smul,
    (hH.smul (IsSelfAdjoint.all Δt)).eq]
  have h1 : -(star Complex.I • (Δt • H)) = Complex.I • (Δt • H) := by simp [neg_smul]
  rw [h1]

/-- Real-time evolution of a real diagonal Hamiltonian:
`rteOp (diag d) Δt = diag (fun i ↦ exp (-i d_i Δt))`. -/
theorem rteOp_diagonal (d : ι → ℝ) (Δt : ℝ) :
    rteOp (Matrix.diagonal fun i ↦ (d i : ℂ)) Δt =
      Matrix.diagonal fun i ↦ Complex.exp (-(Complex.I * ((d i * Δt : ℝ) : ℂ))) := by
  unfold rteOp
  have harg : -(Complex.I • (Δt • Matrix.diagonal fun i ↦ (d i : ℂ))) =
      Matrix.diagonal fun i ↦ -(Complex.I * ((d i * Δt : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.real_smul, mul_comm]
    · simp [hij]
  rw [harg, Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.exp_eq_exp_ℂ]
  · simp [hij]

omit [Fintype ι] in
/-- Linearized angle operator on a real diagonal Hamiltonian:
`approxAngleOp (diag d) m₀ Δτ = diag (fun i ↦ θ₀ - s₁ Δτ d_i)`. -/
theorem approxAngleOp_diagonal (d : ι → ℝ) (m₀ Δτ : ℝ) :
    approxAngleOp (Matrix.diagonal fun i ↦ (d i : ℂ)) m₀ Δτ =
      Matrix.diagonal fun i ↦ ((thetaZero m₀ - sOne m₀ * Δτ * d i : ℝ) : ℂ) := by
  unfold approxAngleOp
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.real_smul]
  · simp [hij]

omit [Fintype ι] in
/-- `approxAngleOp H m₀ Δτ` is Hermitian whenever `H` is Hermitian. -/
theorem isHermitian_approxAngleOp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ Δτ : ℝ) :
    (approxAngleOp H m₀ Δτ).IsHermitian := by
  unfold approxAngleOp
  have h1 : (thetaZero m₀ • (1 : Matrix ι ι ℂ)).IsHermitian :=
    Matrix.isHermitian_one.smul (IsSelfAdjoint.all (thetaZero m₀))
  have h2 : ((sOne m₀ * Δτ) • H).IsHermitian := hH.smul (IsSelfAdjoint.all (sOne m₀ * Δτ))
  exact h1.sub h2

/-- Spectral formula for the approximate angle operator:
`approxAngleOp H m₀ Δτ = cfc (fun ε ↦ θ₀ - s₁ * Δτ * ε) H`. -/
theorem approxAngleOp_eq_cfc {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ Δτ : ℝ) :
    approxAngleOp H m₀ Δτ = cfc (fun ε : ℝ ↦ thetaZero m₀ - sOne m₀ * Δτ * ε) H := by
  have hHsa : IsSelfAdjoint H := hH
  unfold approxAngleOp
  rw [cfc_sub (f := fun _ : ℝ ↦ thetaZero m₀) (g := fun ε : ℝ ↦ sOne m₀ * Δτ * ε) (a := H)
    (hf := continuousOn_const)
    (hg := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology),
    cfc_const (thetaZero m₀) H, Algebra.algebraMap_eq_smul_one,
    cfc_const_mul (sOne m₀ * Δτ) (fun ε : ℝ ↦ ε) H (hf := continuousOn_id), cfc_id' ℝ H]

/-- Helper: spectral formula for `exp (I • (sgn • cfc f H))` for Hermitian `H`. -/
private lemma exp_I_smul_cfc {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (sgn : ℝ) (f : ℝ → ℝ) :
    NormedSpace.exp (Complex.I • (sgn • cfc f H)) =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
        (Matrix.diagonal fun j ↦
          Complex.exp (Complex.I * ((sgn * f (hH.eigenvalues j) : ℝ) : ℂ))) := by
  have hU : IsUnit (hH.eigenvectorUnitary : Matrix ι ι ℂ) :=
    (Unitary.toUnits hH.eigenvectorUnitary).isUnit
  have hUinv : (hH.eigenvectorUnitary : Matrix ι ι ℂ)⁻¹ =
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [Matrix.inv_eq_right_inv]; exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have harg : Complex.I • (sgn • cfc f H) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun j ↦ Complex.I * ((sgn * f (hH.eigenvalues j) : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ)⁻¹ := by
    rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, hUinv]
    have hpull : ∀ (c : ℂ) (A B C : Matrix ι ι ℂ), c • (A * B * C) = A * (c • B) * C := by
      intro c A B C
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have hpullR : ∀ (r : ℝ) (A B C : Matrix ι ι ℂ), r • (A * B * C) = A * (r • B) * C := by
      intro r A B C
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hpullR, hpull]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Complex.real_smul]
    · simp [hab]
  rw [harg, Matrix.exp_conj _ _ hU, Matrix.exp_diagonal, hUinv, Unitary.conjStarAlgAut_apply]
  congr 2
  ext a b
  by_cases hab : a = b
  · subst hab; simp [Complex.exp_eq_exp_ℂ]
  · simp [hab]

/-- Exact algebraic factorization of the approximate controlled-RTE block (Eq. (4) RHS):
`(I ⊗ R_z(-2 θ₀)) (U_RTE(s₁ Δτ) ⊗ |0⟩⟨0| + U_RTE(s₁ Δτ)† ⊗ |1⟩⟨1|)
  = exp(i (θ₀ I - s₁ Δτ H)) ⊗ |0⟩⟨0| + exp(-i (θ₀ I - s₁ Δτ H)) ⊗ |1⟩⟨1|`. -/
theorem approxCtrlOp_eq_ctrlUnitary_exp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ Δτ : ℝ) :
    approxCtrlOp H m₀ Δτ =
      ctrlUnitary
        (NormedSpace.exp (Complex.I • approxAngleOp H m₀ Δτ))
        (NormedSpace.exp (-(Complex.I • approxAngleOp H m₀ Δτ))) := by
  have hRz_zero : gateRz (-2 * thetaZero m₀) * projZero =
      Complex.exp (Complex.I * (thetaZero m₀ : ℂ)) • projZero := by
    rw [gateRz_mul_projZero]
    congr 2
    push_cast
    ring
  have hRz_one : gateRz (-2 * thetaZero m₀) * projOne =
      Complex.exp (-(Complex.I * (thetaZero m₀ : ℂ))) • projOne := by
    rw [gateRz_mul_projOne]
    congr 2
    push_cast
    ring
  have h0 : Complex.exp (Complex.I * (thetaZero m₀ : ℂ)) • rteOp H (sOne m₀ * Δτ) =
      NormedSpace.exp (Complex.I • approxAngleOp H m₀ Δτ) := by
    have h1 : rteOp H (sOne m₀ * Δτ) =
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
          (Matrix.diagonal fun j ↦
            Complex.exp ((-(Complex.I * ((sOne m₀ * Δτ : ℝ) : ℂ))) * (hH.eigenvalues j : ℂ))) := by
      have harg : -(Complex.I • ((sOne m₀ * Δτ) • H)) =
          (-(Complex.I * ((sOne m₀ * Δτ : ℝ) : ℂ))) • H := by
        ext i j; simp [Complex.real_smul, mul_assoc]
      unfold rteOp
      rw [harg]
      exact exp_smul_eq_conjStarAlgAut hH _
    have h2 : NormedSpace.exp (Complex.I • approxAngleOp H m₀ Δτ) =
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
          (Matrix.diagonal fun j ↦
            Complex.exp (Complex.I *
              ((thetaZero m₀ - sOne m₀ * Δτ * hH.eigenvalues j : ℝ) : ℂ))) := by
      have h1sm : Complex.I • approxAngleOp H m₀ Δτ =
          Complex.I • ((1 : ℝ) • cfc (fun ε : ℝ ↦ thetaZero m₀ - sOne m₀ * Δτ * ε) H) := by
        rw [one_smul, approxAngleOp_eq_cfc hH m₀ Δτ]
      rw [h1sm, exp_I_smul_cfc hH 1]
      simp
    rw [h1, h2, ← map_smul]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp [hab]
  have h1 : Complex.exp (-(Complex.I * (thetaZero m₀ : ℂ))) • (rteOp H (sOne m₀ * Δτ))ᴴ =
      NormedSpace.exp (-(Complex.I • approxAngleOp H m₀ Δτ)) := by
    have hrte : (rteOp H (sOne m₀ * Δτ))ᴴ =
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
          (Matrix.diagonal fun j ↦
            Complex.exp ((Complex.I * ((sOne m₀ * Δτ : ℝ) : ℂ)) * (hH.eigenvalues j : ℂ))) := by
      rw [rteOp_conjTranspose hH]
      have harg : Complex.I • ((sOne m₀ * Δτ) • H) =
          (Complex.I * ((sOne m₀ * Δτ : ℝ) : ℂ)) • H := by
        ext i j; simp [Complex.real_smul, mul_assoc]
      rw [harg]
      exact exp_smul_eq_conjStarAlgAut hH _
    have h2 : NormedSpace.exp (-(Complex.I • approxAngleOp H m₀ Δτ)) =
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
          (Matrix.diagonal fun j ↦
            Complex.exp (Complex.I *
              (((-1 : ℝ) * (thetaZero m₀ - sOne m₀ * Δτ * hH.eigenvalues j) : ℝ) : ℂ))) := by
      have h1sm : -(Complex.I • approxAngleOp H m₀ Δτ) =
          Complex.I • ((-1 : ℝ) • cfc (fun ε : ℝ ↦ thetaZero m₀ - sOne m₀ * Δτ * ε) H) := by
        rw [neg_one_smul, smul_neg, approxAngleOp_eq_cfc hH m₀ Δτ]
      rw [h1sm, exp_I_smul_cfc hH (-1)]
    rw [hrte, h2, ← map_smul]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp [hab]
  unfold approxCtrlOp
  rw [ctrlUnitary_eq, ctrlUnitary_eq, mul_add, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hRz_zero, hRz_one,
    kronecker_smul, kronecker_smul, ← smul_kronecker, ← smul_kronecker, h0, h1]

/-- `approxPiteCircuit H m₀ Δτ` equals `piteCircuitUnitary` with generator `approxAngleOp`. -/
theorem approxPiteCircuit_eq_piteCircuitUnitary {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (m₀ Δτ : ℝ) :
    approxPiteCircuit H m₀ Δτ =
      piteCircuitUnitary
        (NormedSpace.exp (Complex.I • approxAngleOp H m₀ Δτ))
        (NormedSpace.exp (-(Complex.I • approxAngleOp H m₀ Δτ))) := by
  unfold approxPiteCircuit
  rw [piteCircuitUnitary_eq, approxCtrlOp_eq_ctrlUnitary_exp hH m₀ Δτ]

/-- `approxPiteCircuit H m₀ Δτ` is unitary whenever `H` is Hermitian. -/
theorem approxPiteCircuit_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ Δτ : ℝ) :
    approxPiteCircuit H m₀ Δτ ∈ unitaryGroup (ι × Bool) ℂ := by
  rw [approxPiteCircuit_eq_piteCircuitUnitary hH m₀ Δτ]
  have hΦ := isHermitian_approxAngleOp hH m₀ Δτ
  exact piteCircuitUnitary_mem_unitaryGroup
    (exp_I_smul_mem_unitaryGroup hΦ) (exp_neg_I_smul_mem_unitaryGroup hΦ)

/-- Exact state produced by `C_PITE^(1)` immediately before ancilla measurement:
`((cos Φ₁ + sin Φ₁) / √2) |ψ⟩ ⊗ |0⟩ + ((cos Φ₁ - sin Φ₁) / √2) |ψ⟩ ⊗ |1⟩` where
`Φ₁ = θ₀ I - s₁ Δτ H`. -/
theorem approxPiteCircuit_apply {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m₀ Δτ : ℝ)
    (ψ : EuclideanSpace ℂ ι) :
    approxPiteCircuit H m₀ Δτ *ᵥ (prodState ψ (ket false)).ofLp =
      (prodState
        (WithLp.toLp 2
          (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (cfc Real.cos (approxAngleOp H m₀ Δτ) + cfc Real.sin (approxAngleOp H m₀ Δτ))) *ᵥ
            ψ.ofLp))
        (ket false) +
       prodState
        (WithLp.toLp 2
          (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (cfc Real.cos (approxAngleOp H m₀ Δτ) - cfc Real.sin (approxAngleOp H m₀ Δτ))) *ᵥ
            ψ.ofLp))
        (ket true)).ofLp := by
  rw [approxPiteCircuit_eq_piteCircuitUnitary hH m₀ Δτ]
  exact piteCircuitUnitary_exp_apply (isHermitian_approxAngleOp hH m₀ Δτ) ψ

/-! ### General `O(t²)` second-order Taylor remainder machinery -/

/-- Applying a bounded linear map preserves `=O[𝓝 0]`. -/
private lemma clm_isBigO {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F)
    {g : ℝ → E} {h : ℝ → ℝ} (hgh : g =O[𝓝 0] h) :
    (fun t ↦ T (g t)) =O[𝓝 0] h := by
  rw [Asymptotics.isBigO_iff] at hgh ⊢
  obtain ⟨c, hc⟩ := hgh
  refine ⟨‖T‖ * c, hc.mono fun t ht ↦ ?_⟩
  calc ‖T (g t)‖ ≤ ‖T‖ * ‖g t‖ := T.le_opNorm (g t)
    _ ≤ ‖T‖ * (c * ‖h t‖) := by gcongr
    _ = ‖T‖ * c * ‖h t‖ := by ring

/-- Elementary inequality `|sin u| ≤ |u|` for `u : ℝ`. -/
private lemma abs_sin_le_abs_real (u : ℝ) : |Real.sin u| ≤ |u| := by
  by_cases hu : u = 0
  · subst hu; simp
  · rcases lt_or_gt_of_ne hu with hlt | hgt
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
        Real.continuous_sin.continuousOn (fun x _ ↦ Real.hasDerivAt_sin x)
      have hne : (0 : ℝ) - u ≠ 0 := by linarith
      have h1 : Real.sin u = Real.cos c * u := by
        have h := (eq_div_iff hne).mp hc
        simp only [Real.sin_zero, zero_sub] at h
        linarith
      rw [h1, abs_mul]
      calc |Real.cos c| * |u| ≤ 1 * |u| := by gcongr; exact Real.abs_cos_le_one c
        _ = |u| := one_mul _
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hgt
        Real.continuous_sin.continuousOn (fun x _ ↦ Real.hasDerivAt_sin x)
      have hne : u - 0 ≠ 0 := by linarith
      have h1 : Real.sin u = Real.cos c * u := by
        have h := (eq_div_iff hne).mp hc
        simp only [Real.sin_zero, sub_zero] at h
        linarith
      rw [h1, abs_mul]
      calc |Real.cos c| * |u| ≤ 1 * |u| := by gcongr; exact Real.abs_cos_le_one c
        _ = |u| := one_mul _

/-- Elementary chord bound `‖e^{i x} - 1‖ ≤ |x|` for `x : ℝ`. -/
private lemma norm_exp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    rw [mul_comm Complex.I (x : ℂ), Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im,
      mul_zero, sub_zero, mul_one, add_zero, zero_add,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
    have htrig :
        (Real.cos x - 1) * (Real.cos x - 1) + Real.sin x * Real.sin x =
        4 * (Real.sin (x / 2)) ^ 2 := by
      have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
        have h := Real.cos_two_mul' (x / 2)
        have h2 : 2 * (x / 2) = x := by ring
        rw [h2] at h
        nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
      have hsc := Real.sin_sq_add_cos_sq x
      nlinarith [hc, hsc]
    rw [htrig]
    have hsin : |Real.sin (x / 2)| ≤ |x / 2| := abs_sin_le_abs_real (x / 2)
    have hsin2 : (Real.sin (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    linarith
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (x : ℂ)) - 1), abs_nonneg x]

/-- Second-order Taylor remainder lemma for `C²` real functions at `0`:
if `g` has first derivative `g'` and second derivative `g''` on `[-δ, δ]` (`δ > 0`) with `g''`
continuous on `[-δ, δ]`, then `g t - (g 0 + g' 0 * t) = O(t²)` as `t → 0`. -/
private lemma isBigO_sq_of_hasDerivAt_twice {g g' g'' : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ x ∈ Set.Icc (-δ) δ, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Icc (-δ) δ, HasDerivAt g' (g'' x) x)
    (hg'' : ContinuousOn g'' (Set.Icc (-δ) δ)) :
    (fun t : ℝ ↦ g t - (g 0 + g' 0 * t)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg''
  rw [Asymptotics.isBigO_iff]
  refine ⟨max M 0, Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun t ht ↦ ?_⟩⟩
  rw [Real.dist_eq, sub_zero] at ht
  have ht_mem : t ∈ Set.Icc (-δ) δ := by
    rw [Set.mem_Icc]; constructor <;> linarith [abs_lt.mp ht]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, by linarith⟩
  set h : ℝ → ℝ := fun x ↦ g x - (g 0 + g' 0 * x)
  have hh_deriv : ∀ x ∈ Set.Icc (-δ) δ, HasDerivAt h (g' x - g' 0) x := by
    intro x hx
    have hlin : HasDerivAt (fun x : ℝ ↦ g 0 + g' 0 * x) (0 + g' 0 * 1) x :=
      (hasDerivAt_const x (g 0)).fun_add ((hasDerivAt_id x).const_mul (g' 0))
    have hsub := (hg x hx).fun_sub hlin
    simpa [h] using hsub
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have hbound : |h t| ≤ max M 0 * t ^ 2 := by
      rcases lt_or_gt_of_ne ht0 with hlt | hgt
      · have hsub : Set.Icc t 0 ⊆ Set.Icc (-δ) δ :=
          Set.Icc_subset_Icc ht_mem.1 h0_mem.2
        have hcont : ContinuousOn h (Set.Icc t 0) :=
          fun x hx ↦ (hh_deriv x (hsub hx)).continuousAt.continuousWithinAt
        have hdiff : ∀ x ∈ Set.Ioo t 0, HasDerivAt h (g' x - g' 0) x :=
          fun x hx ↦ hh_deriv x (hsub (Set.Ioo_subset_Icc_self hx))
        obtain ⟨c₁, hc₁, hslope₁⟩ :=
          exists_hasDerivAt_eq_slope h (fun x ↦ g' x - g' 0) hlt hcont hdiff
        have hc₁_lt : c₁ < 0 := hc₁.2
        have hc₁_mem : c₁ ∈ Set.Icc (-δ) δ := hsub (Set.Ioo_subset_Icc_self hc₁)
        have hsub₂ : Set.Icc c₁ 0 ⊆ Set.Icc (-δ) δ := Set.Icc_subset_Icc hc₁_mem.1 h0_mem.2
        have hcont₂ : ContinuousOn g' (Set.Icc c₁ 0) :=
          fun x hx ↦ (hg' x (hsub₂ hx)).continuousAt.continuousWithinAt
        have hdiff₂ : ∀ x ∈ Set.Ioo c₁ 0, HasDerivAt g' (g'' x) x :=
          fun x hx ↦ hg' x (hsub₂ (Set.Ioo_subset_Icc_self hx))
        obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g' g'' hc₁_lt hcont₂ hdiff₂
        have hc₂_mem : c₂ ∈ Set.Icc (-δ) δ := hsub₂ (Set.Ioo_subset_Icc_self hc₂)
        have hM_c₂ : |g'' c₂| ≤ max M 0 :=
          (Real.norm_eq_abs _ ▸ hM c₂ hc₂_mem).trans (le_max_left M 0)
        have hht : h t = -(g' c₁ - g' 0) * (-t) := by
          have h0h : h 0 = 0 := by simp [h]
          have hne0 : (0 : ℝ) - t ≠ 0 := by linarith
          have h1 := (eq_div_iff hne0).mp hslope₁
          rw [h0h] at h1
          linarith
        have hgc : g' c₁ - g' 0 = -g'' c₂ * (-c₁) := by
          have hne0 : (0 : ℝ) - c₁ ≠ 0 := by linarith
          have h2 := (eq_div_iff hne0).mp hslope₂
          linarith
        have hc₁_le : |c₁| ≤ |t| := by
          rw [abs_of_neg hc₁_lt, abs_of_neg hlt]; linarith [hc₁.1]
        calc |h t| = |g'' c₂| * |c₁| * |t| := by
              rw [hht, hgc]; simp only [abs_mul, abs_neg]
          _ ≤ max M 0 * |t| * |t| := by gcongr
          _ = max M 0 * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
      · have hsub : Set.Icc 0 t ⊆ Set.Icc (-δ) δ :=
          Set.Icc_subset_Icc h0_mem.1 ht_mem.2
        have hcont : ContinuousOn h (Set.Icc 0 t) :=
          fun x hx ↦ (hh_deriv x (hsub hx)).continuousAt.continuousWithinAt
        have hdiff : ∀ x ∈ Set.Ioo 0 t, HasDerivAt h (g' x - g' 0) x :=
          fun x hx ↦ hh_deriv x (hsub (Set.Ioo_subset_Icc_self hx))
        obtain ⟨c₁, hc₁, hslope₁⟩ :=
          exists_hasDerivAt_eq_slope h (fun x ↦ g' x - g' 0) hgt hcont hdiff
        have hc₁_gt : 0 < c₁ := hc₁.1
        have hc₁_mem : c₁ ∈ Set.Icc (-δ) δ := hsub (Set.Ioo_subset_Icc_self hc₁)
        have hsub₂ : Set.Icc 0 c₁ ⊆ Set.Icc (-δ) δ := Set.Icc_subset_Icc h0_mem.1 hc₁_mem.2
        have hcont₂ : ContinuousOn g' (Set.Icc 0 c₁) :=
          fun x hx ↦ (hg' x (hsub₂ hx)).continuousAt.continuousWithinAt
        have hdiff₂ : ∀ x ∈ Set.Ioo 0 c₁, HasDerivAt g' (g'' x) x :=
          fun x hx ↦ hg' x (hsub₂ (Set.Ioo_subset_Icc_self hx))
        obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g' g'' hc₁_gt hcont₂ hdiff₂
        have hc₂_mem : c₂ ∈ Set.Icc (-δ) δ := hsub₂ (Set.Ioo_subset_Icc_self hc₂)
        have hM_c₂ : |g'' c₂| ≤ max M 0 :=
          (Real.norm_eq_abs _ ▸ hM c₂ hc₂_mem).trans (le_max_left M 0)
        have hht : h t = (g' c₁ - g' 0) * t := by
          have h0h : h 0 = 0 := by simp [h]
          have hne0 : t - 0 ≠ 0 := by linarith
          have h1 := (eq_div_iff hne0).mp hslope₁
          rw [h0h] at h1
          linarith
        have hgc : g' c₁ - g' 0 = g'' c₂ * c₁ := by
          have hne0 : c₁ - 0 ≠ 0 := by linarith
          have h2 := (eq_div_iff hne0).mp hslope₂
          linarith
        have hc₁_le : |c₁| ≤ |t| := by
          rw [abs_of_pos hc₁_gt, abs_of_pos hgt]; linarith [hc₁.2]
        calc |h t| = |g'' c₂| * |c₁| * |t| := by
              rw [hht, hgc]; simp only [abs_mul]
          _ ≤ max M 0 * |t| * |t| := by gcongr
          _ = max M 0 * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    simpa [h, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using hbound

/-- Lifting scalar `O(t²)` bounds on each eigenvalue to spectral matrices `U diag(f_j(t)) U†`. -/
private lemma isBigO_sq_conj_diagonal {U : unitaryGroup ι ℂ} {f : ι → ℝ → ℂ}
    (hf : ∀ j : ι, f j =O[𝓝 0] (fun t : ℝ ↦ t ^ 2)) :
    (fun t : ℝ ↦ Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
      (Matrix.diagonal fun j ↦ f j t)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  have hdecomp : ∀ t : ℝ,
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (Matrix.diagonal fun j ↦ f j t) =
      ∑ j : ι, f j t •
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (Matrix.single j j (1 : ℂ)) := by
    intro t
    have hdiag : Matrix.diagonal (fun j : ι ↦ f j t) =
        ∑ j : ι, f j t • Matrix.single j j (1 : ℂ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
      by_cases hab : a = b
      · subst hab
        rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single a]
        · simp
        · intro j _ hja
          simp [Matrix.of_apply, hja]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · rw [Matrix.diagonal_apply_ne _ hab]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hja : j = a
        · subst hja; simp [Matrix.of_apply, hab]
        · simp [Matrix.of_apply, hja]
    rw [hdiag, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
  simp_rw [hdecomp]
  have hterm : ∀ j : ι,
      (fun t : ℝ ↦ f j t •
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (Matrix.single j j (1 : ℂ))) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 2) := by
    intro j
    set C : Matrix ι ι ℂ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (Matrix.single j j (1 : ℂ))
    have h1 := hf j
    rw [Asymptotics.isBigO_iff] at h1 ⊢
    obtain ⟨c, hc⟩ := h1
    refine ⟨c * ‖C‖, hc.mono fun t ht ↦ ?_⟩
    rw [norm_smul]
    calc ‖f j t‖ * ‖C‖ ≤ (c * ‖t ^ 2‖) * ‖C‖ := by gcongr
      _ = c * ‖C‖ * ‖t ^ 2‖ := by ring
  have hsum :
      (∑ j : ι, fun t : ℝ ↦ f j t •
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (Matrix.single j j (1 : ℂ))) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 2) :=
    Asymptotics.IsBigO.sum fun j _ ↦ hterm j
  exact hsum.congr' (Filter.Eventually.of_forall fun t ↦ by simp [Finset.sum_apply])
    Filter.EventuallyEq.rfl

/-- Scalar `O(Δτ²)` expansion of `arcsin(m₀ e^{-ε Δτ}) - π/4` around `Δτ = 0`. -/
private lemma signedThetaScalar_exp_isBigO_sq {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1)
    (hne : m₀ ≠ 1 / Real.sqrt 2) (ε : ℝ) :
    (fun Δτ : ℝ ↦ signedThetaScalar (m₀ * Real.exp (-(Δτ * ε))) -
      (thetaZero m₀ - sOne m₀ * Δτ * ε)) =O[𝓝 0] (fun Δτ : ℝ ↦ Δτ ^ 2) := by
  let μ : ℝ → ℝ := fun t ↦ m₀ * Real.exp (-(t * ε))
  let g : ℝ → ℝ := fun t ↦ Real.arcsin (μ t) - Real.pi / 4
  let g' : ℝ → ℝ := fun t ↦ (-(ε * μ t)) / Real.sqrt (1 - (μ t) ^ 2)
  let g'' : ℝ → ℝ := fun t ↦
    (ε ^ 2 * μ t) / (Real.sqrt (1 - (μ t) ^ 2) ^ 3)
  have hμ_cont : Continuous μ :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)
  have hμ0 : μ 0 = m₀ := by simp [μ]
  have hev_lt1 : ∀ᶠ t in 𝓝 (0 : ℝ), μ t < 1 :=
    (hμ_cont.continuousAt.eventually (gt_mem_nhds (by rw [hμ0]; exact h1)))
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp hev_lt1
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hμ_bound : ∀ t ∈ Set.Icc (-(δ / 2)) (δ / 2), 0 < μ t ∧ μ t < 1 := by
    intro t ht
    refine ⟨mul_pos h0 (Real.exp_pos _), hδ_lt ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hμ_deriv : ∀ t : ℝ, HasDerivAt μ (-(ε * μ t)) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ ↦ -(x * ε)) (-ε) t := by
      have h := ((hasDerivAt_id t).mul_const ε).fun_neg
      simpa using h
    have hexp := hlin.exp.const_mul m₀
    convert hexp using 1
    dsimp only [μ]; ring
  have hg_deriv : ∀ t ∈ Set.Icc (-(δ / 2)) (δ / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have ⟨hp, hlt⟩ := hμ_bound t ht
    have hne1 : μ t ≠ 1 := ne_of_lt hlt
    have hnem1 : μ t ≠ -1 := by linarith
    have harcsin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (μ t) ^ 2)) (μ t) := by
      simpa using Real.hasDerivAt_arcsin hnem1 hne1
    have hcomp := (harcsin.comp t (hμ_deriv t)).fun_sub (hasDerivAt_const t (Real.pi / 4))
    have hval : 1 / Real.sqrt (1 - (μ t) ^ 2) * -(ε * μ t) - 0 = g' t := by
      dsimp only [g']; ring
    rw [hval] at hcomp
    exact hcomp
  have hg'_deriv : ∀ t ∈ Set.Icc (-(δ / 2)) (δ / 2), HasDerivAt g' (g'' t) t := by
    intro t ht
    have ⟨hp, hlt⟩ := hμ_bound t ht
    have hrad_pos : 0 < 1 - (μ t) ^ 2 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt (1 - (μ t) ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hsqrt_ne : Real.sqrt (1 - (μ t) ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
    have hnum : HasDerivAt (fun x : ℝ ↦ -(ε * μ x)) (ε ^ 2 * μ t) t := by
      have h1 := ((hμ_deriv t).const_mul ε).fun_neg
      convert h1 using 1
      ring
    have hrad : HasDerivAt (fun x : ℝ ↦ 1 - (μ x) ^ 2) (2 * ε * (μ t) ^ 2) t := by
      have hpow : HasDerivAt (fun x : ℝ ↦ (μ x) ^ 2) (2 * (μ t) ^ 1 * (-(ε * μ t))) t :=
        (hμ_deriv t).pow 2
      have hsub := (hasDerivAt_const t (1 : ℝ)).fun_sub hpow
      convert hsub using 1
      ring
    have hden : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - (μ x) ^ 2))
        (2 * ε * (μ t) ^ 2 / (2 * Real.sqrt (1 - (μ t) ^ 2))) t := by
      have hrpow := hrad.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hrad_pos))
      have heq_fn : (fun x : ℝ ↦ (1 - (μ x) ^ 2) ^ (1 / 2 : ℝ)) =
          (fun x : ℝ ↦ Real.sqrt (1 - (μ x) ^ 2)) := by
        ext x; exact (Real.sqrt_eq_rpow _).symm
      rw [heq_fn] at hrpow
      convert hrpow using 1
      have hpow_neg : (1 - (μ t) ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 - (μ t) ^ 2))⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hrad_pos.le,
          ← Real.sqrt_eq_rpow]
      rw [hpow_neg]
      field_simp [hsqrt_ne]
    have hq := hnum.fun_div hden hsqrt_ne
    convert hq using 1
    dsimp only [g'']
    have hsq : Real.sqrt (1 - (μ t) ^ 2) ^ 2 = 1 - (μ t) ^ 2 := Real.sq_sqrt hrad_pos.le
    field_simp [hsqrt_ne]
    nlinarith [hsq]
  have hg''_cont : ContinuousOn g'' (Set.Icc (-(δ / 2)) (δ / 2)) := by
    refine ContinuousOn.div (continuous_const.mul hμ_cont).continuousOn ?_ ?_
    · exact ((Real.continuous_sqrt.comp
        (continuous_const.sub (hμ_cont.pow 2))).pow 3).continuousOn
    · intro t ht
      have ⟨hp, hlt⟩ := hμ_bound t ht
      have hrad : 0 < 1 - (μ t) ^ 2 := by nlinarith
      exact pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr hrad))
  have hbig := isBigO_sq_of_hasDerivAt_twice hδ2 hg_deriv hg'_deriv hg''_cont
  have hg0 : g 0 = thetaZero m₀ := by
    simp only [g, hμ0]
    exact (thetaZero_eq_arcsin_sub h0 h1 hne).symm
  have hg'0 : g' 0 = -(sOne m₀ * ε) := by
    simp only [g', hμ0, sOne]
    ring
  refine hbig.congr' (Filter.Eventually.of_forall fun t ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  rw [hg0, hg'0, signedThetaScalar_eq]
  dsimp only [g, μ]
  ring

/-- Scalar `O(Δτ²)` expansion of `e^{±i (arcsin(m₀ e^{-ε Δτ}) - π/4)} - e^{±i (θ₀ - s₁ Δτ ε)}`. -/
private lemma exp_signedTheta_sub_approx_isBigO_sq {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1)
    (hne : m₀ ≠ 1 / Real.sqrt 2) (ε sgn : ℝ) :
    (fun Δτ : ℝ ↦
      Complex.exp (Complex.I * ((sgn * signedThetaScalar (m₀ * Real.exp (-(Δτ * ε))) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((sgn * (thetaZero m₀ - sOne m₀ * Δτ * ε) : ℝ) : ℂ)))
      =O[𝓝 0] (fun Δτ : ℝ ↦ Δτ ^ 2) := by
  have hbase := signedThetaScalar_exp_isBigO_sq h0 h1 hne ε
  rw [Asymptotics.isBigO_iff] at hbase ⊢
  obtain ⟨c, hc⟩ := hbase
  refine ⟨|sgn| * c, hc.mono fun Δτ hΔτ ↦ ?_⟩
  set a : ℝ := sgn * signedThetaScalar (m₀ * Real.exp (-(Δτ * ε)))
  set b : ℝ := sgn * (thetaZero m₀ - sOne m₀ * Δτ * ε)
  have hlip :
      ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
    have hfactor :
        Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfactor, norm_mul]
    have hunit : ‖Complex.exp (Complex.I * (b : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul]
    exact norm_exp_I_mul_sub_one_le (a - b)
  calc ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖
      ≤ |a - b| := hlip
    _ = |sgn| * |signedThetaScalar (m₀ * Real.exp (-(Δτ * ε))) -
          (thetaZero m₀ - sOne m₀ * Δτ * ε)| := by
        rw [show a - b = sgn * (signedThetaScalar (m₀ * Real.exp (-(Δτ * ε))) -
          (thetaZero m₀ - sOne m₀ * Δτ * ε)) by dsimp only [a, b]; ring, abs_mul]
    _ ≤ |sgn| * (c * ‖Δτ ^ 2‖) := by
        gcongr
        simpa [Real.norm_eq_abs] using hΔτ
    _ = |sgn| * c * ‖Δτ ^ 2‖ := by ring

/-- Locally near `Δτ = 0`, `κ • Θ(Δτ) = Θ_signed(Δτ)` whenever `m₀ ∈ (0, 1) \ {1/√2}`. -/
private lemma kappa_smul_thetaOp_eventuallyEq_signed {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1) (hne : m₀ ≠ 1 / Real.sqrt 2) :
    (fun Δτ : ℝ ↦ kappa m₀ • thetaOp H m₀ Δτ) =ᶠ[𝓝 0]
      (fun Δτ : ℝ ↦ signedThetaOp H m₀ Δτ) := by
  have hcont_i : ∀ i : ι, Continuous (fun Δτ : ℝ ↦ m₀ * Real.exp (-(Δτ * hH.eigenvalues i))) :=
    fun i ↦ continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.mul continuous_const).neg)
  have hcond_i : ∀ i : ι, ∀ᶠ Δτ in 𝓝 (0 : ℝ),
      let μ := m₀ * Real.exp (-(Δτ * hH.eigenvalues i))
      0 ≤ μ ∧ μ ≤ 1 ∧ 0 ≤ kappa m₀ * (μ - Real.sqrt (1 - μ ^ 2)) := by
    intro i
    have hlt1 : ∀ᶠ Δτ in 𝓝 (0 : ℝ), m₀ * Real.exp (-(Δτ * hH.eigenvalues i)) < 1 :=
      (hcont_i i).continuousAt.eventually (gt_mem_nhds (by simpa using h1))
    have hside_ev : ∀ᶠ Δτ in 𝓝 (0 : ℝ),
        0 < kappa m₀ * (m₀ * Real.exp (-(Δτ * hH.eigenvalues i)) -
          Real.sqrt (1 - (m₀ * Real.exp (-(Δτ * hH.eigenvalues i))) ^ 2)) := by
      have hcs : Continuous (fun Δτ : ℝ ↦
          kappa m₀ * (m₀ * Real.exp (-(Δτ * hH.eigenvalues i)) -
            Real.sqrt (1 - (m₀ * Real.exp (-(Δτ * hH.eigenvalues i))) ^ 2))) :=
        continuous_const.mul ((hcont_i i).sub
          (Real.continuous_sqrt.comp (continuous_const.sub ((hcont_i i).pow 2))))
      refine hcs.continuousAt.eventually (lt_mem_nhds ?_)
      simpa using kappa_mul_sub_sqrt_pos h0 hne
    filter_upwards [hlt1, hside_ev] with Δτ hlt hsd
    exact ⟨mul_nonneg h0.le (Real.exp_pos _).le, hlt.le, hsd.le⟩
  filter_upwards [Filter.eventually_all.mpr hcond_i] with Δτ hΔτ
  symm
  refine signedThetaOp_eq_kappa_smul_thetaOp hH m₀ Δτ fun μ hμ ↦ ?_
  rw [iteOp_eq_cfc hH m₀ Δτ,
    cfc_map_spectrum (R := ℝ) (a := H) (ha := hH.isSelfAdjoint)
      (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)] at hμ
  rcases hμ with ⟨ε, hε, rfl⟩
  rw [hH.spectrum_real_eq_range_eigenvalues] at hε
  rcases hε with ⟨i, rfl⟩
  exact hΔτ i

/-- **First-order Taylor expansion of `κ Θ`** (Section 2.1.2, lines 373–382):
For any Hermitian `H` and `m₀ ∈ (0, 1) \ {1/√2}`,
`κ Θ(Δτ) - (θ₀ I - s₁ Δτ H) = O(Δτ²)` as `Δτ → 0`. -/
theorem kappa_thetaOp_isBigO_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {m₀ : ℝ}
    (h0 : 0 < m₀) (h1 : m₀ < 1) (hne : m₀ ≠ 1 / Real.sqrt 2) :
    (fun Δτ : ℝ ↦ kappa m₀ • thetaOp H m₀ Δτ - approxAngleOp H m₀ Δτ) =O[𝓝 0]
      (fun Δτ : ℝ ↦ Δτ ^ 2) := by
  have hev_eq := kappa_smul_thetaOp_eventuallyEq_signed hH h0 h1 hne
  have hmain : (fun Δτ : ℝ ↦ signedThetaOp H m₀ Δτ - approxAngleOp H m₀ Δτ) =O[𝓝 0]
      (fun Δτ : ℝ ↦ Δτ ^ 2) := by
    have hdiff : ∀ Δτ : ℝ,
        signedThetaOp H m₀ Δτ - approxAngleOp H m₀ Δτ =
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
          (Matrix.diagonal fun j ↦
            ((signedThetaScalar (m₀ * Real.exp (-(Δτ * hH.eigenvalues j))) -
              (thetaZero m₀ - sOne m₀ * Δτ * hH.eigenvalues j) : ℝ) : ℂ)) := by
      intro Δτ
      have hHsa : IsSelfAdjoint H := hH
      have h1eq : signedThetaOp H m₀ Δτ =
          cfc (fun ε : ℝ ↦ signedThetaScalar (m₀ * Real.exp (-(Δτ * ε)))) H := by
        rw [signedThetaOp_eq, iteOp_eq_cfc hH m₀ Δτ,
          ← cfc_comp (g := signedThetaScalar) (f := fun ε : ℝ ↦ m₀ * Real.exp (-(Δτ * ε))) H
            (hg := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)
            (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
        rfl
      rw [h1eq, approxAngleOp_eq_cfc hH m₀ Δτ, hH.cfc_eq, hH.cfc_eq,
        Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, ← map_sub]
      congr 1
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    simp_rw [hdiff]
    refine isBigO_sq_conj_diagonal fun j ↦ ?_
    have hreal := signedThetaScalar_exp_isBigO_sq h0 h1 hne (hH.eigenvalues j)
    rw [Asymptotics.isBigO_iff] at hreal ⊢
    obtain ⟨c, hc⟩ := hreal
    exact ⟨c, hc.mono fun Δτ h ↦ by rw [Complex.norm_real]; exact h⟩
  exact hmain.congr' (hev_eq.mono fun Δτ h ↦ by simp [h]) Filter.EventuallyEq.rfl

/-- **Eq. (4) (`C_ITE_is_approximate_C_ITE_1`, lines 396–425)**:
The exact controlled evolution `e^{iκΘ} ⊗ |0⟩⟨0| + e^{-iκΘ} ⊗ |1⟩⟨1|` agrees with the
approximate controlled-RTE block `(I ⊗ R_z(-2θ₀))(U_RTE(s₁Δτ) ⊗ |0⟩⟨0| + U_RTE(s₁Δτ)† ⊗ |1⟩⟨1|)`
up to `O(Δτ²)` as `Δτ → 0`. -/
theorem ctrl_exact_vs_approx_isBigO_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {m₀ : ℝ}
    (h0 : 0 < m₀) (h1 : m₀ < 1) (hne : m₀ ≠ 1 / Real.sqrt 2) :
    (fun Δτ : ℝ ↦
      ctrlUnitary
        (NormedSpace.exp (Complex.I • (kappa m₀ • thetaOp H m₀ Δτ)))
        (NormedSpace.exp (-(Complex.I • (kappa m₀ • thetaOp H m₀ Δτ)))) -
      approxCtrlOp H m₀ Δτ) =O[𝓝 0] (fun Δτ : ℝ ↦ Δτ ^ 2) := by
  have hev_eq := kappa_smul_thetaOp_eventuallyEq_signed hH h0 h1 hne
  have hbranch : ∀ sgn : ℝ,
      (fun Δτ : ℝ ↦
        NormedSpace.exp (Complex.I • (sgn • signedThetaOp H m₀ Δτ)) -
        NormedSpace.exp (Complex.I • (sgn • approxAngleOp H m₀ Δτ))) =O[𝓝 0]
      (fun Δτ : ℝ ↦ Δτ ^ 2) := by
    intro sgn
    have hdiag_eq : ∀ Δτ : ℝ,
        NormedSpace.exp (Complex.I • (sgn • signedThetaOp H m₀ Δτ)) -
        NormedSpace.exp (Complex.I • (sgn • approxAngleOp H m₀ Δτ)) =
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
          (Matrix.diagonal fun j ↦
            Complex.exp (Complex.I *
              ((sgn * signedThetaScalar (m₀ * Real.exp (-(Δτ * hH.eigenvalues j))) : ℝ) : ℂ)) -
            Complex.exp (Complex.I *
              ((sgn * (thetaZero m₀ - sOne m₀ * Δτ * hH.eigenvalues j) : ℝ) : ℂ))) := by
      intro Δτ
      have hHsa : IsSelfAdjoint H := hH
      have h1eq : signedThetaOp H m₀ Δτ =
          cfc (fun ε : ℝ ↦ signedThetaScalar (m₀ * Real.exp (-(Δτ * ε)))) H := by
        rw [signedThetaOp_eq, iteOp_eq_cfc hH m₀ Δτ,
          ← cfc_comp (g := signedThetaScalar) (f := fun ε : ℝ ↦ m₀ * Real.exp (-(Δτ * ε))) H
            (hg := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)
            (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
        rfl
      rw [h1eq, approxAngleOp_eq_cfc hH m₀ Δτ, exp_I_smul_cfc hH sgn, exp_I_smul_cfc hH sgn,
        ← map_sub]
      congr 1
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    simp_rw [hdiag_eq]
    exact isBigO_sq_conj_diagonal fun j ↦
      exp_signedTheta_sub_approx_isBigO_sq h0 h1 hne (hH.eigenvalues j) sgn
  have hpos := hbranch 1
  have hneg := hbranch (-1)
  have hkron_bigO : ∀ {g : ℝ → Matrix ι ι ℂ} (B : Matrix Bool Bool ℂ),
      g =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) → (fun t : ℝ ↦ g t ⊗ₖ B) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    intro g B hg
    let L : Matrix ι ι ℂ →ₗ[ℂ] Matrix (ι × Bool) (ι × Bool) ℂ :=
      { toFun := fun A ↦ A ⊗ₖ B
        map_add' := fun A₁ A₂ ↦ Matrix.add_kronecker A₁ A₂ B
        map_smul' := fun c A ↦ Matrix.smul_kronecker c A B }
    exact clm_isBigO (LinearMap.toContinuousLinearMap L) hg
  have hsum : (fun Δτ : ℝ ↦
      (NormedSpace.exp (Complex.I • signedThetaOp H m₀ Δτ) -
       NormedSpace.exp (Complex.I • approxAngleOp H m₀ Δτ)) ⊗ₖ projZero +
      (NormedSpace.exp (-(Complex.I • signedThetaOp H m₀ Δτ)) -
       NormedSpace.exp (-(Complex.I • approxAngleOp H m₀ Δτ))) ⊗ₖ projOne)
      =O[𝓝 0] (fun Δτ : ℝ ↦ Δτ ^ 2) := by
    refine Asymptotics.IsBigO.add (hkron_bigO projZero ?_) (hkron_bigO projOne ?_)
    · simpa using hpos
    · exact hneg.congr' (Filter.Eventually.of_forall fun Δτ ↦ by
        simp [smul_neg]) Filter.EventuallyEq.rfl
  refine hsum.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hev_eq] with Δτ hΔτ
  rw [hΔτ, approxCtrlOp_eq_ctrlUnitary_exp hH m₀ Δτ, ctrlUnitary_sub]

/-- **Eq. (5) (`whole_state_before_measurement_tau_1`, lines 442–461)**:
The state produced by `C_PITE^(1)` immediately before measurement satisfies
`C_PITE^(1) (|ψ⟩ ⊗ |0⟩) = m₀ (1 - H Δτ)|ψ⟩ ⊗ |0⟩ + (√(1 - m₀²) + (m₀² / √(1 - m₀²)) H Δτ)|ψ⟩ ⊗ |1⟩
  + O(Δτ²)` as `Δτ → 0`. -/
theorem approxPiteCircuit_state_isBigO_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {m₀ : ℝ}
    (h0 : 0 < m₀) (h1 : m₀ < 1) (hne : m₀ ≠ 1 / Real.sqrt 2) (ψ : EuclideanSpace ℂ ι) :
    (fun Δτ : ℝ ↦
      (WithLp.toLp 2 (approxPiteCircuit H m₀ Δτ *ᵥ (prodState ψ (ket false)).ofLp) :
        EuclideanSpace ℂ (ι × Bool)) -
      (prodState
        (WithLp.toLp 2 ((((m₀ : ℂ) • ((1 : Matrix ι ι ℂ) - (Δτ : ℂ) • H)) *ᵥ ψ.ofLp)))
        (ket false) +
       prodState
        (WithLp.toLp 2 (((((Real.sqrt (1 - m₀ ^ 2) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
          (((m₀ ^ 2 / Real.sqrt (1 - m₀ ^ 2) * Δτ : ℝ) : ℂ) • H)) *ᵥ ψ.ofLp)))
        (ket true))) =O[𝓝 0] (fun Δτ : ℝ ↦ Δτ ^ 2) := by
  have hscalar0 : ∀ ε : ℝ,
      (fun Δτ : ℝ ↦
        ((Real.cos (thetaZero m₀ - sOne m₀ * Δτ * ε) +
          Real.sin (thetaZero m₀ - sOne m₀ * Δτ * ε)) / Real.sqrt 2) -
        m₀ * (1 - Δτ * ε)) =O[𝓝 0] (fun Δτ : ℝ ↦ Δτ ^ 2) := by
    intro ε
    let a : ℝ := sOne m₀ * ε
    let g : ℝ → ℝ := fun t ↦
      (Real.cos (thetaZero m₀ - a * t) + Real.sin (thetaZero m₀ - a * t)) / Real.sqrt 2
    let g' : ℝ → ℝ := fun t ↦
      (-a * (-Real.sin (thetaZero m₀ - a * t) + Real.cos (thetaZero m₀ - a * t))) / Real.sqrt 2
    let g'' : ℝ → ℝ := fun t ↦ -(a ^ 2) * g t
    have hu : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ thetaZero m₀ - a * x) (-a) t := fun t ↦ by
      simpa using (hasDerivAt_const t (thetaZero m₀)).fun_sub ((hasDerivAt_id t).const_mul a)
    have hg_deriv : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t _
      have hcs := ((hu t).cos.fun_add (hu t).sin).div_const (Real.sqrt 2)
      convert hcs using 1
      dsimp only [g']; ring
    have hg'_deriv : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g' (g'' t) t := by
      intro t _
      have h2 := (((hu t).sin.fun_neg.fun_add (hu t).cos).const_mul (-a)).div_const (Real.sqrt 2)
      convert h2 using 1
      dsimp only [g'', g]; ring
    have hg''_cont : ContinuousOn g'' (Set.Icc (-1 : ℝ) 1) := by
      unfold g'' g
      fun_prop
    have hbig := isBigO_sq_of_hasDerivAt_twice (by norm_num : (0 : ℝ) < 1)
      hg_deriv hg'_deriv hg''_cont
    have hg0 : g 0 = m₀ := by
      simp only [g, mul_zero, sub_zero]
      exact cos_add_sin_thetaZero_div_sqrt_two h0 h1 hne
    have hg'0 : g' 0 = -(m₀ * ε) := by
      simp only [g', mul_zero, sub_zero]
      have hsub := cos_sub_sin_thetaZero_div_sqrt_two h0 h1 hne
      have hsq : Real.sqrt (1 - m₀ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
      have ha : a = (m₀ / Real.sqrt (1 - m₀ ^ 2)) * ε := rfl
      calc (-a * (-Real.sin (thetaZero m₀) + Real.cos (thetaZero m₀))) / Real.sqrt 2
          = -a * ((Real.cos (thetaZero m₀) - Real.sin (thetaZero m₀)) / Real.sqrt 2) := by ring
        _ = -a * Real.sqrt (1 - m₀ ^ 2) := by rw [hsub]
        _ = -(m₀ * ε) := by rw [ha]; field_simp [hsq]
    refine hbig.congr' (Filter.Eventually.of_forall fun Δτ ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only
    rw [hg0, hg'0]
    dsimp only [g, a]
    have hmul : sOne m₀ * ε * Δτ = sOne m₀ * Δτ * ε := by ring
    rw [hmul]
    ring
  have hscalar1 : ∀ ε : ℝ,
      (fun Δτ : ℝ ↦
        ((Real.cos (thetaZero m₀ - sOne m₀ * Δτ * ε) -
          Real.sin (thetaZero m₀ - sOne m₀ * Δτ * ε)) / Real.sqrt 2) -
        (Real.sqrt (1 - m₀ ^ 2) + (m₀ ^ 2 / Real.sqrt (1 - m₀ ^ 2)) * Δτ * ε)) =O[𝓝 0]
      (fun Δτ : ℝ ↦ Δτ ^ 2) := by
    intro ε
    let a : ℝ := sOne m₀ * ε
    let g : ℝ → ℝ := fun t ↦
      (Real.cos (thetaZero m₀ - a * t) - Real.sin (thetaZero m₀ - a * t)) / Real.sqrt 2
    let g' : ℝ → ℝ := fun t ↦
      (a * (Real.sin (thetaZero m₀ - a * t) + Real.cos (thetaZero m₀ - a * t))) / Real.sqrt 2
    let g'' : ℝ → ℝ := fun t ↦ -(a ^ 2) * g t
    have hu : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ thetaZero m₀ - a * x) (-a) t := fun t ↦ by
      simpa using (hasDerivAt_const t (thetaZero m₀)).fun_sub ((hasDerivAt_id t).const_mul a)
    have hg_deriv : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t _
      have hcs := ((hu t).cos.fun_sub (hu t).sin).div_const (Real.sqrt 2)
      convert hcs using 1
      dsimp only [g']; ring
    have hg'_deriv : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g' (g'' t) t := by
      intro t _
      have h2 := (((hu t).sin.fun_add (hu t).cos).const_mul a).div_const (Real.sqrt 2)
      convert h2 using 1
      dsimp only [g'', g]; ring
    have hg''_cont : ContinuousOn g'' (Set.Icc (-1 : ℝ) 1) := by
      unfold g'' g
      fun_prop
    have hbig := isBigO_sq_of_hasDerivAt_twice (by norm_num : (0 : ℝ) < 1)
      hg_deriv hg'_deriv hg''_cont
    have hg0 : g 0 = Real.sqrt (1 - m₀ ^ 2) := by
      simp only [g, mul_zero, sub_zero]
      exact cos_sub_sin_thetaZero_div_sqrt_two h0 h1 hne
    have hg'0 : g' 0 = (m₀ ^ 2 / Real.sqrt (1 - m₀ ^ 2)) * ε := by
      simp only [g', mul_zero, sub_zero]
      have hadd := cos_add_sin_thetaZero_div_sqrt_two h0 h1 hne
      have ha : a = (m₀ / Real.sqrt (1 - m₀ ^ 2)) * ε := rfl
      calc (a * (Real.sin (thetaZero m₀) + Real.cos (thetaZero m₀))) / Real.sqrt 2
          = a * ((Real.cos (thetaZero m₀) + Real.sin (thetaZero m₀)) / Real.sqrt 2) := by ring
        _ = a * m₀ := by rw [hadd]
        _ = (m₀ ^ 2 / Real.sqrt (1 - m₀ ^ 2)) * ε := by rw [ha]; ring
    refine hbig.congr' (Filter.Eventually.of_forall fun Δτ ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only
    rw [hg0, hg'0]
    dsimp only [g, a]
    have hmul : sOne m₀ * ε * Δτ = sOne m₀ * Δτ * ε := by ring
    rw [hmul]
    ring
  have hmat0 :
      (fun Δτ : ℝ ↦
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (cfc Real.cos (approxAngleOp H m₀ Δτ) + cfc Real.sin (approxAngleOp H m₀ Δτ)) -
        (m₀ : ℂ) • ((1 : Matrix ι ι ℂ) - (Δτ : ℂ) • H)) =O[𝓝 0] (fun Δτ : ℝ ↦ Δτ ^ 2) := by
    have hdecomp : ∀ Δτ : ℝ,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (cfc Real.cos (approxAngleOp H m₀ Δτ) + cfc Real.sin (approxAngleOp H m₀ Δτ)) -
        (m₀ : ℂ) • ((1 : Matrix ι ι ℂ) - (Δτ : ℂ) • H) =
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
          (Matrix.diagonal fun j ↦
            (((Real.cos (thetaZero m₀ - sOne m₀ * Δτ * hH.eigenvalues j) +
               Real.sin (thetaZero m₀ - sOne m₀ * Δτ * hH.eigenvalues j)) / Real.sqrt 2 -
              m₀ * (1 - Δτ * hH.eigenvalues j) : ℝ) : ℂ)) := by
      intro Δτ
      have hHsa : IsSelfAdjoint H := hH
      have hcos : cfc Real.cos (approxAngleOp H m₀ Δτ) =
          cfc (fun ε : ℝ ↦ Real.cos (thetaZero m₀ - sOne m₀ * Δτ * ε)) H := by
        rw [approxAngleOp_eq_cfc hH m₀ Δτ,
          ← cfc_comp (g := Real.cos) (f := fun ε : ℝ ↦ thetaZero m₀ - sOne m₀ * Δτ * ε) H
            (hg := Real.continuous_cos.continuousOn)
            (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
        rfl
      have hsin : cfc Real.sin (approxAngleOp H m₀ Δτ) =
          cfc (fun ε : ℝ ↦ Real.sin (thetaZero m₀ - sOne m₀ * Δτ * ε)) H := by
        rw [approxAngleOp_eq_cfc hH m₀ Δτ,
          ← cfc_comp (g := Real.sin) (f := fun ε : ℝ ↦ thetaZero m₀ - sOne m₀ * Δτ * ε) H
            (hg := Real.continuous_sin.continuousOn)
            (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
        rfl
      have hlin : (m₀ : ℂ) • ((1 : Matrix ι ι ℂ) - (Δτ : ℂ) • H) =
          cfc (fun ε : ℝ ↦ m₀ * (1 - Δτ * ε)) H := by
        rw [cfc_const_mul m₀ (fun ε : ℝ ↦ 1 - Δτ * ε) H
          (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology),
          cfc_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun ε : ℝ ↦ Δτ * ε) H
            (hf := continuousOn_const)
            (hg := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology),
          cfc_const (1 : ℝ) H, Algebra.algebraMap_eq_smul_one, one_smul,
          cfc_const_mul Δτ (fun ε : ℝ ↦ ε) H (hf := continuousOn_id), cfc_id' ℝ H]
        ext i j; simp [Complex.real_smul]
      rw [hcos, hsin, hlin, hH.cfc_eq, hH.cfc_eq, hH.cfc_eq,
        Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
        ← map_add, ← map_smul, ← map_sub]
      congr 1
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
          smul_eq_mul, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        push_cast; ring
      · simp [hab]
    simp_rw [hdecomp]
    refine isBigO_sq_conj_diagonal fun j ↦ ?_
    have hr := hscalar0 (hH.eigenvalues j)
    rw [Asymptotics.isBigO_iff] at hr ⊢
    obtain ⟨c, hc⟩ := hr
    exact ⟨c, hc.mono fun Δτ h ↦ by rw [Complex.norm_real]; exact h⟩
  have hmat1 :
      (fun Δτ : ℝ ↦
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (cfc Real.cos (approxAngleOp H m₀ Δτ) - cfc Real.sin (approxAngleOp H m₀ Δτ)) -
        ((((Real.sqrt (1 - m₀ ^ 2) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
          (((m₀ ^ 2 / Real.sqrt (1 - m₀ ^ 2) * Δτ : ℝ) : ℂ) • H)))) =O[𝓝 0]
      (fun Δτ : ℝ ↦ Δτ ^ 2) := by
    have hdecomp : ∀ Δτ : ℝ,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (cfc Real.cos (approxAngleOp H m₀ Δτ) - cfc Real.sin (approxAngleOp H m₀ Δτ)) -
        ((((Real.sqrt (1 - m₀ ^ 2) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
          (((m₀ ^ 2 / Real.sqrt (1 - m₀ ^ 2) * Δτ : ℝ) : ℂ) • H))) =
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary
          (Matrix.diagonal fun j ↦
            (((Real.cos (thetaZero m₀ - sOne m₀ * Δτ * hH.eigenvalues j) -
               Real.sin (thetaZero m₀ - sOne m₀ * Δτ * hH.eigenvalues j)) / Real.sqrt 2 -
              (Real.sqrt (1 - m₀ ^ 2) +
                (m₀ ^ 2 / Real.sqrt (1 - m₀ ^ 2)) * Δτ * hH.eigenvalues j) : ℝ) : ℂ)) := by
      intro Δτ
      have hHsa : IsSelfAdjoint H := hH
      have hcos : cfc Real.cos (approxAngleOp H m₀ Δτ) =
          cfc (fun ε : ℝ ↦ Real.cos (thetaZero m₀ - sOne m₀ * Δτ * ε)) H := by
        rw [approxAngleOp_eq_cfc hH m₀ Δτ,
          ← cfc_comp (g := Real.cos) (f := fun ε : ℝ ↦ thetaZero m₀ - sOne m₀ * Δτ * ε) H
            (hg := Real.continuous_cos.continuousOn)
            (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
        rfl
      have hsin : cfc Real.sin (approxAngleOp H m₀ Δτ) =
          cfc (fun ε : ℝ ↦ Real.sin (thetaZero m₀ - sOne m₀ * Δτ * ε)) H := by
        rw [approxAngleOp_eq_cfc hH m₀ Δτ,
          ← cfc_comp (g := Real.sin) (f := fun ε : ℝ ↦ thetaZero m₀ - sOne m₀ * Δτ * ε) H
            (hg := Real.continuous_sin.continuousOn)
            (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
        rfl
      have hlin : (((Real.sqrt (1 - m₀ ^ 2) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
            (((m₀ ^ 2 / Real.sqrt (1 - m₀ ^ 2) * Δτ : ℝ) : ℂ) • H)) =
          cfc (fun ε : ℝ ↦ Real.sqrt (1 - m₀ ^ 2) +
            (m₀ ^ 2 / Real.sqrt (1 - m₀ ^ 2)) * Δτ * ε) H := by
        rw [cfc_add (f := fun _ : ℝ ↦ Real.sqrt (1 - m₀ ^ 2))
            (g := fun ε : ℝ ↦ (m₀ ^ 2 / Real.sqrt (1 - m₀ ^ 2)) * Δτ * ε) H
            (hf := continuousOn_const)
            (hg := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology),
          cfc_const (Real.sqrt (1 - m₀ ^ 2)) H, Algebra.algebraMap_eq_smul_one,
          cfc_const_mul ((m₀ ^ 2 / Real.sqrt (1 - m₀ ^ 2)) * Δτ) (fun ε : ℝ ↦ ε) H
            (hf := continuousOn_id), cfc_id' ℝ H]
        ext i j; simp [Complex.real_smul]
      rw [hcos, hsin, hlin, hH.cfc_eq, hH.cfc_eq, hH.cfc_eq,
        Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
        ← map_sub, ← map_smul, ← map_sub]
      congr 1
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          smul_eq_mul, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        push_cast; ring
      · simp [hab]
    simp_rw [hdecomp]
    refine isBigO_sq_conj_diagonal fun j ↦ ?_
    have hr := hscalar1 (hH.eigenvalues j)
    rw [Asymptotics.isBigO_iff] at hr ⊢
    obtain ⟨c, hc⟩ := hr
    exact ⟨c, hc.mono fun Δτ h ↦ by rw [Complex.norm_real]; exact h⟩
  let L0 : Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × Bool) :=
    { toFun := fun A ↦ prodState (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) (ket false)
      map_add' := fun A B ↦ by
        ext ⟨i, b⟩; cases b <;> simp [prodState_apply, ket_apply, Matrix.add_mulVec]
      map_smul' := fun c A ↦ by
        ext ⟨i, b⟩; simp [prodState_apply, Matrix.smul_mulVec] }
  let L1 : Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × Bool) :=
    { toFun := fun A ↦ prodState (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) (ket true)
      map_add' := fun A B ↦ by
        ext ⟨i, b⟩; cases b <;> simp [prodState_apply, ket_apply, Matrix.add_mulVec]
      map_smul' := fun c A ↦ by
        ext ⟨i, b⟩; simp [prodState_apply, Matrix.smul_mulVec] }
  have hL0 := clm_isBigO (LinearMap.toContinuousLinearMap L0) hmat0
  have hL1 := clm_isBigO (LinearMap.toContinuousLinearMap L1) hmat1
  have hcomb := hL0.add hL1
  refine hcomb.congr' (Filter.Eventually.of_forall fun Δτ ↦ ?_) Filter.EventuallyEq.rfl
  ext ⟨i, b⟩
  have happ := approxPiteCircuit_apply hH m₀ Δτ ψ
  have h1 := congrFun happ (i, b)
  simp only [PiLp.add_apply, PiLp.sub_apply, L0, L1,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_toContinuousLinearMap',
    prodState_apply, Matrix.sub_mulVec, Pi.sub_apply] at h1 ⊢
  rw [h1]
  ring

/-- Consistency between `C_PITE^(1)` and exact `C_PITE` to `O(Δτ²)` as `Δτ → 0`
(Section 2.1.2, lines 435–461). -/
theorem approxPiteCircuit_sub_exact_isBigO_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {m₀ : ℝ}
    (h0 : 0 < m₀) (h1 : m₀ < 1) (hne : m₀ ≠ 1 / Real.sqrt 2) :
    (fun Δτ : ℝ ↦ exactPiteCircuit H m₀ Δτ - approxPiteCircuit H m₀ Δτ) =O[𝓝 0]
      (fun Δτ : ℝ ↦ Δτ ^ 2) := by
  let L : Matrix (ι × Bool) (ι × Bool) ℂ →ₗ[ℂ] Matrix (ι × Bool) (ι × Bool) ℂ :=
    { toFun := fun X ↦
        ((1 : Matrix ι ι ℂ) ⊗ₖ gateWᴴ) * X * ((1 : Matrix ι ι ℂ) ⊗ₖ (gateW * Gate.hadamardMatrix))
      map_add' := fun A B ↦ by rw [mul_add, add_mul]
      map_smul' := fun c A ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  have hbase := ctrl_exact_vs_approx_isBigO_sq hH h0 h1 hne
  have hL := clm_isBigO (LinearMap.toContinuousLinearMap L) hbase
  refine hL.congr' (Filter.Eventually.of_forall fun Δτ ↦ ?_) Filter.EventuallyEq.rfl
  simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    exactPiteCircuit_eq, piteCircuitUnitary_eq, approxPiteCircuit, mul_sub, sub_mul]

/-- Any symmetry `P` commuting with `H` commutes with the approximate PITE success and failure
operators `(cos Φ₁ ± sin Φ₁) / √2`. -/
theorem approxPite_commute_of_commute {H P : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hcomm : Commute P H) (m₀ Δτ : ℝ) :
    Commute P (cfc Real.cos (approxAngleOp H m₀ Δτ) + cfc Real.sin (approxAngleOp H m₀ Δτ)) ∧
    Commute P (cfc Real.cos (approxAngleOp H m₀ Δτ) - cfc Real.sin (approxAngleOp H m₀ Δτ)) := by
  have hHsa : IsSelfAdjoint H := hH
  have hcomm_cfc : ∀ f : ℝ → ℝ, Commute P (cfc f (approxAngleOp H m₀ Δτ)) := by
    intro f
    have hcomp : cfc f (approxAngleOp H m₀ Δτ) =
        cfc (fun ε : ℝ ↦ f (thetaZero m₀ - sOne m₀ * Δτ * ε)) H := by
      rw [approxAngleOp_eq_cfc hH m₀ Δτ,
        ← cfc_comp (g := f) (f := fun ε : ℝ ↦ thetaZero m₀ - sOne m₀ * Δτ * ε) H
          (hg := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)
          (hf := continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology)]
      rfl
    rw [hcomp]
    exact (hHsa.commute_cfc hcomm.symm _).symm
  exact ⟨(hcomm_cfc Real.cos).add_right (hcomm_cfc Real.sin),
    (hcomm_cfc Real.cos).sub_right (hcomm_cfc Real.sin)⟩

end ApproxCircuit

end Papers.arxiv_2111_12471

end
