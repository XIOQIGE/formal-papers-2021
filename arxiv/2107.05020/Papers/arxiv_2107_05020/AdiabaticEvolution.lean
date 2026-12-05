module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjing Cui, Yifeng Xiong, Soon Xin Ng,
   Lajos Hanzo, "Quantum Approximate Optimization Algorithm Based Maximum Likelihood Detection",
   arXiv:2107.05020 (v1), https://arxiv.org/abs/2107.05020. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Papers.arxiv_2107_05020.MultiUserEncoding

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Adiabatic Interpolation and Single-, Two-, and Three-Qubit Examples

This module formalizes Sections IV-A, IV-B, and IV-C and Appendix C of `arXiv:2107.05020v1` under
standard Lean axioms:
1. The linear adiabatic interpolating Hamiltonian $\tilde{H}(\tau) = (1 - \tau)H_B + \tau H_f$
   (Eqs. (13)–(16)), endpoint identities $\tilde{H}(0) = H_B$ and $\tilde{H}(1) = H_f$, symmetry,
   and expectation-value linearity.
2. The single-qubit ($N = 1$) problem and adiabatic Hamiltonian matrices, conjugation bridge to
   `QubitSpace 1` via `QuantumInformation.singleQubitSpaceEquiv`, piecewise final ground state
   (Eq. (23)), closed-form instantaneous eigenvalues
   $(a + c)\tau \mp \sqrt{1 - 2\tau + (1 + 4b^2)\tau^2}$ matched with `eigenvaluesInc`, the
   exact minimum spectral gap $g = 4|b| / \sqrt{1 + 4b^2}$ attained at
   $\tau^* = 1 / (1 + 4b^2) \in [0, 1]$, and a counterexample to the Section IV-B (line 392)
   $\lambda' = a - 2b + c$ typo.
3. Two-qubit ($N = 2$) and three-qubit ($N = 3$) Hamiltonians and $4 \times 4$ computational-basis
   matrix representations indexed by `QuantumInformation.twoQubitIndexEquiv`, off-diagonal
   vanishing proofs refuting the nonzero off-diagonal entries in Appendix C Eqs. (C.1) and (C.3),
   and comparison of the unit-weight three-qubit example (Eq. (27)) against the general weighted
   3-qubit problem Hamiltonian.

## Main declarations

- `Papers.arxiv_2107_05020.adiabaticHamiltonian`,
  `Papers.arxiv_2107_05020.adiabaticHamiltonian_zero`,
  `Papers.arxiv_2107_05020.adiabaticHamiltonian_one`,
  `Papers.arxiv_2107_05020.isSymmetric_adiabaticHamiltonian`,
  `Papers.arxiv_2107_05020.expectationValue_adiabaticHamiltonian`:
  linear adiabatic interpolation $\tilde{H}(\tau) = (1 - \tau) H_B + \tau H_f$.
- `Papers.arxiv_2107_05020.singleQubitObjective`,
  `Papers.arxiv_2107_05020.singleQubitProblemMat`,
  `Papers.arxiv_2107_05020.singleQubitSpaceEquiv_mlProblemHamiltonian`,
  `Papers.arxiv_2107_05020.singleQubitSpaceEquiv_adiabaticHamiltonian`,
  `Papers.arxiv_2107_05020.singleQubitGroundStateFinal`,
  `Papers.arxiv_2107_05020.singleQubitAdiabaticMat`,
  `Papers.arxiv_2107_05020.singleQubitEigenvalueLow`,
  `Papers.arxiv_2107_05020.singleQubitEigenvalueHigh`,
  `Papers.arxiv_2107_05020.singleQubitAdiabaticMat_eigenvaluesInc_zero`,
  `Papers.arxiv_2107_05020.singleQubitAdiabaticMat_eigenvaluesInc_one`,
  `Papers.arxiv_2107_05020.singleQubitMinGap`,
  `Papers.arxiv_2107_05020.singleQubitMinGapTime`,
  `Papers.arxiv_2107_05020.singleQubitMinGap_le_singleQubitSpectralGap`,
  `Papers.arxiv_2107_05020.singleQubitSpectralGap_at_minGapTime`:
  single-qubit adiabatic spectrum, Hilbert-space bridge, and minimum spectral gap.
- `Papers.arxiv_2107_05020.twoQubitProblemMatrix`,
  `Papers.arxiv_2107_05020.twoQubitMixerMatrix`,
  `Papers.arxiv_2107_05020.twoQubitAdiabaticMatrix`,
  `Papers.arxiv_2107_05020.threeQubitExampleHamiltonian`,
  `Papers.arxiv_2107_05020.threeQubitExampleHamiltonian_ne_of_matchedFilter`:
  two- and three-qubit Hamiltonians and $4 \times 4$ matrix representations.

## Source correspondence

- `qaoa_ml.tex`:
  - Section IV-A (`\label{sec:sub_ae}`, Eqs. (13)–(16)):
    `adiabaticHamiltonian`, `adiabaticHamiltonian_zero`, `adiabaticHamiltonian_one`,
    `isSymmetric_adiabaticHamiltonian`, `expectationValue_adiabaticHamiltonian`
  - Section IV-B (`\label{sec:sub_one_ex}`, Eqs. (20)–(24), line 392):
    `singleQubitObjective`, `singleQubitObjective_eq_of_bpsk`, `singleQubitProblemMat`,
    `singleQubitProblemMat_eq_diagonal`, `singleQubitProblemMat_zero_zero_le_one_one_iff`,
    `singleQubitProblemMat_one_one_ne_zero_zero`, `mlProblemHamiltonian_one_ket_true`,
    `singleQubitGroundStateFinal`, `mlProblemHamiltonian_singleQubitGroundStateFinal`,
    `isGroundState_singleQubitGroundStateFinal`, `singleQubitSpaceEquiv_mlProblemHamiltonian`,
    `singleQubitAdiabaticMat`, `singleQubitSpaceEquiv_adiabaticHamiltonian`,
    `singleQubitDiscriminant`, `singleQubitEigenvalueLow`, `singleQubitEigenvalueHigh`,
    `singleQubitEigenvalue_add_eq_trace`, `singleQubitEigenvalue_mul_eq_det`,
    `det_singleQubitAdiabaticMat_sub_smul_one`, `singleQubitAdiabaticMat_eigenvaluesInc_zero`,
    `singleQubitAdiabaticMat_eigenvaluesInc_one`, `singleQubitSpectralGap`, `singleQubitMinGap`,
    `singleQubitMinGapTime`, `singleQubitMinGapTime_mem_Icc`,
    `singleQubitMinGap_le_singleQubitSpectralGap`, `singleQubitSpectralGap_at_minGapTime`,
    `singleQubitMinGap_pos`
  - Section IV-C (`\label{sec:sub_tt_ex}`, Eqs. (25)–(27)) and Appendix C (`\label{Appdx:C}`,
    Eqs. (C.1)–(C.3)):
    `mlBitObjective_two_eq`, `inner_ket_mlProblemHamiltonian_ket`,
    `inner_ket_mlProblemHamiltonian_ket_of_ne`, `inner_ket_mlProblemHamiltonian_ket_ne_cPrime`,
    `twoQubitProblemMatrix`, `twoQubitMixerMatrix`, `twoQubitAdiabaticMatrix`,
    `inner_ket_mlProblemHamiltonian_two_eq_twoQubitProblemMatrix`,
    `inner_ket_qaoaMixerHamiltonian_two_eq_twoQubitMixerMatrix`,
    `inner_ket_adiabaticHamiltonian_two_eq_twoQubitAdiabaticMatrix`,
    `threeQubitExampleHamiltonian`, `threeQubitExampleHamiltonian_ket`,
    `threeQubitExampleHamiltonian_ne_of_matchedFilter`

## Formalization Notes

1. **Section IV-B (line 392), single-qubit eigenvalue $\lambda'$ for $|1\rangle$**:
   After displaying $H_f = \mathrm{diag}([a - 2b + c, a + 2b + c])$, line 392 prints
   $\lambda' = a - 2b + c$ instead of $a + 2b + c$ for eigenstate $|1\rangle$. Formalized by
   `singleQubitProblemMat_one_one`, `mlProblemHamiltonian_one_ket_true`, and
   `singleQubitProblemMat_one_one_ne_zero_zero`.
2. **Appendix C Eqs. (C.1) and (C.3) (lines 849–854, 903–908), off-diagonal entries of two-qubit
   matrices**:
   The scalar identity term $c' I_4$ contributes $c'$ (and $\tau c'$) only on the diagonal, not in
   the twelve off-diagonal entries. Formalized by `inner_ket_mlProblemHamiltonian_ket_of_ne`,
   `inner_ket_mlProblemHamiltonian_ket_ne_cPrime`, and the `twoQubit*Matrix` bridge theorems.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2107_05020

/-! ### Section IV-A: Linear Adiabatic Interpolating Hamiltonian $\tilde{H}(\tau)$ -/

/-- The single-parameter linear adiabatic interpolating Hamiltonian
$\tilde{H}(\tau) = (1 - \tau) H_B + \tau H_f$ on $\mathrm{QubitSpace}(N)$ for dimensionless time
$\tau = t / T \in \mathbb{R}$. -/
noncomputable def adiabaticHamiltonian {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (τ : ℝ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  ((1 - τ : ℝ) : ℂ) • QuantumInformation.qaoaMixerHamiltonian + (τ : ℂ) • H_f

/-- Definitional expansion of `adiabaticHamiltonian`. -/
lemma adiabaticHamiltonian_def {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (τ : ℝ) :
    adiabaticHamiltonian H_f τ =
      ((1 - τ : ℝ) : ℂ) • QuantumInformation.qaoaMixerHamiltonian + (τ : ℂ) • H_f :=
  rfl

/-- Evaluation of `adiabaticHamiltonian H_f τ` on a quantum state $\psi$. -/
@[simp, grind =]
lemma adiabaticHamiltonian_apply {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (τ : ℝ)
    (ψ : QuantumInformation.QubitSpace N) :
    adiabaticHamiltonian H_f τ ψ =
      ((1 - τ : ℝ) : ℂ) • QuantumInformation.qaoaMixerHamiltonian ψ + (τ : ℂ) • H_f ψ :=
  rfl

/-- At the initial normalized time $\tau = 0$, $\tilde{H}(0) = H_B$. -/
@[simp]
lemma adiabaticHamiltonian_zero {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) :
    adiabaticHamiltonian H_f 0 = QuantumInformation.qaoaMixerHamiltonian := by
  ext ψ z
  simp [adiabaticHamiltonian_def]

/-- At the final normalized time $\tau = 1$, $\tilde{H}(1) = H_f$. -/
@[simp]
lemma adiabaticHamiltonian_one {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) :
    adiabaticHamiltonian H_f 1 = H_f := by
  ext ψ z
  simp [adiabaticHamiltonian_def]

/-- Whenever the problem Hamiltonian $H_f$ is symmetric (Hermitian), the adiabatic interpolating
Hamiltonian $\tilde{H}(\tau)$ is symmetric for every $\tau \in \mathbb{R}$. -/
lemma isSymmetric_adiabaticHamiltonian {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (τ : ℝ) :
    (adiabaticHamiltonian H_f τ).IsSymmetric := by
  rw [adiabaticHamiltonian_def]
  exact (QuantumInformation.isSymmetric_qaoaMixerHamiltonian.smul (Complex.conj_ofReal _)).add
    (hHf.smul (Complex.conj_ofReal _))

/-- The adiabatic interpolating Hamiltonian associated with `mlProblemHamiltonian A b c` is
symmetric (Hermitian) for every $\tau \in \mathbb{R}$. -/
lemma isSymmetric_adiabaticHamiltonian_mlProblemHamiltonian {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c τ : ℝ) :
    (adiabaticHamiltonian (mlProblemHamiltonian A b c) τ).IsSymmetric :=
  isSymmetric_adiabaticHamiltonian (isSymmetric_mlProblemHamiltonian A b c) τ

/-- Linearity of the quantum expectation value along the adiabatic interpolation:
$\langle \tilde{H}(\tau) \rangle_\psi =
(1 - \tau) \langle H_B \rangle_\psi + \tau \langle H_f \rangle_\psi$. -/
theorem expectationValue_adiabaticHamiltonian {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (τ : ℝ)
    (ψ : QuantumInformation.QubitSpace N) :
    QuantumInformation.expectationValue (adiabaticHamiltonian H_f τ) ψ =
      (1 - τ) * QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian ψ +
        τ * QuantumInformation.expectationValue H_f ψ := by
  rw [adiabaticHamiltonian_def, QuantumInformation.expectationValue_add,
    QuantumInformation.expectationValue_real_smul, QuantumInformation.expectationValue_real_smul]

/-! ### Section IV-B: Single-Qubit Example, Analytical Eigenvalues, and Minimum Spectral Gap -/

/-- Single-qubit ($M_t = M_r = N = 1$) quadratic ML objective function
$f(s) = a s^2 - 2 b s + c$. -/
def singleQubitObjective (a b c s : ℝ) : ℝ :=
  a * s ^ 2 - 2 * b * s + c

/-- Definitional expansion of `singleQubitObjective`. -/
lemma singleQubitObjective_def (a b c s : ℝ) :
    singleQubitObjective a b c s = a * s ^ 2 - 2 * b * s + c :=
  rfl

/-- For a BPSK symbol $s \in \{-1, +1\}$, $s^2 = 1$ reduces the single-qubit objective to
$f(s) = -2 b s + a + c$. -/
theorem singleQubitObjective_eq_of_bpsk {s : ℝ} (hs : s = -1 ∨ s = 1) (a b c : ℝ) :
    singleQubitObjective a b c s = -2 * b * s + a + c := by
  rcases hs with rfl | rfl <;>
    · rw [singleQubitObjective_def]
      ring

/-- Single-qubit problem Hamiltonian $2 \times 2$ matrix
$H_f = -2 b \sigma_z + (a + c) I_2 = \mathrm{diag}(a - 2b + c, a + 2b + c)$. -/
def singleQubitProblemMat (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-2 * b) • QuantumInformation.pauliZMat + (a + c) • 1

/-- Definitional expansion of `singleQubitProblemMat`. -/
lemma singleQubitProblemMat_def (a b c : ℝ) :
    singleQubitProblemMat a b c = (-2 * b) • QuantumInformation.pauliZMat + (a + c) • 1 :=
  rfl

/-- The $(0, 0)$ eigenvalue of `singleQubitProblemMat a b c` (corresponding to $|0\rangle$) equals
$a - 2b + c$. -/
@[simp, grind =]
lemma singleQubitProblemMat_zero_zero (a b c : ℝ) :
    singleQubitProblemMat a b c 0 0 = a - 2 * b + c := by
  simp [singleQubitProblemMat_def]
  ring

/-- The $(0, 1)$ entry of `singleQubitProblemMat a b c` vanishes. -/
@[simp, grind =]
lemma singleQubitProblemMat_zero_one (a b c : ℝ) :
    singleQubitProblemMat a b c 0 1 = 0 := by
  simp [singleQubitProblemMat_def]

/-- The $(1, 0)$ entry of `singleQubitProblemMat a b c` vanishes. -/
@[simp, grind =]
lemma singleQubitProblemMat_one_zero (a b c : ℝ) :
    singleQubitProblemMat a b c 1 0 = 0 := by
  simp [singleQubitProblemMat_def]

/-- The $(1, 1)$ eigenvalue of `singleQubitProblemMat a b c` (corresponding to $|1\rangle$) equals
$a + 2b + c$. -/
@[simp, grind =]
lemma singleQubitProblemMat_one_one (a b c : ℝ) :
    singleQubitProblemMat a b c 1 1 = a + 2 * b + c := by
  simp [singleQubitProblemMat_def]
  ring

/-- Diagonal matrix representation of the single-qubit problem Hamiltonian:
$H_f = \mathrm{diag}([a - 2b + c, a + 2b + c])$. -/
theorem singleQubitProblemMat_eq_diagonal (a b c : ℝ) :
    singleQubitProblemMat a b c = Matrix.diagonal ![a - 2 * b + c, a + 2 * b + c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The $|0\rangle$ eigenvalue $\lambda = a - 2b + c$ is less than or equal to the $|1\rangle$
eigenvalue $\lambda' = a + 2b + c$ if and only if $0 \le b$. -/
theorem singleQubitProblemMat_zero_zero_le_one_one_iff (a b c : ℝ) :
    singleQubitProblemMat a b c 0 0 ≤ singleQubitProblemMat a b c 1 1 ↔ 0 ≤ b := by
  rw [singleQubitProblemMat_zero_zero, singleQubitProblemMat_one_one]
  constructor <;> intro h <;> linarith

/-- Counterexample to the Section IV-B (line 392) display $\lambda' = a - 2b + c$ for $|1\rangle$:
whenever $b \ne 0$, the $|1\rangle$ eigenvalue $a + 2b + c$ differs from $a - 2b + c$. -/
theorem singleQubitProblemMat_one_one_ne_zero_zero {a b c : ℝ} (hb : b ≠ 0) :
    singleQubitProblemMat a b c 1 1 ≠ a - 2 * b + c := by
  rw [singleQubitProblemMat_one_one]
  intro h
  exact hb (by linarith)

/-- On `QubitSpace 1`, the computational-basis state $|1\rangle$ is an eigenstate of
`mlProblemHamiltonian` with eigenvalue $a + 2b + c$. -/
theorem mlProblemHamiltonian_one_ket_true (a b c : ℝ) :
    mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c (QuantumInformation.ket ![true]) =
      ((a + 2 * b + c : ℝ) : ℂ) • QuantumInformation.ket ![true] := by
  rw [mlProblemHamiltonian_ket, mlBitObjective_apply, mlBpskObjective_def]
  have hf : Finset.univ.filter (fun l : Fin 1 ↦ (0 : Fin 1) < l) = ∅ := by decide
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hf, Finset.sum_empty]
  simp only [Matrix.of_apply, bitToBpsk_apply, Matrix.cons_val_fin_one,
    QuantumInformation.bitSpin_true]
  congr 1
  push_cast
  ring

/-- Piecewise final ($\tau = 1$) ground state $|\psi_0(\tau = 1)\rangle$ of the single-qubit
problem Hamiltonian (Eq. (23)): equals $|0\rangle$ if $\lambda \le \lambda'$ and $|1\rangle$
otherwise. -/
noncomputable def singleQubitGroundStateFinal (a b c : ℝ) : QuantumInformation.QubitSpace 1 :=
  if singleQubitProblemMat a b c 0 0 ≤ singleQubitProblemMat a b c 1 1 then
    QuantumInformation.ket ![false]
  else
    QuantumInformation.ket ![true]

/-- Definitional expansion of `singleQubitGroundStateFinal`. -/
lemma singleQubitGroundStateFinal_def (a b c : ℝ) :
    singleQubitGroundStateFinal a b c =
      if singleQubitProblemMat a b c 0 0 ≤ singleQubitProblemMat a b c 1 1 then
        QuantumInformation.ket ![false]
      else
        QuantumInformation.ket ![true] :=
  rfl

/-- `singleQubitGroundStateFinal a b c` is a normalized single-qubit state. -/
lemma isNormalizedState_singleQubitGroundStateFinal (a b c : ℝ) :
    QuantumInformation.IsNormalizedState (singleQubitGroundStateFinal a b c) := by
  rw [singleQubitGroundStateFinal_def]
  split_ifs <;> exact QuantumInformation.isNormalizedState_ket _

/-- Eigenvalue identity $H_f |\psi_0(1)\rangle = \min(\lambda, \lambda')|\psi_0(1)\rangle$ for
the single-qubit final ground state. -/
theorem mlProblemHamiltonian_singleQubitGroundStateFinal (a b c : ℝ) :
    mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c (singleQubitGroundStateFinal a b c) =
      ((min (a - 2 * b + c) (a + 2 * b + c) : ℝ) : ℂ) •
        singleQubitGroundStateFinal a b c := by
  rw [singleQubitGroundStateFinal_def]
  split_ifs with hb
  · have hb' : 0 ≤ b := (singleQubitProblemMat_zero_zero_le_one_one_iff a b c).mp hb
    have hmin : min (a - 2 * b + c) (a + 2 * b + c) = a - 2 * b + c := min_eq_left (by linarith)
    rw [hmin, mlProblemHamiltonian_ket, mlBitObjective_apply, mlBpskObjective_def]
    have hf : Finset.univ.filter (fun l : Fin 1 ↦ (0 : Fin 1) < l) = ∅ := by decide
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hf, Finset.sum_empty]
    simp only [Matrix.of_apply, bitToBpsk_apply, Matrix.cons_val_fin_one,
      QuantumInformation.bitSpin_false]
    congr 1
    push_cast
    ring
  · have hb' : ¬ 0 ≤ b := fun h ↦ hb ((singleQubitProblemMat_zero_zero_le_one_one_iff a b c).mpr h)
    have hmin : min (a - 2 * b + c) (a + 2 * b + c) = a + 2 * b + c := min_eq_right (by linarith)
    rw [hmin, mlProblemHamiltonian_one_ket_true]

/-- Variational ground-state optimality of `singleQubitGroundStateFinal a b c` for the single-qubit
problem Hamiltonian on `QubitSpace 1`. -/
theorem isGroundState_singleQubitGroundStateFinal (a b c : ℝ)
    {ψ : QuantumInformation.QubitSpace 1} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.expectationValue
      (mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c) (singleQubitGroundStateFinal a b c) ≤
      QuantumInformation.expectationValue
        (mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c) ψ := by
  have hexp :
      QuantumInformation.expectationValue
        (mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c)
        (singleQubitGroundStateFinal a b c) =
        min (a - 2 * b + c) (a + 2 * b + c) := by
    rw [QuantumInformation.expectationValue_apply,
      mlProblemHamiltonian_singleQubitGroundStateFinal, inner_smul_right,
      (isNormalizedState_singleQubitGroundStateFinal a b c).inner_self_eq_one, mul_one,
      Complex.ofReal_re]
  rw [hexp, mlProblemHamiltonian_eq_diagBasisOp]
  refine QuantumInformation.le_expectationValue_diagBasisOp (fun z ↦ ?_) hψ
  rw [mlBitObjective_apply, mlBpskObjective_def]
  have hf : Finset.univ.filter (fun l : Fin 1 ↦ (0 : Fin 1) < l) = ∅ := by decide
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hf, Finset.sum_empty]
  simp only [Matrix.of_apply, bitToBpsk_apply, Matrix.cons_val_fin_one]
  cases z 0
  · simp only [QuantumInformation.bitSpin_false]
    linarith [min_le_left (a - 2 * b + c) (a + 2 * b + c)]
  · simp only [QuantumInformation.bitSpin_true]
    linarith [min_le_right (a - 2 * b + c) (a + 2 * b + c)]

/-- Conjugating the single-qubit `mlProblemHamiltonian` by
`QuantumInformation.singleQubitSpaceEquiv` yields `Matrix.toEuclideanLin` of
`singleQubitProblemMat`. -/
theorem singleQubitSpaceEquiv_mlProblemHamiltonian (a b c : ℝ) :
    QuantumInformation.singleQubitSpaceEquiv.toLinearMap ∘ₗ
      mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c ∘ₗ
      QuantumInformation.singleQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin ((singleQubitProblemMat a b c).map Complex.ofReal) := by
  have hHf : mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c =
      ((-2 * b : ℝ) : ℂ) • QuantumInformation.pauliZOp 0 +
        ((a + c : ℝ) : ℂ) • (LinearMap.id :
          QuantumInformation.QubitSpace 1 →ₗ[ℂ] QuantumInformation.QubitSpace 1) := by
    rw [mlProblemHamiltonian_def]
    have hf : Finset.univ.filter (fun l : Fin 1 ↦ (0 : Fin 1) < l) = ∅ := by decide
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hf, Finset.sum_empty]
    ext ψ z
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply,
      LinearMap.smul_apply, LinearMap.id_apply, Matrix.of_apply, Matrix.cons_val_zero,
      PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hHf]
  have hcomp_add :
      QuantumInformation.singleQubitSpaceEquiv.toLinearMap ∘ₗ
        (((-2 * b : ℝ) : ℂ) • QuantumInformation.pauliZOp 0 +
          ((a + c : ℝ) : ℂ) • (LinearMap.id :
            QuantumInformation.QubitSpace 1 →ₗ[ℂ] QuantumInformation.QubitSpace 1)) ∘ₗ
        QuantumInformation.singleQubitSpaceEquiv.symm.toLinearMap =
        ((-2 * b : ℝ) : ℂ) •
          (QuantumInformation.singleQubitSpaceEquiv.toLinearMap ∘ₗ QuantumInformation.pauliZOp 0 ∘ₗ
            QuantumInformation.singleQubitSpaceEquiv.symm.toLinearMap) +
          ((a + c : ℝ) : ℂ) • (LinearMap.id :
            EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    ext ψ i
    simp
  rw [hcomp_add, QuantumInformation.singleQubitSpaceEquiv_pauliZOp]
  ext ψ i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      singleQubitProblemMat_def] <;>
    ring

/-- The single-qubit $2 \times 2$ adiabatic interpolating Hamiltonian matrix
$\tilde{H}(\tau) = (1 - \tau)\sigma_x + \tau H_f =
\begin{pmatrix} (a - 2b + c)\tau & 1 - \tau \\ 1 - \tau & (a + 2b + c)\tau \end{pmatrix}$. -/
def singleQubitAdiabaticMat (a b c τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - τ) • QuantumInformation.pauliXMat + τ • singleQubitProblemMat a b c

/-- Definitional expansion of `singleQubitAdiabaticMat`. -/
lemma singleQubitAdiabaticMat_def (a b c τ : ℝ) :
    singleQubitAdiabaticMat a b c τ =
      (1 - τ) • QuantumInformation.pauliXMat + τ • singleQubitProblemMat a b c :=
  rfl

/-- Conjugating the single-qubit `adiabaticHamiltonian` by
`QuantumInformation.singleQubitSpaceEquiv` yields `Matrix.toEuclideanLin` of
`singleQubitAdiabaticMat`. -/
theorem singleQubitSpaceEquiv_adiabaticHamiltonian (a b c τ : ℝ) :
    QuantumInformation.singleQubitSpaceEquiv.toLinearMap ∘ₗ
      adiabaticHamiltonian (mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c) τ ∘ₗ
      QuantumInformation.singleQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin ((singleQubitAdiabaticMat a b c τ).map Complex.ofReal) := by
  have hmix :
      QuantumInformation.qaoaMixerHamiltonian (n := 1) = QuantumInformation.pauliXOp 0 := by
    rw [QuantumInformation.qaoaMixerHamiltonian_def, Fin.sum_univ_one]
  have hcomp :
      QuantumInformation.singleQubitSpaceEquiv.toLinearMap ∘ₗ
        adiabaticHamiltonian (mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c) τ ∘ₗ
        QuantumInformation.singleQubitSpaceEquiv.symm.toLinearMap =
        ((1 - τ : ℝ) : ℂ) •
          (QuantumInformation.singleQubitSpaceEquiv.toLinearMap ∘ₗ QuantumInformation.pauliXOp 0 ∘ₗ
            QuantumInformation.singleQubitSpaceEquiv.symm.toLinearMap) +
          (τ : ℂ) •
            (QuantumInformation.singleQubitSpaceEquiv.toLinearMap ∘ₗ
              mlProblemHamiltonian (Matrix.of ![![a]]) ![b] c ∘ₗ
              QuantumInformation.singleQubitSpaceEquiv.symm.toLinearMap) := by
    ext ψ i
    simp [adiabaticHamiltonian_def, hmix]
  rw [hcomp, QuantumInformation.singleQubitSpaceEquiv_pauliXOp,
    singleQubitSpaceEquiv_mlProblemHamiltonian]
  ext ψ i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      singleQubitAdiabaticMat_def, singleQubitProblemMat_def] <;>
    ring

/-- The $(0, 0)$ entry of `singleQubitAdiabaticMat a b c τ` is $(a - 2b + c)\tau$. -/
@[simp, grind =]
lemma singleQubitAdiabaticMat_zero_zero (a b c τ : ℝ) :
    singleQubitAdiabaticMat a b c τ 0 0 = (a - 2 * b + c) * τ := by
  simp [singleQubitAdiabaticMat_def, mul_comm]

/-- The $(0, 1)$ entry of `singleQubitAdiabaticMat a b c τ` is $1 - \tau$. -/
@[simp, grind =]
lemma singleQubitAdiabaticMat_zero_one (a b c τ : ℝ) :
    singleQubitAdiabaticMat a b c τ 0 1 = 1 - τ := by
  simp [singleQubitAdiabaticMat_def]

/-- The $(1, 0)$ entry of `singleQubitAdiabaticMat a b c τ` is $1 - \tau$. -/
@[simp, grind =]
lemma singleQubitAdiabaticMat_one_zero (a b c τ : ℝ) :
    singleQubitAdiabaticMat a b c τ 1 0 = 1 - τ := by
  simp [singleQubitAdiabaticMat_def]

/-- The $(1, 1)$ entry of `singleQubitAdiabaticMat a b c τ` is $(a + 2b + c)\tau$. -/
@[simp, grind =]
lemma singleQubitAdiabaticMat_one_one (a b c τ : ℝ) :
    singleQubitAdiabaticMat a b c τ 1 1 = (a + 2 * b + c) * τ := by
  simp [singleQubitAdiabaticMat_def, mul_comm]

/-- The single-qubit adiabatic Hamiltonian matrix $\tilde{H}(\tau)$ is symmetric (Hermitian). -/
lemma isSymm_singleQubitAdiabaticMat (a b c τ : ℝ) :
    (singleQubitAdiabaticMat a b c τ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Trace of the single-qubit adiabatic Hamiltonian matrix:
$\mathrm{tr}(\tilde{H}(\tau)) = 2(a + c)\tau$. -/
theorem singleQubitAdiabaticMat_trace (a b c τ : ℝ) :
    (singleQubitAdiabaticMat a b c τ).trace = 2 * (a + c) * τ := by
  rw [Matrix.trace_fin_two, singleQubitAdiabaticMat_zero_zero, singleQubitAdiabaticMat_one_one]
  ring

/-- Discriminant polynomial $\Delta(b, \tau) = 1 - 2\tau + (1 + 4b^2)\tau^2$ under the square root
in the single-qubit adiabatic eigenvalues. -/
def singleQubitDiscriminant (b τ : ℝ) : ℝ :=
  1 - 2 * τ + (1 + 4 * b ^ 2) * τ ^ 2

/-- Definitional expansion of `singleQubitDiscriminant`. -/
lemma singleQubitDiscriminant_def (b τ : ℝ) :
    singleQubitDiscriminant b τ = 1 - 2 * τ + (1 + 4 * b ^ 2) * τ ^ 2 :=
  rfl

/-- Sum-of-squares decomposition $\Delta(b, \tau) = (1 - \tau)^2 + (2b\tau)^2$. -/
theorem singleQubitDiscriminant_eq_add_sq (b τ : ℝ) :
    singleQubitDiscriminant b τ = (1 - τ) ^ 2 + (2 * b * τ) ^ 2 := by
  rw [singleQubitDiscriminant_def]
  ring

/-- The single-qubit discriminant $\Delta(b, \tau) = 1 - 2\tau + (1 + 4b^2)\tau^2$ is nonnegative
for all $b, \tau \in \mathbb{R}$. -/
theorem singleQubitDiscriminant_nonneg (b τ : ℝ) :
    0 ≤ singleQubitDiscriminant b τ := by
  rw [singleQubitDiscriminant_eq_add_sq]
  positivity

/-- Completion of the square for the single-qubit discriminant:
$(1 + 4b^2)\Delta(b, \tau) = ((1 + 4b^2)\tau - 1)^2 + 4b^2$. -/
theorem mul_singleQubitDiscriminant_eq_add_sq (b τ : ℝ) :
    (1 + 4 * b ^ 2) * singleQubitDiscriminant b τ =
      ((1 + 4 * b ^ 2) * τ - 1) ^ 2 + (2 * b) ^ 2 := by
  rw [singleQubitDiscriminant_def]
  ring

/-- Determinant of the single-qubit adiabatic Hamiltonian matrix:
$\det(\tilde{H}(\tau)) = ((a + c)\tau)^2 - (1 - 2\tau + (1 + 4b^2)\tau^2)$. -/
theorem singleQubitAdiabaticMat_det (a b c τ : ℝ) :
    (singleQubitAdiabaticMat a b c τ).det =
      ((a + c) * τ) ^ 2 - singleQubitDiscriminant b τ := by
  rw [Matrix.det_fin_two, singleQubitAdiabaticMat_zero_zero, singleQubitAdiabaticMat_zero_one,
    singleQubitAdiabaticMat_one_zero, singleQubitAdiabaticMat_one_one, singleQubitDiscriminant_def]
  ring

/-- Lower instantaneous eigenvalue
$\lambda_0(\tau) = (a + c)\tau - \sqrt{1 - 2\tau + (1 + 4b^2)\tau^2}$ of the single-qubit
adiabatic Hamiltonian $\tilde{H}(\tau)$. -/
noncomputable def singleQubitEigenvalueLow (a b c τ : ℝ) : ℝ :=
  (a + c) * τ - Real.sqrt (singleQubitDiscriminant b τ)

/-- Definitional expansion of `singleQubitEigenvalueLow`. -/
lemma singleQubitEigenvalueLow_def (a b c τ : ℝ) :
    singleQubitEigenvalueLow a b c τ =
      (a + c) * τ - Real.sqrt (singleQubitDiscriminant b τ) :=
  rfl

/-- Upper instantaneous eigenvalue
$\lambda_1(\tau) = (a + c)\tau + \sqrt{1 - 2\tau + (1 + 4b^2)\tau^2}$ of the single-qubit
adiabatic Hamiltonian $\tilde{H}(\tau)$. -/
noncomputable def singleQubitEigenvalueHigh (a b c τ : ℝ) : ℝ :=
  (a + c) * τ + Real.sqrt (singleQubitDiscriminant b τ)

/-- Definitional expansion of `singleQubitEigenvalueHigh`. -/
lemma singleQubitEigenvalueHigh_def (a b c τ : ℝ) :
    singleQubitEigenvalueHigh a b c τ =
      (a + c) * τ + Real.sqrt (singleQubitDiscriminant b τ) :=
  rfl

/-- Ordering of the single-qubit instantaneous eigenvalues:
$\lambda_0(\tau) \le \lambda_1(\tau)$. -/
theorem singleQubitEigenvalueLow_le_high (a b c τ : ℝ) :
    singleQubitEigenvalueLow a b c τ ≤ singleQubitEigenvalueHigh a b c τ := by
  rw [singleQubitEigenvalueLow_def, singleQubitEigenvalueHigh_def]
  linarith [Real.sqrt_nonneg (singleQubitDiscriminant b τ)]

/-- The sum of the two single-qubit eigenvalues equals the trace of $\tilde{H}(\tau)$. -/
theorem singleQubitEigenvalue_add_eq_trace (a b c τ : ℝ) :
    singleQubitEigenvalueLow a b c τ + singleQubitEigenvalueHigh a b c τ =
      (singleQubitAdiabaticMat a b c τ).trace := by
  rw [singleQubitEigenvalueLow_def, singleQubitEigenvalueHigh_def, singleQubitAdiabaticMat_trace]
  ring

/-- The product of the two single-qubit eigenvalues equals the determinant of $\tilde{H}(\tau)$. -/
theorem singleQubitEigenvalue_mul_eq_det (a b c τ : ℝ) :
    singleQubitEigenvalueLow a b c τ * singleQubitEigenvalueHigh a b c τ =
      (singleQubitAdiabaticMat a b c τ).det := by
  rw [singleQubitEigenvalueLow_def, singleQubitEigenvalueHigh_def, singleQubitAdiabaticMat_det]
  have hsq :
      Real.sqrt (singleQubitDiscriminant b τ) * Real.sqrt (singleQubitDiscriminant b τ) =
        singleQubitDiscriminant b τ :=
    Real.mul_self_sqrt (singleQubitDiscriminant_nonneg b τ)
  linear_combination -hsq

/-- Factorization of the $2 \times 2$ characteristic determinant
$\det(\tilde{H}(\tau) - \lambda I_2) = (\lambda - \lambda_0(\tau))(\lambda - \lambda_1(\tau))$. -/
theorem det_singleQubitAdiabaticMat_sub_smul_one (a b c τ μ : ℝ) :
    (singleQubitAdiabaticMat a b c τ - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (μ - singleQubitEigenvalueLow a b c τ) * (μ - singleQubitEigenvalueHigh a b c τ) := by
  have hdet :
      (singleQubitAdiabaticMat a b c τ - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
        μ ^ 2 - (singleQubitAdiabaticMat a b c τ).trace * μ +
          (singleQubitAdiabaticMat a b c τ).det := by
    rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp
    ring
  rw [hdet, ← singleQubitEigenvalue_add_eq_trace, ← singleQubitEigenvalue_mul_eq_det]
  ring

/-- The lower eigenvalue $\lambda_0(\tau)$ is a root of the characteristic equation
$\det(\tilde{H}(\tau) - \lambda I_2) = 0$. -/
@[simp]
theorem det_sub_singleQubitEigenvalueLow_eq_zero (a b c τ : ℝ) :
    (singleQubitAdiabaticMat a b c τ -
      singleQubitEigenvalueLow a b c τ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  rw [det_singleQubitAdiabaticMat_sub_smul_one, sub_self, zero_mul]

/-- The upper eigenvalue $\lambda_1(\tau)$ is a root of the characteristic equation
$\det(\tilde{H}(\tau) - \lambda I_2) = 0$. -/
@[simp]
theorem det_sub_singleQubitEigenvalueHigh_eq_zero (a b c τ : ℝ) :
    (singleQubitAdiabaticMat a b c τ -
      singleQubitEigenvalueHigh a b c τ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  rw [det_singleQubitAdiabaticMat_sub_smul_one, sub_self, mul_zero]

private lemma singleQubitAdiabaticMat_eigenvaluesInc_pair (a b c τ : ℝ) :
    (isSymm_singleQubitAdiabaticMat a b c τ).eigenvaluesInc ⟨0, by decide⟩ =
        singleQubitEigenvalueLow a b c τ ∧
      (isSymm_singleQubitAdiabaticMat a b c τ).eigenvaluesInc ⟨1, by decide⟩ =
        singleQubitEigenvalueHigh a b c τ := by
  set hM := isSymm_singleQubitAdiabaticMat a b c τ
  set l₀ := hM.eigenvaluesInc ⟨0, by decide⟩
  set l₁ := hM.eigenvaluesInc ⟨1, by decide⟩
  set L := singleQubitEigenvalueLow a b c τ
  set H := singleQubitEigenvalueHigh a b c τ
  have htr_eq : l₀ + l₁ = L + H := by
    have htr : (singleQubitAdiabaticMat a b c τ).trace = ∑ i : Fin 2, hM.eigenvalues i := by
      simpa using hM.trace_eq_sum_eigenvalues
    have hsum : ∑ i : Fin 2, hM.eigenvalues i = l₀ + l₁ := by
      rw [← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))))
        hM.eigenvalues]
      simp_rw [hM.eigenvalues_apply_equivOfCardEq, ← hM.eigenvaluesInc_rev_eq_eigenvalues₀]
      change (∑ x : Fin 2, hM.eigenvaluesInc x.rev) = l₀ + l₁
      rw [Fin.sum_univ_two]
      exact add_comm l₁ l₀
    rw [← hsum, ← htr, singleQubitEigenvalue_add_eq_trace]
  have hdet_eq : l₀ * l₁ = L * H := by
    have hdet : (singleQubitAdiabaticMat a b c τ).det = ∏ i : Fin 2, hM.eigenvalues i := by
      simpa using hM.det_eq_prod_eigenvalues
    have hprod : ∏ i : Fin 2, hM.eigenvalues i = l₀ * l₁ := by
      rw [← Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))))
        hM.eigenvalues]
      simp_rw [hM.eigenvalues_apply_equivOfCardEq, ← hM.eigenvaluesInc_rev_eq_eigenvalues₀]
      change (∏ x : Fin 2, hM.eigenvaluesInc x.rev) = l₀ * l₁
      rw [Fin.prod_univ_two]
      exact mul_comm l₁ l₀
    rw [← hprod, ← hdet, singleQubitEigenvalue_mul_eq_det]
  have hord : l₀ ≤ l₁ :=
    hM.eigenvaluesInc_mono (by decide : (⟨0, by decide⟩ : Fin 2) ≤ ⟨1, by decide⟩)
  have hLH : L ≤ H := singleQubitEigenvalueLow_le_high a b c τ
  have hroot : (l₀ - L) * (l₀ - H) = 0 := by
    calc (l₀ - L) * (l₀ - H)
        = l₀ ^ 2 - (L + H) * l₀ + L * H := by ring
      _ = l₀ ^ 2 - (l₀ + l₁) * l₀ + l₀ * l₁ := by rw [htr_eq, hdet_eq]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hroot with hl | hl
  · have hl0 : l₀ = L := sub_eq_zero.mp hl
    exact ⟨hl0, by linarith⟩
  · have hl0 : l₀ = H := sub_eq_zero.mp hl
    have hl1 : l₁ = L := by linarith
    have heqLH : L = H := le_antisymm hLH (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- The smallest ascending eigenvalue `eigenvaluesInc 0` of `singleQubitAdiabaticMat` matches the
analytical branch `singleQubitEigenvalueLow`. -/
theorem singleQubitAdiabaticMat_eigenvaluesInc_zero (a b c τ : ℝ) :
    (isSymm_singleQubitAdiabaticMat a b c τ).eigenvaluesInc ⟨0, by decide⟩ =
      singleQubitEigenvalueLow a b c τ :=
  (singleQubitAdiabaticMat_eigenvaluesInc_pair a b c τ).1

/-- The largest ascending eigenvalue `eigenvaluesInc 1` of `singleQubitAdiabaticMat` matches the
analytical branch `singleQubitEigenvalueHigh`. -/
theorem singleQubitAdiabaticMat_eigenvaluesInc_one (a b c τ : ℝ) :
    (isSymm_singleQubitAdiabaticMat a b c τ).eigenvaluesInc ⟨1, by decide⟩ =
      singleQubitEigenvalueHigh a b c τ :=
  (singleQubitAdiabaticMat_eigenvaluesInc_pair a b c τ).2

/-- Instantaneous single-qubit spectral gap
$\lambda_1(\tau) - \lambda_0(\tau) = 2\sqrt{1 - 2\tau + (1 + 4b^2)\tau^2}$. -/
noncomputable def singleQubitSpectralGap (b τ : ℝ) : ℝ :=
  2 * Real.sqrt (singleQubitDiscriminant b τ)

/-- Definitional expansion of `singleQubitSpectralGap`. -/
lemma singleQubitSpectralGap_def (b τ : ℝ) :
    singleQubitSpectralGap b τ = 2 * Real.sqrt (singleQubitDiscriminant b τ) :=
  rfl

/-- The difference $\lambda_1(\tau) - \lambda_0(\tau)$ equals `singleQubitSpectralGap b τ`. -/
theorem singleQubitEigenvalueHigh_sub_low (a b c τ : ℝ) :
    singleQubitEigenvalueHigh a b c τ - singleQubitEigenvalueLow a b c τ =
      singleQubitSpectralGap b τ := by
  rw [singleQubitEigenvalueHigh_def, singleQubitEigenvalueLow_def, singleQubitSpectralGap_def]
  ring

/-- Closed-form minimum spectral gap
$g = \min_{0 \le \tau \le 1} (\lambda_1(\tau) - \lambda_0(\tau)) =
\frac{4|b|}{\sqrt{1 + 4b^2}}$ of the single-qubit adiabatic Hamiltonian. -/
noncomputable def singleQubitMinGap (b : ℝ) : ℝ :=
  4 * |b| / Real.sqrt (1 + 4 * b ^ 2)

/-- Definitional expansion of `singleQubitMinGap`. -/
lemma singleQubitMinGap_def (b : ℝ) :
    singleQubitMinGap b = 4 * |b| / Real.sqrt (1 + 4 * b ^ 2) :=
  rfl

/-- Normalized time $\tau^* = \frac{1}{1 + 4b^2} \in (0, 1]$ at which the single-qubit adiabatic
spectral gap attains its minimum $g$. -/
noncomputable def singleQubitMinGapTime (b : ℝ) : ℝ :=
  1 / (1 + 4 * b ^ 2)

/-- Definitional expansion of `singleQubitMinGapTime`. -/
lemma singleQubitMinGapTime_def (b : ℝ) :
    singleQubitMinGapTime b = 1 / (1 + 4 * b ^ 2) :=
  rfl

/-- The minimum-gap time $\tau^* = \frac{1}{1 + 4b^2}$ lies in the adiabatic interval $[0, 1]$. -/
theorem singleQubitMinGapTime_mem_Icc (b : ℝ) :
    singleQubitMinGapTime b ∈ Set.Icc (0 : ℝ) 1 := by
  rw [singleQubitMinGapTime_def, Set.mem_Icc]
  have hden : 1 ≤ 1 + 4 * b ^ 2 := by
    have : 0 ≤ 4 * b ^ 2 := by positivity
    linarith
  exact ⟨by positivity, div_le_one_of_le₀ hden (by positivity)⟩

/-- **Single-Qubit Minimum Spectral Gap Lower Bound**: for all $b, \tau \in \mathbb{R}$,
$\frac{4|b|}{\sqrt{1 + 4b^2}} \le \lambda_1(\tau) - \lambda_0(\tau)$. -/
theorem singleQubitMinGap_le_singleQubitSpectralGap (b τ : ℝ) :
    singleQubitMinGap b ≤ singleQubitSpectralGap b τ := by
  rw [singleQubitMinGap_def, singleQubitSpectralGap_def]
  have hden_pos : 0 < 1 + 4 * b ^ 2 := by positivity
  have hle : (2 * |b|) ^ 2 / (1 + 4 * b ^ 2) ≤ singleQubitDiscriminant b τ := by
    rw [div_le_iff₀ hden_pos, mul_comm (singleQubitDiscriminant b τ),
      mul_singleQubitDiscriminant_eq_add_sq]
    have hsq : (2 * |b|) ^ 2 = (2 * b) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    linarith [sq_nonneg ((1 + 4 * b ^ 2) * τ - 1)]
  have hsqrt := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)] at hsqrt
  calc 4 * |b| / Real.sqrt (1 + 4 * b ^ 2)
      = 2 * (2 * |b| / Real.sqrt (1 + 4 * b ^ 2)) := by ring
    _ ≤ 2 * Real.sqrt (singleQubitDiscriminant b τ) := by linarith

/-- **Attainment of the Single-Qubit Minimum Spectral Gap**: at
$\tau^* = \frac{1}{1 + 4b^2} \in [0, 1]$, the instantaneous spectral gap equals
`singleQubitMinGap b`. -/
theorem singleQubitSpectralGap_at_minGapTime (b : ℝ) :
    singleQubitSpectralGap b (singleQubitMinGapTime b) = singleQubitMinGap b := by
  rw [singleQubitSpectralGap_def, singleQubitMinGap_def]
  have hden_pos : 0 < 1 + 4 * b ^ 2 := by positivity
  have hdisc :
      singleQubitDiscriminant b (singleQubitMinGapTime b) =
        (2 * |b|) ^ 2 / (1 + 4 * b ^ 2) := by
    apply (mul_right_inj' hden_pos.ne').mp
    rw [mul_singleQubitDiscriminant_eq_add_sq, singleQubitMinGapTime_def,
      mul_one_div_cancel hden_pos.ne', sub_self, zero_pow two_ne_zero, zero_add,
      mul_div_cancel₀ _ hden_pos.ne', mul_pow, mul_pow, sq_abs]
  rw [hdisc, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- Whenever the matched-filter correlation $b \ne 0$, the single-qubit minimum spectral gap $g$ is
strictly positive. -/
theorem singleQubitMinGap_pos {b : ℝ} (hb : b ≠ 0) :
    0 < singleQubitMinGap b := by
  rw [singleQubitMinGap_def]
  have habs : 0 < |b| := abs_pos.mpr hb
  positivity

/-! ### Section IV-C and Appendix C: Two- and Three-Qubit Examples and Matrix Forms -/

/-- Explicit formula for the two-qubit ($N = 2$) pseudo-Boolean ML objective:
$f(|z_1, z_2\rangle) = 2 A_{1,2} s_1 s_2 - (2 b_1 s_1 + 2 b_2 s_2) + (c + A_{1,1} + A_{2,2})$. -/
theorem mlBitObjective_two_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c : ℝ)
    (z : Fin 2 → Bool) :
    mlBitObjective A b c z =
      2 * A 0 1 * (bitToBpsk z 0 * bitToBpsk z 1) -
        (2 * b 0 * bitToBpsk z 0 + 2 * b 1 * bitToBpsk z 1) +
        (c + A 0 0 + A 1 1) := by
  rw [mlBitObjective_apply, mlBpskObjective_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  have hf0 : Finset.univ.filter (fun l : Fin 2 ↦ (0 : Fin 2) < l) = {1} := by decide
  have hf1 : Finset.univ.filter (fun l : Fin 2 ↦ (1 : Fin 2) < l) = ∅ := by decide
  rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty]
  ring

/-- Two-qubit eigenvalue of $H_f$ on $|00\rangle$ (`![false, false]`, spins $(+1, +1)$):
$(c + A_{1,1} + A_{2,2}) + 2 A_{1,2} - 2 b_1 - 2 b_2$. -/
theorem mlBitObjective_two_false_false (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c : ℝ) :
    mlBitObjective A b c ![false, false] =
      (c + A 0 0 + A 1 1) + 2 * A 0 1 - 2 * b 0 - 2 * b 1 := by
  rw [mlBitObjective_two_eq]
  simp
  ring

/-- Two-qubit eigenvalue of $H_f$ on $|01\rangle$ (`![false, true]`, spins $(+1, -1)$):
$(c + A_{1,1} + A_{2,2}) - 2 A_{1,2} - 2 b_1 + 2 b_2$. -/
theorem mlBitObjective_two_false_true (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c : ℝ) :
    mlBitObjective A b c ![false, true] =
      (c + A 0 0 + A 1 1) - 2 * A 0 1 - 2 * b 0 + 2 * b 1 := by
  rw [mlBitObjective_two_eq]
  simp
  ring

/-- Two-qubit eigenvalue of $H_f$ on $|10\rangle$ (`![true, false]`, spins $(-1, +1)$):
$(c + A_{1,1} + A_{2,2}) - 2 A_{1,2} + 2 b_1 - 2 b_2$. -/
theorem mlBitObjective_two_true_false (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c : ℝ) :
    mlBitObjective A b c ![true, false] =
      (c + A 0 0 + A 1 1) - 2 * A 0 1 + 2 * b 0 - 2 * b 1 := by
  rw [mlBitObjective_two_eq]
  simp
  ring

/-- Two-qubit eigenvalue of $H_f$ on $|11\rangle$ (`![true, true]`, spins $(-1, -1)$):
$(c + A_{1,1} + A_{2,2}) + 2 A_{1,2} + 2 b_1 + 2 b_2$. -/
theorem mlBitObjective_two_true_true (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c : ℝ) :
    mlBitObjective A b c ![true, true] =
      (c + A 0 0 + A 1 1) + 2 * A 0 1 + 2 * b 0 + 2 * b 1 := by
  rw [mlBitObjective_two_eq]
  simp
  ring

/-- Computational-basis matrix element $\langle z_1 | H_f | z_2 \rangle$: equals $f(|z_2\rangle)$ on
the diagonal ($z_1 = z_2$) and $0$ off the diagonal ($z_1 \ne z_2$). -/
theorem inner_ket_mlProblemHamiltonian_ket {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ) (z₁ z₂ : Fin N → Bool) :
    ⟪QuantumInformation.ket z₁, mlProblemHamiltonian A b c (QuantumInformation.ket z₂)⟫_ℂ =
      if z₁ = z₂ then (mlBitObjective A b c z₂ : ℂ) else 0 := by
  rw [mlProblemHamiltonian_ket, inner_smul_right, QuantumInformation.inner_ket_ket]
  split_ifs <;> simp

/-- Every off-diagonal computational-basis matrix element $\langle z_1 | H_f | z_2 \rangle$
($z_1 \ne z_2$) of the diagonal Ising problem Hamiltonian $H_f$ vanishes. -/
theorem inner_ket_mlProblemHamiltonian_ket_of_ne {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    {z₁ z₂ : Fin N → Bool} (h : z₁ ≠ z₂) :
    ⟪QuantumInformation.ket z₁, mlProblemHamiltonian A b c (QuantumInformation.ket z₂)⟫_ℂ = 0 := by
  simp [inner_ket_mlProblemHamiltonian_ket, h]

/-- Whenever $c' = c + \sum_{k=1}^N A_{k,k} \ne 0$ and $z_1 \ne z_2$, the off-diagonal
computational-basis matrix element $\langle z_1 | H_f | z_2 \rangle = 0$ is not equal to $c'$. -/
theorem inner_ket_mlProblemHamiltonian_ket_ne_cPrime {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    {z₁ z₂ : Fin N → Bool} (h : z₁ ≠ z₂) (hc : c + ∑ k : Fin N, A k k ≠ 0) :
    ⟪QuantumInformation.ket z₁, mlProblemHamiltonian A b c (QuantumInformation.ket z₂)⟫_ℂ ≠
      ((c + ∑ k : Fin N, A k k : ℝ) : ℂ) := by
  rw [inner_ket_mlProblemHamiltonian_ket_of_ne A b c h]
  exact (Complex.ofReal_ne_zero.mpr hc).symm

private lemma twoQubitIndexEquiv_symm_zero :
    QuantumInformation.twoQubitIndexEquiv.symm 0 = ![false, false] := by
  ext k
  fin_cases k <;> simp [QuantumInformation.finTwoProdEquiv_symm_zero, finTwoEquiv]

private lemma twoQubitIndexEquiv_symm_one :
    QuantumInformation.twoQubitIndexEquiv.symm 1 = ![false, true] := by
  ext k
  fin_cases k <;> simp [QuantumInformation.finTwoProdEquiv_symm_one, finTwoEquiv]

private lemma twoQubitIndexEquiv_symm_two :
    QuantumInformation.twoQubitIndexEquiv.symm 2 = ![true, false] := by
  ext k
  fin_cases k <;> simp [QuantumInformation.finTwoProdEquiv_symm_two, finTwoEquiv]

private lemma twoQubitIndexEquiv_symm_three :
    QuantumInformation.twoQubitIndexEquiv.symm 3 = ![true, true] := by
  ext k
  fin_cases k <;> simp [QuantumInformation.finTwoProdEquiv_symm_three, finTwoEquiv]

/-- The $4 \times 4$ computational-basis diagonal matrix representation of the two-qubit problem
Hamiltonian $H_f$, indexed by `QuantumInformation.twoQubitIndexEquiv.symm`. -/
def twoQubitProblemMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun i : Fin 4 ↦
    mlBitObjective A b c (QuantumInformation.twoQubitIndexEquiv.symm i)

/-- The computational-basis matrix elements of `mlProblemHamiltonian A b c` on `QubitSpace 2`
coincide with `twoQubitProblemMatrix A b c`. -/
theorem inner_ket_mlProblemHamiltonian_two_eq_twoQubitProblemMatrix
    (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c : ℝ) (i j : Fin 4) :
    ⟪QuantumInformation.ket (QuantumInformation.twoQubitIndexEquiv.symm i),
      mlProblemHamiltonian A b c
        (QuantumInformation.ket (QuantumInformation.twoQubitIndexEquiv.symm j))⟫_ℂ =
      (twoQubitProblemMatrix A b c i j : ℂ) := by
  by_cases h : i = j
  · subst h
    simp [inner_ket_mlProblemHamiltonian_ket, twoQubitProblemMatrix]
  · have hne : QuantumInformation.twoQubitIndexEquiv.symm i ≠
        QuantumInformation.twoQubitIndexEquiv.symm j :=
      QuantumInformation.twoQubitIndexEquiv.symm.injective.ne h
    simp [inner_ket_mlProblemHamiltonian_ket, twoQubitProblemMatrix, h, hne]

private lemma fin_two_fun_eq_iff (x y : Fin 2 → Bool) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
   fun ⟨h0, h1⟩ ↦ funext fun k ↦ by fin_cases k <;> assumption⟩

/-- The $4 \times 4$ computational-basis matrix representation of the two-qubit transverse mixer
Hamiltonian $H_B = \sigma_x^{(1)} + \sigma_x^{(2)}$. -/
def twoQubitMixerMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 0, 0, 1], ![0, 1, 1, 0]]

/-- The computational-basis matrix elements of `qaoaMixerHamiltonian` on `QubitSpace 2` coincide
with `twoQubitMixerMatrix`. -/
theorem inner_ket_qaoaMixerHamiltonian_two_eq_twoQubitMixerMatrix (i j : Fin 4) :
    ⟪QuantumInformation.ket (QuantumInformation.twoQubitIndexEquiv.symm i),
      QuantumInformation.qaoaMixerHamiltonian
        (QuantumInformation.ket (QuantumInformation.twoQubitIndexEquiv.symm j))⟫_ℂ =
      (twoQubitMixerMatrix i j : ℂ) := by
  rw [QuantumInformation.qaoaMixerHamiltonian_apply, Fin.sum_univ_two, inner_add_right,
    QuantumInformation.pauliXOp_ket, QuantumInformation.pauliXOp_ket,
    QuantumInformation.inner_ket_ket, QuantumInformation.inner_ket_ket]
  fin_cases i <;> fin_cases j <;>
    simp [twoQubitMixerMatrix, twoQubitIndexEquiv_symm_zero, twoQubitIndexEquiv_symm_one,
      twoQubitIndexEquiv_symm_two, twoQubitIndexEquiv_symm_three,
      QuantumInformation.bitFlip_apply, fin_two_fun_eq_iff]

/-- The $4 \times 4$ computational-basis matrix representation of the two-qubit adiabatic
interpolating Hamiltonian $\tilde{H}(\tau) = (1 - \tau) H_B + \tau H_f$. -/
def twoQubitAdiabaticMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c τ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (1 - τ) • twoQubitMixerMatrix + τ • twoQubitProblemMatrix A b c

/-- The computational-basis matrix elements of the two-qubit adiabatic interpolating Hamiltonian
`adiabaticHamiltonian (mlProblemHamiltonian A b c) τ` coincide with
`twoQubitAdiabaticMatrix A b c τ`. -/
theorem inner_ket_adiabaticHamiltonian_two_eq_twoQubitAdiabaticMatrix
    (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c τ : ℝ) (i j : Fin 4) :
    ⟪QuantumInformation.ket (QuantumInformation.twoQubitIndexEquiv.symm i),
      adiabaticHamiltonian (mlProblemHamiltonian A b c) τ
        (QuantumInformation.ket (QuantumInformation.twoQubitIndexEquiv.symm j))⟫_ℂ =
      (twoQubitAdiabaticMatrix A b c τ i j : ℂ) := by
  rw [adiabaticHamiltonian_apply, inner_add_right, inner_smul_right, inner_smul_right,
    inner_ket_qaoaMixerHamiltonian_two_eq_twoQubitMixerMatrix,
    inner_ket_mlProblemHamiltonian_two_eq_twoQubitProblemMatrix, twoQubitAdiabaticMatrix]
  simp

/-- The three-qubit ($N = 3$) unit-weight Ising example problem Hamiltonian
$H_f = 2 \sum_{k < l} \sigma_z^{(k)} \sigma_z^{(l)} - 2 \sum_{k=1}^3 \sigma_z^{(k)} +
(c + 3)\,\mathrm{id}$ on `QubitSpace 3` from Section IV-C Eq. (27). -/
def threeQubitExampleHamiltonian (c : ℝ) :
    QuantumInformation.QubitSpace 3 →ₗ[ℂ] QuantumInformation.QubitSpace 3 :=
  mlProblemHamiltonian (Matrix.of fun _ _ : Fin 3 ↦ 1) (fun _ : Fin 3 ↦ 1) c

/-- Definitional expansion of `threeQubitExampleHamiltonian`. -/
lemma threeQubitExampleHamiltonian_def (c : ℝ) :
    threeQubitExampleHamiltonian c =
      mlProblemHamiltonian (Matrix.of fun _ _ : Fin 3 ↦ 1) (fun _ : Fin 3 ↦ 1) c :=
  rfl

/-- Eigenvalue action of the three-qubit unit-weight Ising example Hamiltonian on a computational
basis ket $|z\rangle \in \mathrm{QubitSpace}(3)$. -/
theorem threeQubitExampleHamiltonian_ket (c : ℝ) (z : Fin 3 → Bool) :
    threeQubitExampleHamiltonian c (QuantumInformation.ket z) =
      (mlBitObjective (Matrix.of fun _ _ : Fin 3 ↦ 1) (fun _ : Fin 3 ↦ 1) c z : ℂ) •
        QuantumInformation.ket z :=
  mlProblemHamiltonian_ket _ _ c z

/-- The unit-weight Eq. (27) display `threeQubitExampleHamiltonian` sets all off-diagonal
couplings $A_{k,l} = 1$ ($k < l$) and linear fields $b_k = 1$, and therefore differs from the
general three-qubit problem Hamiltonian `mlProblemHamiltonian A b c` whenever e.g.
$(A_{0,1}, A_{0,2}, A_{1,2}) = (1, 1, 1)$ does not match `b 0 = 1` (explicitly, at $z = |000\rangle$
vs $|100\rangle$). -/
theorem threeQubitExampleHamiltonian_ne_of_matchedFilter {b : Fin 3 → ℝ} (c : ℝ)
    (hb : b 0 ≠ 1) :
    threeQubitExampleHamiltonian c ≠
      mlProblemHamiltonian (Matrix.of fun _ _ : Fin 3 ↦ 1) b c := by
  intro h
  have h0 := congrArg (fun T ↦ T (QuantumInformation.ket ![false, false, false])) h
  have h1 := congrArg (fun T ↦ T (QuantumInformation.ket ![true, false, false])) h
  have hi0 := congrArg (fun ψ ↦ ⟪QuantumInformation.ket ![false, false, false], ψ⟫_ℂ) h0
  have hi1 := congrArg (fun ψ ↦ ⟪QuantumInformation.ket ![true, false, false], ψ⟫_ℂ) h1
  simp only [threeQubitExampleHamiltonian_ket, mlProblemHamiltonian_ket, inner_smul_right,
    QuantumInformation.inner_ket_ket, ↓reduceIte, mul_one, Complex.ofReal_inj] at hi0 hi1
  simp only [mlBitObjective_apply, mlBpskObjective_def, Matrix.of_apply, bitToBpsk_apply,
    Fin.sum_univ_three] at hi0 hi1
  have hf0 : Finset.univ.filter (fun l : Fin 3 ↦ (0 : Fin 3) < l) = {1, 2} := by decide
  have hf1 : Finset.univ.filter (fun l : Fin 3 ↦ (1 : Fin 3) < l) = {2} := by decide
  have hf2 : Finset.univ.filter (fun l : Fin 3 ↦ (2 : Fin 3) < l) = ∅ := by decide
  simp only [hf0, hf1, hf2, Finset.sum_singleton, Finset.sum_empty,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true] at hi0 hi1
  exact hb (by linarith)

end Papers.arxiv_2107_05020
