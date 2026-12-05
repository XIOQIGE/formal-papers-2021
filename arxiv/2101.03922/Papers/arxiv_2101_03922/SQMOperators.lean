module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, "Dirac
   Hamiltonian in a supersymmetric framework", arXiv:2101.03922,
   https://arxiv.org/abs/2101.03922, DOI: https://doi.org/10.1063/5.0043854. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Supersymmetric Quantum Mechanics: Pauli Ladder Matrices, Supercharges, and Factorizations

This module formalizes the operator algebra and second-order Schrödinger factorizations of
Section 2 ("Principles of SQM") of Bijan Bagchi and Rahul Ghosh, *Dirac Hamiltonian in a
supersymmetric framework* (`main.tex`, lines 81--123).

It constructs the complexified single-qubit Pauli matrices and ladder operators $\sigma_\pm$,
spinor Kronecker-tensor differential operators, the first-order raising and lowering operators
$\mathcal{L}$ and $\mathcal{L}^\dagger$, the nilpotent supercharges $Q = \mathcal{L} \otimes
\sigma_-$ and $Q^\dagger = \mathcal{L}^\dagger \otimes \sigma_+$, and the supersymmetric
Hamiltonian $\mathcal{H} = \{Q, Q^\dagger\} = \mathrm{diag}(\mathcal{H}_+, \mathcal{H}_-)$.
It proves the nilpotency and supercharge-commutation identities, establishes the second-order
Schrödinger factorizations in terms of partner potentials $V_\pm$, and disproves the double-minus
kinetic sign typo in $\mathcal{H}_-$.

## Main declarations

- `Papers.arxiv_2101_03922.pauliXℂ`, `Papers.arxiv_2101_03922.pauliYℂ`,
  `Papers.arxiv_2101_03922.pauliZℂ`, `Papers.arxiv_2101_03922.pauliPlus`,
  `Papers.arxiv_2101_03922.pauliMinus`: complexified Pauli matrices and ladder operators
  $\sigma_\pm = \frac{1}{2}(\sigma_1 \pm i\sigma_2)$, with entry evaluations and multiplication
  identities.
- `Papers.arxiv_2101_03922.kronSpinorOp`, `Papers.arxiv_2101_03922.sqmLowerOp`,
  `Papers.arxiv_2101_03922.sqmRaiseOp`, `Papers.arxiv_2101_03922.sqmSupercharge`,
  `Papers.arxiv_2101_03922.sqmSuperchargeAdj`, `Papers.arxiv_2101_03922.sqmPlusOp`,
  `Papers.arxiv_2101_03922.sqmMinusOp`, `Papers.arxiv_2101_03922.sqmHamiltonian`:
  spinor tensor action, first-order SUSY differential operators $\mathcal{L}, \mathcal{L}^\dagger$,
  supercharges $Q, Q^\dagger$, partner factorizations $\mathcal{L}^\dagger\mathcal{L}$ and
  $\mathcal{L}\mathcal{L}^\dagger$, and the SUSY Hamiltonian $\mathcal{H}$.
- `Papers.arxiv_2101_03922.sqmSupercharge_sq`, `Papers.arxiv_2101_03922.sqmSuperchargeAdj_sq`,
  `Papers.arxiv_2101_03922.commutator_sqmSupercharge_sqmHamiltonian`,
  `Papers.arxiv_2101_03922.commutator_sqmSuperchargeAdj_sqmHamiltonian`,
  `Papers.arxiv_2101_03922.sqmHamiltonian_eq_diag`: nilpotency, Hamiltonian commutation, and
  block-diagonal structure.
- `Papers.arxiv_2101_03922.sqmPartnerPot`, `Papers.arxiv_2101_03922.sqmSchrodingerOp`,
  `Papers.arxiv_2101_03922.sqmPlusOp_eq_sqmSchrodingerOp`,
  `Papers.arxiv_2101_03922.sqmMinusOp_eq_sqmSchrodingerOp`,
  `Papers.arxiv_2101_03922.erratum_sqmMinus_double_minus`: partner potentials, Schrödinger
  factorizations, and compiling disproof of the source double-minus sign typo.

## Source correspondence

Corresponds to `main.tex` Section 2 (lines 85--123):
- Eqs. (2.1)--(2.7) (lines 85--113): `sqmHamiltonian`, `sqmSupercharge_sq`,
  `sqmSuperchargeAdj_sq`, `commutator_sqmSupercharge_sqmHamiltonian`,
  `commutator_sqmSuperchargeAdj_sqmHamiltonian`, `pauliPlus`, `pauliMinus`, `sqmLowerOp`,
  `sqmRaiseOp`, `sqmSupercharge_eval`, `sqmSuperchargeAdj_eval`, `sqmHamiltonian_eval`,
  `sqmHamiltonian_eq_diag`.
- Eqs. (2.8)--(2.10) (lines 116--123): `sqmPlusOp_eq_sqmSchrodingerOp`,
  `sqmMinusOp_eq_sqmSchrodingerOp`, `sqmPartnerPot`.

## Formalization Notes

1. **Erratum 2.1** (`main.tex` line 117): the source displays `--\frac{\hbar^2}{2m}\partial^2`
   with a double minus sign in $\mathcal{H}_-$, which yields the wrong kinetic sign $+\frac{\hbar^2}
   {2m}\partial^2$. Disproved in `Papers.arxiv_2101_03922.erratum_sqmMinus_double_minus` and
   corrected to $-\frac{\hbar^2}{2m}\partial^2$ in `sqmSchrodingerOp` and
   `sqmMinusOp_eq_sqmSchrodingerOp`.
-/

@[expose] public section

open scoped ContDiff

namespace Papers.arxiv_2101_03922

section PauliMatrices

/-- Complexified single-qubit Pauli-$X$ matrix $\sigma_1 \in \mathrm{Mat}_{2 \times 2}(\mathbb{C})$,
obtained by embedding `QuantumInformation.pauliXMat` into $\mathbb{C}$. -/
noncomputable def pauliXℂ : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliXMat.map Complex.ofReal

/-- Definitional expansion of `pauliXℂ`. -/
lemma pauliXℂ_def : pauliXℂ = QuantumInformation.pauliXMat.map Complex.ofReal := rfl

/-- Complexified single-qubit Pauli-$Y$ matrix $\sigma_2 \in \mathrm{Mat}_{2 \times 2}(\mathbb{C})$,
coinciding with `QuantumInformation.pauliYMat`. -/
noncomputable def pauliYℂ : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliYMat

/-- Definitional expansion of `pauliYℂ`. -/
lemma pauliYℂ_def : pauliYℂ = QuantumInformation.pauliYMat := rfl

/-- Complexified single-qubit Pauli-$Z$ matrix $\sigma_3 \in \mathrm{Mat}_{2 \times 2}(\mathbb{C})$,
obtained by embedding `QuantumInformation.pauliZMat` into $\mathbb{C}$. -/
noncomputable def pauliZℂ : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliZMat.map Complex.ofReal

/-- Definitional expansion of `pauliZℂ`. -/
lemma pauliZℂ_def : pauliZℂ = QuantumInformation.pauliZMat.map Complex.ofReal := rfl

/-- Spin raising ladder matrix $\sigma_+ = \frac{1}{2}(\sigma_1 + i\sigma_2)$. -/
noncomputable def pauliPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (pauliXℂ + Complex.I • pauliYℂ)

/-- Definitional expansion of `pauliPlus`. -/
lemma pauliPlus_def : pauliPlus = (1 / 2 : ℂ) • (pauliXℂ + Complex.I • pauliYℂ) := rfl

/-- Spin lowering ladder matrix $\sigma_- = \frac{1}{2}(\sigma_1 - i\sigma_2)$. -/
noncomputable def pauliMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (pauliXℂ - Complex.I • pauliYℂ)

/-- Definitional expansion of `pauliMinus`. -/
lemma pauliMinus_def : pauliMinus = (1 / 2 : ℂ) • (pauliXℂ - Complex.I • pauliYℂ) := rfl

@[simp, grind =] lemma pauliXℂ_apply_zero_zero : pauliXℂ 0 0 = 0 := by simp [pauliXℂ_def]
@[simp, grind =] lemma pauliXℂ_apply_zero_one : pauliXℂ 0 1 = 1 := by simp [pauliXℂ_def]
@[simp, grind =] lemma pauliXℂ_apply_one_zero : pauliXℂ 1 0 = 1 := by simp [pauliXℂ_def]
@[simp, grind =] lemma pauliXℂ_apply_one_one : pauliXℂ 1 1 = 0 := by simp [pauliXℂ_def]

@[simp, grind =] lemma pauliYℂ_apply_zero_zero : pauliYℂ 0 0 = 0 := by simp [pauliYℂ_def]
@[simp, grind =] lemma pauliYℂ_apply_zero_one : pauliYℂ 0 1 = -Complex.I := by simp [pauliYℂ_def]
@[simp, grind =] lemma pauliYℂ_apply_one_zero : pauliYℂ 1 0 = Complex.I := by simp [pauliYℂ_def]
@[simp, grind =] lemma pauliYℂ_apply_one_one : pauliYℂ 1 1 = 0 := by simp [pauliYℂ_def]

@[simp, grind =] lemma pauliZℂ_apply_zero_zero : pauliZℂ 0 0 = 1 := by simp [pauliZℂ_def]
@[simp, grind =] lemma pauliZℂ_apply_zero_one : pauliZℂ 0 1 = 0 := by simp [pauliZℂ_def]
@[simp, grind =] lemma pauliZℂ_apply_one_zero : pauliZℂ 1 0 = 0 := by simp [pauliZℂ_def]
@[simp, grind =] lemma pauliZℂ_apply_one_one : pauliZℂ 1 1 = -1 := by simp [pauliZℂ_def]

@[simp, grind =] lemma pauliPlus_apply_zero_zero : pauliPlus 0 0 = 0 := by simp [pauliPlus_def]
@[simp, grind =] lemma pauliPlus_apply_zero_one : pauliPlus 0 1 = 1 := by
  simp [pauliPlus_def]; norm_num
@[simp, grind =] lemma pauliPlus_apply_one_zero : pauliPlus 1 0 = 0 := by simp [pauliPlus_def]
@[simp, grind =] lemma pauliPlus_apply_one_one : pauliPlus 1 1 = 0 := by simp [pauliPlus_def]

@[simp, grind =] lemma pauliMinus_apply_zero_zero : pauliMinus 0 0 = 0 := by simp [pauliMinus_def]
@[simp, grind =] lemma pauliMinus_apply_zero_one : pauliMinus 0 1 = 0 := by simp [pauliMinus_def]
@[simp, grind =] lemma pauliMinus_apply_one_zero : pauliMinus 1 0 = 1 := by
  simp [pauliMinus_def]; norm_num
@[simp, grind =] lemma pauliMinus_apply_one_one : pauliMinus 1 1 = 0 := by simp [pauliMinus_def]

/-- The complexified Pauli-$X$ matrix satisfies $\sigma_1^2 = I_2$. -/
@[simp] lemma pauliXℂ_mul_self : pauliXℂ * pauliXℂ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The complexified Pauli-$Y$ matrix satisfies $\sigma_2^2 = I_2$. -/
@[simp] lemma pauliYℂ_mul_self : pauliYℂ * pauliYℂ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The complexified Pauli-$Z$ matrix satisfies $\sigma_3^2 = I_2$. -/
@[simp] lemma pauliZℂ_mul_self : pauliZℂ * pauliZℂ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The raising ladder matrix is nilpotent: $\sigma_+^2 = 0$. -/
@[simp] lemma pauliPlus_mul_pauliPlus : pauliPlus * pauliPlus = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The lowering ladder matrix is nilpotent: $\sigma_-^2 = 0$. -/
@[simp] lemma pauliMinus_mul_pauliMinus : pauliMinus * pauliMinus = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix representation of $\sigma_+ \sigma_- = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$. -/
lemma pauliPlus_mul_pauliMinus :
    pauliPlus * pauliMinus = Matrix.of fun
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix representation of $\sigma_- \sigma_+ = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$. -/
lemma pauliMinus_mul_pauliPlus :
    pauliMinus * pauliPlus = Matrix.of fun
      | 0, 0 => 0
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Fermionic anticommutation relation $\{\sigma_+, \sigma_-\} = \sigma_+\sigma_- +
\sigma_-\sigma_+ = I_2$. -/
@[simp] lemma pauliPlus_mul_pauliMinus_add_pauliMinus_mul_pauliPlus :
    pauliPlus * pauliMinus + pauliMinus * pauliPlus = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugate transpose of $\sigma_+$ equals $\sigma_-$. -/
@[simp] lemma pauliPlus_conjTranspose : pauliPlus.conjTranspose = pauliMinus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Conjugate transpose of $\sigma_-$ equals $\sigma_+$. -/
@[simp] lemma pauliMinus_conjTranspose : pauliMinus.conjTranspose = pauliPlus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end PauliMatrices

section Supercharges

private lemma deriv_const_mul_uncond (c : ℂ) (ψ : ℝ → ℂ) (x : ℝ) :
    deriv (fun y ↦ c * ψ y) x = c * deriv ψ x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hψ : DifferentiableAt ℝ ψ x
    · exact deriv_const_mul c hψ
    · have hcψ : ¬ DifferentiableAt ℝ (fun y ↦ c * ψ y) x := by
        intro h
        apply hψ
        exact (h.const_mul c⁻¹).congr_of_eventuallyEq (.of_forall fun y ↦ by simp [hc])
      rw [deriv_zero_of_not_differentiableAt hcψ, deriv_zero_of_not_differentiableAt hψ, mul_zero]

/-- Spinor Kronecker tensor product $L \otimes M$ acting on a two-component spinor wavefunction
$\Psi : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{C}$ by
$((L \otimes M)\Psi)(x)_i = \sum_{j=0}^1 M_{ij} L(\Psi_{\cdot j})(x)$. -/
def kronSpinorOp (L : (ℝ → ℂ) → (ℝ → ℂ)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) (i : Fin 2) : ℂ :=
  ∑ j : Fin 2, M i j * L (fun y ↦ Ψ y j) x

/-- Definitional expansion of `kronSpinorOp`. -/
lemma kronSpinorOp_def (L : (ℝ → ℂ) → (ℝ → ℂ)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    kronSpinorOp L M = fun Ψ x i ↦ ∑ j : Fin 2, M i j * L (fun y ↦ Ψ y j) x := rfl

/-- Pointwise evaluation of `kronSpinorOp`. -/
@[simp, grind =] lemma kronSpinorOp_apply (L : (ℝ → ℂ) → (ℝ → ℂ))
    (M : Matrix (Fin 2) (Fin 2) ℂ) (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) (i : Fin 2) :
    kronSpinorOp L M Ψ x i = ∑ j : Fin 2, M i j * L (fun y ↦ Ψ y j) x := rfl

/-- First-order supersymmetric lowering operator
$\mathcal{L} = \frac{\hbar}{\sqrt{2m}}\partial + W(x)$ acting on $\psi : \mathbb{R} \to \mathbb{C}$.
Requires $m > 0$ when matching the kinetic coefficient $\hbar^2/(2m)$ in second-order
factorizations. -/
noncomputable def sqmLowerOp (m ℏ : ℝ) (W : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) * deriv ψ x + (W x : ℂ) * ψ x

/-- Definitional expansion of `sqmLowerOp`. -/
lemma sqmLowerOp_def (m ℏ : ℝ) (W : ℝ → ℝ) :
    sqmLowerOp m ℏ W =
      fun ψ x ↦ ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) * deriv ψ x + (W x : ℂ) * ψ x := rfl

/-- Pointwise evaluation of `sqmLowerOp`. -/
@[simp, grind =] lemma sqmLowerOp_apply (m ℏ : ℝ) (W : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    sqmLowerOp m ℏ W ψ x =
      ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) * deriv ψ x + (W x : ℂ) * ψ x := rfl

@[simp] lemma sqmLowerOp_zero (m ℏ : ℝ) (W : ℝ → ℝ) : sqmLowerOp m ℏ W 0 = 0 := by
  ext x; simp

/-- Complex scalar homogeneity of `sqmLowerOp`. -/
lemma sqmLowerOp_const_mul (m ℏ : ℝ) (W : ℝ → ℝ) (E : ℂ) (ψ : ℝ → ℂ) :
    sqmLowerOp m ℏ W (fun y ↦ E * ψ y) = fun x ↦ E * sqmLowerOp m ℏ W ψ x := by
  ext x
  simp only [sqmLowerOp_apply, deriv_const_mul_uncond]
  ring

/-- First-order supersymmetric raising operator
$\mathcal{L}^\dagger = -\frac{\hbar}{\sqrt{2m}}\partial + W(x)$ acting on
$\psi : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def sqmRaiseOp (m ℏ : ℝ) (W : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) * deriv ψ x + (W x : ℂ) * ψ x

/-- Definitional expansion of `sqmRaiseOp`. -/
lemma sqmRaiseOp_def (m ℏ : ℝ) (W : ℝ → ℝ) :
    sqmRaiseOp m ℏ W =
      fun ψ x ↦ -((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) * deriv ψ x + (W x : ℂ) * ψ x := rfl

/-- Pointwise evaluation of `sqmRaiseOp`. -/
@[simp, grind =] lemma sqmRaiseOp_apply (m ℏ : ℝ) (W : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    sqmRaiseOp m ℏ W ψ x =
      -((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) * deriv ψ x + (W x : ℂ) * ψ x := rfl

@[simp] lemma sqmRaiseOp_zero (m ℏ : ℝ) (W : ℝ → ℝ) : sqmRaiseOp m ℏ W 0 = 0 := by
  ext x; simp

/-- Complex scalar homogeneity of `sqmRaiseOp`. -/
lemma sqmRaiseOp_const_mul (m ℏ : ℝ) (W : ℝ → ℝ) (E : ℂ) (ψ : ℝ → ℂ) :
    sqmRaiseOp m ℏ W (fun y ↦ E * ψ y) = fun x ↦ E * sqmRaiseOp m ℏ W ψ x := by
  ext x
  simp only [sqmRaiseOp_apply, deriv_const_mul_uncond]
  ring

/-- Supersymmetric supercharge $Q = \mathcal{L} \otimes \sigma_-$ acting on two-component
spinor wavefunctions $\Psi : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{C}$. -/
noncomputable def sqmSupercharge (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ)
    (i : Fin 2) : ℂ :=
  kronSpinorOp (sqmLowerOp m ℏ W) pauliMinus Ψ x i

/-- Definitional expansion of `sqmSupercharge`. -/
lemma sqmSupercharge_def (m ℏ : ℝ) (W : ℝ → ℝ) :
    sqmSupercharge m ℏ W = kronSpinorOp (sqmLowerOp m ℏ W) pauliMinus := rfl

/-- Pointwise evaluation of `sqmSupercharge` in terms of `kronSpinorOp`. -/
lemma sqmSupercharge_apply (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) (i : Fin 2) :
    sqmSupercharge m ℏ W Ψ x i = kronSpinorOp (sqmLowerOp m ℏ W) pauliMinus Ψ x i := rfl

/-- Upper spinor component of `sqmSupercharge` vanishes identically: $(Q\Psi)(x)_0 = 0$. -/
@[simp, grind =] lemma sqmSupercharge_apply_zero (m ℏ : ℝ) (W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    sqmSupercharge m ℏ W Ψ x 0 = 0 := by
  simp [sqmSupercharge_apply, Fin.sum_univ_two]

/-- Lower spinor component of `sqmSupercharge`: $(Q\Psi)(x)_1 = \mathcal{L}(\Psi_{\cdot 0})(x)$. -/
@[simp, grind =] lemma sqmSupercharge_apply_one (m ℏ : ℝ) (W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    sqmSupercharge m ℏ W Ψ x 1 = sqmLowerOp m ℏ W (fun y ↦ Ψ y 0) x := by
  simp [sqmSupercharge_apply, Fin.sum_univ_two]

/-- Explicit $2 \times 2$ matrix-column evaluation of $Q = \mathcal{L} \otimes \sigma_-$ on a
spinor $\Psi$. -/
theorem sqmSupercharge_eval (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    sqmSupercharge m ℏ W Ψ x = fun
      | 0 => 0
      | 1 => sqmLowerOp m ℏ W (fun y ↦ Ψ y 0) x := by
  ext i; fin_cases i <;> simp

/-- Adjoint supersymmetric supercharge $Q^\dagger = \mathcal{L}^\dagger \otimes \sigma_+$ acting
on two-component spinor wavefunctions $\Psi : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{C}$. -/
noncomputable def sqmSuperchargeAdj (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ)
    (i : Fin 2) : ℂ :=
  kronSpinorOp (sqmRaiseOp m ℏ W) pauliPlus Ψ x i

/-- Definitional expansion of `sqmSuperchargeAdj`. -/
lemma sqmSuperchargeAdj_def (m ℏ : ℝ) (W : ℝ → ℝ) :
    sqmSuperchargeAdj m ℏ W = kronSpinorOp (sqmRaiseOp m ℏ W) pauliPlus := rfl

/-- Pointwise evaluation of `sqmSuperchargeAdj` in terms of `kronSpinorOp`. -/
lemma sqmSuperchargeAdj_apply (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) (i : Fin 2) :
    sqmSuperchargeAdj m ℏ W Ψ x i = kronSpinorOp (sqmRaiseOp m ℏ W) pauliPlus Ψ x i := rfl

/-- Upper spinor component of `sqmSuperchargeAdj`:
$(Q^\dagger\Psi)(x)_0 = \mathcal{L}^\dagger(\Psi_{\cdot 1})(x)$. -/
@[simp, grind =] lemma sqmSuperchargeAdj_apply_zero (m ℏ : ℝ) (W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    sqmSuperchargeAdj m ℏ W Ψ x 0 = sqmRaiseOp m ℏ W (fun y ↦ Ψ y 1) x := by
  simp [sqmSuperchargeAdj_apply, Fin.sum_univ_two]

/-- Lower spinor component of `sqmSuperchargeAdj` vanishes identically:
$(Q^\dagger\Psi)(x)_1 = 0$. -/
@[simp, grind =] lemma sqmSuperchargeAdj_apply_one (m ℏ : ℝ) (W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    sqmSuperchargeAdj m ℏ W Ψ x 1 = 0 := by
  simp [sqmSuperchargeAdj_apply, Fin.sum_univ_two]

/-- Explicit $2 \times 2$ matrix-column evaluation of $Q^\dagger = \mathcal{L}^\dagger \otimes
\sigma_+$ on a spinor $\Psi$. -/
theorem sqmSuperchargeAdj_eval (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    sqmSuperchargeAdj m ℏ W Ψ x = fun
      | 0 => sqmRaiseOp m ℏ W (fun y ↦ Ψ y 1) x
      | 1 => 0 := by
  ext i; fin_cases i <;> simp

/-- Factorized upper partner Hamiltonian $\mathcal{H}_+ = \mathcal{L}^\dagger \mathcal{L}$ on
scalar wavefunctions $\psi : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def sqmPlusOp (m ℏ : ℝ) (W : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  sqmRaiseOp m ℏ W (sqmLowerOp m ℏ W ψ) x

/-- Definitional expansion of `sqmPlusOp`. -/
lemma sqmPlusOp_def (m ℏ : ℝ) (W : ℝ → ℝ) :
    sqmPlusOp m ℏ W = fun ψ x ↦ sqmRaiseOp m ℏ W (sqmLowerOp m ℏ W ψ) x := rfl

/-- Pointwise evaluation of `sqmPlusOp`. -/
@[simp, grind =] lemma sqmPlusOp_apply (m ℏ : ℝ) (W : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    sqmPlusOp m ℏ W ψ x = sqmRaiseOp m ℏ W (sqmLowerOp m ℏ W ψ) x := rfl

@[simp] lemma sqmPlusOp_zero (m ℏ : ℝ) (W : ℝ → ℝ) : sqmPlusOp m ℏ W 0 = 0 := by
  ext x; simp

/-- Complex scalar homogeneity of `sqmPlusOp`. -/
lemma sqmPlusOp_const_mul (m ℏ : ℝ) (W : ℝ → ℝ) (E : ℂ) (ψ : ℝ → ℂ) :
    sqmPlusOp m ℏ W (fun y ↦ E * ψ y) = fun x ↦ E * sqmPlusOp m ℏ W ψ x := by
  ext x; simp only [sqmPlusOp_apply, sqmLowerOp_const_mul, sqmRaiseOp_const_mul]

/-- Factorized lower partner Hamiltonian $\mathcal{H}_- = \mathcal{L} \mathcal{L}^\dagger$ on
scalar wavefunctions $\psi : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def sqmMinusOp (m ℏ : ℝ) (W : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  sqmLowerOp m ℏ W (sqmRaiseOp m ℏ W ψ) x

/-- Definitional expansion of `sqmMinusOp`. -/
lemma sqmMinusOp_def (m ℏ : ℝ) (W : ℝ → ℝ) :
    sqmMinusOp m ℏ W = fun ψ x ↦ sqmLowerOp m ℏ W (sqmRaiseOp m ℏ W ψ) x := rfl

/-- Pointwise evaluation of `sqmMinusOp`. -/
@[simp, grind =] lemma sqmMinusOp_apply (m ℏ : ℝ) (W : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    sqmMinusOp m ℏ W ψ x = sqmLowerOp m ℏ W (sqmRaiseOp m ℏ W ψ) x := rfl

@[simp] lemma sqmMinusOp_zero (m ℏ : ℝ) (W : ℝ → ℝ) : sqmMinusOp m ℏ W 0 = 0 := by
  ext x; simp

/-- Complex scalar homogeneity of `sqmMinusOp`. -/
lemma sqmMinusOp_const_mul (m ℏ : ℝ) (W : ℝ → ℝ) (E : ℂ) (ψ : ℝ → ℂ) :
    sqmMinusOp m ℏ W (fun y ↦ E * ψ y) = fun x ↦ E * sqmMinusOp m ℏ W ψ x := by
  ext x; simp only [sqmMinusOp_apply, sqmRaiseOp_const_mul, sqmLowerOp_const_mul]

/-- Supersymmetric Hamiltonian $\mathcal{H} = \{Q, Q^\dagger\} = Q Q^\dagger + Q^\dagger Q$ acting
on two-component spinor wavefunctions $\Psi : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{C}$. -/
noncomputable def sqmHamiltonian (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ)
    (i : Fin 2) : ℂ :=
  sqmSupercharge m ℏ W (sqmSuperchargeAdj m ℏ W Ψ) x i +
    sqmSuperchargeAdj m ℏ W (sqmSupercharge m ℏ W Ψ) x i

/-- Definitional expansion of `sqmHamiltonian`. -/
lemma sqmHamiltonian_def (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) :
    sqmHamiltonian m ℏ W Ψ =
      sqmSupercharge m ℏ W (sqmSuperchargeAdj m ℏ W Ψ) +
        sqmSuperchargeAdj m ℏ W (sqmSupercharge m ℏ W Ψ) := rfl

/-- Pointwise evaluation of `sqmHamiltonian`. -/
lemma sqmHamiltonian_apply (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) (i : Fin 2) :
    sqmHamiltonian m ℏ W Ψ x i =
      sqmSupercharge m ℏ W (sqmSuperchargeAdj m ℏ W Ψ) x i +
        sqmSuperchargeAdj m ℏ W (sqmSupercharge m ℏ W Ψ) x i := rfl

/-- Upper spinor component of `sqmHamiltonian`: $(\mathcal{H}\Psi)(x)_0 = \mathcal{H}_+
(\Psi_{\cdot 0})(x)$. -/
@[simp, grind =] lemma sqmHamiltonian_apply_zero (m ℏ : ℝ) (W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    sqmHamiltonian m ℏ W Ψ x 0 = sqmPlusOp m ℏ W (fun y ↦ Ψ y 0) x := by
  simp only [sqmHamiltonian_apply, sqmSupercharge_apply_zero, sqmSuperchargeAdj_apply_zero,
    sqmSupercharge_apply_one, zero_add, sqmPlusOp_apply]

/-- Lower spinor component of `sqmHamiltonian`: $(\mathcal{H}\Psi)(x)_1 = \mathcal{H}_-
(\Psi_{\cdot 1})(x)$. -/
@[simp, grind =] lemma sqmHamiltonian_apply_one (m ℏ : ℝ) (W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    sqmHamiltonian m ℏ W Ψ x 1 = sqmMinusOp m ℏ W (fun y ↦ Ψ y 1) x := by
  simp only [sqmHamiltonian_apply, sqmSupercharge_apply_one, sqmSuperchargeAdj_apply_zero,
    sqmSuperchargeAdj_apply_one, add_zero, sqmMinusOp_apply]

/-- Diagonal block evaluation of the SUSY Hamiltonian
$\mathcal{H} = \mathrm{diag}(\mathcal{H}_+, \mathcal{H}_-)$. -/
theorem sqmHamiltonian_eval (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    sqmHamiltonian m ℏ W Ψ x = fun
      | 0 => sqmPlusOp m ℏ W (fun y ↦ Ψ y 0) x
      | 1 => sqmMinusOp m ℏ W (fun y ↦ Ψ y 1) x := by
  ext i
  fin_cases i
  · exact sqmHamiltonian_apply_zero m ℏ W Ψ x
  · exact sqmHamiltonian_apply_one m ℏ W Ψ x

/-- Spinor Kronecker-tensor decomposition
$\mathcal{H} = \mathcal{H}_+ \otimes (\sigma_+\sigma_-) + \mathcal{H}_- \otimes
(\sigma_-\sigma_+)$. -/
theorem sqmHamiltonian_eq_diag (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) :
    sqmHamiltonian m ℏ W Ψ =
      kronSpinorOp (sqmPlusOp m ℏ W) (pauliPlus * pauliMinus) Ψ +
        kronSpinorOp (sqmMinusOp m ℏ W) (pauliMinus * pauliPlus) Ψ := by
  ext x i
  fin_cases i
  · change sqmHamiltonian m ℏ W Ψ x 0 =
      kronSpinorOp (sqmPlusOp m ℏ W) (pauliPlus * pauliMinus) Ψ x 0 +
        kronSpinorOp (sqmMinusOp m ℏ W) (pauliMinus * pauliPlus) Ψ x 0
    simp only [sqmHamiltonian_apply_zero, kronSpinorOp_apply, pauliPlus_mul_pauliMinus,
      pauliMinus_mul_pauliPlus, Fin.sum_univ_two, Matrix.of_apply, one_mul, zero_mul, add_zero]
  · change sqmHamiltonian m ℏ W Ψ x 1 =
      kronSpinorOp (sqmPlusOp m ℏ W) (pauliPlus * pauliMinus) Ψ x 1 +
        kronSpinorOp (sqmMinusOp m ℏ W) (pauliMinus * pauliPlus) Ψ x 1
    simp only [sqmHamiltonian_apply_one, kronSpinorOp_apply, pauliPlus_mul_pauliMinus,
      pauliMinus_mul_pauliPlus, Fin.sum_univ_two, Matrix.of_apply, zero_mul, one_mul, zero_add]

/-- Nilpotency of the supercharge: $Q^2 = 0$ on arbitrary spinor wavefunctions. -/
theorem sqmSupercharge_sq (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) :
    sqmSupercharge m ℏ W (sqmSupercharge m ℏ W Ψ) = 0 := by
  ext x i
  fin_cases i
  · exact sqmSupercharge_apply_zero m ℏ W _ x
  · change sqmSupercharge m ℏ W (sqmSupercharge m ℏ W Ψ) x 1 = 0
    simp only [sqmSupercharge_apply_one, sqmSupercharge_apply_zero]
    exact congr_fun (sqmLowerOp_zero m ℏ W) x

/-- Nilpotency of the adjoint supercharge: $(Q^\dagger)^2 = 0$ on arbitrary spinor
wavefunctions. -/
theorem sqmSuperchargeAdj_sq (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) :
    sqmSuperchargeAdj m ℏ W (sqmSuperchargeAdj m ℏ W Ψ) = 0 := by
  ext x i
  fin_cases i
  · change sqmSuperchargeAdj m ℏ W (sqmSuperchargeAdj m ℏ W Ψ) x 0 = 0
    simp only [sqmSuperchargeAdj_apply_zero, sqmSuperchargeAdj_apply_one]
    exact congr_fun (sqmRaiseOp_zero m ℏ W) x
  · exact sqmSuperchargeAdj_apply_one m ℏ W _ x

/-- Commutation of the supercharge with the SUSY Hamiltonian: $Q\mathcal{H} = \mathcal{H}Q$ on
arbitrary spinor wavefunctions. -/
theorem commutator_sqmSupercharge_sqmHamiltonian (m ℏ : ℝ) (W : ℝ → ℝ) (Ψ : ℝ → Fin 2 → ℂ) :
    sqmSupercharge m ℏ W (sqmHamiltonian m ℏ W Ψ) =
      sqmHamiltonian m ℏ W (sqmSupercharge m ℏ W Ψ) := by
  ext x i
  fin_cases i
  · change sqmSupercharge m ℏ W (sqmHamiltonian m ℏ W Ψ) x 0 =
      sqmHamiltonian m ℏ W (sqmSupercharge m ℏ W Ψ) x 0
    simp only [sqmSupercharge_apply_zero, sqmHamiltonian_apply_zero]
    exact (congr_fun (sqmPlusOp_zero m ℏ W) x).symm
  · change sqmSupercharge m ℏ W (sqmHamiltonian m ℏ W Ψ) x 1 =
      sqmHamiltonian m ℏ W (sqmSupercharge m ℏ W Ψ) x 1
    simp only [sqmSupercharge_apply_one, sqmHamiltonian_apply_zero, sqmPlusOp_apply,
      sqmHamiltonian_apply_one, sqmMinusOp_apply]

/-- Commutation of the adjoint supercharge with the SUSY Hamiltonian:
$Q^\dagger\mathcal{H} = \mathcal{H}Q^\dagger$ on arbitrary spinor wavefunctions. -/
theorem commutator_sqmSuperchargeAdj_sqmHamiltonian (m ℏ : ℝ) (W : ℝ → ℝ)
    (Ψ : ℝ → Fin 2 → ℂ) :
    sqmSuperchargeAdj m ℏ W (sqmHamiltonian m ℏ W Ψ) =
      sqmHamiltonian m ℏ W (sqmSuperchargeAdj m ℏ W Ψ) := by
  ext x i
  fin_cases i
  · change sqmSuperchargeAdj m ℏ W (sqmHamiltonian m ℏ W Ψ) x 0 =
      sqmHamiltonian m ℏ W (sqmSuperchargeAdj m ℏ W Ψ) x 0
    simp only [sqmSuperchargeAdj_apply_zero, sqmHamiltonian_apply_one, sqmMinusOp_apply,
      sqmHamiltonian_apply_zero, sqmPlusOp_apply]
  · change sqmSuperchargeAdj m ℏ W (sqmHamiltonian m ℏ W Ψ) x 1 =
      sqmHamiltonian m ℏ W (sqmSuperchargeAdj m ℏ W Ψ) x 1
    simp only [sqmSuperchargeAdj_apply_one, sqmHamiltonian_apply_one]
    exact (congr_fun (sqmMinusOp_zero m ℏ W) x).symm

end Supercharges

section PartnerSchrodinger

/-- Supersymmetric partner potential
$V_\pm(x) = W(x)^2 \mp \frac{\hbar}{\sqrt{2m}} W'(x) + \Lambda$, indexed by `plus = true` for
$V_+$ and `plus = false` for $V_-$. Requires $m > 0$ and differentiability of $W$ at $x$ for
physical validity. -/
noncomputable def sqmPartnerPot (plus : Bool) (m ℏ : ℝ) (W : ℝ → ℝ) (Λ x : ℝ) : ℝ :=
  W x ^ 2 - (if plus then 1 else -1) * (ℏ / Real.sqrt (2 * m)) * deriv W x + Λ

/-- Definitional expansion of `sqmPartnerPot`. -/
lemma sqmPartnerPot_def (plus : Bool) (m ℏ : ℝ) (W : ℝ → ℝ) (Λ : ℝ) :
    sqmPartnerPot plus m ℏ W Λ =
      fun x ↦ W x ^ 2 - (if plus then 1 else -1) * (ℏ / Real.sqrt (2 * m)) * deriv W x + Λ :=
  rfl

/-- Pointwise evaluation of `sqmPartnerPot`. -/
@[simp, grind =] lemma sqmPartnerPot_apply (plus : Bool) (m ℏ : ℝ) (W : ℝ → ℝ) (Λ x : ℝ) :
    sqmPartnerPot plus m ℏ W Λ x =
      W x ^ 2 - (if plus then 1 else -1) * (ℏ / Real.sqrt (2 * m)) * deriv W x + Λ := rfl

/-- Explicit evaluation of the upper partner potential $V_+(x)$. -/
lemma sqmPartnerPot_true (m ℏ : ℝ) (W : ℝ → ℝ) (Λ x : ℝ) :
    sqmPartnerPot true m ℏ W Λ x = W x ^ 2 - (ℏ / Real.sqrt (2 * m)) * deriv W x + Λ := by
  simp

/-- Explicit evaluation of the lower partner potential $V_-(x)$. -/
lemma sqmPartnerPot_false (m ℏ : ℝ) (W : ℝ → ℝ) (Λ x : ℝ) :
    sqmPartnerPot false m ℏ W Λ x = W x ^ 2 + (ℏ / Real.sqrt (2 * m)) * deriv W x + Λ := by
  simp

/-- Second-order Schrödinger partner operator
$\mathcal{H}_\pm \psi(x) = -\frac{\hbar^2}{2m} \partial^2\psi(x) + V_\pm(x)\psi(x) -
\Lambda\psi(x)$, with the corrected kinetic sign $-\frac{\hbar^2}{2m}\partial^2$ for both
$\mathcal{H}_+$ (`plus = true`) and $\mathcal{H}_-$ (`plus = false`). -/
noncomputable def sqmSchrodingerOp (plus : Bool) (m ℏ : ℝ) (W : ℝ → ℝ) (Λ : ℝ)
    (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * iteratedDeriv 2 ψ x +
    (sqmPartnerPot plus m ℏ W Λ x : ℂ) * ψ x - (Λ : ℂ) * ψ x

/-- Definitional expansion of `sqmSchrodingerOp`. -/
lemma sqmSchrodingerOp_def (plus : Bool) (m ℏ : ℝ) (W : ℝ → ℝ) (Λ : ℝ) :
    sqmSchrodingerOp plus m ℏ W Λ = fun ψ x ↦
      -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * iteratedDeriv 2 ψ x +
        (sqmPartnerPot plus m ℏ W Λ x : ℂ) * ψ x - (Λ : ℂ) * ψ x := rfl

/-- Pointwise evaluation of `sqmSchrodingerOp`. -/
@[simp, grind =] lemma sqmSchrodingerOp_apply (plus : Bool) (m ℏ : ℝ) (W : ℝ → ℝ) (Λ : ℝ)
    (ψ : ℝ → ℂ) (x : ℝ) :
    sqmSchrodingerOp plus m ℏ W Λ ψ x =
      -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * iteratedDeriv 2 ψ x +
        (sqmPartnerPot plus m ℏ W Λ x : ℂ) * ψ x - (Λ : ℂ) * ψ x := rfl

/-- Complex scalar homogeneity of `sqmSchrodingerOp`. -/
lemma sqmSchrodingerOp_const_mul (plus : Bool) (m ℏ : ℝ) (W : ℝ → ℝ) (Λ : ℝ)
    (E : ℂ) (ψ : ℝ → ℂ) :
    sqmSchrodingerOp plus m ℏ W Λ (fun y ↦ E * ψ y) =
      fun x ↦ E * sqmSchrodingerOp plus m ℏ W Λ ψ x := by
  ext x
  simp only [sqmSchrodingerOp_apply, iteratedDeriv_const_mul_field]
  ring

private lemma hasDerivAt_ofReal_id (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t) using 1
  · rfl
  · simp

private lemma deriv_ofReal_comp {W : ℝ → ℝ} {x : ℝ} (hW : DifferentiableAt ℝ W x) :
    deriv (fun y ↦ (W y : ℂ)) x = ((deriv W x : ℝ) : ℂ) :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hW.hasDerivAt).deriv

private lemma differentiableAt_ofReal_comp {W : ℝ → ℝ} {x : ℝ} (hW : DifferentiableAt ℝ W x) :
    DifferentiableAt ℝ (fun y ↦ (W y : ℂ)) x :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hW.hasDerivAt).differentiableAt

private lemma deriv_firstOrder_op {c : ℂ} {W : ℝ → ℝ} {ψ : ℝ → ℂ} {x : ℝ}
    (hW : DifferentiableAt ℝ W x) (hψ : ContDiffAt ℝ 2 ψ x) :
    deriv (fun y ↦ c * deriv ψ y + (W y : ℂ) * ψ y) x =
      c * deriv (deriv ψ) x + ((deriv W x : ℝ) : ℂ) * ψ x + (W x : ℂ) * deriv ψ x := by
  have hψ1 : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by simp)
  have hψ2 : DifferentiableAt ℝ (deriv ψ) x :=
    (hψ.derivWithin (m := 1) (n := 2) (by norm_num)).differentiableAt (by simp)
  have hWc : DifferentiableAt ℝ (fun y ↦ (W y : ℂ)) x := differentiableAt_ofReal_comp hW
  have hd := ((hψ2.hasDerivAt.const_mul c).add (hWc.hasDerivAt.mul hψ1.hasDerivAt)).deriv
  change deriv (fun y ↦ c * deriv ψ y + (W y : ℂ) * ψ y) x = _ at hd
  rw [deriv_ofReal_comp hW] at hd
  rw [hd]
  ring

private lemma coeff_sq_eq {m ℏ : ℝ} (hm : 0 < m) :
    (ℏ / Real.sqrt (2 * m)) ^ 2 = ℏ ^ 2 / (2 * m) := by
  rw [div_pow, Real.sq_sqrt (by positivity)]

private lemma iteratedDeriv_two_eq {ψ : ℝ → ℂ} {x : ℝ} :
    iteratedDeriv 2 ψ x = deriv (deriv ψ) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- Factorization of the upper SUSY partner Hamiltonian: for $m > 0$, differentiable $W$ at $x$,
and $C^2$ wavefunction $\psi$ at $x$,
$\mathcal{L}^\dagger \mathcal{L} \psi(x) = -\frac{\hbar^2}{2m}\partial^2\psi(x) +
V_+(x)\psi(x) - \Lambda\psi(x)$. -/
theorem sqmPlusOp_eq_sqmSchrodingerOp {m ℏ : ℝ} {W : ℝ → ℝ} {Λ : ℝ} {ψ : ℝ → ℂ} {x : ℝ}
    (hm : 0 < m) (hW : DifferentiableAt ℝ W x) (hψ : ContDiffAt ℝ 2 ψ x) :
    sqmPlusOp m ℏ W ψ x = sqmSchrodingerOp true m ℏ W Λ ψ x := by
  have hsq : ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) ^ 2 = ((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, coeff_sq_eq hm]
  push_cast at hsq
  have hd := deriv_firstOrder_op (c := ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ)) hW hψ
  rw [sqmPlusOp_apply, sqmRaiseOp_apply]
  change -((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) *
      deriv (fun y ↦ ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) * deriv ψ y + (W y : ℂ) * ψ y) x +
      (W x : ℂ) * sqmLowerOp m ℏ W ψ x =
    sqmSchrodingerOp true m ℏ W Λ ψ x
  rw [hd, sqmLowerOp_apply, sqmSchrodingerOp_apply, sqmPartnerPot_apply, iteratedDeriv_two_eq]
  simp only [↓reduceIte, one_mul]
  push_cast
  linear_combination -(deriv (deriv ψ) x) * hsq

/-- Factorization of the lower SUSY partner Hamiltonian: for $m > 0$, differentiable $W$ at $x$,
and $C^2$ wavefunction $\psi$ at $x$,
$\mathcal{L} \mathcal{L}^\dagger \psi(x) = -\frac{\hbar^2}{2m}\partial^2\psi(x) +
V_-(x)\psi(x) - \Lambda\psi(x)$. -/
theorem sqmMinusOp_eq_sqmSchrodingerOp {m ℏ : ℝ} {W : ℝ → ℝ} {Λ : ℝ} {ψ : ℝ → ℂ} {x : ℝ}
    (hm : 0 < m) (hW : DifferentiableAt ℝ W x) (hψ : ContDiffAt ℝ 2 ψ x) :
    sqmMinusOp m ℏ W ψ x = sqmSchrodingerOp false m ℏ W Λ ψ x := by
  have hsq : ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) ^ 2 = ((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, coeff_sq_eq hm]
  push_cast at hsq
  have hd := deriv_firstOrder_op (c := -((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ)) hW hψ
  rw [sqmMinusOp_apply, sqmLowerOp_apply]
  change ((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) *
      deriv (fun y ↦ -((ℏ / Real.sqrt (2 * m) : ℝ) : ℂ) * deriv ψ y + (W y : ℂ) * ψ y) x +
      (W x : ℂ) * sqmRaiseOp m ℏ W ψ x =
    sqmSchrodingerOp false m ℏ W Λ ψ x
  rw [hd, sqmRaiseOp_apply, sqmSchrodingerOp_apply, sqmPartnerPot_apply, iteratedDeriv_two_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, sub_neg_eq_add]
  push_cast
  linear_combination -(deriv (deriv ψ) x) * hsq

/-- **Kinetic sign discrepancy in $\mathcal{H}_-$**: Literal reading of the double-minus sign
$+\frac{\hbar^2}{2m}\partial^2 + V_-(x) - \Lambda$ fails to agree with
$\mathcal{L}\mathcal{L}^\dagger$ at $m = 1$, $\hbar = \sqrt{2}$, $W \equiv 0$, $\Lambda = 0$,
$\psi(x) = x^2$, and $x = 0$. -/
theorem erratum_sqmMinus_double_minus :
    let m : ℝ := 1
    let ℏ : ℝ := Real.sqrt 2
    let W : ℝ → ℝ := fun _ ↦ 0
    let Λ : ℝ := 0
    let ψ : ℝ → ℂ := fun x ↦ (x : ℂ) ^ 2
    let x : ℝ := 0
    ((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * iteratedDeriv 2 ψ x +
        (sqmPartnerPot false m ℏ W Λ x : ℂ) * ψ x - (Λ : ℂ) * ψ x ≠
      sqmMinusOp m ℏ W ψ x := by
  intro m ℏ W Λ ψ x
  have hcd : ContDiffAt ℝ 2 ψ x :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow 2).contDiffAt
  have hrhs : sqmMinusOp m ℏ W ψ x = sqmSchrodingerOp false m ℏ W Λ ψ x :=
    sqmMinusOp_eq_sqmSchrodingerOp (by positivity) (differentiableAt_const 0) hcd
  rw [hrhs]
  have hd1 : deriv ψ = fun t : ℝ ↦ (2 : ℂ) * (t : ℂ) := by
    ext t
    have hmul := ((hasDerivAt_ofReal_id t).mul (hasDerivAt_ofReal_id t)).deriv
    have hfun : (fun s : ℝ ↦ (s : ℂ)) * (fun s : ℝ ↦ (s : ℂ)) = ψ := by
      ext s; simp [ψ, sq]
    rw [hfun] at hmul
    rw [hmul]
    ring
  have h2 : iteratedDeriv 2 ψ x = 2 := by
    rw [iteratedDeriv_two_eq, hd1]
    have hlin : HasDerivAt (fun t : ℝ ↦ (2 : ℂ) * (t : ℂ)) 2 x := by
      convert (hasDerivAt_ofReal_id x).const_mul 2 using 1
      simp
    exact hlin.deriv
  have hsq : ℏ ^ 2 / (2 * m) = 1 := by simp [ℏ, m]
  simp only [sqmSchrodingerOp_apply, sqmPartnerPot_apply, hsq, Complex.ofReal_one, h2, W, Λ, ψ, x]
  norm_num

end PartnerSchrodinger

end Papers.arxiv_2101_03922
