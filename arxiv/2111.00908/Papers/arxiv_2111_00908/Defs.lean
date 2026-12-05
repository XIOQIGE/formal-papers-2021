module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Jonas Sjöstrand, Ferdi Aryasetiawan,
   "Magnon-phonon coupling from a crossing symmetric screened interaction", arXiv:2111.00908
   (v1), https://arxiv.org/abs/2111.00908. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates

/-!
# Crossing-Symmetric Interaction, Fermionic Fock Space, and Pauli Four-Vectors

Foundational carriers, algebraic identities, and many-body operators for the crossing-symmetric
screened interaction formalism of Sjöstrand and Aryasetiawan (`arXiv:2111.00908v1`). All results
in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.00908».Spin`, `spinUp`, `spinDown`, `spinBar`: two-component electronic spin
  index and spin-flip involution.
* `Papers.«arxiv-2111.00908».PauliIndex`, `pauliFour`, `trace_pauliFour_mul`,
  `sum_pauliFour_mul_pauliFour`: four-vector Pauli matrices $\sigma^\mu$ ($\mu = 0, x, y, z$)
  built on `TauCeti.pauli`, trace orthogonality, and the Pauli completeness (Fierz) identity.
* `Papers.«arxiv-2111.00908».fieldPauliEquiv`, `densityPauliEquiv`: complex linear equivalences
  between $2 \times 2$ spin matrices and Pauli four-vectors in the potential and spin-density
  conventions.
* `Papers.«arxiv-2111.00908».coulombWannierIntegral`, `coulombWannierIntegral_symm`: two-body
  Coulomb integrals in a three-dimensional Wannier basis and their inversion symmetry.
* `Papers.«arxiv-2111.00908».fourVecInteraction`, `crossingInteraction`, `crossingInteraction_eq`,
  `crossingInteraction_swap_middle`, `crossingInteraction_swap_outer`,
  `crossingInteraction_self_eq_zero`: four-vector bare interaction tensor, Pauli-expanded
  crossing-symmetric interaction, exact closed form, crossing symmetries, and Pauli exclusion.
* `Papers.«arxiv-2111.00908».FockState`, `fockCreate`, `fockAnnihilate`,
  `grandCanonicalHamiltonian`, `crossingInteractionHamiltonian`,
  `crossingInteractionHamiltonian_eq_bare`, `fockAnnihilate_comm_grandCanonicalHamiltonian`:
  fermionic Fock space built on `Module.Basis.exteriorCreation` and
  `Module.Basis.exteriorContraction`, canonical anticommutation relations, equivalence of the
  bare and crossing-symmetric interaction Hamiltonians, and the exact Heisenberg commutator
  $[\hat{c}_{\sigma_1}(i_1), \hat{K}]$.
* `Papers.«arxiv-2111.00908».TwoPointField`, `FourPointKernel`, `spinDensityOfGreen`,
  `spinDensityTransposeEquiv`, `freePairPropagator`, `IsCrossingSymmetric`: spacetime-spin
  two-point and four-point kernel carriers and crossing-symmetry predicate.

## Source correspondence

* `arXiv:2111.00908v1`, Sec. II.B (`\label{secc}`): grand canonical Hamiltonian `\label{eqnew1}`,
  Wannier Coulomb integral `\label{eqtwo}`, crossing-symmetric interaction Hamiltonian
  `\label{eqKint}`, crossing symmetry `\label{crossing}`, and Pauli expansion `\label{eqvnajs}`.
* `arXiv:2111.00908v1`, Sec. II.C (`\label{secc2}`): Heisenberg commutator `\label{heis}` driving
  the equation of motion `\label{eqomm}`.
* `arXiv:2111.00908v1`, Sec. II.D (`\label{secD}`): four-vector field expansion `\label{varphi1}`
  and `\label{varphi2}`, spin-density transpose relation `\label{n}`, and spin-density four-vector
  expansion `\label{G1}`.
* `arXiv:2111.00908v1`, Sec. II.E (`\label{sfi}`): free electron-hole pair propagator
  `\label{P2}`.
-/

public section

namespace Papers.arxiv_2111_00908

open Matrix Complex MeasureTheory

/-! ### 1. Spin and Pauli Four-Vector Representation -/

/-- Electronic spin index taking two values (`0` for spin-up and `1` for spin-down). -/
abbrev Spin : Type := Fin 2

/-- Spin-up state $\uparrow$ represented as `0 : Fin 2`. -/
def spinUp : Spin := 0

/-- Spin-down state $\downarrow$ represented as `1 : Fin 2`. -/
def spinDown : Spin := 1

/-- Spin-flip involution $\bar{\sigma}$ interchanging `spinUp` and `spinDown`. -/
def spinBar (σ : Spin) : Spin := 1 - σ

theorem spinUp_def : spinUp = (0 : Spin) := (rfl)

theorem spinDown_def : spinDown = (1 : Spin) := (rfl)

theorem spinBar_def (σ : Spin) : spinBar σ = 1 - σ := (rfl)

@[simp]
theorem spinBar_spinUp : spinBar spinUp = spinDown := (rfl)

@[simp]
theorem spinBar_spinDown : spinBar spinDown = spinUp := (rfl)

/-- Applying `spinBar` twice returns the original spin index. -/
theorem spinBar_involutive : Function.Involutive spinBar := by
  intro σ
  fin_cases σ <;> rfl

@[simp]
theorem spinBar_spinBar (σ : Spin) : spinBar (spinBar σ) = σ :=
  spinBar_involutive σ

@[simp]
theorem spinUp_ne_spinDown : spinUp ≠ spinDown := by
  decide

@[simp]
theorem spinDown_ne_spinUp : spinDown ≠ spinUp := by
  decide

/-- Summation over `Spin` splits into the `spinUp` and `spinDown` contributions. -/
theorem sum_spin {M : Type*} [AddCommMonoid M] (f : Spin → M) :
    ∑ σ : Spin, f σ = f spinUp + f spinDown :=
  Fin.sum_univ_two f

/-- Four-vector Pauli index (`0` for charge $\sigma^0 = I$, `1, 2, 3` for $x, y, z$). -/
abbrev PauliIndex : Type := Fin 4

/-- Four-vector of $2 \times 2$ Pauli matrices $\sigma^\mu = (I, \sigma^x, \sigma^y, \sigma^z)$
built from the identity matrix and `TauCeti.pauli`. -/
noncomputable def pauliFour (μ : PauliIndex) : Matrix Spin Spin ℂ :=
  match μ with
  | 0 => 1
  | 1 => TauCeti.pauli ![1, 0, 0]
  | 2 => TauCeti.pauli ![0, 1, 0]
  | 3 => TauCeti.pauli ![0, 0, 1]

theorem pauliFour_def (μ : PauliIndex) :
    pauliFour μ =
      match μ with
      | 0 => 1
      | 1 => TauCeti.pauli ![1, 0, 0]
      | 2 => TauCeti.pauli ![0, 1, 0]
      | 3 => TauCeti.pauli ![0, 0, 1] :=
  (rfl)

@[simp]
theorem pauliFour_zero : pauliFour 0 = (1 : Matrix Spin Spin ℂ) := (rfl)

theorem pauliFour_one_eq : pauliFour 1 = TauCeti.pauli ![1, 0, 0] := (rfl)

theorem pauliFour_two_eq : pauliFour 2 = TauCeti.pauli ![0, 1, 0] := (rfl)

theorem pauliFour_three_eq : pauliFour 3 = TauCeti.pauli ![0, 0, 1] := (rfl)

@[simp]
theorem pauliFour_one_apply (σ₁ σ₂ : Spin) :
    pauliFour 1 σ₁ σ₂ = if σ₁ = σ₂ then 0 else 1 := by
  fin_cases σ₁ <;> fin_cases σ₂ <;> simp [pauliFour_one_eq, TauCeti.pauli_apply]

@[simp]
theorem pauliFour_two_apply (σ₁ σ₂ : Spin) :
    pauliFour 2 σ₁ σ₂ = if σ₁ = σ₂ then 0 else if σ₁ = 0 then -I else I := by
  fin_cases σ₁ <;> fin_cases σ₂ <;> simp [pauliFour_two_eq, TauCeti.pauli_apply]

@[simp]
theorem pauliFour_three_apply (σ₁ σ₂ : Spin) :
    pauliFour 3 σ₁ σ₂ = if σ₁ = σ₂ then (if σ₁ = 0 then 1 else -1) else 0 := by
  fin_cases σ₁ <;> fin_cases σ₂ <;> simp [pauliFour_three_eq, TauCeti.pauli_apply]

/-- Every matrix in the Pauli four-vector $\sigma^\mu$ is Hermitian. -/
theorem isHermitian_pauliFour (μ : PauliIndex) : (pauliFour μ).IsHermitian := by
  fin_cases μ
  · exact isHermitian_one
  · exact TauCeti.isHermitian_pauli ![1, 0, 0]
  · exact TauCeti.isHermitian_pauli ![0, 1, 0]
  · exact TauCeti.isHermitian_pauli ![0, 0, 1]

@[simp]
theorem conjTranspose_pauliFour (μ : PauliIndex) : (pauliFour μ)ᴴ = pauliFour μ :=
  (isHermitian_pauliFour μ).eq

/-- The trace of $\sigma^\mu$ is $2$ for $\mu = 0$ and $0$ for spatial indices $\mu \neq 0$. -/
theorem trace_pauliFour (μ : PauliIndex) :
    (pauliFour μ).trace = if μ = 0 then 2 else 0 := by
  fin_cases μ <;>
    simp [pauliFour_zero, pauliFour_one_eq, pauliFour_two_eq, pauliFour_three_eq]

/-- Trace orthogonality $\mathrm{tr}(\sigma^\mu \sigma^\nu) = 2 \delta_{\mu \nu}$ of the Pauli
four-vector matrices. -/
theorem trace_pauliFour_mul (μ ν : PauliIndex) :
    (pauliFour μ * pauliFour ν).trace = if μ = ν then 2 else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [pauliFour_zero, pauliFour_one_eq, pauliFour_two_eq, pauliFour_three_eq,
      TauCeti.trace_pauli_mul_pauli, dotProduct, Fin.sum_univ_three]

/-- Pauli completeness (Fierz) identity
$\sum_{\mu = 0}^3 \sigma^\mu_{\sigma_1 \sigma_2} \sigma^\mu_{\sigma_4 \sigma_3}
= 2 \delta_{\sigma_1 \sigma_3} \delta_{\sigma_4 \sigma_2}$. -/
theorem sum_pauliFour_mul_pauliFour (σ₁ σ₂ σ₃ σ₄ : Spin) :
    (∑ μ : PauliIndex, pauliFour μ σ₁ σ₂ * pauliFour μ σ₄ σ₃) =
      if σ₁ = σ₃ ∧ σ₄ = σ₂ then 2 else 0 := by
  fin_cases σ₁ <;> fin_cases σ₂ <;> fin_cases σ₃ <;> fin_cases σ₄ <;>
    simp [Fin.sum_univ_four] <;> norm_num

/-- Synthesis of a $2 \times 2$ spin matrix from a Pauli four-vector in the potential convention
$\varphi_{\sigma_1 \sigma_2} = \sum_\mu \sigma^\mu_{\sigma_1 \sigma_2} \varphi_\mu$. -/
noncomputable def fourVecToSpinMat (φ : PauliIndex → ℂ) : Matrix Spin Spin ℂ :=
  Matrix.of fun σ₁ σ₂ ↦ ∑ μ : PauliIndex, pauliFour μ σ₁ σ₂ * φ μ

theorem fourVecToSpinMat_def (φ : PauliIndex → ℂ) :
    fourVecToSpinMat φ = Matrix.of fun σ₁ σ₂ ↦ ∑ μ : PauliIndex, pauliFour μ σ₁ σ₂ * φ μ :=
  (rfl)

@[simp]
theorem fourVecToSpinMat_apply (φ : PauliIndex → ℂ) (σ₁ σ₂ : Spin) :
    fourVecToSpinMat φ σ₁ σ₂ = ∑ μ : PauliIndex, pauliFour μ σ₁ σ₂ * φ μ :=
  (rfl)

/-- Extraction of Pauli four-vector components from a $2 \times 2$ spin matrix in the potential
convention $\varphi_\mu = \frac{1}{2} \sum_{\sigma_3, \sigma_4}
\sigma^\mu_{\sigma_4 \sigma_3} \varphi_{\sigma_3 \sigma_4}$. -/
noncomputable def spinMatToFourVec (M : Matrix Spin Spin ℂ) : PauliIndex → ℂ :=
  fun μ ↦ (2 : ℂ)⁻¹ * ∑ σ₃ : Spin, ∑ σ₄ : Spin, pauliFour μ σ₄ σ₃ * M σ₃ σ₄

theorem spinMatToFourVec_def (M : Matrix Spin Spin ℂ) :
    spinMatToFourVec M =
      fun μ ↦ (2 : ℂ)⁻¹ * ∑ σ₃ : Spin, ∑ σ₄ : Spin, pauliFour μ σ₄ σ₃ * M σ₃ σ₄ :=
  (rfl)

@[simp]
theorem spinMatToFourVec_apply (M : Matrix Spin Spin ℂ) (μ : PauliIndex) :
    spinMatToFourVec M μ =
      (2 : ℂ)⁻¹ * ∑ σ₃ : Spin, ∑ σ₄ : Spin, pauliFour μ σ₄ σ₃ * M σ₃ σ₄ :=
  (rfl)

@[simp]
theorem spinMatToFourVec_fourVecToSpinMat (φ : PauliIndex → ℂ) :
    spinMatToFourVec (fourVecToSpinMat φ) = φ := by
  ext μ
  fin_cases μ <;>
    simp [Fin.sum_univ_two, Fin.sum_univ_four, mul_add, neg_mul, mul_neg, ← mul_assoc] <;>
    ring

@[simp]
theorem fourVecToSpinMat_spinMatToFourVec (M : Matrix Spin Spin ℂ) :
    fourVecToSpinMat (spinMatToFourVec M) = M := by
  ext σ₁ σ₂
  fin_cases σ₁ <;> fin_cases σ₂
  · simp [Fin.sum_univ_two, Fin.sum_univ_four]; ring
  · simp [Fin.sum_univ_two, Fin.sum_univ_four]; ring_nf; simp [I_sq]; ring
  · simp [Fin.sum_univ_two, Fin.sum_univ_four]; ring_nf; simp [I_sq]; ring
  · simp [Fin.sum_univ_two, Fin.sum_univ_four]; ring

/-- Complex linear equivalence between Pauli four-vectors and $2 \times 2$ spin matrices in the
potential convention (`\label{varphi1}` and `\label{varphi2}`). -/
noncomputable def fieldPauliEquiv : (PauliIndex → ℂ) ≃ₗ[ℂ] Matrix Spin Spin ℂ where
  toFun := fourVecToSpinMat
  invFun := spinMatToFourVec
  left_inv := spinMatToFourVec_fourVecToSpinMat
  right_inv := fourVecToSpinMat_spinMatToFourVec
  map_add' φ ψ := by
    ext σ₁ σ₂
    simp [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    ext σ₁ σ₂
    simp only [fourVecToSpinMat_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ring

@[simp]
theorem fieldPauliEquiv_apply (φ : PauliIndex → ℂ) :
    fieldPauliEquiv φ = fourVecToSpinMat φ :=
  (rfl)

@[simp]
theorem fieldPauliEquiv_symm_apply (M : Matrix Spin Spin ℂ) :
    fieldPauliEquiv.symm M = spinMatToFourVec M :=
  (rfl)

/-- Synthesis of a $2 \times 2$ spin-density matrix from a Pauli four-vector in the density
convention $\varrho_{\sigma_1 \sigma_2} = \frac{1}{2} \sum_\mu
\sigma^\mu_{\sigma_2 \sigma_1} \varrho_\mu$. -/
noncomputable def fourVecToDensityMat (ϱ : PauliIndex → ℂ) : Matrix Spin Spin ℂ :=
  Matrix.of fun σ₁ σ₂ ↦ (2 : ℂ)⁻¹ * ∑ μ : PauliIndex, pauliFour μ σ₂ σ₁ * ϱ μ

theorem fourVecToDensityMat_def (ϱ : PauliIndex → ℂ) :
    fourVecToDensityMat ϱ =
      Matrix.of fun σ₁ σ₂ ↦ (2 : ℂ)⁻¹ * ∑ μ : PauliIndex, pauliFour μ σ₂ σ₁ * ϱ μ :=
  (rfl)

@[simp]
theorem fourVecToDensityMat_apply (ϱ : PauliIndex → ℂ) (σ₁ σ₂ : Spin) :
    fourVecToDensityMat ϱ σ₁ σ₂ =
      (2 : ℂ)⁻¹ * ∑ μ : PauliIndex, pauliFour μ σ₂ σ₁ * ϱ μ :=
  (rfl)

/-- Extraction of Pauli four-vector components from a $2 \times 2$ spin-density matrix in the
density convention $\varrho_\mu = \sum_{\sigma_3, \sigma_4}
\sigma^\mu_{\sigma_3 \sigma_4} \varrho_{\sigma_3 \sigma_4}$. -/
noncomputable def densityMatToFourVec (M : Matrix Spin Spin ℂ) : PauliIndex → ℂ :=
  fun μ ↦ ∑ σ₃ : Spin, ∑ σ₄ : Spin, pauliFour μ σ₃ σ₄ * M σ₃ σ₄

theorem densityMatToFourVec_def (M : Matrix Spin Spin ℂ) :
    densityMatToFourVec M =
      fun μ ↦ ∑ σ₃ : Spin, ∑ σ₄ : Spin, pauliFour μ σ₃ σ₄ * M σ₃ σ₄ :=
  (rfl)

@[simp]
theorem densityMatToFourVec_apply (M : Matrix Spin Spin ℂ) (μ : PauliIndex) :
    densityMatToFourVec M μ =
      ∑ σ₃ : Spin, ∑ σ₄ : Spin, pauliFour μ σ₃ σ₄ * M σ₃ σ₄ :=
  (rfl)

@[simp]
theorem densityMatToFourVec_fourVecToDensityMat (ϱ : PauliIndex → ℂ) :
    densityMatToFourVec (fourVecToDensityMat ϱ) = ϱ := by
  ext μ
  fin_cases μ
  · simp [Fin.sum_univ_two, Fin.sum_univ_four]; ring
  · simp [Fin.sum_univ_two, Fin.sum_univ_four]; ring
  · simp [Fin.sum_univ_two, Fin.sum_univ_four]; ring_nf; simp [I_sq]
  · simp [Fin.sum_univ_two, Fin.sum_univ_four]; ring

@[simp]
theorem fourVecToDensityMat_densityMatToFourVec (M : Matrix Spin Spin ℂ) :
    fourVecToDensityMat (densityMatToFourVec M) = M := by
  ext σ₁ σ₂
  fin_cases σ₁ <;> fin_cases σ₂ <;>
    simp [Fin.sum_univ_two, Fin.sum_univ_four, mul_add, neg_mul, mul_neg, ← mul_assoc] <;>
    ring

/-- Complex linear equivalence between Pauli four-vectors and $2 \times 2$ spin-density matrices
(`\label{G1}`). -/
noncomputable def densityPauliEquiv : (PauliIndex → ℂ) ≃ₗ[ℂ] Matrix Spin Spin ℂ where
  toFun := fourVecToDensityMat
  invFun := densityMatToFourVec
  left_inv := densityMatToFourVec_fourVecToDensityMat
  right_inv := fourVecToDensityMat_densityMatToFourVec
  map_add' ϱ₁ ϱ₂ := by
    ext σ₁ σ₂
    simp only [fourVecToDensityMat_apply, Matrix.add_apply, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' c ϱ := by
    ext σ₁ σ₂
    simp only [fourVecToDensityMat_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ring

@[simp]
theorem densityPauliEquiv_apply (ϱ : PauliIndex → ℂ) :
    densityPauliEquiv ϱ = fourVecToDensityMat ϱ :=
  (rfl)

@[simp]
theorem densityPauliEquiv_symm_apply (M : Matrix Spin Spin ℂ) :
    densityPauliEquiv.symm M = densityMatToFourVec M :=
  (rfl)

/-- Bilinear pairing invariance between the potential and spin-density Pauli conventions:
$\sum_{\sigma_1, \sigma_2} \varphi_{\sigma_1 \sigma_2} \varrho_{\sigma_1 \sigma_2}
= \sum_\mu \varphi_\mu \varrho_\mu$. -/
theorem sum_fourVecToSpinMat_mul_fourVecToDensityMat (φ ϱ : PauliIndex → ℂ) :
    (∑ σ₁ : Spin, ∑ σ₂ : Spin, fourVecToSpinMat φ σ₁ σ₂ * fourVecToDensityMat ϱ σ₁ σ₂) =
      ∑ μ : PauliIndex, φ μ * ϱ μ := by
  simp [Fin.sum_univ_two, Fin.sum_univ_four, Matrix.one_apply]
  ring_nf
  simp only [I_sq]
  ring

/-! ### 2. Coulomb Integrals and Crossing-Symmetric Four-Point Interaction -/

/-- Two-body Coulomb integral in a three-dimensional spin-independent Wannier basis
(`\label{eqtwo}`):
$$v(i_1 i_2, i_3 i_4) = \int_{\mathbb{R}^3 \times \mathbb{R}^3}
\frac{w_{i_1}^*(x) w_{i_2}(x) w_{i_3}(y) w_{i_4}^*(y)}{\|x - y\|}\,\mathrm{d}(x, y).$$ -/
noncomputable def coulombWannierIntegral {I : Type*}
    (w : I → EuclideanSpace ℝ (Fin 3) → ℂ) (i₁ i₂ i₃ i₄ : I) : ℂ :=
  ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
    (starRingEnd ℂ (w i₁ p.1) * w i₂ p.1 * w i₃ p.2 * starRingEnd ℂ (w i₄ p.2)) /
      (‖p.1 - p.2‖ : ℂ)

theorem coulombWannierIntegral_def {I : Type*}
    (w : I → EuclideanSpace ℝ (Fin 3) → ℂ) (i₁ i₂ i₃ i₄ : I) :
    coulombWannierIntegral w i₁ i₂ i₃ i₄ =
      ∫ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        (starRingEnd ℂ (w i₁ p.1) * w i₂ p.1 * w i₃ p.2 * starRingEnd ℂ (w i₄ p.2)) /
          (‖p.1 - p.2‖ : ℂ) :=
  (rfl)

/-- Inversion symmetry $v(i_1 i_2, i_3 i_4) = v(i_4 i_3, i_2 i_1)$ of the Wannier Coulomb
integrals obtained by swapping the two integration coordinates $(x, y) \mapsto (y, x)$. -/
theorem coulombWannierIntegral_symm {I : Type*}
    (w : I → EuclideanSpace ℝ (Fin 3) → ℂ) (i₁ i₂ i₃ i₄ : I) :
    coulombWannierIntegral w i₁ i₂ i₃ i₄ = coulombWannierIntegral w i₄ i₃ i₂ i₁ := by
  rw [coulombWannierIntegral_def, coulombWannierIntegral_def]
  let f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℂ := fun p ↦
    (starRingEnd ℂ (w i₄ p.1) * w i₃ p.1 * w i₂ p.2 * starRingEnd ℂ (w i₁ p.2)) /
      (‖p.1 - p.2‖ : ℂ)
  have hfun :
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (starRingEnd ℂ (w i₁ p.1) * w i₂ p.1 * w i₃ p.2 * starRingEnd ℂ (w i₄ p.2)) /
          (‖p.1 - p.2‖ : ℂ)) = fun z ↦ f z.swap := by
    ext p
    simp only [f, Prod.fst_swap, Prod.snd_swap, norm_sub_rev p.2 p.1]
    ring
  rw [hfun, Measure.volume_eq_prod]
  exact MeasureTheory.integral_prod_swap f

/-- Bare four-vector interaction tensor
$v_{\mu_1 \mu_2}(i_1 i_2, i_3 i_4) = \frac{\delta_{\mu_1 \mu_2}}{2}
\bigl(\delta_{\mu_1, 0} v(i_1 i_2, i_3 i_4) - \frac{1}{2} v(i_1 i_3, i_2 i_4)\bigr)$. -/
noncomputable def fourVecInteraction {I : Type*} (v : I → I → I → I → ℂ)
    (μ₁ μ₂ : PauliIndex) (i₁ i₂ i₃ i₄ : I) : ℂ :=
  if μ₁ = μ₂ then
    (2 : ℂ)⁻¹ * ((if μ₁ = 0 then v i₁ i₂ i₃ i₄ else 0) - (2 : ℂ)⁻¹ * v i₁ i₃ i₂ i₄)
  else 0

theorem fourVecInteraction_def {I : Type*} (v : I → I → I → I → ℂ)
    (μ₁ μ₂ : PauliIndex) (i₁ i₂ i₃ i₄ : I) :
    fourVecInteraction v μ₁ μ₂ i₁ i₂ i₃ i₄ =
      if μ₁ = μ₂ then
        (2 : ℂ)⁻¹ * ((if μ₁ = 0 then v i₁ i₂ i₃ i₄ else 0) - (2 : ℂ)⁻¹ * v i₁ i₃ i₂ i₄)
      else 0 :=
  (rfl)

@[simp]
theorem fourVecInteraction_zero_zero {I : Type*} (v : I → I → I → I → ℂ) (i₁ i₂ i₃ i₄ : I) :
    fourVecInteraction v 0 0 i₁ i₂ i₃ i₄ =
      (2 : ℂ)⁻¹ * (v i₁ i₂ i₃ i₄ - (2 : ℂ)⁻¹ * v i₁ i₃ i₂ i₄) := by
  simp [fourVecInteraction_def]

/-- Off-diagonal Pauli components of the bare four-vector interaction vanish. -/
theorem fourVecInteraction_of_ne {I : Type*} (v : I → I → I → I → ℂ)
    {μ₁ μ₂ : PauliIndex} (h : μ₁ ≠ μ₂) (i₁ i₂ i₃ i₄ : I) :
    fourVecInteraction v μ₁ μ₂ i₁ i₂ i₃ i₄ = 0 := by
  simp [fourVecInteraction_def, h]

/-- Spatial diagonal Pauli components ($\mu \neq 0$) equal $-\frac{1}{4} v(i_1 i_3, i_2 i_4)$. -/
theorem fourVecInteraction_self_of_ne_zero {I : Type*} (v : I → I → I → I → ℂ)
    {μ : PauliIndex} (hμ : μ ≠ 0) (i₁ i₂ i₃ i₄ : I) :
    fourVecInteraction v μ μ i₁ i₂ i₃ i₄ = -((4 : ℂ)⁻¹ * v i₁ i₃ i₂ i₄) := by
  simp only [fourVecInteraction_def, ↓reduceIte, hμ, zero_sub]
  ring

/-- Pauli-expanded crossing-symmetric bare interaction (`\label{eqvnajs}`):
$$v^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(i_1 i_2, i_3 i_4)
= \sum_{\mu_1, \mu_2} \sigma^{\mu_1}_{\sigma_1 \sigma_2}
  v_{\mu_1 \mu_2}(i_1 i_2, i_3 i_4) \sigma^{\mu_2}_{\sigma_4 \sigma_3}.$$ -/
noncomputable def crossingInteraction {I : Type*} (v : I → I → I → I → ℂ)
    (σ₁ σ₂ σ₃ σ₄ : Spin) (i₁ i₂ i₃ i₄ : I) : ℂ :=
  ∑ μ₁ : PauliIndex, ∑ μ₂ : PauliIndex,
    pauliFour μ₁ σ₁ σ₂ * fourVecInteraction v μ₁ μ₂ i₁ i₂ i₃ i₄ * pauliFour μ₂ σ₄ σ₃

theorem crossingInteraction_def {I : Type*} (v : I → I → I → I → ℂ)
    (σ₁ σ₂ σ₃ σ₄ : Spin) (i₁ i₂ i₃ i₄ : I) :
    crossingInteraction v σ₁ σ₂ σ₃ σ₄ i₁ i₂ i₃ i₄ =
      ∑ μ₁ : PauliIndex, ∑ μ₂ : PauliIndex,
        pauliFour μ₁ σ₁ σ₂ * fourVecInteraction v μ₁ μ₂ i₁ i₂ i₃ i₄ * pauliFour μ₂ σ₄ σ₃ :=
  (rfl)

/-- Exact closed form of the crossing-symmetric interaction in the spin basis, derived from the
Pauli expansion via the Fierz completeness identity `sum_pauliFour_mul_pauliFour`. -/
theorem crossingInteraction_eq {I : Type*} (v : I → I → I → I → ℂ)
    (σ₁ σ₂ σ₃ σ₄ : Spin) (i₁ i₂ i₃ i₄ : I) :
    crossingInteraction v σ₁ σ₂ σ₃ σ₄ i₁ i₂ i₃ i₄ =
      (2 : ℂ)⁻¹ * ((if σ₁ = σ₂ ∧ σ₃ = σ₄ then v i₁ i₂ i₃ i₄ else 0) -
        (if σ₁ = σ₃ ∧ σ₂ = σ₄ then v i₁ i₃ i₂ i₄ else 0)) := by
  fin_cases σ₁ <;> fin_cases σ₂ <;> fin_cases σ₃ <;> fin_cases σ₄ <;>
    simp [crossingInteraction_def, fourVecInteraction_def, Fin.sum_univ_four] <;>
    ring_nf <;> simp [I_sq] <;> ring

/-- Crossing symmetry under exchange of the middle indices $(i_2, \sigma_2) \leftrightarrow
(i_3, \sigma_3)$ (`\label{crossing}`). -/
theorem crossingInteraction_swap_middle {I : Type*} (v : I → I → I → I → ℂ)
    (σ₁ σ₂ σ₃ σ₄ : Spin) (i₁ i₂ i₃ i₄ : I) :
    crossingInteraction v σ₁ σ₂ σ₃ σ₄ i₁ i₂ i₃ i₄ =
      -crossingInteraction v σ₁ σ₃ σ₂ σ₄ i₁ i₃ i₂ i₄ := by
  rw [crossingInteraction_eq, crossingInteraction_eq]
  ring

/-- Outer crossing symmetry under exchange $(i_1, \sigma_1) \leftrightarrow (i_4, \sigma_4)$
whenever $v(a b, c d) = v(d c, b a)$. -/
theorem crossingInteraction_swap_outer {I : Type*} {v : I → I → I → I → ℂ}
    (hv : ∀ a b c d, v a b c d = v d c b a)
    (σ₁ σ₂ σ₃ σ₄ : Spin) (i₁ i₂ i₃ i₄ : I) :
    crossingInteraction v σ₁ σ₂ σ₃ σ₄ i₁ i₂ i₃ i₄ =
      -crossingInteraction v σ₄ σ₂ σ₃ σ₁ i₄ i₂ i₃ i₁ := by
  rw [crossingInteraction_eq, crossingInteraction_eq, hv i₄ i₂ i₃ i₁, hv i₄ i₃ i₂ i₁]
  have h1 : (σ₄ = σ₂ ∧ σ₃ = σ₁) ↔ (σ₁ = σ₃ ∧ σ₂ = σ₄) := by tauto
  have h2 : (σ₄ = σ₃ ∧ σ₂ = σ₁) ↔ (σ₁ = σ₂ ∧ σ₃ = σ₄) := by tauto
  simp only [h1, h2]
  ring

/-- Pauli exclusion of local equal-spin interaction:
$v^{\sigma \sigma}_{\sigma \sigma}(i i, i i) = 0$. -/
@[simp]
theorem crossingInteraction_self_eq_zero {I : Type*} (v : I → I → I → I → ℂ) (σ : Spin) (i : I) :
    crossingInteraction v σ σ σ σ i i i i = 0 := by
  rw [crossingInteraction_eq]
  simp

/-! ### 3. Fermionic Fock Space and Grand Canonical Hamiltonian -/

/-- Fermionic Fock space over spatial-orbital index `I`, represented as coordinate vectors on
occupation finsets `Finset (I × Spin) → ℂ`. -/
abbrev FockState (I : Type*) : Type _ := Finset (I × Spin) → ℂ

@[instance_reducible]
private noncomputable def fockModeLinearOrder (I : Type*) [Fintype I] [DecidableEq I] :
    LinearOrder (I × Spin) :=
  let _ := (inferInstance : DecidableEq (I × Spin))
  LinearOrder.lift' (Fintype.equivFin (I × Spin)) (Fintype.equivFin (I × Spin)).injective

/-- Fermionic creation operator $\hat{c}_\sigma^\dagger(i)$ on `FockState I`, defined via
`Module.Basis.exteriorCreation`. -/
noncomputable def fockCreate {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (σ : Spin) : Module.End ℂ (FockState I) :=
  let _ : LinearOrder (I × Spin) := fockModeLinearOrder I
  (Pi.basisFun ℂ (I × Spin)).exteriorCreation (i, σ)

/-- Fermionic annihilation operator $\hat{c}_\sigma(i)$ on `FockState I`, defined via
`Module.Basis.exteriorContraction`. -/
noncomputable def fockAnnihilate {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (σ : Spin) : Module.End ℂ (FockState I) :=
  let _ : LinearOrder (I × Spin) := fockModeLinearOrder I
  (Pi.basisFun ℂ (I × Spin)).exteriorContraction (i, σ)

/-- Canonical anticommutation relation
$\hat{c}_\sigma^\dagger(i) \hat{c}_\tau(j) + \hat{c}_\tau(j) \hat{c}_\sigma^\dagger(i)
= \delta_{i j} \delta_{\sigma \tau}$. -/
theorem fockCreate_mul_fockAnnihilate_add_swap {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (σ τ : Spin) :
    fockCreate i σ * fockAnnihilate j τ + fockAnnihilate j τ * fockCreate i σ =
      if i = j ∧ σ = τ then 1 else 0 := by
  let _ : LinearOrder (I × Spin) := fockModeLinearOrder I
  have h :=
    (Pi.basisFun ℂ (I × Spin)).exteriorCreation_mul_exteriorContraction_add_swap (i, σ) (j, τ)
  change fockCreate i σ * fockAnnihilate j τ + fockAnnihilate j τ * fockCreate i σ = _ at h
  rw [h]
  by_cases hij : i = j <;> by_cases hστ : σ = τ <;> simp [hij, hστ]

/-- Fermionic creation operators anticommute:
$\hat{c}_\sigma^\dagger(i) \hat{c}_\tau^\dagger(j)
+ \hat{c}_\tau^\dagger(j) \hat{c}_\sigma^\dagger(i) = 0$. -/
theorem fockCreate_mul_fockCreate_add_swap {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (σ τ : Spin) :
    fockCreate i σ * fockCreate j τ + fockCreate j τ * fockCreate i σ = 0 := by
  let _ : LinearOrder (I × Spin) := fockModeLinearOrder I
  exact (Pi.basisFun ℂ (I × Spin)).exteriorCreation_mul_exteriorCreation_add_swap (i, σ) (j, τ)

/-- Fermionic annihilation operators anticommute:
$\hat{c}_\sigma(i) \hat{c}_\tau(j) + \hat{c}_\tau(j) \hat{c}_\sigma(i) = 0$. -/
theorem fockAnnihilate_mul_fockAnnihilate_add_swap {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (σ τ : Spin) :
    fockAnnihilate i σ * fockAnnihilate j τ + fockAnnihilate j τ * fockAnnihilate i σ = 0 := by
  let _ : LinearOrder (I × Spin) := fockModeLinearOrder I
  exact
    (Pi.basisFun ℂ (I × Spin)).exteriorContraction_mul_exteriorContraction_add_swap (i, σ) (j, τ)

/-- Swapping two fermionic annihilation operators negates their product. -/
theorem fockAnnihilate_mul_fockAnnihilate {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (σ τ : Spin) :
    fockAnnihilate i σ * fockAnnihilate j τ = -(fockAnnihilate j τ * fockAnnihilate i σ) :=
  eq_neg_of_add_eq_zero_left (fockAnnihilate_mul_fockAnnihilate_add_swap i j σ τ)

/-- Swapping two fermionic creation operators negates their product. -/
theorem fockCreate_mul_fockCreate {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (σ τ : Spin) :
    fockCreate i σ * fockCreate j τ = -(fockCreate j τ * fockCreate i σ) :=
  eq_neg_of_add_eq_zero_left (fockCreate_mul_fockCreate_add_swap i j σ τ)

private theorem fockAnnihilate_mul_fockCreate {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (σ τ : Spin) :
    fockAnnihilate j τ * fockCreate i σ =
      (if i = j ∧ σ = τ then 1 else 0) - fockCreate i σ * fockAnnihilate j τ :=
  eq_sub_of_add_eq' (fockCreate_mul_fockAnnihilate_add_swap i j σ τ)

/-- Non-interacting one-body hopping Hamiltonian
$\hat{H}_0 = \sum_{i_1, i_2, \sigma_1} h(i_1, i_2)\,
\hat{c}_{\sigma_1}^\dagger(i_1) \hat{c}_{\sigma_1}(i_2)$. -/
noncomputable def oneBodyHamiltonian {I : Type*} [Fintype I] [DecidableEq I]
    (h : I → I → ℂ) : Module.End ℂ (FockState I) :=
  ∑ i₁ : I, ∑ i₂ : I, ∑ σ₁ : Spin, h i₁ i₂ • (fockCreate i₁ σ₁ * fockAnnihilate i₂ σ₁)

theorem oneBodyHamiltonian_def {I : Type*} [Fintype I] [DecidableEq I] (h : I → I → ℂ) :
    oneBodyHamiltonian h =
      ∑ i₁ : I, ∑ i₂ : I, ∑ σ₁ : Spin, h i₁ i₂ • (fockCreate i₁ σ₁ * fockAnnihilate i₂ σ₁) :=
  (rfl)

/-- Total electron number operator
$\hat{N} = \sum_{i, \sigma} \hat{c}_\sigma^\dagger(i) \hat{c}_\sigma(i)$. -/
noncomputable def numberOperator {I : Type*} [Fintype I] [DecidableEq I] :
    Module.End ℂ (FockState I) :=
  ∑ i : I, ∑ σ : Spin, fockCreate i σ * fockAnnihilate i σ

theorem numberOperator_def {I : Type*} [Fintype I] [DecidableEq I] :
    (numberOperator : Module.End ℂ (FockState I)) =
      ∑ i : I, ∑ σ : Spin, fockCreate i σ * fockAnnihilate i σ :=
  (rfl)

/-- Bare two-body Coulomb interaction Hamiltonian in the Wannier basis:
$$\hat{K}_{\mathrm{int}}^{\mathrm{bare}} = \frac{1}{2} \sum_{i_1, i_2, i_3, i_4}
\sum_{\sigma_1, \sigma_4} v(i_1 i_2, i_3 i_4)\,
\hat{c}_{\sigma_1}^\dagger(i_1) \hat{c}_{\sigma_4}^\dagger(i_4)
\hat{c}_{\sigma_4}(i_3) \hat{c}_{\sigma_1}(i_2).$$ -/
noncomputable def bareInteractionHamiltonian {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → I → I → I → ℂ) : Module.End ℂ (FockState I) :=
  (2 : ℂ)⁻¹ • ∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ i₄ : I, ∑ σ₁ : Spin, ∑ σ₄ : Spin,
    v i₁ i₂ i₃ i₄ •
      (fockCreate i₁ σ₁ * fockCreate i₄ σ₄ * fockAnnihilate i₃ σ₄ * fockAnnihilate i₂ σ₁)

theorem bareInteractionHamiltonian_def {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → I → I → I → ℂ) :
    bareInteractionHamiltonian v =
      (2 : ℂ)⁻¹ • ∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ i₄ : I, ∑ σ₁ : Spin, ∑ σ₄ : Spin,
        v i₁ i₂ i₃ i₄ •
          (fockCreate i₁ σ₁ * fockCreate i₄ σ₄ * fockAnnihilate i₃ σ₄ * fockAnnihilate i₂ σ₁) :=
  (rfl)

/-- Grand canonical Hamiltonian $\hat{K} = \hat{H} - \mu \hat{N}$ (`\label{eqnew1}`). -/
noncomputable def grandCanonicalHamiltonian {I : Type*} [Fintype I] [DecidableEq I]
    (h : I → I → ℂ) (μ : ℝ) (v : I → I → I → I → ℂ) : Module.End ℂ (FockState I) :=
  oneBodyHamiltonian h + bareInteractionHamiltonian v - (μ : ℂ) • numberOperator

theorem grandCanonicalHamiltonian_def {I : Type*} [Fintype I] [DecidableEq I]
    (h : I → I → ℂ) (μ : ℝ) (v : I → I → I → I → ℂ) :
    grandCanonicalHamiltonian h μ v =
      oneBodyHamiltonian h + bareInteractionHamiltonian v - (μ : ℂ) • numberOperator :=
  (rfl)

/-- Crossing-symmetric reformulation of the two-body interaction Hamiltonian (`\label{eqKint}`):
$$\hat{K}_{\mathrm{int}} = \frac{1}{2} \sum_{i_1, i_2, i_3, i_4}
\sum_{\sigma_1, \sigma_2, \sigma_3, \sigma_4}
v^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(i_1 i_2, i_3 i_4)\,
\hat{c}_{\sigma_1}^\dagger(i_1) \hat{c}_{\sigma_4}^\dagger(i_4)
\hat{c}_{\sigma_3}(i_3) \hat{c}_{\sigma_2}(i_2).$$ -/
noncomputable def crossingInteractionHamiltonian {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → I → I → I → ℂ) : Module.End ℂ (FockState I) :=
  (2 : ℂ)⁻¹ •
    ∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ i₄ : I,
      ∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
        crossingInteraction v σ₁ σ₂ σ₃ σ₄ i₁ i₂ i₃ i₄ •
          (fockCreate i₁ σ₁ * fockCreate i₄ σ₄ * fockAnnihilate i₃ σ₃ * fockAnnihilate i₂ σ₂)

theorem crossingInteractionHamiltonian_def {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → I → I → I → ℂ) :
    crossingInteractionHamiltonian v =
      (2 : ℂ)⁻¹ •
        ∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ i₄ : I,
          ∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
            crossingInteraction v σ₁ σ₂ σ₃ σ₄ i₁ i₂ i₃ i₄ •
              (fockCreate i₁ σ₁ * fockCreate i₄ σ₄ *
                fockAnnihilate i₃ σ₃ * fockAnnihilate i₂ σ₂) :=
  (rfl)

private lemma spin_sum_crossingInteraction {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → I → I → I → ℂ) (i₁ i₂ i₃ i₄ : I) :
    (∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
        crossingInteraction v σ₁ σ₂ σ₃ σ₄ i₁ i₂ i₃ i₄ •
          (fockCreate i₁ σ₁ * fockCreate i₄ σ₄ * fockAnnihilate i₃ σ₃ * fockAnnihilate i₂ σ₂)) =
      (2 : ℂ)⁻¹ • (∑ σ₁ : Spin, ∑ σ₄ : Spin,
        v i₁ i₂ i₃ i₄ •
          (fockCreate i₁ σ₁ * fockCreate i₄ σ₄ * fockAnnihilate i₃ σ₄ * fockAnnihilate i₂ σ₁)) +
      (2 : ℂ)⁻¹ • (∑ σ₁ : Spin, ∑ σ₄ : Spin,
        v i₁ i₃ i₂ i₄ •
          (fockCreate i₁ σ₁ * fockCreate i₄ σ₄ *
            fockAnnihilate i₂ σ₄ * fockAnnihilate i₃ σ₁)) := by
  have hanti : ∀ σ₁ σ₄ : Spin,
      fockCreate i₁ σ₁ * fockCreate i₄ σ₄ * fockAnnihilate i₃ σ₁ * fockAnnihilate i₂ σ₄ =
        -(fockCreate i₁ σ₁ * fockCreate i₄ σ₄ * fockAnnihilate i₂ σ₄ * fockAnnihilate i₃ σ₁) := by
    intro σ₁ σ₄
    rw [mul_assoc (fockCreate i₁ σ₁ * fockCreate i₄ σ₄),
      fockAnnihilate_mul_fockAnnihilate i₃ i₂ σ₁ σ₄, mul_neg, ← mul_assoc]
  simp only [Fin.sum_univ_two, crossingInteraction_eq, Fin.isValue, and_self, zero_ne_one,
    one_ne_zero, and_false, false_and, ↓reduceIte, sub_zero, zero_sub, sub_self, hanti, smul_neg]
  module

/-- The crossing-symmetric interaction Hamiltonian `\label{eqKint}` equals the bare Coulomb
interaction term in `\label{eqnew1}` by fermionic anticommutation of annihilation operators. -/
theorem crossingInteractionHamiltonian_eq_bare {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → I → I → I → ℂ) :
    crossingInteractionHamiltonian v = bareInteractionHamiltonian v := by
  rw [crossingInteractionHamiltonian_def, bareInteractionHamiltonian_def]
  refine congrArg ((2 : ℂ)⁻¹ • ·) ?_
  let S : I → I → I → I → Module.End ℂ (FockState I) := fun i₁ i₂ i₃ i₄ ↦
    ∑ σ₁ : Spin, ∑ σ₄ : Spin,
      v i₁ i₂ i₃ i₄ •
        (fockCreate i₁ σ₁ * fockCreate i₄ σ₄ * fockAnnihilate i₃ σ₄ * fockAnnihilate i₂ σ₁)
  have step1 :
      (∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ i₄ : I,
        ∑ σ₁ : Spin, ∑ σ₂ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
          crossingInteraction v σ₁ σ₂ σ₃ σ₄ i₁ i₂ i₃ i₄ •
            (fockCreate i₁ σ₁ * fockCreate i₄ σ₄ *
              fockAnnihilate i₃ σ₃ * fockAnnihilate i₂ σ₂)) =
        (2 : ℂ)⁻¹ • (∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ i₄ : I, S i₁ i₂ i₃ i₄) +
        (2 : ℂ)⁻¹ • (∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ i₄ : I, S i₁ i₃ i₂ i₄) := by
    calc
      _ = ∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ i₄ : I,
            ((2 : ℂ)⁻¹ • S i₁ i₂ i₃ i₄ + (2 : ℂ)⁻¹ • S i₁ i₃ i₂ i₄) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
            Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun i₄ _ ↦ ?_
          exact spin_sum_crossingInteraction v i₁ i₂ i₃ i₄
      _ = (2 : ℂ)⁻¹ • (∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ i₄ : I, S i₁ i₂ i₃ i₄) +
          (2 : ℂ)⁻¹ • (∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ i₄ : I, S i₁ i₃ i₂ i₄) := by
          simp only [Finset.sum_add_distrib, Finset.smul_sum]
  have hswap :
      (∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ i₄ : I, S i₁ i₃ i₂ i₄) =
        ∑ i₁ : I, ∑ i₂ : I, ∑ i₃ : I, ∑ i₄ : I, S i₁ i₂ i₃ i₄ :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [step1, hswap, ← add_smul, (by norm_num : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1), one_smul]

private lemma mul_sum_sub_sum_mul {A ι : Type*} [Ring A] (s : Finset ι) (x : A) (f : ι → A) :
    x * (∑ i ∈ s, f i) - (∑ i ∈ s, f i) * x = ∑ i ∈ s, (x * f i - f i * x) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

private lemma fockAnnihilate_comm_quadratic {I : Type*} [Fintype I] [DecidableEq I]
    (i₁ j₁ j₂ : I) (σ₁ τ₁ τ₂ : Spin) :
    fockAnnihilate i₁ σ₁ * (fockCreate j₁ τ₁ * fockAnnihilate j₂ τ₂) -
        (fockCreate j₁ τ₁ * fockAnnihilate j₂ τ₂) * fockAnnihilate i₁ σ₁ =
      if j₁ = i₁ ∧ τ₁ = σ₁ then fockAnnihilate j₂ τ₂ else 0 := by
  calc
    fockAnnihilate i₁ σ₁ * (fockCreate j₁ τ₁ * fockAnnihilate j₂ τ₂) -
        (fockCreate j₁ τ₁ * fockAnnihilate j₂ τ₂) * fockAnnihilate i₁ σ₁
      = (fockAnnihilate i₁ σ₁ * fockCreate j₁ τ₁) * fockAnnihilate j₂ τ₂ -
          fockCreate j₁ τ₁ * (fockAnnihilate j₂ τ₂ * fockAnnihilate i₁ σ₁) := by
        simp only [mul_assoc]
    _ = ((if j₁ = i₁ ∧ τ₁ = σ₁ then 1 else 0) - fockCreate j₁ τ₁ * fockAnnihilate i₁ σ₁) *
          fockAnnihilate j₂ τ₂ -
          fockCreate j₁ τ₁ * (-(fockAnnihilate i₁ σ₁ * fockAnnihilate j₂ τ₂)) := by
        rw [fockAnnihilate_mul_fockCreate j₁ i₁ τ₁ σ₁,
          fockAnnihilate_mul_fockAnnihilate j₂ i₁ τ₂ σ₁]
    _ = (if j₁ = i₁ ∧ τ₁ = σ₁ then 1 else 0) * fockAnnihilate j₂ τ₂ := by
        rw [sub_mul, mul_neg, sub_neg_eq_add, mul_assoc]
        abel
    _ = if j₁ = i₁ ∧ τ₁ = σ₁ then fockAnnihilate j₂ τ₂ else 0 := by
        split_ifs <;> simp

private lemma fockAnnihilate_comm_quartic {I : Type*} [Fintype I] [DecidableEq I]
    (i₁ j₁ j₂ j₃ j₄ : I) (σ₁ τ₁ τ₂ τ₃ τ₄ : Spin) :
    fockAnnihilate i₁ σ₁ *
        (fockCreate j₁ τ₁ * fockCreate j₄ τ₄ * fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) -
      (fockCreate j₁ τ₁ * fockCreate j₄ τ₄ * fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) *
        fockAnnihilate i₁ σ₁ =
      (if j₁ = i₁ ∧ τ₁ = σ₁ then
        fockCreate j₄ τ₄ * fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂ else 0) -
      (if j₄ = i₁ ∧ τ₄ = σ₁ then
        fockCreate j₁ τ₁ * fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂ else 0) := by
  let δ₁ : Module.End ℂ (FockState I) := if j₁ = i₁ ∧ τ₁ = σ₁ then 1 else 0
  let δ₄ : Module.End ℂ (FockState I) := if j₄ = i₁ ∧ τ₄ = σ₁ then 1 else 0
  have hc1 : fockAnnihilate i₁ σ₁ * fockCreate j₁ τ₁ =
      δ₁ - fockCreate j₁ τ₁ * fockAnnihilate i₁ σ₁ :=
    fockAnnihilate_mul_fockCreate j₁ i₁ τ₁ σ₁
  have hc4 : fockAnnihilate i₁ σ₁ * fockCreate j₄ τ₄ =
      δ₄ - fockCreate j₄ τ₄ * fockAnnihilate i₁ σ₁ :=
    fockAnnihilate_mul_fockCreate j₄ i₁ τ₄ σ₁
  have ha : fockAnnihilate i₁ σ₁ * (fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) =
      (fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) * fockAnnihilate i₁ σ₁ := by
    calc
      fockAnnihilate i₁ σ₁ * (fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂)
        = (fockAnnihilate i₁ σ₁ * fockAnnihilate j₃ τ₃) * fockAnnihilate j₂ τ₂ :=
          (mul_assoc _ _ _).symm
      _ = (-(fockAnnihilate j₃ τ₃ * fockAnnihilate i₁ σ₁)) * fockAnnihilate j₂ τ₂ := by
          rw [fockAnnihilate_mul_fockAnnihilate i₁ j₃ σ₁ τ₃]
      _ = -(fockAnnihilate j₃ τ₃ * (fockAnnihilate i₁ σ₁ * fockAnnihilate j₂ τ₂)) := by
          rw [neg_mul, mul_assoc]
      _ = -(fockAnnihilate j₃ τ₃ * (-(fockAnnihilate j₂ τ₂ * fockAnnihilate i₁ σ₁))) := by
          rw [fockAnnihilate_mul_fockAnnihilate i₁ j₂ σ₁ τ₂]
      _ = (fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) * fockAnnihilate i₁ σ₁ := by
          rw [mul_neg, neg_neg, mul_assoc]
  have hmain :
      fockAnnihilate i₁ σ₁ *
          (fockCreate j₁ τ₁ * fockCreate j₄ τ₄ * fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) -
        (fockCreate j₁ τ₁ * fockCreate j₄ τ₄ * fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) *
          fockAnnihilate i₁ σ₁ =
        δ₁ * (fockCreate j₄ τ₄ * fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) -
          fockCreate j₁ τ₁ * δ₄ * (fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) := by
    calc
      fockAnnihilate i₁ σ₁ *
          (fockCreate j₁ τ₁ * fockCreate j₄ τ₄ * fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) -
        (fockCreate j₁ τ₁ * fockCreate j₄ τ₄ * fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) *
          fockAnnihilate i₁ σ₁
        = ((fockAnnihilate i₁ σ₁ * fockCreate j₁ τ₁) * fockCreate j₄ τ₄) *
            (fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) -
            (fockCreate j₁ τ₁ * fockCreate j₄ τ₄) *
              ((fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) * fockAnnihilate i₁ σ₁) := by
          simp only [mul_assoc]
      _ = δ₁ * (fockCreate j₄ τ₄ * fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) -
            (fockCreate j₁ τ₁ * (fockAnnihilate i₁ σ₁ * fockCreate j₄ τ₄)) *
              (fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) -
            (fockCreate j₁ τ₁ * fockCreate j₄ τ₄) *
              ((fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) * fockAnnihilate i₁ σ₁) := by
          rw [hc1, sub_mul, sub_mul]
          simp only [mul_assoc]
      _ = δ₁ * (fockCreate j₄ τ₄ * fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) -
            fockCreate j₁ τ₁ * δ₄ * (fockAnnihilate j₃ τ₃ * fockAnnihilate j₂ τ₂) := by
          rw [hc4, mul_sub, sub_mul, ← sub_add]
          simp only [mul_assoc]
          rw [ha]
          simp only [mul_assoc]
          abel
  rw [hmain]
  congr 1
  · simp only [δ₁]; split_ifs <;> simp
  · simp only [δ₄]; split_ifs <;> simp [mul_assoc]

private lemma fockAnnihilate_comm_oneBodyHamiltonian {I : Type*} [Fintype I] [DecidableEq I]
    (h : I → I → ℂ) (i₁ : I) (σ₁ : Spin) :
    fockAnnihilate i₁ σ₁ * oneBodyHamiltonian h -
        oneBodyHamiltonian h * fockAnnihilate i₁ σ₁ =
      ∑ i₃ : I, h i₁ i₃ • fockAnnihilate i₃ σ₁ := by
  rw [oneBodyHamiltonian_def, mul_sum_sub_sum_mul, Finset.sum_eq_single i₁]
  · rw [mul_sum_sub_sum_mul]
    refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
    rw [mul_sum_sub_sum_mul, Finset.sum_eq_single σ₁]
    · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub,
        fockAnnihilate_comm_quadratic i₁ i₁ i₃ σ₁ σ₁ σ₁]
      simp
    · intro τ _ hne
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub,
        fockAnnihilate_comm_quadratic i₁ i₁ i₃ σ₁ τ τ]
      simp [hne]
    · simp
  · intro j₁ _ hne
    rw [mul_sum_sub_sum_mul]
    refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
    rw [mul_sum_sub_sum_mul]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub,
      fockAnnihilate_comm_quadratic i₁ j₁ j₂ σ₁ τ τ]
    simp [hne]
  · simp

private lemma fockAnnihilate_comm_numberOperator {I : Type*} [Fintype I] [DecidableEq I]
    (i₁ : I) (σ₁ : Spin) :
    fockAnnihilate i₁ σ₁ * numberOperator - numberOperator * fockAnnihilate i₁ σ₁ =
      fockAnnihilate i₁ σ₁ := by
  rw [numberOperator_def, mul_sum_sub_sum_mul, Finset.sum_eq_single i₁]
  · rw [mul_sum_sub_sum_mul, Finset.sum_eq_single σ₁]
    · rw [fockAnnihilate_comm_quadratic i₁ i₁ i₁ σ₁ σ₁ σ₁]
      simp
    · intro τ _ hne
      rw [fockAnnihilate_comm_quadratic i₁ i₁ i₁ σ₁ τ τ]
      simp [hne]
    · simp
  · intro j _ hne
    rw [mul_sum_sub_sum_mul]
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    rw [fockAnnihilate_comm_quadratic i₁ j j σ₁ τ τ]
    simp [hne]
  · simp

private lemma fockAnnihilate_comm_crossingInteractionHamiltonian
    {I : Type*} [Fintype I] [DecidableEq I] {v : I → I → I → I → ℂ}
    (hv : ∀ a b c d, v a b c d = v d c b a) (i₁ : I) (σ₁ : Spin) :
    fockAnnihilate i₁ σ₁ * crossingInteractionHamiltonian v -
        crossingInteractionHamiltonian v * fockAnnihilate i₁ σ₁ =
      ∑ i₃ : I, ∑ i₄ : I, ∑ i₅ : I, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin,
        crossingInteraction v σ₁ σ₃ σ₄ σ₅ i₁ i₃ i₄ i₅ •
          (fockCreate i₅ σ₅ * fockAnnihilate i₄ σ₄ * fockAnnihilate i₃ σ₃) := by
  rw [crossingInteractionHamiltonian_def, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  let T : Module.End ℂ (FockState I) :=
    ∑ i₃ : I, ∑ i₄ : I, ∑ i₅ : I, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin,
      crossingInteraction v σ₁ σ₃ σ₄ σ₅ i₁ i₃ i₄ i₅ •
        (fockCreate i₅ σ₅ * fockAnnihilate i₄ σ₄ * fockAnnihilate i₃ σ₃)
  let A : I → I → I → I → Spin → Spin → Spin → Spin → Module.End ℂ (FockState I) :=
    fun j₁ i₃ i₄ i₅ τ₁ σ₃ σ₄ σ₅ ↦
      if j₁ = i₁ ∧ τ₁ = σ₁ then
        crossingInteraction v τ₁ σ₃ σ₄ σ₅ j₁ i₃ i₄ i₅ •
          (fockCreate i₅ σ₅ * fockAnnihilate i₄ σ₄ * fockAnnihilate i₃ σ₃)
      else 0
  let B : I → I → I → I → Spin → Spin → Spin → Spin → Module.End ℂ (FockState I) :=
    fun i₅ i₃ i₄ j₄ σ₅ σ₃ σ₄ τ₄ ↦
      if j₄ = i₁ ∧ τ₄ = σ₁ then
        crossingInteraction v σ₅ σ₃ σ₄ τ₄ i₅ i₃ i₄ j₄ •
          (fockCreate i₅ σ₅ * fockAnnihilate i₄ σ₄ * fockAnnihilate i₃ σ₃)
      else 0
  have hpush :
      fockAnnihilate i₁ σ₁ *
          (∑ j₁ : I, ∑ i₃ : I, ∑ i₄ : I, ∑ i₅ : I,
            ∑ τ₁ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin,
              crossingInteraction v τ₁ σ₃ σ₄ σ₅ j₁ i₃ i₄ i₅ •
                (fockCreate j₁ τ₁ * fockCreate i₅ σ₅ *
                  fockAnnihilate i₄ σ₄ * fockAnnihilate i₃ σ₃)) -
        (∑ j₁ : I, ∑ i₃ : I, ∑ i₄ : I, ∑ i₅ : I,
          ∑ τ₁ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin,
            crossingInteraction v τ₁ σ₃ σ₄ σ₅ j₁ i₃ i₄ i₅ •
              (fockCreate j₁ τ₁ * fockCreate i₅ σ₅ *
                fockAnnihilate i₄ σ₄ * fockAnnihilate i₃ σ₃)) * fockAnnihilate i₁ σ₁ =
        (∑ j₁ : I, ∑ i₃ : I, ∑ i₄ : I, ∑ i₅ : I,
          ∑ τ₁ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, A j₁ i₃ i₄ i₅ τ₁ σ₃ σ₄ σ₅) -
        (∑ i₅ : I, ∑ i₃ : I, ∑ i₄ : I, ∑ j₄ : I,
          ∑ σ₅ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ τ₄ : Spin, B i₅ i₃ i₄ j₄ σ₅ σ₃ σ₄ τ₄) := by
    rw [mul_sum_sub_sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [mul_sum_sub_sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
    rw [mul_sum_sub_sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i₄ _ ↦ ?_
    rw [mul_sum_sub_sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j₄ _ ↦ ?_
    rw [mul_sum_sub_sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [mul_sum_sub_sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ₃ _ ↦ ?_
    rw [mul_sum_sub_sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ₄ _ ↦ ?_
    rw [mul_sum_sub_sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ₄ _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, fockAnnihilate_comm_quartic, smul_sub]
    simp only [A, B, smul_ite, smul_zero]
  have hA :
      (∑ j₁ : I, ∑ i₃ : I, ∑ i₄ : I, ∑ i₅ : I,
        ∑ τ₁ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin, A j₁ i₃ i₄ i₅ τ₁ σ₃ σ₄ σ₅) = T := by
    rw [Finset.sum_eq_single i₁]
    · refine Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun i₄ _ ↦
        Finset.sum_congr rfl fun i₅ _ ↦ ?_
      rw [Finset.sum_eq_single σ₁]
      · simp [A]
      · intro τ₁ _ hne; simp [A, hne]
      · simp
    · intro j₁ _ hne; simp [A, hne]
    · simp
  have hB :
      (∑ i₅ : I, ∑ i₃ : I, ∑ i₄ : I, ∑ j₄ : I,
        ∑ σ₅ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ τ₄ : Spin, B i₅ i₃ i₄ j₄ σ₅ σ₃ σ₄ τ₄) = -T := by
    have hcol :
        (∑ i₅ : I, ∑ i₃ : I, ∑ i₄ : I, ∑ j₄ : I,
          ∑ σ₅ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ τ₄ : Spin, B i₅ i₃ i₄ j₄ σ₅ σ₃ σ₄ τ₄) =
          ∑ i₅ : I, ∑ i₃ : I, ∑ i₄ : I, ∑ σ₅ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
            crossingInteraction v σ₅ σ₃ σ₄ σ₁ i₅ i₃ i₄ i₁ •
              (fockCreate i₅ σ₅ * fockAnnihilate i₄ σ₄ * fockAnnihilate i₃ σ₃) := by
      refine Finset.sum_congr rfl fun i₅ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦
        Finset.sum_congr rfl fun i₄ _ ↦ ?_
      rw [Finset.sum_eq_single i₁]
      · refine Finset.sum_congr rfl fun σ₅ _ ↦ Finset.sum_congr rfl fun σ₃ _ ↦
          Finset.sum_congr rfl fun σ₄ _ ↦ ?_
        rw [Finset.sum_eq_single σ₁]
        · simp [B]
        · intro τ₄ _ hne; simp [B, hne]
        · simp
      · intro j₄ _ hne; simp [B, hne]
      · simp
    have hneg :
        (∑ i₅ : I, ∑ i₃ : I, ∑ i₄ : I, ∑ σ₅ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
          crossingInteraction v σ₅ σ₃ σ₄ σ₁ i₅ i₃ i₄ i₁ •
            (fockCreate i₅ σ₅ * fockAnnihilate i₄ σ₄ * fockAnnihilate i₃ σ₃)) =
          -(∑ i₅ : I, ∑ i₃ : I, ∑ i₄ : I, ∑ σ₅ : Spin, ∑ σ₃ : Spin, ∑ σ₄ : Spin,
            crossingInteraction v σ₁ σ₃ σ₄ σ₅ i₁ i₃ i₄ i₅ •
              (fockCreate i₅ σ₅ * fockAnnihilate i₄ σ₄ * fockAnnihilate i₃ σ₃)) := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i₅ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦
        Finset.sum_congr rfl fun i₄ _ ↦ Finset.sum_congr rfl fun σ₅ _ ↦
        Finset.sum_congr rfl fun σ₃ _ ↦ Finset.sum_congr rfl fun σ₄ _ ↦ ?_
      rw [crossingInteraction_swap_outer hv σ₅ σ₃ σ₄ σ₁ i₅ i₃ i₄ i₁, neg_smul]
    rw [hcol, hneg]
    refine congrArg Neg.neg ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₄ _ ↦ Finset.sum_congr rfl fun i₅ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ₃ _ ↦ ?_
    exact Finset.sum_comm
  rw [hpush, hA, hB, sub_neg_eq_add, ← two_smul ℂ T, smul_smul,
    (by norm_num : (2 : ℂ)⁻¹ * 2 = 1), one_smul]

/-- Exact Heisenberg commutator $[\hat{c}_{\sigma_1}(i_1), \hat{K}]$ for the grand canonical
Hamiltonian (`\label{heis}`), yielding the one-body hopping-chemical-potential drift plus the
crossing-symmetric three-fermion interaction term that drives `\label{eqomm}`. -/
theorem fockAnnihilate_comm_grandCanonicalHamiltonian {I : Type*} [Fintype I] [DecidableEq I]
    (h : I → I → ℂ) (μ : ℝ) {v : I → I → I → I → ℂ}
    (hv : ∀ a b c d, v a b c d = v d c b a) (i₁ : I) (σ₁ : Spin) :
    fockAnnihilate i₁ σ₁ * grandCanonicalHamiltonian h μ v -
        grandCanonicalHamiltonian h μ v * fockAnnihilate i₁ σ₁ =
      (∑ i₃ : I, (h i₁ i₃ - (if i₁ = i₃ then (μ : ℂ) else 0)) • fockAnnihilate i₃ σ₁) +
        ∑ i₃ : I, ∑ i₄ : I, ∑ i₅ : I, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin,
          crossingInteraction v σ₁ σ₃ σ₄ σ₅ i₁ i₃ i₄ i₅ •
            (fockCreate i₅ σ₅ * fockAnnihilate i₄ σ₄ * fockAnnihilate i₃ σ₃) := by
  rw [grandCanonicalHamiltonian_def, ← crossingInteractionHamiltonian_eq_bare]
  have hsplit :
      fockAnnihilate i₁ σ₁ *
          (oneBodyHamiltonian h + crossingInteractionHamiltonian v - (μ : ℂ) • numberOperator) -
        (oneBodyHamiltonian h + crossingInteractionHamiltonian v - (μ : ℂ) • numberOperator) *
          fockAnnihilate i₁ σ₁ =
      ((fockAnnihilate i₁ σ₁ * oneBodyHamiltonian h -
          oneBodyHamiltonian h * fockAnnihilate i₁ σ₁) -
        (μ : ℂ) • (fockAnnihilate i₁ σ₁ * numberOperator -
          numberOperator * fockAnnihilate i₁ σ₁)) +
      (fockAnnihilate i₁ σ₁ * crossingInteractionHamiltonian v -
        crossingInteractionHamiltonian v * fockAnnihilate i₁ σ₁) := by
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  rw [hsplit, fockAnnihilate_comm_oneBodyHamiltonian, fockAnnihilate_comm_numberOperator,
    fockAnnihilate_comm_crossingInteractionHamiltonian hv]
  refine congrArg (· + _) ?_
  simp_rw [sub_smul, Finset.sum_sub_distrib]
  refine congrArg (_ - ·) ?_
  symm
  rw [Finset.sum_eq_single i₁]
  · simp
  · intro i₃ _ hne; simp [hne.symm]
  · simp

/-! ### 4. Shared Spacetime-Spin Kernel Carriers -/

/-- Two-point spacetime-spin matrix field $F_{\sigma_1 \sigma_2}(x_1, x_2)$ over spacetime `X`. -/
abbrev TwoPointField (X : Type*) : Type _ := Matrix (X × Spin) (X × Spin) ℂ

/-- Four-point spacetime-spin kernel $K^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(x_1 x_2, x_3 x_4)$
represented as a matrix on pairs of spacetime-spin points. -/
abbrev FourPointKernel (X : Type*) : Type _ :=
  Matrix ((X × Spin) × (X × Spin)) ((X × Spin) × (X × Spin)) ℂ

/-- Spin-density matrix
$\varrho_{\sigma_1 \sigma_2}(1, 2) = \mathcal{G}_{\sigma_2 \sigma_1}(2, 1)$
associated to a one-electron Green's function (`\label{n}`). -/
def spinDensityOfGreen {X : Type*} (G : TwoPointField X) : TwoPointField X :=
  Matrix.of fun p₁ p₂ ↦ G p₂ p₁

theorem spinDensityOfGreen_def {X : Type*} (G : TwoPointField X) :
    spinDensityOfGreen G = Matrix.of fun p₁ p₂ ↦ G p₂ p₁ :=
  (rfl)

@[simp]
theorem spinDensityOfGreen_apply {X : Type*} (G : TwoPointField X) (p₁ p₂ : X × Spin) :
    spinDensityOfGreen G p₁ p₂ = G p₂ p₁ :=
  (rfl)

@[simp]
theorem spinDensityOfGreen_spinDensityOfGreen {X : Type*} (G : TwoPointField X) :
    spinDensityOfGreen (spinDensityOfGreen G) = G := by
  ext p₁ p₂
  rfl

/-- `spinDensityOfGreen` is an involution on `TwoPointField X`. -/
theorem spinDensityOfGreen_involutive (X : Type*) :
    Function.Involutive (spinDensityOfGreen (X := X)) :=
  spinDensityOfGreen_spinDensityOfGreen

/-- Involutive complex linear equivalence sending a Green's function $G$ to its transposed
spin-density field $\varrho(1, 2) = G(2, 1)$ (`\label{n}`). -/
def spinDensityTransposeEquiv {X : Type*} : TwoPointField X ≃ₗ[ℂ] TwoPointField X where
  toFun := spinDensityOfGreen
  invFun := spinDensityOfGreen
  left_inv := spinDensityOfGreen_spinDensityOfGreen
  right_inv := spinDensityOfGreen_spinDensityOfGreen
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

@[simp]
theorem spinDensityTransposeEquiv_apply {X : Type*} (G : TwoPointField X) :
    spinDensityTransposeEquiv G = spinDensityOfGreen G :=
  (rfl)

@[simp]
theorem spinDensityTransposeEquiv_symm {X : Type*} :
    (spinDensityTransposeEquiv (X := X)).symm = spinDensityTransposeEquiv :=
  (rfl)

/-- Free electron-hole pair propagator
$\mathcal{P}^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(12, 34)
= \mathcal{G}_{\sigma_1 \sigma_3}(1, 3) \mathcal{G}_{\sigma_4 \sigma_2}(4, 2)$ (`\label{P2}`). -/
def freePairPropagator {X : Type*} (G : TwoPointField X) : FourPointKernel X :=
  Matrix.of fun ⟨p₁, p₂⟩ ⟨p₃, p₄⟩ ↦ G p₁ p₃ * G p₄ p₂

theorem freePairPropagator_def {X : Type*} (G : TwoPointField X) :
    freePairPropagator G = Matrix.of fun ⟨p₁, p₂⟩ ⟨p₃, p₄⟩ ↦ G p₁ p₃ * G p₄ p₂ :=
  (rfl)

@[simp]
theorem freePairPropagator_apply {X : Type*} (G : TwoPointField X) (p₁ p₂ p₃ p₄ : X × Spin) :
    freePairPropagator G (p₁, p₂) (p₃, p₄) = G p₁ p₃ * G p₄ p₂ :=
  (rfl)

/-- Full crossing symmetry of a four-point spacetime-spin kernel under both middle-pair exchange
$(p_2 \leftrightarrow p_3)$ and outer-pair exchange $(p_1 \leftrightarrow p_4)$. -/
def IsCrossingSymmetric {X : Type*} (W : FourPointKernel X) : Prop :=
  (∀ p₁ p₂ p₃ p₄, W (p₁, p₂) (p₃, p₄) = -W (p₁, p₃) (p₂, p₄)) ∧
    (∀ p₁ p₂ p₃ p₄, W (p₁, p₂) (p₃, p₄) = -W (p₄, p₂) (p₃, p₁))

theorem isCrossingSymmetric_def {X : Type*} (W : FourPointKernel X) :
    IsCrossingSymmetric W ↔
      (∀ p₁ p₂ p₃ p₄, W (p₁, p₂) (p₃, p₄) = -W (p₁, p₃) (p₂, p₄)) ∧
        (∀ p₁ p₂ p₃ p₄, W (p₁, p₂) (p₃, p₄) = -W (p₄, p₂) (p₃, p₁)) :=
  Iff.rfl

/-- Middle-index antisymmetry $W(p_1 p_2, p_3 p_4) = -W(p_1 p_3, p_2 p_4)$ of a crossing-symmetric
four-point kernel. -/
theorem IsCrossingSymmetric.swap_middle {X : Type*} {W : FourPointKernel X}
    (hW : IsCrossingSymmetric W) (p₁ p₂ p₃ p₄ : X × Spin) :
    W (p₁, p₂) (p₃, p₄) = -W (p₁, p₃) (p₂, p₄) :=
  hW.1 p₁ p₂ p₃ p₄

/-- Outer-index antisymmetry $W(p_1 p_2, p_3 p_4) = -W(p_4 p_2, p_3 p_1)$ of a crossing-symmetric
four-point kernel. -/
theorem IsCrossingSymmetric.swap_outer {X : Type*} {W : FourPointKernel X}
    (hW : IsCrossingSymmetric W) (p₁ p₂ p₃ p₄ : X × Spin) :
    W (p₁, p₂) (p₃, p₄) = -W (p₄, p₂) (p₃, p₁) :=
  hW.2 p₁ p₂ p₃ p₄

/-- Simultaneous middle and outer exchange leaves a crossing-symmetric four-point kernel
invariant: $W(p_1 p_2, p_3 p_4) = W(p_4 p_3, p_2 p_1)$. -/
theorem IsCrossingSymmetric.swap_both {X : Type*} {W : FourPointKernel X}
    (hW : IsCrossingSymmetric W) (p₁ p₂ p₃ p₄ : X × Spin) :
    W (p₁, p₂) (p₃, p₄) = W (p₄, p₃) (p₂, p₁) := by
  rw [hW.swap_middle p₁ p₂ p₃ p₄, hW.swap_outer p₁ p₃ p₂ p₄, neg_neg]

/-- Coincident middle spacetime-spin arguments force a crossing-symmetric kernel to vanish. -/
theorem IsCrossingSymmetric.middle_eq_zero {X : Type*} {W : FourPointKernel X}
    (hW : IsCrossingSymmetric W) (p₁ p p₄ : X × Spin) :
    W (p₁, p) (p, p₄) = 0 := by
  have h := hW.swap_middle p₁ p p p₄
  have h2 : (2 : ℂ) * W (p₁, p) (p, p₄) = 0 := by
    calc
      (2 : ℂ) * W (p₁, p) (p, p₄) = W (p₁, p) (p, p₄) + W (p₁, p) (p, p₄) := two_mul _
      _ = -W (p₁, p) (p, p₄) + W (p₁, p) (p, p₄) := by rw [← h]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Local equal-spin exclusion $W((x, \sigma)(x, \sigma), (x, \sigma)(x, \sigma)) = 0$ for any
crossing-symmetric four-point kernel. -/
theorem IsCrossingSymmetric.self_spin_eq_zero {X : Type*} {W : FourPointKernel X}
    (hW : IsCrossingSymmetric W) (x : X) (σ : Spin) :
    W ((x, σ), (x, σ)) ((x, σ), (x, σ)) = 0 :=
  hW.middle_eq_zero (x, σ) (x, σ) (x, σ)

@[simp]
theorem IsCrossingSymmetric.zero {X : Type*} : IsCrossingSymmetric (0 : FourPointKernel X) :=
  ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

/-- Sum of two crossing-symmetric four-point kernels is crossing-symmetric. -/
theorem IsCrossingSymmetric.add {X : Type*} {W₁ W₂ : FourPointKernel X}
    (h₁ : IsCrossingSymmetric W₁) (h₂ : IsCrossingSymmetric W₂) :
    IsCrossingSymmetric (W₁ + W₂) :=
  ⟨fun p₁ p₂ p₃ p₄ ↦ by
     rw [Matrix.add_apply, Matrix.add_apply, h₁.swap_middle, h₂.swap_middle, neg_add],
   fun p₁ p₂ p₃ p₄ ↦ by
     rw [Matrix.add_apply, Matrix.add_apply, h₁.swap_outer, h₂.swap_outer, neg_add]⟩

/-- Scalar multiple of a crossing-symmetric four-point kernel is crossing-symmetric. -/
theorem IsCrossingSymmetric.smul {X : Type*} (c : ℂ) {W : FourPointKernel X}
    (hW : IsCrossingSymmetric W) : IsCrossingSymmetric (c • W) :=
  ⟨fun p₁ p₂ p₃ p₄ ↦ by
     rw [Matrix.smul_apply, Matrix.smul_apply, hW.swap_middle, smul_eq_mul, smul_eq_mul, mul_neg],
   fun p₁ p₂ p₃ p₄ ↦ by
     rw [Matrix.smul_apply, Matrix.smul_apply, hW.swap_outer, smul_eq_mul, smul_eq_mul, mul_neg]⟩

/-- Four-point kernel packaging of `crossingInteraction` on spatial orbitals `I`. -/
noncomputable def bareCrossingKernel {I : Type*} (v : I → I → I → I → ℂ) : FourPointKernel I :=
  Matrix.of fun ⟨⟨i₁, σ₁⟩, ⟨i₂, σ₂⟩⟩ ⟨⟨i₃, σ₃⟩, ⟨i₄, σ₄⟩⟩ ↦
    crossingInteraction v σ₁ σ₂ σ₃ σ₄ i₁ i₂ i₃ i₄

@[simp]
theorem bareCrossingKernel_apply {I : Type*} (v : I → I → I → I → ℂ)
    (i₁ i₂ i₃ i₄ : I) (σ₁ σ₂ σ₃ σ₄ : Spin) :
    bareCrossingKernel v ((i₁, σ₁), (i₂, σ₂)) ((i₃, σ₃), (i₄, σ₄)) =
      crossingInteraction v σ₁ σ₂ σ₃ σ₄ i₁ i₂ i₃ i₄ :=
  (rfl)

/-- Whenever $v(a b, c d) = v(d c, b a)$, the bare crossing interaction kernel satisfies
`IsCrossingSymmetric`. -/
theorem isCrossingSymmetric_bareCrossingKernel {I : Type*} {v : I → I → I → I → ℂ}
    (hv : ∀ a b c d, v a b c d = v d c b a) :
    IsCrossingSymmetric (bareCrossingKernel v) :=
  ⟨fun ⟨i₁, σ₁⟩ ⟨i₂, σ₂⟩ ⟨i₃, σ₃⟩ ⟨i₄, σ₄⟩ ↦
      crossingInteraction_swap_middle v σ₁ σ₂ σ₃ σ₄ i₁ i₂ i₃ i₄,
   fun ⟨i₁, σ₁⟩ ⟨i₂, σ₂⟩ ⟨i₃, σ₃⟩ ⟨i₄, σ₄⟩ ↦
      crossingInteraction_swap_outer hv σ₁ σ₂ σ₃ σ₄ i₁ i₂ i₃ i₄⟩

/-- The bare crossing interaction built from `coulombWannierIntegral w` satisfies full crossing
symmetry unconditionally. -/
theorem isCrossingSymmetric_coulombWannierIntegral {I : Type*}
    (w : I → EuclideanSpace ℝ (Fin 3) → ℂ) :
    IsCrossingSymmetric (bareCrossingKernel (coulombWannierIntegral w)) :=
  isCrossingSymmetric_bareCrossingKernel (coulombWannierIntegral_symm w)

end Papers.arxiv_2111_00908
