module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen E. Allahverdyan, David Petrosyan,
   "Dissipative search of an unstructured database", arXiv:2106.02703,
   https://arxiv.org/abs/2106.02703, DOI: https://doi.org/10.1103/PhysRevA.105.032447. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import PaperLib.LinearAlgebra.Matrix.Metzler

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dissipative Search of an Unstructured Database

Core definitions and foundational properties for the formalization of
A. E. Allahverdyan and D. Petrosyan, *Dissipative search of an unstructured database*,
arXiv:2106.02703 (Phys. Rev. A 105, 032447, 2022).

## Main definitions

* `searchHamiltonian`, `auxHamiltonian`, `totalEnergies`, `totalHamiltonian`:
  the oracle Hamiltonian $H_0 = \epsilon \lvert w_\ell \rangle \langle w_\ell \rvert$
  (Eq. `eq:hamo`), auxiliary spectrum Hamiltonian $H_1 = \mathrm{diag}(\eta)$, and total
  Hamiltonian $H = H_0 + H_1$.
* `exitRate`, `masterMatrix`, `SatisfiesDetailedBalance`:
  total exit rates $\gamma_k = \sum_l v_{lk}$ (Eq. `eq:cri`), the Markov master equation
  generator $A_{kl} = v_{kl} - \delta_{kl}\gamma_k$ (Eq. `eq:ME`), and detailed balance
  $v_{kl} e^{-\beta\varepsilon_l} = v_{lk} e^{-\beta\varepsilon_k}$ (Eq. `eq:detbal`).
* `gibbsPartition`, `gibbsProb`, `errorProb`, `gibbsDensity`:
  Gibbs equilibrium probabilities $p_k^{(\mathrm{eq})} = Z^{-1} e^{-\beta\varepsilon_k}$,
  search error probability $P_{\mathrm{err}} = 1 - p_\ell^{(\mathrm{eq})}$, and equilibrium
  density matrix $\rho^{(\mathrm{eq})}$.
* `symmScale`, `symmScaleInv`, `symmetrizedMatrix`:
  similarity transform $\tilde{A}_{kl} = A_{kl} e^{-\frac{\beta}{2}(\varepsilon_l - \varepsilon_k)}$
  converting a detailed-balance generator into a real symmetric matrix.
* `rankCount`, `glauberRate`, `glauberMatrix`:
  level-count normalization $n_k = \#\{j : \varepsilon_j \le \varepsilon_k\}$ and long-range
  Glauber transition rates (Eq. `eq:Grauberv`).
* `logAuxSpectrum`, `logTargetShift`, `sortedLogPerm`, `sortedLogArg`, `sortedLogEnergies`:
  the logarithmic auxiliary spectrum $\eta_k = a \ln k$ (Eq. `eq:H1spect`), target shift
  $\epsilon = -b \ln N$, and its strictly increasing energy sorting permutation for any target
  index $\ell$.
-/

public section

namespace Papers.arxiv_2106_02703

open scoped BigOperators Matrix ComplexOrder
open Matrix

section Hamiltonians

variable {ι : Type*} [DecidableEq ι]

/-- The oracle search Hamiltonian `H₀ = ε |w_ℓ⟩⟨w_ℓ|` (Eq. `eq:hamo`) in the computational basis. -/
def searchHamiltonian (ε : ℝ) (ℓ : ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun k ↦ if k = ℓ then (ε : ℂ) else 0

/-- Equation lemma for `searchHamiltonian`. -/
theorem searchHamiltonian_eq_diagonal (ε : ℝ) (ℓ : ι) :
    searchHamiltonian ε ℓ = Matrix.diagonal fun k ↦ if k = ℓ then (ε : ℂ) else 0 := by
  rfl

/-- The diagonal auxiliary Hamiltonian `H₁ = ∑ k, η_k |w_k⟩⟨w_k|` commuting with `H₀`. -/
def auxHamiltonian (η : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun k ↦ (η k : ℂ)

/-- Equation lemma for `auxHamiltonian`. -/
theorem auxHamiltonian_eq_diagonal (η : ι → ℝ) :
    auxHamiltonian η = Matrix.diagonal fun k ↦ (η k : ℂ) := by
  rfl

/-- The energy eigenvalues `ε_k` of `H = H₀ + H₁`, shifting level `ℓ` by `ε`. -/
def totalEnergies (η : ι → ℝ) (ε : ℝ) (ℓ : ι) : ι → ℝ :=
  fun k ↦ η k + if k = ℓ then ε else 0

/-- The total Hamiltonian `H = H₀ + H₁` in the computational basis. -/
def totalHamiltonian (η : ι → ℝ) (ε : ℝ) (ℓ : ι) : Matrix ι ι ℂ :=
  searchHamiltonian ε ℓ + auxHamiltonian η

/-- `totalHamiltonian` is diagonal with entries given by `totalEnergies`. -/
theorem totalHamiltonian_eq_diagonal (η : ι → ℝ) (ε : ℝ) (ℓ : ι) :
    totalHamiltonian η ε ℓ = Matrix.diagonal fun k ↦ (totalEnergies η ε ℓ k : ℂ) := by
  ext i j
  simp only [totalHamiltonian, searchHamiltonian, auxHamiltonian, totalEnergies,
    Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2
  · subst h1; push_cast; ring
  · simp
  · simp

/-- `H₀` and `H₁` commute since both are diagonal in the computational basis. -/
theorem searchHamiltonian_commute_auxHamiltonian [Fintype ι] (η : ι → ℝ) (ε : ℝ) (ℓ : ι) :
    Commute (searchHamiltonian ε ℓ) (auxHamiltonian η) := by
  simp only [Commute, SemiconjBy, searchHamiltonian, auxHamiltonian, Matrix.diagonal_mul_diagonal]
  congr 1; ext k; ring

/-- The oracle Hamiltonian `H₀` is Hermitian. -/
theorem searchHamiltonian_isHermitian (ε : ℝ) (ℓ : ι) :
    (searchHamiltonian ε ℓ).IsHermitian := by
  rw [searchHamiltonian, Matrix.isHermitian_diagonal_iff]
  intro k
  split_ifs <;> simp [IsSelfAdjoint]

/-- The auxiliary Hamiltonian `H₁` is Hermitian. -/
theorem auxHamiltonian_isHermitian (η : ι → ℝ) :
    (auxHamiltonian η).IsHermitian := by
  rw [auxHamiltonian, Matrix.isHermitian_diagonal_iff]
  intro k
  simp [IsSelfAdjoint]

/-- The total Hamiltonian `H = H₀ + H₁` is Hermitian. -/
theorem totalHamiltonian_isHermitian (η : ι → ℝ) (ε : ℝ) (ℓ : ι) :
    (totalHamiltonian η ε ℓ).IsHermitian := by
  rw [totalHamiltonian_eq_diagonal, Matrix.isHermitian_diagonal_iff]
  intro k
  simp [IsSelfAdjoint]

/-- At the target state `ℓ`, the total energy is `η ℓ + ε`. -/
@[simp]
theorem totalEnergies_target (η : ι → ℝ) (ε : ℝ) (ℓ : ι) :
    totalEnergies η ε ℓ ℓ = η ℓ + ε := by
  simp [totalEnergies]

/-- Away from the target state `ℓ`, the total energy is `η k`. -/
theorem totalEnergies_ne (η : ι → ℝ) (ε : ℝ) {ℓ k : ι} (hk : k ≠ ℓ) :
    totalEnergies η ε ℓ k = η k := by
  simp [totalEnergies, hk]

end Hamiltonians

section GibbsState

variable {ι : Type*} [Fintype ι]

/-- Partition function `Z = ∑ k, e^{-β ε_k}` of the Gibbs equilibrium state. -/
noncomputable def gibbsPartition (ε : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ k : ι, Real.exp (-(β * ε k))

/-- Gibbs equilibrium probability `p_k^{(eq)} = Z^{-1} e^{-β ε_k}` of state `k`. -/
noncomputable def gibbsProb (ε : ι → ℝ) (β : ℝ) (k : ι) : ℝ :=
  (gibbsPartition ε β)⁻¹ * Real.exp (-(β * ε k))

/-- Search error probability `P_err = 1 - p_ℓ^{(eq)}` for target state `ℓ`. -/
noncomputable def errorProb (ε : ι → ℝ) (β : ℝ) (ℓ : ι) : ℝ :=
  1 - gibbsProb ε β ℓ

/-- Equation lemma for `gibbsPartition`. -/
theorem gibbsPartition_eq_sum (ε : ι → ℝ) (β : ℝ) :
    gibbsPartition ε β = ∑ k : ι, Real.exp (-(β * ε k)) := by
  rfl

/-- Equation lemma for `gibbsProb`. -/
theorem gibbsProb_eq_inv_mul_exp (ε : ι → ℝ) (β : ℝ) (k : ι) :
    gibbsProb ε β k = (gibbsPartition ε β)⁻¹ * Real.exp (-(β * ε k)) := by
  rfl

/-- Equation lemma for `errorProb`. -/
theorem errorProb_eq_one_sub (ε : ι → ℝ) (β : ℝ) (ℓ : ι) :
    errorProb ε β ℓ = 1 - gibbsProb ε β ℓ := by
  rfl

/-- The Gibbs partition function is strictly positive on any nonempty finite state space. -/
theorem gibbsPartition_pos [Nonempty ι] (ε : ι → ℝ) (β : ℝ) :
    0 < gibbsPartition ε β := by
  unfold gibbsPartition
  exact Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Every Gibbs equilibrium probability is strictly positive. -/
theorem gibbsProb_pos [Nonempty ι] (ε : ι → ℝ) (β : ℝ) (k : ι) :
    0 < gibbsProb ε β k := by
  unfold gibbsProb
  exact mul_pos (inv_pos.mpr (gibbsPartition_pos ε β)) (Real.exp_pos _)

/-- Gibbs equilibrium probabilities are nonnegative. -/
theorem gibbsProb_nonneg (ε : ι → ℝ) (β : ℝ) (k : ι) :
    0 ≤ gibbsProb ε β k := by
  unfold gibbsProb
  have hZ : 0 ≤ gibbsPartition ε β :=
    Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le
  exact mul_nonneg (inv_nonneg.mpr hZ) (Real.exp_pos _).le

/-- Gibbs equilibrium probabilities sum to `1`. -/
theorem sum_gibbsProb [Nonempty ι] (ε : ι → ℝ) (β : ℝ) :
    ∑ k : ι, gibbsProb ε β k = 1 := by
  unfold gibbsProb
  rw [← Finset.mul_sum]
  exact inv_mul_cancel₀ (gibbsPartition_pos ε β).ne'

/-- Each Gibbs equilibrium probability is at most `1`. -/
theorem gibbsProb_le_one [Nonempty ι] (ε : ι → ℝ) (β : ℝ) (k : ι) :
    gibbsProb ε β k ≤ 1 := by
  have hsum := sum_gibbsProb ε β
  have hle : gibbsProb ε β k ≤ ∑ j : ι, gibbsProb ε β j :=
    Finset.single_le_sum (fun j _ ↦ gibbsProb_nonneg ε β j) (Finset.mem_univ k)
  linarith

/-- Equilibrium Gibbs density matrix `ρ^{(eq)} = ∑ k, p_k^{(eq)} |w_k⟩⟨w_k|`. -/
noncomputable def gibbsDensity [DecidableEq ι] (ε : ι → ℝ) (β : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun k ↦ (gibbsProb ε β k : ℂ)

/-- Equation lemma for `gibbsDensity`. -/
theorem gibbsDensity_eq_diagonal [DecidableEq ι] (ε : ι → ℝ) (β : ℝ) :
    gibbsDensity ε β = Matrix.diagonal fun k ↦ (gibbsProb ε β k : ℂ) := by
  rfl

/-- The Gibbs density matrix `gibbsDensity ε β` is a valid quantum density matrix. -/
theorem isDensityMatrix_gibbsDensity [DecidableEq ι] [Nonempty ι] (ε : ι → ℝ) (β : ℝ) :
    Cslib.Quantum.IsDensityMatrix (gibbsDensity ε β) where
  posSemidef := by
    rw [gibbsDensity, Matrix.posSemidef_diagonal_iff]
    intro k
    rw [Complex.zero_le_real]
    exact gibbsProb_nonneg ε β k
  trace_eq_one := by
    simp only [gibbsDensity, Matrix.trace_diagonal]
    rw [← Complex.ofReal_sum, sum_gibbsProb, Complex.ofReal_one]

end GibbsState

section MasterEquation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total transition (exit) rate `γ_k = ∑ l, v_{lk}` out of state `k` (Eq. `eq:cri`). -/
def exitRate (v : ι → ι → ℝ) (k : ι) : ℝ :=
  ∑ l : ι, v l k

/-- Master-equation rate matrix `A_{kl} = v_{kl} - δ_{kl} γ_k` (Eq. `eq:ME`). -/
def masterMatrix (v : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun k l ↦ v k l - if k = l then exitRate v k else 0

/-- Detailed balance condition `v_{kl} e^{-β ε_l} = v_{lk} e^{-β ε_k}` (Eq. `eq:detbal`). -/
def SatisfiesDetailedBalance (v : ι → ι → ℝ) (ε : ι → ℝ) (β : ℝ) : Prop :=
  ∀ k l : ι, v k l * Real.exp (-(β * ε l)) = v l k * Real.exp (-(β * ε k))

/-- Diagonal similarity matrix `D_{kk} = e^{-(β/2) ε_k}` for symmetrizing `A`. -/
noncomputable def symmScale (ε : ι → ℝ) (β : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun k ↦ Real.exp (-(β / 2 * ε k))

/-- Inverse diagonal similarity matrix `D⁻¹_{kk} = e^{(β/2) ε_k}`. -/
noncomputable def symmScaleInv (ε : ι → ℝ) (β : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun k ↦ Real.exp (β / 2 * ε k)

/-- Symmetrized rate matrix `Ã_{kl} = A_{kl} e^{-(β/2)(ε_l - ε_k)}` (Sec. 2 / App. B). -/
noncomputable def symmetrizedMatrix (v : ι → ι → ℝ) (ε : ι → ℝ) (β : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun k l ↦ masterMatrix v k l * Real.exp (-(β / 2 * (ε l - ε k)))

omit [DecidableEq ι] in
/-- Equation lemma for `exitRate`. -/
theorem exitRate_eq_sum (v : ι → ι → ℝ) (k : ι) :
    exitRate v k = ∑ l : ι, v l k := by
  rfl

/-- Equation lemma for `masterMatrix` entries. -/
theorem masterMatrix_apply (v : ι → ι → ℝ) (k l : ι) :
    masterMatrix v k l = v k l - if k = l then exitRate v k else 0 := by
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Characterization of `SatisfiesDetailedBalance`. -/
theorem satisfiesDetailedBalance_iff {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ} :
    SatisfiesDetailedBalance v ε β ↔
      ∀ k l : ι, v k l * Real.exp (-(β * ε l)) = v l k * Real.exp (-(β * ε k)) := by
  rfl

/-- Equation lemma for `symmetrizedMatrix` entries. -/
theorem symmetrizedMatrix_apply (v : ι → ι → ℝ) (ε : ι → ℝ) (β : ℝ) (k l : ι) :
    symmetrizedMatrix v ε β k l = masterMatrix v k l * Real.exp (-(β / 2 * (ε l - ε k))) := by
  rfl

/-- Action of `symmScale` on a vector scales coordinate `k` by `e^{-(β/2) ε_k}`. -/
theorem symmScale_mulVec (ε : ι → ℝ) (β : ℝ) (x : ι → ℝ) (k : ι) :
    (symmScale ε β *ᵥ x) k = Real.exp (-(β / 2 * ε k)) * x k := by
  simp [symmScale, Matrix.mulVec_diagonal]

/-- Action of `symmScaleInv` on a vector scales coordinate `k` by `e^{(β/2) ε_k}`. -/
theorem symmScaleInv_mulVec (ε : ι → ℝ) (β : ℝ) (x : ι → ℝ) (k : ι) :
    (symmScaleInv ε β *ᵥ x) k = Real.exp (β / 2 * ε k) * x k := by
  simp [symmScaleInv, Matrix.mulVec_diagonal]

omit [Fintype ι] in
/-- `symmScale` is symmetric (diagonal). -/
theorem symmScale_transpose (ε : ι → ℝ) (β : ℝ) :
    (symmScale ε β)ᵀ = symmScale ε β :=
  Matrix.diagonal_transpose _

omit [Fintype ι] in
/-- `symmScaleInv` is symmetric (diagonal). -/
theorem symmScaleInv_transpose (ε : ι → ℝ) (β : ℝ) :
    (symmScaleInv ε β)ᵀ = symmScaleInv ε β :=
  Matrix.diagonal_transpose _

omit [Fintype ι] in
/-- Entrywise formula for `symmScale`. -/
theorem symmScale_apply (ε : ι → ℝ) (β : ℝ) (k l : ι) :
    symmScale ε β k l = if k = l then Real.exp (-(β / 2 * ε k)) else 0 := by
  simp [symmScale, Matrix.diagonal_apply]

omit [Fintype ι] in
/-- Entrywise formula for `symmScaleInv`. -/
theorem symmScaleInv_apply (ε : ι → ℝ) (β : ℝ) (k l : ι) :
    symmScaleInv ε β k l = if k = l then Real.exp (β / 2 * ε k) else 0 := by
  simp [symmScaleInv, Matrix.diagonal_apply]

/-- Off-diagonal entries of `masterMatrix v` equal `v k l`. -/
theorem masterMatrix_apply_ne (v : ι → ι → ℝ) {k l : ι} (h : k ≠ l) :
    masterMatrix v k l = v k l := by
  simp [masterMatrix, h]

/-- Diagonal entries of `masterMatrix v` equal `v k k - exitRate v k`. -/
theorem masterMatrix_apply_diag (v : ι → ι → ℝ) (k : ι) :
    masterMatrix v k k = v k k - exitRate v k := by
  simp [masterMatrix]

/-- When `v k k = 0`, the diagonal entry of `masterMatrix v` is `-exitRate v k`. -/
theorem masterMatrix_apply_diag_of_zero (v : ι → ι → ℝ) {k : ι} (h0 : v k k = 0) :
    masterMatrix v k k = -exitRate v k := by
  simp [masterMatrix, h0]

/-- Action of `masterMatrix v` on a vector reproduces the master equation (Eq. `eq:markov`). -/
theorem masterMatrix_mulVec (v : ι → ι → ℝ) (p : ι → ℝ) (k : ι) :
    (masterMatrix v *ᵥ p) k = (∑ l : ι, v k l * p l) - p k * ∑ l : ι, v l k := by
  simp only [Matrix.mulVec, dotProduct, masterMatrix, Matrix.of_apply, exitRate, sub_mul]
  rw [Finset.sum_sub_distrib]
  congr 1
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Every column of `masterMatrix v` sums to zero. -/
theorem sum_col_masterMatrix (v : ι → ι → ℝ) (l : ι) :
    ∑ k : ι, masterMatrix v k l = 0 := by
  simp only [masterMatrix, Matrix.of_apply, exitRate]
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq']

/-- When `v k l ≥ 0` for `k ≠ l`, `masterMatrix v` is a Metzler matrix. -/
theorem masterMatrix_isMetzler {v : ι → ι → ℝ} (hv : ∀ k l, k ≠ l → 0 ≤ v k l) :
    (masterMatrix v).IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro k l hkl
  rw [masterMatrix_apply_ne _ hkl]
  exact hv k l hkl

/-- When off-diagonal transition rates are nonnegative, `masterMatrix v` is a Metzler matrix
with zero column sums. -/
theorem masterMatrix_isMetzler_and_colSum_zero {v : ι → ι → ℝ} (hv : ∀ k l, k ≠ l → 0 ≤ v k l) :
    (masterMatrix v).IsMetzler ∧ ∀ l : ι, ∑ k : ι, masterMatrix v k l = 0 :=
  ⟨masterMatrix_isMetzler hv, sum_col_masterMatrix v⟩

/-- Under detailed balance, the unnormalized Gibbs weight `e^{-β ε_k}` is stationary for `A`. -/
theorem masterMatrix_mulVec_exp_eq_zero {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) :
    masterMatrix v *ᵥ (fun k ↦ Real.exp (-(β * ε k))) = 0 := by
  ext k
  rw [masterMatrix_mulVec, Pi.zero_apply]
  have hsum : ∑ l : ι, v k l * Real.exp (-(β * ε l)) =
      ∑ l : ι, v l k * Real.exp (-(β * ε k)) :=
    Finset.sum_congr rfl fun l _ ↦ hdb k l
  rw [hsum, ← Finset.sum_mul]
  ring

/-- Under detailed balance, the Gibbs probability vector `gibbsProb ε β` is stationary
(`A p = 0`). -/
theorem masterMatrix_mulVec_gibbsProb {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) :
    masterMatrix v *ᵥ gibbsProb ε β = 0 := by
  have hpi : gibbsProb ε β = (gibbsPartition ε β)⁻¹ • (fun k ↦ Real.exp (-(β * ε k))) := by
    ext k; rfl
  rw [hpi, Matrix.mulVec_smul, masterMatrix_mulVec_exp_eq_zero hdb, smul_zero]

/-- `symmScaleInv` is the left inverse of `symmScale`. -/
theorem symmScaleInv_mul_symmScale (ε : ι → ℝ) (β : ℝ) :
    symmScaleInv ε β * symmScale ε β = 1 := by
  rw [symmScaleInv, symmScale, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1; ext k
  rw [← Real.exp_add]
  simp

/-- `symmScaleInv` is the right inverse of `symmScale`. -/
theorem symmScale_mul_symmScaleInv (ε : ι → ℝ) (β : ℝ) :
    symmScale ε β * symmScaleInv ε β = 1 := by
  rw [symmScale, symmScaleInv, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1; ext k
  rw [← Real.exp_add]
  simp

/-- `symmScale ε β` is invertible (a unit in `Matrix ι ι ℝ`). -/
theorem isUnit_symmScale (ε : ι → ℝ) (β : ℝ) : IsUnit (symmScale ε β) :=
  ⟨⟨symmScale ε β, symmScaleInv ε β,
    symmScale_mul_symmScaleInv ε β, symmScaleInv_mul_symmScale ε β⟩, rfl⟩

/-- `symmetrizedMatrix v ε β` equals the similarity transform `D⁻¹ A D`. -/
theorem symmetrizedMatrix_eq_conj (v : ι → ι → ℝ) (ε : ι → ℝ) (β : ℝ) :
    symmetrizedMatrix v ε β = symmScaleInv ε β * masterMatrix v * symmScale ε β := by
  ext k l
  simp only [symmetrizedMatrix, symmScaleInv, symmScale, Matrix.of_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [mul_comm (Real.exp (β / 2 * ε k)), mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Under detailed balance, `symmetrizedMatrix v ε β` is a real symmetric matrix. -/
theorem symmetrizedMatrix_isSymm {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) :
    (symmetrizedMatrix v ε β).IsSymm := by
  ext k l
  simp only [Matrix.transpose_apply, symmetrizedMatrix, Matrix.of_apply]
  by_cases h : l = k
  · subst h; simp
  · rw [masterMatrix_apply_ne _ h, masterMatrix_apply_ne _ (Ne.symm h)]
    have hdb' := hdb l k
    have hexp1 : Real.exp (-(β / 2 * (ε k - ε l))) =
        Real.exp (-(β * ε k)) * Real.exp (β / 2 * (ε k + ε l)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-(β / 2 * (ε l - ε k))) =
        Real.exp (-(β * ε l)) * Real.exp (β / 2 * (ε k + ε l)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp1, hexp2, ← mul_assoc, ← mul_assoc, hdb']

/-- Under detailed balance, `symmetrizedMatrix v ε β` is Hermitian (as a real matrix). -/
theorem symmetrizedMatrix_isHermitian {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) :
    (symmetrizedMatrix v ε β).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact symmetrizedMatrix_isSymm hdb

/-- Reindexing `masterMatrix` by a bijection `σ` equals `masterMatrix` of the reindexed rates. -/
theorem masterMatrix_submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : ι → ι → ℝ) (σ : κ ≃ ι) :
    (masterMatrix v).submatrix σ σ = masterMatrix (fun i j ↦ v (σ i) (σ j)) := by
  ext i j
  simp only [Matrix.submatrix_apply, masterMatrix, Matrix.of_apply, exitRate,
    Equiv.apply_eq_iff_eq]
  congr 1
  split_ifs with h
  · exact (Equiv.sum_comp σ fun l ↦ v l (σ i)).symm
  · rfl

end MasterEquation

section RankCount

variable {ι : Type*} [Fintype ι]

/-- Number of energy levels `n_k = #{j : ε_j ≤ ε_k}` with energy not exceeding `ε_k`. -/
noncomputable def rankCount (ε : ι → ℝ) (k : ι) : ℕ :=
  (Finset.univ.filter fun j : ι ↦ ε j ≤ ε k).card

/-- Equation lemma for `rankCount`. -/
theorem rankCount_eq_card (ε : ι → ℝ) (k : ι) :
    rankCount ε k = (Finset.univ.filter fun j : ι ↦ ε j ≤ ε k).card := by
  rfl

/-- Every state is counted in its own `rankCount`, so `1 ≤ rankCount ε k`. -/
theorem one_le_rankCount (ε : ι → ℝ) (k : ι) : 1 ≤ rankCount ε k := by
  unfold rankCount
  exact Finset.one_le_card.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩

/-- `rankCount ε k` is strictly positive. -/
theorem rankCount_pos (ε : ι → ℝ) (k : ι) : 0 < rankCount ε k :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_rankCount ε k)

/-- `rankCount ε k` is at most the total number of states. -/
theorem rankCount_le_card (ε : ι → ℝ) (k : ι) : rankCount ε k ≤ Fintype.card ι := by
  unfold rankCount
  exact Finset.card_filter_le _ _

/-- `rankCount` is invariant under relabeling the state space by a bijection `σ`. -/
theorem rankCount_comp_equiv {κ : Type*} [Fintype κ]
    (ε : ι → ℝ) (σ : κ ≃ ι) (k : κ) :
    rankCount (ε ∘ σ) k = rankCount ε (σ k) := by
  unfold rankCount
  refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h; exact σ.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨σ.symm i, by simp [hi], by simp⟩

end RankCount

section GlauberRates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Long-range normalized Glauber transition rates (Eq. `eq:Grauberv`), with `v_{kk} = 0`. -/
noncomputable def glauberRate (ε : ι → ℝ) (β v : ℝ) (k l : ι) : ℝ :=
  if k = l then 0
  else v / (max (rankCount ε k) (rankCount ε l) : ℝ) *
    (1 + Real.exp (-(β * ε l) + β * ε k))⁻¹

/-- The Markov master-equation matrix for Glauber transition rates. -/
noncomputable def glauberMatrix (ε : ι → ℝ) (β v : ℝ) : Matrix ι ι ℝ :=
  masterMatrix (glauberRate ε β v)

/-- Equation lemma for off-diagonal `glauberRate`. -/
theorem glauberRate_apply_ne (ε : ι → ℝ) (β v : ℝ) {k l : ι} (hkl : k ≠ l) :
    glauberRate ε β v k l =
      v / (max (rankCount ε k) (rankCount ε l) : ℝ) *
        (1 + Real.exp (-(β * ε l) + β * ε k))⁻¹ := by
  simp [glauberRate, hkl]

/-- Equation lemma expressing `glauberMatrix` via `masterMatrix`. -/
theorem glauberMatrix_eq_masterMatrix (ε : ι → ℝ) (β v : ℝ) :
    glauberMatrix ε β v = masterMatrix (glauberRate ε β v) := by
  rfl

/-- Diagonal Glauber transition rates vanish (`v_{kk} = 0`). -/
@[simp]
theorem glauberRate_self (ε : ι → ℝ) (β v : ℝ) (k : ι) :
    glauberRate ε β v k k = 0 := by
  simp [glauberRate]

/-- Off-diagonal Glauber transition rates are strictly positive for `v > 0`. -/
theorem glauberRate_pos {ε : ι → ℝ} {β v : ℝ} (hv : 0 < v) {k l : ι} (hkl : k ≠ l) :
    0 < glauberRate ε β v k l := by
  simp only [glauberRate, hkl, ↓reduceIte]
  have hmax : (0 : ℝ) < (max (rankCount ε k) (rankCount ε l) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (rankCount_pos ε k) (le_max_left _ _)
  have hden : 0 < 1 + Real.exp (-(β * ε l) + β * ε k) := by positivity
  exact mul_pos (div_pos hv hmax) (inv_pos.mpr hden)

/-- Glauber transition rates are always nonnegative when `v ≥ 0`. -/
theorem glauberRate_nonneg {ε : ι → ℝ} {β v : ℝ} (hv : 0 ≤ v) (k l : ι) :
    0 ≤ glauberRate ε β v k l := by
  by_cases h : k = l
  · simp [h]
  · simp only [glauberRate, h, ↓reduceIte]
    have hmax : (0 : ℝ) ≤ (max (rankCount ε k) (rankCount ε l) : ℝ) := by positivity
    have hden : 0 ≤ 1 + Real.exp (-(β * ε l) + β * ε k) := by positivity
    exact mul_nonneg (div_nonneg hv hmax) (inv_nonneg.mpr hden)

/-- Glauber transition rates satisfy the detailed balance condition (Eq. `eq:detbal`). -/
theorem glauberRate_detailedBalance (ε : ι → ℝ) (β v : ℝ) :
    SatisfiesDetailedBalance (glauberRate ε β v) ε β := by
  intro k l
  by_cases h : k = l
  · subst h; simp
  · have h' : l ≠ k := Ne.symm h
    simp only [glauberRate, h, h', ↓reduceIte]
    rw [max_comm (rankCount ε l : ℝ) (rankCount ε k : ℝ)]
    have h1 : 0 < 1 + Real.exp (-(β * ε l) + β * ε k) := by positivity
    have h2 : 0 < 1 + Real.exp (-(β * ε k) + β * ε l) := by positivity
    have hexp : Real.exp (-(β * ε l)) * (1 + Real.exp (-(β * ε k) + β * ε l)) =
        Real.exp (-(β * ε k)) * (1 + Real.exp (-(β * ε l) + β * ε k)) := by
      rw [mul_add, mul_add, ← Real.exp_add, ← Real.exp_add]
      have ha : -(β * ε l) + (-(β * ε k) + β * ε l) = -(β * ε k) := by ring
      have hb : -(β * ε k) + (-(β * ε l) + β * ε k) = -(β * ε l) := by ring
      rw [ha, hb]; ring
    have hrat : (1 + Real.exp (-(β * ε l) + β * ε k))⁻¹ * Real.exp (-(β * ε l)) =
        (1 + Real.exp (-(β * ε k) + β * ε l))⁻¹ * Real.exp (-(β * ε k)) := by
      field_simp [h1.ne', h2.ne']
      rw [show β * (-ε k + ε l) = -(β * ε k) + β * ε l by ring,
        show β * (-ε l + ε k) = -(β * ε l) + β * ε k by ring]
      linarith
    rw [mul_assoc, mul_assoc, hrat]

/-- For `β > 0`, `v > 0`, transitions from higher to lower energy strictly dominate the reverse
transition: `ε k < ε l → v_{lk} < v_{kl}`. -/
theorem glauberRate_lt_reverse {ε : ι → ℝ} {β v : ℝ} (hβ : 0 < β) (hv : 0 < v)
    {k l : ι} (hlt : ε k < ε l) :
    glauberRate ε β v l k < glauberRate ε β v k l := by
  have hkl : k ≠ l := fun h ↦ lt_irrefl _ (h ▸ hlt)
  have hdb := glauberRate_detailedBalance ε β v k l
  have hpos : 0 < glauberRate ε β v l k := glauberRate_pos hv (Ne.symm hkl)
  have hexp_lt : Real.exp (-(β * ε l)) < Real.exp (-(β * ε k)) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hmul : glauberRate ε β v l k * Real.exp (-(β * ε l)) <
      glauberRate ε β v k l * Real.exp (-(β * ε l)) := by
    rw [hdb]
    exact mul_lt_mul_of_pos_left hexp_lt hpos
  exact lt_of_mul_lt_mul_right hmul (Real.exp_pos _).le

/-- Reindexing `glauberMatrix` by any bijection `σ` equals `glauberMatrix` of `ε ∘ σ`. -/
theorem glauberMatrix_submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ε : ι → ℝ) (β v : ℝ) (σ : κ ≃ ι) :
    (glauberMatrix ε β v).submatrix σ σ = glauberMatrix (ε ∘ σ) β v := by
  rw [glauberMatrix, glauberMatrix, masterMatrix_submatrix_equiv]
  congr 1; funext i j
  simp only [glauberRate, Equiv.apply_eq_iff_eq, rankCount_comp_equiv, Function.comp_apply]

/-- For `v ≥ 0`, `glauberMatrix ε β v` is a Metzler matrix with zero column sums. -/
theorem glauberMatrix_isMetzler_and_colSum_zero {ε : ι → ℝ} {β v : ℝ} (hv : 0 ≤ v) :
    (glauberMatrix ε β v).IsMetzler ∧ ∀ l : ι, ∑ k : ι, glauberMatrix ε β v k l = 0 :=
  masterMatrix_isMetzler_and_colSum_zero fun k l _ ↦ glauberRate_nonneg hv k l

end GlauberRates

section LogarithmicSpectrum

/-- Auxiliary logarithmic spectrum `η_k = a ln(k + 1)` on `Fin N` (Eq. `eq:H1spect`, 0-indexed). -/
noncomputable def logAuxSpectrum {N : ℕ} (a : ℝ) (k : Fin N) : ℝ :=
  a * Real.log (k.val + 1 : ℝ)

/-- Equation lemma for `logAuxSpectrum`. -/
theorem logAuxSpectrum_apply {N : ℕ} (a : ℝ) (k : Fin N) :
    logAuxSpectrum a k = a * Real.log (k.val + 1 : ℝ) := by
  rfl

/-- Target energy shift `ε = -b ln N` for the logarithmic spectrum model. -/
noncomputable def logTargetShift (N : ℕ) (b : ℝ) : ℝ :=
  -(b * Real.log (N : ℝ))

/-- Equation lemma for `logTargetShift`. -/
theorem logTargetShift_eq (N : ℕ) (b : ℝ) :
    logTargetShift N b = -(b * Real.log (N : ℝ)) := by
  rfl

/-- Permutation of `Fin N` mapping sorted energy rank `k` (`0` = ground state, `1..N-1` = excited
states in strictly increasing order) to the original basis index, given target `ℓ : Fin N`. -/
def sortedLogPerm {N : ℕ} (ℓ : Fin N) : Equiv.Perm (Fin N) where
  toFun k :=
    if h0 : k.val = 0 then ℓ
    else if hle : k.val ≤ ℓ.val then ⟨k.val - 1, by omega⟩
    else k
  invFun j :=
    if hj : j = ℓ then ⟨0, Fin.pos ℓ⟩
    else if hlt : j.val < ℓ.val then ⟨j.val + 1, by omega⟩
    else j
  left_inv k := by
    by_cases h0 : k.val = 0
    · ext; simp [h0]
    · by_cases hle : k.val ≤ ℓ.val
      · have hne : (⟨k.val - 1, by omega⟩ : Fin N) ≠ ℓ := by
          intro heq
          have := congrArg Fin.val heq
          dsimp at this; omega
        have hlt : k.val - 1 < ℓ.val := by omega
        ext; simp [h0, hle, hne, hlt]; omega
      · have hne : k ≠ ℓ := by
          intro heq; subst heq; exact hle le_rfl
        have hnlt : ¬ k.val < ℓ.val := by omega
        simp [h0, hle, hne, hnlt]
  right_inv j := by
    by_cases hj : j = ℓ
    · simp [hj]
    · by_cases hlt : j.val < ℓ.val
      · have hle : j.val + 1 ≤ ℓ.val := by omega
        ext; simp [hj, hlt, hle]
      · have hne0 : j.val ≠ 0 := by
          intro h0
          have : ℓ.val = 0 := by omega
          exact hj (Fin.ext (by omega))
        have hnle : ¬ j.val ≤ ℓ.val := by
          intro hle
          have : j.val = ℓ.val := by omega
          exact hj (Fin.ext this)
        simp [hj, hlt, hne0, hnle]

/-- `sortedLogPerm ℓ` sends sorted index `0` to the target state `ℓ`. -/
@[simp]
theorem sortedLogPerm_zero {N : ℕ} (hN : 0 < N) (ℓ : Fin N) :
    sortedLogPerm ℓ ⟨0, hN⟩ = ℓ := by
  simp [sortedLogPerm]

/-- Integer logarithm argument `m_ℓ(k)` for excited sorted rank `k : Fin N` (`k.val ≥ 1`):
equals `k.val` if `k.val ≤ ℓ.val` and `k.val + 1` otherwise. -/
def sortedLogArg {N : ℕ} (ℓ k : Fin N) : ℕ :=
  if k.val ≤ ℓ.val then k.val else k.val + 1

/-- Equation lemma for `sortedLogArg`. -/
theorem sortedLogArg_eq {N : ℕ} (ℓ k : Fin N) :
    sortedLogArg ℓ k = if k.val ≤ ℓ.val then k.val else k.val + 1 := by
  rfl

/-- Sorted energies `ε_0 < ε_1 < ... < ε_{N-1}` of `H = H₀ + H₁` for the logarithmic spectrum
with target index `ℓ : Fin N`. -/
noncomputable def sortedLogEnergies {N : ℕ} (a b : ℝ) (ℓ : Fin N) : Fin N → ℝ :=
  totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ ∘ sortedLogPerm ℓ

/-- Equation lemma expressing `sortedLogEnergies` as composition with `sortedLogPerm`. -/
theorem sortedLogEnergies_eq_comp {N : ℕ} (a b : ℝ) (ℓ : Fin N) :
    sortedLogEnergies a b ℓ =
      totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ ∘ sortedLogPerm ℓ := by
  rfl

/-- At sorted rank `0`, `sortedLogEnergies` is `a ln(ℓ + 1) - b ln N`. -/
theorem sortedLogEnergies_zero {N : ℕ} (hN : 0 < N) (a b : ℝ) (ℓ : Fin N) :
    sortedLogEnergies a b ℓ ⟨0, hN⟩ = a * Real.log (ℓ.val + 1 : ℝ) - b * Real.log (N : ℝ) := by
  simp only [sortedLogEnergies, Function.comp_apply, sortedLogPerm_zero, totalEnergies_target,
    logAuxSpectrum, logTargetShift]
  ring

/-- For excited sorted ranks `k.val ≠ 0`, `sortedLogEnergies` equals
`a * log (sortedLogArg ℓ k)`. -/
theorem sortedLogEnergies_of_ne_zero {N : ℕ} (a b : ℝ) (ℓ k : Fin N) (hk : k.val ≠ 0) :
    sortedLogEnergies a b ℓ k = a * Real.log (sortedLogArg ℓ k : ℝ) := by
  have hne : sortedLogPerm ℓ k ≠ ℓ := by
    intro h
    have hinj := (sortedLogPerm ℓ).injective (h.trans (sortedLogPerm_zero (Fin.pos ℓ) ℓ).symm)
    exact hk (congrArg Fin.val hinj)
  rw [sortedLogEnergies, Function.comp_apply, totalEnergies_ne _ _ hne, logAuxSpectrum]
  simp only [sortedLogPerm, Equiv.coe_fn_mk, hk, ↓reduceDIte, sortedLogArg]
  split_ifs with hle
  · have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk
    have hcast : ((k.val - 1 : ℕ) : ℝ) + 1 = (k.val : ℝ) := by
      rw [Nat.cast_sub hk1]; push_cast; ring
    simp [hcast]
  · simp

/-- Bounds on `sortedLogArg ℓ k`: for `k.val ≥ 1`,
`1 ≤ k.val ≤ sortedLogArg ℓ k ≤ k.val + 1 ≤ N`. -/
theorem sortedLogArg_bounds {N : ℕ} (ℓ k : Fin N) (hk : 1 ≤ k.val) :
    1 ≤ sortedLogArg ℓ k ∧ k.val ≤ sortedLogArg ℓ k ∧
      sortedLogArg ℓ k ≤ k.val + 1 ∧ sortedLogArg ℓ k ≤ N := by
  unfold sortedLogArg
  split_ifs with hle
  · exact ⟨hk, le_rfl, Nat.le_succ _, le_of_lt k.isLt⟩
  · exact ⟨by omega, Nat.le_succ _, le_rfl, k.isLt⟩

/-- `sortedLogArg ℓ` is strictly increasing on `Fin N`. -/
theorem sortedLogArg_lt_of_lt {N : ℕ} (ℓ : Fin N) {k₁ k₂ : Fin N} (hlt : k₁ < k₂) :
    sortedLogArg ℓ k₁ < sortedLogArg ℓ k₂ := by
  unfold sortedLogArg
  have hltv : k₁.val < k₂.val := hlt
  split_ifs <;> omega

/-- For `N ≥ 2` and `0 < a < b`, `sortedLogEnergies a b ℓ` is strictly increasing on `Fin N`. -/
theorem sortedLogEnergies_strictMono {N : ℕ} (hN : 2 ≤ N) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (ℓ : Fin N) :
    StrictMono (sortedLogEnergies a b ℓ) := by
  intro k₁ k₂ hlt
  have hNpos : 0 < N := by omega
  by_cases h1 : k₁.val = 0
  · have hk1 : k₁ = ⟨0, hNpos⟩ := Fin.ext h1
    have h2 : k₂.val ≠ 0 := by have : k₁.val < k₂.val := hlt; omega
    rw [hk1, sortedLogEnergies_zero hNpos, sortedLogEnergies_of_ne_zero _ _ _ _ h2]
    have hℓ_le : (ℓ.val + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast ℓ.isLt
    have hlog_ℓ : Real.log (ℓ.val + 1 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hℓ_le
    have hlogN : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have harg1 : (1 : ℝ) ≤ (sortedLogArg ℓ k₂ : ℝ) := by
      exact_mod_cast (sortedLogArg_bounds ℓ k₂ (Nat.one_le_iff_ne_zero.mpr h2)).1
    have hlog_arg : 0 ≤ Real.log (sortedLogArg ℓ k₂ : ℝ) := Real.log_nonneg harg1
    nlinarith
  · have h2 : k₂.val ≠ 0 := by have : k₁.val < k₂.val := hlt; omega
    rw [sortedLogEnergies_of_ne_zero _ _ _ _ h1, sortedLogEnergies_of_ne_zero _ _ _ _ h2]
    have harg_pos : (0 : ℝ) < (sortedLogArg ℓ k₁ : ℝ) := by
      exact_mod_cast (sortedLogArg_bounds ℓ k₁ (Nat.one_le_iff_ne_zero.mpr h1)).1
    have harg_lt : (sortedLogArg ℓ k₁ : ℝ) < (sortedLogArg ℓ k₂ : ℝ) := by
      exact_mod_cast sortedLogArg_lt_of_lt ℓ hlt
    exact mul_lt_mul_of_pos_left (Real.log_lt_log harg_pos harg_lt) ha

/-- For any strictly increasing spectrum `ε : Fin N → ℝ`, `rankCount ε k = k.val + 1`. -/
theorem rankCount_of_strictMono {N : ℕ} {ε : Fin N → ℝ} (hε : StrictMono ε) (k : Fin N) :
    rankCount ε k = k.val + 1 := by
  unfold rankCount
  have hfilt : (Finset.univ.filter fun j : Fin N ↦ ε j ≤ ε k) =
      Finset.univ.filter fun j : Fin N ↦ j ≤ k := by
    ext j; simp [hε.le_iff_le]
  rw [hfilt]
  have hbij : (Finset.univ.filter fun j : Fin N ↦ j ≤ k).card =
      (Finset.range (k.val + 1)).card := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hm⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- For the sorted logarithmic spectrum (`N ≥ 2`, `0 < a < b`), `rankCount` equals `k.val + 1`. -/
theorem rankCount_sortedLogEnergies {N : ℕ} (hN : 2 ≤ N) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (ℓ k : Fin N) :
    rankCount (sortedLogEnergies a b ℓ) k = k.val + 1 :=
  rankCount_of_strictMono (sortedLogEnergies_strictMono hN ha hab ℓ) k

end LogarithmicSpectrum

end Papers.arxiv_2106_02703
