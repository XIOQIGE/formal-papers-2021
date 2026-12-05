module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. J. P. T. de Keijzer, V. E. Colussi, B.
   Škorić, S. J. J. M. F. Kokkelmans, "Optimization of the Variational Quantum Eigensolver for
   Quantum Chemistry Applications", arXiv:2102.01781, https://arxiv.org/abs/2102.01781, DOI:
   https://doi.org/10.1116/5.0076435. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01781.Reduction

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

/-!
# Clifford Diagonalization Unitaries, Counterexamples, and Sharp Repair

This module formalizes the Clifford diagonalization construction of Section 4
(`main.tex`, lines 455–478) of de Keijzer, Colussi, Škorić, and
Kokkelmans (`arXiv:2102.01781`):

1. The single-generator Clifford operators `U_i` (Eq. (17), `main.tex:457-460`) and the paper's
   interleaved product `U = U₁ ⋯ U_r W` (`main.tex:472`).
2. Compiling counterexamples on the concrete 2-qubit symmetry group `S = ⟨X ⊗ Z, Z ⊗ X⟩`
   satisfying `Π({A₂, B₂, V₂})` with `ρ(1) = ρ(2) = Z`, refuting `U_i σ^x_{q(j)} U_i† = σ^x_{q(j)}`
   (Eq. (18), `main.tex:467`), `U σ^x_i U† = τ_i` (`main.tex:472`), and `[U† H U, σ^x_i] = 0`
   (`main.tex:478`), together with a proof that the literal formula holds verbatim in the all-`X`
   case of Bravyi et al. (`∀ i, ρ(i) = X`).
3. The sharp repair factoring `U_i = V_i H_i` and ordering all single-qubit Hadamards to the right,
   `Ũ = (V₁ ⋯ V_r) (H₁ ⋯ H_r) W`, which satisfies `Ũ† Ũ = 1`, `Ũ σ^x_{m - r + i} Ũ† = τ_i`, and
   `[Ũ† H Ũ, σ^x_{m - r + i}] = 0` for arbitrary `ρ : Fin r → {X, Z}`.

## Main definitions

* `Papers.«arxiv-2102.01781».hadamardAt`, `cliffordV`, `hadamardFactor`, `literalUi`:
  single-generator Clifford factors (Eq. (17), `main.tex:457-460`).
* `Papers.«arxiv-2102.01781».qubitPermMatrix`, `literalU`, `cliffordVProd`, `hadamardLayer`,
  `repairedU`: qubit permutation `W`, literal interleaved `U = U₁ ⋯ U_r W`, and repaired
  `Ũ = (V₁ ⋯ V_r)(H₁ ⋯ H_r) W`.

## Main results

* `Papers.«arxiv-2102.01781».literalUi_mem_unitaryGroup` and `literalUi_conj_sigmaX_self`:
  unitarity and diagonalization parts of Eq. (18) (`main.tex:466`).
* `Papers.«arxiv-2102.01781».literalUi_conj_sigmaX_ne_counterexample`,
  `literalU_conj_sigmaX_counterexample`, and `literalU_transformed_hamiltonian_not_commute`:
  counterexamples for Eq. (18) (`main.tex:467`) and `U = U₁ ⋯ U_r W` (`main.tex:472, 478`).
* `Papers.«arxiv-2102.01781».literalU_conj_sigmaX_of_all_X`: validity of the literal formula when
  `∀ i, ρ(i) = X`.
* `Papers.«arxiv-2102.01781».repairedU_mem_unitaryGroup`, `repairedU_conj_sigmaX`,
  `exists_repairedU_last`, `exists_repairedU_first`, and `transformed_commute_sigmaX`: sharp
  repair for arbitrary `ρ : Fin r → {X, Z}`.
-/

public section

namespace Papers.arxiv_2102_01781

open Matrix Finset

/-! ### General two-term Hermitian anticommuting Clifford involution -/

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, hsq]

private theorem star_inv_sqrt_two :
    star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

private theorem cliffordPair_isHermitian {α : Type*}
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((Real.sqrt 2 : ℂ)⁻¹) • (A + B)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_inv_sqrt_two,
    Matrix.conjTranspose_add, hA.eq, hB.eq]

private theorem cliffordPair_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA2 : A * A = 1) (hB2 : B * B = 1) (hanti : A * B = -(B * A)) :
    (((Real.sqrt 2 : ℂ)⁻¹) • (A + B)) * (((Real.sqrt 2 : ℂ)⁻¹) • (A + B)) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self,
    add_mul, mul_add, mul_add, hA2, hB2, hanti]
  have hsum : (1 + -(B * A)) + (B * A + 1) = (2 : ℂ) • (1 : Matrix α α ℂ) := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

private theorem cliffordPair_conj_left {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA2 : A * A = 1) (hB2 : B * B = 1) (hanti : A * B = -(B * A)) :
    (((Real.sqrt 2 : ℂ)⁻¹) • (A + B)) * A * (((Real.sqrt 2 : ℂ)⁻¹) • (A + B)) = B := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_sqrt_two_mul_self]
  have h1 : (A + B) * A * (A + B) = (2 : ℂ) • B := by
    have hL : (A + B) * A = 1 + B * A := by rw [add_mul, hA2]
    have hBA : (B * A) * A = B := by rw [Matrix.mul_assoc, hA2, Matrix.mul_one]
    have hBB : (B * A) * B = -A := by
      rw [Matrix.mul_assoc, hanti, Matrix.mul_neg, ← Matrix.mul_assoc, hB2, Matrix.one_mul]
    rw [hL, mul_add, add_mul, add_mul, Matrix.one_mul, Matrix.one_mul, hBA, hBB, two_smul]
    abel
  rw [h1, smul_smul]
  norm_num

private theorem cliffordPair_conj_right {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA2 : A * A = 1) (hB2 : B * B = 1) (hanti : A * B = -(B * A)) :
    (((Real.sqrt 2 : ℂ)⁻¹) • (A + B)) * B * (((Real.sqrt 2 : ℂ)⁻¹) • (A + B)) = A := by
  rw [add_comm A B]
  exact cliffordPair_conj_left hB2 hA2 (by rw [hanti, neg_neg])

private theorem cliffordPair_commute {α : Type*} [Fintype α]
    {A B C : Matrix α α ℂ} (hAC : Commute A C) (hBC : Commute B C) :
    Commute (((Real.sqrt 2 : ℂ)⁻¹) • (A + B)) C := by
  rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, hAC.eq, hBC.eq]

/-! ### Single-qubit Hadamard, `V_i`, literal `U_i`, and qubit permutation `W` -/

/-- Single-qubit Hadamard operator `H_j = (σ^z_j + σ^x_j) / √2` on qubit `j` (`main.tex:458`). -/
noncomputable def hadamardAt {m : ℕ} (j : Fin m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (sigmaZ j + sigmaX j)

/-- `hadamardAt j` is Hermitian. -/
theorem hadamardAt_isHermitian {m : ℕ} (j : Fin m) : (hadamardAt j).IsHermitian := by
  rw [hadamardAt, ← sigmaOp_Z, ← sigmaOp_X]
  exact cliffordPair_isHermitian (sigmaOp_isHermitian j .Z) (sigmaOp_isHermitian j .X)

/-- `hadamardAt j` squares to `1`. -/
theorem hadamardAt_mul_self {m : ℕ} (j : Fin m) : hadamardAt j * hadamardAt j = 1 := by
  rw [hadamardAt, ← sigmaOp_Z, ← sigmaOp_X]
  exact cliffordPair_mul_self (sigmaOp_mul_self j .Z) (sigmaOp_mul_self j .X)
    (by simpa only [sigmaOp_Z, sigmaOp_X] using sigmaZ_mul_sigmaX j)

/-- `hadamardAt j` is unitary. -/
theorem hadamardAt_mem_unitaryGroup {m : ℕ} (j : Fin m) :
    hadamardAt j ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  (hadamardAt_isHermitian j).mem_unitaryGroup_of_mul_self (hadamardAt_mul_self j)

/-- `H_j σ^x_j H_j = σ^z_j`. -/
theorem hadamardAt_conj_sigmaX {m : ℕ} (j : Fin m) :
    hadamardAt j * sigmaX j * hadamardAt j = sigmaZ j := by
  rw [hadamardAt, ← sigmaOp_Z, ← sigmaOp_X]
  exact cliffordPair_conj_right (sigmaOp_mul_self j .Z) (sigmaOp_mul_self j .X)
    (by simpa only [sigmaOp_Z, sigmaOp_X] using sigmaZ_mul_sigmaX j)

/-- `H_j σ^z_j H_j = σ^x_j`. -/
theorem hadamardAt_conj_sigmaZ {m : ℕ} (j : Fin m) :
    hadamardAt j * sigmaZ j * hadamardAt j = sigmaX j := by
  rw [hadamardAt, ← sigmaOp_Z, ← sigmaOp_X]
  exact cliffordPair_conj_left (sigmaOp_mul_self j .Z) (sigmaOp_mul_self j .X)
    (by simpa only [sigmaOp_Z, sigmaOp_X] using sigmaZ_mul_sigmaX j)

/-- `H_i` commutes with any single-qubit operator on a distinct qubit `j ≠ i`. -/
theorem commute_hadamardAt_singleQubitOp {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (P : Matrix Bool Bool ℂ) :
    Commute (hadamardAt i) (singleQubitOp j P) := by
  rw [hadamardAt, ← singleQubitOp_pauliZ, ← singleQubitOp_pauliX]
  exact cliffordPair_commute (commute_singleQubitOp_of_ne hij pauliZ P)
    (commute_singleQubitOp_of_ne hij pauliX P)

/-- Hadamards on distinct qubits commute. -/
theorem commute_hadamardAt {m : ℕ} (i j : Fin m) : Commute (hadamardAt i) (hadamardAt j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · conv_rhs => rw [hadamardAt, ← singleQubitOp_pauliZ, ← singleQubitOp_pauliX]
    exact (cliffordPair_commute
      (commute_hadamardAt_singleQubitOp hij pauliZ).symm
      (commute_hadamardAt_singleQubitOp hij pauliX).symm).symm

/-- The symmetry-rotation factor `V_i = (σ^{ρ(i)}_{q(i)} + τ_i) / √2`. -/
noncomputable def cliffordV {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (i : Fin r) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (singleAxisOp (T.qubit i) (T.axis i) + pauliMat (T.gen i))

/-- The single-qubit Hadamard factor `H_i` (`H_{q(i)}` if `ρ(i) = Z`, `1` if `ρ(i) = X`). -/
noncomputable def hadamardFactor {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (i : Fin r) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  match T.axis i with
  | .X => 1
  | .Z => hadamardAt (T.qubit i)

/-- Eq. (17) (`main.tex:457-460`): the paper's literal operator `U_i = V_i * H_i`. -/
noncomputable def literalUi {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (i : Fin r) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  cliffordV T i * hadamardFactor T i

/-- When `ρ(i) = X`, `literalUi T i = (σ^x_{q(i)} + τ_i) / √2` (`main.tex:459`). -/
theorem literalUi_eq_X {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (i : Fin r) (hax : T.axis i = .X) :
    literalUi T i = ((Real.sqrt 2 : ℂ)⁻¹) • (sigmaX (T.qubit i) + pauliMat (T.gen i)) := by
  simp [literalUi, cliffordV, hadamardFactor, hax]

/-- When `ρ(i) = Z`, `literalUi T i = (1/2) (σ^z_{q(i)} + τ_i) (σ^z_{q(i)} + σ^x_{q(i)})`
(`main.tex:458`). -/
theorem literalUi_eq_Z {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (i : Fin r) (hax : T.axis i = .Z) :
    literalUi T i =
      (2 : ℂ)⁻¹ • ((sigmaZ (T.qubit i) + pauliMat (T.gen i)) *
        (sigmaZ (T.qubit i) + sigmaX (T.qubit i))) := by
  simp only [literalUi, cliffordV, hadamardFactor, hadamardAt, hax, singleAxisOp_Z]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]

/-- Unitary qubit-permutation matrix `W` (`main.tex:472`) sending qubit `i` to qubit `e i`,
i.e. `W σ^ρ_i Wᴴ = σ^ρ_{e i}`. -/
def qubitPermMatrix {m : ℕ} (e : Fin m ≃ Fin m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  fun u v ↦ if v = u ∘ e then 1 else 0

/-- `qubitPermMatrix e` is unitary. -/
theorem qubitPermMatrix_mem_unitaryGroup {m : ℕ} (e : Fin m ≃ Fin m) :
    qubitPermMatrix e ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ w : Fin m → Bool,
      (qubitPermMatrix e)ᴴ u w * qubitPermMatrix e w v =
        if u = w ∘ e ∧ v = w ∘ e then 1 else 0 := by
    intro w
    simp only [Matrix.conjTranspose_apply, qubitPermMatrix]
    by_cases h1 : u = w ∘ e
    · by_cases h2 : v = w ∘ e
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  simp only [hterm]
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl, Finset.sum_eq_single (u ∘ e.symm)]
    · have hc : u = (u ∘ e.symm) ∘ e := by funext k; simp
      rw [ite_eq_left ⟨hc, hc⟩]
    · intro w _ hne
      have hne' : ¬ (u = w ∘ e ∧ u = w ∘ e) := by
        rintro ⟨heq, _⟩
        apply hne
        funext k
        have h := congrFun heq (e.symm k)
        simpa using h.symm
      rw [ite_eq_right hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right huv]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hne' : ¬ (u = w ∘ e ∧ v = w ∘ e) := fun ⟨h1, h2⟩ ↦ huv (h1.trans h2.symm)
    rw [ite_eq_right hne']

/-- Conjugation by `qubitPermMatrix e` relabels single-qubit operators from `i` to `e i`. -/
theorem qubitPermMatrix_conj_singleQubitOp {m : ℕ} (e : Fin m ≃ Fin m) (i : Fin m)
    (P : Matrix Bool Bool ℂ) :
    qubitPermMatrix e * singleQubitOp i P * (qubitPermMatrix e)ᴴ = singleQubitOp (e i) P := by
  ext u v
  rw [Matrix.mul_apply]
  have h1 : ∀ w : Fin m → Bool,
      (qubitPermMatrix e * singleQubitOp i P) u w = singleQubitOp i P (u ∘ e) w := by
    intro w
    rw [Matrix.mul_apply, Finset.sum_eq_single (u ∘ e)]
    · simp [qubitPermMatrix]
    · intro x _ hx; simp [qubitPermMatrix, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_eq_single (v ∘ e)]
  · have hc : (qubitPermMatrix e)ᴴ (v ∘ e) v = 1 := by
      simp [Matrix.conjTranspose_apply, qubitPermMatrix]
    rw [hc, mul_one, singleQubitOp_apply, singleQubitOp_apply]
    refine Fintype.prod_equiv e _ _ fun k ↦ ?_
    by_cases hki : k = i
    · subst hki; simp
    · have heki : e k ≠ e i := fun h ↦ hki (e.injective h)
      simp [hki, heki]
  · intro w _ hw
    have h0 : (qubitPermMatrix e)ᴴ w v = 0 := by
      simp [Matrix.conjTranspose_apply, qubitPermMatrix, hw]
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Paper's literal product unitary `U = U₁ U₂ ⋯ U_r W` (`main.tex:472`). -/
noncomputable def literalU {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (e : Fin m ≃ Fin m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  (List.finRange r).foldr (fun i acc ↦ literalUi T i * acc) 1 * qubitPermMatrix e

/-- Repaired product of symmetry-rotation Cliffords `V₁ V₂ ⋯ V_r`. -/
noncomputable def cliffordVProd {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  (List.finRange r).foldr (fun i acc ↦ cliffordV T i * acc) 1

/-- Repaired single-qubit Hadamard layer `H₁ H₂ ⋯ H_r`. -/
noncomputable def hadamardLayer {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  (List.finRange r).foldr (fun i acc ↦ hadamardFactor T i * acc) 1

/-- Repaired diagonalizing unitary `Ũ = (V₁ ⋯ V_r) (H₁ ⋯ H_r) W` placing all single-qubit
Hadamards to the right of the symmetry-rotation factors `V_i`. -/
noncomputable def repairedU {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (e : Fin m ≃ Fin m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  cliffordVProd T * hadamardLayer T * qubitPermMatrix e

/-! ### Algebraic properties of `V_i`, `H_i`, and literal `U_i` -/

/-- `cliffordV T i` is Hermitian. -/
theorem cliffordV_isHermitian {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (i : Fin r) :
    (cliffordV T i).IsHermitian :=
  cliffordPair_isHermitian (singleAxisOp_isHermitian (T.qubit i) (T.axis i))
    (hS.isHermitian (T.gen_mem i))

/-- `cliffordV T i` squares to `1`. -/
theorem cliffordV_mul_self {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (hPi : SatisfiesPi T) (i : Fin r) :
    cliffordV T i * cliffordV T i = 1 := by
  have hanti : singleAxisOp (T.qubit i) (T.axis i) * pauliMat (T.gen i) =
      -(pauliMat (T.gen i) * singleAxisOp (T.qubit i) (T.axis i)) := by
    simpa using hPi.apply i i
  exact cliffordPair_mul_self (singleAxisOp_mul_self _ _) (hS.coe_mul_self (T.gen_mem i)) hanti

/-- `cliffordV T i` is unitary. -/
theorem cliffordV_mem_unitaryGroup {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (hPi : SatisfiesPi T) (i : Fin r) :
    cliffordV T i ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  (cliffordV_isHermitian hS T i).mem_unitaryGroup_of_mul_self (cliffordV_mul_self hS T hPi i)

/-- `V_i σ^{ρ(i)}_{q(i)} V_iᴴ = τ_i`. -/
theorem cliffordV_conj_axis_self {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (hPi : SatisfiesPi T) (i : Fin r) :
    cliffordV T i * singleAxisOp (T.qubit i) (T.axis i) * (cliffordV T i)ᴴ =
      pauliMat (T.gen i) := by
  rw [(cliffordV_isHermitian hS T i).eq]
  have hanti : singleAxisOp (T.qubit i) (T.axis i) * pauliMat (T.gen i) =
      -(pauliMat (T.gen i) * singleAxisOp (T.qubit i) (T.axis i)) := by
    simpa using hPi.apply i i
  exact cliffordPair_conj_left (singleAxisOp_mul_self _ _) (hS.coe_mul_self (T.gen_mem i)) hanti

/-- `V_i` commutes with `σ^{ρ(j)}_{q(j)}` for `j ≠ i`. -/
theorem cliffordV_commute_axis_ne {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (hPi : SatisfiesPi T) {i j : Fin r} (hij : i ≠ j) :
    Commute (cliffordV T i) (singleAxisOp (T.qubit j) (T.axis j)) := by
  have h1 : Commute (singleAxisOp (T.qubit i) (T.axis i))
      (singleAxisOp (T.qubit j) (T.axis j)) := by
    rw [singleAxisOp_eq_singleQubitOp, singleAxisOp_eq_singleQubitOp]
    exact commute_singleQubitOp_of_ne (fun h ↦ hij (T.qubit_injective h)) _ _
  have h2 : Commute (pauliMat (T.gen i)) (singleAxisOp (T.qubit j) (T.axis j)) := by
    have hp := hPi.apply j i
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
    rw [ite_eq_right hne, one_smul] at hp
    exact hp.symm
  exact cliffordPair_commute h1 h2

/-- `V_i` commutes with `τ_j` for `j ≠ i`. -/
theorem cliffordV_commute_gen_ne {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (hPi : SatisfiesPi T)
    {i j : Fin r} (hij : i ≠ j) :
    Commute (cliffordV T i) (pauliMat (T.gen j)) := by
  have h1 : Commute (singleAxisOp (T.qubit i) (T.axis i)) (pauliMat (T.gen j)) := by
    have hp := hPi.apply i j
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    rw [ite_eq_right hne, one_smul] at hp
    exact hp
  have h2 : Commute (pauliMat (T.gen i)) (pauliMat (T.gen j)) :=
    congrArg pauliMat (hS.commute (T.gen_mem i) (T.gen_mem j))
  exact cliffordPair_commute h1 h2

/-- All repaired symmetry-rotation Cliffords `V_i` pairwise commute. -/
theorem cliffordV_commute {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (hPi : SatisfiesPi T)
    (i j : Fin r) :
    Commute (cliffordV T i) (cliffordV T j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · exact (cliffordPair_commute (cliffordV_commute_axis_ne T hPi hij).symm
      (cliffordV_commute_gen_ne hS T hPi hij).symm).symm

/-- `hadamardFactor T i` is Hermitian. -/
theorem hadamardFactor_isHermitian {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (i : Fin r) :
    (hadamardFactor T i).IsHermitian := by
  unfold hadamardFactor
  cases T.axis i
  · exact Matrix.isHermitian_one
  · exact hadamardAt_isHermitian (T.qubit i)

/-- `hadamardFactor T i` squares to `1`. -/
theorem hadamardFactor_mul_self {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (i : Fin r) :
    hadamardFactor T i * hadamardFactor T i = 1 := by
  unfold hadamardFactor
  cases T.axis i
  · exact Matrix.one_mul 1
  · exact hadamardAt_mul_self (T.qubit i)

/-- `hadamardFactor T i` is unitary. -/
theorem hadamardFactor_mem_unitaryGroup {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (i : Fin r) :
    hadamardFactor T i ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  (hadamardFactor_isHermitian T i).mem_unitaryGroup_of_mul_self (hadamardFactor_mul_self T i)

/-- `H_i σ^x_{q(i)} H_iᴴ = σ^{ρ(i)}_{q(i)}`. -/
theorem hadamardFactor_conj_sigmaX_self {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (i : Fin r) :
    hadamardFactor T i * sigmaX (T.qubit i) * (hadamardFactor T i)ᴴ =
      singleAxisOp (T.qubit i) (T.axis i) := by
  rw [(hadamardFactor_isHermitian T i).eq]
  unfold hadamardFactor
  cases hax : T.axis i
  · simp
  · simpa using hadamardAt_conj_sigmaX (T.qubit i)

/-- `H_i` commutes with `σ^ρ_{q(j)}` for `j ≠ i`. -/
theorem hadamardFactor_commute_singleQubitOp_ne {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) {i j : Fin r} (hij : i ≠ j) (P : Matrix Bool Bool ℂ) :
    Commute (hadamardFactor T i) (singleQubitOp (T.qubit j) P) := by
  unfold hadamardFactor
  cases T.axis i
  · exact Commute.one_left _
  · exact commute_hadamardAt_singleQubitOp (fun h ↦ hij (T.qubit_injective h)) P

/-- All single-qubit Hadamard factors `H_i` pairwise commute. -/
theorem hadamardFactor_commute {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (T : ReductionTriple m r r S) (i j : Fin r) :
    Commute (hadamardFactor T i) (hadamardFactor T j) := by
  unfold hadamardFactor
  cases T.axis i <;> cases T.axis j
  · exact Commute.one_left _
  · exact Commute.one_left _
  · exact Commute.one_right _
  · exact commute_hadamardAt _ _

/-- First identity of Eq. (18) (`main.tex:466`): `U_i` is unitary (`U_iᴴ U_i = 1`). -/
theorem literalUi_mem_unitaryGroup {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (hPi : SatisfiesPi T) (i : Fin r) :
    literalUi T i ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  (Matrix.unitaryGroup (Fin m → Bool) ℂ).mul_mem
    (cliffordV_mem_unitaryGroup hS T hPi i) (hadamardFactor_mem_unitaryGroup T i)

/-- Second identity of Eq. (18) (`main.tex:466`): `U_i σ^x_{q(i)} U_iᴴ = τ_i`. -/
theorem literalUi_conj_sigmaX_self {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (hPi : SatisfiesPi T) (i : Fin r) :
    literalUi T i * sigmaX (T.qubit i) * (literalUi T i)ᴴ = pauliMat (T.gen i) := by
  rw [literalUi, Matrix.conjTranspose_mul]
  calc cliffordV T i * hadamardFactor T i * sigmaX (T.qubit i) *
        ((hadamardFactor T i)ᴴ * (cliffordV T i)ᴴ)
      = cliffordV T i * (hadamardFactor T i * sigmaX (T.qubit i) * (hadamardFactor T i)ᴴ) *
          (cliffordV T i)ᴴ := by simp only [Matrix.mul_assoc]
    _ = cliffordV T i * singleAxisOp (T.qubit i) (T.axis i) * (cliffordV T i)ᴴ := by
        rw [hadamardFactor_conj_sigmaX_self]
    _ = pauliMat (T.gen i) := cliffordV_conj_axis_self hS T hPi i

/-! ### Generic conjugation helper for products of pairwise-commuting unitaries -/

private theorem foldr_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*}
    (f : ι → Matrix α α ℂ) (hf : ∀ i, f i ∈ Matrix.unitaryGroup α ℂ) (l : List ι) :
    l.foldr (fun i acc ↦ f i * acc) 1 ∈ Matrix.unitaryGroup α ℂ := by
  induction l with
  | nil => exact (Matrix.unitaryGroup α ℂ).one_mem
  | cons a t ih => exact (Matrix.unitaryGroup α ℂ).mul_mem (hf a) ih

private theorem foldr_conj_of_commute {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*}
    (f : ι → Matrix α α ℂ) (hf : ∀ i, f i ∈ Matrix.unitaryGroup α ℂ)
    (l : List ι) (X : Matrix α α ℂ) (hcomm : ∀ i ∈ l, Commute (f i) X) :
    l.foldr (fun i acc ↦ f i * acc) 1 * X * (l.foldr (fun i acc ↦ f i * acc) 1)ᴴ = X := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, Matrix.conjTranspose_mul]
    have haU : f a * (f a)ᴴ = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff).mp (hf a)
      rwa [Matrix.star_eq_conjTranspose] at h
    have hca : Commute (f a) X := hcomm a List.mem_cons_self
    have hct : ∀ i ∈ t, Commute (f i) X := fun i hi ↦ hcomm i (List.mem_cons_of_mem a hi)
    calc f a * t.foldr (fun i acc ↦ f i * acc) 1 * X *
          ((t.foldr (fun i acc ↦ f i * acc) 1)ᴴ * (f a)ᴴ)
        = f a * (t.foldr (fun i acc ↦ f i * acc) 1 * X *
            (t.foldr (fun i acc ↦ f i * acc) 1)ᴴ) * (f a)ᴴ := by simp only [Matrix.mul_assoc]
      _ = f a * X * (f a)ᴴ := by rw [ih hct]
      _ = X * (f a * (f a)ᴴ) := by rw [hca.eq, Matrix.mul_assoc]
      _ = X := by rw [haU, Matrix.mul_one]

private theorem foldr_conj_target {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*}
    (f : ι → Matrix α α ℂ) (hf : ∀ i, f i ∈ Matrix.unitaryGroup α ℂ)
    {l : List ι} (hnodup : l.Nodup) {i : ι} (hi : i ∈ l)
    {X Y : Matrix α α ℂ}
    (htarget : f i * X * (f i)ᴴ = Y)
    (hcommX : ∀ j ∈ l, j ≠ i → Commute (f j) X)
    (hcommY : ∀ j ∈ l, j ≠ i → Commute (f j) Y) :
    l.foldr (fun k acc ↦ f k * acc) 1 * X * (l.foldr (fun k acc ↦ f k * acc) 1)ᴴ = Y := by
  induction l with
  | nil => exact absurd hi List.not_mem_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.foldr_cons, Matrix.conjTranspose_mul]
    rcases List.mem_cons.mp hi with rfl | hit
    · have hct : ∀ j ∈ t, Commute (f j) X := fun j hj ↦
        hcommX j (List.mem_cons_of_mem i hj) (fun h ↦ hnodup.1 (h ▸ hj))
      calc f i * t.foldr (fun k acc ↦ f k * acc) 1 * X *
            ((t.foldr (fun k acc ↦ f k * acc) 1)ᴴ * (f i)ᴴ)
          = f i * (t.foldr (fun k acc ↦ f k * acc) 1 * X *
              (t.foldr (fun k acc ↦ f k * acc) 1)ᴴ) * (f i)ᴴ := by simp only [Matrix.mul_assoc]
        _ = f i * X * (f i)ᴴ := by rw [foldr_conj_of_commute f hf t X hct]
        _ = Y := htarget
    · have hai : a ≠ i := fun h ↦ hnodup.1 (h ▸ hit)
      have haU : f a * (f a)ᴴ = 1 := by
        have h := (Matrix.mem_unitaryGroup_iff).mp (hf a)
        rwa [Matrix.star_eq_conjTranspose] at h
      have hcaY : Commute (f a) Y := hcommY a List.mem_cons_self hai
      have hrec := ih hnodup.2 hit
        (fun j hj hji ↦ hcommX j (List.mem_cons_of_mem a hj) hji)
        (fun j hj hji ↦ hcommY j (List.mem_cons_of_mem a hj) hji)
      calc f a * t.foldr (fun k acc ↦ f k * acc) 1 * X *
            ((t.foldr (fun k acc ↦ f k * acc) 1)ᴴ * (f a)ᴴ)
          = f a * (t.foldr (fun k acc ↦ f k * acc) 1 * X *
              (t.foldr (fun k acc ↦ f k * acc) 1)ᴴ) * (f a)ᴴ := by simp only [Matrix.mul_assoc]
        _ = f a * Y * (f a)ᴴ := by rw [hrec]
        _ = Y * (f a * (f a)ᴴ) := by rw [hcaY.eq, Matrix.mul_assoc]
        _ = Y := by rw [haU, Matrix.mul_one]

/-! ### Sharp repair: `Ũ = (V₁ ⋯ V_r) (H₁ ⋯ H_r) W` (`main.tex:472-478`) -/

/-- The repaired unitary `repairedU T e` is unitary. -/
theorem repairedU_mem_unitaryGroup {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (hPi : SatisfiesPi T)
    (e : Fin m ≃ Fin m) :
    repairedU T e ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  (Matrix.unitaryGroup (Fin m → Bool) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin m → Bool) ℂ).mul_mem
      (foldr_mem_unitaryGroup (cliffordV T) (cliffordV_mem_unitaryGroup hS T hPi) _)
      (foldr_mem_unitaryGroup (hadamardFactor T) (hadamardFactor_mem_unitaryGroup T) _))
    (qubitPermMatrix_mem_unitaryGroup e)

/-- Main conjugation identity for the repaired unitary:
`Ũ σ^x_{e⁻¹(q(i))} Ũᴴ = τ_i` for every `i : Fin r`. -/
theorem repairedU_conj_sigmaX {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (hPi : SatisfiesPi T)
    (e : Fin m ≃ Fin m) (i : Fin r) :
    repairedU T e * sigmaX (e.symm (T.qubit i)) * (repairedU T e)ᴴ = pauliMat (T.gen i) := by
  rw [repairedU, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hW : qubitPermMatrix e * sigmaX (e.symm (T.qubit i)) * (qubitPermMatrix e)ᴴ =
      sigmaX (T.qubit i) := by
    rw [← singleQubitOp_pauliX, ← singleQubitOp_pauliX]
    simpa using qubitPermMatrix_conj_singleQubitOp e (e.symm (T.qubit i)) pauliX
  have hH : hadamardLayer T * sigmaX (T.qubit i) * (hadamardLayer T)ᴴ =
      singleAxisOp (T.qubit i) (T.axis i) :=
    foldr_conj_target (hadamardFactor T) (hadamardFactor_mem_unitaryGroup T)
      (List.nodup_finRange r) (List.mem_finRange i)
      (hadamardFactor_conj_sigmaX_self T i)
      (fun j _ hji ↦ by
        rw [← singleQubitOp_pauliX]
        exact hadamardFactor_commute_singleQubitOp_ne T hji pauliX)
      (fun j _ hji ↦ by
        rw [singleAxisOp_eq_singleQubitOp]
        exact hadamardFactor_commute_singleQubitOp_ne T hji (T.axis i).toPauliLabel.toMatrix)
  have hV : cliffordVProd T * singleAxisOp (T.qubit i) (T.axis i) * (cliffordVProd T)ᴴ =
      pauliMat (T.gen i) :=
    foldr_conj_target (cliffordV T) (cliffordV_mem_unitaryGroup hS T hPi)
      (List.nodup_finRange r) (List.mem_finRange i)
      (cliffordV_conj_axis_self hS T hPi i)
      (fun j _ hji ↦ cliffordV_commute_axis_ne T hPi hji)
      (fun j _ hji ↦ cliffordV_commute_gen_ne hS T hPi hji)
  calc cliffordVProd T * hadamardLayer T * qubitPermMatrix e *
        sigmaX (e.symm (T.qubit i)) *
        ((qubitPermMatrix e)ᴴ * ((hadamardLayer T)ᴴ * (cliffordVProd T)ᴴ))
      = cliffordVProd T * (hadamardLayer T *
          (qubitPermMatrix e * sigmaX (e.symm (T.qubit i)) * (qubitPermMatrix e)ᴴ) *
          (hadamardLayer T)ᴴ) * (cliffordVProd T)ᴴ := by simp only [Matrix.mul_assoc]
    _ = cliffordVProd T * singleAxisOp (T.qubit i) (T.axis i) * (cliffordVProd T)ᴴ := by
        rw [hW, hH]
    _ = pauliMat (T.gen i) := hV

/-- Given any two injections `g f : Fin r → Fin m`, there exists a permutation `e : Fin m ≃ Fin m`
sending `g i ↦ f i` for every `i : Fin r`. -/
theorem exists_perm_map_injective {m r : ℕ} {g f : Fin r → Fin m}
    (hg : Function.Injective g) (hf : Function.Injective f) :
    ∃ e : Fin m ≃ Fin m, ∀ i : Fin r, e (g i) = f i := by
  classical
  let sg : Finset (Fin m) := Finset.univ.image g
  let sf : Finset (Fin m) := Finset.univ.image f
  have hcard_g : sg.card = r := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
  have hcard_f : sf.card = r := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hcard_compl : Fintype.card { x : Fin m // x ∉ sg } =
      Fintype.card { y : Fin m // y ∉ sf } := by
    have hc1 : Fintype.card { x : Fin m // x ∉ sg } = (Finset.univ \ sg).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    have hc2 : Fintype.card { y : Fin m // y ∉ sf } = (Finset.univ \ sf).card := by
      rw [Fintype.card_subtype]
      congr 1; ext y; simp
    rw [hc1, hc2, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_g, hcard_f]
  let eCompl : { x : Fin m // x ∉ sg } ≃ { y : Fin m // y ∉ sf } :=
    Fintype.equivOfCardEq hcard_compl
  let eImg : { x : Fin m // x ∈ sg } ≃ { y : Fin m // y ∈ sf } :=
    { toFun := fun x ↦
        have hex : ∃ i : Fin r, g i = x.1 :=
          let ⟨i, _, hi⟩ := Finset.mem_image.mp x.2; ⟨i, hi⟩
        ⟨f (Classical.choose hex), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      invFun := fun y ↦
        have hex : ∃ i : Fin r, f i = y.1 :=
          let ⟨i, _, hi⟩ := Finset.mem_image.mp y.2; ⟨i, hi⟩
        ⟨g (Classical.choose hex), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have hex1 : ∃ i : Fin r, g i = x.1 :=
          let ⟨i, _, hi⟩ := Finset.mem_image.mp x.2; ⟨i, hi⟩
        let i := Classical.choose hex1
        have hi : g i = x.1 := Classical.choose_spec hex1
        have hex2 : ∃ j : Fin r, f j = f i := ⟨i, rfl⟩
        have hj : Classical.choose hex2 = i := hf (Classical.choose_spec hex2)
        change g (Classical.choose hex2) = x.1
        rw [hj, hi]
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hex1 : ∃ i : Fin r, f i = y.1 :=
          let ⟨i, _, hi⟩ := Finset.mem_image.mp y.2; ⟨i, hi⟩
        let i := Classical.choose hex1
        have hi : f i = y.1 := Classical.choose_spec hex1
        have hex2 : ∃ j : Fin r, g j = g i := ⟨i, rfl⟩
        have hj : Classical.choose hex2 = i := hg (Classical.choose_spec hex2)
        change f (Classical.choose hex2) = y.1
        rw [hj, hi] }
  let e : Fin m ≃ Fin m :=
    (Equiv.sumCompl (· ∈ sg)).symm.trans ((eImg.sumCongr eCompl).trans (Equiv.sumCompl (· ∈ sf)))
  refine ⟨e, fun i ↦ ?_⟩
  have hmem : g i ∈ sg := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have heq : (Equiv.sumCompl (· ∈ sg)).symm (g i) = Sum.inl ⟨g i, hmem⟩ := by
    apply (Equiv.sumCompl (· ∈ sg)).injective
    simp
  simp only [e, Equiv.trans_apply, heq, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumCompl_apply_inl]
  have hex : ∃ j : Fin r, g j = g i := ⟨i, rfl⟩
  have hj : Classical.choose hex = i := hg (Classical.choose_spec hex)
  change f (Classical.choose hex) = f i
  rw [hj]

/-- Permutation mapping the last `r` qubits `⟨m - r + i, _⟩` to `T.qubit i` (`main.tex:478`). -/
theorem exists_repairedU_last {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (hPi : SatisfiesPi T)
    (hrm : r ≤ m) :
    ∃ U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
      U ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ ∧
      ∀ i : Fin r, U * sigmaX ⟨m - r + i.1, by omega⟩ * Uᴴ = pauliMat (T.gen i) := by
  let g : Fin r → Fin m := fun i ↦ ⟨m - r + i.1, by omega⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply Fin.ext
    have hval := congrArg Fin.val hab
    dsimp [g] at hval
    omega
  rcases exists_perm_map_injective hg T.qubit_injective with ⟨e, he⟩
  refine ⟨repairedU T e, repairedU_mem_unitaryGroup hS T hPi e, fun i ↦ ?_⟩
  have hsymm : e.symm (T.qubit i) = ⟨m - r + i.1, by omega⟩ := by
    rw [← he i, Equiv.symm_apply_apply]
  simpa [hsymm] using repairedU_conj_sigmaX hS T hPi e i

/-- Permutation mapping the first `r` qubits `⟨i, _⟩` to `T.qubit i` (`main.tex:472`). -/
theorem exists_repairedU_first {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (hPi : SatisfiesPi T)
    (hrm : r ≤ m) :
    ∃ U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ,
      U ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ ∧
      ∀ i : Fin r, U * sigmaX ⟨i.1, by omega⟩ * Uᴴ = pauliMat (T.gen i) := by
  let g : Fin r → Fin m := fun i ↦ ⟨i.1, by omega⟩
  have hg : Function.Injective g := fun a b hab ↦
    Fin.ext (by simpa [g] using congrArg Fin.val hab)
  rcases exists_perm_map_injective hg T.qubit_injective with ⟨e, he⟩
  refine ⟨repairedU T e, repairedU_mem_unitaryGroup hS T hPi e, fun i ↦ ?_⟩
  have hsymm : e.symm (T.qubit i) = ⟨i.1, by omega⟩ := by
    rw [← he i, Equiv.symm_apply_apply]
  simpa [hsymm] using repairedU_conj_sigmaX hS T hPi e i

/-- Transformed operator commutation (`main.tex:474-478`): if `U` is unitary, `U σ^x_k Uᴴ = τ`,
and `[M, τ] = 0`, then `[Uᴴ M U, σ^x_k] = 0`. -/
theorem transformed_commute_sigmaX {m : ℕ} {U M τ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    {k : Fin m} (hU : U ∈ Matrix.unitaryGroup (Fin m → Bool) ℂ)
    (hconj : U * sigmaX k * Uᴴ = τ) (hcomm : M * τ = τ * M) :
    (Uᴴ * M * U) * sigmaX k = sigmaX k * (Uᴴ * M * U) := by
  have hU1 : Uᴴ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hU2 : U * Uᴴ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hX : sigmaX k = Uᴴ * τ * U := by
    calc sigmaX k = 1 * sigmaX k * 1 := by simp
      _ = (Uᴴ * U) * sigmaX k * (Uᴴ * U) := by rw [hU1]
      _ = Uᴴ * (U * sigmaX k * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * τ * U := by rw [hconj]
  calc (Uᴴ * M * U) * sigmaX k
      = (Uᴴ * M * U) * (Uᴴ * τ * U) := by rw [hX]
    _ = Uᴴ * M * (U * Uᴴ) * τ * U := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * (M * τ) * U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Uᴴ * (τ * M) * U := by rw [hcomm]
    _ = Uᴴ * τ * (U * Uᴴ) * M * U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Uᴴ * τ * U) * (Uᴴ * M * U) := by simp only [Matrix.mul_assoc]
    _ = sigmaX k * (Uᴴ * M * U) := by rw [← hX]

/-- Bravyi et al. special case: when `∀ k, T.axis k = .X`, the paper's literal `literalUi` and
`literalU` coincide with `cliffordV` and `repairedU`, so Eq. (18) and `U σ^x_i Uᴴ = τ_i` hold
verbatim. -/
theorem literalU_conj_sigmaX_of_all_X {m r : ℕ} {S : Subgroup (pauliGroupSubgroup m)}
    (hS : IsSymmetryGroup S) (T : ReductionTriple m r r S) (hPi : SatisfiesPi T)
    (hallX : ∀ k : Fin r, T.axis k = .X) (e : Fin m ≃ Fin m) (i : Fin r) :
    literalU T e * sigmaX (e.symm (T.qubit i)) * (literalU T e)ᴴ = pauliMat (T.gen i) := by
  have hH1 : ∀ k : Fin r, hadamardFactor T k = 1 := fun k ↦ by
    simp [hadamardFactor, hallX k]
  have hUi : ∀ k : Fin r, literalUi T k = cliffordV T k := fun k ↦ by
    simp [literalUi, hH1 k]
  have hlayer : hadamardLayer T = 1 := by
    rw [hadamardLayer]
    have hfold : ∀ l : List (Fin r), l.foldr (fun k acc ↦ hadamardFactor T k * acc) 1 = 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih => simp [hH1 a, ih]
    exact hfold _
  have heq : literalU T e = repairedU T e := by
    rw [literalU, repairedU, cliffordVProd, hlayer, Matrix.mul_one]
    congr 1
    have hfold : ∀ l : List (Fin r),
        l.foldr (fun k acc ↦ literalUi T k * acc) 1 =
          l.foldr (fun k acc ↦ cliffordV T k * acc) 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih => simp [hUi a, ih]
    exact hfold _
  rw [heq]
  exact repairedU_conj_sigmaX hS T hPi e i

/-! ### Case-1 Counterexamples for Eq. (18) and `U = U₁ ⋯ U_r W` (`main.tex:467, 472`) -/

/-- Counterexample generators `τ₀ = X ⊗ Z`, `τ₁ = Z ⊗ X` on `m = 2` qubits. -/
noncomputable def ceGen : Fin 2 → pauliGroupSubgroup 2 :=
  ![mkPauliElem 0 ![.X, .Z], mkPauliElem 0 ![.Z, .X]]

/-- Counterexample symmetry group `S = ⟨X ⊗ Z, Z ⊗ X⟩ ≤ P₂`. -/
noncomputable def ceGroup : Subgroup (pauliGroupSubgroup 2) :=
  Subgroup.closure (Set.range ceGen)

/-- `ceGen` has `𝔽₂`-linearly independent binary symplectic vectors. -/
theorem ceGen_linearIndependent :
    LinearIndependent (ZMod 2) (fun k ↦ pauliToVec (ceGen k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : (∑ i : Fin 2, c i • pauliToVec (ceGen i)).1 0 = 0 := by
    rw [hc]; rfl
  have h1 : (∑ i : Fin 2, c i • pauliToVec (ceGen i)).1 1 = 0 := by
    rw [hc]; rfl
  rw [Prod.fst_sum, Finset.sum_apply, Fin.sum_univ_two] at h0 h1
  have hv00 : (pauliToVec (ceGen 0)).1 0 = 1 := by
    rw [pauliToVec_fst]; simp [ceGen, pauliWordOf_mkPauliElem]
  have hv01 : (pauliToVec (ceGen 0)).1 1 = 0 := by
    rw [pauliToVec_fst]; simp [ceGen, pauliWordOf_mkPauliElem]
  have hv10 : (pauliToVec (ceGen 1)).1 0 = 0 := by
    rw [pauliToVec_fst]; simp [ceGen, pauliWordOf_mkPauliElem]
  have hv11 : (pauliToVec (ceGen 1)).1 1 = 1 := by
    rw [pauliToVec_fst]; simp [ceGen, pauliWordOf_mkPauliElem]
  have hc0 : c 0 = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul, hv00, hv10] using h0
  have hc1 : c 1 = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul, hv01, hv11] using h1
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- `ceGroup = ⟨X ⊗ Z, Z ⊗ X⟩` is a genuine symmetry group (`IsSymmetryGroup ceGroup`). -/
theorem ceGroup_isSymmetryGroup : IsSymmetryGroup ceGroup := by
  apply isSymmetryGroup_closure_of_linearIndependent ceGen _ _ ceGen_linearIndependent
  · intro i j
    rw [commute_pauliElem_iff, symplecticProd_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [ceGen, dotProduct, Fin.sum_univ_two, pauliToVec_fst, pauliToVec_snd,
        pauliWordOf_mkPauliElem, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, PauliLabel.equivBits_X,
        PauliLabel.equivBits_Z] <;>
      decide
  · intro i
    rw [pauliElem_sq]
    have hp : pauliPhase (ceGen i) = 0 := by
      fin_cases i <;> exact pauliPhase_mkPauliElem 0 _
    rw [hp]
    apply pauliMat_injective
    simp [mkPauliElem_coe, pauliWord_const_I]

/-- Concrete 2-qubit reduction triple `{A₂ = {0, 1}, B₂ = (Z, Z), V₂ = (X ⊗ Z, Z ⊗ X)}`. -/
noncomputable def ceTriple : ReductionTriple 2 2 2 ceGroup where
  qubit := id
  qubit_injective := Function.injective_id
  axis := fun _ ↦ .Z
  gen := ceGen
  gen_closure := rfl
  gen_linearIndependent := ceGen_linearIndependent

/-- `ceTriple` unconditionally satisfies predicate `Π({A₂, B₂, V₂})`. -/
theorem ceTriple_satisfiesPi : SatisfiesPi ceTriple := by
  rw [satisfiesPi_iff_symplecticProd]
  intro i j
  rw [symplecticProd_singleAxisElem_left]
  fin_cases i <;> fin_cases j <;>
    simp [ceTriple, ceGen, pauliToVec_fst, pauliWordOf_mkPauliElem]

/-- Counterexample refuting Eq. (18) (`main.tex:467`): for `ceTriple` (satisfying `IsSymmetryGroup`
and `SatisfiesPi`), `U₀ σ^x_{q(1)} U₀ᴴ ≠ σ^x_{q(1)}`. -/
theorem literalUi_conj_sigmaX_ne_counterexample :
    literalUi ceTriple 0 * sigmaX (ceTriple.qubit 1) * (literalUi ceTriple 0)ᴴ ≠
      sigmaX (ceTriple.qubit 1) := by
  have hcomm_H : Commute (hadamardAt (0 : Fin 2)) (sigmaX (1 : Fin 2)) := by
    rw [← singleQubitOp_pauliX]
    exact commute_hadamardAt_singleQubitOp (by decide) pauliX
  have hH_conj : hadamardFactor ceTriple 0 * sigmaX (1 : Fin 2) * (hadamardFactor ceTriple 0)ᴴ =
      sigmaX (1 : Fin 2) := by
    change hadamardAt (0 : Fin 2) * sigmaX 1 * (hadamardAt 0)ᴴ = sigmaX 1
    rw [(hadamardAt_isHermitian 0).eq, hcomm_H.eq, Matrix.mul_assoc, hadamardAt_mul_self,
      Matrix.mul_one]
  have hanti_τ : pauliMat (ceGen 0) * sigmaX (1 : Fin 2) =
      -(sigmaX 1 * pauliMat (ceGen 0)) := by
    rw [← sigmaOp_X 1, ← sigmaElem_coe 1 .X, anticommute_pauliElem_iff, symplecticProd_apply,
      pauliToVec_sigmaElem_X]
    simp [ceGen, dotProduct, Fin.sum_univ_two, pauliToVec_snd, pauliWordOf_mkPauliElem]
  have hcomm_Z : sigmaZ (0 : Fin 2) * sigmaX (1 : Fin 2) = sigmaX 1 * sigmaZ 0 := by
    rw [← singleQubitOp_pauliZ, ← singleQubitOp_pauliX]
    exact (commute_singleQubitOp_of_ne (by decide) pauliZ pauliX).eq
  have hanti_Zτ : sigmaZ (0 : Fin 2) * pauliMat (ceGen 0) =
      -(pauliMat (ceGen 0) * sigmaZ 0) := by
    simpa [ceTriple] using ceTriple_satisfiesPi.apply 0 0
  have hV_conj : cliffordV ceTriple 0 * sigmaX (1 : Fin 2) * (cliffordV ceTriple 0)ᴴ =
      pauliMat (ceGen 0) * sigmaZ 0 * sigmaX 1 := by
    rw [(cliffordV_isHermitian ceGroup_isSymmetryGroup ceTriple 0).eq, cliffordV]
    simp only [ceTriple, id_eq, singleAxisOp_Z]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_sqrt_two_mul_self]
    have hZ2 : sigmaZ (0 : Fin 2) * sigmaZ 0 = 1 := by
      rw [← sigmaOp_Z]; exact sigmaOp_mul_self 0 .Z
    have hτ2 : pauliMat (ceGen 0) * pauliMat (ceGen 0) = 1 :=
      ceGroup_isSymmetryGroup.coe_mul_self (ceTriple.gen_mem 0)
    have h1 : (sigmaZ 0 + pauliMat (ceGen 0)) * sigmaX 1 * (sigmaZ 0 + pauliMat (ceGen 0)) =
        (2 : ℂ) • (pauliMat (ceGen 0) * sigmaZ 0 * sigmaX 1) := by
      have hterm1 : sigmaZ (0 : Fin 2) * sigmaX 1 * sigmaZ 0 = sigmaX 1 := by
        rw [hcomm_Z, Matrix.mul_assoc, hZ2, Matrix.mul_one]
      have hterm2 : pauliMat (ceGen 0) * sigmaX 1 * pauliMat (ceGen 0) = -sigmaX 1 := by
        rw [hanti_τ, Matrix.neg_mul, Matrix.mul_assoc, hτ2, Matrix.mul_one]
      have hterm3 : sigmaZ (0 : Fin 2) * sigmaX 1 * pauliMat (ceGen 0) =
          pauliMat (ceGen 0) * sigmaZ 0 * sigmaX 1 := by
        have hanti_τ' : sigmaX (1 : Fin 2) * pauliMat (ceGen 0) =
            -(pauliMat (ceGen 0) * sigmaX 1) := by
          rw [hanti_τ, neg_neg]
        rw [Matrix.mul_assoc, hanti_τ', Matrix.mul_neg, ← Matrix.mul_assoc, hanti_Zτ,
          Matrix.neg_mul, neg_neg]
      have hterm4 : pauliMat (ceGen 0) * sigmaX 1 * sigmaZ 0 =
          pauliMat (ceGen 0) * sigmaZ 0 * sigmaX 1 := by
        rw [Matrix.mul_assoc, ← hcomm_Z, ← Matrix.mul_assoc]
      rw [add_mul, mul_add, add_mul, add_mul, hterm1, hterm2, hterm3, hterm4, two_smul]
      abel
    rw [h1, smul_smul]
    norm_num
  have hlhs : literalUi ceTriple 0 * sigmaX (ceTriple.qubit 1) * (literalUi ceTriple 0)ᴴ =
      pauliMat (ceGen 0) * sigmaZ 0 * sigmaX 1 := by
    change (cliffordV ceTriple 0 * hadamardFactor ceTriple 0) * sigmaX 1 *
      (cliffordV ceTriple 0 * hadamardFactor ceTriple 0)ᴴ = _
    rw [Matrix.conjTranspose_mul]
    calc cliffordV ceTriple 0 * hadamardFactor ceTriple 0 * sigmaX 1 *
          ((hadamardFactor ceTriple 0)ᴴ * (cliffordV ceTriple 0)ᴴ)
        = cliffordV ceTriple 0 *
            (hadamardFactor ceTriple 0 * sigmaX 1 * (hadamardFactor ceTriple 0)ᴴ) *
            (cliffordV ceTriple 0)ᴴ := by simp only [Matrix.mul_assoc]
      _ = pauliMat (ceGen 0) * sigmaZ 0 * sigmaX 1 := by rw [hH_conj, hV_conj]
  intro heq
  rw [hlhs] at heq
  simp only [ceTriple, id_eq] at heq
  let u : Fin 2 → Bool := fun _ ↦ false
  let v : Fin 2 → Bool := ![false, true]
  have huv := congrFun (congrFun heq u) v
  have hprod : pauliMat (ceGen 0) * sigmaZ 0 * sigmaX 1 =
      ((-Complex.I) • pauliWord ![.Y, .Z]) * sigmaX 1 := by
    have hZ0 : sigmaZ (0 : Fin 2) = pauliWord ![.Z, .I] := by
      rw [← sigmaOp_Z, sigmaOp_eq_pauliWord]; congr 1; funext k; fin_cases k <;> rfl
    have hτ0 : pauliMat (ceGen 0) = pauliWord ![.X, .Z] := by
      simp [ceGen, mkPauliElem_coe]
    rw [hτ0, hZ0, pauliWord_mul]
    have hsum : (∑ k : Fin 2, (![PauliLabel.X, .Z] k).mulPhase (![.Z, .I] k)) = 3 := by
      rw [Fin.sum_univ_two]; decide
    have hlbl : (fun k : Fin 2 ↦ (![PauliLabel.X, .Z] k).mulLabel (![.Z, .I] k)) =
        ![PauliLabel.Y, .Z] := by
      funext k; fin_cases k <;> rfl
    rw [hsum, phaseScalar_three, hlbl]
  have hX1 : sigmaX (1 : Fin 2) = pauliWord ![.I, .X] := by
    rw [← sigmaOp_X, sigmaOp_eq_pauliWord]; congr 1; funext k; fin_cases k <;> rfl
  rw [hprod, hX1, Matrix.smul_mul, pauliWord_mul] at huv
  have hsum2 : (∑ k : Fin 2, (![PauliLabel.Y, .Z] k).mulPhase (![.I, .X] k)) = 1 := by
    rw [Fin.sum_univ_two]; decide
  have hlbl2 : (fun k : Fin 2 ↦ (![PauliLabel.Y, .Z] k).mulLabel (![.I, .X] k)) =
      ![PauliLabel.Y, .Y] := by
    funext k; fin_cases k <;> rfl
  rw [hsum2, phaseScalar_one, hlbl2, smul_smul] at huv
  have hYY : pauliWord ![PauliLabel.Y, .Y] u v = 0 := by
    simp [pauliWord_apply, Fin.prod_univ_two, u, v]
  have hIX : pauliWord ![PauliLabel.I, .X] u v = 1 := by
    simp [pauliWord_apply, Fin.prod_univ_two, u, v]
  simp only [Matrix.smul_apply, smul_eq_mul, hYY, mul_zero, hIX] at huv
  norm_num at huv

private theorem literalU_ce_conj_sigmaX_one :
    literalU ceTriple (Equiv.refl (Fin 2)) * sigmaX (1 : Fin 2) *
        (literalU ceTriple (Equiv.refl (Fin 2)))ᴴ = -(pauliWord ![.X, .X]) := by
  have hW : qubitPermMatrix (Equiv.refl (Fin 2)) = 1 := by
    ext u v
    simp [qubitPermMatrix, Matrix.one_apply, eq_comm]
  have hU_eq : literalU ceTriple (Equiv.refl (Fin 2)) =
      literalUi ceTriple 0 * literalUi ceTriple 1 := by
    rw [literalU, hW, Matrix.mul_one]
    have hfr : List.finRange 2 = [0, 1] := rfl
    rw [hfr]
    simp
  rw [hU_eq, Matrix.conjTranspose_mul]
  have h1 : literalUi ceTriple 1 * sigmaX (1 : Fin 2) * (literalUi ceTriple 1)ᴴ =
      pauliMat (ceGen 1) :=
    literalUi_conj_sigmaX_self ceGroup_isSymmetryGroup ceTriple ceTriple_satisfiesPi 1
  have hstep1 :
      literalUi ceTriple 0 * literalUi ceTriple 1 * sigmaX (1 : Fin 2) *
          ((literalUi ceTriple 1)ᴴ * (literalUi ceTriple 0)ᴴ) =
        literalUi ceTriple 0 * pauliMat (ceGen 1) * (literalUi ceTriple 0)ᴴ := by
    calc literalUi ceTriple 0 * literalUi ceTriple 1 * sigmaX 1 *
          ((literalUi ceTriple 1)ᴴ * (literalUi ceTriple 0)ᴴ)
        = literalUi ceTriple 0 *
            (literalUi ceTriple 1 * sigmaX 1 * (literalUi ceTriple 1)ᴴ) *
            (literalUi ceTriple 0)ᴴ := by simp only [Matrix.mul_assoc]
      _ = literalUi ceTriple 0 * pauliMat (ceGen 1) * (literalUi ceTriple 0)ᴴ := by rw [h1]
  rw [hstep1]
  have hτ1 : pauliMat (ceGen 1) = sigmaZ 0 * sigmaX 1 := by
    have hZ0 : sigmaZ (0 : Fin 2) = pauliWord ![.Z, .I] := by
      rw [← sigmaOp_Z, sigmaOp_eq_pauliWord]; congr 1; funext k; fin_cases k <;> rfl
    have hX1 : sigmaX (1 : Fin 2) = pauliWord ![.I, .X] := by
      rw [← sigmaOp_X, sigmaOp_eq_pauliWord]; congr 1; funext k; fin_cases k <;> rfl
    rw [hZ0, hX1, pauliWord_mul]
    have hs : (∑ k : Fin 2, (![PauliLabel.Z, .I] k).mulPhase (![.I, .X] k)) = 0 := by
      rw [Fin.sum_univ_two]; decide
    have hl : (fun k : Fin 2 ↦ (![PauliLabel.Z, .I] k).mulLabel (![.I, .X] k)) =
        ![PauliLabel.Z, .X] := by funext k; fin_cases k <;> rfl
    rw [hs, phaseScalar_zero, one_smul, hl]
    simp [ceGen, mkPauliElem_coe]
  have hH_τ1 : hadamardFactor ceTriple 0 * pauliMat (ceGen 1) * (hadamardFactor ceTriple 0)ᴴ =
      pauliWord ![.X, .X] := by
    change hadamardAt (0 : Fin 2) * pauliMat (ceGen 1) * (hadamardAt 0)ᴴ = _
    rw [(hadamardAt_isHermitian 0).eq, hτ1]
    have hcomm : Commute (hadamardAt (0 : Fin 2)) (sigmaX 1) := by
      rw [← singleQubitOp_pauliX]
      exact commute_hadamardAt_singleQubitOp (by decide) pauliX
    calc hadamardAt 0 * (sigmaZ 0 * sigmaX 1) * hadamardAt 0
        = (hadamardAt 0 * sigmaZ 0 * hadamardAt 0) * sigmaX 1 := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hcomm.eq,
            ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = sigmaX 0 * sigmaX 1 := by rw [hadamardAt_conj_sigmaZ]
      _ = pauliWord ![.X, .X] := by
          have hX0 : sigmaX (0 : Fin 2) = pauliWord ![.X, .I] := by
            rw [← sigmaOp_X, sigmaOp_eq_pauliWord]; congr 1; funext k; fin_cases k <;> rfl
          have hX1 : sigmaX (1 : Fin 2) = pauliWord ![.I, .X] := by
            rw [← sigmaOp_X, sigmaOp_eq_pauliWord]; congr 1; funext k; fin_cases k <;> rfl
          rw [hX0, hX1, pauliWord_mul]
          have hs : (∑ k : Fin 2, (![PauliLabel.X, .I] k).mulPhase (![.I, .X] k)) = 0 := by
            rw [Fin.sum_univ_two]; decide
          have hl : (fun k : Fin 2 ↦ (![PauliLabel.X, .I] k).mulLabel (![.I, .X] k)) =
              ![PauliLabel.X, .X] := by funext k; fin_cases k <;> rfl
          rw [hs, phaseScalar_zero, one_smul, hl]
  have hanti_Z_XX : sigmaZ (0 : Fin 2) * pauliWord ![.X, .X] =
      -(pauliWord ![.X, .X] * sigmaZ 0) := by
    have h : pauliMat (sigmaElem (0 : Fin 2) .Z) * pauliMat (mkPauliElem 0 ![.X, .X]) =
        -(pauliMat (mkPauliElem 0 ![.X, .X]) * pauliMat (sigmaElem 0 .Z)) := by
      rw [anticommute_pauliElem_iff, symplecticProd_apply, pauliToVec_sigmaElem_Z]
      simp [dotProduct, Fin.sum_univ_two, pauliToVec_fst, pauliWordOf_mkPauliElem]
    simpa [sigmaElem_coe, mkPauliElem_coe] using h
  have hanti_τ0_XX : pauliMat (ceGen 0) * pauliWord ![.X, .X] =
      -(pauliWord ![.X, .X] * pauliMat (ceGen 0)) := by
    have h : pauliMat (ceGen 0) * pauliMat (mkPauliElem 0 ![.X, .X]) =
        -(pauliMat (mkPauliElem 0 ![.X, .X]) * pauliMat (ceGen 0)) := by
      rw [anticommute_pauliElem_iff, symplecticProd_apply]
      simp [ceGen, dotProduct, Fin.sum_univ_two, pauliToVec_fst, pauliToVec_snd,
        pauliWordOf_mkPauliElem]
    simpa [mkPauliElem_coe] using h
  have hanti_V_XX : cliffordV ceTriple 0 * pauliWord ![.X, .X] =
      -(pauliWord ![.X, .X] * cliffordV ceTriple 0) := by
    rw [cliffordV]
    simp only [ceTriple, id_eq, singleAxisOp_Z]
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, hanti_Z_XX, hanti_τ0_XX,
      ← neg_add, smul_neg]
  rw [literalUi, Matrix.conjTranspose_mul]
  calc cliffordV ceTriple 0 * hadamardFactor ceTriple 0 * pauliMat (ceGen 1) *
        ((hadamardFactor ceTriple 0)ᴴ * (cliffordV ceTriple 0)ᴴ)
      = cliffordV ceTriple 0 *
          (hadamardFactor ceTriple 0 * pauliMat (ceGen 1) * (hadamardFactor ceTriple 0)ᴴ) *
          (cliffordV ceTriple 0)ᴴ := by simp only [Matrix.mul_assoc]
    _ = cliffordV ceTriple 0 * pauliWord ![.X, .X] * (cliffordV ceTriple 0)ᴴ := by rw [hH_τ1]
    _ = -(pauliWord ![.X, .X] * (cliffordV ceTriple 0 * (cliffordV ceTriple 0)ᴴ)) := by
        rw [hanti_V_XX, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(pauliWord ![.X, .X]) := by
        rw [(cliffordV_isHermitian ceGroup_isSymmetryGroup ceTriple 0).eq,
          cliffordV_mul_self ceGroup_isSymmetryGroup ceTriple ceTriple_satisfiesPi 0,
          Matrix.mul_one]

/-- Counterexample refuting `U σ^x_i Uᴴ = τ_i` (`main.tex:472`) for the literal interleaved
unitary `U = U₁ U₂ W` on `ceTriple`: `U σ^x₁ Uᴴ = -(X ⊗ X) ≠ Z ⊗ X = τ₁`. -/
theorem literalU_conj_sigmaX_counterexample :
    literalU ceTriple (Equiv.refl (Fin 2)) * sigmaX (1 : Fin 2) *
        (literalU ceTriple (Equiv.refl (Fin 2)))ᴴ ≠
      pauliMat (ceTriple.gen 1) := by
  rw [literalU_ce_conj_sigmaX_one]
  intro heq
  let u : Fin 2 → Bool := fun _ ↦ false
  let v : Fin 2 → Bool := ![false, true]
  have huv := congrFun (congrFun heq u) v
  have hXX : pauliWord ![PauliLabel.X, .X] u v = 0 := by
    simp [pauliWord_apply, Fin.prod_univ_two, u, v]
  have hZX : pauliMat (ceTriple.gen 1) u v = 1 := by
    simp [ceTriple, ceGen, mkPauliElem_coe, pauliWord_apply, Fin.prod_univ_two, u, v]
  simp only [Matrix.neg_apply, hXX, neg_zero, hZX] at huv
  norm_num at huv

/-- Counterexample refuting `[H', σ^x_i] = 0` (`main.tex:478`) for the literal interleaved
unitary `U = U₁ U₂ W`: the Hamiltonian `H = X ⊗ Z + Z ⊗ X` commutes with every element of
`ceGroup`, yet `H' = Uᴴ H U` does NOT commute with `σ^x₁`. -/
theorem literalU_transformed_hamiltonian_not_commute :
    let H : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := pauliMat (ceGen 0) + pauliMat (ceGen 1)
    let U := literalU ceTriple (Equiv.refl (Fin 2))
    (∀ g ∈ ceGroup, pauliMat g * H = H * pauliMat g) ∧
    (Uᴴ * H * U) * sigmaX (1 : Fin 2) ≠ sigmaX (1 : Fin 2) * (Uᴴ * H * U) := by
  intro H U
  refine ⟨?_, ?_⟩
  · intro g hg
    have h0 : pauliMat g * pauliMat (ceGen 0) = pauliMat (ceGen 0) * pauliMat g :=
      congrArg pauliMat (ceGroup_isSymmetryGroup.commute hg (ceTriple.gen_mem 0))
    have h1 : pauliMat g * pauliMat (ceGen 1) = pauliMat (ceGen 1) * pauliMat g :=
      congrArg pauliMat (ceGroup_isSymmetryGroup.commute hg (ceTriple.gen_mem 1))
    rw [mul_add, add_mul, h0, h1]
  · intro hcomm
    have hU : U ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
      have hW : qubitPermMatrix (Equiv.refl (Fin 2)) = 1 := by
        ext u v; simp [qubitPermMatrix, Matrix.one_apply, eq_comm]
      have hU_eq : U = literalUi ceTriple 0 * literalUi ceTriple 1 := by
        change literalU ceTriple (Equiv.refl (Fin 2)) = _
        rw [literalU, hW, Matrix.mul_one]
        have hfr : List.finRange 2 = [0, 1] := rfl
        rw [hfr]; simp
      rw [hU_eq]
      exact (Matrix.unitaryGroup _ ℂ).mul_mem
        (literalUi_mem_unitaryGroup ceGroup_isSymmetryGroup ceTriple ceTriple_satisfiesPi 0)
        (literalUi_mem_unitaryGroup ceGroup_isSymmetryGroup ceTriple ceTriple_satisfiesPi 1)
    have hU2 : U * Uᴴ = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff).mp hU
      rwa [Matrix.star_eq_conjTranspose] at h
    have hconj_comm : H * (U * sigmaX (1 : Fin 2) * Uᴴ) =
        (U * sigmaX (1 : Fin 2) * Uᴴ) * H := by
      calc H * (U * sigmaX 1 * Uᴴ)
          = (U * Uᴴ) * H * (U * sigmaX 1 * Uᴴ) := by rw [hU2, Matrix.one_mul]
        _ = U * ((Uᴴ * H * U) * sigmaX 1) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (sigmaX 1 * (Uᴴ * H * U)) * Uᴴ := by rw [hcomm]
        _ = (U * sigmaX 1 * Uᴴ) * H * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = (U * sigmaX 1 * Uᴴ) * H := by rw [hU2, Matrix.mul_one]
    rw [literalU_ce_conj_sigmaX_one] at hconj_comm
    have hanti0 : pauliMat (ceGen 0) * pauliWord ![.X, .X] =
        -(pauliWord ![.X, .X] * pauliMat (ceGen 0)) := by
      have h : pauliMat (ceGen 0) * pauliMat (mkPauliElem 0 ![.X, .X]) =
          -(pauliMat (mkPauliElem 0 ![.X, .X]) * pauliMat (ceGen 0)) := by
        rw [anticommute_pauliElem_iff, symplecticProd_apply]
        simp [ceGen, dotProduct, Fin.sum_univ_two, pauliToVec_fst, pauliToVec_snd,
          pauliWordOf_mkPauliElem]
      simpa [mkPauliElem_coe] using h
    have hanti1 : pauliMat (ceGen 1) * pauliWord ![.X, .X] =
        -(pauliWord ![.X, .X] * pauliMat (ceGen 1)) := by
      have h : pauliMat (ceGen 1) * pauliMat (mkPauliElem 0 ![.X, .X]) =
          -(pauliMat (mkPauliElem 0 ![.X, .X]) * pauliMat (ceGen 1)) := by
        rw [anticommute_pauliElem_iff, symplecticProd_apply]
        simp [ceGen, dotProduct, Fin.sum_univ_two, pauliToVec_fst, pauliToVec_snd,
          pauliWordOf_mkPauliElem]
      simpa [mkPauliElem_coe] using h
    have hantiH : H * pauliWord ![.X, .X] = -(pauliWord ![.X, .X] * H) := by
      simp only [H, add_mul, mul_add, hanti0, hanti1, neg_add]
    have hcommXX : H * pauliWord ![.X, .X] = pauliWord ![.X, .X] * H := by
      simpa [Matrix.mul_neg, Matrix.neg_mul] using hconj_comm
    have h2zero : (2 : ℂ) • (pauliWord ![.X, .X] * H) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (hcommXX.symm.trans hantiH)
    have hzero : pauliWord ![.X, .X] * H = 0 :=
      (smul_eq_zero.mp h2zero).resolve_left (by norm_num)
    have hH0 : H = 0 := by
      have hm := congrArg (fun M ↦ pauliWord ![.X, .X] * M) hzero
      rw [← Matrix.mul_assoc, pauliWord_mul_self, Matrix.one_mul, Matrix.mul_zero] at hm
      exact hm
    let u : Fin 2 → Bool := fun _ ↦ false
    let v : Fin 2 → Bool := ![false, true]
    have huv := congrFun (congrFun hH0 u) v
    have h0v : pauliMat (ceGen 0) u v = 0 := by
      simp [ceGen, mkPauliElem_coe, pauliWord_apply, Fin.prod_univ_two, u, v]
    have h1v : pauliMat (ceGen 1) u v = 1 := by
      simp [ceGen, mkPauliElem_coe, pauliWord_apply, Fin.prod_univ_two, u, v]
    simp only [H, Matrix.add_apply, Matrix.zero_apply, h0v, h1v, zero_add] at huv
    norm_num at huv

end Papers.arxiv_2102_01781
