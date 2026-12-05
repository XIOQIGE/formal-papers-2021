module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Miguel Arrazola, Olivia Di Matteo,
   Nicolás Quesada, Soran Jahangiri, Alain Delgado, Nathan Killoran, "Universal quantum circuits
   for quantum chemistry", arXiv:2106.13839, https://arxiv.org/abs/2106.13839, DOI:
   https://doi.org/10.22331/q-2022-06-20-742. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13839.Defs
public import Papers.arxiv_2106_13839.TwoLevelDecomp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Givens rotations, excitation gates, multi-controlled gates, and non-universality of uncontrolled
  excitations

This module formalizes Section 1 (Eqs. (1)–(2)), Section 2.2 ("Givens rotations"), and the
multi-controlled excitation gate characterization of Section 3.1 of Arrazola et al.,
*Universal quantum circuits for quantum chemistry* (`arXiv:2106.13839`).

## Main definitions

* `Papers.arxiv_2106_13839.givensMat2`, `Papers.arxiv_2106_13839.swapMat2`: the `2 × 2` real
  Givens rotation matrix and the `2 × 2` SWAP (`Pauli X`) unitary.
* `Papers.arxiv_2106_13839.singleExcitationGate`, `Papers.arxiv_2106_13839.givensGate`,
  `Papers.arxiv_2106_13839.swapGate`: two-qubit single-excitation gates (Eqs. (1), (3), (4),
  and the SWAP gate of `main.tex:328`).
* `Papers.arxiv_2106_13839.doubleExcitationGate`, `Papers.arxiv_2106_13839.excitationGate`:
  four-qubit double-excitation gates and general `2ℓ`-qubit order-`ℓ` excitation gates `G^(ℓ)`
  (Eqs. at `main.tex:169-178`).
* `Papers.arxiv_2106_13839.multiControlledGate`: `m`-qubit controlled version `C^(m) V` of any
  `k`-qubit gate `V` with arbitrary control bit string `ctrlVals : Fin m → Bool` (supporting both
  control-on-`|1⟩` and control-on-`|0⟩`, `main.tex:218-222`).
* `Papers.arxiv_2106_13839.controlledSingleExcitationGate`,
  `Papers.arxiv_2106_13839.fredkinGate`: the three-qubit controlled single-excitation gate `CG`
  and Fredkin gate `F` (Eqs. (2), `main.tex:184`, `main.tex:198`).
* `Papers.arxiv_2106_13839.controlledSingleExcitationGateSet`: the universal gate set of
  three-qubit controlled single-excitation gates (with control on `|0⟩` or `|1⟩`).
* `Papers.arxiv_2106_13839.multiControlledExcitationGate`,
  `Papers.arxiv_2106_13839.multiControlledSingleExcitationGate`: multi-controlled excitation
  gates `C^(m) G^(ℓ)` and `C^(m) G`.

## Main results

* `Papers.arxiv_2106_13839.isParticleConserving_twoLevelUnitary`,
  `Papers.arxiv_2106_13839.isParticleConserving_singleExcitationGate`,
  `Papers.arxiv_2106_13839.isParticleConserving_excitationGate`,
  `Papers.arxiv_2106_13839.isParticleConserving_controlledSingleExcitationGate`: particle
  conservation of all excitation and controlled-excitation gates.
* `Papers.arxiv_2106_13839.twoLevelUnitary_eq_place_multiControlledExcitation`: every two-level
  unitary between equal-weight `n`-qubit basis states of Hamming distance `2ℓ` is a placed
  multi-controlled order-`ℓ` excitation gate `C^(n - 2ℓ) G^(ℓ)` (Section 3.1, `main.tex:294-300`).
* `Papers.arxiv_2106_13839.not_universal_uncontrolled_excitation_three_qubits`: uncontrolled
  excitation gates alone are not universal for particle-conserving unitaries (`main.tex:181-182`),
  since every circuit of uncontrolled excitation gates on 3 qubits has equal determinants on `ℋ₁`
  and `ℋ₂`, whereas the Fredkin gate has `det|_{ℋ₁} = 1 ≠ -1 = det|_{ℋ₂}`.
-/

public section

namespace Papers.arxiv_2106_13839

open Matrix Finset Cslib.Quantum

/-! ### `2 × 2` building blocks and standard basis strings -/

/-- The `2 × 2` real Givens rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]] ∈ U(2)`. -/
noncomputable def givensMat2 (θ : ℝ) : unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun p q ↦
      match p, q with
      | false, false => (Real.cos θ : ℂ)
      | false, true => -(Real.sin θ : ℂ)
      | true, false => (Real.sin θ : ℂ)
      | true, true => (Real.cos θ : ℂ), by
    have htrig : ((Real.cos θ : ℂ) * (Real.cos θ : ℂ)) +
        ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) = 1 := by
      have h : ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Real.cos_sq_add_sin_sq]; simp
      simpa [sq, Complex.ofReal_add, Complex.ofReal_mul] using h
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    cases p <;> cases q <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.of_apply,
        Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        Complex.star_def, map_neg, Complex.conj_ofReal]
    · linear_combination htrig
    · ring
    · ring
    · linear_combination htrig⟩

/-- Entries of `givensMat2 θ`. -/
theorem givensMat2_apply (θ : ℝ) (p q : Bool) :
    (givensMat2 θ : Matrix Bool Bool ℂ) p q =
      match p, q with
      | false, false => (Real.cos θ : ℂ)
      | false, true => -(Real.sin θ : ℂ)
      | true, false => (Real.sin θ : ℂ)
      | true, true => (Real.cos θ : ℂ) := by
  rfl

/-- `givensMat2 0 = 1`. -/
@[simp] theorem givensMat2_zero : givensMat2 0 = 1 := by
  apply Subtype.ext
  ext p q
  cases p <;> cases q <;> simp [givensMat2_apply]

/-- `givensMat2` is an additive homomorphism: `givensMat2 θ * givensMat2 φ = givensMat2 (θ + φ)`. -/
theorem givensMat2_mul (θ φ : ℝ) : givensMat2 θ * givensMat2 φ = givensMat2 (θ + φ) := by
  apply Subtype.ext
  ext p q
  cases p <;> cases q <;>
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_bool, givensMat2_apply,
      Real.cos_add, Real.sin_add, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul] <;>
    ring

/-- The `2 × 2` SWAP unitary `[[0, 1], [1, 0]] = pauliX ∈ U(2)`. -/
noncomputable def swapMat2 : unitaryGroup Bool ℂ :=
  ⟨pauliX, pauliX_mem_unitaryGroup⟩

/-- Entries of `swapMat2`. -/
theorem swapMat2_apply (p q : Bool) :
    (swapMat2 : Matrix Bool Bool ℂ) p q = if p = !q then 1 else 0 :=
  pauliX_apply p q

/-- `swapMat2` is an involution: `swapMat2 * swapMat2 = 1`. -/
@[simp] theorem swapMat2_mul_self : swapMat2 * swapMat2 = 1 :=
  Subtype.ext pauliX_mul_self

/-- `swapMat2⁻¹ = swapMat2`. -/
@[simp] theorem swapMat2_inv : swapMat2⁻¹ = swapMat2 := by
  symm
  rw [eq_inv_iff_mul_eq_one, swapMat2_mul_self]

/-- The 2-qubit basis string `|01⟩`. -/
@[expose] def ket01 : Fin 2 → Bool := fun i ↦ decide (i = 1)

/-- Coordinate entries of `ket01`. -/
theorem ket01_apply (i : Fin 2) : ket01 i = decide (i = 1) := by
  rfl

/-- The 2-qubit basis string `|10⟩`. -/
@[expose] def ket10 : Fin 2 → Bool := fun i ↦ decide (i = 0)

/-- Coordinate entries of `ket10`. -/
theorem ket10_apply (i : Fin 2) : ket10 i = decide (i = 0) := by
  rfl

/-- `ket01 ≠ ket10`. -/
theorem ket01_ne_ket10 : ket01 ≠ ket10 := by
  intro h
  have := congrFun h 0
  simp [ket01, ket10] at this

/-- The `2ℓ`-qubit basis string `|0^ℓ 1^ℓ⟩` (Section 2.2, `main.tex:174`). -/
def ket0l1l (ℓ : ℕ) : Fin (2 * ℓ) → Bool := fun i ↦ decide (ℓ ≤ i.val)

/-- Coordinate entries of `ket0l1l ℓ`. -/
theorem ket0l1l_apply (ℓ : ℕ) (i : Fin (2 * ℓ)) : ket0l1l ℓ i = decide (ℓ ≤ i.val) := by
  rfl

/-- The `2ℓ`-qubit basis string `|1^ℓ 0^ℓ⟩` (Section 2.2, `main.tex:174`). -/
def ket1l0l (ℓ : ℕ) : Fin (2 * ℓ) → Bool := fun i ↦ decide (i.val < ℓ)

/-- Coordinate entries of `ket1l0l ℓ`. -/
theorem ket1l0l_apply (ℓ : ℕ) (i : Fin (2 * ℓ)) : ket1l0l ℓ i = decide (i.val < ℓ) := by
  rfl

/-- For `1 ≤ ℓ`, `ket0l1l ℓ ≠ ket1l0l ℓ`. -/
theorem ket0l1l_ne_ket1l0l {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ket0l1l ℓ ≠ ket1l0l ℓ := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  simp [ket0l1l, ket1l0l, show ¬ (ℓ ≤ 0) by omega, show 0 < ℓ by omega] at h0

/-- `ket0l1l ℓ` has Hamming weight `ℓ`. -/
theorem hammingWeight_ket0l1l (ℓ : ℕ) : hammingWeight (ket0l1l ℓ) = ℓ := by
  rw [hammingWeight_eq_card]
  have hbij : #{i : Fin (2 * ℓ) | ket0l1l ℓ i = true} = (Finset.univ : Finset (Fin ℓ)).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val - ℓ, by
      have := (mem_filter.mp hi).2
      have hle : ℓ ≤ i.val := by simpa [ket0l1l] using this
      omega⟩) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 : ℓ ≤ i₁.val := by simpa [ket0l1l] using (mem_filter.mp hi₁).2
      have h2 : ℓ ≤ i₂.val := by simpa [ket0l1l] using (mem_filter.mp hi₂).2
      have hv : i₁.val - ℓ = i₂.val - ℓ := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨ℓ + j.val, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp [ket0l1l]
  simpa using hbij

/-- `ket1l0l ℓ` has Hamming weight `ℓ`. -/
theorem hammingWeight_ket1l0l (ℓ : ℕ) : hammingWeight (ket1l0l ℓ) = ℓ := by
  rw [hammingWeight_eq_card]
  have hbij : #{i : Fin (2 * ℓ) | ket1l0l ℓ i = true} = (Finset.univ : Finset (Fin ℓ)).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, by
      have := (mem_filter.mp hi).2
      simpa [ket1l0l] using this⟩) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp [ket1l0l, j.isLt]
  simpa using hbij

/-- `ket01` has Hamming weight `1`. -/
theorem hammingWeight_ket01 : hammingWeight ket01 = 1 := by
  rw [hammingWeight_eq_card, Finset.card_filter, Fin.sum_univ_two]
  simp [ket01]

/-- `ket10` has Hamming weight `1`. -/
theorem hammingWeight_ket10 : hammingWeight ket10 = 1 := by
  rw [hammingWeight_eq_card, Finset.card_filter, Fin.sum_univ_two]
  simp [ket10]

/-! ### Particle conservation of two-level unitaries and excitation gates -/

/-- Any two-level unitary coupling two basis strings of equal Hamming weight is
particle-conserving. -/
theorem isParticleConserving_twoLevelUnitary {n : ℕ} {x y : Fin n → Bool}
    (hxy : x ≠ y) (hw : hammingWeight x = hammingWeight y) (U : unitaryGroup Bool ℂ) :
    IsParticleConserving (twoLevelUnitary x y hxy U) := by
  rw [isParticleConserving_iff_entries]
  intro a b hne
  rw [twoLevelUnitary_apply]
  split_ifs with hax hbx hby hay hbx' hby' hab
  · exact absurd (by rw [hax, hbx]) hne
  · exact absurd (by rw [hax, hby, hw]) hne
  · rfl
  · exact absurd (by rw [hay, hbx', hw]) hne
  · exact absurd (by rw [hay, hby']) hne
  · rfl
  · exact absurd (by rw [hab]) hne
  · rfl

/-- The two-qubit **single-excitation gate** `G(U)` acting as `U ∈ U(2)` on `span{|01⟩, |10⟩}`
and leaving `|00⟩, |11⟩` invariant (Eq. (1), `main.tex:75-82`; Eq. at `main.tex:158-165`). -/
noncomputable def singleExcitationGate (U : unitaryGroup Bool ℂ) : Gate 2 :=
  twoLevelUnitary ket01 ket10 ket01_ne_ket10 U

/-- Matrix entries of `singleExcitationGate U`. -/
theorem singleExcitationGate_apply (U : unitaryGroup Bool ℂ) (y x : Fin 2 → Bool) :
    (singleExcitationGate U : Matrix _ _ ℂ) y x =
      (twoLevelUnitary ket01 ket10 ket01_ne_ket10 U : Matrix _ _ ℂ) y x := by
  rfl

/-- The two-qubit real **Givens rotation gate** `G(θ)` (Eq. (3), `main.tex:148-154`). -/
noncomputable def givensGate (θ : ℝ) : Gate 2 :=
  singleExcitationGate (givensMat2 θ)

/-- Matrix entries of `givensGate θ`. -/
theorem givensGate_apply (θ : ℝ) (y x : Fin 2 → Bool) :
    (givensGate θ : Matrix _ _ ℂ) y x =
      (twoLevelUnitary ket01 ket10 ket01_ne_ket10 (givensMat2 θ) : Matrix _ _ ℂ) y x := by
  rfl

/-- The two-qubit **SWAP gate** as a single-excitation gate (`main.tex:328-335`). -/
noncomputable def swapGate : Gate 2 :=
  singleExcitationGate swapMat2

/-- Matrix entries of `swapGate`. -/
theorem swapGate_apply (y x : Fin 2 → Bool) :
    (swapGate : Matrix _ _ ℂ) y x =
      (twoLevelUnitary ket01 ket10 ket01_ne_ket10 swapMat2 : Matrix _ _ ℂ) y x := by
  rfl

/-- The four-qubit **double-excitation gate** `G^(2)(U)` coupling `|0011⟩` and `|1100⟩`
(Eqs. at `main.tex:169-170`). -/
noncomputable def doubleExcitationGate (U : unitaryGroup Bool ℂ) : Gate 4 :=
  twoLevelUnitary (ket0l1l 2) (ket1l0l 2) (ket0l1l_ne_ket1l0l (by omega)) U

/-- Matrix entries of `doubleExcitationGate U`. -/
theorem doubleExcitationGate_apply (U : unitaryGroup Bool ℂ) (y x : Fin 4 → Bool) :
    (doubleExcitationGate U : Matrix _ _ ℂ) y x =
      (twoLevelUnitary (ket0l1l 2) (ket1l0l 2) (ket0l1l_ne_ket1l0l (by omega)) U :
        Matrix _ _ ℂ) y x := by
  rfl

/-- The `2ℓ`-qubit **order-`ℓ` excitation gate** `G^(ℓ)(U)` coupling `|0^ℓ 1^ℓ⟩` and `|1^ℓ 0^ℓ⟩`
(Eqs. at `main.tex:176-177`). -/
noncomputable def excitationGate (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (U : unitaryGroup Bool ℂ) : Gate (2 * ℓ) :=
  twoLevelUnitary (ket0l1l ℓ) (ket1l0l ℓ) (ket0l1l_ne_ket1l0l hℓ) U

/-- `singleExcitationGate U` is particle-conserving. -/
theorem isParticleConserving_singleExcitationGate (U : unitaryGroup Bool ℂ) :
    IsParticleConserving (singleExcitationGate U) :=
  isParticleConserving_twoLevelUnitary ket01_ne_ket10
    (hammingWeight_ket01.trans hammingWeight_ket10.symm) U

/-- `givensGate θ` is particle-conserving. -/
theorem isParticleConserving_givensGate (θ : ℝ) :
    IsParticleConserving (givensGate θ) :=
  isParticleConserving_singleExcitationGate (givensMat2 θ)

/-- `swapGate` is particle-conserving. -/
theorem isParticleConserving_swapGate : IsParticleConserving swapGate :=
  isParticleConserving_singleExcitationGate swapMat2

/-- `doubleExcitationGate U` is particle-conserving. -/
theorem isParticleConserving_doubleExcitationGate (U : unitaryGroup Bool ℂ) :
    IsParticleConserving (doubleExcitationGate U) :=
  isParticleConserving_twoLevelUnitary (ket0l1l_ne_ket1l0l (by omega))
    ((hammingWeight_ket0l1l 2).trans (hammingWeight_ket1l0l 2).symm) U

/-- `excitationGate ℓ hℓ U` is particle-conserving (`main.tex:179`). -/
theorem isParticleConserving_excitationGate (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (U : unitaryGroup Bool ℂ) :
    IsParticleConserving (excitationGate ℓ hℓ U) :=
  isParticleConserving_twoLevelUnitary (ket0l1l_ne_ket1l0l hℓ)
    ((hammingWeight_ket0l1l ℓ).trans (hammingWeight_ket1l0l ℓ).symm) U

/-- Action of `singleExcitationGate U` on `|01⟩` (`main.tex:75-82`). -/
theorem singleExcitationGate_eval_ket01 (U : unitaryGroup Bool ℂ) :
    unitaryEquiv (singleExcitationGate U) (ket ket01) =
      U.1 false false • ket ket01 + U.1 true false • ket ket10 :=
  twoLevelUnitary_eval_ket_left ket01 ket10 ket01_ne_ket10 U

/-- Action of `singleExcitationGate U` on `|10⟩` (`main.tex:75-82`). -/
theorem singleExcitationGate_eval_ket10 (U : unitaryGroup Bool ℂ) :
    unitaryEquiv (singleExcitationGate U) (ket ket10) =
      U.1 false true • ket ket01 + U.1 true true • ket ket10 :=
  twoLevelUnitary_eval_ket_right ket01 ket10 ket01_ne_ket10 U

/-- Action of `excitationGate ℓ hℓ U` on `|0^ℓ 1^ℓ⟩` (Eq. `eq:g^l_1`, `main.tex:176`). -/
theorem excitationGate_eval_ket0l1l (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (U : unitaryGroup Bool ℂ) :
    unitaryEquiv (excitationGate ℓ hℓ U) (ket (ket0l1l ℓ)) =
      U.1 false false • ket (ket0l1l ℓ) + U.1 true false • ket (ket1l0l ℓ) :=
  twoLevelUnitary_eval_ket_left (ket0l1l ℓ) (ket1l0l ℓ) (ket0l1l_ne_ket1l0l hℓ) U

/-- Action of `excitationGate ℓ hℓ U` on `|1^ℓ 0^ℓ⟩` (Eq. `eq:g^l_2`, `main.tex:177`). -/
theorem excitationGate_eval_ket1l0l (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (U : unitaryGroup Bool ℂ) :
    unitaryEquiv (excitationGate ℓ hℓ U) (ket (ket1l0l ℓ)) =
      U.1 false true • ket (ket0l1l ℓ) + U.1 true true • ket (ket1l0l ℓ) :=
  twoLevelUnitary_eval_ket_right (ket0l1l ℓ) (ket1l0l ℓ) (ket0l1l_ne_ket1l0l hℓ) U

/-! ### Multi-controlled gates and the controlled single-excitation gate set -/

/-- Splitting `Fin (m + k) → Bool` into the `m` control bits and `k` target bits. -/
def splitCtrlEquiv (m k : ℕ) : (Fin (m + k) → Bool) ≃ (Fin m → Bool) × (Fin k → Bool) where
  toFun z := (fun i ↦ z (Fin.castAdd k i), fun j ↦ z (Fin.natAdd m j))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    funext i
    exact Fin.addCases (fun a ↦ by simp [Fin.append_left])
      (fun b ↦ by simp [Fin.append_right]) i
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- The **`m`-controlled version** `C^(m) V` of any `k`-qubit gate `V : Gate k`, applying `V` to
the last `k` qubits precisely when the first `m` qubits equal `ctrlVals` (supporting both
control-on-`|1⟩` and control-on-`|0⟩`, `main.tex:218-222, 294`). -/
noncomputable def multiControlledGate {m k : ℕ} (ctrlVals : Fin m → Bool) (V : Gate k) :
    Gate (m + k) :=
  ⟨Matrix.of fun y x ↦
      if (fun i : Fin m ↦ y (Fin.castAdd k i)) = (fun i : Fin m ↦ x (Fin.castAdd k i)) then
        if (fun i : Fin m ↦ x (Fin.castAdd k i)) = ctrlVals then
          V.1 (fun j : Fin k ↦ y (Fin.natAdd m j)) (fun j : Fin k ↦ x (Fin.natAdd m j))
        else if (fun j : Fin k ↦ y (Fin.natAdd m j)) = (fun j : Fin k ↦ x (Fin.natAdd m j)) then
          1
        else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hV := Matrix.mem_unitaryGroup_iff.mp V.2
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let yc : Fin m → Bool := fun i ↦ y (Fin.castAdd k i)
    let yt : Fin k → Bool := fun j ↦ y (Fin.natAdd m j)
    let xc : Fin m → Bool := fun i ↦ x (Fin.castAdd k i)
    let xt : Fin k → Bool := fun j ↦ x (Fin.natAdd m j)
    have hsum : ∑ z : Fin (m + k) → Bool,
        (if yc = (fun i ↦ z (Fin.castAdd k i)) then
          if (fun i ↦ z (Fin.castAdd k i)) = ctrlVals then
            V.1 yt (fun j ↦ z (Fin.natAdd m j))
          else if yt = (fun j ↦ z (Fin.natAdd m j)) then 1 else 0
        else 0) *
        star (if xc = (fun i ↦ z (Fin.castAdd k i)) then
          if (fun i ↦ z (Fin.castAdd k i)) = ctrlVals then
            V.1 xt (fun j ↦ z (Fin.natAdd m j))
          else if xt = (fun j ↦ z (Fin.natAdd m j)) then 1 else 0
        else 0) =
        ∑ p : (Fin m → Bool) × (Fin k → Bool),
          (if yc = p.1 then
            if p.1 = ctrlVals then V.1 yt p.2 else if yt = p.2 then 1 else 0
          else 0) *
          star (if xc = p.1 then
            if p.1 = ctrlVals then V.1 xt p.2 else if xt = p.2 then 1 else 0
          else 0) :=
      Fintype.sum_equiv (splitCtrlEquiv m k) _ _ (fun _ ↦ rfl)
    change _ = if y = x then 1 else 0
    have hyx_iff : y = x ↔ yc = xc ∧ yt = xt := by
      have h := (splitCtrlEquiv m k).injective.eq_iff (a := y) (b := x)
      simpa [splitCtrlEquiv, Prod.ext_iff, yc, yt, xc, xt] using h.symm
    rw [hsum, Fintype.sum_prod_type, if_congr hyx_iff rfl rfl]
    by_cases hcx : yc = xc
    · rw [hcx]
      rw [Finset.sum_eq_single xc]
      · simp only [↓reduceIte, true_and]
        by_cases hctrl : xc = ctrlVals
        · simp only [hctrl, ↓reduceIte]
          have htot := congrFun (congrFun hV yt) xt
          simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using htot
        · simp only [hctrl, ↓reduceIte]
          rw [Finset.sum_eq_single yt]
          · by_cases hty : yt = xt
            · rw [hty]; simp
            · simp [hty, Ne.symm hty]
          · intro w _ hw; simp [Ne.symm hw]
          · intro h; exact absurd (Finset.mem_univ yt) h
      · intro c _ hc
        simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ xc) h
    · simp only [hcx, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases h1 : yc = c
      · rw [← h1]; simp [Ne.symm hcx]
      · simp [h1]⟩

/-- Matrix entries of `multiControlledGate ctrlVals V`. -/
theorem multiControlledGate_apply {m k : ℕ} (ctrlVals : Fin m → Bool) (V : Gate k)
    (y x : Fin (m + k) → Bool) :
    (multiControlledGate ctrlVals V : Matrix _ _ ℂ) y x =
      if (fun i : Fin m ↦ y (Fin.castAdd k i)) = (fun i : Fin m ↦ x (Fin.castAdd k i)) then
        if (fun i : Fin m ↦ x (Fin.castAdd k i)) = ctrlVals then
          V.1 (fun j : Fin k ↦ y (Fin.natAdd m j)) (fun j : Fin k ↦ x (Fin.natAdd m j))
        else if (fun j : Fin k ↦ y (Fin.natAdd m j)) = (fun j : Fin k ↦ x (Fin.natAdd m j)) then
          1
        else 0
      else 0 := by
  rfl

/-- `multiControlledGate ctrlVals` preserves particle conservation (`main.tex:221-222`). -/
theorem isParticleConserving_multiControlledGate {m k : ℕ} (ctrlVals : Fin m → Bool)
    {V : Gate k} (hV : IsParticleConserving V) :
    IsParticleConserving (multiControlledGate ctrlVals V) := by
  rw [isParticleConserving_iff_entries] at hV ⊢
  intro y x hne
  rw [multiControlledGate_apply]
  split_ifs with hctrl hmatch htgt
  · refine hV _ _ ?_
    intro hw
    apply hne
    have hsplit (z : Fin (m + k) → Bool) :
        hammingWeight z =
          hammingWeight (fun i : Fin m ↦ z (Fin.castAdd k i)) +
            hammingWeight (fun j : Fin k ↦ z (Fin.natAdd m j)) := by
      simp only [hammingWeight_eq_card, Finset.card_filter, Fin.sum_univ_add]
    rw [hsplit y, hsplit x, hctrl, hw]
  · exfalso
    apply hne
    have hyx : y = x := by
      funext i
      exact Fin.addCases (fun a ↦ congrFun hctrl a) (fun b ↦ congrFun htgt b) i
    rw [hyx]
  · rfl
  · rfl

/-- `multiControlledGate ctrlVals` is multiplicative in `V`. -/
theorem multiControlledGate_mul {m k : ℕ} (ctrlVals : Fin m → Bool) (U V : Gate k) :
    multiControlledGate ctrlVals (U * V) =
      multiControlledGate ctrlVals U * multiControlledGate ctrlVals V := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, multiControlledGate_apply]
  let yc : Fin m → Bool := fun i ↦ y (Fin.castAdd k i)
  let yt : Fin k → Bool := fun j ↦ y (Fin.natAdd m j)
  let xc : Fin m → Bool := fun i ↦ x (Fin.castAdd k i)
  let xt : Fin k → Bool := fun j ↦ x (Fin.natAdd m j)
  have hsum : ∑ z : Fin (m + k) → Bool,
      (multiControlledGate ctrlVals U).1 y z * (multiControlledGate ctrlVals V).1 z x =
      ∑ p : (Fin m → Bool) × (Fin k → Bool),
        (if yc = p.1 then
          if p.1 = ctrlVals then U.1 yt p.2 else if yt = p.2 then 1 else 0
        else 0) *
        (if p.1 = xc then
          if xc = ctrlVals then V.1 p.2 xt else if p.2 = xt then 1 else 0
        else 0) :=
    Fintype.sum_equiv (splitCtrlEquiv m k) _ _ (fun _ ↦ by
      rw [multiControlledGate_apply, multiControlledGate_apply]; rfl)
  rw [hsum, Fintype.sum_prod_type]
  change (if yc = xc then
      if xc = ctrlVals then (U * V).1 yt xt else if yt = xt then 1 else 0
    else 0) = _
  by_cases hcx : yc = xc
  · rw [hcx]
    rw [Finset.sum_eq_single xc]
    · simp only [↓reduceIte]
      by_cases hctrl : xc = ctrlVals
      · simp [hctrl, Submonoid.coe_mul, Matrix.mul_apply]
      · simp only [hctrl, ↓reduceIte]
        rw [Finset.sum_eq_single yt]
        · simp
        · intro w _ hw; simp [Ne.symm hw]
        · intro h; exact absurd (Finset.mem_univ yt) h
    · intro c _ hc; simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ xc) h
  · simp only [hcx, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases h1 : yc = c
    · rw [← h1]; simp [hcx]
    · simp [h1]

/-- The **three-qubit controlled single-excitation gate** `CG` (Eq. (2), `main.tex:84-95`,
`main.tex:184`, and control-on-`|0⟩` per `main.tex:218-222`). -/
noncomputable def controlledSingleExcitationGate (ctrlVal : Bool) (U : unitaryGroup Bool ℂ) :
    Gate 3 :=
  multiControlledGate (fun _ : Fin 1 ↦ ctrlVal) (singleExcitationGate U)

/-- Equational characterization of `controlledSingleExcitationGate`. -/
theorem controlledSingleExcitationGate_eq (ctrlVal : Bool) (U : unitaryGroup Bool ℂ) :
    controlledSingleExcitationGate ctrlVal U =
      multiControlledGate (fun _ : Fin 1 ↦ ctrlVal) (singleExcitationGate U) := by
  rfl

/-- The **Fredkin (controlled-SWAP) gate** `F` (`main.tex:195-208`) with control value
`ctrlVal : Bool`. -/
noncomputable def fredkinGate (ctrlVal : Bool) : Gate 3 :=
  controlledSingleExcitationGate ctrlVal swapMat2

/-- Equational characterization of `fredkinGate`. -/
theorem fredkinGate_eq (ctrlVal : Bool) :
    fredkinGate ctrlVal = controlledSingleExcitationGate ctrlVal swapMat2 := by
  rfl

/-- `controlledSingleExcitationGate ctrlVal U` is particle-conserving. -/
theorem isParticleConserving_controlledSingleExcitationGate
    (ctrlVal : Bool) (U : unitaryGroup Bool ℂ) :
    IsParticleConserving (controlledSingleExcitationGate ctrlVal U) :=
  isParticleConserving_multiControlledGate _ (isParticleConserving_singleExcitationGate U)

/-- `fredkinGate ctrlVal` is particle-conserving. -/
theorem isParticleConserving_fredkinGate (ctrlVal : Bool) :
    IsParticleConserving (fredkinGate ctrlVal) :=
  isParticleConserving_controlledSingleExcitationGate ctrlVal swapMat2

/-- `fredkinGate ctrlVal` is an involution. -/
@[simp] theorem fredkinGate_mul_self (ctrlVal : Bool) :
    fredkinGate ctrlVal * fredkinGate ctrlVal = 1 := by
  rw [fredkinGate, controlledSingleExcitationGate, ← multiControlledGate_mul]
  have hsq : singleExcitationGate swapMat2 * singleExcitationGate swapMat2 = 1 := by
    rw [singleExcitationGate, twoLevelUnitary_mul, swapMat2_mul_self, twoLevelUnitary_one]
  rw [hsq]
  apply Subtype.ext
  ext y x
  change (multiControlledGate (fun _ : Fin 1 ↦ ctrlVal) (1 : Gate 2)).1 y x =
    (1 : Matrix _ _ ℂ) y x
  rw [multiControlledGate_apply, Matrix.one_apply]
  have hyx : y = x ↔
      (fun i : Fin 1 ↦ y (Fin.castAdd 2 i)) = (fun i : Fin 1 ↦ x (Fin.castAdd 2 i)) ∧
      (fun j : Fin 2 ↦ y (Fin.natAdd 1 j)) = (fun j : Fin 2 ↦ x (Fin.natAdd 1 j)) := by
    have h := (splitCtrlEquiv 1 2).injective.eq_iff (a := y) (b := x)
    simpa [splitCtrlEquiv, Prod.ext_iff] using h.symm
  rw [if_congr hyx rfl rfl]
  split_ifs <;> simp_all

/-- The **universal gate set of three-qubit controlled single-excitation gates**
(with control on `|0⟩` or `|1⟩`, Section 1–3 of `arXiv:2106.13839`). -/
def controlledSingleExcitationGateSet : Set (Σ k, Gate k) :=
  {g | ∃ (ctrlVal : Bool) (U : unitaryGroup Bool ℂ),
    g = ⟨3, controlledSingleExcitationGate ctrlVal U⟩}

/-- Every controlled single-excitation gate belongs to `controlledSingleExcitationGateSet`. -/
theorem controlledSingleExcitationGate_mem_controlledSingleExcitationGateSet
    (ctrlVal : Bool) (U : unitaryGroup Bool ℂ) :
    (⟨3, controlledSingleExcitationGate ctrlVal U⟩ : Σ k, Gate k) ∈
      controlledSingleExcitationGateSet :=
  ⟨ctrlVal, U, rfl⟩

/-- Every Fredkin gate belongs to `controlledSingleExcitationGateSet`. -/
theorem fredkinGate_mem_controlledSingleExcitationGateSet (ctrlVal : Bool) :
    (⟨3, fredkinGate ctrlVal⟩ : Σ k, Gate k) ∈ controlledSingleExcitationGateSet :=
  ⟨ctrlVal, swapMat2, rfl⟩

/-- Every gate in `controlledSingleExcitationGateSet` is particle-conserving. -/
theorem isParticleConserving_of_mem_controlledSingleExcitationGateSet {g : Σ k, Gate k}
    (hg : g ∈ controlledSingleExcitationGateSet) : IsParticleConserving g.2 := by
  obtain ⟨ctrlVal, U, rfl⟩ := hg
  exact isParticleConserving_controlledSingleExcitationGate ctrlVal U

/-- The multi-controlled order-`ℓ` excitation gate `C^(m) G^(ℓ)` (Section 3.1, `main.tex:294`). -/
noncomputable def multiControlledExcitationGate (m ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (ctrlVals : Fin m → Bool) (U : unitaryGroup Bool ℂ) : Gate (m + 2 * ℓ) :=
  multiControlledGate ctrlVals (excitationGate ℓ hℓ U)

/-- Equational characterization of `multiControlledExcitationGate`. -/
theorem multiControlledExcitationGate_eq (m ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (ctrlVals : Fin m → Bool) (U : unitaryGroup Bool ℂ) :
    multiControlledExcitationGate m ℓ hℓ ctrlVals U =
      multiControlledGate ctrlVals (excitationGate ℓ hℓ U) := by
  rfl

/-- The multi-controlled single-excitation gate `C^(m) G` (Section 3.2, `main.tex:323`). -/
noncomputable def multiControlledSingleExcitationGate (m : ℕ)
    (ctrlVals : Fin m → Bool) (U : unitaryGroup Bool ℂ) : Gate (m + 2) :=
  multiControlledGate ctrlVals (singleExcitationGate U)

/-- Equational characterization of `multiControlledSingleExcitationGate`. -/
theorem multiControlledSingleExcitationGate_eq (m : ℕ)
    (ctrlVals : Fin m → Bool) (U : unitaryGroup Bool ℂ) :
    multiControlledSingleExcitationGate m ctrlVals U =
      multiControlledGate ctrlVals (singleExcitationGate U) := by
  rfl

/-- The multi-controlled SWAP gate `C^(m) SWAP` (Section 3.2, `main.tex:335`). -/
noncomputable def multiControlledSwapGate (m : ℕ) (ctrlVals : Fin m → Bool) : Gate (m + 2) :=
  multiControlledSingleExcitationGate m ctrlVals swapMat2

/-- Equational characterization of `multiControlledSwapGate`. -/
theorem multiControlledSwapGate_eq (m : ℕ) (ctrlVals : Fin m → Bool) :
    multiControlledSwapGate m ctrlVals =
      multiControlledSingleExcitationGate m ctrlVals swapMat2 := by
  rfl

/-! ### Two-level unitaries as multi-controlled excitation gates (Section 3.1) -/

/-- Placing `multiControlledGate ctrlVals (twoLevelUnitary u v huv U)` along an equivalence
`e : Fin (m + k) ≃ Fin n` yields `twoLevelUnitary` on the corresponding lifted basis strings. -/
theorem place_multiControlledGate_twoLevelUnitary {m k n : ℕ}
    (e : Fin (m + k) ≃ Fin n) (ctrlVals : Fin m → Bool)
    (u v : Fin k → Bool) (huv : u ≠ v) (U : unitaryGroup Bool ℂ) :
    place e.toEmbedding (multiControlledGate ctrlVals (twoLevelUnitary u v huv U)) =
      twoLevelUnitary
        ((Fin.append ctrlVals u) ∘ e.symm)
        ((Fin.append ctrlVals v) ∘ e.symm)
        (fun h ↦ huv <| funext fun j ↦ by
          have := congrFun h (e (Fin.natAdd m j))
          simpa [Function.comp_apply, Fin.append_right] using this)
        U := by
  let x₀ : Fin n → Bool := (Fin.append ctrlVals u) ∘ e.symm
  let y₀ : Fin n → Bool := (Fin.append ctrlVals v) ∘ e.symm
  have hxy₀ : x₀ ≠ y₀ := fun h ↦ huv <| funext fun j ↦ by
    have := congrFun h (e (Fin.natAdd m j))
    simpa [x₀, y₀, Function.comp_apply, Fin.append_right] using this
  apply Subtype.ext
  ext a b
  rw [place_apply, twoLevelUnitary_apply]
  have hoff : ∀ j : Fin n, (¬∃ i : Fin (m + k), e.toEmbedding i = j) → a j = b j := fun j hj ↦
    absurd ⟨e.symm j, e.apply_symm_apply j⟩ hj
  rw [ite_eq_left hoff, multiControlledGate_apply]
  let ac : Fin m → Bool := fun i ↦ a (e (Fin.castAdd k i))
  let atgt : Fin k → Bool := fun j ↦ a (e (Fin.natAdd m j))
  let bc : Fin m → Bool := fun i ↦ b (e (Fin.castAdd k i))
  let btgt : Fin k → Bool := fun j ↦ b (e (Fin.natAdd m j))
  have ha_x : a = x₀ ↔ ac = ctrlVals ∧ atgt = u := by
    constructor
    · intro h; subst h
      exact ⟨funext fun i ↦ by simp [ac, x₀, Fin.append_left],
        funext fun j ↦ by simp [atgt, x₀, Fin.append_right]⟩
    · rintro ⟨hc, ht⟩
      funext w
      have hw := e.apply_symm_apply w
      rw [← hw]
      exact Fin.addCases
        (fun i ↦ by simpa [ac, x₀, Fin.append_left] using congrFun hc i)
        (fun j ↦ by simpa [atgt, x₀, Fin.append_right] using congrFun ht j) (e.symm w)
  have ha_y : a = y₀ ↔ ac = ctrlVals ∧ atgt = v := by
    constructor
    · intro h; subst h
      exact ⟨funext fun i ↦ by simp [ac, y₀, Fin.append_left],
        funext fun j ↦ by simp [atgt, y₀, Fin.append_right]⟩
    · rintro ⟨hc, ht⟩
      funext w
      have hw := e.apply_symm_apply w
      rw [← hw]
      exact Fin.addCases
        (fun i ↦ by simpa [ac, y₀, Fin.append_left] using congrFun hc i)
        (fun j ↦ by simpa [atgt, y₀, Fin.append_right] using congrFun ht j) (e.symm w)
  have hb_x : b = x₀ ↔ bc = ctrlVals ∧ btgt = u := by
    constructor
    · intro h; subst h
      exact ⟨funext fun i ↦ by simp [bc, x₀, Fin.append_left],
        funext fun j ↦ by simp [btgt, x₀, Fin.append_right]⟩
    · rintro ⟨hc, ht⟩
      funext w
      have hw := e.apply_symm_apply w
      rw [← hw]
      exact Fin.addCases
        (fun i ↦ by simpa [bc, x₀, Fin.append_left] using congrFun hc i)
        (fun j ↦ by simpa [btgt, x₀, Fin.append_right] using congrFun ht j) (e.symm w)
  have hb_y : b = y₀ ↔ bc = ctrlVals ∧ btgt = v := by
    constructor
    · intro h; subst h
      exact ⟨funext fun i ↦ by simp [bc, y₀, Fin.append_left],
        funext fun j ↦ by simp [btgt, y₀, Fin.append_right]⟩
    · rintro ⟨hc, ht⟩
      funext w
      have hw := e.apply_symm_apply w
      rw [← hw]
      exact Fin.addCases
        (fun i ↦ by simpa [bc, y₀, Fin.append_left] using congrFun hc i)
        (fun j ↦ by simpa [btgt, y₀, Fin.append_right] using congrFun ht j) (e.symm w)
  have hab : a = b ↔ ac = bc ∧ atgt = btgt := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨hc, ht⟩
      funext w
      have hw := e.apply_symm_apply w
      rw [← hw]
      exact Fin.addCases
        (fun i ↦ by simpa [ac, bc] using congrFun hc i)
        (fun j ↦ by simpa [atgt, btgt] using congrFun ht j) (e.symm w)
  change (if ac = bc then
      if bc = ctrlVals then (twoLevelUnitary u v huv U).1 atgt btgt
      else if atgt = btgt then 1 else 0
    else 0) =
    if a = x₀ then
      if b = x₀ then U.1 false false
      else if b = y₀ then U.1 false true
      else 0
    else if a = y₀ then
      if b = x₀ then U.1 true false
      else if b = y₀ then U.1 true true
      else 0
    else if a = b then 1 else 0
  simp only [twoLevelUnitary_apply, ha_x, ha_y, hb_x, hb_y, hab]
  by_cases hcb : ac = bc
  · rw [hcb]
    by_cases hctrl : bc = ctrlVals
    · simp [hctrl]
    · simp [hctrl]
  · simp only [hcb, ↓reduceIte, false_and]
    by_cases hac : ac = ctrlVals
    · have hbc : bc ≠ ctrlVals := fun h ↦ hcb (hac.trans h.symm)
      simp [hac, hbc]
    · simp [hac]

/-- **Section 3.1 (`main.tex:294-300, 319-320`)**: Every two-level unitary between two distinct
`n`-qubit computational basis states `x, y` of equal Hamming weight and Hamming distance `2ℓ` is
equal to a placed multi-controlled order-`ℓ` excitation gate `C^(n - 2ℓ) G^(ℓ)`
(with `n = m + 2ℓ`). -/
theorem twoLevelUnitary_eq_place_multiControlledExcitation {n : ℕ}
    {x y : Fin n → Bool} (hxy : x ≠ y) (hw : hammingWeight x = hammingWeight y)
    (U : unitaryGroup Bool ℂ) :
    ∃ (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ctrlVals : Fin m → Bool) (A : Fin (m + 2 * ℓ) ↪ Fin n),
      hammingDist x y = 2 * ℓ ∧ m + 2 * ℓ = n ∧
      place A (multiControlledExcitationGate m ℓ hℓ ctrlVals U) = twoLevelUnitary x y hxy U := by
  classical
  let sEq : Finset (Fin n) := univ.filter (fun i ↦ x i = y i)
  let s01 : Finset (Fin n) := univ.filter (fun i ↦ x i = false ∧ y i = true)
  let s10 : Finset (Fin n) := univ.filter (fun i ↦ x i = true ∧ y i = false)
  let m : ℕ := sEq.card
  let ℓ : ℕ := s10.card
  have hs01_card : s01.card = ℓ := (card_true_false_eq_false_true hw).symm
  have hdist : hammingDist x y = 2 * ℓ := hammingDist_eq_two_mul_card_true_false hw
  have hℓ : 1 ≤ ℓ := by
    have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hxy
    omega
  have hdisj1 : Disjoint s01 s10 := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1.1] at h2
  have hdisj2 : Disjoint sEq (s01 ∪ s10) := by
    rw [Finset.disjoint_left]
    intro i hi h2
    have hxyi : x i = y i := (mem_filter.mp hi).2
    rcases mem_union.mp h2 with h | h
    · have := (mem_filter.mp h).2; simp [this.1, this.2] at hxyi
    · have := (mem_filter.mp h).2; simp [this.1, this.2] at hxyi
  have hunion : sEq ∪ (s01 ∪ s10) = univ := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, sEq, s01, s10]
    cases x i <;> cases y i <;> simp
  have hmn : m + 2 * ℓ = n := by
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, card_univ,
      Fintype.card_fin] at hcard
    change m + (s01.card + ℓ) = n at hcard
    omega
  let eEq : Fin m ≃ ↥sEq := (Fintype.equivFinOfCardEq (Fintype.card_coe sEq)).symm
  let e01 : Fin ℓ ≃ ↥s01 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs01_card])).symm
  let e10 : Fin ℓ ≃ ↥s10 := (Fintype.equivFinOfCardEq (Fintype.card_coe s10)).symm
  let eUnion1 : ↥s01 ⊕ ↥s10 ≃ ↥(s01 ∪ s10) :=
    { toFun := Sum.elim (fun a ↦ ⟨a.1, mem_union_left _ a.2⟩)
        (fun b ↦ ⟨b.1, mem_union_right _ b.2⟩)
      invFun := fun c ↦ if hc : c.1 ∈ s01 then Sum.inl ⟨c.1, hc⟩
        else Sum.inr ⟨c.1, (mem_union.mp c.2).resolve_left hc⟩
      left_inv := fun w ↦ by
        rcases w with a | b
        · simp [a.2]
        · have hb : b.1 ∉ s01 := Finset.disjoint_right.mp hdisj1 b.2
          simp [hb]
      right_inv := fun c ↦ by
        by_cases hc : c.1 ∈ s01 <;> simp [hc] }
  let eTarget : Fin (2 * ℓ) ≃ ↥(s01 ∪ s10) :=
    (finCongr (two_mul ℓ)).trans
      (finSumFinEquiv.symm.trans ((Equiv.sumCongr e01 e10).trans eUnion1))
  let eUnion2 : ↥sEq ⊕ ↥(s01 ∪ s10) ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun w ↦ if hw : w ∈ sEq then Sum.inl ⟨w, hw⟩
        else Sum.inr ⟨w, by
          have hw' : w ∈ sEq ∪ (s01 ∪ s10) := by rw [hunion]; exact mem_univ w
          exact (mem_union.mp hw').resolve_left hw⟩
      left_inv := fun w ↦ by
        rcases w with a | b
        · simp [a.2]
        · have hb : b.1 ∉ sEq := Finset.disjoint_right.mp hdisj2 b.2
          simp [hb]
      right_inv := fun w ↦ by
        by_cases hw : w ∈ sEq <;> simp [hw] }
  let eAll : Fin (m + 2 * ℓ) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr eEq eTarget).trans eUnion2)
  let ctrlVals : Fin m → Bool := fun i ↦ x (eEq i).1
  refine ⟨m, ℓ, hℓ, ctrlVals, eAll.toEmbedding, hdist, hmn, ?_⟩
  rw [multiControlledExcitationGate, excitationGate, place_multiControlledGate_twoLevelUnitary]
  have hx_eq : (Fin.append ctrlVals (ket0l1l ℓ)) ∘ eAll.symm = x := by
    funext w
    have hcomp : ∀ idx : Fin (m + 2 * ℓ),
        Fin.append ctrlVals (ket0l1l ℓ) idx = x (eAll idx) := by
      intro idx
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · simp [Fin.append_left, ctrlVals, eAll, eUnion2]
      · simp only [Fin.append_right, ket0l1l, eAll, Equiv.trans_apply,
          finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr, eUnion2,
          Equiv.coe_fn_mk, Sum.elim_inr]
        by_cases hb : b.val < ℓ
        · have hmem : (eTarget b).1 ∈ s01 := by
            have h1 : finSumFinEquiv.symm (finCongr (two_mul ℓ) b) =
                Sum.inl ⟨b.val, hb⟩ := by
              apply finSumFinEquiv.injective
              ext
              simp
            have heval : eTarget b = eUnion1 (Sum.inl (e01 ⟨b.val, hb⟩)) := by
              simp only [eTarget, Equiv.trans_apply, Equiv.sumCongr_apply]
              rw [h1]
              rfl
            rw [heval]
            exact (e01 ⟨b.val, hb⟩).2
          have hxb : x (eTarget b).1 = false := (mem_filter.mp hmem).2.1
          simp [show ¬ (ℓ ≤ b.val) by omega, hxb]
        · have hmem : (eTarget b).1 ∈ s10 := by
            have h1 : finSumFinEquiv.symm (finCongr (two_mul ℓ) b) =
                Sum.inr ⟨b.val - ℓ, by omega⟩ := by
              apply finSumFinEquiv.injective
              ext
              simp only [Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast,
                finSumFinEquiv_apply_right, Fin.val_natAdd]
              omega
            have heval : eTarget b = eUnion1 (Sum.inr (e10 ⟨b.val - ℓ, by omega⟩)) := by
              simp only [eTarget, Equiv.trans_apply, Equiv.sumCongr_apply]
              rw [h1]
              rfl
            rw [heval]
            exact (e10 ⟨b.val - ℓ, by omega⟩).2
          have hxb : x (eTarget b).1 = true := (mem_filter.mp hmem).2.1
          simp [show ℓ ≤ b.val by omega, hxb]
    simpa [Function.comp_apply, eAll.apply_symm_apply] using hcomp (eAll.symm w)
  have hy_eq : (Fin.append ctrlVals (ket1l0l ℓ)) ∘ eAll.symm = y := by
    funext w
    have hcomp : ∀ idx : Fin (m + 2 * ℓ),
        Fin.append ctrlVals (ket1l0l ℓ) idx = y (eAll idx) := by
      intro idx
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · have heqa : x (eEq a).1 = y (eEq a).1 := (mem_filter.mp (eEq a).2).2
        simp [Fin.append_left, ctrlVals, eAll, eUnion2, heqa]
      · simp only [Fin.append_right, ket1l0l, eAll, Equiv.trans_apply,
          finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr, eUnion2,
          Equiv.coe_fn_mk, Sum.elim_inr]
        by_cases hb : b.val < ℓ
        · have hmem : (eTarget b).1 ∈ s01 := by
            have h1 : finSumFinEquiv.symm (finCongr (two_mul ℓ) b) =
                Sum.inl ⟨b.val, hb⟩ := by
              apply finSumFinEquiv.injective
              ext
              simp
            have heval : eTarget b = eUnion1 (Sum.inl (e01 ⟨b.val, hb⟩)) := by
              simp only [eTarget, Equiv.trans_apply, Equiv.sumCongr_apply]
              rw [h1]
              rfl
            rw [heval]
            exact (e01 ⟨b.val, hb⟩).2
          have hyb : y (eTarget b).1 = true := (mem_filter.mp hmem).2.2
          simp [hb, hyb]
        · have hmem : (eTarget b).1 ∈ s10 := by
            have h1 : finSumFinEquiv.symm (finCongr (two_mul ℓ) b) =
                Sum.inr ⟨b.val - ℓ, by omega⟩ := by
              apply finSumFinEquiv.injective
              ext
              simp only [Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast,
                finSumFinEquiv_apply_right, Fin.val_natAdd]
              omega
            have heval : eTarget b = eUnion1 (Sum.inr (e10 ⟨b.val - ℓ, by omega⟩)) := by
              simp only [eTarget, Equiv.trans_apply, Equiv.sumCongr_apply]
              rw [h1]
              rfl
            rw [heval]
            exact (e10 ⟨b.val - ℓ, by omega⟩).2
          have hyb : y (eTarget b).1 = false := (mem_filter.mp hmem).2.2
          simp [hb, hyb]
    simpa [Function.comp_apply, eAll.apply_symm_apply] using hcomp (eAll.symm w)
  apply Subtype.ext
  ext a b
  simp only [twoLevelUnitary_apply, hx_eq, hy_eq]

/-- **Single-excitation specialization**: when two equal-weight `n`-qubit basis states `x, y`
differ by a single excitation (`hammingDist x y = 2`), `twoLevelUnitary x y hxy U` equals a
placed `(n - 2)`-controlled single-excitation gate `C^(n-2) G(U)`. -/
theorem twoLevelUnitary_eq_place_multiControlledSingleExcitation {n : ℕ}
    {x y : Fin n → Bool} (hxy : x ≠ y) (hw : hammingWeight x = hammingWeight y)
    (hdist : hammingDist x y = 2) (U : unitaryGroup Bool ℂ) :
    ∃ (m : ℕ) (ctrlVals : Fin m → Bool) (A : Fin (m + 2) ↪ Fin n),
      m + 2 = n ∧
      place A (multiControlledSingleExcitationGate m ctrlVals U) = twoLevelUnitary x y hxy U := by
  obtain ⟨m, ℓ, hℓ, ctrlVals, A, hd, hmn, hplace⟩ :=
    twoLevelUnitary_eq_place_multiControlledExcitation hxy hw U
  have hℓ1 : ℓ = 1 := by omega
  subst hℓ1
  refine ⟨m, ctrlVals, A, hmn, ?_⟩
  have heq : multiControlledSingleExcitationGate m ctrlVals U =
      multiControlledExcitationGate m 1 hℓ ctrlVals U := by
    apply Subtype.ext
    ext a b
    simp only [multiControlledSingleExcitationGate, multiControlledExcitationGate,
      multiControlledGate_apply, singleExcitationGate, excitationGate, twoLevelUnitary_apply]
    have h01 : ket01 = ket0l1l 1 := funext fun i ↦ by fin_cases i <;> decide
    have h10 : ket10 = ket1l0l 1 := funext fun i ↦ by fin_cases i <;> decide
    simp [h01, h10]
  rw [heq, hplace]

/-! ### Non-universality of uncontrolled excitation gates on 3 qubits (`main.tex:181-182`) -/

/-- The gate set of all uncontrolled order-`ℓ` excitation gates `G^(ℓ)(U)` (`ℓ ≥ 1`). -/
def uncontrolledExcitationGateSet : Set (Σ k, Gate k) :=
  {g | ∃ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (U : unitaryGroup Bool ℂ),
    g = ⟨2 * ℓ, excitationGate ℓ hℓ U⟩}

/-- Every gate in `uncontrolledExcitationGateSet` is particle-conserving. -/
theorem isParticleConserving_of_mem_uncontrolledExcitationGateSet {g : Σ k, Gate k}
    (hg : g ∈ uncontrolledExcitationGateSet) : IsParticleConserving g.2 := by
  obtain ⟨ℓ, hℓ, U, rfl⟩ := hg
  exact isParticleConserving_excitationGate ℓ hℓ U

/-- The determinant of a two-level unitary `twoLevelUnitary x y hxy U` equals `det U`. -/
private theorem det_twoLevelUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι) (hxy : x ≠ y) (U : unitaryGroup Bool ℂ) :
    Matrix.det (twoLevelUnitary x y hxy U : Matrix ι ι ℂ) =
      Matrix.det (U : Matrix Bool Bool ℂ) := by
  classical
  let s : Finset ι := {x, y}
  let e : Bool ⊕ {z : ι // z ∉ s} ≃ ι :=
    { toFun := Sum.elim (fun b ↦ if b then y else x) Subtype.val
      invFun := fun z ↦
        if hz : z = x then Sum.inl false
        else if hz' : z = y then Sum.inl true
        else Sum.inr ⟨z, by simp [s, hz, hz']⟩
      left_inv := fun w ↦ by
        rcases w with b | ⟨z, hz⟩
        · cases b <;> simp [hxy.symm]
        · simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          simp [hz.1, hz.2]
      right_inv := fun z ↦ by
        by_cases hzx : z = x
        · subst hzx; simp
        · by_cases hzy : z = y
          · subst hzy; simp [hxy.symm]
          · simp [hzx, hzy] }
  have hsub : (twoLevelUnitary x y hxy U : Matrix ι ι ℂ).submatrix e e =
      Matrix.fromBlocks (U : Matrix Bool Bool ℂ) 0 0 (1 : Matrix {z : ι // z ∉ s} _ ℂ) := by
    ext a b
    rcases a with p | ⟨z, hz⟩ <;> rcases b with q | ⟨w, hw⟩
    · cases p <;> cases q <;>
        simp [e, twoLevelUnitary_apply, hxy.symm]
    · simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      cases p <;> simp [e, twoLevelUnitary_apply, hxy.symm, hw.1, hw.2]
    · simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      cases q <;> simp [e, twoLevelUnitary_apply, hz.1, hz.2]
    · simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hz hw
      simp [e, twoLevelUnitary_apply, hz.1, hz.2, Matrix.one_apply, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one]

/-- On 3 qubits, any placed single-excitation gate acts as a single two-level unitary with the
same `2 × 2` matrix `U` on both the 1-particle sector `ℋ₁` and the 2-particle sector `ℋ₂`, hence
has equal determinants on `ℋ₁` and `ℋ₂`. -/
private theorem det_restrictSector_place_singleExcitation_three (A : Fin 2 ↪ Fin 3)
    (U : unitaryGroup Bool ℂ) :
    Matrix.det (restrictSector (place A (singleExcitationGate U))
        (isParticleConserving_place A (isParticleConserving_singleExcitationGate U)) 1).1 =
      Matrix.det (restrictSector (place A (singleExcitationGate U))
        (isParticleConserving_place A (isParticleConserving_singleExcitationGate U)) 2).1 := by
  classical
  have hother : ∃ c : Fin 3, c ≠ A 0 ∧ c ≠ A 1 := by
    have hcard : ({A 0, A 1} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
    have hne : ({A 0, A 1} : Finset (Fin 3)) ≠ Finset.univ := by
      intro h
      have hc := congrArg Finset.card h
      rw [Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hnonempty : ({A 0, A 1} : Finset (Fin 3))ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
      exact hne
    obtain ⟨c, hc⟩ := hnonempty
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, hc.1, hc.2⟩
  obtain ⟨c, hc0, hc1⟩ := hother
  have hA01 : A 0 ≠ A 1 := fun h ↦ by have := A.injective h; simp at this
  have hcard_univ : ({A 0, A 1, c} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hA01, hc0.symm]),
      Finset.card_insert_of_notMem (by simp [hc1.symm]), Finset.card_singleton]
    rfl
  have htri (j : Fin 3) : j = A 0 ∨ j = A 1 ∨ j = c := by
    have hj : j ∈ ({A 0, A 1, c} : Finset (Fin 3)) := by rw [hcard_univ]; exact Finset.mem_univ j
    simpa [or_assoc] using hj
  have hsec (b : Bool) :
      Matrix.det (restrictSector (place A (singleExcitationGate U))
          (isParticleConserving_place A (isParticleConserving_singleExcitationGate U))
          (if b then 2 else 1)).1 =
        Matrix.det (U : Matrix Bool Bool ℂ) := by
    let x : Fin 3 → Bool := fun j ↦ if j = A 1 then true else if j = A 0 then false else b
    let y : Fin 3 → Bool := fun j ↦ if j = A 0 then true else if j = A 1 then false else b
    have hwx : hammingWeight x = if b then 2 else 1 := by
      rw [hammingWeight_eq_card, ← hcard_univ, Finset.card_filter,
        Finset.sum_insert (by simp [hA01, hc0.symm]),
        Finset.sum_insert (by simp [hc1.symm]), Finset.sum_singleton]
      cases b <;> simp [x, hA01, hA01.symm, hc0, hc1]
    have hwy : hammingWeight y = if b then 2 else 1 := by
      rw [hammingWeight_eq_card, ← hcard_univ, Finset.card_filter,
        Finset.sum_insert (by simp [hA01, hc0.symm]),
        Finset.sum_insert (by simp [hc1.symm]), Finset.sum_singleton]
      cases b <;> simp [y, hA01, hA01.symm, hc0, hc1]
    let xs : {z : Fin 3 → Bool // hammingWeight z = if b then 2 else 1} := ⟨x, hwx⟩
    let ys : {z : Fin 3 → Bool // hammingWeight z = if b then 2 else 1} := ⟨y, hwy⟩
    have hxy : xs ≠ ys := by
      intro h
      have := congrFun (congrArg Subtype.val h) (A 0)
      simp [xs, ys, x, y, hA01] at this
    have heq : restrictSector (place A (singleExcitationGate U))
        (isParticleConserving_place A (isParticleConserving_singleExcitationGate U))
        (if b then 2 else 1) = twoLevelUnitary xs ys hxy U := by
      apply Subtype.ext
      ext u v
      rw [restrictSector_apply, place_apply, twoLevelUnitary_apply]
      have hoff_iff : (∀ j : Fin 3, (¬∃ i : Fin 2, A i = j) → u.1 j = v.1 j) ↔ u.1 c = v.1 c := by
        constructor
        · intro h
          refine h c ?_
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hc0 hi.symm
          · exact hc1 hi.symm
        · intro h j hj
          rcases htri j with rfl | rfl | rfl
          · exact absurd ⟨0, rfl⟩ hj
          · exact absurd ⟨1, rfl⟩ hj
          · exact h
      have hA_eq : ∀ z : {z : Fin 3 → Bool // hammingWeight z = if b then 2 else 1},
          (z.1 ∘ A = ket01 ↔ z = xs) ∧ (z.1 ∘ A = ket10 ↔ z = ys) := by
        intro z
        have hsum_z : (if z.1 (A 0) = true then 1 else 0) +
            (if z.1 (A 1) = true then 1 else 0) +
            (if z.1 c = true then 1 else 0) = if b then 2 else 1 := by
          have hz := z.2
          rw [hammingWeight_eq_card, ← hcard_univ, Finset.card_filter,
            Finset.sum_insert (by simp [hA01, hc0.symm]),
            Finset.sum_insert (by simp [hc1.symm]), Finset.sum_singleton] at hz
          omega
        constructor
        · constructor
          · intro h01
            have hz0 : z.1 (A 0) = false := by simpa [ket01] using congrFun h01 0
            have hz1 : z.1 (A 1) = true := by simpa [ket01] using congrFun h01 1
            have hzc : z.1 c = b := by
              rcases Bool.eq_false_or_eq_true b with hb | hb <;>
                rcases Bool.eq_false_or_eq_true (z.1 c) with hcz | hcz <;>
                simp [hz0, hz1, hb, hcz] at hsum_z ⊢
            apply Subtype.ext; funext j
            rcases htri j with rfl | rfl | rfl
            · simp [xs, x, hA01, hz0]
            · simp [xs, x, hz1]
            · simp [xs, x, hc0, hc1, hzc]
          · intro hz; subst hz
            funext i; fin_cases i <;> simp [xs, x, ket01, hA01]
        · constructor
          · intro h10
            have hz0 : z.1 (A 0) = true := by simpa [ket10] using congrFun h10 0
            have hz1 : z.1 (A 1) = false := by simpa [ket10] using congrFun h10 1
            have hzc : z.1 c = b := by
              rcases Bool.eq_false_or_eq_true b with hb | hb <;>
                rcases Bool.eq_false_or_eq_true (z.1 c) with hcz | hcz <;>
                simp [hz0, hz1, hb, hcz] at hsum_z ⊢
            apply Subtype.ext; funext j
            rcases htri j with rfl | rfl | rfl
            · simp [ys, y, hz0]
            · simp [ys, y, hA01.symm, hz1]
            · simp [ys, y, hc0, hc1, hzc]
          · intro hz; subst hz
            funext i; fin_cases i <;> simp [ys, y, ket10, hA01.symm]
      simp only [singleExcitationGate, twoLevelUnitary_apply, (hA_eq u).1, (hA_eq u).2,
        (hA_eq v).1, (hA_eq v).2, hoff_iff]
      by_cases huc : u.1 c = v.1 c
      · rw [ite_eq_left huc]
        by_cases hux : u = xs
        · simp [hux]
        · by_cases huy : u = ys
          · simp [huy]
          · have huv_iff : u.1 ∘ A = v.1 ∘ A ↔ u = v := by
              constructor
              · intro h
                apply Subtype.ext; funext j
                rcases htri j with rfl | rfl | rfl
                · exact congrFun h 0
                · exact congrFun h 1
                · exact huc
              · intro h; rw [h]
            simp [hux, huy, huv_iff]
      · rw [ite_eq_right huc]
        have huv : u ≠ v := fun h ↦ huc (by rw [h])
        by_cases hux : u = xs
        · subst hux
          have hvx : v ≠ xs := huv.symm
          have hvy : v ≠ ys := by
            intro h; subst h; apply huc; simp [xs, ys, x, y, hc0, hc1]
          simp [hvx, hvy]
        · by_cases huy : u = ys
          · subst huy
            have hvx : v ≠ xs := by
              intro h; subst h; apply huc; simp [xs, ys, x, y, hc0, hc1]
            have hvy : v ≠ ys := huv.symm
            simp [hvx, hvy]
          · simp [hux, huy, huv]
    rw [heq, det_twoLevelUnitary]
  exact (hsec false).trans (hsec true).symm

/-- **Non-universality of uncontrolled excitation gates** (Section 2.2, `main.tex:181-182`):
no 3-qubit circuit composed solely of uncontrolled excitation gates `G^(ℓ)` can implement the
particle-conserving Fredkin gate `F`. -/
theorem not_universal_uncontrolled_excitation_three_qubits :
    ¬ ∃ C : Circuit 3, C.IsOver uncontrolledExcitationGateSet ∧
      Circuit.matrix C = fredkinGate true := by
  rintro ⟨C, hC, hmat⟩
  have hpc_C : IsParticleConserving (Circuit.matrix C) :=
    isParticleConserving_circuit C fun g hg ↦
      isParticleConserving_of_mem_uncontrolledExcitationGateSet (hC g hg)
  have hdet_eq : ∀ (D : Circuit 3) (hD : Circuit.IsOver uncontrolledExcitationGateSet D),
      Matrix.det (restrictSector (Circuit.matrix D)
          (isParticleConserving_circuit D fun g hg ↦
            isParticleConserving_of_mem_uncontrolledExcitationGateSet (hD g hg)) 1).1 =
        Matrix.det (restrictSector (Circuit.matrix D)
          (isParticleConserving_circuit D fun g hg ↦
            isParticleConserving_of_mem_uncontrolledExcitationGateSet (hD g hg)) 2).1 := by
    intro D hD
    induction D with
    | nil =>
      simp
    | cons g D ih =>
      have hg_mem : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ uncontrolledExcitationGateSet :=
        hD g (List.mem_cons_self ..)
      have hD' : Circuit.IsOver uncontrolledExcitationGateSet D :=
        fun g' hg' ↦ hD g' (List.mem_cons_of_mem _ hg')
      have hpc_D := isParticleConserving_circuit D fun g' hg' ↦
        isParticleConserving_of_mem_uncontrolledExcitationGateSet (hD' g' hg')
      have hpc_g := isParticleConserving_place g.wires
        (isParticleConserving_of_mem_uncontrolledExcitationGateSet hg_mem)
      have hmul1 : restrictSector (Circuit.matrix (g :: D))
          (isParticleConserving_circuit (g :: D) fun g' hg' ↦
            isParticleConserving_of_mem_uncontrolledExcitationGateSet (hD g' hg')) 1 =
          restrictSector (Circuit.matrix D) hpc_D 1 * restrictSector g.matrix hpc_g 1 := by
        simpa [Circuit.matrix_cons, PlacedGate.matrix] using restrictSector_mul hpc_D hpc_g 1
      have hmul2 : restrictSector (Circuit.matrix (g :: D))
          (isParticleConserving_circuit (g :: D) fun g' hg' ↦
            isParticleConserving_of_mem_uncontrolledExcitationGateSet (hD g' hg')) 2 =
          restrictSector (Circuit.matrix D) hpc_D 2 * restrictSector g.matrix hpc_g 2 := by
        simpa [Circuit.matrix_cons, PlacedGate.matrix] using restrictSector_mul hpc_D hpc_g 2
      rw [hmul1, hmul2, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.det_mul, Matrix.det_mul,
        ih hD']
      congr 1
      obtain ⟨ℓ, hℓ, U, hEq⟩ := hg_mem
      have hcard_le : g.arity ≤ 3 := by
        have := Fintype.card_le_of_injective g.wires g.wires.injective
        simpa using this
      have har : g.arity = 2 * ℓ := congrArg Sigma.fst hEq
      have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      obtain ⟨arity, gate, wires⟩ := g
      simp only [Sigma.mk.inj_iff] at hEq
      obtain ⟨rfl, hgate⟩ := hEq
      have hgate' : gate = singleExcitationGate U := by
        have hge := eq_of_heq hgate
        rw [hge]
        apply Subtype.ext; ext a b
        have h01 : ket01 = ket0l1l 1 := funext fun i ↦ by fin_cases i <;> decide
        have h10 : ket10 = ket1l0l 1 := funext fun i ↦ by fin_cases i <;> decide
        simp [excitationGate, singleExcitationGate, twoLevelUnitary_apply, h01, h10]
      subst hgate'
      exact det_restrictSector_place_singleExcitation_three wires U
  have hCdet := hdet_eq C hC
  have hF1 : Matrix.det (restrictSector (fredkinGate true)
      (isParticleConserving_fredkinGate true) 1).1 = 1 := by
    have h1 : restrictSector (fredkinGate true) (isParticleConserving_fredkinGate true) 1 = 1 := by
      apply Subtype.ext; ext u v
      rw [restrictSector_apply, OneMemClass.coe_one, Matrix.one_apply, fredkinGate,
        controlledSingleExcitationGate, multiControlledGate_apply, singleExcitationGate,
        twoLevelUnitary_apply]
      have hvu : (u = v) ↔ u.1 = v.1 := Subtype.ext_iff
      by_cases h0 : u.1 0 = v.1 0
      · have hctrl : (fun i : Fin 1 ↦ u.1 (Fin.castAdd 2 i)) =
            (fun i : Fin 1 ↦ v.1 (Fin.castAdd 2 i)) :=
          funext fun i ↦ by fin_cases i; exact h0
        rw [ite_eq_left hctrl]
        by_cases hv0 : v.1 0 = true
        · have hv0' : (fun i : Fin 1 ↦ v.1 (Fin.castAdd 2 i)) = fun _ ↦ true :=
            funext fun i ↦ by fin_cases i; exact hv0
          rw [ite_eq_left hv0']
          have hu0 : u.1 0 = true := h0.trans hv0
          have hu12 : u.1 1 = false ∧ u.1 2 = false := by
            have huw := u.2
            rw [hammingWeight_eq_card, Finset.card_filter, Fin.sum_univ_three] at huw
            cases h1 : u.1 1 <;> cases h2 : u.1 2 <;> simp [hu0, h1, h2] at huw ⊢
          have hv12 : v.1 1 = false ∧ v.1 2 = false := by
            have hvw := v.2
            rw [hammingWeight_eq_card, Finset.card_filter, Fin.sum_univ_three] at hvw
            cases h1 : v.1 1 <;> cases h2 : v.1 2 <;> simp [hv0, h1, h2] at hvw ⊢
          have hne01 : (fun j : Fin 2 ↦ u.1 (Fin.natAdd 1 j)) ≠ ket01 := fun h ↦ by
            have := congrFun h 1; simp [ket01, hu12.2] at this
          have hne10 : (fun j : Fin 2 ↦ u.1 (Fin.natAdd 1 j)) ≠ ket10 := fun h ↦ by
            have := congrFun h 0; simp [ket10, hu12.1] at this
          have huv_eq : u = v := by
            apply Subtype.ext; funext i
            fin_cases i
            · exact h0
            · exact hu12.1.trans hv12.1.symm
            · exact hu12.2.trans hv12.2.symm
          have htgt_eq : (fun j : Fin 2 ↦ u.1 (Fin.natAdd 1 j)) =
              (fun j : Fin 2 ↦ v.1 (Fin.natAdd 1 j)) := by rw [huv_eq]
          rw [ite_eq_right hne01, ite_eq_right hne10, ite_eq_left htgt_eq, ite_eq_left huv_eq]
        · have hv0' : (fun i : Fin 1 ↦ v.1 (Fin.castAdd 2 i)) ≠ fun _ ↦ true := fun h ↦
            hv0 (congrFun h 0)
          rw [ite_eq_right hv0']
          have htgt_iff : (fun j : Fin 2 ↦ u.1 (Fin.natAdd 1 j)) =
              (fun j : Fin 2 ↦ v.1 (Fin.natAdd 1 j)) ↔ u = v := by
            constructor
            · intro h; apply Subtype.ext; funext i
              fin_cases i
              · exact h0
              · exact congrFun h 0
              · exact congrFun h 1
            · intro h; rw [h]
          simp [htgt_iff]
      · have hctrl : (fun i : Fin 1 ↦ u.1 (Fin.castAdd 2 i)) ≠
            (fun i : Fin 1 ↦ v.1 (Fin.castAdd 2 i)) := fun h ↦ h0 (congrFun h 0)
        have huv : u ≠ v := fun h ↦ h0 (by rw [h])
        simp [hctrl, huv]
    rw [h1, OneMemClass.coe_one, Matrix.det_one]
  have hF2 : Matrix.det (restrictSector (fredkinGate true)
      (isParticleConserving_fredkinGate true) 2).1 = -1 := by
    let x101 : {z : Fin 3 → Bool // hammingWeight z = 2} :=
      ⟨fun i ↦ decide (i = 0 ∨ i = 2), by
        rw [hammingWeight_eq_card, Finset.card_filter, Fin.sum_univ_three]; decide⟩
    let x110 : {z : Fin 3 → Bool // hammingWeight z = 2} :=
      ⟨fun i ↦ decide (i = 0 ∨ i = 1), by
        rw [hammingWeight_eq_card, Finset.card_filter, Fin.sum_univ_three]; decide⟩
    have hne : x101 ≠ x110 := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) 1
      simp [x101, x110] at this
    have h2 : restrictSector (fredkinGate true) (isParticleConserving_fredkinGate true) 2 =
        twoLevelUnitary x101 x110 hne swapMat2 := by
      apply Subtype.ext; ext u v
      rw [restrictSector_apply, fredkinGate, controlledSingleExcitationGate,
        multiControlledGate_apply, singleExcitationGate, twoLevelUnitary_apply,
        twoLevelUnitary_apply]
      have hu_dec : u = x101 ∨ u = x110 ∨ u.1 = fun i ↦ decide (i = 1 ∨ i = 2) := by
        have huw := u.2
        rw [hammingWeight_eq_card, Finset.card_filter, Fin.sum_univ_three] at huw
        cases h0 : u.1 0 <;> cases h1 : u.1 1 <;> cases h2 : u.1 2 <;>
          simp [h0, h1, h2] at huw
        · right; right; funext i; fin_cases i <;> simp [h0, h1, h2]
        · left; apply Subtype.ext; funext i; fin_cases i <;> simp [x101, h0, h1, h2]
        · right; left; apply Subtype.ext; funext i; fin_cases i <;> simp [x110, h0, h1, h2]
      have hv_dec : v = x101 ∨ v = x110 ∨ v.1 = fun i ↦ decide (i = 1 ∨ i = 2) := by
        have hvw := v.2
        rw [hammingWeight_eq_card, Finset.card_filter, Fin.sum_univ_three] at hvw
        cases h0 : v.1 0 <;> cases h1 : v.1 1 <;> cases h2 : v.1 2 <;>
          simp [h0, h1, h2] at hvw
        · right; right; funext i; fin_cases i <;> simp [h0, h1, h2]
        · left; apply Subtype.ext; funext i; fin_cases i <;> simp [x101, h0, h1, h2]
        · right; left; apply Subtype.ext; funext i; fin_cases i <;> simp [x110, h0, h1, h2]
      have hx101_ctrl : (fun i : Fin 1 ↦ x101.1 (Fin.castAdd 2 i)) = fun _ ↦ true :=
        funext fun i ↦ by fin_cases i; rfl
      have hx110_ctrl : (fun i : Fin 1 ↦ x110.1 (Fin.castAdd 2 i)) = fun _ ↦ true :=
        funext fun i ↦ by fin_cases i; rfl
      have hx101_tgt : (fun j : Fin 2 ↦ x101.1 (Fin.natAdd 1 j)) = ket01 :=
        funext fun j ↦ by fin_cases j <;> rfl
      have hx110_tgt : (fun j : Fin 2 ↦ x110.1 (Fin.natAdd 1 j)) = ket10 :=
        funext fun j ↦ by fin_cases j <;> rfl
      rcases hu_dec with rfl | rfl | hu0 <;> rcases hv_dec with rfl | rfl | hv0
      · simp [hx101_ctrl, hx101_tgt, swapMat2_apply]
      · simp [hx101_ctrl, hx110_ctrl, hx101_tgt, hx110_tgt, ket01_ne_ket10.symm,
          hne.symm, swapMat2_apply]
      · have hvne1 : v ≠ x101 := fun h ↦ by
          have := congrFun (hv0.symm.trans (congrArg Subtype.val h)) 0; simp [x101] at this
        have hvne2 : v ≠ x110 := fun h ↦ by
          have := congrFun (hv0.symm.trans (congrArg Subtype.val h)) 0; simp [x110] at this
        have h0ne : (fun i : Fin 1 ↦ x101.1 (Fin.castAdd 2 i)) ≠
            (fun i : Fin 1 ↦ v.1 (Fin.castAdd 2 i)) := fun h ↦ by
          have := congrFun h 0; simp [x101, hv0] at this
        simp [h0ne, hvne1, hvne2]
      · simp [hx101_ctrl, hx110_ctrl, hx101_tgt, hx110_tgt, ket01_ne_ket10.symm,
          hne.symm, swapMat2_apply]
      · simp [hx110_ctrl, hx110_tgt, ket01_ne_ket10.symm, hne.symm, swapMat2_apply]
      · have hvne1 : v ≠ x101 := fun h ↦ by
          have := congrFun (hv0.symm.trans (congrArg Subtype.val h)) 0; simp [x101] at this
        have hvne2 : v ≠ x110 := fun h ↦ by
          have := congrFun (hv0.symm.trans (congrArg Subtype.val h)) 0; simp [x110] at this
        have h0ne : (fun i : Fin 1 ↦ x110.1 (Fin.castAdd 2 i)) ≠
            (fun i : Fin 1 ↦ v.1 (Fin.castAdd 2 i)) := fun h ↦ by
          have := congrFun h 0; simp [x110, hv0] at this
        simp [h0ne, hvne1, hvne2, hne.symm]
      · have hune1 : u ≠ x101 := fun h ↦ by
          have := congrFun (hu0.symm.trans (congrArg Subtype.val h)) 0; simp [x101] at this
        have hune2 : u ≠ x110 := fun h ↦ by
          have := congrFun (hu0.symm.trans (congrArg Subtype.val h)) 0; simp [x110] at this
        have h0ne : (fun i : Fin 1 ↦ u.1 (Fin.castAdd 2 i)) ≠
            (fun i : Fin 1 ↦ x101.1 (Fin.castAdd 2 i)) := fun h ↦ by
          have := congrFun h 0; simp [x101, hu0] at this
        simp [h0ne, hune1, hune2]
      · have hune1 : u ≠ x101 := fun h ↦ by
          have := congrFun (hu0.symm.trans (congrArg Subtype.val h)) 0; simp [x101] at this
        have hune2 : u ≠ x110 := fun h ↦ by
          have := congrFun (hu0.symm.trans (congrArg Subtype.val h)) 0; simp [x110] at this
        have h0ne : (fun i : Fin 1 ↦ u.1 (Fin.castAdd 2 i)) ≠
            (fun i : Fin 1 ↦ x110.1 (Fin.castAdd 2 i)) := fun h ↦ by
          have := congrFun h 0; simp [x110, hu0] at this
        simp [h0ne, hune1, hune2]
      · have huv : u = v := Subtype.ext (hu0.trans hv0.symm)
        subst huv
        have hune1 : u ≠ x101 := fun h ↦ by
          have := congrFun (hu0.symm.trans (congrArg Subtype.val h)) 0; simp [x101] at this
        have hune2 : u ≠ x110 := fun h ↦ by
          have := congrFun (hu0.symm.trans (congrArg Subtype.val h)) 0; simp [x110] at this
        have hnot1 : (fun i : Fin 1 ↦ u.1 (Fin.castAdd 2 i)) ≠ fun _ ↦ true := fun h ↦ by
          have := congrFun h 0; simp [hu0] at this
        simp [hnot1, hune1, hune2]
    rw [h2, det_twoLevelUnitary]
    have hdetX : Matrix.det (swapMat2 : Matrix Bool Bool ℂ) = -1 := by
      let e : Bool ≃ Fin 2 :=
        { toFun := fun b ↦ if b then 1 else 0
          invFun := fun i ↦ decide (i = 1)
          left_inv := fun b ↦ by cases b <;> decide
          right_inv := fun i ↦ by fin_cases i <;> decide }
      rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_two]
      simp [e, swapMat2_apply]
    exact hdetX
  have h1eq : restrictSector (Circuit.matrix C) hpc_C 1 =
      restrictSector (fredkinGate true) (isParticleConserving_fredkinGate true) 1 := by
    apply Subtype.ext; ext u v; simp [restrictSector_apply, hmat]
  have h2eq : restrictSector (Circuit.matrix C) hpc_C 2 =
      restrictSector (fredkinGate true) (isParticleConserving_fredkinGate true) 2 := by
    apply Subtype.ext; ext u v; simp [restrictSector_apply, hmat]
  rw [h1eq, h2eq, hF1, hF2] at hCdet
  norm_num at hCdet

end Papers.arxiv_2106_13839
