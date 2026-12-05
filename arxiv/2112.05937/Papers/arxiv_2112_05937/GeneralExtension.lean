module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbin Wang, Zhimin Wang, Runhong He,
   Guolong Cui, Shangshang Shi, Ruimin Shang, Jiayun Li, Yanan Li, Wendong Li, Zhiqiang Wei,
   Yongjian Gu, "Black-Box Quantum State Preparation with Inverse Coefficients",
   arXiv:2112.05937, https://arxiv.org/abs/2112.05937, DOI:
   https://doi.org/10.1088/1367-2630/ac93a8. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2112_05937.InverseCircuit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section III: General Non-Linear Black-Box Quantum State Preparation

Formalization of Section III (Eqs. (8)–(10), Fig. 2, parallel evaluation of forward map `U_g`
and backward map `U_{h⁻¹}`, monotone composite factorization `f(x) = h(g(x))`, and the worked
example `f(α_i) = 1 / √(1 + α_i)` via `g(α_i) = 1 + α_i`, `h⁻¹(j) = j²`, and inequality test
`g(α_i) · h⁻¹(j) < 1`) of Wang et al., *Black-Box Quantum State Preparation with Inverse
Coefficients* (`arXiv:2112.05937`).

## Main definitions

* `generalTargetState`: ideal non-linear target state `‖f(α)‖₂⁻¹ ∑_i f(α_i) |i⟩` (Eq. (8)).
* `GenReg`: six-register basis `(I, B, G, A, H, flag)` for Fig. 2.
* `forwardUnitary`, `backwardUnitary`, `generalCompUnitary`: explicit unitaries `U_g`, `U_{h⁻¹}`,
  and comparison unitary on `GenReg`.
* `genPsiU`, `genPsiComp`, `genPsiUndo`: step-by-step state evolution Eqs. (9)–(10) and
  post-uncomputation state.
* `genPostMeasureIB`, `genFinalStateIB`: post-measurement state on `I ⊗ B` and post-`U_o⁻¹` state.

## Main results

* `forwardUnitary_comm_backwardUnitary`: `U_g` and `U_{h⁻¹}` act on disjoint registers and
  commute, enabling parallel evaluation.
* `genPsiU_eq`, `genPsiComp_eq`, `genPsiUndo_good_amplitude`, `genPsiUndo_orthogonal_decomp`:
  exact unitary state evolution through Eqs. (9)–(10) and uncomputation.
* `genFinalStateIB_eq`, `genFinalStateIB_exact_recovery`: recovery of Eq. (8) with `2⁻ᵐ`
  amplitude truncation precision (exact when `2^m f(α_i) ∈ ℕ`) and `l₂` error bound.
* `strictMono_factorization_iff`: monotone composite condition `y = h(g(x))` yields the exact
  inequality test `h⁻¹(y) < g(x) ↔ y < f(x)`.
* `invSqrtOneAdd_ineq_iff`, `invSqrtOneAdd_circuit_correct`: complete formalization of the
  Section III worked example `f(α_i) = 1 / √(1 + α_i)`.
-/

public section

namespace Papers.arxiv_2112_05937

open Cslib.Quantum Finset

/-! ### Ideal Target State for General Non-Linear Coefficients (Eq. (8)) -/

/-- The `l₂` norm `‖f(α)‖₂ = √(∑_i f(α_i)²)` appearing in Eq. (8). -/
noncomputable def generalL2Norm {d : ℕ} (f : ℕ → ℝ) (α : Fin d → ℕ) : ℝ :=
  Real.sqrt (∑ i : Fin d, f (α i) ^ 2)

theorem generalL2Norm_pos {d : ℕ} {f : ℕ → ℝ} {α : Fin d → ℕ}
    (hne : ∃ i : Fin d, f (α i) ≠ 0) : 0 < generalL2Norm f α := by
  obtain ⟨i0, hi0⟩ := hne
  apply Real.sqrt_pos.mpr
  have hsq : 0 < f (α i0) ^ 2 := sq_pos_of_ne_zero hi0
  exact lt_of_lt_of_le hsq
    (Finset.single_le_sum (f := fun i : Fin d => f (α i) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i0))

/-- Ideal target state Eq. (8): `‖f(α)‖₂⁻¹ ∑_{i=0}^{d-1} f(α_i) |i⟩`. -/
noncomputable def generalTargetState {d : ℕ} (f : ℕ → ℝ) (α : Fin d → ℕ) :
    EuclideanSpace ℂ (Fin d) :=
  (((generalL2Norm f α)⁻¹ : ℝ) : ℂ) • ∑ i : Fin d, (f (α i) : ℂ) • ket i

theorem generalTargetState_apply {d : ℕ} (f : ℕ → ℝ) (α : Fin d → ℕ) (i : Fin d) :
    (generalTargetState f α).ofLp i = ((((generalL2Norm f α)⁻¹ * f (α i)) : ℝ) : ℂ) := by
  simp only [generalTargetState, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, Complex.ofReal_mul]

theorem norm_generalTargetState {d : ℕ} {f : ℕ → ℝ} {α : Fin d → ℕ}
    (hne : ∃ i : Fin d, f (α i) ≠ 0) : ‖generalTargetState f α‖ = 1 := by
  have hpos := generalL2Norm_pos hne
  have hsq : ‖generalTargetState f α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d,
        ‖(generalTargetState f α).ofLp i‖ ^ 2 = (generalL2Norm f α)⁻¹ ^ 2 * f (α i) ^ 2 := by
      intro i
      rw [generalTargetState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    simp_rw [hterm, ← mul_sum]
    have hnsq : generalL2Norm f α ^ 2 = ∑ i : Fin d, f (α i) ^ 2 :=
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    rw [← hnsq, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hpos))
  nlinarith [norm_nonneg (generalTargetState f α)]

/-! ### Fig. 2 Register Space and Parallel Unitaries `U_g`, `U_{h⁻¹}`, `Comp` -/

/-- Six-register computational basis for Fig. 2:
`(I, B, G, A, H, flag) ∈ Fin d × Fin (2^n) × Fin M₁ × Fin (2^m) × Fin M₂ × Bool`. -/
abbrev GenReg (d n m M₁ M₂ : ℕ) : Type :=
  Fin d × Fin (2 ^ n) × Fin M₁ × Fin (2 ^ m) × Fin M₂ × Bool

/-- Forward evaluation unitary `U_g` on `(B, G)` mapping `|b, y⟩ ↦ |b, y + g b⟩`. -/
noncomputable def forwardUnitary {d n m M₁ M₂ : ℕ} [NeZero M₁] (g : Fin (2 ^ n) → Fin M₁) :
    EuclideanSpace ℂ (GenReg d n m M₁ M₂) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (GenReg d n m M₁ M₂) :=
  permUnitary
    { toFun := fun ⟨i, b, y, j, z, f⟩ => (i, b, y + g b, j, z, f)
      invFun := fun ⟨i, b, y, j, z, f⟩ => (i, b, y - g b, j, z, f)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => by simp
      right_inv := fun ⟨_, _, _, _, _, _⟩ => by simp }

/-- Backward evaluation unitary `U_{h⁻¹}` on `(A, H)` mapping `|j, z⟩ ↦ |j, z + hInv j⟩`. -/
noncomputable def backwardUnitary {d n m M₁ M₂ : ℕ} [NeZero M₂] (hInv : Fin (2 ^ m) → Fin M₂) :
    EuclideanSpace ℂ (GenReg d n m M₁ M₂) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (GenReg d n m M₁ M₂) :=
  permUnitary
    { toFun := fun ⟨i, b, y, j, z, f⟩ => (i, b, y, j, z + hInv j, f)
      invFun := fun ⟨i, b, y, j, z, f⟩ => (i, b, y, j, z - hInv j, f)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => by simp
      right_inv := fun ⟨_, _, _, _, _, _⟩ => by simp }

/-- Parallelizability (Section III, Fig. 2): `U_g` and `U_{h⁻¹}` act on disjoint registers and
therefore commute. -/
theorem forwardUnitary_comm_backwardUnitary {d n m M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂)
    (ψ : EuclideanSpace ℂ (GenReg d n m M₁ M₂)) :
    forwardUnitary g (backwardUnitary hInv ψ) = backwardUnitary hInv (forwardUnitary g ψ) := by
  ext ⟨i, b, y, j, z, f⟩
  simp [forwardUnitary, backwardUnitary, permUnitary_apply]

/-- General comparison unitary `Comp_R` marking the flag qubit to `|0⟩` (`false`) if `R y z`
holds and `|1⟩` (`true`) if `¬R y z` (starting from `|0⟩_flag`). Taking `R y z := z.val < y.val`
implements Eq. (10) `h⁻¹(j) < g(α_i)`, and `R y z := y.val * z.val < 2^(2m)` implements the
Section III multiplicative comparison `g(α_i) · h⁻¹(j) < 1`. -/
noncomputable def generalCompUnitary {d n m M₁ M₂ : ℕ}
    (R : Fin M₁ → Fin M₂ → Prop) [∀ y z, Decidable (R y z)] :
    EuclideanSpace ℂ (GenReg d n m M₁ M₂) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (GenReg d n m M₁ M₂) :=
  permUnitary
    { toFun := fun ⟨i, b, y, j, z, f⟩ => (i, b, y, j, z, xor f (decide (¬R y z)))
      invFun := fun ⟨i, b, y, j, z, f⟩ => (i, b, y, j, z, xor f (decide (¬R y z)))
      left_inv := fun ⟨_, _, y, _, z, f⟩ => by
        dsimp only
        cases f <;> cases decide (¬R y z) <;> rfl
      right_inv := fun ⟨_, _, y, _, z, f⟩ => by
        dsimp only
        cases f <;> cases decide (¬R y z) <;> rfl }

/-- Coordinate equivalence isolating Reg. A (`Fin (2^m)`) inside `GenReg`. -/
def focusGenA (d n m M₁ M₂ : ℕ) :
    GenReg d n m M₁ M₂ ≃ (Fin d × Fin (2 ^ n) × Fin M₁ × Fin M₂ × Bool) × Fin (2 ^ m) where
  toFun := fun ⟨i, b, y, j, z, f⟩ => ((i, b, y, z, f), j)
  invFun := fun ⟨⟨i, b, y, z, f⟩, j⟩ => (i, b, y, j, z, f)
  left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _, _⟩, _⟩ => rfl

/-- Parallel Hadamard unitary `H^{\otimes m}` acting on Reg. A inside `GenReg`. -/
noncomputable def hadamardGenA (d n m M₁ M₂ : ℕ) :
    EuclideanSpace ℂ (GenReg d n m M₁ M₂) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (GenReg d n m M₁ M₂) :=
  (equivUnitary (focusGenA d n m M₁ M₂)).trans
    ((tensorRight (hadamardUnitary m)).trans (equivUnitary (focusGenA d n m M₁ M₂)).symm)

theorem hadamardGenA_ket_zero {d n m M₁ M₂ : ℕ}
    (i : Fin d) (b : Fin (2 ^ n)) (y : Fin M₁) (z : Fin M₂) (f : Bool) :
    hadamardGenA d n m M₁ M₂ (ket (i, b, y, (0 : Fin (2 ^ m)), z, f)) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin (2 ^ m), ket (i, b, y, j, z, f) := by
  rw [hadamardGenA, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    equivUnitary_ket]
  have hk : ket (focusGenA d n m M₁ M₂ (i, b, y, (0 : Fin (2 ^ m)), z, f)) =
      prodState (ket (i, b, y, z, f)) (ket (0 : Fin (2 ^ m))) := by
    rw [prodState_ket]
    rfl
  rw [hk, tensorRight_prodState, hadamardUnitary_ket_zero]
  have hprod : prodState (ket (i, b, y, z, f))
      ((((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • ∑ j : Fin (2 ^ m), ket j) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin (2 ^ m), ket ((i, b, y, z, f), j) := by
    ext ⟨r, j⟩
    simp only [prodState_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, ket_apply,
      smul_eq_mul]
    by_cases hr : r = (i, b, y, z, f)
    · subst hr
      simp
    · simp [hr]
  rw [hprod, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [equivUnitary_symm, equivUnitary_ket]
  rfl

theorem hadamardGenA_apply_zero {d n m M₁ M₂ : ℕ}
    (ψ : EuclideanSpace ℂ (GenReg d n m M₁ M₂))
    (i : Fin d) (b : Fin (2 ^ n)) (y : Fin M₁) (z : Fin M₂) (f : Bool) :
    (hadamardGenA d n m M₁ M₂ ψ).ofLp (i, b, y, (0 : Fin (2 ^ m)), z, f) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin (2 ^ m), ψ.ofLp (i, b, y, j, z, f) := by
  rw [hadamardGenA, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    equivUnitary_symm, equivUnitary_apply, Equiv.symm_symm]
  change (tensorRight (hadamardUnitary m) (equivUnitary (focusGenA d n m M₁ M₂) ψ)).ofLp
    ((i, b, y, z, f), (0 : Fin (2 ^ m))) = _
  rw [tensorRight_apply, hadamardUnitary_apply_zero]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [condState_apply, equivUnitary_apply]
  rfl

/-- Coordinate equivalence isolating `(I, B)` inside `GenReg`. -/
def focusGenIB (d n m M₁ M₂ : ℕ) :
    GenReg d n m M₁ M₂ ≃ (Fin d × Fin (2 ^ n)) × (Fin M₁ × Fin (2 ^ m) × Fin M₂ × Bool) where
  toFun := fun ⟨i, b, y, j, z, f⟩ => ((i, b), (y, j, z, f))
  invFun := fun ⟨⟨i, b⟩, ⟨y, j, z, f⟩⟩ => (i, b, y, j, z, f)
  left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ => rfl

/-- Oracle `U_o` lifted to `GenReg`. -/
noncomputable def oracleGenIB {d n : ℕ} (m M₁ M₂ : ℕ)
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) :
    EuclideanSpace ℂ (GenReg d n m M₁ M₂) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (GenReg d n m M₁ M₂) :=
  (equivUnitary (focusGenIB d n m M₁ M₂)).trans
    ((tensorLeft (oracleUnitary α hα)).trans (equivUnitary (focusGenIB d n m M₁ M₂)).symm)

theorem oracleGenIB_ket_zero {d n : ℕ} (m M₁ M₂ : ℕ)
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (i : Fin d) (y : Fin M₁) (j : Fin (2 ^ m)) (z : Fin M₂) (f : Bool) :
    oracleGenIB m M₁ M₂ α hα (ket (i, (0 : Fin (2 ^ n)), y, j, z, f)) =
      ket (i, ⟨α i, hα i⟩, y, j, z, f) := by
  rw [oracleGenIB, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    equivUnitary_ket]
  have hk : ket (focusGenIB d n m M₁ M₂ (i, (0 : Fin (2 ^ n)), y, j, z, f)) =
      prodState (ket (i, (0 : Fin (2 ^ n)))) (ket (y, j, z, f)) := by
    rw [prodState_ket]
    rfl
  rw [hk, tensorLeft_prodState, oracleUnitary_ket_zero, prodState_ket,
    equivUnitary_symm, equivUnitary_ket]
  rfl

/-! ### Step-by-Step State Evolution for Fig. 2 (Eqs. (9)–(10)) -/

/-- Starting state `|ψ_0⟩ = (d^{-1/2} ∑_i |i⟩) |0⟩_B |0⟩_G |0⟩_A |0⟩_H |0⟩_flag`. -/
noncomputable def genPsiStart (d n m M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] :
    EuclideanSpace ℂ (GenReg d n m M₁ M₂) :=
  (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) •
    ∑ i : Fin d, ket (i, (0 : Fin (2 ^ n)), (0 : Fin M₁), (0 : Fin (2 ^ m)), (0 : Fin M₂), false)

/-- State `|ψ_U⟩` (Eq. (9)) after `U_o`, `H^{\otimes m}` on Reg. A, `U_g`, and `U_{h⁻¹}`. -/
noncomputable def genPsiU {d n M₁ M₂ : ℕ} (m : ℕ) [NeZero M₁] [NeZero M₂]
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂) :
    EuclideanSpace ℂ (GenReg d n m M₁ M₂) :=
  backwardUnitary hInv
    (forwardUnitary g (hadamardGenA d n m M₁ M₂ (oracleGenIB m M₁ M₂ α hα
      (genPsiStart d n m M₁ M₂))))

/-- Eq. (9): closed-form expansion of `|ψ_U⟩`. -/
theorem genPsiU_eq {d n M₁ M₂ : ℕ} (m : ℕ) [NeZero M₁] [NeZero M₂]
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂) :
    genPsiU m α hα g hInv =
      ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) •
        ∑ i : Fin d, ∑ j : Fin (2 ^ m),
          ket (i, ⟨α i, hα i⟩, g ⟨α i, hα i⟩, j, hInv j, false) := by
  rw [genPsiU, genPsiStart, map_smul, map_smul, map_smul, map_smul,
    map_sum, map_sum, map_sum, map_sum]
  have hterm : ∀ i : Fin d,
      backwardUnitary hInv (forwardUnitary g (hadamardGenA d n m M₁ M₂
        (oracleGenIB m M₁ M₂ α hα
          (ket (i, (0 : Fin (2 ^ n)), (0 : Fin M₁), (0 : Fin (2 ^ m)), (0 : Fin M₂), false))))) =
      (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ j : Fin (2 ^ m), ket (i, ⟨α i, hα i⟩, g ⟨α i, hα i⟩, j, hInv j, false) := by
    intro i
    rw [oracleGenIB_ket_zero, hadamardGenA_ket_zero, map_smul, map_smul, map_sum, map_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [forwardUnitary, permUnitary_ket, backwardUnitary, permUnitary_ket]
    simp
  simp_rw [hterm, ← smul_sum, smul_smul]

/-- State `|ψ_comp⟩` (Eq. (10)) after applying the comparator `generalCompUnitary R`. -/
noncomputable def genPsiComp {d n M₁ M₂ : ℕ} (m : ℕ) [NeZero M₁] [NeZero M₂]
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂)
    (R : Fin M₁ → Fin M₂ → Prop) [∀ y z, Decidable (R y z)] :
    EuclideanSpace ℂ (GenReg d n m M₁ M₂) :=
  generalCompUnitary R (genPsiU m α hα g hInv)

/-- Eq. (10): closed-form expansion of `|ψ_comp⟩` separating `R (g(α_i)) (h⁻¹(j))` (`|0⟩_flag`)
from `¬R (g(α_i)) (h⁻¹(j))` (`|1⟩_flag`). -/
theorem genPsiComp_eq {d n M₁ M₂ : ℕ} (m : ℕ) [NeZero M₁] [NeZero M₂]
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂)
    (R : Fin M₁ → Fin M₂ → Prop) [∀ y z, Decidable (R y z)] :
    genPsiComp m α hα g hInv R =
      ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) •
        ∑ i : Fin d,
          ((∑ j ∈ univ.filter (fun j : Fin (2 ^ m) => R (g ⟨α i, hα i⟩) (hInv j)),
              ket (i, ⟨α i, hα i⟩, g ⟨α i, hα i⟩, j, hInv j, false)) +
           (∑ j ∈ univ.filter (fun j : Fin (2 ^ m) => ¬R (g ⟨α i, hα i⟩) (hInv j)),
              ket (i, ⟨α i, hα i⟩, g ⟨α i, hα i⟩, j, hInv j, true))) := by
  rw [genPsiComp, genPsiU_eq, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum, ← sum_filter_add_sum_filter_not univ
    (fun j : Fin (2 ^ m) => R (g ⟨α i, hα i⟩) (hInv j))]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hR : R (g ⟨α i, hα i⟩) (hInv j) := (mem_filter.mp hj).2
    rw [generalCompUnitary, permUnitary_ket]
    simp [hR]
  · refine sum_congr rfl fun j hj => ?_
    have hR : ¬R (g ⟨α i, hα i⟩) (hInv j) := (mem_filter.mp hj).2
    rw [generalCompUnitary, permUnitary_ket]
    simp [hR]

/-- Final circuit state `|ψ_undo⟩` after uncomputing `U_{h⁻¹}†`, `U_g†`, and applying
`H^{\otimes m}` on Reg. A (Section III, p. 4). -/
noncomputable def genPsiUndo {d n M₁ M₂ : ℕ} (m : ℕ) [NeZero M₁] [NeZero M₂]
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂)
    (R : Fin M₁ → Fin M₂ → Prop) [∀ y z, Decidable (R y z)] :
    EuclideanSpace ℂ (GenReg d n m M₁ M₂) :=
  hadamardGenA d n m M₁ M₂
    ((forwardUnitary g).symm ((backwardUnitary hInv).symm (genPsiComp m α hα g hInv R)))

/-- Number of `m`-bit grid points `j` accepted by relation `R (g(α_i)) (h⁻¹(j))`. -/
def acceptedCount {n m M₁ M₂ : ℕ}
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂)
    (R : Fin M₁ → Fin M₂ → Prop) [∀ y z, Decidable (R y z)] (a : Fin (2 ^ n)) : ℕ :=
  (univ.filter (fun j : Fin (2 ^ m) => R (g a) (hInv j))).card

private theorem genPsiBeforeH_eq {d n M₁ M₂ : ℕ} (m : ℕ) [NeZero M₁] [NeZero M₂]
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂)
    (R : Fin M₁ → Fin M₂ → Prop) [∀ y z, Decidable (R y z)] :
    (forwardUnitary g).symm ((backwardUnitary hInv).symm (genPsiComp m α hα g hInv R)) =
      ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) •
        ∑ i : Fin d,
          ((∑ j ∈ univ.filter (fun j : Fin (2 ^ m) => R (g ⟨α i, hα i⟩) (hInv j)),
              ket (i, ⟨α i, hα i⟩, (0 : Fin M₁), j, (0 : Fin M₂), false)) +
           (∑ j ∈ univ.filter (fun j : Fin (2 ^ m) => ¬R (g ⟨α i, hα i⟩) (hInv j)),
              ket (i, ⟨α i, hα i⟩, (0 : Fin M₁), j, (0 : Fin M₂), true))) := by
  rw [genPsiComp_eq, map_smul, map_smul, map_sum, map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [backwardUnitary, permUnitary_symm, permUnitary_ket,
      forwardUnitary, permUnitary_symm, permUnitary_ket]
    simp
  · refine sum_congr rfl fun j _ => ?_
    rw [backwardUnitary, permUnitary_symm, permUnitary_ket,
      forwardUnitary, permUnitary_symm, permUnitary_ket]
    simp

/-- Exact amplitude of `|i, b, 0_G, 0_A, 0_H, 0_flag⟩` in `genPsiUndo`. -/
theorem genPsiUndo_good_amplitude {d n M₁ M₂ : ℕ} (m : ℕ) [NeZero M₁] [NeZero M₂]
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂)
    (R : Fin M₁ → Fin M₂ → Prop) [∀ y z, Decidable (R y z)]
    (i : Fin d) (b : Fin (2 ^ n)) :
    (genPsiUndo m α hα g hInv R).ofLp
      (i, b, (0 : Fin M₁), (0 : Fin (2 ^ m)), (0 : Fin M₂), false) =
      if b = ⟨α i, hα i⟩ then
        ((((Real.sqrt (d : ℝ))⁻¹ *
          ((acceptedCount g hInv R ⟨α i, hα i⟩ : ℝ) / (2 ^ m : ℝ))) : ℝ) : ℂ)
      else 0 := by
  rw [genPsiUndo, hadamardGenA_apply_zero, genPsiBeforeH_eq]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, smul_eq_mul]
  have hinner : ∀ j : Fin (2 ^ m),
      ∑ i' : Fin d,
        ((∑ j' ∈ univ.filter (fun j' : Fin (2 ^ m) => R (g ⟨α i', hα i'⟩) (hInv j')),
            (ket (i', ⟨α i', hα i'⟩, (0 : Fin M₁), j', (0 : Fin M₂), false)).ofLp
              (i, b, 0, j, 0, false)) +
         (∑ j' ∈ univ.filter (fun j' : Fin (2 ^ m) => ¬R (g ⟨α i', hα i'⟩) (hInv j')),
            (ket (i', ⟨α i', hα i'⟩, (0 : Fin M₁), j', (0 : Fin M₂), true)).ofLp
              (i, b, 0, j, 0, false))) =
      if b = ⟨α i, hα i⟩ ∧ R (g ⟨α i, hα i⟩) (hInv j) then 1 else 0 := by
    intro j
    rw [sum_eq_single i]
    · have htrue0 :
          ∑ j' ∈ univ.filter (fun j' : Fin (2 ^ m) => ¬R (g ⟨α i, hα i⟩) (hInv j')),
            (ket (i, ⟨α i, hα i⟩, (0 : Fin M₁), j', (0 : Fin M₂), true)).ofLp
              (i, b, 0, j, 0, false) = 0 := by
        refine sum_eq_zero fun j' _ => ?_
        rw [ket_apply, ite_eq_right]
        intro h
        exact Bool.false_ne_true (congrArg (fun q : GenReg d n m M₁ M₂ => q.2.2.2.2.2) h)
      rw [htrue0, add_zero]
      by_cases hb : b = ⟨α i, hα i⟩
      · subst hb
        by_cases hR : R (g ⟨α i, hα i⟩) (hInv j)
        · rw [ite_eq_left ⟨rfl, hR⟩, sum_eq_single j]
          · simp [ket_apply]
          · intro j' _ hjj'
            rw [ket_apply, ite_eq_right]
            intro h
            exact hjj' (congrArg (fun q : GenReg d n m M₁ M₂ => q.2.2.2.1) h).symm
          · intro hnot
            exact absurd (mem_filter.mpr ⟨mem_univ j, hR⟩) hnot
        · rw [ite_eq_right (fun h => hR h.2)]
          refine sum_eq_zero fun j' hj' => ?_
          rw [ket_apply, ite_eq_right]
          intro h
          have heq : j = j' := congrArg (fun q : GenReg d n m M₁ M₂ => q.2.2.2.1) h
          subst heq
          exact hR (mem_filter.mp hj').2
      · rw [ite_eq_right (fun h => hb h.1)]
        refine sum_eq_zero fun j' _ => ?_
        rw [ket_apply, ite_eq_right]
        intro h
        exact hb (congrArg (fun q : GenReg d n m M₁ M₂ => q.2.1) h)
    · intro i' _ hi'
      have h1 : ∀ j', (ket (i', ⟨α i', hα i'⟩, (0 : Fin M₁), j', (0 : Fin M₂), false)).ofLp
          (i, b, 0, j, 0, false) = 0 := fun j' => by
        rw [ket_apply, ite_eq_right]
        intro h
        exact hi' (congrArg Prod.fst h).symm
      have h2 : ∀ j', (ket (i', ⟨α i', hα i'⟩, (0 : Fin M₁), j', (0 : Fin M₂), true)).ofLp
          (i, b, 0, j, 0, false) = 0 := fun j' => by
        rw [ket_apply, ite_eq_right]
        intro h
        exact hi' (congrArg Prod.fst h).symm
      rw [sum_eq_zero (fun j' _ => h1 j'), sum_eq_zero (fun j' _ => h2 j'), add_zero]
    · intro hi
      exact absurd (mem_univ i) hi
  simp_rw [hinner, ← mul_sum]
  by_cases hb : b = ⟨α i, hα i⟩
  · subst hb
    rw [ite_eq_left rfl]
    have hsum : (∑ j : Fin (2 ^ m),
        (if (⟨α i, hα i⟩ : Fin (2 ^ n)) = ⟨α i, hα i⟩ ∧ R (g ⟨α i, hα i⟩) (hInv j)
          then (1 : ℂ) else 0)) =
        (acceptedCount g hInv R ⟨α i, hα i⟩ : ℂ) := by
      simp only [true_and, sum_boole, acceptedCount]
    rw [hsum]
    have hsq : (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = (((2 ^ m : ℝ)⁻¹ : ℝ) : ℂ) := by
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat]
    have hmul : (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          (acceptedCount g hInv R ⟨α i, hα i⟩ : ℂ)) =
        (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt ((2 ^ m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            (acceptedCount g hInv R ⟨α i, hα i⟩ : ℂ)) := by ring
    rw [hmul, hsq]
    push_cast
    ring
  · rw [ite_eq_right hb]
    have hzero : ∑ j : Fin (2 ^ m),
        (if b = ⟨α i, hα i⟩ ∧ R (g ⟨α i, hα i⟩) (hInv j) then (1 : ℂ) else 0) = 0 :=
      sum_eq_zero fun j _ => ite_eq_right fun h => hb h.1
    rw [hzero, mul_zero, mul_zero]

/-! ### Monotone Composite Factorization `f(x) = h(g(x))` and Recovery of Eq. (8) -/

/-- Monotone composite equivalence: when `f(x) = h(g(x))` with `h` strictly increasing on an
interval containing `g(x)` and `hInv(y)` is a right/left inverse of `h` at grid point `y`,
testing `hInv(y) < g(x)` is equivalent to testing `y < f(x)`. -/
theorem strictMono_factorization_iff {S : Set ℝ} {h : ℝ → ℝ} (hh : StrictMonoOn h S)
    {gVal hInvVal y : ℝ} (hg : gVal ∈ S) (hhInv : hInvVal ∈ S) (hinv : h hInvVal = y) :
    hInvVal < gVal ↔ y < h gVal := by
  rw [← hinv]
  exact (hh.lt_iff_lt hhInv hg).symm

/-- Regroup `GenReg` as `(G, A, H, flag) × (I, B)` for projective ancilla measurement. -/
def genMeasureSplitEquiv (d n m M₁ M₂ : ℕ) :
    GenReg d n m M₁ M₂ ≃ (Fin M₁ × Fin (2 ^ m) × Fin M₂ × Bool) × (Fin d × Fin (2 ^ n)) where
  toFun := fun ⟨i, b, y, j, z, f⟩ => ((y, j, z, f), (i, b))
  invFun := fun ⟨⟨y, j, z, f⟩, ⟨i, b⟩⟩ => (i, b, y, j, z, f)
  left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _⟩⟩ => rfl

/-- Post-measurement state on `I ⊗ B` conditioned on measuring `(0_G, 0_A, 0_H, 0_flag)`. -/
noncomputable def genPostMeasureIB {d n M₁ M₂ : ℕ} (m : ℕ) [NeZero M₁] [NeZero M₂]
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂)
    (R : Fin M₁ → Fin M₂ → Prop) [∀ y z, Decidable (R y z)] :
    EuclideanSpace ℂ (Fin d × Fin (2 ^ n)) :=
  postMeasure ((0 : Fin M₁), (0 : Fin (2 ^ m)), (0 : Fin M₂), false)
    (equivUnitary (genMeasureSplitEquiv d n m M₁ M₂) (genPsiUndo m α hα g hInv R))

/-- Final state on `I ⊗ B` after applying `U_o⁻¹` to `genPostMeasureIB`. -/
noncomputable def genFinalStateIB {d n M₁ M₂ : ℕ} (m : ℕ) [NeZero M₁] [NeZero M₂]
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂)
    (R : Fin M₁ → Fin M₂ → Prop) [∀ y z, Decidable (R y z)] :
    EuclideanSpace ℂ (Fin d × Fin (2 ^ n)) :=
  (oracleUnitary α hα).symm (genPostMeasureIB m α hα g hInv R)

/-- Discretized `l₂` norm `√(∑_i (⌈2^m f(α_i)⌉ / 2^m)²)`. -/
noncomputable def genDiscretizedL2Norm {d : ℕ} (m : ℕ) (f : ℕ → ℝ) (α : Fin d → ℕ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ((Nat.ceil ((2 ^ m : ℝ) * f (α i)) : ℝ) / (2 ^ m : ℝ)) ^ 2)

/-- Discretized state prepared in Reg. I by the Section III circuit. -/
noncomputable def genDiscretizedState {d : ℕ} (m : ℕ) (f : ℕ → ℝ) (α : Fin d → ℕ) :
    EuclideanSpace ℂ (Fin d) :=
  (((genDiscretizedL2Norm m f α)⁻¹ : ℝ) : ℂ) •
    ∑ i : Fin d, (((Nat.ceil ((2 ^ m : ℝ) * f (α i)) : ℝ) / (2 ^ m : ℝ)) : ℂ) • ket i

/-- Main Section III theorem: whenever the comparison predicate `R (g(α_i)) (h⁻¹(j))` matches
`j / 2^m < f(α_i)` for `f(α_i) ∈ [0, 1]` (with at least one `f(α_i) > 0`), the Fig. 2 circuit
produces transduced amplitudes `⌈2^m f(α_i)⌉ / 2^m` within `< 2⁻ᵐ` of `f(α_i)`, and after
post-selection and `U_o⁻¹` yields `genDiscretizedState m f α ⊗ |0⟩_B`. -/
theorem genFinalStateIB_eq {d n M₁ M₂ : ℕ} (m : ℕ) (hd : 0 < d) [NeZero M₁] [NeZero M₂]
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂)
    (R : Fin M₁ → Fin M₂ → Prop) [∀ y z, Decidable (R y z)]
    (f : ℕ → ℝ) (hf0 : ∀ i, 0 ≤ f (α i)) (hf1 : ∀ i, f (α i) ≤ 1)
    (hfpos : ∃ i, 0 < f (α i))
    (hmatch : ∀ i (j : Fin (2 ^ m)),
      R (g ⟨α i, hα i⟩) (hInv j) ↔ (j : ℝ) / (2 ^ m : ℝ) < f (α i)) :
    (∀ i, f (α i) ≤ (acceptedCount g hInv R ⟨α i, hα i⟩ : ℝ) / (2 ^ m : ℝ) ∧
      (acceptedCount g hInv R ⟨α i, hα i⟩ : ℝ) / (2 ^ m : ℝ) < f (α i) + (2 ^ m : ℝ)⁻¹) ∧
    genFinalStateIB m α hα g hInv R =
      prodState (genDiscretizedState m f α) (ket (0 : Fin (2 ^ n))) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcount : ∀ i : Fin d,
      acceptedCount g hInv R ⟨α i, hα i⟩ = Nat.ceil ((2 ^ m : ℝ) * f (α i)) := by
    intro i
    rw [acceptedCount]
    have hfilt : univ.filter (fun j : Fin (2 ^ m) => R (g ⟨α i, hα i⟩) (hInv j)) =
        univ.filter (fun j : Fin (2 ^ m) => (j : ℝ) / (2 ^ m : ℝ) < f (α i)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      exact hmatch i j
    rw [hfilt, card_filter_lt_mul_two_pow m (hf1 i)]
  constructor
  · intro i
    rw [hcount i]
    exact ceil_div_two_pow_bounds m (hf0 i)
  · have hL2_pos : 0 < genDiscretizedL2Norm m f α := by
      obtain ⟨i0, hi0⟩ := hfpos
      apply Real.sqrt_pos.mpr
      have hK : 0 < Nat.ceil ((2 ^ m : ℝ) * f (α i0)) :=
        Nat.ceil_pos.mpr (mul_pos (by positivity) hi0)
      have hterm : 0 < ((Nat.ceil ((2 ^ m : ℝ) * f (α i0)) : ℝ) / (2 ^ m : ℝ)) ^ 2 :=
        sq_pos_of_pos (div_pos (Nat.cast_pos.mpr hK) (by positivity))
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum
          (f := fun i : Fin d => ((Nat.ceil ((2 ^ m : ℝ) * f (α i)) : ℝ) / (2 ^ m : ℝ)) ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ i0))
    let ψM := equivUnitary (genMeasureSplitEquiv d n m M₁ M₂) (genPsiUndo m α hα g hInv R)
    let anc0 : Fin M₁ × Fin (2 ^ m) × Fin M₂ × Bool := (0, 0, 0, false)
    have hcond_apply : ∀ (i : Fin d) (b : Fin (2 ^ n)),
        (condState anc0 ψM).ofLp (i, b) =
          if b = ⟨α i, hα i⟩ then
            ((((Real.sqrt (d : ℝ))⁻¹ *
              ((Nat.ceil ((2 ^ m : ℝ) * f (α i)) : ℝ) / (2 ^ m : ℝ))) : ℝ) : ℂ)
          else 0 := by
      intro i b
      rw [condState_apply, equivUnitary_apply]
      change (genPsiUndo m α hα g hInv R).ofLp (i, b, 0, 0, 0, false) = _
      simpa [hcount i] using genPsiUndo_good_amplitude m α hα g hInv R i b
    have hcond_norm : ‖condState anc0 ψM‖ =
        (Real.sqrt (d : ℝ))⁻¹ * genDiscretizedL2Norm m f α := by
      have hsq : ‖condState anc0 ψM‖ ^ 2 =
          ((Real.sqrt (d : ℝ))⁻¹ * genDiscretizedL2Norm m f α) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        have hrow : ∀ i : Fin d,
            ∑ b : Fin (2 ^ n), ‖(condState anc0 ψM).ofLp (i, b)‖ ^ 2 =
              (d : ℝ)⁻¹ * ((Nat.ceil ((2 ^ m : ℝ) * f (α i)) : ℝ) / (2 ^ m : ℝ)) ^ 2 := by
          intro i
          rw [sum_eq_single (⟨α i, hα i⟩ : Fin (2 ^ n))]
          · rw [hcond_apply i ⟨α i, hα i⟩, ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs,
              sq_abs, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hd')]
          · intro b _ hb
            rw [hcond_apply i b, ite_eq_right hb]
            simp
          · intro h
            exact absurd (mem_univ _) h
        simp_rw [hrow, ← mul_sum, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hd'),
          genDiscretizedL2Norm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      have hnn : 0 ≤ (Real.sqrt (d : ℝ))⁻¹ * genDiscretizedL2Norm m f α :=
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      nlinarith [norm_nonneg (condState anc0 ψM)]
    have hpost : genPostMeasureIB m α hα g hInv R =
        (((genDiscretizedL2Norm m f α)⁻¹ : ℝ) : ℂ) •
          ∑ i : Fin d,
            (((Nat.ceil ((2 ^ m : ℝ) * f (α i)) : ℝ) / (2 ^ m : ℝ)) : ℂ) •
              ket (i, (⟨α i, hα i⟩ : Fin (2 ^ n))) := by
      have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd')
      have hL2_ne : genDiscretizedL2Norm m f α ≠ 0 := ne_of_gt hL2_pos
      rw [genPostMeasureIB]
      change postMeasure anc0 ψM = _
      rw [postMeasure_def, hcond_norm]
      ext ⟨i, b⟩
      rw [PiLp.smul_apply, hcond_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
        smul_eq_mul, smul_eq_mul, sum_eq_single i]
      · by_cases hb : b = ⟨α i, hα i⟩
        · subst hb
          rw [ite_eq_left rfl, PiLp.smul_apply, ket_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
          norm_cast
          field_simp
        · rw [ite_eq_right hb, PiLp.smul_apply, ket_apply, ite_eq_right]
          · simp
          · intro h
            exact hb (congrArg Prod.snd h)
      · intro i' _ hi'
        rw [PiLp.smul_apply, ket_apply, ite_eq_right]
        · simp
        · intro h
          exact hi' (congrArg Prod.fst h).symm
      · intro hi
        exact absurd (mem_univ i) hi
    rw [genFinalStateIB, hpost, map_smul, map_sum]
    have hterm : ∀ i : Fin d,
        (oracleUnitary α hα).symm
          ((((Nat.ceil ((2 ^ m : ℝ) * f (α i)) : ℝ) / (2 ^ m : ℝ)) : ℂ) •
            ket (i, (⟨α i, hα i⟩ : Fin (2 ^ n)))) =
        (((Nat.ceil ((2 ^ m : ℝ) * f (α i)) : ℝ) / (2 ^ m : ℝ)) : ℂ) •
          ket (i, (0 : Fin (2 ^ n))) := by
      intro i
      rw [map_smul, oracleUnitary_symm_ket]
    simp_rw [hterm]
    ext ⟨i, b⟩
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, prodState_apply,
      genDiscretizedState, ket_apply, smul_eq_mul]
    rw [sum_eq_single i]
    · by_cases hb : b = 0
      · subst hb
        simp
      · simp [hb]
    · intro i' _ hi'
      simp [hi'.symm]
    · intro hi
      exact absurd (mem_univ i) hi

/-- Exact Eq. (8) recovery when every `2^m * f(α_i)` is an integer. -/
theorem genFinalStateIB_exact_recovery {d n M₁ M₂ : ℕ} (m : ℕ) (hd : 0 < d) [NeZero M₁] [NeZero M₂]
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n)
    (g : Fin (2 ^ n) → Fin M₁) (hInv : Fin (2 ^ m) → Fin M₂)
    (R : Fin M₁ → Fin M₂ → Prop) [∀ y z, Decidable (R y z)]
    (f : ℕ → ℝ) (hf0 : ∀ i, 0 ≤ f (α i)) (hf1 : ∀ i, f (α i) ≤ 1)
    (hfpos : ∃ i, 0 < f (α i))
    (hmatch : ∀ i (j : Fin (2 ^ m)),
      R (g ⟨α i, hα i⟩) (hInv j) ↔ (j : ℝ) / (2 ^ m : ℝ) < f (α i))
    (hexact : ∀ i, ∃ k : ℕ, (2 ^ m : ℝ) * f (α i) = k) :
    genFinalStateIB m α hα g hInv R =
      prodState (generalTargetState f α) (ket (0 : Fin (2 ^ n))) := by
  have hval : ∀ i : Fin d,
      (Nat.ceil ((2 ^ m : ℝ) * f (α i)) : ℝ) / (2 ^ m : ℝ) = f (α i) := by
    intro i
    obtain ⟨k, hk⟩ := hexact i
    exact ceil_div_two_pow_eq_of_exact m hk
  have hvalC : ∀ i : Fin d,
      (((Nat.ceil ((2 ^ m : ℝ) * f (α i)) : ℝ) / (2 ^ m : ℝ)) : ℂ) = (f (α i) : ℂ) :=
    fun i => by exact_mod_cast hval i
  have hnorm : genDiscretizedL2Norm m f α = generalL2Norm f α := by
    rw [genDiscretizedL2Norm, generalL2Norm]
    congr 1
    refine sum_congr rfl fun i _ => by rw [hval i]
  have hstate : genDiscretizedState m f α = generalTargetState f α := by
    rw [genDiscretizedState, generalTargetState, hnorm]
    congr 1
    refine sum_congr rfl fun i _ => congrArg (· • ket i) (hvalC i)
  rw [(genFinalStateIB_eq m hd α hα g hInv R f hf0 hf1 hfpos hmatch).2, hstate]

/-! ### Section III Worked Example: `f(α_i) = 1 / √(1 + α_i)` -/

/-- Forward map `g(a) = 1 + a` for the Section III example `f(x) = 1 / √(1 + x)`. -/
def invSqrtForward (n : ℕ) (a : Fin (2 ^ n)) : Fin (2 ^ n + 1) :=
  ⟨1 + a.val, by omega⟩

/-- Backward map `h⁻¹(j) = j²` for the Section III example `f(x) = 1 / √(1 + x)`. -/
def invSqrtBackward (m : ℕ) (j : Fin (2 ^ m)) : Fin (2 ^ (2 * m)) :=
  ⟨j.val ^ 2, by
    calc j.val ^ 2 = j.val * j.val := sq j.val
      _ < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_lt_of_lt j.isLt j.isLt
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]⟩

/-- Inequality test `g(α_i) · h⁻¹(j) < 1` in fixed-point arithmetic `(1 + α_i) · j² < 2^{2m}`
is equivalent to `j / 2^m < 1 / √(1 + α_i)` (Section III, p. 4). -/
theorem invSqrtOneAdd_ineq_iff (m a : ℕ) (j : Fin (2 ^ m)) :
    (1 + a) * j.val ^ 2 < 2 ^ (2 * m) ↔
      (j : ℝ) / (2 ^ m : ℝ) < 1 / Real.sqrt (1 + (a : ℝ)) := by
  have hpow : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have h1a : (0 : ℝ) < 1 + (a : ℝ) := by positivity
  have hsqrt : (0 : ℝ) < Real.sqrt (1 + (a : ℝ)) := Real.sqrt_pos.mpr h1a
  have hnat : (1 + a) * j.val ^ 2 < 2 ^ (2 * m) ↔
      ((1 + (a : ℝ)) * (j : ℝ) ^ 2 < (2 ^ m : ℝ) ^ 2) := by
    have hcast : (((1 + a) * j.val ^ 2 : ℕ) : ℝ) < ((2 ^ (2 * m) : ℕ) : ℝ) ↔
        (1 + a) * j.val ^ 2 < 2 ^ (2 * m) := Nat.cast_lt
    rw [← hcast]
    push_cast
    rw [two_mul, pow_add, ← sq ((2 : ℝ) ^ m)]
  rw [hnat, div_lt_div_iff₀ hpow hsqrt, one_mul]
  constructor
  · intro h
    have hsq : ((j : ℝ) * Real.sqrt (1 + (a : ℝ))) ^ 2 < (2 ^ m : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt h1a)]
      linarith
    nlinarith [mul_nonneg (Nat.cast_nonneg j.val) (le_of_lt hsqrt)]
  · intro h
    have hsq : ((j : ℝ) * Real.sqrt (1 + (a : ℝ))) ^ 2 < (2 ^ m : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg j.val) (le_of_lt hsqrt)]
    rw [mul_pow, Real.sq_sqrt (le_of_lt h1a)] at hsq
    linarith

/-- End-to-end correctness of the Section III circuit for `f(α_i) = 1 / √(1 + α_i)`: parallel
evaluation of `g(α_i) = 1 + α_i` and `h⁻¹(j) = j²` followed by the multiplicative inequality test
`g(α_i) · h⁻¹(j) < 2^{2m}` transduces amplitudes within `< 2⁻ᵐ` of `1 / √(1 + α_i)` and prepares
`genDiscretizedState m (fun x => 1 / √(1 + x)) α ⊗ |0⟩_B`. -/
theorem invSqrtOneAdd_circuit_correct {d n : ℕ} (m : ℕ) (hd : 0 < d)
    (α : Fin d → ℕ) (hα : ∀ i, α i < 2 ^ n) :
    let f : ℕ → ℝ := fun x => 1 / Real.sqrt (1 + (x : ℝ))
    let R : Fin (2 ^ n + 1) → Fin (2 ^ (2 * m)) → Prop :=
      fun y z => y.val * z.val < 2 ^ (2 * m)
    (∀ i, f (α i) ≤
        (acceptedCount (invSqrtForward n) (invSqrtBackward m) R ⟨α i, hα i⟩ : ℝ) / (2 ^ m : ℝ) ∧
      (acceptedCount (invSqrtForward n) (invSqrtBackward m) R ⟨α i, hα i⟩ : ℝ) / (2 ^ m : ℝ) <
        f (α i) + (2 ^ m : ℝ)⁻¹) ∧
    genFinalStateIB m α hα (invSqrtForward n) (invSqrtBackward m) R =
      prodState (genDiscretizedState m f α) (ket (0 : Fin (2 ^ n))) := by
  intro f R
  have hf0 : ∀ i, 0 ≤ f (α i) := fun i => by positivity
  have hf1 : ∀ i, f (α i) ≤ 1 := by
    intro i
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (α i : ℝ)) := by
      simp
    exact div_le_one_of_le₀ h1 (by positivity)
  have hfpos : ∃ i : Fin d, 0 < f (α i) := ⟨⟨0, hd⟩, by positivity⟩
  have hmatch : ∀ i (j : Fin (2 ^ m)),
      R (invSqrtForward n ⟨α i, hα i⟩) (invSqrtBackward m j) ↔
        (j : ℝ) / (2 ^ m : ℝ) < f (α i) := by
    intro i j
    exact invSqrtOneAdd_ineq_iff m (α i) j
  exact genFinalStateIB_eq m hd α hα (invSqrtForward n) (invSqrtBackward m) R f hf0 hf1 hfpos hmatch

/-- Concrete non-degenerate intended-domain witness for the Section III example
`f(α_i) = 1 / √(1 + α_i)` on `d = 3`, `α = (0, 3, 15)` (so `f(α) = (1, 1/2, 1/4)`), `m = 4`,
`n = 4`, verifying exact recovery of Eq. (8). -/
theorem invSqrtOneAdd_exact_nonvacuity_witness :
    let α : Fin 3 → ℕ := ![0, 3, 15]
    let f : ℕ → ℝ := fun x => 1 / Real.sqrt (1 + (x : ℝ))
    let R : Fin (2 ^ 4 + 1) → Fin (2 ^ (2 * 4)) → Prop :=
      fun y z => y.val * z.val < 2 ^ (2 * 4)
    have hα : ∀ i, α i < 2 ^ 4 := by intro i; fin_cases i <;> decide
    genFinalStateIB 4 α hα (invSqrtForward 4) (invSqrtBackward 4) R =
      prodState (generalTargetState f α) (ket (0 : Fin (2 ^ 4))) := by
  intro α f R hα
  have hf0 : ∀ i, 0 ≤ f (α i) := fun i => by positivity
  have hf1 : ∀ i, f (α i) ≤ 1 := by
    intro i
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (α i : ℝ)) := by
      simp
    exact div_le_one_of_le₀ h1 (by positivity)
  have hfpos : ∃ i : Fin 3, 0 < f (α i) := ⟨0, by positivity⟩
  have hmatch : ∀ i (j : Fin (2 ^ 4)),
      R (invSqrtForward 4 ⟨α i, hα i⟩) (invSqrtBackward 4 j) ↔
        (j : ℝ) / (2 ^ 4 : ℝ) < f (α i) := fun i j => invSqrtOneAdd_ineq_iff 4 (α i) j
  have hexact : ∀ i : Fin 3, ∃ k : ℕ, (2 ^ 4 : ℝ) * f (α i) = k := by
    intro i
    fin_cases i
    · refine ⟨16, ?_⟩
      simp [α, f]
      norm_num
    · refine ⟨8, ?_⟩
      have h4 : Real.sqrt (1 + (3 : ℝ)) = 2 := by
        rw [show (1 + (3 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp [α, f, h4]
      norm_num
    · refine ⟨4, ?_⟩
      have h16 : Real.sqrt (1 + (15 : ℝ)) = 4 := by
        rw [show (1 + (15 : ℝ)) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp [α, f, h16]
      norm_num
  exact genFinalStateIB_exact_recovery 4 (by norm_num) α hα (invSqrtForward 4)
    (invSqrtBackward 4) R f hf0 hf1 hfpos hmatch hexact

end Papers.arxiv_2112_05937
