module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Beridze, L. Davitadze, "On the subgroup
   of $B_4$ that contains the kernel of Burau representation", arXiv:2109.01787,
   https://arxiv.org/abs/2109.01787. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01787.Defs
public import PaperLib.GroupTheory.Braid.ModularQuotient

import Mathlib.Tactic.Group

/-!
# Gorin–Lin Decomposition and Containment of the Burau Kernel in `H = ⟨α, β⟩`

This module formalizes two foundational results on `BraidGroup 4` used in Beridze and Davitadze's
paper under standard Lean axioms:

1. **Gorin–Lin semidirect decomposition** (`gorinLinEquiv`):
   `BraidGroup 4 ≃* FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3`, showing that `alphaBetaHom` is
   injective (`alphaBetaHom_injective`) with range `H = ⟨α, β⟩` (`alphaBetaHom_range`), and
   identifying `H` as the kernel of `piProj : BraidGroup 4 →* BraidGroup 3` (`ker_piProj_eq_H`).
2. **Bokut–Vesnin / Beridze–Traczyk kernel inclusion** (`reducedBurauCol_ker_le_H`,
   `burauKernel_le_H`):
   any element in the kernel of `reducedBurauCol 4 tUnit` has Artin exponent sum `1`
   (`exponentSum_eq_one_of_mem_ker_reducedBurauCol`) and maps trivially under `piProj` via the
   `t = -1` specialization to `SL(2, ℤ)` and `PSL(2, ℤ)`, yielding `burauKernel ≤ H`.

## Main declarations

- `Papers.arxiv_2109_01787.phiAction`: action `BraidGroup 3 →* MulAut (FreeGroup (Fin 2))`.
- `Papers.arxiv_2109_01787.gorinLinFwd`, `Papers.arxiv_2109_01787.gorinLinInv`,
  `Papers.arxiv_2109_01787.gorinLinEquiv`: the Gorin–Lin isomorphism
  `BraidGroup 4 ≃* FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3`.
- `Papers.arxiv_2109_01787.alphaBetaHom`, `Papers.arxiv_2109_01787.alphaBetaHom_injective`,
  `Papers.arxiv_2109_01787.alphaBetaHom_range`: freeness of `H = ⟨α, β⟩`.
- `Papers.arxiv_2109_01787.piProj`, `Papers.arxiv_2109_01787.ker_piProj_eq_H`: the projection
  `BraidGroup 4 →* BraidGroup 3` with kernel `H`.
- `Papers.arxiv_2109_01787.exponentSum_eq_one_of_mem_ker_reducedBurauCol`,
  `Papers.arxiv_2109_01787.reducedBurauCol_ker_le_H`,
  `Papers.arxiv_2109_01787.burauKernel_le_H`: containment of the reduced Burau kernel in `H`.

## Source correspondence

- `main.tex`:
  - Abstract (`lines 173–175`), Section 1 (`lines 177–200`), and Theorem 2.3 proof
    (`lines 701–711`), formalizing the cited Gorin–Lin freeness of `⟨α, β⟩` and
    Bokut–Vesnin / Beridze–Traczyk inclusion `K ≤ ⟨α, β⟩`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_01787

open TauCeti TauCeti.BraidGroup TauCeti.KnotTheory LaurentPolynomial Matrix ModularGroup
open TauCeti.ModularGroup
open scoped MatrixGroups

/-! ### 1. The Gorin–Lin Action and Semidirect Decomposition of `BraidGroup 4` -/

private def phiAut0 : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun i : Fin 2 ↦
      if i.val = 0 then FreeGroup.of 0 * FreeGroup.of 1 else FreeGroup.of 1)
    (FreeGroup.lift fun i : Fin 2 ↦
      if i.val = 0 then FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ else FreeGroup.of 1)
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp)
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp)

private def phiAut1 : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun i : Fin 2 ↦
      if i.val = 0 then FreeGroup.of 0 else FreeGroup.of 1 * (FreeGroup.of 0)⁻¹)
    (FreeGroup.lift fun i : Fin 2 ↦
      if i.val = 0 then FreeGroup.of 0 else FreeGroup.of 1 * FreeGroup.of 0)
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp)
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp)

@[simp]
private lemma phiAut0_of_zero : phiAut0 (FreeGroup.of 0) = FreeGroup.of 0 * FreeGroup.of 1 := by
  simp [phiAut0]

@[simp]
private lemma phiAut0_of_one : phiAut0 (FreeGroup.of 1) = FreeGroup.of 1 := by
  simp [phiAut0]

@[simp]
private lemma phiAut1_of_zero : phiAut1 (FreeGroup.of 0) = FreeGroup.of 0 := by
  simp [phiAut1]

@[simp]
private lemma phiAut1_of_one :
    phiAut1 (FreeGroup.of 1) = FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ := by
  simp [phiAut1]

private lemma phiAut0_mul_phiAut1_mul_phiAut0 :
    phiAut0 * phiAut1 * phiAut0 = phiAut1 * phiAut0 * phiAut1 := by
  apply MulEquiv.ext
  intro w
  change (phiAut0.toMonoidHom.comp (phiAut1.toMonoidHom.comp phiAut0.toMonoidHom)) w =
    (phiAut1.toMonoidHom.comp (phiAut0.toMonoidHom.comp phiAut1.toMonoidHom)) w
  refine DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun i ↦ ?_) w
  fin_cases i
  · simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    change phiAut0 (phiAut1 (phiAut0 (FreeGroup.of 0))) =
      phiAut1 (phiAut0 (phiAut1 (FreeGroup.of 0)))
    simp only [phiAut0_of_zero, map_mul, map_inv, phiAut1_of_zero, phiAut1_of_one, phiAut0_of_one]
    group
  · simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    change phiAut0 (phiAut1 (phiAut0 (FreeGroup.of 1))) =
      phiAut1 (phiAut0 (phiAut1 (FreeGroup.of 1)))
    simp only [phiAut0_of_one, phiAut1_of_one, map_mul, map_inv, phiAut0_of_zero,
      phiAut1_of_zero]
    group

/-- The Gorin–Lin action `BraidGroup 3 →* MulAut (FreeGroup (Fin 2))` sending `σ₀` to
`(x₀ ↦ x₀ x₁, x₁ ↦ x₁)` and `σ₁` to `(x₀ ↦ x₀, x₁ ↦ x₁ x₀⁻¹)`. -/
def phiAction : BraidGroup 3 →* MulAut (FreeGroup (Fin 2)) :=
  liftBraid3 phiAut0 phiAut1 phiAut0_mul_phiAut1_mul_phiAut0

@[simp]
theorem phiAction_sigma_zero_of_zero :
    phiAction (sigma (0 : Fin (3 - 1))) (FreeGroup.of 0) = FreeGroup.of 0 * FreeGroup.of 1 := by
  rw [phiAction, liftBraid3_sigma_zero, phiAut0_of_zero]

@[simp]
theorem phiAction_sigma_zero_of_one :
    phiAction (sigma (0 : Fin (3 - 1))) (FreeGroup.of 1) = FreeGroup.of 1 := by
  rw [phiAction, liftBraid3_sigma_zero, phiAut0_of_one]

@[simp]
theorem phiAction_sigma_one_of_zero :
    phiAction (sigma (1 : Fin (3 - 1))) (FreeGroup.of 0) = FreeGroup.of 0 := by
  rw [phiAction, liftBraid3_sigma_one, phiAut1_of_zero]

@[simp]
theorem phiAction_sigma_one_of_one :
    phiAction (sigma (1 : Fin (3 - 1))) (FreeGroup.of 1) =
      FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ := by
  rw [phiAction, liftBraid3_sigma_one, phiAut1_of_one]

private lemma phiAction_sigma_zero_inv_of_one :
    (phiAction (sigma (0 : Fin (3 - 1))))⁻¹ (FreeGroup.of 1) = FreeGroup.of 1 := by
  apply (phiAction (sigma (0 : Fin (3 - 1)))).injective
  simp

private def gorinLinGen (i : Fin (4 - 1)) : FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3 :=
  match i.val with
  | 0 => ⟨1, sigma (0 : Fin (3 - 1))⟩
  | 1 => ⟨1, sigma (1 : Fin (3 - 1))⟩
  | _ => ⟨FreeGroup.of 1, sigma (0 : Fin (3 - 1))⟩

private lemma gorinLinGen_comm {i j : Fin (4 - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    gorinLinGen i * gorinLinGen j = gorinLinGen j * gorinLinGen i := by
  fin_cases i <;> fin_cases j <;> simp at h
  · apply SemidirectProduct.ext <;> simp [gorinLinGen]
  · apply SemidirectProduct.ext <;> simp [gorinLinGen]

private lemma gorinLinGen_braid {i j : Fin (4 - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    gorinLinGen i * gorinLinGen j * gorinLinGen i =
      gorinLinGen j * gorinLinGen i * gorinLinGen j := by
  have h01 : sigma (0 : Fin (3 - 1)) * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1 :=
    sigma_braid (Or.inl rfl)
  fin_cases i <;> fin_cases j <;> simp at h
  · apply SemidirectProduct.ext
    · simp [gorinLinGen]
    · simpa [gorinLinGen] using h01
  · apply SemidirectProduct.ext
    · simp [gorinLinGen]
    · simpa [gorinLinGen] using h01.symm
  · apply SemidirectProduct.ext
    · simp only [gorinLinGen, SemidirectProduct.mul_left, SemidirectProduct.mul_right, one_mul,
        map_one, mul_one, map_mul, map_inv, MulAut.mul_apply, phiAction_sigma_zero_of_one,
        phiAction_sigma_one_of_one, phiAction_sigma_zero_of_zero]
      group
    · simpa [gorinLinGen] using h01.symm
  · apply SemidirectProduct.ext
    · simp only [gorinLinGen, SemidirectProduct.mul_left, SemidirectProduct.mul_right, one_mul,
        map_one, mul_one, map_mul, map_inv, MulAut.mul_apply, phiAction_sigma_zero_of_one,
        phiAction_sigma_one_of_one, phiAction_sigma_zero_of_zero]
      group
    · simpa [gorinLinGen] using h01

/-- The forward Gorin–Lin homomorphism
`BraidGroup 4 →* FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3`
sending `σ₁ ↦ (1, σ₀)`, `σ₂ ↦ (1, σ₁)`, `σ₃ ↦ (x₁, σ₀)`. -/
def gorinLinFwd : BraidGroup 4 →* FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3 :=
  BraidGroup.lift gorinLinGen gorinLinGen_comm gorinLinGen_braid

@[simp]
theorem gorinLinFwd_sigma1 : gorinLinFwd sigma1 = ⟨1, sigma (0 : Fin (3 - 1))⟩ := by
  rw [gorinLinFwd, sigma1_def, BraidGroup.lift_sigma]
  rfl

@[simp]
theorem gorinLinFwd_sigma2 : gorinLinFwd sigma2 = ⟨1, sigma (1 : Fin (3 - 1))⟩ := by
  rw [gorinLinFwd, sigma2_def, BraidGroup.lift_sigma]
  rfl

@[simp]
theorem gorinLinFwd_sigma3 :
    gorinLinFwd sigma3 = ⟨FreeGroup.of 1, sigma (0 : Fin (3 - 1))⟩ := by
  rw [gorinLinFwd, sigma3_def, BraidGroup.lift_sigma]
  rfl

@[simp]
theorem gorinLinFwd_beta : gorinLinFwd beta = SemidirectProduct.inl (FreeGroup.of 1) := by
  rw [beta_def, map_mul, map_inv, gorinLinFwd_sigma3, gorinLinFwd_sigma1]
  apply SemidirectProduct.ext <;> simp

@[simp]
theorem gorinLinFwd_alpha : gorinLinFwd alpha = SemidirectProduct.inl (FreeGroup.of 0) := by
  rw [alpha_def, map_mul, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv,
    gorinLinFwd_sigma1, gorinLinFwd_sigma2, gorinLinFwd_sigma3]
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.left_inl,
      one_mul, mul_one, inv_one, map_one, map_mul, map_inv, MulAut.mul_apply,
      phiAction_sigma_zero_inv_of_one, phiAction_sigma_one_of_one,
      phiAction_sigma_zero_of_one, phiAction_sigma_zero_of_zero]
    group
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      SemidirectProduct.right_inl]
    group

/-- The canonical free-group homomorphism `FreeGroup (Fin 2) →* BraidGroup 4` sending `0 ↦ α`
and `1 ↦ β`. -/
def alphaBetaHom : FreeGroup (Fin 2) →* BraidGroup 4 :=
  FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then alpha else beta

/-- Defining equation for `alphaBetaHom`. -/
theorem alphaBetaHom_def :
    alphaBetaHom = FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then alpha else beta := (rfl)

@[simp]
theorem alphaBetaHom_of_zero : alphaBetaHom (FreeGroup.of 0) = alpha := by
  simp [alphaBetaHom_def]

@[simp]
theorem alphaBetaHom_of_one : alphaBetaHom (FreeGroup.of 1) = beta := by
  simp [alphaBetaHom_def]

private lemma sigma1_mul_sigma3 : sigma1 * sigma3 = sigma3 * sigma1 := by
  rw [sigma1_def, sigma3_def]
  exact sigma_mul_sigma_comm (Or.inl (by decide))

private lemma sigma1_mul_sigma2_mul_sigma1 :
    sigma1 * sigma2 * sigma1 = sigma2 * sigma1 * sigma2 := by
  rw [sigma1_def, sigma2_def]
  exact sigma_braid (Or.inl rfl)

private lemma sigma2_mul_sigma3_mul_sigma2 :
    sigma2 * sigma3 * sigma2 = sigma3 * sigma2 * sigma3 := by
  rw [sigma2_def, sigma3_def]
  exact sigma_braid (Or.inl rfl)

private lemma sigma1_mul_sigma3_inv : sigma1 * sigma3⁻¹ = sigma3⁻¹ * sigma1 := by
  calc
    sigma1 * sigma3⁻¹ = sigma3⁻¹ * (sigma3 * sigma1) * sigma3⁻¹ := by group
    _ = sigma3⁻¹ * (sigma1 * sigma3) * sigma3⁻¹ := by rw [sigma1_mul_sigma3]
    _ = sigma3⁻¹ * sigma1 := by group

private lemma sigma1_inv_mul_sigma3 : sigma1⁻¹ * sigma3 = sigma3 * sigma1⁻¹ := by
  calc
    sigma1⁻¹ * sigma3 = sigma1⁻¹ * (sigma3 * sigma1) * sigma1⁻¹ := by group
    _ = sigma1⁻¹ * (sigma1 * sigma3) * sigma1⁻¹ := by rw [sigma1_mul_sigma3]
    _ = sigma3 * sigma1⁻¹ := by group

private lemma sigma2_mul_sigma3_inv_mul_sigma2_inv :
    sigma2 * sigma3⁻¹ * sigma2⁻¹ = sigma3⁻¹ * sigma2⁻¹ * sigma3 := by
  calc
    sigma2 * sigma3⁻¹ * sigma2⁻¹
        = sigma3⁻¹ * sigma2⁻¹ * (sigma2 * sigma3 * sigma2) * sigma3⁻¹ * sigma2⁻¹ := by group
    _ = sigma3⁻¹ * sigma2⁻¹ * (sigma3 * sigma2 * sigma3) * sigma3⁻¹ * sigma2⁻¹ := by
      rw [sigma2_mul_sigma3_mul_sigma2]
    _ = sigma3⁻¹ * sigma2⁻¹ * sigma3 := by group

private lemma sigma2_inv_mul_sigma1_inv_mul_sigma2_inv :
    sigma2⁻¹ * sigma1⁻¹ * sigma2⁻¹ = sigma1⁻¹ * sigma2⁻¹ * sigma1⁻¹ := by
  have h := congrArg Inv.inv sigma1_mul_sigma2_mul_sigma1
  simp only [_root_.mul_inv_rev] at h
  rw [mul_assoc, mul_assoc]
  exact h.symm

private lemma sigma2_mul_sigma1_inv_mul_sigma2_inv :
    sigma2 * sigma1⁻¹ * sigma2⁻¹ = sigma1⁻¹ * sigma2⁻¹ * sigma1 := by
  calc
    sigma2 * sigma1⁻¹ * sigma2⁻¹
        = sigma1⁻¹ * sigma2⁻¹ * (sigma2 * sigma1 * sigma2) * sigma1⁻¹ * sigma2⁻¹ := by group
    _ = sigma1⁻¹ * sigma2⁻¹ * (sigma1 * sigma2 * sigma1) * sigma1⁻¹ * sigma2⁻¹ := by
      rw [← sigma1_mul_sigma2_mul_sigma1]
    _ = sigma1⁻¹ * sigma2⁻¹ * sigma1 := by group

/-- Conjugation relation `σ₁ α σ₁⁻¹ = α β` in `BraidGroup 4`. -/
theorem sigma1_mul_alpha_mul_sigma1_inv : sigma1 * alpha * sigma1⁻¹ = alpha * beta := by
  rw [alpha_def, beta_def]
  calc
    sigma1 * (sigma1 * sigma2 * sigma3⁻¹ * sigma1 * sigma2⁻¹ * sigma1⁻¹) * sigma1⁻¹
        = sigma1 * (sigma1 * sigma2 * (sigma3⁻¹ * sigma1) * sigma2⁻¹) * sigma1⁻¹ * sigma1⁻¹ := by
      group
    _ = sigma1 * (sigma1 * sigma2 * (sigma1 * sigma3⁻¹) * sigma2⁻¹) * sigma1⁻¹ * sigma1⁻¹ := by
      rw [← sigma1_mul_sigma3_inv]
    _ = sigma1 * ((sigma1 * sigma2 * sigma1) * sigma3⁻¹ * sigma2⁻¹) * sigma1⁻¹ * sigma1⁻¹ := by
      group
    _ = sigma1 * ((sigma2 * sigma1 * sigma2) * sigma3⁻¹ * sigma2⁻¹) * sigma1⁻¹ * sigma1⁻¹ := by
      rw [sigma1_mul_sigma2_mul_sigma1]
    _ = sigma1 * sigma2 * sigma1 * (sigma2 * sigma3⁻¹ * sigma2⁻¹) * sigma1⁻¹ * sigma1⁻¹ := by
      group
    _ = sigma1 * sigma2 * sigma1 * (sigma3⁻¹ * sigma2⁻¹ * sigma3) * sigma1⁻¹ * sigma1⁻¹ := by
      rw [sigma2_mul_sigma3_inv_mul_sigma2_inv]
    _ = sigma1 * sigma2 * (sigma1 * sigma3⁻¹) * sigma2⁻¹ * (sigma3 * sigma1⁻¹) * sigma1⁻¹ := by
      group
    _ = sigma1 * sigma2 * (sigma3⁻¹ * sigma1) * sigma2⁻¹ * (sigma1⁻¹ * sigma3) * sigma1⁻¹ := by
      rw [sigma1_mul_sigma3_inv, ← sigma1_inv_mul_sigma3]
    _ = (sigma1 * sigma2 * sigma3⁻¹ * sigma1 * sigma2⁻¹ * sigma1⁻¹) * (sigma3 * sigma1⁻¹) := by
      group

/-- Conjugation relation `σ₁ β σ₁⁻¹ = β` in `BraidGroup 4`. -/
theorem sigma1_mul_beta_mul_sigma1_inv : sigma1 * beta * sigma1⁻¹ = beta := by
  rw [beta_def]
  calc
    sigma1 * (sigma3 * sigma1⁻¹) * sigma1⁻¹
        = (sigma1 * sigma3) * sigma1⁻¹ * sigma1⁻¹ := by group
    _ = (sigma3 * sigma1) * sigma1⁻¹ * sigma1⁻¹ := by rw [sigma1_mul_sigma3]
    _ = sigma3 * sigma1⁻¹ := by group

/-- Conjugation relation `σ₂ α σ₂⁻¹ = α` in `BraidGroup 4`. -/
theorem sigma2_mul_alpha_mul_sigma2_inv : sigma2 * alpha * sigma2⁻¹ = alpha := by
  rw [alpha_def]
  calc
    sigma2 * (sigma1 * sigma2 * sigma3⁻¹ * sigma1 * sigma2⁻¹ * sigma1⁻¹) * sigma2⁻¹
        = (sigma2 * sigma1 * sigma2) * sigma3⁻¹ * sigma1 *
            (sigma2⁻¹ * sigma1⁻¹ * sigma2⁻¹) := by group
    _ = (sigma1 * sigma2 * sigma1) * sigma3⁻¹ * sigma1 *
          (sigma1⁻¹ * sigma2⁻¹ * sigma1⁻¹) := by
      rw [← sigma1_mul_sigma2_mul_sigma1, sigma2_inv_mul_sigma1_inv_mul_sigma2_inv]
    _ = sigma1 * sigma2 * (sigma1 * sigma3⁻¹) * sigma2⁻¹ * sigma1⁻¹ := by group
    _ = sigma1 * sigma2 * (sigma3⁻¹ * sigma1) * sigma2⁻¹ * sigma1⁻¹ := by
      rw [sigma1_mul_sigma3_inv]
    _ = sigma1 * sigma2 * sigma3⁻¹ * sigma1 * sigma2⁻¹ * sigma1⁻¹ := by group

/-- Conjugation relation `σ₂ β σ₂⁻¹ = β α⁻¹` in `BraidGroup 4`. -/
theorem sigma2_mul_beta_mul_sigma2_inv : sigma2 * beta * sigma2⁻¹ = beta * alpha⁻¹ := by
  rw [alpha_def, beta_def]
  calc
    sigma2 * (sigma3 * sigma1⁻¹) * sigma2⁻¹
        = sigma2 * sigma3 * (sigma1⁻¹ * sigma2⁻¹ * sigma1) * sigma1⁻¹ := by group
    _ = sigma2 * sigma3 * (sigma2 * sigma1⁻¹ * sigma2⁻¹) * sigma1⁻¹ := by
      rw [← sigma2_mul_sigma1_inv_mul_sigma2_inv]
    _ = (sigma2 * sigma3 * sigma2) * sigma1⁻¹ * sigma2⁻¹ * sigma1⁻¹ := by group
    _ = (sigma3 * sigma2 * sigma3) * sigma1⁻¹ * sigma2⁻¹ * sigma1⁻¹ := by
      rw [sigma2_mul_sigma3_mul_sigma2]
    _ = sigma3 * sigma2 * (sigma3 * sigma1⁻¹) * sigma2⁻¹ * sigma1⁻¹ := by group
    _ = sigma3 * sigma2 * (sigma1⁻¹ * sigma3) * sigma2⁻¹ * sigma1⁻¹ := by
      rw [← sigma1_inv_mul_sigma3]
    _ = (sigma3 * sigma1⁻¹) * (sigma1 * sigma2 * sigma3⁻¹ * sigma1 * sigma2⁻¹ * sigma1⁻¹)⁻¹ := by
      group

private lemma gorinLinInv_compat (b : BraidGroup 3) :
    alphaBetaHom.comp (phiAction b).toMonoidHom =
      (MulAut.conj (strandIncl b)).toMonoidHom.comp alphaBetaHom := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    fin_cases i
    · refine FreeGroup.ext_hom _ _ fun j ↦ ?_
      fin_cases j
      · change alphaBetaHom (phiAction (sigma (0 : Fin (3 - 1))) (FreeGroup.of 0)) =
          strandIncl (sigma (0 : Fin (3 - 1))) * alphaBetaHom (FreeGroup.of 0) *
            (strandIncl (sigma (0 : Fin (3 - 1))))⁻¹
        rw [phiAction_sigma_zero_of_zero, map_mul, alphaBetaHom_of_zero, alphaBetaHom_of_one,
          strandIncl_sigma, Fin.castSucc_zero, ← sigma1_def, sigma1_mul_alpha_mul_sigma1_inv]
      · change alphaBetaHom (phiAction (sigma (0 : Fin (3 - 1))) (FreeGroup.of 1)) =
          strandIncl (sigma (0 : Fin (3 - 1))) * alphaBetaHom (FreeGroup.of 1) *
            (strandIncl (sigma (0 : Fin (3 - 1))))⁻¹
        rw [phiAction_sigma_zero_of_one, alphaBetaHom_of_one, strandIncl_sigma, Fin.castSucc_zero,
          ← sigma1_def, sigma1_mul_beta_mul_sigma1_inv]
    · refine FreeGroup.ext_hom _ _ fun j ↦ ?_
      fin_cases j
      · change alphaBetaHom (phiAction (sigma (1 : Fin (3 - 1))) (FreeGroup.of 0)) =
          strandIncl (sigma (1 : Fin (3 - 1))) * alphaBetaHom (FreeGroup.of 0) *
            (strandIncl (sigma (1 : Fin (3 - 1))))⁻¹
        rw [phiAction_sigma_one_of_zero, alphaBetaHom_of_zero, strandIncl_sigma, Fin.castSucc_one,
          ← sigma2_def, sigma2_mul_alpha_mul_sigma2_inv]
      · change alphaBetaHom (phiAction (sigma (1 : Fin (3 - 1))) (FreeGroup.of 1)) =
          strandIncl (sigma (1 : Fin (3 - 1))) * alphaBetaHom (FreeGroup.of 1) *
            (strandIncl (sigma (1 : Fin (3 - 1))))⁻¹
        rw [phiAction_sigma_one_of_one, map_mul, map_inv, alphaBetaHom_of_one,
          alphaBetaHom_of_zero, strandIncl_sigma, Fin.castSucc_one, ← sigma2_def,
          sigma2_mul_beta_mul_sigma2_inv]
  | one =>
    ext j
    simp
  | mul a b ha hb =>
    ext j
    have ha' := DFunLike.congr_fun ha ((phiAction b) (FreeGroup.of j))
    have hb' := DFunLike.congr_fun hb (FreeGroup.of j)
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      map_mul, MulAut.mul_apply, MulAut.conj_apply] at ha' hb' ⊢
    rw [ha', hb']
    group
  | inv a ha =>
    ext j
    have ha' := DFunLike.congr_fun ha ((phiAction a)⁻¹ (FreeGroup.of j))
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      map_inv, MulAut.apply_inv_self, MulAut.conj_apply] at ha' ⊢
    calc
      alphaBetaHom ((phiAction a)⁻¹ (FreeGroup.of j))
          = (strandIncl a)⁻¹ *
              (strandIncl a * alphaBetaHom ((phiAction a)⁻¹ (FreeGroup.of j)) *
                (strandIncl a)⁻¹) * strandIncl a := by group
      _ = (strandIncl a)⁻¹ * alphaBetaHom (FreeGroup.of j) * strandIncl a := by rw [← ha']

/-- The inverse Gorin–Lin homomorphism
`FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3 →* BraidGroup 4` gluing `alphaBetaHom` and
`strandIncl`. -/
def gorinLinInv : FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3 →* BraidGroup 4 :=
  SemidirectProduct.lift alphaBetaHom strandIncl gorinLinInv_compat

@[simp]
theorem gorinLinInv_inl (w : FreeGroup (Fin 2)) :
    gorinLinInv (SemidirectProduct.inl w) = alphaBetaHom w :=
  SemidirectProduct.lift_inl alphaBetaHom strandIncl gorinLinInv_compat w

@[simp]
theorem gorinLinInv_inr (b : BraidGroup 3) :
    gorinLinInv (SemidirectProduct.inr b) = strandIncl b :=
  SemidirectProduct.lift_inr alphaBetaHom strandIncl gorinLinInv_compat b

theorem gorinLinInv_mk (w : FreeGroup (Fin 2)) (b : BraidGroup 3) :
    gorinLinInv ⟨w, b⟩ = alphaBetaHom w * strandIncl b := by
  have h : (⟨w, b⟩ : FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3) =
      SemidirectProduct.inl w * SemidirectProduct.inr b :=
    (SemidirectProduct.inl_left_mul_inr_right ⟨w, b⟩).symm
  rw [h, map_mul, gorinLinInv_inl, gorinLinInv_inr]

private lemma gorinLinInv_comp_gorinLinFwd :
    gorinLinInv.comp gorinLinFwd = MonoidHom.id (BraidGroup 4) := by
  refine BraidGroup.hom_ext fun i ↦ ?_
  fin_cases i
  · change gorinLinInv (gorinLinFwd (sigma (0 : Fin (4 - 1)))) = sigma (0 : Fin (4 - 1))
    rw [← sigma1_def, gorinLinFwd_sigma1]
    have h : (⟨1, sigma (0 : Fin (3 - 1))⟩ : FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3) =
        SemidirectProduct.inr (sigma 0) := rfl
    rw [h, gorinLinInv_inr, strandIncl_sigma, Fin.castSucc_zero, ← sigma1_def]
  · change gorinLinInv (gorinLinFwd (sigma (1 : Fin (4 - 1)))) = sigma (1 : Fin (4 - 1))
    rw [← sigma2_def, gorinLinFwd_sigma2]
    have h : (⟨1, sigma (1 : Fin (3 - 1))⟩ : FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3) =
        SemidirectProduct.inr (sigma 1) := rfl
    rw [h, gorinLinInv_inr, strandIncl_sigma, Fin.castSucc_one, ← sigma2_def]
  · change gorinLinInv (gorinLinFwd (sigma (2 : Fin (4 - 1)))) = sigma (2 : Fin (4 - 1))
    rw [← sigma3_def, gorinLinFwd_sigma3, gorinLinInv_mk, alphaBetaHom_of_one, strandIncl_sigma,
      Fin.castSucc_zero, ← sigma1_def, beta_def]
    group

private lemma gorinLinFwd_comp_gorinLinInv :
    gorinLinFwd.comp gorinLinInv =
      MonoidHom.id (FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3) := by
  refine SemidirectProduct.hom_ext ?_ ?_
  · refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    fin_cases i <;> simp
  · refine BraidGroup.hom_ext fun i ↦ ?_
    fin_cases i
    · change gorinLinFwd (gorinLinInv (SemidirectProduct.inr (sigma (0 : Fin (3 - 1))))) =
        SemidirectProduct.inr (sigma (0 : Fin (3 - 1)))
      rw [gorinLinInv_inr, strandIncl_sigma, Fin.castSucc_zero, ← sigma1_def, gorinLinFwd_sigma1]
      rfl
    · change gorinLinFwd (gorinLinInv (SemidirectProduct.inr (sigma (1 : Fin (3 - 1))))) =
        SemidirectProduct.inr (sigma (1 : Fin (3 - 1)))
      rw [gorinLinInv_inr, strandIncl_sigma, Fin.castSucc_one, ← sigma2_def, gorinLinFwd_sigma2]
      rfl

/-- The Gorin–Lin semidirect product isomorphism
`BraidGroup 4 ≃* FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3`. -/
def gorinLinEquiv : BraidGroup 4 ≃* FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3 :=
  MonoidHom.toMulEquiv gorinLinFwd gorinLinInv gorinLinInv_comp_gorinLinFwd
    gorinLinFwd_comp_gorinLinInv

theorem gorinLinEquiv_toMonoidHom : gorinLinEquiv.toMonoidHom = gorinLinFwd := (rfl)

theorem gorinLinEquiv_symm_toMonoidHom : gorinLinEquiv.symm.toMonoidHom = gorinLinInv := (rfl)

theorem gorinLinEquiv_apply (b : BraidGroup 4) : gorinLinEquiv b = gorinLinFwd b := (rfl)

@[simp]
theorem gorinLinEquiv_symm_apply (x : FreeGroup (Fin 2) ⋊[phiAction] BraidGroup 3) :
    gorinLinEquiv.symm x = gorinLinInv x := (rfl)

@[simp]
theorem gorinLinEquiv_alpha : gorinLinEquiv alpha = SemidirectProduct.inl (FreeGroup.of 0) :=
  gorinLinFwd_alpha

@[simp]
theorem gorinLinEquiv_beta : gorinLinEquiv beta = SemidirectProduct.inl (FreeGroup.of 1) :=
  gorinLinFwd_beta

/-- The homomorphism `alphaBetaHom : FreeGroup (Fin 2) →* BraidGroup 4` is injective, so
`H = ⟨α, β⟩` is free of rank `2`. -/
theorem alphaBetaHom_injective : Function.Injective alphaBetaHom := by
  have hcomp : gorinLinFwd.comp alphaBetaHom = SemidirectProduct.inl := by
    refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    fin_cases i <;> simp
  exact Function.Injective.of_comp (f := gorinLinFwd)
    (by rw [← MonoidHom.coe_comp, hcomp]; exact SemidirectProduct.inl_injective)

/-- The image of `alphaBetaHom` equals `H = ⟨α, β⟩`. -/
theorem alphaBetaHom_range : alphaBetaHom.range = H := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    induction w using FreeGroup.induction_on with
    | one => simp
    | of i => fin_cases i <;> simp
    | inv_of i ih =>
      rw [map_inv]
      exact inv_mem ih
    | mul u v hu hv =>
      rw [map_mul]
      exact mul_mem hu hv
  · rw [H_def, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨FreeGroup.of 0, alphaBetaHom_of_zero⟩
    · exact ⟨FreeGroup.of 1, alphaBetaHom_of_one⟩

/-- The canonical projection `piProj : BraidGroup 4 →* BraidGroup 3` sending `σ₁ ↦ σ₀`,
`σ₂ ↦ σ₁`, `σ₃ ↦ σ₀`, obtained as the right semidirect projection after `gorinLinFwd`. -/
def piProj : BraidGroup 4 →* BraidGroup 3 :=
  SemidirectProduct.rightHom.comp gorinLinFwd

/-- Defining equation for `piProj`. -/
theorem piProj_def : piProj = SemidirectProduct.rightHom.comp gorinLinFwd := (rfl)

theorem piProj_eq_right_gorinLinEquiv (b : BraidGroup 4) : piProj b = (gorinLinEquiv b).right :=
  (rfl)

@[simp]
theorem piProj_sigma1 : piProj sigma1 = sigma (0 : Fin (3 - 1)) := by
  rw [piProj_def, MonoidHom.comp_apply, gorinLinFwd_sigma1]
  rfl

@[simp]
theorem piProj_sigma2 : piProj sigma2 = sigma (1 : Fin (3 - 1)) := by
  rw [piProj_def, MonoidHom.comp_apply, gorinLinFwd_sigma2]
  rfl

@[simp]
theorem piProj_sigma3 : piProj sigma3 = sigma (0 : Fin (3 - 1)) := by
  rw [piProj_def, MonoidHom.comp_apply, gorinLinFwd_sigma3]
  rfl

/-- `piProj` is a left inverse to `strandIncl : BraidGroup 3 →* BraidGroup 4`. -/
theorem piProj_comp_strandIncl : piProj.comp strandIncl = MonoidHom.id (BraidGroup 3) := by
  refine BraidGroup.hom_ext fun i ↦ ?_
  fin_cases i
  · change piProj (strandIncl (sigma (0 : Fin (3 - 1)))) = sigma (0 : Fin (3 - 1))
    rw [strandIncl_sigma, Fin.castSucc_zero, ← sigma1_def, piProj_sigma1]
  · change piProj (strandIncl (sigma (1 : Fin (3 - 1)))) = sigma (1 : Fin (3 - 1))
    rw [strandIncl_sigma, Fin.castSucc_one, ← sigma2_def, piProj_sigma2]

/-- `piProj` commutes with the word-reversal anti-automorphism `wordRevUnop`. -/
theorem piProj_wordRevUnop (b : BraidGroup 4) :
    piProj (wordRevUnop b) = wordRevUnop (piProj b) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    fin_cases i
    · have h : sigma (⟨0, by decide⟩ : Fin (4 - 1)) = sigma1 := by rw [sigma1_def]; rfl
      dsimp only
      rw [h, sigma1_def, wordRevUnop_sigma, ← sigma1_def, piProj_sigma1, wordRevUnop_sigma]
    · have h : sigma (⟨1, by decide⟩ : Fin (4 - 1)) = sigma2 := by rw [sigma2_def]; rfl
      dsimp only
      rw [h, sigma2_def, wordRevUnop_sigma, ← sigma2_def, piProj_sigma2, wordRevUnop_sigma]
    · have h : sigma (⟨2, by decide⟩ : Fin (4 - 1)) = sigma3 := by rw [sigma3_def]; rfl
      dsimp only
      rw [h, sigma3_def, wordRevUnop_sigma, ← sigma3_def, piProj_sigma3, wordRevUnop_sigma]
  | one => simp
  | mul a c ha hc =>
    rw [wordRevUnop_mul, map_mul, ha, hc, map_mul, wordRevUnop_mul]
  | inv a ha =>
    rw [wordRevUnop_inv, map_inv, ha, map_inv, wordRevUnop_inv]

/-- The kernel of `piProj` is `H = ⟨α, β⟩`. -/
theorem ker_piProj_eq_H : piProj.ker = H := by
  rw [← alphaBetaHom_range]
  ext b
  constructor
  · intro hb
    rw [MonoidHom.mem_ker, piProj_eq_right_gorinLinEquiv] at hb
    have hinl : gorinLinEquiv b = SemidirectProduct.inl (gorinLinEquiv b).left := by
      refine SemidirectProduct.ext rfl ?_
      simpa using hb
    refine ⟨(gorinLinEquiv b).left, ?_⟩
    apply gorinLinEquiv.injective
    have hcomp : gorinLinFwd.comp alphaBetaHom = SemidirectProduct.inl := by
      refine FreeGroup.ext_hom _ _ fun i ↦ ?_
      fin_cases i <;> simp
    have h' : gorinLinFwd (alphaBetaHom (gorinLinEquiv b).left) = gorinLinEquiv b := by
      rw [← MonoidHom.comp_apply, hcomp]
      exact hinl.symm
    exact h'
  · rintro ⟨w, rfl⟩
    rw [MonoidHom.mem_ker, piProj_eq_right_gorinLinEquiv, gorinLinEquiv_apply]
    have hcomp : gorinLinFwd.comp alphaBetaHom = SemidirectProduct.inl := by
      refine FreeGroup.ext_hom _ _ fun i ↦ ?_
      fin_cases i <;> simp
    rw [← MonoidHom.comp_apply, hcomp]
    rfl

/-! ### 2. Bokut–Vesnin / Beridze–Traczyk Kernel Inclusion (`K ≤ H`) -/

/-- Any braid in the kernel of `reducedBurauCol 4 tUnit` has Artin exponent sum `1`
(i.e. signed crossing number `0`). -/
theorem exponentSum_eq_one_of_mem_ker_reducedBurauCol {b : BraidGroup 4}
    (hb : b ∈ (reducedBurauCol 4 tUnit).ker) :
    ArtinGroup.exponentSum (CoxeterMatrix.A (4 - 1)) b = 1 := by
  generalize hk_def :
    Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (4 - 1)) b) = k
  have hdet : (-tUnit) ^ k = (1 : (ℤ[T;T⁻¹])ˣ) := by
    have h1 := det_reducedBurauCol tUnit b
    rw [MonoidHom.mem_ker.mp hb, map_one, hk_def] at h1
    exact h1.symm
  let eval2 : ℤ[T;T⁻¹] →+* ℚ :=
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)
  have hval : (-2 : ℚ) ^ k = 1 := by
    have hmap := congrArg (Units.val ∘ Units.map eval2.toMonoidHom) hdet
    simp only [Function.comp_apply, map_zpow, map_one, Units.val_one,
      Units.val_zpow_eq_zpow_val] at hmap
    have hev : ((Units.map eval2.toMonoidHom (-tUnit) : ℚˣ) : ℚ) = -2 := by
      change eval2 (-(tUnit : ℤ[T;T⁻¹])) = -2
      rw [val_tUnit, map_neg]
      simp [eval2, LaurentPolynomial.eval₂_T]
    rwa [hev] at hmap
  have habs : (2 : ℚ) ^ k = 1 := by
    have h := congrArg abs hval
    simpa [abs_zpow] using h
  have hk0 : k = 0 := by
    cases k with
    | ofNat n =>
      change (2 : ℚ) ^ (n : ℤ) = 1 at habs
      rw [zpow_natCast] at habs
      have hn : n = 0 := by
        by_contra hne
        have hlt : (1 : ℚ) < (2 : ℚ) ^ n := one_lt_pow₀ (by norm_num) hne
        linarith
      simp [hn]
    | negSucc n =>
      rw [zpow_negSucc, inv_eq_one] at habs
      have hlt : (1 : ℚ) < (2 : ℚ) ^ (n + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
      linarith
  have hk_add : ArtinGroup.exponentSum (CoxeterMatrix.A (4 - 1)) b = Multiplicative.ofAdd k := by
    rw [← hk_def, ofAdd_toAdd]
  rw [hk_add, hk0]
  rfl

private def evNegOne : ℤ[T;T⁻¹] →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)

@[simp]
private lemma evNegOne_T_one : evNegOne (LaurentPolynomial.T 1) = -1 := by
  simp [evNegOne, LaurentPolynomial.eval₂_T]

private def bvProjMat : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -1
    | 0, 2 => 1
    | 1, 1 => 1
    | _, _ => 0

private def bvSecMat : Matrix (Fin 3) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -1
    | 1, 1 => 1
    | _, _ => 0

private lemma bvProjMat_mul_bvSecMat : bvProjMat * bvSecMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bvProjMat, bvSecMat, Matrix.mul_apply, Fin.sum_univ_three]

private def tPrimeInvMat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | _, _ => 0

private def tPrimeInv : SL(2, ℤ) :=
  ⟨tPrimeInvMat, by decide⟩

private lemma tPrime_mul_tPrimeInv : tPrime * tPrimeInv = 1 := by
  have h : ((tPrime * tPrimeInv : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_tPrime, tPrimeInv, tPrimeInvMat, Matrix.mul_apply, Fin.sum_univ_two]
  exact SpecialLinearGroup.ext _ _ fun i j ↦ congrFun (congrFun h i) j

private lemma coe_tPrime_inv : (tPrime⁻¹ : SL(2, ℤ)) = tPrimeInv :=
  inv_eq_of_mul_eq_one_right tPrime_mul_tPrimeInv

private lemma sl2z_T_tPrime_inv_braid :
    ModularGroup.T * tPrime⁻¹ * ModularGroup.T = tPrime⁻¹ * ModularGroup.T * tPrime⁻¹ := by
  rw [coe_tPrime_inv]
  have h : ((ModularGroup.T * tPrimeInv * ModularGroup.T : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) =
      ((tPrimeInv * ModularGroup.T * tPrimeInv : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
    simp only [SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.coe_T, tPrimeInv, tPrimeInvMat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecHead, Matrix.vecTail]
  exact SpecialLinearGroup.ext _ _ fun i j ↦ congrFun (congrFun h i) j

private def toSL2Z : BraidGroup 3 →* SL(2, ℤ) :=
  liftBraid3 ModularGroup.T tPrime⁻¹ sl2z_T_tPrime_inv_braid

private lemma toSL2Z_sigma_zero :
    toSL2Z (sigma (0 : Fin (3 - 1))) = ModularGroup.T :=
  liftBraid3_sigma_zero ..

private lemma toSL2Z_sigma_one :
    toSL2Z (sigma (1 : Fin (3 - 1))) = tPrime⁻¹ :=
  liftBraid3_sigma_one ..

private lemma mk_toSL2Z_eq_toPSL2Z (b : BraidGroup 3) :
    (toSL2Z b : PSL(2, ℤ)) = toPSL2Z b := by
  change (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))).comp toSL2Z b = toPSL2Z b
  refine DFunLike.congr_fun (BraidGroup.hom_ext fun i ↦ ?_) b
  fin_cases i
  · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [show (⟨0, by decide⟩ : Fin (3 - 1)) = 0 from rfl, toSL2Z_sigma_zero, toPSL2Z_sigma_zero,
      ← rademacherL_def]
  · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [show (⟨1, by decide⟩ : Fin (3 - 1)) = 1 from rfl, toSL2Z_sigma_one, toPSL2Z_sigma_one,
      QuotientGroup.mk_inv, ← rademacherR_eq_coe_tPrime]

private lemma bvProjMat_mul_reducedBurauCol_evNegOne (b : BraidGroup 4) :
    bvProjMat * ((reducedBurauCol 4 tUnit b : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]).map evNegOne) =
      (toSL2Z (piProj b) : Matrix (Fin 2) (Fin 2) ℤ) * bvProjMat := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    fin_cases i
    · have hsig : sigma (⟨0, by decide⟩ : Fin (4 - 1)) = sigma1 := by rw [sigma1_def]; rfl
      have hM : (reducedBurauCol 4 tUnit sigma1 : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]) =
          rhoMatrix sigma1 := by
        rw [sigma1_def, reducedBurauCol_sigma, coe_reducedBurauColGL, ← rhoMatrix_sigma]
      dsimp only
      rw [hsig, hM, rhoMatrix_sigma1, piProj_sigma1, toSL2Z_sigma_zero]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [bvProjMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
          ModularGroup.coe_T]
    · have hsig : sigma (⟨1, by decide⟩ : Fin (4 - 1)) = sigma2 := by rw [sigma2_def]; rfl
      have hM : (reducedBurauCol 4 tUnit sigma2 : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]) =
          rhoMatrix sigma2 := by
        rw [sigma2_def, reducedBurauCol_sigma, coe_reducedBurauColGL, ← rhoMatrix_sigma]
      dsimp only
      rw [hsig, hM, rhoMatrix_sigma2, piProj_sigma2, toSL2Z_sigma_one, coe_tPrime_inv]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [bvProjMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
          tPrimeInv, tPrimeInvMat]
    · have hsig : sigma (⟨2, by decide⟩ : Fin (4 - 1)) = sigma3 := by rw [sigma3_def]; rfl
      have hM : (reducedBurauCol 4 tUnit sigma3 : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]) =
          rhoMatrix sigma3 := by
        rw [sigma3_def, reducedBurauCol_sigma, coe_reducedBurauColGL, ← rhoMatrix_sigma]
      dsimp only
      rw [hsig, hM, rhoMatrix_sigma3, piProj_sigma3, toSL2Z_sigma_zero]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [bvProjMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
          ModularGroup.coe_T]
  | one =>
    rw [map_one, Units.val_one, Matrix.map_one evNegOne (map_zero _) (map_one _), Matrix.mul_one,
      map_one, map_one, SpecialLinearGroup.coe_one, Matrix.one_mul]
  | mul a c ha hc =>
    simp only [map_mul, Units.val_mul, SpecialLinearGroup.coe_mul]
    rw [Matrix.map_mul, ← Matrix.mul_assoc, ha, Matrix.mul_assoc, hc, ← Matrix.mul_assoc]
  | inv a ha =>
    let M : BraidGroup 4 → Matrix (Fin 3) (Fin 3) ℤ := fun x ↦
      (reducedBurauCol 4 tUnit x : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]).map evNegOne
    let S : BraidGroup 4 → Matrix (Fin 2) (Fin 2) ℤ := fun x ↦
      (toSL2Z (piProj x) : Matrix (Fin 2) (Fin 2) ℤ)
    have hM : M a * M a⁻¹ = 1 := by
      dsimp only [M]
      rw [← Matrix.map_mul, map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.map_one evNegOne (map_zero _) (map_one _)]
    have hS : S a⁻¹ * S a = 1 := by
      dsimp only [S]
      rw [← SpecialLinearGroup.coe_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
        SpecialLinearGroup.coe_one]
    change bvProjMat * M a⁻¹ = S a⁻¹ * bvProjMat
    change bvProjMat * M a = S a * bvProjMat at ha
    calc
      bvProjMat * M a⁻¹
          = (S a⁻¹ * S a) * (bvProjMat * M a⁻¹) := by rw [hS, Matrix.one_mul]
      _ = S a⁻¹ * (S a * bvProjMat) * M a⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S a⁻¹ * (bvProjMat * M a) * M a⁻¹ := by rw [ha]
      _ = S a⁻¹ * bvProjMat * (M a * M a⁻¹) := by simp only [Matrix.mul_assoc]
      _ = S a⁻¹ * bvProjMat := by rw [hM, Matrix.mul_one]

private lemma exponentSum_piProj (b : BraidGroup 4) :
    ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) (piProj b) =
      Multiplicative.ofAdd
        (Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (4 - 1)) b)) := by
  have h : (ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1))).comp piProj =
      ArtinGroup.exponentSum (CoxeterMatrix.A (4 - 1)) := by
    refine BraidGroup.hom_ext fun i ↦ ?_
    fin_cases i
    · have hsig : sigma (⟨0, by decide⟩ : Fin (4 - 1)) = sigma1 := by rw [sigma1_def]; rfl
      dsimp only
      rw [MonoidHom.comp_apply, hsig, piProj_sigma1, exponentSum_sigma, sigma1_def,
        exponentSum_sigma]
    · have hsig : sigma (⟨1, by decide⟩ : Fin (4 - 1)) = sigma2 := by rw [sigma2_def]; rfl
      dsimp only
      rw [MonoidHom.comp_apply, hsig, piProj_sigma2, exponentSum_sigma, sigma2_def,
        exponentSum_sigma]
    · have hsig : sigma (⟨2, by decide⟩ : Fin (4 - 1)) = sigma3 := by rw [sigma3_def]; rfl
      dsimp only
      rw [MonoidHom.comp_apply, hsig, piProj_sigma3, exponentSum_sigma, sigma3_def,
        exponentSum_sigma]
  have hb := DFunLike.congr_fun h b
  simpa using hb

/-- **Bokut–Vesnin / Beridze–Traczyk inclusion**: the kernel of `reducedBurauCol 4 tUnit` is
contained in `H = ⟨α, β⟩`. -/
theorem reducedBurauCol_ker_le_H : (reducedBurauCol 4 tUnit).ker ≤ H := by
  intro b hb
  have hinter := bvProjMat_mul_reducedBurauCol_evNegOne b
  rw [MonoidHom.mem_ker.mp hb, Units.val_one, Matrix.map_one evNegOne (map_zero _) (map_one _),
    Matrix.mul_one] at hinter
  have hsl_mat : (toSL2Z (piProj b) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    calc
      (toSL2Z (piProj b) : Matrix (Fin 2) (Fin 2) ℤ)
          = (toSL2Z (piProj b) : Matrix (Fin 2) (Fin 2) ℤ) * (bvProjMat * bvSecMat) := by
        rw [bvProjMat_mul_bvSecMat, Matrix.mul_one]
      _ = ((toSL2Z (piProj b) : Matrix (Fin 2) (Fin 2) ℤ) * bvProjMat) * bvSecMat := by
        rw [Matrix.mul_assoc]
      _ = bvProjMat * bvSecMat := by rw [← hinter]
      _ = 1 := bvProjMat_mul_bvSecMat
  have hsl : toSL2Z (piProj b) = 1 := Subtype.ext hsl_mat
  have hpsl : toPSL2Z (piProj b) = 1 := by
    rw [← mk_toSL2Z_eq_toPSL2Z, hsl, QuotientGroup.mk_one]
  have hzpow : piProj b ∈ Subgroup.zpowers (fullTwist 3) := by
    rw [← ker_toPSL2Z_eq_zpowers_fullTwist, MonoidHom.mem_ker]
    exact hpsl
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hzpow
  have hexp_b : ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) (piProj b) = 1 := by
    rw [exponentSum_piProj, exponentSum_eq_one_of_mem_ker_reducedBurauCol hb]
    rfl
  have hexp_ft : ArtinGroup.exponentSum (CoxeterMatrix.A (3 - 1)) (fullTwist 3 ^ k) =
      Multiplicative.ofAdd (6 * k) := by
    rw [map_zpow, exponentSum_fullTwist 3, ← ofAdd_zsmul, smul_eq_mul]
    congr 1
    norm_num
    ring
  rw [← hk, hexp_ft] at hexp_b
  have hk0 : 6 * k = 0 := congrArg Multiplicative.toAdd hexp_b
  have hk_zero : k = 0 := by omega
  have hpi1 : piProj b = 1 := by
    rw [← hk, hk_zero, zpow_zero]
  rw [← ker_piProj_eq_H, MonoidHom.mem_ker]
  exact hpi1

/-- The kernel `burauKernel = ker(ρ₄)` of the paper's left-multiplication reduced Burau
representation is contained in `H = ⟨α, β⟩`. -/
theorem burauKernel_le_H : burauKernel ≤ H := by
  intro b hb
  rw [mem_burauKernel_iff, rhoMatrix_def, ← Units.val_one, Units.val_inj,
    rhoPaper_eq_reducedBurauCol_wordRevUnop] at hb
  have hrevH : wordRevUnop b ∈ H := reducedBurauCol_ker_le_H (MonoidHom.mem_ker.mpr hb)
  rw [← ker_piProj_eq_H, MonoidHom.mem_ker, piProj_wordRevUnop, ← wordRevUnop_one (n := 3)]
    at hrevH
  have hpi1 : piProj b = 1 := (wordRevUnop_bijective 3).injective hrevH
  rw [← ker_piProj_eq_H, MonoidHom.mem_ker]
  exact hpi1

end Papers.arxiv_2109_01787
