module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Hakop Pashayan, David
   Gosset, "Improved upper bounds on the stabilizer rank of magic states", arXiv:2106.07740,
   https://arxiv.org/abs/2106.07740, DOI: https://doi.org/10.22331/q-2021-12-20-606. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Multiset.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Stabilizer Rank of Magic States (`arXiv:2106.07740`)

This module defines the fundamental quantum-information objects used throughout our formalization
of Qassim, Pashayan, and Gosset, *"Improved upper bounds on the stabilizer rank of magic states"*
(`arXiv:2106.07740`), built directly on top of `InformationTheory.Coding.QubitHilbert`,
`InformationTheory.Coding.PauliOp`, `InformationTheory.Coding.StabilizerCode`, and
`TauCeti.LinearCode`.

## Main definitions

* `ket`, `mkQubit`, `ket0`, `ket1`, `ketPlus`, `tensorProd`, `tensorPow`, `reindexState`,
  `contractLeft`: computational basis, tensor products, qubit permutations, and partial
  contractions on `QubitHilbert ι`.
* `IsStabilizerState`, `IsCliffordUnitary`, `stabilizerRank`: multi-qubit stabilizer states,
  Clifford unitaries (normalizers of the Pauli group inside the unitary group), and the exact
  stabilizer rank $\chi(\psi)$.
* `magicT`, `magicTPerp`, `magicCat`, `magicF`, `magicFPerp`, `magicCatF`, `equatorialState`,
  `equatorialStatePerp`, `equatorialCat`, `evenWeightState`, `czEvenWeightState`,
  `magicBasisState`, `magicCodeState`: the magic states, magic cat states, equatorial states,
  stabilizer states $|E_m\rangle, |K_m\rangle$, and magic code states $|\hat{L}\rangle$.
* `hermitianPauli`, `pauliExpectation`, `absPauliSpectrum`, `canonicalTwoStabState`: unsigned
  Hermitian Pauli operators, Pauli expectation values, absolute Pauli spectrum, and canonical
  two-stabilizer-state form $|1^a 0^b +^{n-a-b}\rangle$.
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix Submodule
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2106_07740

/-! ### 1. Computational basis, tensor products, reindexing, and contraction -/

section BasisAndTensor

/-- Computational basis state `|x⟩` in `QubitHilbert ι`. -/
def ket {ι : Type*} [Fintype ι] (x : ι → ZMod 2) : QubitHilbert ι :=
  EuclideanSpace.single x (1 : ℂ)

@[simp]
theorem ket_apply {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  simp [ket, PiLp.single_apply]

@[simp]
theorem norm_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ZMod 2) :
    ‖ket x‖ = 1 := by
  simp [ket]

theorem inner_ket_left {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ZMod 2)
    (ψ : QubitHilbert ι) :
    ⟪ket x, ψ⟫_ℂ = ψ.ofLp x := by
  simp [ket, EuclideanSpace.inner_single_left]

theorem inner_ket_right {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : QubitHilbert ι)
    (x : ι → ZMod 2) :
    ⟪ψ, ket x⟫_ℂ = star (ψ.ofLp x) := by
  simp [ket, EuclideanSpace.inner_single_right]

theorem ket_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : QubitHilbert ι) :
    ψ = ∑ x : ι → ZMod 2, ψ.ofLp x • ket x := by
  ext y
  simp [Finset.sum_apply, ket_apply]

/-- Single-qubit state `a |0⟩ + b |1⟩` in `QubitHilbert (Fin 1)`. -/
def mkQubit (a b : ℂ) : QubitHilbert (Fin 1) :=
  WithLp.toLp 2 fun x : Fin 1 → ZMod 2 ↦ if x 0 = 0 then a else b

@[simp]
theorem mkQubit_apply_zero (a b : ℂ) (x : Fin 1 → ZMod 2) (hx : x 0 = 0) :
    (mkQubit a b).ofLp x = a := by
  simp [mkQubit, hx]

@[simp]
theorem mkQubit_apply_one (a b : ℂ) (x : Fin 1 → ZMod 2) (hx : x 0 = 1) :
    (mkQubit a b).ofLp x = b := by
  have hne : x 0 ≠ 0 := by rw [hx]; decide
  simp [mkQubit, hne]

theorem mkQubit_apply (a b : ℂ) (x : Fin 1 → ZMod 2) :
    (mkQubit a b).ofLp x = if x 0 = 0 then a else b := by rfl

private def fin1_zmod2_equiv : (Fin 1 → ZMod 2) ≃ ZMod 2 where
  toFun x := x 0
  invFun b _ := b
  left_inv x := funext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl

theorem inner_mkQubit (a₁ b₁ a₂ b₂ : ℂ) :
    ⟪mkQubit a₁ b₁, mkQubit a₂ b₂⟫_ℂ = star a₁ * a₂ + star b₁ * b₂ := by
  rw [PiLp.inner_apply]
  have hsum : (∑ x : Fin 1 → ZMod 2, inner ℂ ((mkQubit a₁ b₁).ofLp x) ((mkQubit a₂ b₂).ofLp x)) =
      ∑ c : ZMod 2,
        inner ℂ ((mkQubit a₁ b₁).ofLp (fun _ ↦ c)) ((mkQubit a₂ b₂).ofLp (fun _ ↦ c)) :=
    Fintype.sum_equiv fin1_zmod2_equiv _ _ fun x ↦ by
      have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by fin_cases i; rfl
      change inner ℂ ((mkQubit a₁ b₁).ofLp x) ((mkQubit a₂ b₂).ofLp x) =
        inner ℂ ((mkQubit a₁ b₁).ofLp (fun _ ↦ x 0)) ((mkQubit a₂ b₂).ofLp (fun _ ↦ x 0))
      rw [hx]
  rw [hsum, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp [mkQubit, h1, mul_comm]

theorem norm_sq_mkQubit (a b : ℂ) :
    ‖mkQubit a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h := inner_mkQubit a b a b
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  have hre := congrArg Complex.re h
  have hL : ((‖mkQubit a b‖ : ℂ) ^ 2).re = ‖mkQubit a b‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hR1 : (star a * a).re = ‖a‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hR2 : (star b * b).re = ‖b‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hL, Complex.add_re, hR1, hR2] at hre
  exact hre

/-- Single-qubit computational basis state `|0⟩`. -/
def ket0 : QubitHilbert (Fin 1) := mkQubit 1 0

/-- Single-qubit computational basis state `|1⟩`. -/
def ket1 : QubitHilbert (Fin 1) := mkQubit 0 1

/-- Single-qubit Hadamard basis state `|+⟩ = 2^{-1/2}(|0⟩ + |1⟩)`. -/
def ketPlus : QubitHilbert (Fin 1) :=
  mkQubit ((Real.sqrt 2 : ℂ)⁻¹) ((Real.sqrt 2 : ℂ)⁻¹)

theorem ket0_eq_ket : ket0 = ket (0 : Fin 1 → ZMod 2) := by
  ext x
  simp only [ket0, mkQubit_apply, ket_apply]
  have hiff : x = 0 ↔ x 0 = 0 :=
    ⟨fun h ↦ by simp [h], fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  simp [hiff]

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem ket1_eq_ket : ket1 = ket (fun _ : Fin 1 ↦ 1) := by
  ext x
  simp only [ket1, mkQubit_apply, ket_apply]
  rcases zmod2_eq_zero_or_one (x 0) with h0 | h1
  · have hne : x ≠ fun _ : Fin 1 ↦ 1 := fun h ↦ by
      have := congrFun h 0; rw [h0] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this
    simp [h0, hne]
  · have heq : x = fun _ : Fin 1 ↦ 1 := funext fun i ↦ by fin_cases i; exact h1
    simp [heq]

@[simp]
theorem norm_ket0 : ‖ket0‖ = 1 := by
  rw [ket0_eq_ket, norm_ket]

@[simp]
theorem norm_ket1 : ‖ket1‖ = 1 := by
  rw [ket1_eq_ket, norm_ket]

@[simp]
theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  have hsq : ‖ketPlus‖ ^ 2 = 1 := by
    rw [ketPlus, norm_sq_mkQubit]
    have h2 : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    linarith
  nlinarith [norm_nonneg ketPlus]

/-- Tensor product `|ψ⟩ ⊗ |φ⟩` on disjoint qubit registers `ι` and `κ`. -/
def tensorProd {ι κ : Type*} (ψ : QubitHilbert ι) (φ : QubitHilbert κ) :
    QubitHilbert (ι ⊕ κ) :=
  WithLp.toLp 2 fun x ↦ ψ.ofLp (x ∘ Sum.inl) * φ.ofLp (x ∘ Sum.inr)

@[simp]
theorem tensorProd_apply {ι κ : Type*} (ψ : QubitHilbert ι) (φ : QubitHilbert κ)
    (x : ι ⊕ κ → ZMod 2) :
    (tensorProd ψ φ).ofLp x = ψ.ofLp (x ∘ Sum.inl) * φ.ofLp (x ∘ Sum.inr) := by rfl

@[simp]
theorem tensorProd_smul_left {ι κ : Type*} (c : ℂ) (ψ : QubitHilbert ι) (φ : QubitHilbert κ) :
    tensorProd (c • ψ) φ = c • tensorProd ψ φ := by
  ext x; simp [mul_assoc]

@[simp]
theorem tensorProd_smul_right {ι κ : Type*} (ψ : QubitHilbert ι) (c : ℂ) (φ : QubitHilbert κ) :
    tensorProd ψ (c • φ) = c • tensorProd ψ φ := by
  ext x; simp [mul_left_comm]

theorem tensorProd_add_left {ι κ : Type*} (ψ₁ ψ₂ : QubitHilbert ι) (φ : QubitHilbert κ) :
    tensorProd (ψ₁ + ψ₂) φ = tensorProd ψ₁ φ + tensorProd ψ₂ φ := by
  ext x; simp [add_mul]

theorem tensorProd_add_right {ι κ : Type*} (ψ : QubitHilbert ι) (φ₁ φ₂ : QubitHilbert κ) :
    tensorProd ψ (φ₁ + φ₂) = tensorProd ψ φ₁ + tensorProd ψ φ₂ := by
  ext x; simp [mul_add]

theorem tensorProd_sum_left {ι κ α : Type*} (s : Finset α) (f : α → QubitHilbert ι)
    (φ : QubitHilbert κ) :
    tensorProd (∑ a ∈ s, f a) φ = ∑ a ∈ s, tensorProd (f a) φ := by
  ext x; simp [Finset.sum_apply, Finset.sum_mul]

theorem tensorProd_sum_right {ι κ α : Type*} (ψ : QubitHilbert ι) (s : Finset α)
    (g : α → QubitHilbert κ) :
    tensorProd ψ (∑ a ∈ s, g a) = ∑ a ∈ s, tensorProd ψ (g a) := by
  ext x; simp [Finset.sum_apply, Finset.mul_sum]

theorem inner_tensorProd {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ψ₁ ψ₂ : QubitHilbert ι) (φ₁ φ₂ : QubitHilbert κ) :
    ⟪tensorProd ψ₁ φ₁, tensorProd ψ₂ φ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, tensorProd_apply]
  refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)) _
    (fun p : (ι → ZMod 2) × (κ → ZMod 2) ↦
      inner ℂ (ψ₁.ofLp p.1 * φ₁.ofLp p.2) (ψ₂.ofLp p.1 * φ₂.ofLp p.2))
    (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [RCLike.inner_apply, map_mul]
  ring

theorem norm_tensorProd {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ψ : QubitHilbert ι) (φ : QubitHilbert κ) :
    ‖tensorProd ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖tensorProd ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    have h := inner_tensorProd ψ ψ φ φ
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have hre : ‖tensorProd ψ φ‖ ^ 2 = ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by
      exact_mod_cast h
    linarith [hre]
  nlinarith [norm_nonneg (tensorProd ψ φ), mul_nonneg (norm_nonneg ψ) (norm_nonneg φ)]

/-- `m`-fold tensor power `|ψ⟩^{⊗ m}` of a single-qubit state `ψ`. -/
def tensorPow (ψ : QubitHilbert (Fin 1)) (m : ℕ) : QubitHilbert (Fin m) :=
  WithLp.toLp 2 fun x ↦ ∏ i : Fin m, ψ.ofLp (fun _ ↦ x i)

@[simp]
theorem tensorPow_apply (ψ : QubitHilbert (Fin 1)) (m : ℕ) (x : Fin m → ZMod 2) :
    (tensorPow ψ m).ofLp x = ∏ i : Fin m, ψ.ofLp (fun _ ↦ x i) := by rfl

@[simp]
theorem tensorPow_smul (c : ℂ) (ψ : QubitHilbert (Fin 1)) (m : ℕ) :
    tensorPow (c • ψ) m = c ^ m • tensorPow ψ m := by
  ext x
  simp only [tensorPow_apply, PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem inner_tensorPow (ψ φ : QubitHilbert (Fin 1)) (m : ℕ) :
    ⟪tensorPow ψ m, tensorPow φ m⟫_ℂ = ⟪ψ, φ⟫_ℂ ^ m := by
  simp only [PiLp.inner_apply, tensorPow_apply, RCLike.inner_apply]
  have hprod : ∀ x : Fin m → ZMod 2,
      (∏ i : Fin m, φ.ofLp (fun _ ↦ x i)) * star (∏ i : Fin m, ψ.ofLp (fun _ ↦ x i)) =
        ∏ i : Fin m, (φ.ofLp (fun _ ↦ x i) * star (ψ.ofLp (fun _ ↦ x i))) := fun x ↦ by
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [← Complex.star_def, hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : ZMod 2) ↦
    φ.ofLp (fun _ ↦ b) * star (ψ.ofLp (fun _ ↦ b)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  symm
  exact Fintype.sum_equiv fin1_zmod2_equiv _ _ fun x ↦ by
    have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by fin_cases i; rfl
    change φ.ofLp x * star (ψ.ofLp x) =
      φ.ofLp (fun _ ↦ x 0) * star (ψ.ofLp (fun _ ↦ x 0))
    rw [hx]

theorem norm_tensorPow (ψ : QubitHilbert (Fin 1)) (m : ℕ) :
    ‖tensorPow ψ m‖ = ‖ψ‖ ^ m := by
  have hsq : ‖tensorPow ψ m‖ ^ 2 = (‖ψ‖ ^ m) ^ 2 := by
    have h := inner_tensorPow ψ ψ m
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have hre : ‖tensorPow ψ m‖ ^ 2 = (‖ψ‖ ^ 2) ^ m := by
      exact_mod_cast h
    rw [← pow_mul, mul_comm 2 m, pow_mul] at hre
    exact hre
  nlinarith [norm_nonneg (tensorPow ψ m), pow_nonneg (norm_nonneg ψ) m]

/-- Reindex qubit coordinates along a bijection `e : ι ≃ κ`. -/
def reindexState {ι κ : Type*} (e : ι ≃ κ) (ψ : QubitHilbert ι) : QubitHilbert κ :=
  WithLp.toLp 2 fun y ↦ ψ.ofLp (y ∘ e)

@[simp]
theorem reindexState_apply {ι κ : Type*} (e : ι ≃ κ) (ψ : QubitHilbert ι) (y : κ → ZMod 2) :
    (reindexState e ψ).ofLp y = ψ.ofLp (y ∘ e) := by rfl

@[simp]
theorem reindexState_refl {ι : Type*} (ψ : QubitHilbert ι) :
    reindexState (Equiv.refl ι) ψ = ψ := by
  ext x; rfl

theorem reindexState_trans {ι κ μ : Type*} (e₁ : ι ≃ κ) (e₂ : κ ≃ μ) (ψ : QubitHilbert ι) :
    reindexState (e₁.trans e₂) ψ = reindexState e₂ (reindexState e₁ ψ) := by
  ext x; rfl

@[simp]
theorem reindexState_symm_apply {ι κ : Type*} (e : ι ≃ κ) (ψ : QubitHilbert ι) :
    reindexState e.symm (reindexState e ψ) = ψ := by
  ext x
  change ψ.ofLp ((x ∘ e.symm) ∘ e) = ψ.ofLp x
  have h : (x ∘ e.symm) ∘ e = x := funext fun i ↦ by simp
  rw [h]

@[simp]
theorem reindexState_smul {ι κ : Type*} (e : ι ≃ κ) (c : ℂ) (ψ : QubitHilbert ι) :
    reindexState e (c • ψ) = c • reindexState e ψ := by
  ext x; rfl

@[simp]
theorem reindexState_add {ι κ : Type*} (e : ι ≃ κ) (ψ φ : QubitHilbert ι) :
    reindexState e (ψ + φ) = reindexState e ψ + reindexState e φ := by
  ext x; rfl

theorem reindexState_sum {ι κ α : Type*} (e : ι ≃ κ) (s : Finset α) (f : α → QubitHilbert ι) :
    reindexState e (∑ a ∈ s, f a) = ∑ a ∈ s, reindexState e (f a) := by
  ext x; simp [Finset.sum_apply]

theorem norm_reindexState {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (ψ : QubitHilbert ι) :
    ‖reindexState e ψ‖ = ‖ψ‖ := by
  have hsq : ‖reindexState e ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, reindexState_apply]
    exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (ZMod 2))).symm _ _ fun _ ↦ rfl
  nlinarith [norm_nonneg (reindexState e ψ), norm_nonneg ψ]

theorem reindexState_tensorPow_sum (ψ : QubitHilbert (Fin 1)) (m n : ℕ) :
    reindexState (finSumFinEquiv (m := m) (n := n)) (tensorProd (tensorPow ψ m) (tensorPow ψ n)) =
      tensorPow ψ (m + n) := by
  ext x
  simp only [reindexState_apply, tensorProd_apply, tensorPow_apply, Function.comp_apply]
  rw [← Fintype.prod_equiv (finSumFinEquiv (m := m) (n := n))
    (fun s : Fin m ⊕ Fin n ↦ ψ.ofLp (fun _ ↦ x (finSumFinEquiv s)))
    (fun k : Fin (m + n) ↦ ψ.ofLp (fun _ ↦ x k)) (fun _ ↦ rfl)]
  rw [Fintype.prod_sum_type]

/-- Partial contraction `(⟨φ| ⊗ I) |ψ⟩` contracting the left register `ι` of
`ψ : QubitHilbert (ι ⊕ κ)` against the bra `⟨φ|`. -/
def contractLeft {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (φ : QubitHilbert ι) (ψ : QubitHilbert (ι ⊕ κ)) : QubitHilbert κ :=
  WithLp.toLp 2 fun y ↦ ∑ x : ι → ZMod 2, star (φ.ofLp x) * ψ.ofLp (Sum.elim x y)

@[simp]
theorem contractLeft_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] (φ : QubitHilbert ι)
    (ψ : QubitHilbert (ι ⊕ κ)) (y : κ → ZMod 2) :
    (contractLeft φ ψ).ofLp y = ∑ x : ι → ZMod 2, star (φ.ofLp x) * ψ.ofLp (Sum.elim x y) := by
  rfl

@[simp]
theorem contractLeft_zero_right {ι κ : Type*} [Fintype ι] [DecidableEq ι] (φ : QubitHilbert ι) :
    contractLeft φ (0 : QubitHilbert (ι ⊕ κ)) = 0 := by
  ext y; simp

@[simp]
theorem contractLeft_smul_right {ι κ : Type*} [Fintype ι] [DecidableEq ι] (φ : QubitHilbert ι)
    (c : ℂ) (ψ : QubitHilbert (ι ⊕ κ)) :
    contractLeft φ (c • ψ) = c • contractLeft φ ψ := by
  ext y
  simp only [contractLeft_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

@[simp]
theorem contractLeft_smul_left {ι κ : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ)
    (φ : QubitHilbert ι) (ψ : QubitHilbert (ι ⊕ κ)) :
    contractLeft (c • φ) ψ = star c • contractLeft φ ψ := by
  ext y
  simp only [contractLeft_apply, PiLp.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

theorem contractLeft_add_right {ι κ : Type*} [Fintype ι] [DecidableEq ι] (φ : QubitHilbert ι)
    (ψ₁ ψ₂ : QubitHilbert (ι ⊕ κ)) :
    contractLeft φ (ψ₁ + ψ₂) = contractLeft φ ψ₁ + contractLeft φ ψ₂ := by
  ext y
  simp only [contractLeft_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem contractLeft_add_left {ι κ : Type*} [Fintype ι] [DecidableEq ι] (φ₁ φ₂ : QubitHilbert ι)
    (ψ : QubitHilbert (ι ⊕ κ)) :
    contractLeft (φ₁ + φ₂) ψ = contractLeft φ₁ ψ + contractLeft φ₂ ψ := by
  ext y
  simp only [contractLeft_apply, PiLp.add_apply, star_add, add_mul, Finset.sum_add_distrib]

theorem contractLeft_sum_right {ι κ α : Type*} [Fintype ι] [DecidableEq ι] (φ : QubitHilbert ι)
    (s : Finset α) (f : α → QubitHilbert (ι ⊕ κ)) :
    contractLeft φ (∑ a ∈ s, f a) = ∑ a ∈ s, contractLeft φ (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, contractLeft_add_right, ih]

theorem contractLeft_sum_left {ι κ α : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α)
    (g : α → QubitHilbert ι) (ψ : QubitHilbert (ι ⊕ κ)) :
    contractLeft (∑ a ∈ s, g a) ψ = ∑ a ∈ s, contractLeft (g a) ψ := by
  classical
  induction s using Finset.induction with
  | empty => ext y; simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, contractLeft_add_left, ih]

@[simp]
theorem contractLeft_tensorProd {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (φ ψ₁ : QubitHilbert ι) (ψ₂ : QubitHilbert κ) :
    contractLeft φ (tensorProd ψ₁ ψ₂) = ⟪φ, ψ₁⟫_ℂ • ψ₂ := by
  ext y
  simp only [contractLeft_apply, tensorProd_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : Sum.elim x y ∘ Sum.inl = x := funext fun _ ↦ rfl
  have h2 : Sum.elim x y ∘ Sum.inr = y := funext fun _ ↦ rfl
  rw [h1, h2, Complex.star_def]
  ring

end BasisAndTensor

/-! ### 2. Stabilizer states, Clifford unitaries, and stabilizer rank -/

section StabilizerDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An `ι`-qubit state `ψ` is a **stabilizer state** if it is a unit vector lying in the
1-dimensional code subspace (`numLogicalQubits = 0`) of some stabilizer code `C : StabilizerCode ι`.
-/
def IsStabilizerState (ψ : QubitHilbert ι) : Prop :=
  ‖ψ‖ = 1 ∧ ∃ C : StabilizerCode ι, C.numLogicalQubits = 0 ∧ ψ ∈ C.codeSubspace

/-- Characterization of `IsStabilizerState`. -/
theorem isStabilizerState_iff {ψ : QubitHilbert ι} :
    IsStabilizerState ψ ↔
      ‖ψ‖ = 1 ∧ ∃ C : StabilizerCode ι, C.numLogicalQubits = 0 ∧ ψ ∈ C.codeSubspace := by
  exact Iff.rfl

/-- Every stabilizer state has unit norm. -/
theorem IsStabilizerState.norm_eq_one {ψ : QubitHilbert ι} (hψ : IsStabilizerState ψ) :
    ‖ψ‖ = 1 :=
  (isStabilizerState_iff.mp hψ).1

/-- Every stabilizer state is nonzero. -/
theorem IsStabilizerState.ne_zero {ψ : QubitHilbert ι} (hψ : IsStabilizerState ψ) :
    ψ ≠ 0 := by
  intro h0
  have hn := hψ.norm_eq_one
  rw [h0, norm_zero] at hn
  norm_num at hn

/-- A matrix `U` on computational basis `ι → ZMod 2` is a **Clifford unitary** if it is unitary
and normalizes the multi-qubit Pauli group `PauliOp ι`. -/
def IsCliffordUnitary (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ ∧
    ∀ P : PauliOp ι, ∃ Q : PauliOp ι, U * P.toMatrix * U.conjTranspose = Q.toMatrix

/-- Characterization of `IsCliffordUnitary`. -/
theorem isCliffordUnitary_iff {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} :
    IsCliffordUnitary U ↔
      U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ ∧
        ∀ P : PauliOp ι, ∃ Q : PauliOp ι, U * P.toMatrix * U.conjTranspose = Q.toMatrix := by
  exact Iff.rfl

/-- Every Clifford unitary belongs to the unitary group. -/
theorem IsCliffordUnitary.mem_unitaryGroup {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : IsCliffordUnitary U) :
    U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ :=
  (isCliffordUnitary_iff.mp hU).1

/-- Every Clifford unitary conjugates each Pauli operator to a Pauli operator. -/
theorem IsCliffordUnitary.conj_pauli {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : IsCliffordUnitary U) (P : PauliOp ι) :
    ∃ Q : PauliOp ι, U * P.toMatrix * U.conjTranspose = Q.toMatrix :=
  (isCliffordUnitary_iff.mp hU).2 P

/-- The **stabilizer rank** `χ(ψ)` (Eq. (1) in `arXiv:2106.07740`): the minimum integer `k` such
that `ψ` can be written as a `ℂ`-linear combination of `k` stabilizer states. -/
def stabilizerRank (ψ : QubitHilbert ι) : ℕ :=
  sInf {k : ℕ | ∃ (Φ : Fin k → QubitHilbert ι) (c : Fin k → ℂ),
    (∀ i, IsStabilizerState (Φ i)) ∧ ψ = ∑ i, c i • Φ i}

/-- Characterization of `stabilizerRank` as `sInf` of decomposition lengths. -/
theorem stabilizerRank_eq_sInf (ψ : QubitHilbert ι) :
    stabilizerRank ψ =
      sInf {k : ℕ | ∃ (Φ : Fin k → QubitHilbert ι) (c : Fin k → ℂ),
        (∀ i, IsStabilizerState (Φ i)) ∧ ψ = ∑ i, c i • Φ i} := by
  rfl

theorem stabilizerRank_le_of_decomp {ψ : QubitHilbert ι} {k : ℕ}
    (Φ : Fin k → QubitHilbert ι) (c : Fin k → ℂ)
    (hΦ : ∀ i, IsStabilizerState (Φ i)) (hψ : ψ = ∑ i, c i • Φ i) :
    stabilizerRank ψ ≤ k :=
  Nat.sInf_le ⟨Φ, c, hΦ, hψ⟩

@[simp]
theorem stabilizerRank_zero : stabilizerRank (0 : QubitHilbert ι) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  exact stabilizerRank_le_of_decomp Fin.elim0 Fin.elim0 (fun i ↦ i.elim0) (by simp)

/-- Unsigned Hermitian multi-qubit Pauli operator `ofLocalFactors 0 f = ⨂_q σ_{f q}` with
`σ_{(0,0)} = I, σ_{(1,0)} = X, σ_{(0,1)} = Z, σ_{(1,1)} = Y`. -/
def hermitianPauli (f : ι → ZMod 2 × ZMod 2) : PauliOp ι :=
  PauliOp.ofLocalFactors 0 f

omit [DecidableEq ι] in
/-- Equation lemma for `hermitianPauli`. -/
theorem hermitianPauli_eq (f : ι → ZMod 2 × ZMod 2) :
    hermitianPauli f = PauliOp.ofLocalFactors 0 f := by rfl

/-- Pauli expectation value `⟨ψ | P_f | ψ⟩` for an unsigned Hermitian Pauli `P_f`. -/
def pauliExpectation (ψ : QubitHilbert ι) (f : ι → ZMod 2 × ZMod 2) : ℂ :=
  ⟪ψ, (hermitianPauli f).toLin ψ⟫_ℂ

/-- Equation lemma for `pauliExpectation`. -/
theorem pauliExpectation_eq (ψ : QubitHilbert ι) (f : ι → ZMod 2 × ZMod 2) :
    pauliExpectation ψ f = ⟪ψ, (hermitianPauli f).toLin ψ⟫_ℂ := by rfl

/-- Multiset of absolute Pauli expectation values `{|⟨ψ | P | ψ⟩| : P ∈ P_ι}` (Clifford-invariant
Pauli spectrum magnitude multiset). -/
def absPauliSpectrum (ψ : QubitHilbert ι) : Multiset ℝ :=
  Finset.univ.val.map fun f : ι → ZMod 2 × ZMod 2 ↦ ‖pauliExpectation ψ f‖

/-- Equation lemma for `absPauliSpectrum`. -/
theorem absPauliSpectrum_eq (ψ : QubitHilbert ι) :
    absPauliSpectrum ψ =
      Finset.univ.val.map fun f : ι → ZMod 2 × ZMod 2 ↦ ‖pauliExpectation ψ f‖ := by rfl

end StabilizerDefs

/-! ### 3. Magic states, cat states, equatorial states, and magic code states -/

section ConcreteStates

/-- Single-qubit magic state `|T⟩ = 2^{-1/2}(|0⟩ + e^{iπ/4}|1⟩)`. -/
def magicT : QubitHilbert (Fin 1) :=
  mkQubit ((Real.sqrt 2 : ℂ)⁻¹)
    ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi / 4))

/-- Orthogonal single-qubit magic state `|T^⊥⟩ = Z|T⟩ = 2^{-1/2}(|0⟩ - e^{iπ/4}|1⟩)`. -/
def magicTPerp : QubitHilbert (Fin 1) :=
  mkQubit ((Real.sqrt 2 : ℂ)⁻¹)
    (-((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi / 4)))

/-- `m`-qubit magic cat state `|cat_m⟩ = 2^{-1/2}(|T⟩^{⊗ m} + |T^⊥⟩^{⊗ m})` (Eq. (3)). -/
def magicCat (m : ℕ) : QubitHilbert (Fin m) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (tensorPow magicT m + tensorPow magicTPerp m)

/-- The angle `β = arccos(1 / √3) / 2 ∈ [0, π]` defining the face magic state `|F⟩`. -/
def magicFBeta : ℝ :=
  Real.arccos (1 / Real.sqrt 3) / 2

theorem magicFBeta_nonneg : 0 ≤ magicFBeta := by
  unfold magicFBeta
  linarith [Real.arccos_nonneg (1 / Real.sqrt 3)]

theorem magicFBeta_le_pi : magicFBeta ≤ Real.pi := by
  unfold magicFBeta
  linarith [Real.arccos_le_pi (1 / Real.sqrt 3), Real.pi_pos]

theorem cos_two_mul_magicFBeta : Real.cos (2 * magicFBeta) = 1 / Real.sqrt 3 := by
  unfold magicFBeta
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine Real.cos_arccos ?_ ?_
  · have hpos : (0 : ℝ) ≤ 1 / Real.sqrt 3 := by positivity
    linarith
  · rw [div_le_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)

theorem sin_two_mul_magicFBeta : Real.sin (2 * magicFBeta) = Real.sqrt (2 / 3) := by
  unfold magicFBeta
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_arccos]
  congr 1
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Face magic state `|F⟩ = cos(β)|0⟩ + e^{iπ/4} sin(β)|1⟩` with `cos(2β) = 1/√3`. -/
def magicF : QubitHilbert (Fin 1) :=
  mkQubit (Real.cos magicFBeta : ℂ)
    (Complex.exp (Complex.I * Real.pi / 4) * (Real.sin magicFBeta : ℂ))

/-- Orthogonal face magic state `|F^⊥⟩ = sin(β)|0⟩ - e^{iπ/4} cos(β)|1⟩`. -/
def magicFPerp : QubitHilbert (Fin 1) :=
  mkQubit (Real.sin magicFBeta : ℂ)
    (-(Complex.exp (Complex.I * Real.pi / 4) * (Real.cos magicFBeta : ℂ)))

/-- `m`-qubit magic cat state in the `F`-basis `|cat_m(F)⟩ = 2^{-1/2}(|F⟩^{⊗ m} + |F^⊥⟩^{⊗ m})`. -/
def magicCatF (m : ℕ) : QubitHilbert (Fin m) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (tensorPow magicF m + tensorPow magicFPerp m)

/-- Equatorial single-qubit state `|R_θ⟩ = 2^{-1/2}(|0⟩ + e^{iθ}|1⟩)`. -/
def equatorialState (θ : ℝ) : QubitHilbert (Fin 1) :=
  mkQubit ((Real.sqrt 2 : ℂ)⁻¹)
    ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * θ))

/-- Orthogonal equatorial single-qubit state `|R_θ^⊥⟩ = Z|R_θ⟩ = 2^{-1/2}(|0⟩ - e^{iθ}|1⟩)`. -/
def equatorialStatePerp (θ : ℝ) : QubitHilbert (Fin 1) :=
  mkQubit ((Real.sqrt 2 : ℂ)⁻¹)
    (-((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * θ)))

/-- `m`-qubit equatorial cat state `|cat_m(R_θ)⟩ = 2^{-1/2}(|R_θ⟩^{⊗ m} + |R_θ^⊥⟩^{⊗ m})`. -/
def equatorialCat (θ : ℝ) (m : ℕ) : QubitHilbert (Fin m) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (tensorPow (equatorialState θ) m + tensorPow (equatorialStatePerp θ) m)

/-- `m`-qubit even-weight stabilizer state `|E_m⟩ = 2^{-(m-1)/2} ∑_{|x| even} |x⟩`. -/
def evenWeightState (m : ℕ) : QubitHilbert (Fin m) :=
  WithLp.toLp 2 fun x : Fin m → ZMod 2 ↦
    if Even (hammingNorm x) then ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) else 0

@[simp]
theorem evenWeightState_apply (m : ℕ) (x : Fin m → ZMod 2) :
    (evenWeightState m).ofLp x =
      if Even (hammingNorm x) then ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) else 0 := by rfl

/-- `m`-qubit stabilizer state `|K_m⟩ = (∏_{i < j} CZ_{ij}) |E_m⟩`. -/
def czEvenWeightState (m : ℕ) : QubitHilbert (Fin m) :=
  WithLp.toLp 2 fun x : Fin m → ZMod 2 ↦
    if Even (hammingNorm x) then
      ((-1 : ℂ) ^ (hammingNorm x * (hammingNorm x - 1) / 2)) *
        ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹)
    else 0

@[simp]
theorem czEvenWeightState_apply (m : ℕ) (x : Fin m → ZMod 2) :
    (czEvenWeightState m).ofLp x =
      if Even (hammingNorm x) then
        ((-1 : ℂ) ^ (hammingNorm x * (hammingNorm x - 1) / 2)) *
          ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹)
      else 0 := by rfl

/-- Magic-basis product state `|x̂⟩ = ⨂_i |x̂_i⟩` where `|0̂⟩ = |T⟩` and `|1̂⟩ = |T^⊥⟩`. -/
def magicBasisState {ι : Type*} [Fintype ι] (x : ι → ZMod 2) : QubitHilbert ι :=
  WithLp.toLp 2 fun y ↦ ∏ i : ι, (if x i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ y i)

@[simp]
theorem magicBasisState_apply {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    (magicBasisState x).ofLp y =
      ∏ i : ι, (if x i = 0 then magicT else magicTPerp).ofLp (fun _ ↦ y i) := by rfl

/-- Magic code state `|L̂⟩ = 2^{-k/2} ∑_{x ∈ L} |x̂⟩` associated to a binary linear code `L`. -/
def magicCodeState {ι : Type*} [Fintype ι] (L : TauCeti.LinearCode (ZMod 2) ι) :
    QubitHilbert ι :=
  ((Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) L) : ℂ)⁻¹) •
    ∑ x ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset, magicBasisState x

/-- Equation lemma for `magicCodeState`. -/
theorem magicCodeState_eq {ι : Type*} [Fintype ι] (L : TauCeti.LinearCode (ZMod 2) ι) :
    magicCodeState L =
      ((Real.sqrt ((2 : ℝ) ^ Module.finrank (ZMod 2) L) : ℂ)⁻¹) •
        ∑ x ∈ (Set.toFinite (L : Set (ι → ZMod 2))).toFinset, magicBasisState x := by rfl

/-- Canonical `n`-qubit stabilizer state `|1^a 0^b +^{n-a-b}⟩` from Appendix Lemma 1 (`lem:gen`). -/
def canonicalTwoStabState (n a b : ℕ) : QubitHilbert (Fin n) :=
  WithLp.toLp 2 fun x : Fin n → ZMod 2 ↦
    if (∀ i : Fin n, i.val < a → x i = 1) ∧
        (∀ i : Fin n, a ≤ i.val → i.val < a + b → x i = 0) then
      ((Real.sqrt ((2 : ℝ) ^ (n - a - b)) : ℂ)⁻¹)
    else 0

@[simp]
theorem canonicalTwoStabState_apply (n a b : ℕ) (x : Fin n → ZMod 2) :
    (canonicalTwoStabState n a b).ofLp x =
      if (∀ i : Fin n, i.val < a → x i = 1) ∧
          (∀ i : Fin n, a ≤ i.val → i.val < a + b → x i = 0) then
        ((Real.sqrt ((2 : ℝ) ^ (n - a - b)) : ℂ)⁻¹)
      else 0 := by rfl

/-- Equation lemma for `magicT`. -/
theorem magicT_eq :
    magicT = mkQubit ((Real.sqrt 2 : ℂ)⁻¹)
      ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi / 4)) := by rfl

/-- Equation lemma for `magicTPerp`. -/
theorem magicTPerp_eq :
    magicTPerp = mkQubit ((Real.sqrt 2 : ℂ)⁻¹)
      (-((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi / 4))) := by rfl

/-- Equation lemma for `magicCat`. -/
theorem magicCat_eq (m : ℕ) :
    magicCat m = ((Real.sqrt 2 : ℂ)⁻¹) • (tensorPow magicT m + tensorPow magicTPerp m) := by rfl

/-- Equation lemma for `magicF`. -/
theorem magicF_eq :
    magicF = mkQubit (Real.cos magicFBeta : ℂ)
      (Complex.exp (Complex.I * Real.pi / 4) * (Real.sin magicFBeta : ℂ)) := by rfl

/-- Equation lemma for `magicFPerp`. -/
theorem magicFPerp_eq :
    magicFPerp = mkQubit (Real.sin magicFBeta : ℂ)
      (-(Complex.exp (Complex.I * Real.pi / 4) * (Real.cos magicFBeta : ℂ))) := by rfl

/-- Equation lemma for `magicCatF`. -/
theorem magicCatF_eq (m : ℕ) :
    magicCatF m = ((Real.sqrt 2 : ℂ)⁻¹) • (tensorPow magicF m + tensorPow magicFPerp m) := by rfl

/-- Equation lemma for `equatorialState`. -/
theorem equatorialState_eq (θ : ℝ) :
    equatorialState θ = mkQubit ((Real.sqrt 2 : ℂ)⁻¹)
      ((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * θ)) := by rfl

/-- Equation lemma for `equatorialStatePerp`. -/
theorem equatorialStatePerp_eq (θ : ℝ) :
    equatorialStatePerp θ = mkQubit ((Real.sqrt 2 : ℂ)⁻¹)
      (-((Real.sqrt 2 : ℂ)⁻¹ * Complex.exp (Complex.I * θ))) := by rfl

/-- Equation lemma for `equatorialCat`. -/
theorem equatorialCat_eq (θ : ℝ) (m : ℕ) :
    equatorialCat θ m = ((Real.sqrt 2 : ℂ)⁻¹) •
      (tensorPow (equatorialState θ) m + tensorPow (equatorialStatePerp θ) m) := by rfl

/-- Equation lemma for `ketPlus`. -/
theorem ketPlus_eq :
    ketPlus = mkQubit ((Real.sqrt 2 : ℂ)⁻¹) ((Real.sqrt 2 : ℂ)⁻¹) := by rfl

/-! ### 4. Basic norm and orthogonality properties of concrete single-qubit states -/

private lemma norm_exp_I_mul_real (θ : ℝ) : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_pi_div_four : ‖Complex.exp (Complex.I * Real.pi / 4)‖ = 1 := by
  have h : Complex.I * Real.pi / 4 = Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, norm_exp_I_mul_real]

@[simp]
theorem norm_equatorialState (θ : ℝ) : ‖equatorialState θ‖ = 1 := by
  have hsq : ‖equatorialState θ‖ ^ 2 = 1 := by
    rw [equatorialState, norm_sq_mkQubit, norm_mul, norm_exp_I_mul_real, mul_one]
    have h2 : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    linarith
  nlinarith [norm_nonneg (equatorialState θ)]

@[simp]
theorem norm_equatorialStatePerp (θ : ℝ) : ‖equatorialStatePerp θ‖ = 1 := by
  have hsq : ‖equatorialStatePerp θ‖ ^ 2 = 1 := by
    rw [equatorialStatePerp, norm_sq_mkQubit, norm_neg, norm_mul, norm_exp_I_mul_real, mul_one]
    have h2 : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    linarith
  nlinarith [norm_nonneg (equatorialStatePerp θ)]

theorem magicT_eq_equatorialState : magicT = equatorialState (Real.pi / 4) := by
  ext x
  simp only [magicT, equatorialState, mkQubit_apply]
  split_ifs
  · rfl
  · congr 1; push_cast; ring_nf

theorem magicTPerp_eq_equatorialStatePerp : magicTPerp = equatorialStatePerp (Real.pi / 4) := by
  ext x
  simp only [magicTPerp, equatorialStatePerp, mkQubit_apply]
  split_ifs
  · rfl
  · congr 2; push_cast; ring_nf

@[simp]
theorem norm_magicT : ‖magicT‖ = 1 := by
  rw [magicT_eq_equatorialState, norm_equatorialState]

@[simp]
theorem norm_magicTPerp : ‖magicTPerp‖ = 1 := by
  rw [magicTPerp_eq_equatorialStatePerp, norm_equatorialStatePerp]

@[simp]
theorem inner_equatorialState_perp (θ : ℝ) :
    ⟪equatorialState θ, equatorialStatePerp θ⟫_ℂ = 0 := by
  rw [equatorialState, equatorialStatePerp, inner_mkQubit]
  have h1 : star (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  calc
    star ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) +
        star (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (Complex.I * θ)) *
          -(((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (Complex.I * θ))
      = star ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
          (1 - star (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)) := by
        rw [star_mul']; ring
    _ = 0 := by rw [h1, sub_self, mul_zero]

@[simp]
theorem inner_magicT_perp : ⟪magicT, magicTPerp⟫_ℂ = 0 := by
  rw [magicT_eq_equatorialState, magicTPerp_eq_equatorialStatePerp, inner_equatorialState_perp]

@[simp]
theorem norm_magicF : ‖magicF‖ = 1 := by
  have hsq : ‖magicF‖ ^ 2 = 1 := by
    rw [magicF, norm_sq_mkQubit, norm_mul, norm_exp_I_pi_div_four, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq magicFBeta
  nlinarith [norm_nonneg magicF]

@[simp]
theorem norm_magicFPerp : ‖magicFPerp‖ = 1 := by
  have hsq : ‖magicFPerp‖ ^ 2 = 1 := by
    rw [magicFPerp, norm_sq_mkQubit, norm_neg, norm_mul, norm_exp_I_pi_div_four, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.sin_sq_add_cos_sq magicFBeta
  nlinarith [norm_nonneg magicFPerp]

@[simp]
theorem inner_magicF_perp : ⟪magicF, magicFPerp⟫_ℂ = 0 := by
  rw [magicF, magicFPerp, inner_mkQubit]
  have h1 : star (Complex.exp (Complex.I * Real.pi / 4)) *
      Complex.exp (Complex.I * Real.pi / 4) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    have hc : starRingEnd ℂ (Complex.I * Real.pi / 4) = -(Complex.I * Real.pi / 4) := by
      simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
    rw [hc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  simp only [Complex.star_def, Complex.conj_ofReal, map_mul]
  calc
    (Real.cos magicFBeta : ℂ) * (Real.sin magicFBeta : ℂ) +
        starRingEnd ℂ (Complex.exp (Complex.I * Real.pi / 4)) * (Real.sin magicFBeta : ℂ) *
          -(Complex.exp (Complex.I * Real.pi / 4) * (Real.cos magicFBeta : ℂ))
      = (Real.cos magicFBeta : ℂ) * (Real.sin magicFBeta : ℂ) *
          (1 - star (Complex.exp (Complex.I * Real.pi / 4)) *
            Complex.exp (Complex.I * Real.pi / 4)) := by
        rw [Complex.star_def]; ring
    _ = 0 := by rw [h1, sub_self, mul_zero]

/-- For `m ≥ 1`, any orthonormal pair `v, w` yields a unit-norm cat state
`2^{-1/2}(v^{⊗ m} + w^{⊗ m})`. -/
theorem norm_cat_of_orthonormal {v w : QubitHilbert (Fin 1)} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪v, w⟫_ℂ = 0) {m : ℕ} (hm : 1 ≤ m) :
    ‖((Real.sqrt 2 : ℂ)⁻¹) • (tensorPow v m + tensorPow w m)‖ = 1 := by
  have horth : ⟪tensorPow v m, tensorPow w m⟫_ℂ = 0 := by
    rw [inner_tensorPow, hvw, zero_pow (by omega)]
  have hsq : ‖tensorPow v m + tensorPow w m‖ ^ 2 = 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      ← sq, ← sq, norm_tensorPow, norm_tensorPow, hv, hw, one_pow, one_pow]
    norm_num
  have hnorm : ‖tensorPow v m + tensorPow w m‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [norm_smul, hnorm, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

@[simp]
theorem norm_magicCat {m : ℕ} (hm : 1 ≤ m) : ‖magicCat m‖ = 1 :=
  norm_cat_of_orthonormal norm_magicT norm_magicTPerp inner_magicT_perp hm

@[simp]
theorem norm_magicCatF {m : ℕ} (hm : 1 ≤ m) : ‖magicCatF m‖ = 1 :=
  norm_cat_of_orthonormal norm_magicF norm_magicFPerp inner_magicF_perp hm

@[simp]
theorem norm_equatorialCat (θ : ℝ) {m : ℕ} (hm : 1 ≤ m) : ‖equatorialCat θ m‖ = 1 :=
  norm_cat_of_orthonormal (norm_equatorialState θ) (norm_equatorialStatePerp θ)
    (inner_equatorialState_perp θ) hm

end ConcreteStates

end Papers.arxiv_2106_07740
