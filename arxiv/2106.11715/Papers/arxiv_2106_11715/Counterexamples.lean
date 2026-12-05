/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baseilhac, "Freidel-Maillet type
   presentations of $U_q(sl_2)$", arXiv:2106.11715, https://arxiv.org/abs/2106.11715, DOI:
   https://doi.org/10.1016/j.nuclphysb.2022.115682. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2106_11715.FreidelMailletBorel
public import Papers.arxiv_2106_11715.IntertwinersAndKMatrices
public import Papers.arxiv_2106_11715.SpectralDecomposition

import Mathlib.Tactic

/-!
# Concrete Counterexamples and Joint Non-Vacuity Witnesses over $\mathbb{C}(q)$

This module verifies that all standing parameter assumptions of Pascal Baseilhac,
*Freidel--Maillet type presentations of $U_q(sl_2)$* (`arXiv:2106.11715v2`, Notation 1.1 at
`main.tex` line 502) hold jointly on the rational function field
$\mathbb{C}(q)$ (`RatFunc ℂ`, `q = RatFunc.X`, `u = 2`, `v = 3`), constructs parameter-free
genuine-carrier counterexamples for every compiled-source discrepancy documented in
`README.md#formalization-notes`,
and provides joint non-vacuity, nontriviality, and non-commutativity witnesses across all
algebras and representations formalized in the paper.

## Main declarations

* `ratFunc_standing_hypotheses`: joint verification of `Infinite (RatFunc ℂ)`,
  `CharZero (RatFunc ℂ)`, `Transcendental ℂ RatFunc.X`, `(2 : RatFunc ℂ) ≠ 0`, `q ≠ 0`, `q ≠ 1`,
  `q ^ 2 ≠ 1`, `q - q⁻¹ ≠ 0`, `u ≠ 0`, and `u ^ 2 ≠ 1` on `𝕜 = RatFunc ℂ`.
* `chevalleyToUqGl2Quot_ratFunc_strict_subalgebra`: `main.tex:634` (`(2.19)`).
* `rMatrix21Inv_kChevPlus_ne_literal_rhs_ratFunc`,
  `rMatrix21Inv_kChevMinus_ne_literal_rhs_ratFunc`: `main.tex:1130--1132` (`(3.40)`).
* `not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral_ratFunc`:
  `main.tex:1225` (Remark 3.9, `(3.51)`).
* `qDetLax_ne_literal_ratFunc`: `main.tex:1519` (`(4.6)`).
* `spectralAlg_relations_4_7_to_4_9_not_imply_4_10_ratFunc`,
  `spectralAlg_relations_4_8_to_4_10_not_imply_4_7_ratFunc`: `main.tex:1542--1543`
  (unconditional redundancy remark after `(4.10)`).
* `specPhiChev_sklyaninGamma_ne_literal_ratFunc`, `sklyaninGamma_ne_literal_ratFunc`:
  `main.tex:1609` (`(4.14)`).
* `kDressedSpectralQuot_ne_mapMatrix_kEqSpectral_ratFunc`,
  `mapMatrix_kEqSpectral_eq_shift_conj_kDressedSpectralQuot_ratFunc`,
  `lZeroSpectralQuot_mul_kZeroUnit_mul_laxAsymQuot_eq_mapMatrix_kEqSpectral_ratFunc`:
  `main.tex:1777` (`(4.27)`) and both exact repairs.
* `similMatrix_conj_rMatrixNonSymm_ne_rMatrixSpectral_ratFunc`,
  `laxNSQuot_ne_literal_formula_ratFunc`, `kChevNS_ne_decomp_ratFunc`:
  `main.tex:1794` (`(4.29)`), `main.tex:1801`, and `main.tex:1805--1815`
  (`(4.30)`--`(4.31)`) together with exact gauge repairs.
* `ratFunc_algebras_nontrivial_and_noncommutative`, `ratFunc_joint_main_theorems`: joint
  non-degeneracy, non-commutativity, and instantiation of the main presentations, ladder
  representations, and spectral Freidel--Maillet theorems over `RatFunc ℂ`.
-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2106_11715

open QuantumGroup QuantumGroup.UqGl2

/-! ### 1. Standing assumptions on $\mathbb{C}(q)$ -/

section RatFuncStandingHypotheses

private lemma ratFunc_charZero : CharZero (RatFunc ℂ) :=
  RatFunc.C.charZero

private lemma ratFunc_infinite : Infinite (RatFunc ℂ) :=
  Infinite.of_injective RatFunc.C RatFunc.C_injective

private lemma ratFunc_X_pow_ne_C {n : ℕ} (hn : n ≠ 0) (c : ℂ) :
    (RatFunc.X : RatFunc ℂ) ^ n ≠ RatFunc.C c := by
  intro h
  have haeval : Polynomial.aeval (RatFunc.X : RatFunc ℂ)
      (Polynomial.X ^ n - Polynomial.C c) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      RatFunc.algebraMap_eq_C]
    exact sub_eq_zero.mpr h
  have hpoly : (Polynomial.X ^ n - Polynomial.C c : Polynomial ℂ) = 0 :=
    (transcendental_iff.mp (RatFunc.transcendental_X (K := ℂ))) _ haeval
  have hdeg : (Polynomial.X ^ n - Polynomial.C c : Polynomial ℂ).natDegree = n :=
    Polynomial.natDegree_X_pow_sub_C c
  rw [hpoly, Polynomial.natDegree_zero] at hdeg
  exact hn hdeg.symm

private lemma ratFunc_X_ne_one : (RatFunc.X : RatFunc ℂ) ≠ 1 := by
  simpa using ratFunc_X_pow_ne_C one_ne_zero 1

private lemma ratFunc_X_sq_ne_one : (RatFunc.X : RatFunc ℂ) ^ 2 ≠ 1 := by
  simpa using ratFunc_X_pow_ne_C two_ne_zero 1

private lemma ratFunc_X_pow_four_ne_one : (RatFunc.X : RatFunc ℂ) ^ 4 ≠ 1 := by
  simpa using ratFunc_X_pow_ne_C (by decide) 1

/-- `RatFunc.X - (RatFunc.X)⁻¹ ≠ 0` in `RatFunc ℂ`. -/
theorem ratFunc_X_sub_inv_ne_zero : (RatFunc.X : RatFunc ℂ) - (RatFunc.X : RatFunc ℂ)⁻¹ ≠ 0 := by
  intro h
  apply ratFunc_X_sq_ne_one
  have hq : (RatFunc.X : RatFunc ℂ) = (RatFunc.X : RatFunc ℂ)⁻¹ := sub_eq_zero.mp h
  calc
    (RatFunc.X : RatFunc ℂ) ^ 2 = RatFunc.X * RatFunc.X := sq _
    _ = RatFunc.X * RatFunc.X⁻¹ := by nth_rw 2 [hq]
    _ = 1 := mul_inv_cancel₀ RatFunc.X_ne_zero

/-- `(RatFunc.X ^ 2) - (RatFunc.X ^ 2)⁻¹ ≠ 0` in `RatFunc ℂ`. -/
theorem ratFunc_X_sq_sub_inv_ne_zero :
    (RatFunc.X : RatFunc ℂ) ^ 2 - ((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ ≠ 0 := by
  intro h
  apply ratFunc_X_pow_four_ne_one
  have hq : (RatFunc.X : RatFunc ℂ) ^ 2 = ((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ := sub_eq_zero.mp h
  have hq2 : (RatFunc.X : RatFunc ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 RatFunc.X_ne_zero
  calc
    (RatFunc.X : RatFunc ℂ) ^ 4 = (RatFunc.X : RatFunc ℂ) ^ 2 * (RatFunc.X : RatFunc ℂ) ^ 2 := by
      ring
    _ = (RatFunc.X : RatFunc ℂ) ^ 2 * ((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ := by nth_rw 2 [hq]
    _ = 1 := mul_inv_cancel₀ hq2

private lemma ratFunc_two_ne_zero : (2 : RatFunc ℂ) ≠ 0 := by
  intro h
  simp at h

private lemma ratFunc_three_ne_zero : (3 : RatFunc ℂ) ≠ 0 := by
  intro h
  simp at h

private lemma ratFunc_two_sq_ne_one : (2 : RatFunc ℂ) ^ 2 ≠ 1 := by
  intro h
  have h' : RatFunc.C ((2 : ℂ) ^ 2) = RatFunc.C 1 := by
    simpa [map_pow, map_ofNat] using h
  have h4 : (2 : ℂ) ^ 2 = 1 := RatFunc.C_injective h'
  norm_num at h4

/-- All standing assumptions on the ground field and generic parameters hold jointly on
`RatFunc ℂ` with `q = RatFunc.X` and `u = 2`. -/
theorem ratFunc_standing_hypotheses :
    let q : RatFunc ℂ := RatFunc.X
    let u : RatFunc ℂ := 2
    Infinite (RatFunc ℂ) ∧ CharZero (RatFunc ℂ) ∧ Transcendental ℂ q ∧
      (2 : RatFunc ℂ) ≠ 0 ∧ q ≠ 0 ∧ q ≠ 1 ∧ q ^ 2 ≠ 1 ∧ q - q⁻¹ ≠ 0 ∧
      u ≠ 0 ∧ u ^ 2 ≠ 1 :=
  ⟨ratFunc_infinite, ratFunc_charZero, RatFunc.transcendental_X, ratFunc_two_ne_zero,
    RatFunc.X_ne_zero, ratFunc_X_ne_one, ratFunc_X_sq_ne_one, ratFunc_X_sub_inv_ne_zero,
    ratFunc_two_ne_zero, ratFunc_two_sq_ne_one⟩

end RatFuncStandingHypotheses

/-! ### 2. Concrete genuine-carrier counterexamples over $\mathbb{C}(q)$ -/

section ConcreteCounterexamples

/-- Concrete witness over `RatFunc ℂ` with `q = RatFunc.X` that `chevalleyToUqGl2Quot q` is an
injective embedding whose image strictly omits the Cartan square-root generator `K₁`. -/
theorem chevalleyToUqGl2Quot_ratFunc_strict_subalgebra :
    let q : RatFunc ℂ := RatFunc.X
    Function.Injective (chevalleyToUqGl2Quot (𝕜 := RatFunc ℂ) q) ∧
      UqGl2.quotMk q (UqGl2.k₁ q) ∉
        (chevalleyToUqGl2Quot (𝕜 := RatFunc ℂ) q :
          Chevalley (RatFunc ℂ) q →ₐ[RatFunc ℂ] UqGl2Quot (RatFunc ℂ) q).range :=
  ⟨chevalleyToUqGl2Quot_injective _,
    quotMk_k₁_notMem_range_chevalleyToUqGl2Quot ratFunc_two_ne_zero⟩

private lemma rMatrix21Inv_ne_literal_rhs_ratFunc_of_entry
    {K : Matrix (Fin 2) (Fin 2) (Chevalley (RatFunc ℂ) RatFunc.X)}
    (hK : K 0 0 = chevK (RatFunc.X : RatFunc ℂ) ∨ K 0 0 = 1) :
    let q : RatFunc ℂ := RatFunc.X
    let R21Inv := (algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (rMatrix21 q)⁻¹
    let R0 := (algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (rZero q)
    R21Inv * leg1 K * R0 * leg2 K ≠
      leg2 (kChevPlus q) * R0 * leg1 (kChevMinus q) * R21Inv := by
  intro q R21Inv R0 h
  have hq : q ≠ 0 := RatFunc.X_ne_zero
  have hqd : q - q⁻¹ ≠ 0 := ratFunc_X_sub_inv_ne_zero
  have hentry := congrArg (fun x ↦ chevalleyLadderRep hq hqd 1 x 0 0)
    (congrFun (congrFun h (0, 0)) (0, 0))
  rcases hK with h0 | h0
  · change K 0 0 = chevK q at h0
    simp only [R21Inv, R0, rMatrix21_inv_eq hq, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, RingHom.mapMatrix_apply, Matrix.map_apply, permMatrix_apply,
      rMatrixInv_apply, rMatrix_apply, rZero_apply, leg1_apply, leg2_apply, Prod.mk.injEq,
      Prod.swap_prod_mk, Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      ↓reduceIte, h0, kChevPlus_00, kChevMinus_00, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, smul_zero,
      zero_smul] at hentry
    simp only [map_smul, map_mul, chevalleyLadderRep_one_k hq hqd, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, one_mul]
      at hentry
    have hq1 : q = 1 := by
      have h' : q⁻¹ * (q * q) = q⁻¹ * q := hentry
      rwa [← mul_assoc, inv_mul_cancel₀ hq, one_mul] at h'
    exact ratFunc_X_ne_one hq1
  · simp only [R21Inv, R0, rMatrix21_inv_eq hq, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, RingHom.mapMatrix_apply, Matrix.map_apply, permMatrix_apply,
      rMatrixInv_apply, rMatrix_apply, rZero_apply, leg1_apply, leg2_apply, Prod.mk.injEq,
      Prod.swap_prod_mk, Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      ↓reduceIte, h0, kChevPlus_00, kChevMinus_00, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add, smul_zero,
      zero_smul] at hentry
    simp only [map_smul, map_one, chevalleyLadderRep_one_k hq hqd, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, smul_eq_mul,
      mul_one] at hentry
    have hq1 : q = 1 := by
      have h' : q⁻¹ = q⁻¹ * q := by simpa only [one_mul] using hentry
      rw [inv_mul_cancel₀ hq] at h'
      exact inv_eq_one.mp h'
    exact ratFunc_X_ne_one hq1

/-- Concrete counterexample over `Chevalley (RatFunc ℂ) RatFunc.X` distinguishing the diagonal
positive `R21⁻¹` Freidel--Maillet right-hand side from the mixed printed product, alongside the
verified diagonal equation. -/
theorem rMatrix21Inv_kChevPlus_ne_literal_rhs_ratFunc :
    let q : RatFunc ℂ := RatFunc.X
    let R21Inv := (algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (rMatrix21 q)⁻¹
    let R0 := (algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (rZero q)
    R21Inv * leg1 (kChevPlus q) * R0 * leg2 (kChevPlus q) ≠
        leg2 (kChevPlus q) * R0 * leg1 (kChevMinus q) * R21Inv ∧
      IsFreidelMailletPair R21Inv R0 (kChevPlus q) (kChevPlus q) :=
  ⟨rMatrix21Inv_ne_literal_rhs_ratFunc_of_entry (Or.inl rfl),
    isFreidelMailletPair_rMatrix21Inv_kChevPlus RatFunc.X_ne_zero⟩

/-- Concrete counterexample over `Chevalley (RatFunc ℂ) RatFunc.X` distinguishing the diagonal
negative `R21⁻¹` Freidel--Maillet right-hand side from the mixed printed product, alongside the
verified diagonal equation. -/
theorem rMatrix21Inv_kChevMinus_ne_literal_rhs_ratFunc :
    let q : RatFunc ℂ := RatFunc.X
    let R21Inv := (algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (rMatrix21 q)⁻¹
    let R0 := (algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (rZero q)
    R21Inv * leg1 (kChevMinus q) * R0 * leg2 (kChevMinus q) ≠
        leg2 (kChevPlus q) * R0 * leg1 (kChevMinus q) * R21Inv ∧
      IsFreidelMailletPair R21Inv R0 (kChevMinus q) (kChevMinus q) :=
  ⟨rMatrix21Inv_ne_literal_rhs_ratFunc_of_entry (Or.inr rfl),
    isFreidelMailletPair_rMatrix21Inv_kChevMinus RatFunc.X_ne_zero⟩

/-- Concrete counterexample over `Chevalley (RatFunc ℂ) RatFunc.X` disproving the literal
modified negative Chevalley $K$-operator `kChevMinusBisLiteral` with `(1, 0)` entry
`-(q * (q - q⁻¹)) • (K * E)` against the repaired pair `(kChevPlusBis, kChevMinusBis)`. -/
theorem not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral_ratFunc :
    let q : RatFunc ℂ := RatFunc.X
    ¬ IsFreidelMailletPair
        ((algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (rMatrix q))
        ((algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (rZeroInv q))
        (kChevPlusBis q) (kChevMinusBisLiteral q) ∧
      IsFreidelMailletPair
        ((algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (rMatrix q))
        ((algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (rZeroInv q))
        (kChevPlusBis q) (kChevMinusBis q) :=
  ⟨not_isFreidelMailletPair_kChevPlusBis_kChevMinusBisLiteral
      RatFunc.X_ne_zero ratFunc_X_sub_inv_ne_zero,
    (isFreidelMaillet_kChevBis RatFunc.X_ne_zero ratFunc_X_sub_inv_ne_zero).2.2⟩

/-- Concrete counterexample over `UqGl2Quot (RatFunc ℂ) RatFunc.X` at `u = 2` showing that
`qDetLax q u` is distinct from the literal printed formula having `q⁻¹ * u ^ 2` in place of
`q⁻¹ * u⁻¹ ^ 2`. -/
theorem qDetLax_ne_literal_ratFunc :
    let q : RatFunc ℂ := RatFunc.X
    let u : RatFunc ℂ := 2
    qDetLax q u ≠ (q * u ^ 2 + q⁻¹ * u ^ 2) • (1 : UqGl2Quot (RatFunc ℂ) q) -
      (q - q⁻¹) ^ 2 • chevalleyToUqGl2Quot q (chevCasimir q) := by
  intro q u heq
  rw [qDetLax_eq_casimir RatFunc.X_ne_zero ratFunc_X_sub_inv_ne_zero
    ratFunc_two_ne_zero ratFunc_two_ne_zero] at heq
  have h1 : (q * u ^ 2 + q⁻¹ * u⁻¹ ^ 2) • (1 : UqGl2Quot (RatFunc ℂ) q) =
      (q * u ^ 2 + q⁻¹ * u ^ 2) • (1 : UqGl2Quot (RatFunc ℂ) q) := sub_left_inj.mp heq
  have hev := congrArg (evalQuotChar q) h1
  simp only [map_smul, map_one, smul_eq_mul, mul_one] at hev
  have hu2 : u⁻¹ ^ 2 = u ^ 2 := mul_left_cancel₀ (inv_ne_zero RatFunc.X_ne_zero)
    (add_left_cancel hev)
  have hc : RatFunc.C ((2 : ℂ)⁻¹ ^ 2) = RatFunc.C ((2 : ℂ) ^ 2) := by
    simpa [u, map_inv₀, map_pow, map_ofNat] using hu2
  have hc2 : (2 : ℂ)⁻¹ ^ 2 = (2 : ℂ) ^ 2 := RatFunc.C_injective hc
  norm_num at hc2

/-- Counterexample over `Chevalley (RatFunc ℂ) RatFunc.X` showing that when `kPlus = kMinus = 0`
and `epsPlus = epsMinus = 1`, the first five relations of `SpectralAlg` hold for the non-trivial
quadruple `(K, K⁻¹, (q - q⁻¹) • (F * K), 0)` (`z1 ≠ 0`), while the `[Z₁, Z̃₁]` commutator
relation fails. -/
theorem spectralAlg_relations_4_7_to_4_9_not_imply_4_10_ratFunc :
    let q : RatFunc ℂ := RatFunc.X
    let w0 : Chevalley (RatFunc ℂ) q := chevK q
    let w1 : Chevalley (RatFunc ℂ) q := chevKInv q
    let z1 : Chevalley (RatFunc ℂ) q := (q - q⁻¹) • (chevF q * chevK q)
    let z1t : Chevalley (RatFunc ℂ) q := 0
    (w0 * w1 - w1 * w0 = (0 : RatFunc ℂ) • z1t - (0 : RatFunc ℂ) • z1) ∧
      qComm q w0 z1 = -((0 : RatFunc ℂ) * 1) • 1 ∧
      qComm q z1t w0 = -((0 : RatFunc ℂ) * 1) • 1 ∧
      qComm q w1 z1t = -((0 : RatFunc ℂ) * 1) • 1 ∧
      qComm q z1 w1 = -((0 : RatFunc ℂ) * 1) • 1 ∧
      z1 ≠ 0 ∧
      z1 * z1t - z1t * z1 ≠ (q - q⁻¹) • ((1 : RatFunc ℂ) • w1 - (1 : RatFunc ℂ) • w0) := by
  intro q w0 w1 z1 z1t
  have hq : q ≠ 0 := RatFunc.X_ne_zero
  have hqd : q - q⁻¹ ≠ 0 := ratFunc_X_sub_inv_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [w0, w1]
  · rw [qComm_smul_right, qComm_def, ← mul_assoc, chevK_mul_chevF, smul_mul_assoc, smul_smul,
      sq, ← mul_assoc, mul_inv_cancel₀ hq, one_mul, sub_self, smul_zero]
    simp
  · simp [z1t]
  · simp [z1t]
  · rw [qComm_smul_left, qComm_def, mul_assoc, chevK_mul_chevKInv, mul_one, ← mul_assoc,
      chevKInv_mul_chevF, smul_mul_assoc, mul_assoc, chevKInv_mul_chevK, mul_one, smul_smul,
      sq, ← mul_assoc q⁻¹ q q, inv_mul_cancel₀ hq, one_mul, sub_self, smul_zero]
    simp
  · intro hz
    have h10 := congrArg (fun x ↦ chevalleyLadderRep hq hqd 1 x 1 0) hz
    rw [show z1 = (q - q⁻¹) • (chevF q * chevK q) from rfl, map_smul, map_mul,
      chevalleyLadderRep_one_f hq hqd, chevalleyLadderRep_one_k hq hqd] at h10
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, map_zero, Matrix.zero_apply, smul_eq_mul, one_ne_zero, zero_ne_one,
      and_self, and_false, and_true, ↓reduceIte, one_mul, mul_zero, add_zero] at h10
    exact mul_ne_zero hqd hq h10
  · intro heq
    have h00 := congrArg (fun x ↦ chevalleyLadderRep hq hqd 1 x 0 0) heq
    rw [show z1t = 0 from rfl, mul_zero, zero_mul, sub_self, map_zero, Matrix.zero_apply,
      one_smul, one_smul, show w1 = chevKInv q from rfl, show w0 = chevK q from rfl,
      map_smul, map_sub, chevalleyLadderRep_one_kInv hq hqd,
      chevalleyLadderRep_one_k hq hqd] at h00
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Fin.isValue,
      and_self, ↓reduceIte, smul_eq_mul] at h00
    have hne : (q - q⁻¹) * (q⁻¹ - q) ≠ 0 := by
      rw [show (q - q⁻¹) * (q⁻¹ - q) = -((q - q⁻¹) ^ 2) by ring]
      exact neg_ne_zero.mpr (pow_ne_zero 2 hqd)
    exact hne h00.symm

/-- Counterexample over `Chevalley (RatFunc ℂ) RatFunc.X` showing that when `kPlus = kMinus = 1`
and `epsPlus = epsMinus = 0`, the four $q$-commutator relations and `[Z₁, Z̃₁]` relation hold for
the non-zero quadruple `(E, F, 0, 0)`, while the `[W₀, W₁]` commutator relation fails. -/
theorem spectralAlg_relations_4_8_to_4_10_not_imply_4_7_ratFunc :
    let q : RatFunc ℂ := RatFunc.X
    let w0 : Chevalley (RatFunc ℂ) q := chevE q
    let w1 : Chevalley (RatFunc ℂ) q := chevF q
    let z1 : Chevalley (RatFunc ℂ) q := 0
    let z1t : Chevalley (RatFunc ℂ) q := 0
    qComm q w0 z1 = -((1 : RatFunc ℂ) * 0) • 1 ∧
      qComm q z1t w0 = -((1 : RatFunc ℂ) * 0) • 1 ∧
      qComm q w1 z1t = -((1 : RatFunc ℂ) * 0) • 1 ∧
      qComm q z1 w1 = -((1 : RatFunc ℂ) * 0) • 1 ∧
      z1 * z1t - z1t * z1 = (q - q⁻¹) • ((0 : RatFunc ℂ) • w1 - (0 : RatFunc ℂ) • w0) ∧
      w0 ≠ 0 ∧ w1 ≠ 0 ∧
      w0 * w1 - w1 * w0 ≠ (1 : RatFunc ℂ) • z1t - (1 : RatFunc ℂ) • z1 := by
  intro q w0 w1 z1 z1t
  have hq : q ≠ 0 := RatFunc.X_ne_zero
  have hqd : q - q⁻¹ ≠ 0 := ratFunc_X_sub_inv_ne_zero
  refine ⟨by simp [z1], by simp [z1t], by simp [z1t], by simp [z1], by simp [z1, z1t], ?_, ?_, ?_⟩
  · intro he
    have h01 := congrArg (fun x ↦ chevalleyLadderRep hq hqd 1 x 0 1) he
    rw [show w0 = chevE q from rfl, chevalleyLadderRep_one_e hq hqd] at h01
    simp at h01
  · intro hf
    have h10 := congrArg (fun x ↦ chevalleyLadderRep hq hqd 1 x 1 0) hf
    rw [show w1 = chevF q from rfl, chevalleyLadderRep_one_f hq hqd] at h10
    simp at h10
  · intro heq
    have h00 := congrArg (fun x ↦ chevalleyLadderRep hq hqd 1 x 0 0) heq
    rw [show w0 = chevE q from rfl, show w1 = chevF q from rfl, chevE_mul_chevF_sub] at h00
    rw [map_smul, map_sub, chevalleyLadderRep_one_k hq hqd,
      chevalleyLadderRep_one_kInv hq hqd] at h00
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Fin.isValue, and_self,
      ↓reduceIte, smul_eq_mul, inv_mul_cancel₀ hqd, z1, z1t, smul_zero, sub_self, map_zero,
      Matrix.zero_apply] at h00
    exact one_ne_zero h00

/-- Concrete witness over `Chevalley (RatFunc ℂ) RatFunc.X` at `u = 2` showing that `specPhiChev`
applied to `sklyaninGamma` is distinct from `specPhiChev` applied to the literal unscaled
polynomial expression, differing by the scalar factor `q ^ 2 * (q - q⁻¹) ^ 2`. -/
theorem specPhiChev_sklyaninGamma_ne_literal_ratFunc :
    let q : RatFunc ℂ := RatFunc.X
    let u : RatFunc ℂ := 2
    let gammaLit : SpectralAlg (RatFunc ℂ) q 0 0 1 1 :=
      (u ^ 2 * q ^ 4) • gamma0 q 0 0 1 1 -
        ((q - q⁻¹) ^ 2 * q ^ 2) • gamma1 q 0 0 1 1 +
        ((q - q⁻¹) ^ 2 * u⁻¹ ^ 2) • 1
    specPhiChev q (sklyaninGamma q 0 0 1 1 u) ≠ specPhiChev q gammaLit ∧
      specPhiChev q gammaLit =
        (q ^ 2 * (q - q⁻¹) ^ 2) • specPhiChev q (sklyaninGamma q 0 0 1 1 u) := by
  intro q u gammaLit
  have hq : q ≠ 0 := RatFunc.X_ne_zero
  have hqd : q - q⁻¹ ≠ 0 := ratFunc_X_sub_inv_ne_zero
  have hu : u ≠ 0 := ratFunc_two_ne_zero
  have h2 : (2 : RatFunc ℂ) ≠ 0 := ratFunc_two_ne_zero
  have hsq : gammaLit = (q ^ 2 * (q - q⁻¹) ^ 2) • sklyaninGamma q 0 0 1 1 u := by
    rw [sq_mul_sklyaninGamma_eq hq hqd hu h2]
    dsimp only [gammaLit]
    simp only [zero_mul, zero_smul, sub_zero, mul_one, inv_pow]
  have hscale : specPhiChev q gammaLit =
      (q ^ 2 * (q - q⁻¹) ^ 2) • specPhiChev q (sklyaninGamma q 0 0 1 1 u) := by
    rw [hsq, map_smul]
  refine ⟨?_, hscale⟩
  intro heq
  rw [hscale] at heq
  have h00_val : chevalleyLadderRep hq hqd 1
      (specPhiChev q (sklyaninGamma q 0 0 1 1 u)) 0 0 =
      3 * q ^ 2 - (3 / 4 : RatFunc ℂ) * q⁻¹ ^ 2 := by
    have hphi : specPhiChev q (sklyaninGamma q 0 0 1 1 u) =
        (q ^ 2 * (q - q⁻¹) ^ 2)⁻¹ •
          ((u ^ 2 * q ^ 4) • ((q - q⁻¹) ^ 2 • (1 : Chevalley (RatFunc ℂ) q)) -
            ((q - q⁻¹) ^ 2 * q ^ 2) • ((q - q⁻¹) ^ 2 • chevCasimir q) +
            ((q - q⁻¹) ^ 2 * u⁻¹ ^ 2) • 1) := by
      rw [sklyaninGamma_eq hq hqd hu h2, map_smul, map_add, map_sub, map_sub, map_smul, map_smul,
        map_smul, map_smul, map_one, specPhiChev_gamma0 q h2,
        specPhiChev_gamma1 hq hqd h2]
      simp only [zero_mul, zero_smul, sub_zero, mul_one]
    rw [hphi, chev_sq_sub_inv_smul_casimir hqd]
    simp only [map_smul, map_add, map_sub, map_mul, map_one,
      chevalleyLadderRep_one_k hq hqd, chevalleyLadderRep_one_kInv hq hqd,
      chevalleyLadderRep_one_e hq hqd, chevalleyLadderRep_one_f hq hqd, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, zero_ne_one, and_self, and_false, false_and,
      ↓reduceIte, mul_zero, add_zero, smul_eq_mul]
    have hq2 : (q ^ 2 - 1 : RatFunc ℂ) ≠ 0 := sub_ne_zero.mpr ratFunc_X_sq_ne_one
    dsimp only [u]
    field_simp [hq, hqd, hq2]
    ring
  have h00 := congrArg (fun x ↦ chevalleyLadderRep hq hqd 1 x 0 0) heq
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul, h00_val] at h00
  have hfac : (q ^ 2 * (q - q⁻¹) ^ 2 - 1) * (3 * q ^ 2 - (3 / 4 : RatFunc ℂ) * q⁻¹ ^ 2) = 0 := by
    calc (q ^ 2 * (q - q⁻¹) ^ 2 - 1) * (3 * q ^ 2 - (3 / 4 : RatFunc ℂ) * q⁻¹ ^ 2)
        = (q ^ 2 * (q - q⁻¹) ^ 2) * (3 * q ^ 2 - (3 / 4 : RatFunc ℂ) * q⁻¹ ^ 2) -
            (3 * q ^ 2 - (3 / 4 : RatFunc ℂ) * q⁻¹ ^ 2) := by ring
      _ = 0 := sub_eq_zero.mpr h00.symm
  rcases mul_eq_zero.mp hfac with hf1 | hf2
  · have hmul : q ^ 2 * (q - q⁻¹) ^ 2 = 1 := sub_eq_zero.mp hf1
    have hsq1 : (q ^ 2 - 1) ^ 2 = 1 := by
      have h' : q ^ 2 * (q ^ 2 * (q - q⁻¹) ^ 2) = q ^ 2 := by rw [hmul, mul_one]
      have hid : q ^ 2 * (q ^ 2 * (q - q⁻¹) ^ 2) = q ^ 2 * (q ^ 2 - 1) ^ 2 := by
        field_simp [hq]
      rw [hid] at h'
      exact mul_left_cancel₀ (pow_ne_zero 2 hq) (h'.trans (mul_one _).symm)
    rcases sq_eq_one_iff.mp hsq1 with hpos | hneg
    · have hq2 : q ^ 2 = RatFunc.C 2 := by
        have h11 : (1 + 1 : RatFunc ℂ) = RatFunc.C (2 : ℂ) := by
          rw [← map_one RatFunc.C, ← map_add]
          norm_num
        exact (eq_add_of_sub_eq hpos).trans h11
      exact ratFunc_X_pow_ne_C two_ne_zero 2 hq2
    · have hq0 : q ^ 2 = 0 := by
        calc q ^ 2 = (q ^ 2 - 1) + 1 := by ring
          _ = -1 + 1 := by rw [hneg]
          _ = 0 := by ring
      exact pow_ne_zero 2 hq hq0
  · have hq4 : q ^ 4 = RatFunc.C (1 / 4 : ℂ) := by
      have hmul : q ^ 2 * (3 * q ^ 2 - (3 / 4 : RatFunc ℂ) * q⁻¹ ^ 2) = 0 := by rw [hf2, mul_zero]
      have hmul' : 3 * (q ^ 4 - (1 / 4 : RatFunc ℂ)) = 0 := by
        calc 3 * (q ^ 4 - (1 / 4 : RatFunc ℂ))
            = q ^ 2 * (3 * q ^ 2 - (3 / 4 : RatFunc ℂ) * q⁻¹ ^ 2) := by
              field_simp [hq]
          _ = 0 := hmul
      have h4 := sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_left ratFunc_three_ne_zero)
      have h14 : (1 / 4 : RatFunc ℂ) = RatFunc.C (1 / 4 : ℂ) := by
        rw [show (1 / 4 : RatFunc ℂ) = (4 : RatFunc ℂ)⁻¹ by ring,
          show (1 / 4 : ℂ) = (4 : ℂ)⁻¹ by norm_num, map_inv₀ RatFunc.C 4,
          ← map_ofNat RatFunc.C 4]
      exact h4.trans h14
    exact ratFunc_X_pow_ne_C (by decide) (1 / 4 : ℂ) hq4

/-- Concrete counterexample in `SpectralAlg (RatFunc ℂ) RatFunc.X 0 0 1 1` at `u = 2` showing
that `sklyaninGamma` does not equal the unscaled polynomial expression. -/
theorem sklyaninGamma_ne_literal_ratFunc :
    let q : RatFunc ℂ := RatFunc.X
    let u : RatFunc ℂ := 2
    sklyaninGamma q 0 0 1 1 u ≠
      (u ^ 2 * q ^ 4) • gamma0 q 0 0 1 1 -
        ((q - q⁻¹) ^ 2 * q ^ 2) • gamma1 q 0 0 1 1 +
        ((q - q⁻¹) ^ 2 * u⁻¹ ^ 2) • 1 := by
  intro q u heq
  exact specPhiChev_sklyaninGamma_ne_literal_ratFunc.1 (congrArg (specPhiChev q) heq)

/-- Concrete counterexample in `UqGl2Quot (RatFunc ℂ) RatFunc.X` at `u = 2` showing that
`kDressedSpectralQuot q u` differs from `(equitableToUqGl2Quot _ _).mapMatrix (kEqSpectral q u)`.
-/
theorem kDressedSpectralQuot_ne_mapMatrix_kEqSpectral_ratFunc :
    let q : RatFunc ℂ := RatFunc.X
    let u : RatFunc ℂ := 2
    kDressedSpectralQuot q u ≠
      (equitableToUqGl2Quot RatFunc.X_ne_zero ratFunc_X_sub_inv_ne_zero).mapMatrix
        (kEqSpectral q u) :=
  kDressedSpectralQuot_ne_mapMatrix_kEqSpectral RatFunc.X_ne_zero ratFunc_X_ne_one
    ratFunc_X_sub_inv_ne_zero ratFunc_two_ne_zero

/-- Concrete instantiation over `RatFunc ℂ` of the first repair (`q = RatFunc.X ^ 2`,
`s = RatFunc.X`, `u = 2`): shifting `u ↦ u * s`, scaling by `s`, and conjugating by `diag(1, s)`
transforms `kDressedSpectralQuot` into `(equitableToUqGl2Quot _ _).mapMatrix (kEqSpectral q u)`.
-/
theorem mapMatrix_kEqSpectral_eq_shift_conj_kDressedSpectralQuot_ratFunc :
    let s : RatFunc ℂ := RatFunc.X
    let q : RatFunc ℂ := s ^ 2
    let u : RatFunc ℂ := 2
    (equitableToUqGl2Quot (pow_ne_zero 2 RatFunc.X_ne_zero)
        ratFunc_X_sq_sub_inv_ne_zero).mapMatrix (kEqSpectral q u) =
      s • ((algebraMap (RatFunc ℂ) (UqGl2Quot (RatFunc ℂ) q)).mapMatrix
            (Matrix.diagonal ![1, s]) *
          kDressedSpectralQuot q (u * s) *
          (algebraMap (RatFunc ℂ) (UqGl2Quot (RatFunc ℂ) q)).mapMatrix
            (Matrix.diagonal ![1, s⁻¹])) :=
  mapMatrix_kEqSpectral_eq_shift_conj_kDressedSpectralQuot rfl
    (pow_ne_zero 2 RatFunc.X_ne_zero) ratFunc_X_sq_sub_inv_ne_zero ratFunc_two_ne_zero

/-- Concrete instantiation over `RatFunc ℂ` (`q = RatFunc.X`, `u = 2`, `v = 3`) of the second
repair without adjoining `q ^ (1 / 2)`: dressing `laxAsymQuot` with `lZeroSpectralQuot` and
`kZeroUnit` satisfies the spectral Freidel--Maillet equation and equals
`(equitableToUqGl2Quot _ _).mapMatrix (kEqSpectral q u)` on the nose. -/
theorem lZeroSpectralQuot_mul_kZeroUnit_mul_laxAsymQuot_eq_mapMatrix_kEqSpectral_ratFunc :
    let q : RatFunc ℂ := RatFunc.X
    let u : RatFunc ℂ := 2
    let v : RatFunc ℂ := 3
    IsFreidelMailletPair
        ((algebraMap (RatFunc ℂ) (UqGl2Quot (RatFunc ℂ) q)).mapMatrix (rMatrixSpectral q (u / v)))
        ((algebraMap (RatFunc ℂ) (UqGl2Quot (RatFunc ℂ) q)).mapMatrix (rZero q))
        (lZeroSpectralQuot q u * (algebraMap (RatFunc ℂ) (UqGl2Quot (RatFunc ℂ) q)).mapMatrix
          (kZeroUnit u) * laxAsymQuot q u)
        (lZeroSpectralQuot q v * (algebraMap (RatFunc ℂ) (UqGl2Quot (RatFunc ℂ) q)).mapMatrix
          (kZeroUnit v) * laxAsymQuot q v) ∧
      lZeroSpectralQuot q u * (algebraMap (RatFunc ℂ) (UqGl2Quot (RatFunc ℂ) q)).mapMatrix
          (kZeroUnit u) * laxAsymQuot q u =
        (equitableToUqGl2Quot RatFunc.X_ne_zero ratFunc_X_sub_inv_ne_zero).mapMatrix
          (kEqSpectral q u) :=
  ⟨isFreidelMailletPair_dressed_laxAsymQuot RatFunc.X_ne_zero ratFunc_two_ne_zero
      ratFunc_three_ne_zero,
    lZeroSpectralQuot_mul_kZeroUnit_mul_laxAsymQuot_eq_mapMatrix_kEqSpectral RatFunc.X_ne_zero
      ratFunc_X_sub_inv_ne_zero ratFunc_two_ne_zero⟩

/-- Concrete instantiation over `RatFunc ℂ` (`q = RatFunc.X`, `u = 4`, `v = 9`, `uHalf = 2`,
`vHalf = 3`) disproving the reversed similarity direction and verifying the exact inverse
similarity relation. -/
theorem similMatrix_conj_rMatrixNonSymm_ne_rMatrixSpectral_ratFunc :
    let q : RatFunc ℂ := RatFunc.X
    let u : RatFunc ℂ := 4
    let v : RatFunc ℂ := 9
    let uHalf : RatFunc ℂ := 2
    let vHalf : RatFunc ℂ := 3
    leg1 (similMatrix uHalf) * leg2 (similMatrix vHalf) * rMatrixNonSymm q (u / v) *
        leg2 (similMatrix vHalf⁻¹) * leg1 (similMatrix uHalf⁻¹) ≠
      rMatrixSpectral q (u / v) ∧
      rMatrixSpectral q (u / v) =
        leg1 (similMatrix uHalf⁻¹) * leg2 (similMatrix vHalf⁻¹) * rMatrixNonSymm q (u / v) *
          leg2 (similMatrix vHalf) * leg1 (similMatrix uHalf) := by
  intro q u v uHalf vHalf
  have hu : uHalf ^ 2 = u := by norm_num [uHalf, u]
  have hv : vHalf ^ 2 = v := by norm_num [vHalf, v]
  have huv : (u / v) ^ 2 ≠ 1 := by
    intro heq
    have hc : RatFunc.C (((4 : ℂ) / 9) ^ 2) = RatFunc.C 1 := by
      simpa [u, v, map_pow, map_div₀, map_ofNat] using heq
    have h49 : ((4 : ℂ) / 9) ^ 2 = 1 := RatFunc.C_injective hc
    norm_num at h49
  exact ⟨similMatrix_conj_rMatrixNonSymm_ne_rMatrixSpectral ratFunc_X_sub_inv_ne_zero huv hu hv,
    rMatrixSpectral_eq_inv_simil_rMatrixNonSymm RatFunc.X_ne_zero ratFunc_two_ne_zero
      ratFunc_three_ne_zero hu hv⟩

/-- Concrete counterexample over `UqGl2Quot (RatFunc ℂ) (RatFunc.X ^ 2)` (`qh = RatFunc.X`,
`u = 4`, `uHalf = 2`) disproving both the literal printed `L^{ns}(u)` formula and un-gauged
`u • lPlusQuot - u⁻¹ • lMinusQuot`, alongside the exact `gaugeDiagQ` repair. -/
theorem laxNSQuot_ne_literal_formula_ratFunc :
    let qh : RatFunc ℂ := RatFunc.X
    let q : RatFunc ℂ := qh ^ 2
    let u : RatFunc ℂ := 4
    let uHalf : RatFunc ℂ := 2
    laxNSQuot q u ≠ (u * qh) • lPlusQuot q - (uHalf⁻¹ * qh⁻¹) • lMinusQuot q ∧
      laxNSQuot q u ≠ u • lPlusQuot q - u⁻¹ • lMinusQuot q ∧
      (algebraMap (RatFunc ℂ) (UqGl2Quot (RatFunc ℂ) q)).mapMatrix (gaugeDiagQ q) *
          laxNSQuot q u *
          (algebraMap (RatFunc ℂ) (UqGl2Quot (RatFunc ℂ) q)).mapMatrix (gaugeDiagQ q⁻¹) =
        u • lPlusQuot q - u⁻¹ • lMinusQuot q := by
  intro qh q u uHalf
  have hq : q ≠ 0 := pow_ne_zero 2 RatFunc.X_ne_zero
  have hqd : q - q⁻¹ ≠ 0 := ratFunc_X_sq_sub_inv_ne_zero
  have hu : u ≠ 0 := by
    intro h
    simp [u] at h
  exact ⟨laxNSQuot_ne_literal_formula hq hqd rfl hu,
    laxNSQuot_ne_lPlusQuot_sub_lMinusQuot hq hqd hu, gaugeDiagQ_conj_laxNSQuot hq u⟩

/-- Concrete counterexample over `Chevalley (RatFunc ℂ) RatFunc.X` at `u = 2` disproving
`kChevNS q u = (u * q) • kChevPlus q - u⁻¹ • kChevMinus q`, paired with the exact `gaugeDiagQ`
repair and the verbatim equitable decomposition `kEqNS_eq_decomp`. -/
theorem kChevNS_ne_decomp_ratFunc :
    let q : RatFunc ℂ := RatFunc.X
    let u : RatFunc ℂ := 2
    kChevNS q u ≠ (u * q) • kChevPlus q - u⁻¹ • kChevMinus q ∧
      (algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (gaugeDiagQ q) *
          kChevNS q u *
          (algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (gaugeDiagQ q⁻¹) =
        (u * q) • kChevPlus q - u⁻¹ • kChevMinus q ∧
      kEqNS q u = (u * q) • kEqPlus q - u⁻¹ • kEqMinus q :=
  ⟨kChevNS_ne_decomp RatFunc.X_ne_zero ratFunc_X_sub_inv_ne_zero ratFunc_two_ne_zero,
    gaugeDiagQ_conj_kChevNS RatFunc.X_ne_zero 2,
    kEqNS_eq_decomp ratFunc_X_sub_inv_ne_zero ratFunc_two_ne_zero⟩

end ConcreteCounterexamples

/-! ### 3. Joint non-vacuity and non-commutativity witnesses over $\mathbb{C}(q)$ -/

section JointNonVacuityWitnesses

/-- Joint nontriviality and non-commutativity witnesses over `RatFunc ℂ` (`q = RatFunc.X`)
confirming that `Chevalley`, `Equitable`, `BorelAlg`, `UqGl2Quot`, `FmChevalley`, `FmEquitable`,
`FmBorel`, and `SpectralAlg` are all nontrivial and non-abelian. -/
theorem ratFunc_algebras_nontrivial_and_noncommutative :
    let q : RatFunc ℂ := RatFunc.X
    Nontrivial (Chevalley (RatFunc ℂ) q) ∧
      Nontrivial (Equitable (RatFunc ℂ) q) ∧
      Nontrivial (BorelAlg (RatFunc ℂ) q) ∧
      Nontrivial (UqGl2Quot (RatFunc ℂ) q) ∧
      Nontrivial (FmChevalley (RatFunc ℂ) q) ∧
      Nontrivial (FmEquitable (RatFunc ℂ) q) ∧
      Nontrivial (FmBorel (RatFunc ℂ) q) ∧
      Nontrivial (SpectralAlg (RatFunc ℂ) q 0 0 1 1) ∧
      Nontrivial (SpectralAlg (RatFunc ℂ) q 0 (q - q⁻¹) 1 1) ∧
      Nontrivial (SpectralAlg (RatFunc ℂ) q 1 1 0 0) ∧
      chevE q * chevF q ≠ chevF q * chevE q ∧
      eqX q * eqY q ≠ eqY q * eqX q ∧
      borelY q * borelZ q ≠ borelZ q * borelY q ∧
      UqGl2.quotMk q (UqGl2.e q) * UqGl2.quotMk q (UqGl2.f q) ≠
        UqGl2.quotMk q (UqGl2.f q) * UqGl2.quotMk q (UqGl2.e q) := by
  intro q
  have hq : q ≠ 0 := RatFunc.X_ne_zero
  have hqd : q - q⁻¹ ≠ 0 := ratFunc_X_sub_inv_ne_zero
  have : Nontrivial (Equitable (RatFunc ℂ) q) := nontrivial_equitable hq hqd
  have : Nontrivial (BorelAlg (RatFunc ℂ) q) := nontrivial_borelAlg hq hqd
  have hChevNC : chevE q * chevF q ≠ chevF q * chevE q := by
    intro h
    have h00 := congrArg (fun x ↦ chevalleyLadderRep hq hqd 1 x 0 0) h
    rw [map_mul, map_mul, chevalleyLadderRep_one_e hq hqd, chevalleyLadderRep_one_f hq hqd] at h00
    simp [Matrix.mul_apply] at h00
  have hEqNC : eqX q * eqY q ≠ eqY q * eqX q := by
    intro h
    have h10 := congrArg (fun x ↦ equitableLadderRep hq hqd 1 x 1 0) h
    have hrep := equitableLadderRep_one hq hqd
    rw [map_mul, map_mul, hrep.1, hrep.2.2.1] at h10
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue] at h10
    have hq2 : q ^ 2 = 1 := by
      have hsub : (q - q⁻¹) * (q⁻¹ - q) = 0 := by
        calc (q - q⁻¹) * (q⁻¹ - q) = q⁻¹ * (q - q⁻¹) - q * (q - q⁻¹) := by ring
          _ = 0 := sub_eq_zero.mpr (by simpa [mul_comm] using h10)
      rcases mul_eq_zero.mp hsub with h1 | h2
      · exact False.elim (hqd h1)
      · exact False.elim (hqd (by simpa [neg_sub] using congrArg Neg.neg h2))
    exact ratFunc_X_sq_ne_one hq2
  have hBorelNC : borelY q * borelZ q ≠ borelZ q * borelY q := by
    intro h
    have h00 := congrArg (fun x ↦ equitableLadderRep hq hqd 1 (borelToEquitable q x) 0 0) h
    have hrep := equitableLadderRep_one hq hqd
    simp only [map_mul, borelToEquitable_y, borelToEquitable_z] at h00
    rw [hrep.2.2.1, hrep.2.2.2] at h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte, mul_zero,
      add_zero] at h00
    have hsq : (q⁻¹ - q) * (q - q⁻¹) = 0 := by
      calc (q⁻¹ - q) * (q - q⁻¹)
          = (q⁻¹ * q⁻¹ + (q⁻¹ - q) * (q - q⁻¹)) - q⁻¹ * q⁻¹ := by ring
        _ = 0 := sub_eq_zero.mpr (by rw [← h00])
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact hqd (by simpa [neg_sub] using congrArg Neg.neg h1)
    · exact hqd h2
  have hQuotNC : UqGl2.quotMk q (UqGl2.e q) * UqGl2.quotMk q (UqGl2.f q) ≠
      UqGl2.quotMk q (UqGl2.f q) * UqGl2.quotMk q (UqGl2.e q) := by
    intro h
    apply hChevNC
    apply chevalleyToUqGl2Quot_injective q
    simpa only [map_mul, chevalleyToUqGl2Quot_e, chevalleyToUqGl2Quot_f] using h
  refine ⟨inferInstance, nontrivial_equitable hq hqd, nontrivial_borelAlg hq hqd,
    inferInstance, (fmChevalleyEquiv hq hqd).toRingHom.domain_nontrivial,
    (fmEquitableEquiv hq hqd).toRingHom.domain_nontrivial,
    (fmBorelEquiv hq hqd).toRingHom.domain_nontrivial,
    (specPhiChev q).toRingHom.domain_nontrivial,
    (specPhiEq hq hqd).toRingHom.domain_nontrivial,
    (specPhiChevPrime hq).toRingHom.domain_nontrivial,
    hChevNC, hEqNC, hBorelNC, hQuotNC⟩

/-- Joint non-vacuous instantiation over `RatFunc ℂ` (`q = RatFunc.X`, `u = 2`, `v = 3`) of the
Chevalley, equitable, and Borel Freidel--Maillet presentations, spin-`1/2` ladder representations,
spectral Freidel--Maillet solutions, Sklyanin determinant centrality, and constant scalar
`K`-matrix equations. -/
theorem ratFunc_joint_main_theorems :
    let q : RatFunc ℂ := RatFunc.X
    let u : RatFunc ℂ := 2
    let v : RatFunc ℂ := 3
    let hq : q ≠ 0 := RatFunc.X_ne_zero
    let hqd : q - q⁻¹ ≠ 0 := ratFunc_X_sub_inv_ne_zero
    fmChevalleyEquiv hq hqd (fmChevE q) = chevE q ∧
      fmEquitableEquiv hq hqd (fmEqX q) = eqX q ∧
      fmBorelEquiv hq hqd (fmBorelY q) = borelY q ∧
      fmRotEquitableEquiv hq hqd (fmRotEqX q) = eqX q ∧
      chevalleyLadderRep hq hqd 1 (chevK q) 0 0 = q ∧
      equitableLadderRep hq hqd 1 (eqY q) 1 0 = q - q⁻¹ ∧
      IsFreidelMailletPair
        ((algebraMap (RatFunc ℂ) (SpectralAlg (RatFunc ℂ) q 0 0 1 1)).mapMatrix
          (rMatrixSpectral q (u / v)))
        ((algebraMap (RatFunc ℂ) (SpectralAlg (RatFunc ℂ) q 0 0 1 1)).mapMatrix (rZero q))
        (kSpectralGen q 0 0 1 1 u) (kSpectralGen q 0 0 1 1 v) ∧
      sklyaninGamma q 0 0 1 1 u ∈
        Subalgebra.center (RatFunc ℂ) (SpectralAlg (RatFunc ℂ) q 0 0 1 1) ∧
      IsFreidelMailletPair
        ((algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (rMatrixSpectral q (u / v)))
        ((algebraMap (RatFunc ℂ) (Chevalley (RatFunc ℂ) q)).mapMatrix (rZero q))
        (kChevSpectral q u) (kChevSpectral q v) ∧
      IsFreidelMailletPair
        ((algebraMap (RatFunc ℂ) (Equitable (RatFunc ℂ) q)).mapMatrix (rMatrixSpectral q (u / v)))
        ((algebraMap (RatFunc ℂ) (Equitable (RatFunc ℂ) q)).mapMatrix (rZero q))
        (kEqSpectral q u) (kEqSpectral q v) ∧
      IsFreidelMailletPair
        ((algebraMap (RatFunc ℂ) (Equitable (RatFunc ℂ) q)).mapMatrix (rMatrixSpectral q (u / v)))
        ((algebraMap (RatFunc ℂ) (Equitable (RatFunc ℂ) q)).mapMatrix (rZero q))
        (kBorelXSpectral q u) (kBorelXSpectral q v) ∧
      IsScalarFreidelMailletPair (rMatrix q) (rZero q)
        (kEqPlusSpinHalf q) (kEqMinusSpinHalf q) := by
  intro q u v hq hqd
  have hu : u ≠ 0 := ratFunc_two_ne_zero
  have hv : v ≠ 0 := ratFunc_three_ne_zero
  refine ⟨fmChevalleyEquiv_e hq hqd, fmEquitableEquiv_x hq hqd, fmBorelEquiv_y hq hqd,
    fmRotEquitableEquiv_x hq hqd, ?_, ?_,
    isFreidelMailletPair_kSpectralGen hq hqd hu hv,
    sklyaninGamma_mem_center hq hqd hu ratFunc_two_ne_zero,
    isFreidelMailletPair_kChevSpectral hq hqd hu hv,
    isFreidelMailletPair_kEqSpectral hq hqd hu hv,
    isFreidelMailletPair_kBorelXSpectral hq hqd hu hv,
    (isScalarFreidelMailletPair_spinHalf_equitable hq hqd).1.2.2⟩
  · rw [chevalleyLadderRep_one_k hq hqd]; simp
  · rw [(equitableLadderRep_one hq hqd).2.2.1]; simp

end JointNonVacuityWitnesses

end Papers.arxiv_2106_11715
