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


public import Papers.arxiv_2106_07740.MagicStates
public import Papers.arxiv_2106_07740.StabilizerCanonical
public import Papers.arxiv_2106_07740.StabilizerRankAPI

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product-State Pauli Factorization, Small Magic Cats, and `|cat_5⟩` Pauli Spectrum

This module provides:

* Factorization of Pauli expectations on product states `prodState` and single-qubit tables
  for `|0⟩`, `|1⟩`, and `|+⟩`.
* Small magic-cat upper and exact bounds for `m = 3, 4, 7, 8` and `χ(T^{⊗ 3}) ≤ 3`
  (Eqs. (311), (315), and `main.tex:327`).
* Exact Pauli spectrum of `|cat_5⟩`: values in `{0, 1/4, 1/2, 1}`, exactly `2` ones, and
  exactly `782` zeros.
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2106_07740

private lemma zmod2_cases_sm (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma inv_sqrt2_sq_sm :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; simp

private lemma I_pow_zmod4_add (a b : ZMod 4) :
    (Complex.I : ℂ) ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  have hz : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have h1 : (1 : ZMod 4).val = 1 := by decide
  have h2 : (2 : ZMod 4).val = 2 := by decide
  have h3 : (3 : ZMod 4).val = 3 := by decide
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, Complex.I_sq, pow_one]; ring
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  rcases hz a with rfl | rfl | rfl | rfl <;> rcases hz b with rfl | rfl | rfl | rfl <;>
    simp only [add_zero, zero_add, show (1 : ZMod 4) + 1 = 2 by decide,
      show (1 : ZMod 4) + 2 = 3 by decide, show (1 : ZMod 4) + 3 = 0 by decide,
      show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide,
      show (2 : ZMod 4) + 3 = 1 by decide, show (3 : ZMod 4) + 1 = 0 by decide,
      show (3 : ZMod 4) + 2 = 1 by decide, show (3 : ZMod 4) + 3 = 2 by decide,
      ZMod.val_zero, h1, h2, h3, pow_zero, pow_one, hI2, hI3] <;>
    ring_nf <;> simp [hI2]

private lemma prod_I_pow_zmod4 {ι : Type*} (s : Finset ι) (g : ι → ZMod 4) :
    (∏ i ∈ s, (Complex.I : ℂ) ^ (g i).val) = Complex.I ^ (∑ i ∈ s, g i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, I_pow_zmod4_add]

/-! ### 1. Product-state Pauli expectation factorization -/

section ProductPauli

/-- General `n`-qubit product state `⨂_{i : Fin n} v_i`. -/
def prodState {n : ℕ} (v : Fin n → QubitHilbert (Fin 1)) : QubitHilbert (Fin n) :=
  WithLp.toLp 2 fun x ↦ ∏ i : Fin n, (v i).ofLp (fun _ ↦ x i)

/-- Coordinate formula for `prodState`. -/
theorem prodState_apply {n : ℕ} (v : Fin n → QubitHilbert (Fin 1)) (x : Fin n → ZMod 2) :
    (prodState v).ofLp x = ∏ i : Fin n, (v i).ofLp (fun _ ↦ x i) := by rfl

/-- Constant product state equals `tensorPow`. -/
theorem prodState_const {n : ℕ} (ψ : QubitHilbert (Fin 1)) :
    prodState (fun _ : Fin n ↦ ψ) = tensorPow ψ n := by
  ext x; rw [prodState_apply, tensorPow_apply]

private lemma hermitianPauli_prodState_apply {n : ℕ} (v : Fin n → QubitHilbert (Fin 1))
    (f : Fin n → ZMod 2 × ZMod 2) (x : Fin n → ZMod 2) :
    ((hermitianPauli f).toLin (prodState v)).ofLp x =
      ∏ i : Fin n, ((hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin (v i)).ofLp (fun _ ↦ x i) := by
  rw [pauliOp_toLin_apply, prodState_apply]
  simp only [hermitianPauli_eq, PauliOp.ofLocalFactors_def, zero_add]
  rw [← prod_I_pow_zmod4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pauliOp_toLin_apply]
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, Pi.add_apply]
  have harg : ((fun _ : Fin 1 ↦ x i) + fun _ ↦ (f i).1) = fun _ ↦ x i + (f i).1 :=
    funext fun _ ↦ rfl
  rw [harg]

/-- Pauli matrix elements factorize across product states. -/
theorem inner_hermitianPauli_prodState {n : ℕ} (u v : Fin n → QubitHilbert (Fin 1))
    (f : Fin n → ZMod 2 × ZMod 2) :
    ⟪prodState u, (hermitianPauli f).toLin (prodState v)⟫_ℂ =
      ∏ i : Fin n, ⟪u i, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin (v i)⟫_ℂ := by
  rw [PiLp.inner_apply]
  have hterm : ∀ x : Fin n → ZMod 2,
      ⟪(prodState u).ofLp x, ((hermitianPauli f).toLin (prodState v)).ofLp x⟫_ℂ =
        ∏ i : Fin n,
          (((hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin (v i)).ofLp (fun _ ↦ x i) *
            star ((u i).ofLp (fun _ ↦ x i))) := fun x ↦ by
    rw [RCLike.inner_apply, prodState_apply, hermitianPauli_prodState_apply, ← Complex.star_def,
      star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : ZMod 2) ↦
    ((hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin (v i)).ofLp (fun _ ↦ b) *
      star ((u i).ofLp (fun _ ↦ b)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  symm
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _ _ fun w ↦ ?_
  have hw : (fun _ : Fin 1 ↦ w 0) = w := funext fun j ↦ by fin_cases j; rfl
  simp only [Equiv.funUnique_apply, RCLike.inner_apply, ← Complex.star_def]
  change ((hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin (v i)).ofLp w * star ((u i).ofLp w) =
    ((hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin (v i)).ofLp (fun _ ↦ w 0) *
      star ((u i).ofLp (fun _ ↦ w 0))
  rw [hw]

/-- Single-qubit coordinate action of `hermitianPauli`. -/
theorem single_pauli_apply (p : ZMod 2 × ZMod 2) (ψ : QubitHilbert (Fin 1)) (b : ZMod 2) :
    ((hermitianPauli (fun _ : Fin 1 ↦ p)).toLin ψ).ofLp (fun _ ↦ b) =
      Complex.I ^ (if p.1 = 1 ∧ p.2 = 1 then (1 : ZMod 4) else 0).val *
        (-1 : ℂ) ^ (p.2 * (b + p.1)).val * ψ.ofLp (fun _ ↦ b + p.1) := by
  rw [pauliOp_toLin_apply]
  simp only [hermitianPauli_eq, PauliOp.ofLocalFactors_def, Fin.sum_univ_one, Fin.prod_univ_one]
  have harg : ((fun _ : Fin 1 ↦ b) + fun _ ↦ p.1) = fun _ ↦ b + p.1 := funext fun _ ↦ rfl
  have hph : ((0 : ZMod 4) + (((p.1 * p.2).val : ℕ) : ZMod 4)) =
      if p.1 = 1 ∧ p.2 = 1 then (1 : ZMod 4) else 0 := by
    rcases p with ⟨a, c⟩
    rcases zmod2_cases_sm a with rfl | rfl <;> rcases zmod2_cases_sm c with rfl | rfl <;> decide
  rw [harg, hph]

/-- Single-qubit inner product formula for `hermitianPauli`. -/
theorem single_pauli_inner (p : ZMod 2 × ZMod 2) (u v : QubitHilbert (Fin 1)) :
    ⟪u, (hermitianPauli (fun _ : Fin 1 ↦ p)).toLin v⟫_ℂ =
      star (u.ofLp 0) * ((hermitianPauli (fun _ : Fin 1 ↦ p)).toLin v).ofLp (fun _ ↦ 0) +
      star (u.ofLp (fun _ ↦ 1)) *
        ((hermitianPauli (fun _ : Fin 1 ↦ p)).toLin v).ofLp (fun _ ↦ 1) := by
  rw [PiLp.inner_apply]
  have h1 : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {0, fun _ ↦ 1} := by decide
  have hne : (0 : Fin 1 → ZMod 2) ≠ fun _ ↦ 1 := by decide
  rw [h1, Finset.sum_pair hne]
  simp only [RCLike.inner_apply, ← Complex.star_def]
  have h0 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := rfl
  rw [h0]; ring

/-- Case split over the four single-qubit Pauli labels `(x, z) ∈ 𝔽_2 × 𝔽_2`. -/
theorem pauli_pair_cases (p : ZMod 2 × ZMod 2) :
    p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1) := by
  rcases p with ⟨a, b⟩
  rcases zmod2_cases_sm a with rfl | rfl <;> rcases zmod2_cases_sm b with rfl | rfl <;> simp

end ProductPauli

/-! ### 2. Small magic cats (`m = 3, 4, 7, 8`) and `χ(T^{⊗ 3}) ≤ 3` -/

section SmallCats

/-- **Eq. (311)** (`main.tex:311`):
`|cat_4⟩ = i |E_4⟩ + ((1 - i) / 2) · 2^{-1/2}(|0^4⟩ - i|1^4⟩)`. -/
theorem magicCat_four_decomp :
    magicCat 4 =
      Complex.I • evenWeightState 4 +
      ((1 - Complex.I) / 2) •
        (WithLp.toLp 2 fun x : Fin 4 → ZMod 2 ↦
          if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
          else if x = fun _ ↦ 1 then Complex.I ^ (3 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
          else 0) := by
  have h34 : (3 : ZMod 4).val = 3 := by decide
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, Complex.I_sq, pow_one]; ring
  have h23 : (Real.sqrt ((2 : ℝ) ^ 3) : ℂ) = 2 * (Real.sqrt 2 : ℂ) := by
    have hr : Real.sqrt ((2 : ℝ) ^ 3) = 2 * Real.sqrt 2 := by
      rw [show (2 : ℝ) ^ 3 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    exact_mod_cast hr
  have h1_iff : ∀ x : Fin 4 → ZMod 2, (x = fun _ ↦ 1) ↔ hammingNorm x = 4 := by decide
  have hw_le : ∀ x : Fin 4 → ZMod 2, hammingNorm x ≤ 4 := by decide
  ext x
  rw [magicCat_apply_of_pos (by omega), PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, evenWeightState_apply]
  simp only [Nat.reduceSub, h34, hI3, h23, mul_inv, hammingNorm_eq_zero.symm, h1_iff]
  have hle := hw_le x
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  set w := hammingNorm x
  interval_cases w
  · simp only [show Even 0 from ⟨0, rfl⟩, ↓reduceIte, Nat.zero_div, pow_zero, mul_one]; ring
  · simp only [Nat.not_even_one, one_ne_zero, show (1 : ℕ) ≠ 4 by omega, ↓reduceIte, mul_zero,
      add_zero]
  · simp only [show Even 2 from ⟨1, rfl⟩, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 4 by omega,
      ↓reduceIte, show (2 : ℕ) / 2 = 1 from rfl, pow_one, mul_zero, add_zero]; ring
  · simp only [show ¬ Even 3 by decide, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 4 by omega,
      ↓reduceIte, mul_zero, add_zero]
  · simp only [show Even 4 from ⟨2, rfl⟩, show (4 : ℕ) ≠ 0 by omega, ↓reduceIte,
      show (4 : ℕ) / 2 = 2 from rfl]
    ring_nf

/-- Upper bound `χ(cat_4) ≤ 2` (`main.tex:309`). -/
theorem stabilizerRank_magicCat_four_le : stabilizerRank (magicCat 4) ≤ 2 := by
  let φ₂ : QubitHilbert (Fin 4) := WithLp.toLp 2 fun x : Fin 4 → ZMod 2 ↦
    if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
    else if x = fun _ ↦ 1 then Complex.I ^ (3 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
    else 0
  refine stabilizerRank_le_of_decomp ![evenWeightState 4, φ₂]
    ![Complex.I, (1 - Complex.I) / 2]
    (fun i ↦ by
      fin_cases i
      · exact isStabilizerState_evenWeightState (by omega)
      · exact isStabilizerState_ghzPhase (by omega) 3) ?_
  rw [Fin.sum_univ_two]
  exact magicCat_four_decomp

/-- Upper bound `χ(cat_3) ≤ 2` (`main.tex:309`). -/
theorem stabilizerRank_magicCat_three_le : stabilizerRank (magicCat 3) ≤ 2 :=
  (stabilizerRank_magicCat_le_succ 3).trans stabilizerRank_magicCat_four_le

/-- `⟨cat_3 | X ⊗ X ⊗ I | cat_3⟩ = 1/2` (`main.tex:327`), hence `χ(cat_3) = 2` and
`χ(cat_4) = 2`. -/
theorem stabilizerRank_magicCat_three_eq : stabilizerRank (magicCat 3) = 2 := by
  have hle := stabilizerRank_magicCat_three_le
  have hge : 2 ≤ stabilizerRank (magicCat 3) := by
    let f : Fin 3 → ZMod 2 × ZMod 2 := fun i ↦ if i = 2 then (0, 0) else (1, 0)
    have h1T : ∀ b₁ b₂ : Bool,
        ⟪if b₁ then magicTPerp else magicT,
          (hermitianPauli (fun _ : Fin 1 ↦ (1, 0))).toLin (if b₂ then magicTPerp else magicT)⟫_ℂ =
          if b₁ = b₂ then (if b₁ then -((Real.sqrt 2 : ℂ)⁻¹) else ((Real.sqrt 2 : ℂ)⁻¹))
          else (if b₁ then Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)
            else -(Complex.I * ((Real.sqrt 2 : ℂ)⁻¹))) := by
      intro b₁ b₂
      rw [single_pauli_inner, single_pauli_apply, single_pauli_apply]
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      have hne01 : (0 : ZMod 2) ≠ 1 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have hs3 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = (2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by
        rw [pow_succ, sq, inv_sqrt2_sq_sm]
      cases b₁ <;> cases b₂ <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, magicT_eq, magicTPerp_eq,
          mkQubit_apply, Pi.zero_apply, zero_add, hne, hne01, h11, zero_mul, ZMod.val_zero,
          pow_zero, mul_one, true_and, Complex.star_def, map_neg, map_mul, map_inv₀,
          Complex.conj_ofReal, exp_I_pi_div_four_eq, map_add, map_one, Complex.conj_I] <;>
        ring_nf <;> simp only [hs3] <;> ring
    have hIT : ∀ b₁ b₂ : Bool,
        ⟪if b₁ then magicTPerp else magicT,
          (hermitianPauli (fun _ : Fin 1 ↦ (0, 0))).toLin (if b₂ then magicTPerp else magicT)⟫_ℂ =
          if b₁ = b₂ then 1 else 0 := by
      intro b₁ b₂
      have hP1 : hermitianPauli (fun _ : Fin 1 ↦ ((0 : ZMod 2), (0 : ZMod 2))) = 1 := by
        ext i <;> simp [hermitianPauli_eq, PauliOp.ofLocalFactors_def]
      rw [hP1, PauliOp.toLin_one, LinearMap.id_apply]
      have hTpT : ⟪magicTPerp, magicT⟫_ℂ = 0 := by
        rw [← inner_conj_symm, inner_magicT_perp, map_zero]
      cases b₁ <;> cases b₂ <;> simp [inner_magicT_perp, hTpT]
    have hexp : pauliExpectation (magicCat 3) f = (2 : ℂ)⁻¹ := by
      rw [pauliExpectation_eq, magicCat_eq, map_smul, map_add, inner_smul_left, inner_smul_right,
        inner_add_left, inner_add_right, inner_add_right, ← prodState_const magicT,
        ← prodState_const magicTPerp, inner_hermitianPauli_prodState,
        inner_hermitianPauli_prodState, inner_hermitianPauli_prodState,
        inner_hermitianPauli_prodState]
      simp only [Fin.prod_univ_three, f, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
      have hT_0 := h1T false false
      have hT_1 := h1T true true
      have hI_0 := hIT false false
      have hI_1 := hIT true true
      have hI_01 := hIT false true
      have hI_10 := hIT true false
      simp only [Bool.false_eq_true, ↓reduceIte] at hT_0 hT_1 hI_0 hI_1 hI_01
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hI_10
      rw [hT_0, hT_1, hI_0, hI_1, hI_01, hI_10]
      simp only [map_inv₀, Complex.conj_ofReal, mul_zero, add_zero, mul_one, mul_neg,
        neg_mul, neg_neg]
      rw [← mul_assoc, inv_sqrt2_sq_sm]; norm_num
    refine two_le_stabilizerRank_of_pauliExpectation (norm_magicCat (by omega)) (f := f) ?_ ?_
    · rw [hexp]; norm_num
    · rw [hexp]; norm_num
  omega

/-- Exact value `χ(cat_4) = 2` (`main.tex:327`). -/
theorem stabilizerRank_magicCat_four_eq : stabilizerRank (magicCat 4) = 2 := by
  have hle := stabilizerRank_magicCat_four_le
  have hge : 2 ≤ stabilizerRank (magicCat 4) := by
    rw [← stabilizerRank_magicCat_three_eq]; exact stabilizerRank_magicCat_le_succ 3
  omega

/-- **Eq. (315)** (`main.tex:315`): `χ(cat_8) ≤ 6` (via contracting `|cat_4⟩` and `|cat_6⟩` with
`⟨cat_2|`) and `χ(cat_7) ≤ 6`. -/
theorem stabilizerRank_magicCat_eight_le : stabilizerRank (magicCat 8) ≤ 6 := by
  have hstep := stabilizerRank_genCat_contract_le norm_magicT norm_magicTPerp inner_magicT_perp
    (a := 4) (b := 6) (by omega) (by omega)
  simp only [← magicCat_eq_genCat] at hstep
  rw [show (4 - 1) + (6 - 1) = 8 by omega, stabilizerRank_magicCat_two, one_mul] at hstep
  exact hstep.trans (Nat.mul_le_mul stabilizerRank_magicCat_four_le stabilizerRank_magicCat_six_le)

/-- `χ(cat_7) ≤ 6` (`main.tex:313`). -/
theorem stabilizerRank_magicCat_seven_le : stabilizerRank (magicCat 7) ≤ 6 :=
  (stabilizerRank_magicCat_le_succ 7).trans stabilizerRank_magicCat_eight_le

/-- `χ(T^{⊗ 3}) ≤ 3` (Table 1, `main.tex:168`). -/
theorem stabilizerRank_magicT_three_le : stabilizerRank (tensorPow magicT 3) ≤ 3 := by
  let ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)
  let φ₁ : QubitHilbert (Fin 3) := WithLp.toLp 2 fun x : Fin 3 → ZMod 2 ↦
    if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
    else if x = fun _ ↦ 1 then Complex.I ^ (3 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
    else 0
  let φ₂ : QubitHilbert (Fin 3) := canonicalTwoStabState 3 0 0
  let φ₃ : QubitHilbert (Fin 3) :=
    Matrix.toEuclideanLin (diagPhaseGate (n := 3) (fun _ ↦ 0) (fun _ _ ↦ 1)) φ₂
  have hφ₁ : IsStabilizerState φ₁ := isStabilizerState_ghzPhase (by omega) 3
  have hφ₂ : IsStabilizerState φ₂ := isStabilizerState_canonicalTwoStabState (by omega)
  have hφ₃ : IsStabilizerState φ₃ :=
    isStabilizerState_toEuclideanLin_of_clifford (isCliffordUnitary_diagPhaseGate _ _) hφ₂
  refine stabilizerRank_le_of_decomp ![φ₁, φ₂, φ₃]
    ![(1 - ω) / 2, (ω + Complex.I) / 2, (ω - Complex.I) / 2]
    (fun i ↦ by fin_cases i <;> assumption) ?_
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h34 : (3 : ZMod 4).val = 3 := by decide
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, Complex.I_sq, pow_one]; ring
  have h23 : (Real.sqrt ((2 : ℝ) ^ 3) : ℂ) = 2 * (Real.sqrt 2 : ℂ) := by
    have hr : Real.sqrt ((2 : ℝ) ^ 3) = 2 * Real.sqrt 2 := by
      rw [show (2 : ℝ) ^ 3 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    exact_mod_cast hr
  have hquad_mod : ∀ x : Fin 3 → ZMod 2,
      (∑ j : Fin 3, ∑ m ∈ Finset.Ioi j, (x j * x m).val) % 2 =
        (hammingNorm x * (hammingNorm x - 1) / 2) % 2 := by decide
  have hpow_mod : ∀ k : ℕ, (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k % 2) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul]
    norm_num
  have h1_iff : ∀ x : Fin 3 → ZMod 2, (x = fun _ ↦ 1) ↔ hammingNorm x = 3 := by decide
  have hw_le : ∀ x : Fin 3 → ZMod 2, hammingNorm x ≤ 3 := by decide
  ext x
  rw [magicT_eq, tensorPow_mkQubit_apply, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  change ((Real.sqrt 2 : ℂ)⁻¹) ^ (3 - hammingNorm x) * (((Real.sqrt 2 : ℂ)⁻¹) * ω) ^ hammingNorm x =
    ((1 - ω) / 2) * φ₁.ofLp x + ((ω + Complex.I) / 2) * φ₂.ofLp x +
      ((ω - Complex.I) / 2) *
        (Matrix.toEuclideanLin (diagPhaseGate (n := 3) (fun _ ↦ 0) (fun _ _ ↦ 1)) φ₂).ofLp x
  rw [diagPhaseGate_apply_ofLp]
  simp only [φ₁, φ₂, canonicalTwoStabState_apply, zero_mul, ZMod.val_zero, pow_zero,
    Finset.prod_const_one, one_mul, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
    zero_le, add_zero, true_and, ↓reduceIte, Nat.sub_zero, h23, mul_inv, h34, hI3,
    Finset.prod_pow_eq_pow_sum, hammingNorm_eq_zero.symm, h1_iff]
  rw [hpow_mod (∑ j : Fin 3, _), hquad_mod x, ← hpow_mod]
  have hω2 : ω ^ 2 = Complex.I := exp_I_pi_div_four_sq
  have hω3 : ω ^ 3 = Complex.I * ω := by rw [pow_succ, hω2, mul_comm]
  have hpow3 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = (2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [pow_succ, sq, inv_sqrt2_sq_sm]
  have hle := hw_le x
  set w := hammingNorm x
  interval_cases w
  · simp only [Nat.sub_zero, pow_zero, mul_one, ↓reduceIte, Nat.zero_sub, mul_zero, Nat.zero_div,
      hpow3]
    ring
  · simp only [Nat.reduceSub, pow_one, one_ne_zero, show (1 : ℕ) ≠ 3 by omega, ↓reduceIte,
      mul_zero, zero_add, Nat.zero_div, pow_zero, one_mul]
    rw [← mul_assoc, ← pow_succ, hpow3]; ring
  · simp only [Nat.reduceSub, pow_one, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 3 by omega,
      ↓reduceIte, mul_zero, zero_add, show (2 : ℕ) * 1 / 2 = 1 from rfl, mul_pow, hω2]
    rw [← mul_assoc, ← pow_succ', hpow3]; ring
  · simp only [Nat.sub_self, pow_zero, one_mul, OfNat.ofNat_ne_zero, ↓reduceIte,
      show (3 : ℕ) * 2 / 2 = 3 from rfl, mul_pow, hω3, hpow3]
    have hneg : (-1 : ℂ) ^ 3 = -1 := by norm_num
    rw [hneg]; ring

end SmallCats

/-! ### 3. Exact Pauli spectrum of `|cat_5⟩` and Appendix Lemma 2 (`χ(cat_5) > 2`) -/

section AppendixLemma2

private lemma singleT_pauli_val (p : ZMod 2 × ZMod 2) (b₁ b₂ : Bool) :
    ⟪if b₁ then magicTPerp else magicT,
      (hermitianPauli (fun _ : Fin 1 ↦ p)).toLin (if b₂ then magicTPerp else magicT)⟫_ℂ =
      if p = (0, 0) then (if b₁ = b₂ then 1 else 0)
      else if p = (0, 1) then (if b₁ = b₂ then 0 else 1)
      else if p = (1, 0) then
        if b₁ = b₂ then (if b₁ then -((Real.sqrt 2 : ℂ)⁻¹) else ((Real.sqrt 2 : ℂ)⁻¹))
        else (if b₁ then Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)
          else -(Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)))
      else
        if b₁ = b₂ then (if b₁ then -((Real.sqrt 2 : ℂ)⁻¹) else ((Real.sqrt 2 : ℂ)⁻¹))
        else (if b₁ then -(Complex.I * ((Real.sqrt 2 : ℂ)⁻¹))
          else Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)) := by
  have h14 : (1 : ZMod 4).val = 1 := by decide
  have h12 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  have hne01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, inv_sqrt2_sq_sm]
  have hs3 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = (2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [pow_succ, hs2]
  have hs4 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = (4 : ℂ)⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
  rw [single_pauli_inner, single_pauli_apply, single_pauli_apply]
  rcases pauli_pair_cases p with rfl | rfl | rfl | rfl <;>
    cases b₁ <;> cases b₂ <;>
    simp only [Prod.mk.injEq, hne, hne01, and_self, and_false, false_and,
      ZMod.val_zero, h12, h14, h11, zero_add, add_zero, mul_zero, mul_one, pow_zero, pow_one,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Pi.zero_apply, magicT_eq, magicTPerp_eq,
      mkQubit_apply, Complex.star_def, map_neg, map_mul, map_inv₀, map_add, map_one,
      Complex.conj_ofReal, Complex.conj_I, exp_I_pi_div_four_eq] <;>
    ring_nf <;>
    simp only [hI2, hs2, hs3, hs4] <;>
    ring

/-- Exact closed-form formula for `|⟨cat_5 | P_f | cat_5⟩|` (`main.tex:366`). -/
theorem norm_pauliExpectation_magicCat5 (f : Fin 5 → ZMod 2 × ZMod 2) :
    ‖pauliExpectation (magicCat 5) f‖ =
      if ((Finset.univ.filter fun i : Fin 5 ↦ f i = (0, 1)).card = 0 ∨
          (Finset.univ.filter fun i : Fin 5 ↦ f i = (0, 0)).card = 0) ∧
          Even (Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1).card then
        ((2 : ℝ)⁻¹) ^ ((Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1).card / 2)
      else 0 := by
  let sI := Finset.univ.filter fun i : Fin 5 ↦ f i = (0, 0)
  let sZ := Finset.univ.filter fun i : Fin 5 ↦ f i = (0, 1)
  let sX := Finset.univ.filter fun i : Fin 5 ↦ f i = (1, 0)
  let sY := Finset.univ.filter fun i : Fin 5 ↦ f i = (1, 1)
  let sXY := Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1
  have hsXY_eq : sXY.card = sX.card + sY.card := by
    have hunion : sXY = sX ∪ sY := by
      ext i; simp only [sXY, sX, sY, Finset.mem_filter, mem_univ, true_and, Finset.mem_union]
      rcases pauli_pair_cases (f i) with h | h | h | h <;> simp [h]
    have hdisj : Disjoint sX sY := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      have := e1.symm.trans e2; simp at this
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hsum5 : sI.card + sZ.card + sXY.card = 5 := by
    have hunion : (Finset.univ : Finset (Fin 5)) = sI ∪ (sZ ∪ sXY) := by
      ext i; simp only [sI, sZ, sXY, Finset.mem_union, Finset.mem_filter, mem_univ, true_and,
        true_iff]
      rcases pauli_pair_cases (f i) with h | h | h | h <;> simp [h]
    have hd1 : Disjoint sI (sZ ∪ sXY) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      simp only [sZ, sXY, Finset.mem_union, Finset.mem_filter, mem_univ, true_and] at h2
      rcases h2 with e2 | e2 <;> simp [e1] at e2
    have hd2 : Disjoint sZ sXY := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      simp [e1] at e2
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd2] at hcard
    omega
  rw [pauliExpectation_eq, magicCat_eq, map_smul, map_add, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_add_right, ← prodState_const magicT,
    ← prodState_const magicTPerp, inner_hermitianPauli_prodState, inner_hermitianPauli_prodState,
    inner_hermitianPauli_prodState, inner_hermitianPauli_prodState]
  have hdiag : (∏ i : Fin 5, ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ) +
      (∏ i : Fin 5, ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ) =
      if sZ.card = 0 ∧ Even sXY.card then 2 * ((Real.sqrt 2 : ℂ)⁻¹) ^ sXY.card else 0 := by
    by_cases hZ : sZ.card = 0
    · have hnoZ : ∀ i : Fin 5, f i ≠ (0, 1) := fun i hi ↦ by
        have : i ∈ sZ := Finset.mem_filter.mpr ⟨mem_univ i, hi⟩
        have := Finset.card_pos.mpr ⟨i, this⟩; omega
      have hT : (∏ i : Fin 5, ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ) =
          ((Real.sqrt 2 : ℂ)⁻¹) ^ sXY.card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 5 ↦ (f i).1 = 1)]
        have h1 : (∏ i ∈ sXY, ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ) =
            ((Real.sqrt 2 : ℂ)⁻¹) ^ sXY.card := by
          calc
            _ = ∏ _i ∈ sXY, ((Real.sqrt 2 : ℂ)⁻¹) := Finset.prod_congr rfl fun i hi ↦ by
                have h := singleT_pauli_val (f i) false false
                have h1i : (f i).1 = 1 := (Finset.mem_filter.mp hi).2
                rcases pauli_pair_cases (f i) with e | e | e | e
                · simp [e] at h1i
                · simp [e] at h1i
                · simpa [e] using h
                · simpa [e] using h
            _ = _ := Finset.prod_const _
        have h0 : (∏ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬ (f i).1 = 1),
              ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            have h := singleT_pauli_val (f i) false false
            have h0i : (f i).1 ≠ 1 := (Finset.mem_filter.mp hi).2
            rcases pauli_pair_cases (f i) with e | e | e | e
            · simpa [e] using h
            · exact absurd e (hnoZ i)
            · simp [e] at h0i
            · simp [e] at h0i
        rw [h1, h0, mul_one]
      have hTp : (∏ i : Fin 5,
            ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ) =
          (-1 : ℂ) ^ sXY.card * ((Real.sqrt 2 : ℂ)⁻¹) ^ sXY.card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 5 ↦ (f i).1 = 1)]
        have h1 : (∏ i ∈ sXY,
              ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ) =
            (-1 : ℂ) ^ sXY.card * ((Real.sqrt 2 : ℂ)⁻¹) ^ sXY.card := by
          calc
            _ = ∏ _i ∈ sXY, (-((Real.sqrt 2 : ℂ)⁻¹)) := Finset.prod_congr rfl fun i hi ↦ by
                have h := singleT_pauli_val (f i) true true
                have h1i : (f i).1 = 1 := (Finset.mem_filter.mp hi).2
                rcases pauli_pair_cases (f i) with e | e | e | e
                · simp [e] at h1i
                · simp [e] at h1i
                · simpa [e] using h
                · simpa [e] using h
            _ = (-((Real.sqrt 2 : ℂ)⁻¹)) ^ sXY.card := Finset.prod_const _
            _ = _ := by rw [neg_eq_neg_one_mul, mul_pow]
        have h0 : (∏ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬ (f i).1 = 1),
              ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            have h := singleT_pauli_val (f i) true true
            have h0i : (f i).1 ≠ 1 := (Finset.mem_filter.mp hi).2
            rcases pauli_pair_cases (f i) with e | e | e | e
            · simpa [e] using h
            · exact absurd e (hnoZ i)
            · simp [e] at h0i
            · simp [e] at h0i
        rw [h1, h0, mul_one]
      rw [hT, hTp]
      by_cases hev : Even sXY.card
      · simp only [hZ, hev, and_self, ↓reduceIte, Even.neg_one_pow hev, one_mul]; ring
      · simp only [hZ, hev, and_false, ↓reduceIte, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)]
        ring
    · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hZ)
      have hf0 : f i₀ = (0, 1) := (Finset.mem_filter.mp hi₀).2
      have h1 : ∏ i : Fin 5, ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ = 0 :=
        Finset.prod_eq_zero (mem_univ i₀) (by
          have h := singleT_pauli_val (f i₀) false false; simpa [hf0] using h)
      have h2 : ∏ i : Fin 5,
          ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ = 0 :=
        Finset.prod_eq_zero (mem_univ i₀) (by
          have h := singleT_pauli_val (f i₀) true true; simpa [hf0] using h)
      simp [hZ, h1, h2]
  have hoff : (∏ i : Fin 5, ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ) +
      (∏ i : Fin 5, ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ) =
      if sI.card = 0 ∧ Even sXY.card then
        2 * (-1 : ℂ) ^ sX.card * Complex.I ^ sXY.card * ((Real.sqrt 2 : ℂ)⁻¹) ^ sXY.card
      else 0 := by
    by_cases hI : sI.card = 0
    · have hnoI : ∀ i : Fin 5, f i ≠ (0, 0) := fun i hi ↦ by
        have : i ∈ sI := Finset.mem_filter.mpr ⟨mem_univ i, hi⟩
        have := Finset.card_pos.mpr ⟨i, this⟩; omega
      have hTTp : (∏ i : Fin 5,
            ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ) =
          (-1 : ℂ) ^ sX.card * Complex.I ^ sXY.card * ((Real.sqrt 2 : ℂ)⁻¹) ^ sXY.card := by
        have hfac : ∀ i : Fin 5,
            ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ =
              (if f i = (1, 0) then (-1 : ℂ) else 1) *
                (if (f i).1 = 1 then Complex.I * ((Real.sqrt 2 : ℂ)⁻¹) else 1) := fun i ↦ by
          have h := singleT_pauli_val (f i) false true
          rcases pauli_pair_cases (f i) with e | e | e | e
          · exact absurd e (hnoI i)
          · simpa [e] using h
          · simpa [e] using h
          · simpa [e] using h
        simp_rw [hfac, Finset.prod_mul_distrib]
        have hp1 : (∏ i : Fin 5, if f i = (1, 0) then (-1 : ℂ) else 1) = (-1 : ℂ) ^ sX.card := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 5 ↦ f i = (1, 0))]
          have ha : (∏ i ∈ sX, if f i = (1, 0) then (-1 : ℂ) else 1) = (-1 : ℂ) ^ sX.card := by
            calc
              _ = ∏ _i ∈ sX, (-1 : ℂ) := Finset.prod_congr rfl fun i hi ↦ by
                  simp [(Finset.mem_filter.mp hi).2]
              _ = _ := Finset.prod_const _
          have hb : (∏ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬ f i = (1, 0)),
              if f i = (1, 0) then (-1 : ℂ) else 1) = 1 :=
            Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
          rw [ha, hb, mul_one]
        have hp2 : (∏ i : Fin 5, if (f i).1 = 1 then Complex.I * ((Real.sqrt 2 : ℂ)⁻¹) else 1) =
            Complex.I ^ sXY.card * ((Real.sqrt 2 : ℂ)⁻¹) ^ sXY.card := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 5 ↦ (f i).1 = 1)]
          have ha : (∏ i ∈ sXY, if (f i).1 = 1 then Complex.I * ((Real.sqrt 2 : ℂ)⁻¹) else 1) =
              (Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)) ^ sXY.card := by
            calc
              _ = ∏ _i ∈ sXY, (Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)) :=
                  Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
              _ = _ := Finset.prod_const _
          have hb : (∏ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬ (f i).1 = 1),
              if (f i).1 = 1 then Complex.I * ((Real.sqrt 2 : ℂ)⁻¹) else 1) = 1 :=
            Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
          rw [ha, hb, mul_one, mul_pow]
        rw [hp1, hp2, mul_assoc]
      have hTpT : (∏ i : Fin 5,
            ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ) =
          (-1 : ℂ) ^ sY.card * Complex.I ^ sXY.card * ((Real.sqrt 2 : ℂ)⁻¹) ^ sXY.card := by
        have hfac : ∀ i : Fin 5,
            ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ =
              (if f i = (1, 1) then (-1 : ℂ) else 1) *
                (if (f i).1 = 1 then Complex.I * ((Real.sqrt 2 : ℂ)⁻¹) else 1) := fun i ↦ by
          have h := singleT_pauli_val (f i) true false
          rcases pauli_pair_cases (f i) with e | e | e | e
          · exact absurd e (hnoI i)
          · simpa [e] using h
          · simpa [e] using h
          · simpa [e] using h
        simp_rw [hfac, Finset.prod_mul_distrib]
        have hp1 : (∏ i : Fin 5, if f i = (1, 1) then (-1 : ℂ) else 1) = (-1 : ℂ) ^ sY.card := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 5 ↦ f i = (1, 1))]
          have ha : (∏ i ∈ sY, if f i = (1, 1) then (-1 : ℂ) else 1) = (-1 : ℂ) ^ sY.card := by
            calc
              _ = ∏ _i ∈ sY, (-1 : ℂ) := Finset.prod_congr rfl fun i hi ↦ by
                  simp [(Finset.mem_filter.mp hi).2]
              _ = _ := Finset.prod_const _
          have hb : (∏ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬ f i = (1, 1)),
              if f i = (1, 1) then (-1 : ℂ) else 1) = 1 :=
            Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
          rw [ha, hb, mul_one]
        have hp2 : (∏ i : Fin 5, if (f i).1 = 1 then Complex.I * ((Real.sqrt 2 : ℂ)⁻¹) else 1) =
            Complex.I ^ sXY.card * ((Real.sqrt 2 : ℂ)⁻¹) ^ sXY.card := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 5 ↦ (f i).1 = 1)]
          have ha : (∏ i ∈ sXY, if (f i).1 = 1 then Complex.I * ((Real.sqrt 2 : ℂ)⁻¹) else 1) =
              (Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)) ^ sXY.card := by
            calc
              _ = ∏ _i ∈ sXY, (Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)) :=
                  Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
              _ = _ := Finset.prod_const _
          have hb : (∏ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬ (f i).1 = 1),
              if (f i).1 = 1 then Complex.I * ((Real.sqrt 2 : ℂ)⁻¹) else 1) = 1 :=
            Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
          rw [ha, hb, mul_one, mul_pow]
        rw [hp1, hp2, mul_assoc]
      rw [hTTp, hTpT]
      by_cases hev : Even sXY.card
      · simp only [hI, hev, and_self, ↓reduceIte]
        have hsame : (-1 : ℂ) ^ sY.card = (-1 : ℂ) ^ sX.card := by
          have hadd : (-1 : ℂ) ^ sX.card * (-1 : ℂ) ^ sY.card = 1 := by
            rw [← pow_add, ← hsXY_eq, Even.neg_one_pow hev]
          have hsq : (-1 : ℂ) ^ sX.card * (-1 : ℂ) ^ sX.card = 1 := by
            rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨sX.card, by omega⟩]
          calc
            (-1 : ℂ) ^ sY.card =
                ((-1 : ℂ) ^ sX.card * (-1 : ℂ) ^ sX.card) * (-1 : ℂ) ^ sY.card := by
              rw [hsq, one_mul]
            _ = (-1 : ℂ) ^ sX.card * ((-1 : ℂ) ^ sX.card * (-1 : ℂ) ^ sY.card) := by ring
            _ = (-1 : ℂ) ^ sX.card := by rw [hadd, mul_one]
        rw [hsame]; ring
      · simp only [hI, hev, and_false, ↓reduceIte]
        have hopp : (-1 : ℂ) ^ sY.card = -((-1 : ℂ) ^ sX.card) := by
          have hadd : (-1 : ℂ) ^ sX.card * (-1 : ℂ) ^ sY.card = -1 := by
            rw [← pow_add, ← hsXY_eq, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)]
          have hsq : (-1 : ℂ) ^ sX.card * (-1 : ℂ) ^ sX.card = 1 := by
            rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨sX.card, by omega⟩]
          calc
            (-1 : ℂ) ^ sY.card =
                ((-1 : ℂ) ^ sX.card * (-1 : ℂ) ^ sX.card) * (-1 : ℂ) ^ sY.card := by
              rw [hsq, one_mul]
            _ = (-1 : ℂ) ^ sX.card * ((-1 : ℂ) ^ sX.card * (-1 : ℂ) ^ sY.card) := by ring
            _ = -((-1 : ℂ) ^ sX.card) := by rw [hadd]; ring
        rw [hopp]; ring
    · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hI)
      have hf0 : f i₀ = (0, 0) := (Finset.mem_filter.mp hi₀).2
      have h1 : ∏ i : Fin 5,
          ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ = 0 :=
        Finset.prod_eq_zero (mem_univ i₀) (by
          have h := singleT_pauli_val (f i₀) false true; simpa [hf0] using h)
      have h2 : ∏ i : Fin 5,
          ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ = 0 :=
        Finset.prod_eq_zero (mem_univ i₀) (by
          have h := singleT_pauli_val (f i₀) true false; simpa [hf0] using h)
      simp [hI, h1, h2]
  have hrearr :
      ((starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) *
        (((Real.sqrt 2 : ℂ)⁻¹) *
          ((∏ i : Fin 5, ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ) +
            (∏ i : Fin 5, ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ) +
            ((∏ i : Fin 5, ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ) +
              (∏ i : Fin 5,
                ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ))))) =
      (2 : ℂ)⁻¹ *
        (((∏ i : Fin 5, ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ) +
          (∏ i : Fin 5, ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ)) +
        ((∏ i : Fin 5, ⟪magicT, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicTPerp⟫_ℂ) +
          (∏ i : Fin 5, ⟪magicTPerp, (hermitianPauli (fun _ : Fin 1 ↦ f i)).toLin magicT⟫_ℂ))) := by
    simp only [map_inv₀, Complex.conj_ofReal]
    rw [← mul_assoc, inv_sqrt2_sq_sm]; ring
  rw [hrearr, hdiag, hoff]
  have hnorm_pow : ∀ k : ℕ, ‖((Real.sqrt 2 : ℂ)⁻¹) ^ (2 * k)‖ = ((2 : ℝ)⁻¹) ^ k := fun k ↦ by
    rw [pow_mul, sq, inv_sqrt2_sq_sm, norm_pow, norm_inv, Complex.norm_ofNat]
  change ‖_‖ = if (sZ.card = 0 ∨ sI.card = 0) ∧ Even sXY.card then
      ((2 : ℝ)⁻¹) ^ (sXY.card / 2) else 0
  by_cases hcond : (sZ.card = 0 ∨ sI.card = 0) ∧ Even sXY.card
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    rcases hcond with ⟨hZI, ⟨k, hk⟩⟩
    have hxy2k : sXY.card = 2 * k := by omega
    have hdiv : sXY.card / 2 = k := by omega
    have hev : Even sXY.card := ⟨k, hk⟩
    rw [hdiv]
    rcases hZI with hZ0 | hI0
    · have hIne0 : sI.card ≠ 0 := by omega
      simp only [hZ0, hIne0, hev, and_self, false_and, ↓reduceIte, add_zero, ← mul_assoc,
        inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
      rw [hxy2k]
      exact hnorm_pow k
    · have hZne0 : sZ.card ≠ 0 := by omega
      simp only [hI0, hZne0, hev, and_self, false_and, ↓reduceIte, zero_add]
      rw [show (2 : ℂ)⁻¹ * (2 * (-1 : ℂ) ^ sX.card * Complex.I ^ sXY.card *
          ((Real.sqrt 2 : ℂ)⁻¹) ^ sXY.card) =
          ((-1 : ℂ) ^ sX.card * Complex.I ^ sXY.card) * ((Real.sqrt 2 : ℂ)⁻¹) ^ sXY.card by ring,
        norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_pow, Complex.norm_I,
        one_pow, one_mul, one_mul, hxy2k]
      exact hnorm_pow k
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    have h1 : ¬ (sZ.card = 0 ∧ Even sXY.card) := fun ⟨hZ, hE⟩ ↦ hcond ⟨Or.inl hZ, hE⟩
    have h2 : ¬ (sI.card = 0 ∧ Even sXY.card) := fun ⟨hI, hE⟩ ↦ hcond ⟨Or.inr hI, hE⟩
    simp only [h1, h2, ↓reduceIte, add_zero, mul_zero, norm_zero]

/-- **Eq. (366)** (`main.tex:366`): `|⟨cat_5 | P | cat_5⟩| ∈ {0, 1/4, 1/2, 1}` for every
5-qubit Pauli `P`. -/
theorem norm_pauliExpectation_magicCat5_mem (f : Fin 5 → ZMod 2 × ZMod 2) :
    ‖pauliExpectation (magicCat 5) f‖ = 0 ∨ ‖pauliExpectation (magicCat 5) f‖ = 1 / 4 ∨
      ‖pauliExpectation (magicCat 5) f‖ = 1 / 2 ∨ ‖pauliExpectation (magicCat 5) f‖ = 1 := by
  rw [norm_pauliExpectation_magicCat5]
  split_ifs with h
  · have hle : (Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1).card ≤ 5 := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1)
    rcases h.2 with ⟨k, hk⟩
    have hk_le : k ≤ 2 := by omega
    have hdiv : (Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1).card / 2 = k := by omega
    rw [hdiv]
    interval_cases k <;> norm_num
  · left; rfl

/-- Multiplicity in `absPauliSpectrum ψ` equals the cardinality of the matching Pauli filter. -/
theorem absPauliSpectrum_count_eq_card {n : ℕ} (ψ : QubitHilbert (Fin n)) (v : ℝ) :
    (absPauliSpectrum ψ).count v =
      (Finset.univ.filter fun f : Fin n → ZMod 2 × ZMod 2 ↦
        ‖pauliExpectation ψ f‖ = v).card := by
  rw [absPauliSpectrum_eq, Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ ↦ eq_comm

/-- Exactly `2` five-qubit Paulis satisfy `|⟨cat_5 | P | cat_5⟩| = 1` (`I^{⊗ 5}` and `Z^{⊗ 5}`). -/
theorem count_one_absPauliSpectrum_magicCat5 :
    (absPauliSpectrum (magicCat 5)).count 1 = 2 := by
  rw [absPauliSpectrum_count_eq_card]
  have hset : (Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
        ‖pauliExpectation (magicCat 5) f‖ = 1) =
      {(fun _ ↦ (0, 0)), (fun _ ↦ (0, 1))} := by
    ext f
    simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [norm_pauliExpectation_magicCat5]
    constructor
    · intro h
      split_ifs at h with hc
      · have hdiv0 : (Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1).card / 2 = 0 := by
          by_contra hne
          have hpos : 1 ≤ (Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1).card / 2 := by omega
          have hlt : ((2 : ℝ)⁻¹) ^ ((Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1).card / 2) ≤
              (2 : ℝ)⁻¹ := by
            calc
              _ ≤ ((2 : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) hpos
              _ = (2 : ℝ)⁻¹ := pow_one _
          linarith
        rcases hc.2 with ⟨k, hk⟩
        have hxy0 : (Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1).card = 0 := by omega
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hxy0
        rcases hc.1 with hZ0 | hI0
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hZ0
          left; ext i
          · have h1 := hxy0 (mem_univ i)
            have h2 := hZ0 (mem_univ i)
            rcases pauli_pair_cases (f i) with e | e | e | e <;> simp [e] at h1 h2 ⊢
          · have h1 := hxy0 (mem_univ i)
            have h2 := hZ0 (mem_univ i)
            rcases pauli_pair_cases (f i) with e | e | e | e <;> simp [e] at h1 h2 ⊢
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hI0
          right; ext i
          · have h1 := hxy0 (mem_univ i)
            have h2 := hI0 (mem_univ i)
            rcases pauli_pair_cases (f i) with e | e | e | e <;> simp [e] at h1 h2 ⊢
          · have h1 := hxy0 (mem_univ i)
            have h2 := hI0 (mem_univ i)
            rcases pauli_pair_cases (f i) with e | e | e | e <;> simp [e] at h1 h2 ⊢
      · norm_num at h
    · rintro (rfl | rfl)
      · simp
      · simp
  rw [hset, Finset.card_pair (by decide)]

/-- Exactly `782` five-qubit Paulis satisfy `⟨cat_5 | P | cat_5⟩ = 0` (`main.tex:397`). -/
theorem count_zero_absPauliSpectrum_magicCat5 :
    (absPauliSpectrum (magicCat 5)).count 0 = 782 := by
  rw [absPauliSpectrum_count_eq_card]
  let nzZ : Finset (Fin 5 → ZMod 2 × ZMod 2) :=
    Finset.univ.filter fun f ↦
      (Finset.univ.filter fun i : Fin 5 ↦ f i = (0, 1)).card = 0 ∧
        Even (Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1).card
  let nzI : Finset (Fin 5 → ZMod 2 × ZMod 2) :=
    Finset.univ.filter fun f ↦
      (Finset.univ.filter fun i : Fin 5 ↦ f i = (0, 0)).card = 0 ∧
        Even (Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1).card
  have hcomp : (Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
        ‖pauliExpectation (magicCat 5) f‖ = 0) = (nzZ ∪ nzI)ᶜ := by
    ext f
    simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_compl, Finset.mem_union, nzZ, nzI]
    rw [norm_pauliExpectation_magicCat5]
    split_ifs with h
    · have hne : ((2 : ℝ)⁻¹) ^ ((Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1).card / 2) ≠ 0 := by
        positivity
      tauto
    · tauto
  have hdisj : Disjoint nzZ nzI := by
    rw [Finset.disjoint_left]; intro f h1 h2
    have hZ0 := (Finset.mem_filter.mp h1).2.1
    have hI0 := (Finset.mem_filter.mp h2).2.1
    have hEv := (Finset.mem_filter.mp h1).2.2
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hZ0 hI0
    have hall : ∀ i : Fin 5, (f i).1 = 1 := fun i ↦ by
      have hni := hI0 (mem_univ i)
      have hnz := hZ0 (mem_univ i)
      rcases pauli_pair_cases (f i) with e | e | e | e
      · exact absurd e hni
      · exact absurd e hnz
      · simp [e]
      · simp [e]
    have h5 : (Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1).card = 5 := by
      have : Finset.univ.filter (fun i : Fin 5 ↦ (f i).1 = 1) = Finset.univ := by
        ext i; simp [hall i]
      rw [this, Finset.card_univ, Fintype.card_fin]
    rw [h5] at hEv; exact (by decide : ¬ Even 5) hEv
  have hcard_Z : nzZ.card = 121 := by
    have hpart : nzZ =
        (Finset.univ.filter fun S : Finset (Fin 5) ↦ Even S.card).biUnion fun S ↦
          Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
            (∀ i ∈ S, (f i).1 = 1) ∧ ∀ i ∉ S, f i = (0, 0) := by
      ext f
      simp only [nzZ, Finset.mem_filter, mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨hZ0, hEv⟩
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hZ0
        refine ⟨Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1, hEv, fun i hi ↦
          (Finset.mem_filter.mp hi).2, fun i hi ↦ ?_⟩
        have h1 : (f i).1 ≠ 1 := fun h ↦ hi (Finset.mem_filter.mpr ⟨mem_univ i, h⟩)
        have h2 : f i ≠ (0, 1) := hZ0 (mem_univ i)
        rcases pauli_pair_cases (f i) with e | e | e | e
        · exact e
        · exact absurd e h2
        · simp [e] at h1
        · simp [e] at h1
      · rintro ⟨S, hEv, h1, h0⟩
        have hfil : Finset.univ.filter (fun i : Fin 5 ↦ (f i).1 = 1) = S := by
          ext i; simp only [Finset.mem_filter, mem_univ, true_and]
          exact ⟨fun hi ↦ by by_contra hni; have := h0 i hni; simp [this] at hi, h1 i⟩
        refine ⟨?_, hfil ▸ hEv⟩
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hfi
        by_cases hi : i ∈ S
        · have := h1 i hi; simp [hfi] at this
        · have := h0 i hi; simp [hfi] at this
    rw [hpart, Finset.card_biUnion]
    · have hfiber : ∀ S : Finset (Fin 5),
          (Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
            (∀ i ∈ S, (f i).1 = 1) ∧ ∀ i ∉ S, f i = (0, 0)).card = 2 ^ S.card := fun S ↦ by
        have hbij : (Finset.univ.filter fun f : Fin 5 → ZMod 2 × ZMod 2 ↦
            (∀ i ∈ S, (f i).1 = 1) ∧ ∀ i ∉ S, f i = (0, 0)).card =
            Fintype.card (S → ZMod 2) := by
          refine Finset.card_bij (fun f _ i ↦ (f i.1).2) (fun _ _ ↦ mem_univ _) ?_ ?_
          · intro f₁ hf₁ f₂ hf₂ h
            have a1 := (Finset.mem_filter.mp hf₁).2
            have a2 := (Finset.mem_filter.mp hf₂).2
            ext i
            · by_cases hi : i ∈ S
              · rw [a1.1 i hi, a2.1 i hi]
              · rw [a1.2 i hi, a2.2 i hi]
            · by_cases hi : i ∈ S
              · exact congrFun h ⟨i, hi⟩
              · rw [a1.2 i hi, a2.2 i hi]
          · intro g _
            refine ⟨fun i ↦ if h : i ∈ S then (1, g ⟨i, h⟩) else (0, 0), ?_, ?_⟩
            · simp only [Finset.mem_filter, mem_univ, true_and]
              exact ⟨fun i hi ↦ by simp [hi], fun i hi ↦ by simp [hi]⟩
            · ext ⟨i, hi⟩; simp [hi]
        rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_coe]
      rw [Finset.sum_congr rfl fun S _ ↦ hfiber S]
      decide
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro f h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      apply hne; ext i
      constructor
      · intro hi; by_contra h2i; have e1 := a1.1 i hi; have e2 := a2.2 i h2i; simp [e2] at e1
      · intro hi; by_contra h1i; have e2 := a2.1 i hi; have e1 := a1.2 i h1i; simp [e1] at e2
  have hcard_I : nzI.card = 121 := by
    have hbij : nzI.card = nzZ.card := by
      let swap : (Fin 5 → ZMod 2 × ZMod 2) → (Fin 5 → ZMod 2 × ZMod 2) := fun f i ↦
        if (f i).1 = 0 then (0, (f i).2 + 1) else f i
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have hswap_inv : ∀ f, swap (swap f) = f := fun f ↦ funext fun i ↦ by
        rcases pauli_pair_cases (f i) with e | e | e | e <;> simp [swap, e, h11]
      refine Finset.card_bij (fun f _ ↦ swap f) ?_ ?_ ?_
      · intro f hf
        have hI0 := (Finset.mem_filter.mp hf).2.1
        have hEv := (Finset.mem_filter.mp hf).2.2
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hI0
        simp only [nzZ, Finset.mem_filter, mem_univ, true_and]
        have hfil_xy : (Finset.univ.filter fun i : Fin 5 ↦ (swap f i).1 = 1) =
            Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1 := by
          ext i; simp only [Finset.mem_filter, mem_univ, true_and, swap]
          rcases pauli_pair_cases (f i) with e | e | e | e <;> simp [e]
        refine ⟨?_, hfil_xy ▸ hEv⟩
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hsw
        have hf0 : f i = (0, 0) := by
          rcases pauli_pair_cases (f i) with e | e | e | e <;> simp [swap, e, h11] at hsw ⊢
        exact hI0 (mem_univ i) hf0
      · intro f₁ _ f₂ _ h; rw [← hswap_inv f₁, ← hswap_inv f₂, h]
      · intro f hf
        refine ⟨swap f, ?_, hswap_inv f⟩
        have hZ0 := (Finset.mem_filter.mp hf).2.1
        have hEv := (Finset.mem_filter.mp hf).2.2
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hZ0
        simp only [nzI, Finset.mem_filter, mem_univ, true_and]
        have hfil_xy : (Finset.univ.filter fun i : Fin 5 ↦ (swap f i).1 = 1) =
            Finset.univ.filter fun i : Fin 5 ↦ (f i).1 = 1 := by
          ext i; simp only [Finset.mem_filter, mem_univ, true_and, swap]
          rcases pauli_pair_cases (f i) with e | e | e | e <;> simp [e]
        refine ⟨?_, hfil_xy ▸ hEv⟩
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hsw
        have hf1 : f i = (0, 1) := by
          rcases pauli_pair_cases (f i) with e | e | e | e <;> simp [swap, e, h11] at hsw ⊢
        exact hZ0 (mem_univ i) hf1
    rw [hbij, hcard_Z]
  rw [hcomp, Finset.card_compl, Finset.card_union_of_disjoint hdisj, hcard_Z, hcard_I]
  have htot : Fintype.card (Fin 5 → ZMod 2 × ZMod 2) = 1024 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [htot]

private lemma fun_zero_eq : (fun _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := rfl

/-- Single-qubit Pauli expectation `⟨0| P |0⟩`. -/
theorem single_std_pauli_00 (p : ZMod 2 × ZMod 2) :
    ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ p)).toLin ket0⟫_ℂ =
      if p.1 = 0 then 1 else 0 := by
  rw [single_pauli_inner, single_pauli_apply, single_pauli_apply]
  have h12 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
  have h14 : (1 : ZMod 4).val = 1 := by decide
  have h01 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≠ 0 := by decide
  rcases pauli_pair_cases p with rfl | rfl | rfl | rfl <;>
    simp [ket0_eq_ket, ket_apply, fun_zero_eq, h01, h12, h14]

/-- Single-qubit Pauli expectation `⟨1| P |1⟩`. -/
theorem single_std_pauli_11 (p : ZMod 2 × ZMod 2) :
    ⟪ket1, (hermitianPauli (fun _ : Fin 1 ↦ p)).toLin ket1⟫_ℂ =
      if p = (0, 0) then 1 else if p = (0, 1) then -1 else 0 := by
  rw [single_pauli_inner, single_pauli_apply, single_pauli_apply]
  have h12 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
  have h14 : (1 : ZMod 4).val = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : Fin 1 → ZMod 2) ≠ fun _ ↦ 1 := by decide
  rcases pauli_pair_cases p with rfl | rfl | rfl | rfl <;>
    simp [ket1_eq_ket, ket_apply, fun_zero_eq, h01, h12, h14, h11]

/-- Single-qubit Pauli expectation `⟨+| P |+⟩`. -/
theorem single_std_pauli_pp (p : ZMod 2 × ZMod 2) :
    ⟪ketPlus, (hermitianPauli (fun _ : Fin 1 ↦ p)).toLin ketPlus⟫_ℂ =
      if p.2 = 0 then 1 else 0 := by
  rw [single_pauli_inner, single_pauli_apply, single_pauli_apply]
  have h12 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
  have h14 : (1 : ZMod 4).val = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases pauli_pair_cases p with rfl | rfl | rfl | rfl <;>
    simp [ketPlus_eq, h12, h14, h11, Complex.conj_ofReal]
  · linear_combination 2 * inv_sqrt2_sq_sm
  · linear_combination 2 * inv_sqrt2_sq_sm

/-- Single-qubit Pauli transition element `⟨0| P |1⟩`. -/
theorem single_std_pauli_01 (p : ZMod 2 × ZMod 2) :
    ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ p)).toLin ket1⟫_ℂ =
      if p = (1, 0) then 1 else if p = (1, 1) then -Complex.I else 0 := by
  rw [single_pauli_inner, single_pauli_apply, single_pauli_apply]
  have h12 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
  have h14 : (1 : ZMod 4).val = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : Fin 1 → ZMod 2) ≠ fun _ ↦ 1 := by decide
  have h10 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≠ 0 := by decide
  rcases pauli_pair_cases p with rfl | rfl | rfl | rfl <;>
    simp [ket0_eq_ket, ket1_eq_ket, ket_apply, fun_zero_eq, h01, h10, h12, h14, h11]

/-- Single-qubit Pauli transition element `⟨0| P |+⟩`. -/
theorem single_std_pauli_0p (p : ZMod 2 × ZMod 2) :
    ⟪ket0, (hermitianPauli (fun _ : Fin 1 ↦ p)).toLin ketPlus⟫_ℂ =
      ((Real.sqrt 2 : ℂ)⁻¹) * (if p = (1, 1) then -Complex.I else 1) := by
  rw [single_pauli_inner, single_pauli_apply, single_pauli_apply]
  have h12 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
  have h14 : (1 : ZMod 4).val = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≠ 0 := by decide
  rcases pauli_pair_cases p with rfl | rfl | rfl | rfl <;>
    simp [ket0_eq_ket, ketPlus_eq, ket_apply, fun_zero_eq, h10, h12, h14, h11]
  ring

/-- `canonicalTwoStabState n a b` expressed as a product state `|1^a 0^b +^{n-a-b}⟩`. -/
theorem canonicalTwoStabState_eq_prodState {n a b : ℕ} (hab : a + b ≤ n) :
    canonicalTwoStabState n a b =
      prodState fun i : Fin n ↦
        if i.val < a then ket1 else if i.val < a + b then ket0 else ketPlus := by
  ext x
  rw [canonicalTwoStabState_apply, prodState_apply]
  split_ifs with hc
  · have hfac : ∀ i : Fin n,
        (if i.val < a then ket1 else if i.val < a + b then ket0 else ketPlus).ofLp (fun _ ↦ x i) =
          if a + b ≤ i.val then ((Real.sqrt 2 : ℂ)⁻¹) else 1 := fun i ↦ by
      by_cases h1 : i.val < a
      · have hnot : ¬ a + b ≤ i.val := by omega
        simp [h1, hnot, hc.1 i h1, ket1_eq_ket, ket_apply]
      · by_cases h2 : i.val < a + b
        · have hnot : ¬ a + b ≤ i.val := by omega
          simp [h1, h2, hnot, hc.2 i (by omega) h2, ket0_eq_ket, ket_apply, fun_zero_eq]
        · have hge : a + b ≤ i.val := by omega
          rcases zmod2_cases_sm (x i) with hx | hx <;>
            simp [h1, h2, hge, hx, ketPlus_eq]
    simp_rw [hfac]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ a + b ≤ i.val)]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ a + b ≤ i.val),
        if a + b ≤ i.val then ((Real.sqrt 2 : ℂ)⁻¹) else 1) =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ (Finset.univ.filter (fun i : Fin n ↦ a + b ≤ i.val)).card := by
      calc
        _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ a + b ≤ i.val), ((Real.sqrt 2 : ℂ)⁻¹) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        _ = _ := Finset.prod_const _
    have h0 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ a + b ≤ i.val),
        if a + b ≤ i.val then ((Real.sqrt 2 : ℂ)⁻¹) else 1) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    have hcard : (Finset.univ.filter (fun i : Fin n ↦ a + b ≤ i.val)).card = n - a - b := by
      refine (Finset.card_bij (fun (i : Fin n) _ ↦ i.val - (a + b)) ?_ ?_ ?_).trans
        (Finset.card_range (n - a - b))
      · intro i hi; simp only [Finset.mem_range]; have := (Finset.mem_filter.mp hi).2; omega
      · intro i hi j hj h
        have h1 := (Finset.mem_filter.mp hi).2; have h2 := (Finset.mem_filter.mp hj).2
        exact Fin.ext (by omega)
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨⟨a + b + k, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
          by dsimp; omega⟩
    rw [h1, h0, mul_one, hcard, inv_pow, ← Complex.ofReal_pow]
    congr 1
    have hsq : ∀ k : ℕ, Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ r ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    exact_mod_cast (hsq (n - a - b))
  · rw [not_and_or] at hc
    rcases hc with h1 | h2
    · push Not at h1; obtain ⟨i, hi, hne1⟩ := h1
      have hxi0 := (zmod2_cases_sm (x i)).resolve_right hne1
      have h01 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ fun _ ↦ 1 := by decide
      exact (Finset.prod_eq_zero (mem_univ i)
        (by simp [hi, hxi0, ket1_eq_ket, ket_apply, h01])).symm
    · push Not at h2; obtain ⟨i, hge, hlt, hne0⟩ := h2
      have hnot : ¬ i.val < a := by omega
      have hxi1 := (zmod2_cases_sm (x i)).resolve_left hne0
      have h10 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≠ 0 := by decide
      exact (Finset.prod_eq_zero (mem_univ i)
        (by simp [hnot, hlt, hxi1, ket0_eq_ket, ket_apply, h10])).symm

/-- `|0^n⟩` expressed as a product state `⨂_i |0⟩`. -/
theorem ketZero_eq_prodState (n : ℕ) :
    ket (0 : Fin n → ZMod 2) = prodState (fun _ : Fin n ↦ ket0) := by
  ext x
  rw [ket_apply, prodState_apply]
  by_cases hx : x = 0
  · subst hx; simp [ket0_eq_ket, ket_apply, fun_zero_eq]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ 0 := by by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hxi1 := (zmod2_cases_sm (x i)).resolve_left hi
    have h10 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≠ 0 := by decide
    exact (Finset.prod_eq_zero (mem_univ i) (by simp [hxi1, ket0_eq_ket, ket_apply, h10])).symm

/-- Hermiticity symmetry of Pauli matrix elements. -/
theorem inner_pauli_self_conj {n : ℕ} (f : Fin n → ZMod 2 × ZMod 2)
    (u v : QubitHilbert (Fin n)) :
    ⟪v, (hermitianPauli f).toLin u⟫_ℂ = star ⟪u, (hermitianPauli f).toLin v⟫_ℂ := by
  have hH : (hermitianPauli f).toMatrixᴴ = (hermitianPauli f).toMatrix := by
    have hsq : (hermitianPauli f).toMatrix * (hermitianPauli f).toMatrix = 1 := by
      rw [← PauliOp.toMatrix_mul, hermitianPauli_mul_self, PauliOp.toMatrix_one]
    calc
      (hermitianPauli f).toMatrixᴴ = (hermitianPauli f).toMatrixᴴ *
          ((hermitianPauli f).toMatrix * (hermitianPauli f).toMatrix) := by
        rw [hsq, Matrix.mul_one]
      _ = ((hermitianPauli f).toMatrixᴴ * (hermitianPauli f).toMatrix) *
          (hermitianPauli f).toMatrix := by rw [Matrix.mul_assoc]
      _ = (hermitianPauli f).toMatrix := by
          rw [(hermitianPauli f).toMatrix_conjTranspose_mul_self, Matrix.one_mul]
  have h1 : ⟪(hermitianPauli f).toLin v, u⟫_ℂ = ⟪v, (hermitianPauli f).toLin u⟫_ℂ := by
    rw [PauliOp.toLin_def, inner_toEuclideanLin_left, hH]
  rw [← h1, Complex.star_def, inner_conj_symm]

/-- Expansion of `⟨ψ| P |ψ⟩` for `ψ = α (|0^5⟩ + γ |1^a 0^b +^{5-a-b}⟩)`. -/
theorem pauliExpectation_two_stab_formula {a b : ℕ} (α γ : ℂ)
    (f : Fin 5 → ZMod 2 × ZMod 2) :
    pauliExpectation (α • (ket (0 : Fin 5 → ZMod 2) + γ • canonicalTwoStabState 5 a b)) f =
      ((‖α‖ ^ 2 : ℝ) : ℂ) *
        (⟪ket (0 : Fin 5 → ZMod 2), (hermitianPauli f).toLin (ket 0)⟫_ℂ +
          ((‖γ‖ ^ 2 : ℝ) : ℂ) *
            ⟪canonicalTwoStabState 5 a b,
              (hermitianPauli f).toLin (canonicalTwoStabState 5 a b)⟫_ℂ +
          (2 : ℂ) * ((γ * ⟪ket (0 : Fin 5 → ZMod 2),
            (hermitianPauli f).toLin (canonicalTwoStabState 5 a b)⟫_ℂ).re : ℂ)) := by
  rw [pauliExpectation_eq, map_smul, map_add, map_smul, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_left,
    inner_smul_right, inner_smul_left,
    inner_pauli_self_conj f (ket 0) (canonicalTwoStabState 5 a b)]
  have hα : (starRingEnd ℂ) α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hγ : (starRingEnd ℂ) γ * γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : γ * ⟪ket (0 : Fin 5 → ZMod 2),
        (hermitianPauli f).toLin (canonicalTwoStabState 5 a b)⟫_ℂ +
      (starRingEnd ℂ) γ * star ⟪ket (0 : Fin 5 → ZMod 2),
        (hermitianPauli f).toLin (canonicalTwoStabState 5 a b)⟫_ℂ =
      (2 : ℂ) * ((γ * ⟪ket (0 : Fin 5 → ZMod 2),
        (hermitianPauli f).toLin (canonicalTwoStabState 5 a b)⟫_ℂ).re : ℂ) := by
    rw [Complex.star_def, ← map_mul, Complex.add_conj]
    push_cast; ring
  linear_combination
    (⟪ket (0 : Fin 5 → ZMod 2), (hermitianPauli f).toLin (ket 0)⟫_ℂ +
      ((‖γ‖ ^ 2 : ℝ) : ℂ) *
        ⟪canonicalTwoStabState 5 a b,
          (hermitianPauli f).toLin (canonicalTwoStabState 5 a b)⟫_ℂ +
      (2 : ℂ) * ((γ * ⟪ket (0 : Fin 5 → ZMod 2),
        (hermitianPauli f).toLin (canonicalTwoStabState 5 a b)⟫_ℂ).re : ℂ)) * hα +
    ((starRingEnd ℂ) α * α *
      ⟪canonicalTwoStabState 5 a b,
        (hermitianPauli f).toLin (canonicalTwoStabState 5 a b)⟫_ℂ) * hγ +
    ((starRingEnd ℂ) α * α) * hre


end AppendixLemma2

end Papers.arxiv_2106_07740
