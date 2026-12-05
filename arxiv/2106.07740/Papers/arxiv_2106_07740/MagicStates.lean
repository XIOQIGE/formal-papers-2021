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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2106_07740.StabilizerRankAPI

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Magic Cat States and Theorem 1 (`res magic`)

This module formalizes Section 1 ("Magic cat states") of Qassim–Pashayan–Gosset (2021),
`main.tex` lines 75–161:

* Exact two-term stabilizer decomposition of `|T⟩^{⊗ 2}` (Eq. (75)) and `χ(T^{⊗ 2}) = 2`.
* Monotonicity `χ(cat_{m-1}) ≤ χ(cat_m)` and the factor-of-2 equivalence
  `χ(T^{⊗ m}) / 2 ≤ χ(cat_m) ≤ χ(T^{⊗ m})` (Eq. (94)).
* Explicit stabilizer decompositions of `|cat_2⟩` and `|cat_6⟩` (Eqs. (101)–(103)), yielding
  `χ(cat_2) = 1`, `χ(cat_6) ≤ 3`, and `χ(T^{⊗ 6}) ≤ 6` (Eqs. (109), (115)).
* General orthonormal cat-state contraction lemma and chain bounds
  `χ(cat_{4ℓ + 2}) ≤ 3^ℓ` (including `χ(cat_10) ≤ 9` and `χ(T^{⊗ 10}) ≤ 18`).
* Explicit stabilizer decompositions of `|cat_2(F)⟩` and `|cat_6(F)⟩` (Eqs. (142)–(151)),
  yielding `χ(cat_2(F)) = 1`, `χ(cat_6(F)) ≤ 3`, and `χ(cat_{4ℓ+2}(F)) ≤ 3^ℓ`.
* **Theorem 1** (`res magic`, `main.tex:155-161`): for `ψ ∈ {magicT, magicF}`,
  `χ(ψ^{⊗ m}) = O(2^{α m})` with `α = log₂(3)/4 ≤ 0.3963`.
-/

public section

noncomputable section

open Asymptotics Complex Finset InformationTheory.Coding Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2106_07740

private lemma zmod2_cases_m (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma sqrt2_mul_sqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; simp

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

private lemma inv_sqrt2_mul_inv_sqrt2 :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, sqrt2_mul_sqrt2]

private lemma inv_sqrt2_ne_zero : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
  inv_ne_zero sqrt2_ne_zero

private lemma sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma tensorProd_zero_left {ι κ : Type*} (φ : QubitHilbert κ) :
    tensorProd (0 : QubitHilbert ι) φ = 0 := by
  ext x; simp

private lemma tensorProd_neg_left {ι κ : Type*} (ψ : QubitHilbert ι) (φ : QubitHilbert κ) :
    tensorProd (-ψ) φ = -tensorProd ψ φ := by
  ext x; simp

private lemma inner_ket0_left (ψ : QubitHilbert (Fin 1)) : ⟪ket0, ψ⟫_ℂ = ψ.ofLp 0 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin 1 → ZMod 2)]
  · rw [ket0_eq_ket, ket_apply]; simp
  · intro x _ hx; rw [ket0_eq_ket, ket_apply]; simp [hx]
  · intro h; exact (h (mem_univ _)).elim

/-- Reindexing preserves the Hilbert-space inner product. -/
theorem inner_reindexState {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (ψ φ : QubitHilbert ι) :
    ⟪reindexState e ψ, reindexState e φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp only [PiLp.inner_apply, reindexState_apply]
  exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (ZMod 2))).symm _ _ fun _ ↦ rfl

/-- Splitting off the first qubit of `tensorPow ψ m` (`m ≥ 1`). -/
theorem reindexState_splitFirst_tensorPow (ψ : QubitHilbert (Fin 1)) {m : ℕ} (hm : 1 ≤ m) :
    reindexState (finSumFinEquiv.trans (finCongr (by omega : 1 + (m - 1) = m))).symm
        (tensorPow ψ m) =
      tensorProd ψ (tensorPow ψ (m - 1)) := by
  let e : Fin 1 ⊕ Fin (m - 1) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (m - 1) = m))
  ext x
  rw [reindexState_apply, tensorProd_apply, tensorPow_apply, tensorPow_apply]
  have h1 : x ∘ Sum.inl = fun _ : Fin 1 ↦ x (Sum.inl 0) := funext fun i ↦ by fin_cases i; rfl
  rw [h1]
  refine (Fintype.prod_equiv e.symm
    (fun i : Fin m ↦ ψ.ofLp (fun _ ↦ (x ∘ e.symm) i))
    (fun s : Fin 1 ⊕ Fin (m - 1) ↦ ψ.ofLp (fun _ ↦ x s)) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.prod_sum_type, Fin.prod_univ_one]; rfl

private lemma hammingNorm_eq_six_iff (x : Fin 6 → ZMod 2) :
    (x = fun _ ↦ 1) ↔ hammingNorm x = 6 := by
  constructor
  · intro h; subst h; decide
  · intro h
    have hfull : Finset.univ.filter (fun i : Fin 6 ↦ x i ≠ 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [hammingNorm] using h)
    ext i
    have hi : i ∈ Finset.univ.filter (fun i : Fin 6 ↦ x i ≠ 0) := by rw [hfull]; exact mem_univ i
    exact (zmod2_cases_m (x i)).resolve_left (Finset.mem_filter.mp hi).2

/-! ### 1. Eighth-root-of-unity and tensor-power coordinate helpers -/

section Helpers

/-- Exact Cartesian form `e^{iπ/4} = (1 + i) / √2`. -/
theorem exp_I_pi_div_four_eq :
    Complex.exp (Complex.I * Real.pi / 4) = ((Real.sqrt 2 : ℂ)⁻¹) * (1 + Complex.I) := by
  have harg : Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hinv : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
    field_simp [sqrt2_ne_zero]; rw [sq, sqrt2_mul_sqrt2]
  push_cast
  rw [hinv]; ring

/-- `(e^{iπ/4})^2 = i`. -/
theorem exp_I_pi_div_four_sq :
    Complex.exp (Complex.I * Real.pi / 4) ^ 2 = Complex.I := by
  rw [exp_I_pi_div_four_eq, mul_pow, sq ((Real.sqrt 2 : ℂ)⁻¹), inv_sqrt2_mul_inv_sqrt2]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination (2 : ℂ)⁻¹ * hI2

/-- `e^{3iπ/4} = i * e^{iπ/4}`. -/
theorem exp_three_I_pi_div_four_eq :
    Complex.exp (3 * Complex.I * Real.pi / 4) =
      Complex.I * Complex.exp (Complex.I * Real.pi / 4) := by
  have harg : (3 : ℂ) * Complex.I * Real.pi / 4 =
      (Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4) + Complex.I * Real.pi / 4 := by ring
  rw [harg, Complex.exp_add, Complex.exp_add, ← sq, exp_I_pi_div_four_sq]

/-- Coordinate formula for `tensorPow (mkQubit α β) m` in terms of Hamming weight. -/
theorem tensorPow_mkQubit_apply (α β : ℂ) (m : ℕ) (x : Fin m → ZMod 2) :
    (tensorPow (mkQubit α β) m).ofLp x = α ^ (m - hammingNorm x) * β ^ hammingNorm x := by
  rw [tensorPow_apply]
  have hprod : (∏ i : Fin m, (mkQubit α β).ofLp (fun _ ↦ x i)) =
      (∏ _i ∈ Finset.univ.filter (fun i : Fin m ↦ x i = 0), α) *
      (∏ _i ∈ Finset.univ.filter (fun i : Fin m ↦ x i ≠ 0), β) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m ↦ x i = 0)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have h0 : x i = 0 := (Finset.mem_filter.mp hi).2
      rw [mkQubit_apply]; simp only [h0, ↓reduceIte]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : x i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [mkQubit_apply]; simp only [hne, ↓reduceIte]
  rw [hprod, Finset.prod_const, Finset.prod_const]
  have hcard1 : (Finset.univ.filter (fun i : Fin m ↦ x i ≠ 0)).card = hammingNorm x := rfl
  have hcard0 : (Finset.univ.filter (fun i : Fin m ↦ x i = 0)).card = m - hammingNorm x := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i : Fin m ↦ x i = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    change (Finset.univ.filter (fun i : Fin m ↦ x i = 0)).card + hammingNorm x = m at hsum
    omega
  rw [hcard0, hcard1]

/-- Coordinate formula for `magicCat m`. -/
theorem magicCat_apply (m : ℕ) (x : Fin m → ZMod 2) :
    (magicCat m).ofLp x =
      if Even (hammingNorm x) then
        ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) *
          (if m = 0 then (Real.sqrt 2 : ℂ) else 1) *
          Complex.I ^ (hammingNorm x / 2)
      else 0 := by
  rw [magicCat_eq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, magicT_eq, magicTPerp_eq,
    tensorPow_mkQubit_apply, tensorPow_mkQubit_apply]
  set w := hammingNorm x
  have hw_le : w ≤ m := by
    simpa [w, hammingNorm] using
      Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ x i ≠ 0)
  have hpow_split : ((Real.sqrt 2 : ℂ)⁻¹) ^ (m - w) *
      (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (Complex.I * Real.pi / 4)) ^ w =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ m * Complex.exp (Complex.I * Real.pi / 4) ^ w := by
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hw_le]
  have hpow_split' : ((Real.sqrt 2 : ℂ)⁻¹) ^ (m - w) *
      (-(((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (Complex.I * Real.pi / 4))) ^ w =
      (-1 : ℂ) ^ w * (((Real.sqrt 2 : ℂ)⁻¹) ^ m * Complex.exp (Complex.I * Real.pi / 4) ^ w) := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_left_comm, hpow_split]
  rw [hpow_split, hpow_split']
  by_cases hev : Even w
  · simp only [hev, ↓reduceIte]
    rcases hev with ⟨k, hk⟩
    have hwk : w = 2 * k := by omega
    have hdiv : w / 2 = k := by omega
    rw [hdiv, hwk, pow_mul, pow_mul, exp_I_pi_div_four_sq]
    have hneg1 : ((-1 : ℂ) ^ 2) ^ k = 1 := by norm_num
    rw [hneg1, one_mul]
    by_cases hm0 : m = 0
    · subst hm0
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [↓reduceIte, pow_zero, mul_one, Nat.zero_sub, Real.sqrt_one, Complex.ofReal_one,
        inv_one, one_mul]
      field_simp [sqrt2_ne_zero]; rw [sq, sqrt2_mul_sqrt2]; norm_num
    · simp only [hm0, ↓reduceIte, mul_one]
      have hm1 : m = (m - 1) + 1 := by omega
      have hpow_r : ((Real.sqrt 2 : ℂ)⁻¹) ^ m =
          ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ := by
        conv_lhs => rw [hm1, pow_succ]
        rw [inv_pow, ← Complex.ofReal_pow, ← sqrt_two_pow]
      rw [hpow_r]
      calc
        ((Real.sqrt 2 : ℂ)⁻¹) *
            (((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ * Complex.I ^ k +
              ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ * Complex.I ^ k)
          = (2 : ℂ) * (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
              ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) * Complex.I ^ k := by ring
        _ = ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) * Complex.I ^ k := by
            rw [inv_sqrt2_mul_inv_sqrt2]; simp
  · simp only [hev, ↓reduceIte]
    rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)]; ring

/-- Coordinate formula for `magicCat m` when `1 ≤ m`. -/
theorem magicCat_apply_of_pos {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ZMod 2) :
    (magicCat m).ofLp x =
      if Even (hammingNorm x) then
        ((Real.sqrt ((2 : ℝ) ^ (m - 1)) : ℂ)⁻¹) * Complex.I ^ (hammingNorm x / 2)
      else 0 := by
  rw [magicCat_apply]
  have hm0 : m ≠ 0 := by omega
  simp [hm0]

end Helpers

/-! ### 2. `|T⟩^{⊗ 2}` decomposition (Eq. (75)) and exact stabilizer rank `2` -/

section TwoCopiesOfT

/-- **Eq. (75)** (`main.tex:75`):
`|T⟩^{⊗ 2} = (1/2)(|00⟩ + i|11⟩) + (e^{iπ/4}/2)(|01⟩ + |10⟩)`. -/
theorem magicT_tensorPow_two_decomp :
    tensorPow magicT 2 =
      (((Real.sqrt 2 : ℂ)⁻¹)) •
        (WithLp.toLp 2 fun x : Fin 2 → ZMod 2 ↦
          if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
          else if x = fun _ ↦ 1 then Complex.I ^ (1 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
          else 0) +
      (Complex.exp (Complex.I * Real.pi / 4) * ((Real.sqrt 2 : ℂ)⁻¹)) •
        (Matrix.toEuclideanLin (PauliOp.pauliX (Pi.single (0 : Fin 2) 1)).toMatrix
          (WithLp.toLp 2 fun x : Fin 2 → ZMod 2 ↦
            if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
            else if x = fun _ ↦ 1 then Complex.I ^ (0 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
            else 0)) := by
  have h14 : (1 : ZMod 4).val = 1 := by decide
  ext x
  rw [magicT_eq, tensorPow_mkQubit_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, ← PauliOp.toLin_def, pauliOp_toLin_apply]
  simp only [PauliOp.phase_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliX, ZMod.val_zero,
    pow_zero, Pi.zero_apply, zero_mul, Finset.prod_const_one, mul_one, one_mul, h14, pow_one]
  rcases zmod2_cases_m (x 0) with h0 | h0 <;> rcases zmod2_cases_m (x 1) with h1 | h1
  · have hx0 : x = 0 := funext fun i ↦ by fin_cases i <;> assumption
    subst hx0
    have hw : hammingNorm (0 : Fin 2 → ZMod 2) = 0 := by decide
    have hne1 : (0 : Fin 2 → ZMod 2) + Pi.single 0 1 ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    have hne2 : (0 : Fin 2 → ZMod 2) + Pi.single 0 1 ≠ fun _ ↦ 1 := by
      intro h; have := congrFun h 1; simp at this
    simp only [hw, Nat.sub_zero, pow_zero, mul_one, ↓reduceIte, hne1, hne2, mul_zero, add_zero]
    rw [sq, inv_sqrt2_mul_inv_sqrt2]
  · have hx : x = fun i : Fin 2 ↦ if i = 0 then 0 else 1 :=
      funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    have hw : hammingNorm x = 1 := by rw [hx]; decide
    have hx_ne0 : x ≠ 0 := fun h ↦ by have := congrFun h 1; simp [h1] at this
    have hx_ne1 : x ≠ fun _ ↦ 1 := fun h ↦ by have := congrFun h 0; simp [h0] at this
    have hx_add1 : x + Pi.single 0 1 = fun _ ↦ 1 := funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    simp only [hw, Nat.reduceSub, pow_one, hx_ne0, hx_ne1, hx_add1, ↓reduceIte, mul_zero, zero_add,
      ite_self]
    ring
  · have hx : x = fun i : Fin 2 ↦ if i = 0 then 1 else 0 :=
      funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    have hw : hammingNorm x = 1 := by rw [hx]; decide
    have hx_ne0 : x ≠ 0 := fun h ↦ by have := congrFun h 0; simp [h0] at this
    have hx_ne1 : x ≠ fun _ ↦ 1 := fun h ↦ by have := congrFun h 1; simp [h1] at this
    have hx_add0 : x + Pi.single 0 1 = 0 := funext fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, h0]
        decide
      · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply,
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.zero_apply, h1, add_zero]
    simp only [hw, Nat.reduceSub, pow_one, hx_ne0, hx_ne1, hx_add0, ↓reduceIte, mul_zero, zero_add]
    ring
  · have hx1 : x = fun _ ↦ 1 := funext fun i ↦ by fin_cases i <;> assumption
    subst hx1
    have hw : hammingNorm (fun _ : Fin 2 ↦ (1 : ZMod 2)) = 2 := by decide
    have hne0 : (fun _ : Fin 2 ↦ (1 : ZMod 2)) ≠ 0 := fun h ↦ by
      have := congrFun h 0; exact (by decide : (1 : ZMod 2) ≠ 0) this
    have hadd0 : (fun _ : Fin 2 ↦ (1 : ZMod 2)) + Pi.single 0 1 ≠ 0 := fun h ↦ by
      have := congrFun h 1; simp at this
    have hadd1 : (fun _ : Fin 2 ↦ (1 : ZMod 2)) + Pi.single 0 1 ≠ fun _ ↦ 1 := fun h ↦ by
      have := congrFun h 0; simp at this
    simp only [hw, Nat.sub_self, pow_zero, one_mul, hne0, hadd0, hadd1, ↓reduceIte, mul_zero,
      add_zero]
    rw [mul_pow, exp_I_pi_div_four_sq]; ring

/-- `χ(T^{⊗ 2}) = 2` (upper bound from Eq. (75), lower bound from `⟨T^{⊗ 2}|X⊗I|T^{⊗ 2}⟩ = 1/√2`).
-/
theorem stabilizerRank_magicT_two : stabilizerRank (tensorPow magicT 2) = 2 := by
  have hle : stabilizerRank (tensorPow magicT 2) ≤ 2 := by
    let φ₁ : QubitHilbert (Fin 2) := WithLp.toLp 2 fun x : Fin 2 → ZMod 2 ↦
      if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
      else if x = fun _ ↦ 1 then Complex.I ^ (1 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
      else 0
    let φ₂ : QubitHilbert (Fin 2) :=
      Matrix.toEuclideanLin (PauliOp.pauliX (Pi.single (0 : Fin 2) 1)).toMatrix
        (WithLp.toLp 2 fun x : Fin 2 → ZMod 2 ↦
          if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
          else if x = fun _ ↦ 1 then Complex.I ^ (0 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
          else 0)
    have hφ₁ : IsStabilizerState φ₁ := isStabilizerState_ghzPhase (by omega) 1
    have hφ₂ : IsStabilizerState φ₂ :=
      isStabilizerState_toEuclideanLin_of_clifford (isCliffordUnitary_pauli _)
        (isStabilizerState_ghzPhase (by omega) 0)
    refine stabilizerRank_le_of_decomp ![φ₁, φ₂]
      ![((Real.sqrt 2 : ℂ)⁻¹), Complex.exp (Complex.I * Real.pi / 4) * ((Real.sqrt 2 : ℂ)⁻¹)]
      (fun i ↦ by fin_cases i <;> assumption) ?_
    rw [Fin.sum_univ_two]
    exact magicT_tensorPow_two_decomp
  have hge : 2 ≤ stabilizerRank (tensorPow magicT 2) := by
    let f : Fin 2 → ZMod 2 × ZMod 2 := fun i ↦ if i = 0 then (1, 0) else (0, 0)
    have hnorm : ‖tensorPow magicT 2‖ = 1 := by simp [norm_tensorPow]
    have hexp : pauliExpectation (tensorPow magicT 2) f = ((Real.sqrt 2 : ℂ)⁻¹) := by
      rw [pauliExpectation_eq, PiLp.inner_apply]
      have hP : hermitianPauli f = PauliOp.pauliX (Pi.single 0 1) := by
        ext i
        · simp only [hermitianPauli_eq, PauliOp.ofLocalFactors_def, PauliOp.phase_pauliX,
            Fin.sum_univ_two, f]
          decide
        · fin_cases i <;> simp [hermitianPauli_eq, PauliOp.ofLocalFactors_def,
            PauliOp.xVec_pauliX, f]
        · fin_cases i <;> simp [hermitianPauli_eq, PauliOp.ofLocalFactors_def,
            PauliOp.zVec_pauliX, f]
      have hterm : ∀ x : Fin 2 → ZMod 2,
          ⟪(tensorPow magicT 2).ofLp x, ((hermitianPauli f).toLin (tensorPow magicT 2)).ofLp x⟫_ℂ =
            star ((tensorPow magicT 2).ofLp x) *
              (tensorPow magicT 2).ofLp (x + Pi.single 0 1) := fun x ↦ by
        rw [RCLike.inner_apply, hP, pauliOp_toLin_apply]
        simp only [PauliOp.phase_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliX, ZMod.val_zero,
          pow_zero, Pi.zero_apply, zero_mul, Finset.prod_const_one, mul_one, one_mul,
          Complex.star_def]
        ring
      simp_rw [hterm]
      let x00 : Fin 2 → ZMod 2 := 0
      let x01 : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 0 else 1
      let x10 : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
      let x11 : Fin 2 → ZMod 2 := fun _ ↦ 1
      have huniv : (Finset.univ : Finset (Fin 2 → ZMod 2)) = {x00, x01, x10, x11} := by decide
      have hd1 : x00 ∉ ({x01, x10, x11} : Finset (Fin 2 → ZMod 2)) := by decide
      have hd2 : x01 ∉ ({x10, x11} : Finset (Fin 2 → ZMod 2)) := by decide
      have hd3 : x10 ≠ x11 := by decide
      rw [huniv, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3]
      have ha00 : x00 + Pi.single 0 1 = x10 := by decide
      have ha01 : x01 + Pi.single 0 1 = x11 := by decide
      have ha10 : x10 + Pi.single 0 1 = x00 := by decide
      have ha11 : x11 + Pi.single 0 1 = x01 := by decide
      rw [ha00, ha01, ha10, ha11]
      have hv00 : (tensorPow magicT 2).ofLp x00 = (2 : ℂ)⁻¹ := by
        rw [magicT_eq, tensorPow_mkQubit_apply, show hammingNorm x00 = 0 by decide]
        simp only [Nat.sub_zero, pow_zero, mul_one, sq, inv_sqrt2_mul_inv_sqrt2]
      have hv01 : (tensorPow magicT 2).ofLp x01 =
          (2 : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi / 4) := by
        rw [magicT_eq, tensorPow_mkQubit_apply, show hammingNorm x01 = 1 by decide]
        simp only [Nat.reduceSub, pow_one, ← mul_assoc, inv_sqrt2_mul_inv_sqrt2]
      have hv10 : (tensorPow magicT 2).ofLp x10 =
          (2 : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi / 4) := by
        rw [magicT_eq, tensorPow_mkQubit_apply, show hammingNorm x10 = 1 by decide]
        simp only [Nat.reduceSub, pow_one, ← mul_assoc, inv_sqrt2_mul_inv_sqrt2]
      have hv11 : (tensorPow magicT 2).ofLp x11 = (2 : ℂ)⁻¹ * Complex.I := by
        rw [magicT_eq, tensorPow_mkQubit_apply, show hammingNorm x11 = 2 by decide]
        simp only [Nat.sub_self, pow_zero, one_mul]
        rw [mul_pow, exp_I_pi_div_four_sq, sq, inv_sqrt2_mul_inv_sqrt2]
      rw [hv00, hv01, hv10, hv11, exp_I_pi_div_four_eq]
      simp only [Complex.star_def, map_mul, map_inv₀, map_add, map_one, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I]
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination ((Real.sqrt 2 : ℂ)⁻¹) * (-(2 : ℂ)⁻¹) * hI2
    have hnorm_exp : ‖pauliExpectation (tensorPow magicT 2) f‖ = (Real.sqrt 2)⁻¹ := by
      rw [hexp, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    refine two_le_stabilizerRank_of_pauliExpectation hnorm (f := f) ?_ ?_
    · rw [hnorm_exp]; exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
    · rw [hnorm_exp]; intro h
      have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
      norm_num at hsq
  omega

end TwoCopiesOfT

/-! ### 3. General orthonormal cat-state contraction & Eq. (94) -/

section CatContraction

/-- General `m`-qubit cat state `2^{-1/2}(|φ⟩^{⊗ m} + |φ^⊥⟩^{⊗ m})` in an arbitrary single-qubit
basis `{φ, φ^⊥}`. -/
def genCat (φ φPerp : QubitHilbert (Fin 1)) (m : ℕ) : QubitHilbert (Fin m) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (tensorPow φ m + tensorPow φPerp m)

/-- Equation lemma for `genCat`. -/
theorem genCat_eq (φ φPerp : QubitHilbert (Fin 1)) (m : ℕ) :
    genCat φ φPerp m = ((Real.sqrt 2 : ℂ)⁻¹) • (tensorPow φ m + tensorPow φPerp m) := by rfl

/-- `magicCat m` is `genCat magicT magicTPerp m`. -/
theorem magicCat_eq_genCat (m : ℕ) : magicCat m = genCat magicT magicTPerp m := by
  rw [magicCat_eq, genCat_eq]

/-- `magicCatF m` is `genCat magicF magicFPerp m`. -/
theorem magicCatF_eq_genCat (m : ℕ) : magicCatF m = genCat magicF magicFPerp m := by
  rw [magicCatF_eq, genCat_eq]

/-- `equatorialCat θ m` is `genCat (equatorialState θ) (equatorialStatePerp θ) m`. -/
theorem equatorialCat_eq_genCat (θ : ℝ) (m : ℕ) :
    equatorialCat θ m = genCat (equatorialState θ) (equatorialStatePerp θ) m := by
  rw [equatorialCat_eq, genCat_eq]

/-- Contracting `⟨cat_2(φ)|` against one qubit from `|cat_a(φ)⟩` and one qubit from `|cat_b(φ)⟩`
produces `(1/2) |cat_{a + b - 2}(φ)⟩` (up to qubit reindexing) whenever `φ, φ^⊥` are orthonormal. -/
theorem stabilizerRank_genCat_contract_le {φ φPerp : QubitHilbert (Fin 1)}
    (hn1 : ‖φ‖ = 1) (hn2 : ‖φPerp‖ = 1) (horth : ⟪φ, φPerp⟫_ℂ = 0)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    stabilizerRank (genCat φ φPerp ((a - 1) + (b - 1))) ≤
      stabilizerRank (genCat φ φPerp 2) *
        (stabilizerRank (genCat φ φPerp a) * stabilizerRank (genCat φ φPerp b)) := by
  let e1 : Fin 1 ⊕ Fin (a - 1) ≃ Fin a :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (a - 1) = a))
  let e2 : Fin 1 ⊕ Fin (b - 1) ≃ Fin b :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (b - 1) = b))
  let eSwap : Fin 2 ⊕ (Fin (a - 1) ⊕ Fin (b - 1)) ≃ Fin a ⊕ Fin b :=
    (Equiv.sumCongr (finCongr (by omega : 2 = 1 + 1) |>.trans finSumFinEquiv.symm)
      (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans
        ((Equiv.sumCongr (Equiv.refl _)
          ((Equiv.sumAssoc _ _ _).symm.trans
            ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans
              (Equiv.sumAssoc _ _ _)))).trans
          ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr e1 e2))))
  have hreidx_pair : ∀ (ψ₁ ψ₂ : QubitHilbert (Fin 1)),
      reindexState eSwap.symm (tensorProd (tensorPow ψ₁ a) (tensorPow ψ₂ b)) =
        tensorProd (reindexState (finCongr (by omega : 1 + 1 = 2))
          (reindexState finSumFinEquiv (tensorProd ψ₁ ψ₂)))
          (tensorProd (tensorPow ψ₁ (a - 1)) (tensorPow ψ₂ (b - 1))) := by
    intro ψ₁ ψ₂
    ext x
    rw [reindexState_apply, tensorProd_apply, tensorProd_apply, tensorProd_apply,
      reindexState_apply, reindexState_apply, tensorProd_apply,
      tensorPow_apply, tensorPow_apply, tensorPow_apply, tensorPow_apply]
    have hl : (∏ i : Fin a, ψ₁.ofLp (fun _ ↦ ((x ∘ eSwap.symm) ∘ Sum.inl) i)) =
        ψ₁.ofLp (fun _ ↦ x (Sum.inl 0)) *
          ∏ j : Fin (a - 1), ψ₁.ofLp (fun _ ↦ x (Sum.inr (Sum.inl j))) := by
      refine (Fintype.prod_equiv e1.symm
        (fun i : Fin a ↦ ψ₁.ofLp (fun _ ↦ ((x ∘ eSwap.symm) ∘ Sum.inl) i))
        (fun s : Fin 1 ⊕ Fin (a - 1) ↦
          ψ₁.ofLp (fun _ ↦ x (match s with
            | Sum.inl _ => Sum.inl 0
            | Sum.inr j => Sum.inr (Sum.inl j))))
        fun i ↦ ?_).trans ?_
      · refine congrArg ψ₁.ofLp (funext fun _ ↦ congrArg x ?_)
        apply eSwap.injective; rw [Equiv.apply_symm_apply]
        cases h : e1.symm i with
        | inl u =>
          have hu : u = 0 := Subsingleton.elim _ _
          subst hu
          have : i = e1 (Sum.inl 0) := by rw [← h, Equiv.apply_symm_apply]
          rw [this]; rfl
        | inr j =>
          have : i = e1 (Sum.inr j) := by rw [← h, Equiv.apply_symm_apply]
          rw [this]; rfl
      · rw [Fintype.prod_sum_type, Fin.prod_univ_one]
    have hr : (∏ i : Fin b, ψ₂.ofLp (fun _ ↦ ((x ∘ eSwap.symm) ∘ Sum.inr) i)) =
        ψ₂.ofLp (fun _ ↦ x (Sum.inl 1)) *
          ∏ j : Fin (b - 1), ψ₂.ofLp (fun _ ↦ x (Sum.inr (Sum.inr j))) := by
      refine (Fintype.prod_equiv e2.symm
        (fun i : Fin b ↦ ψ₂.ofLp (fun _ ↦ ((x ∘ eSwap.symm) ∘ Sum.inr) i))
        (fun s : Fin 1 ⊕ Fin (b - 1) ↦
          ψ₂.ofLp (fun _ ↦ x (match s with
            | Sum.inl _ => Sum.inl 1
            | Sum.inr j => Sum.inr (Sum.inr j))))
        fun i ↦ ?_).trans ?_
      · refine congrArg ψ₂.ofLp (funext fun _ ↦ congrArg x ?_)
        apply eSwap.injective; rw [Equiv.apply_symm_apply]
        cases h : e2.symm i with
        | inl u =>
          have hu : u = 0 := Subsingleton.elim _ _
          subst hu
          have : i = e2 (Sum.inl 0) := by rw [← h, Equiv.apply_symm_apply]
          rw [this]; rfl
        | inr j =>
          have : i = e2 (Sum.inr j) := by rw [← h, Equiv.apply_symm_apply]
          rw [this]; rfl
      · rw [Fintype.prod_sum_type, Fin.prod_univ_one]
    rw [hl, hr]
    have h0 : (((x ∘ Sum.inl) ∘ ⇑(finCongr (by omega : 1 + 1 = 2))) ∘ ⇑finSumFinEquiv) ∘ Sum.inl =
        fun _ : Fin 1 ↦ x (Sum.inl 0) := funext fun i ↦ by fin_cases i; rfl
    have h1 : (((x ∘ Sum.inl) ∘ ⇑(finCongr (by omega : 1 + 1 = 2))) ∘ ⇑finSumFinEquiv) ∘ Sum.inr =
        fun _ : Fin 1 ↦ x (Sum.inl 1) := funext fun i ↦ by fin_cases i; rfl
    rw [h0, h1]
    have hL2 : (∏ j : Fin (a - 1), ψ₁.ofLp (fun _ ↦ x (Sum.inr (Sum.inl j)))) =
        ∏ j : Fin (a - 1), ψ₁.ofLp (fun _ ↦ ((x ∘ Sum.inr) ∘ Sum.inl) j) := rfl
    have hR2 : (∏ j : Fin (b - 1), ψ₂.ofLp (fun _ ↦ x (Sum.inr (Sum.inr j)))) =
        ∏ j : Fin (b - 1), ψ₂.ofLp (fun _ ↦ ((x ∘ Sum.inr) ∘ Sum.inr) j) := rfl
    rw [hL2, hR2]; ring
  have hreidx_two : ∀ ψ : QubitHilbert (Fin 1),
      reindexState (finCongr (by omega : 1 + 1 = 2))
        (reindexState finSumFinEquiv (tensorProd ψ ψ)) = tensorPow ψ 2 := fun ψ ↦ by
    ext x
    rw [reindexState_apply, reindexState_apply, tensorProd_apply, tensorPow_apply,
      Fin.prod_univ_two]
    have h0 : ((x ∘ ⇑(finCongr (by omega : 1 + 1 = 2))) ∘ ⇑finSumFinEquiv) ∘ Sum.inl =
        fun _ : Fin 1 ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
    have h1 : ((x ∘ ⇑(finCongr (by omega : 1 + 1 = 2))) ∘ ⇑finSumFinEquiv) ∘ Sum.inr =
        fun _ : Fin 1 ↦ x 1 := funext fun i ↦ by fin_cases i; rfl
    rw [h0, h1]
  have hinner_pair : ∀ (u₁ u₂ v₁ v₂ : QubitHilbert (Fin 1)),
      ⟪reindexState (finCongr (by omega : 1 + 1 = 2))
          (reindexState finSumFinEquiv (tensorProd u₁ u₂)),
        reindexState (finCongr (by omega : 1 + 1 = 2))
          (reindexState finSumFinEquiv (tensorProd v₁ v₂))⟫_ℂ =
      ⟪u₁, v₁⟫_ℂ * ⟪u₂, v₂⟫_ℂ := fun u₁ u₂ v₁ v₂ ↦ by
    rw [inner_reindexState, inner_reindexState, inner_tensorProd]
  have hφ_self : ⟪φ, φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hn1]; simp
  have hφp_self : ⟪φPerp, φPerp⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hn2]; simp
  have horth' : ⟪φPerp, φ⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hctr_eq : contractLeft (genCat φ φPerp 2)
      (reindexState eSwap.symm (tensorProd (genCat φ φPerp a) (genCat φ φPerp b))) =
      ((2 : ℂ)⁻¹) • reindexState finSumFinEquiv.symm
        (genCat φ φPerp ((a - 1) + (b - 1))) := by
    rw [genCat_eq φ φPerp a, genCat_eq φ φPerp b, tensorProd_smul_left, tensorProd_smul_right,
      smul_smul, tensorProd_add_left, tensorProd_add_right, tensorProd_add_right,
      reindexState_smul, reindexState_add, reindexState_add, reindexState_add,
      contractLeft_smul_right, contractLeft_add_right, contractLeft_add_right,
      contractLeft_add_right, hreidx_pair, hreidx_pair, hreidx_pair, hreidx_pair,
      contractLeft_tensorProd, contractLeft_tensorProd, contractLeft_tensorProd,
      contractLeft_tensorProd, genCat_eq φ φPerp 2]
    have h11 : ⟪((Real.sqrt 2 : ℂ)⁻¹) • (tensorPow φ 2 + tensorPow φPerp 2),
        reindexState (finCongr (by omega : 1 + 1 = 2))
          (reindexState finSumFinEquiv (tensorProd φ φ))⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [← hreidx_two φ, ← hreidx_two φPerp, inner_smul_left, inner_add_left,
        hinner_pair, hinner_pair, hφ_self, horth', mul_one, mul_zero, add_zero]
      simp [Complex.conj_ofReal]
    have h12 : ⟪((Real.sqrt 2 : ℂ)⁻¹) • (tensorPow φ 2 + tensorPow φPerp 2),
        reindexState (finCongr (by omega : 1 + 1 = 2))
          (reindexState finSumFinEquiv (tensorProd φ φPerp))⟫_ℂ = 0 := by
      rw [← hreidx_two φ, ← hreidx_two φPerp, inner_smul_left, inner_add_left,
        hinner_pair, hinner_pair, horth, horth', mul_zero, zero_mul, add_zero, mul_zero]
    have h21 : ⟪((Real.sqrt 2 : ℂ)⁻¹) • (tensorPow φ 2 + tensorPow φPerp 2),
        reindexState (finCongr (by omega : 1 + 1 = 2))
          (reindexState finSumFinEquiv (tensorProd φPerp φ))⟫_ℂ = 0 := by
      rw [← hreidx_two φ, ← hreidx_two φPerp, inner_smul_left, inner_add_left,
        hinner_pair, hinner_pair, horth, horth', zero_mul, mul_zero, add_zero, mul_zero]
    have h22 : ⟪((Real.sqrt 2 : ℂ)⁻¹) • (tensorPow φ 2 + tensorPow φPerp 2),
        reindexState (finCongr (by omega : 1 + 1 = 2))
          (reindexState finSumFinEquiv (tensorProd φPerp φPerp))⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [← hreidx_two φ, ← hreidx_two φPerp, inner_smul_left, inner_add_left,
        hinner_pair, hinner_pair, horth, hφp_self, mul_zero, mul_one, zero_add]
      simp [Complex.conj_ofReal]
    rw [h11, h12, h21, h22, zero_smul, zero_smul, add_zero, zero_add, ← smul_add, smul_smul,
      inv_sqrt2_mul_inv_sqrt2, genCat_eq, reindexState_smul, reindexState_add, smul_smul,
      ← reindexState_tensorPow_sum φ (a - 1) (b - 1),
      ← reindexState_tensorPow_sum φPerp (a - 1) (b - 1),
      reindexState_symm_apply, reindexState_symm_apply]
  have hhalf : ((2 : ℂ)⁻¹) ≠ 0 := by norm_num
  calc
    stabilizerRank (genCat φ φPerp ((a - 1) + (b - 1)))
      = stabilizerRank (reindexState finSumFinEquiv.symm (genCat φ φPerp ((a - 1) + (b - 1)))) :=
        (stabilizerRank_reindex _ _).symm
    _ = stabilizerRank (((2 : ℂ)⁻¹) • reindexState finSumFinEquiv.symm
          (genCat φ φPerp ((a - 1) + (b - 1)))) :=
        (stabilizerRank_smul hhalf _).symm
    _ = stabilizerRank (contractLeft (genCat φ φPerp 2)
          (reindexState eSwap.symm (tensorProd (genCat φ φPerp a) (genCat φ φPerp b)))) := by
        rw [hctr_eq]
    _ ≤ stabilizerRank (genCat φ φPerp 2) *
          stabilizerRank (reindexState eSwap.symm
            (tensorProd (genCat φ φPerp a) (genCat φ φPerp b))) :=
        stabilizerRank_contractLeft_le _ _
    _ = stabilizerRank (genCat φ φPerp 2) *
          stabilizerRank (tensorProd (genCat φ φPerp a) (genCat φ φPerp b)) := by
        rw [stabilizerRank_reindex]
    _ ≤ stabilizerRank (genCat φ φPerp 2) *
          (stabilizerRank (genCat φ φPerp a) * stabilizerRank (genCat φ φPerp b)) :=
        Nat.mul_le_mul_left _ (stabilizerRank_tensorProd_le _ _)

/-- General upper bound `χ(φ^{⊗ m}) ≤ 4 * χ(genCat φ φPerp m)` for `m ≥ 1` and orthonormal
`{φ, φ^⊥}`, proved via the rank-1 projector `|φ⟩⟨φ| ⊗ I_{m-1}` and the 4-Pauli bound. -/
theorem stabilizerRank_tensorPow_le_four_mul_genCat {φ φPerp : QubitHilbert (Fin 1)}
    (hn1 : ‖φ‖ = 1) (horth : ⟪φ, φPerp⟫_ℂ = 0) {m : ℕ} (hm : 1 ≤ m) :
    stabilizerRank (tensorPow φ m) ≤ 4 * stabilizerRank (genCat φ φPerp m) := by
  let e : Fin 1 ⊕ Fin (m - 1) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (m - 1) = m))
  let M : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ :=
    Matrix.of fun u v ↦ φ.ofLp u * star (φ.ofLp v)
  have hMact : ∀ ψ : QubitHilbert (Fin 1), Matrix.toEuclideanLin M ψ = ⟪φ, ψ⟫_ℂ • φ := fun ψ ↦ by
    ext u
    rw [toEuclideanLin_apply_ofLp, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hMuv : M u v = φ.ofLp u * star (φ.ofLp v) := rfl
    rw [hMuv, RCLike.inner_apply, Complex.star_def]; ring
  have hφ_self : ⟪φ, φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hn1]; simp
  have hproj_eq :
      Matrix.toEuclideanLin (tensorLeftGate M) (reindexState e.symm (genCat φ φPerp m)) =
        ((Real.sqrt 2 : ℂ)⁻¹) • reindexState e.symm (tensorPow φ m) := by
    rw [genCat_eq, reindexState_smul, reindexState_add,
      reindexState_splitFirst_tensorPow φ hm, reindexState_splitFirst_tensorPow φPerp hm,
      map_smul, map_add, tensorLeftGate_tensorProd, tensorLeftGate_tensorProd,
      hMact φ, hMact φPerp, hφ_self, one_smul, horth, zero_smul, tensorProd_zero_left, add_zero]
  calc
    stabilizerRank (tensorPow φ m)
      = stabilizerRank (reindexState e.symm (tensorPow φ m)) := (stabilizerRank_reindex _ _).symm
    _ = stabilizerRank (((Real.sqrt 2 : ℂ)⁻¹) • reindexState e.symm (tensorPow φ m)) :=
        (stabilizerRank_smul inv_sqrt2_ne_zero _).symm
    _ = stabilizerRank (Matrix.toEuclideanLin (tensorLeftGate M)
          (reindexState e.symm (genCat φ φPerp m))) := by rw [hproj_eq]
    _ ≤ 4 * stabilizerRank (reindexState e.symm (genCat φ φPerp m)) :=
        stabilizerRank_tensorLeftGate_fin1_le M _
    _ = 4 * stabilizerRank (genCat φ φPerp m) := by rw [stabilizerRank_reindex]

/-- Monotonicity of magic cat stabilizer rank: `χ(cat_{m-1}) ≤ χ(cat_m)` (`main.tex:92`). -/
theorem stabilizerRank_magicCat_le_succ (m : ℕ) :
    stabilizerRank (magicCat m) ≤ stabilizerRank (magicCat (m + 1)) := by
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + m = m + 1))
  have hctr : contractLeft ket0 (reindexState e.symm (magicCat (m + 1))) =
      ((Real.sqrt 2 : ℂ)⁻¹) • magicCat m := by
    have he : e = finSumFinEquiv.trans (finCongr (by omega : 1 + ((m + 1) - 1) = m + 1)) := rfl
    rw [magicCat_eq, reindexState_smul, reindexState_add, he,
      reindexState_splitFirst_tensorPow magicT (by omega),
      reindexState_splitFirst_tensorPow magicTPerp (by omega),
      contractLeft_smul_right, contractLeft_add_right, contractLeft_tensorProd,
      contractLeft_tensorProd, inner_ket0_left, inner_ket0_left]
    have hT0 : magicT.ofLp 0 = (Real.sqrt 2 : ℂ)⁻¹ := by rw [magicT_eq, mkQubit_apply]; simp
    have hTp0 : magicTPerp.ofLp 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [magicTPerp_eq, mkQubit_apply]; simp
    rw [hT0, hTp0, ← smul_add, smul_comm, ← magicCat_eq]; rfl
  calc
    stabilizerRank (magicCat m)
      = stabilizerRank (((Real.sqrt 2 : ℂ)⁻¹) • magicCat m) :=
        (stabilizerRank_smul inv_sqrt2_ne_zero _).symm
    _ = stabilizerRank (contractLeft ket0 (reindexState e.symm (magicCat (m + 1)))) := by rw [hctr]
    _ ≤ stabilizerRank (reindexState e.symm (magicCat (m + 1))) :=
        stabilizerRank_contractLeft_le_of_isStabilizerState isStabilizerState_ket0 _
    _ = stabilizerRank (magicCat (m + 1)) := stabilizerRank_reindex _ _

/-- **Eq. (94), upper bound** (`main.tex:94`): `χ(cat_m) ≤ χ(T^{⊗ m})`. -/
theorem stabilizerRank_magicCat_le_magicT (m : ℕ) :
    stabilizerRank (magicCat m) ≤ stabilizerRank (tensorPow magicT m) := by
  let Zall : PauliOp (Fin m) := PauliOp.pauliZ (fun _ ↦ 1)
  have hZsq : Zall * Zall = 1 := by
    rw [show Zall = PauliOp.pauliZ (fun _ ↦ 1) from rfl, PauliOp.pauliZ_mul_pauliZ]
    have h0 : (fun _ : Fin m ↦ (1 : ZMod 2)) + (fun _ ↦ 1) = 0 := by
      ext i; simp only [Pi.add_apply, Pi.zero_apply]; decide
    rw [h0, PauliOp.pauliZ_zero]
  have hZact : Zall.toLin (tensorPow magicT m) = tensorPow magicTPerp m := by
    ext x
    rw [pauliOp_toLin_apply, magicT_eq, magicTPerp_eq, tensorPow_mkQubit_apply,
      tensorPow_mkQubit_apply]
    simp only [Zall, PauliOp.phase_pauliZ, PauliOp.zVec_pauliZ, PauliOp.xVec_pauliZ,
      ZMod.val_zero, pow_zero, one_mul, Pi.zero_apply, add_zero]
    have hprod : (∏ q : Fin m, (-1 : ℂ) ^ (x q).val) = (-1 : ℂ) ^ hammingNorm x := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : Fin m ↦ x q ≠ 0)]
      have h1 : (∏ q ∈ Finset.univ.filter (fun q : Fin m ↦ x q ≠ 0), (-1 : ℂ) ^ (x q).val) =
          (-1 : ℂ) ^ hammingNorm x := by
        calc
          _ = ∏ _q ∈ Finset.univ.filter (fun q : Fin m ↦ x q ≠ 0), (-1 : ℂ) :=
              Finset.prod_congr rfl fun q hq ↦ by
                have hx1 := (zmod2_cases_m (x q)).resolve_left (Finset.mem_filter.mp hq).2
                simp [hx1, ZMod.val_one]
          _ = _ := Finset.prod_const _
      have h0 : (∏ q ∈ Finset.univ.filter (fun q : Fin m ↦ ¬ x q ≠ 0), (-1 : ℂ) ^ (x q).val) = 1 :=
        Finset.prod_eq_one fun q hq ↦ by
          have hx0 : x q = 0 := not_not.mp (Finset.mem_filter.mp hq).2
          simp [hx0]
      rw [h1, h0, mul_one]
    rw [hprod, neg_eq_neg_one_mul, mul_pow]; ring
  have hproj : pauliProj Zall (tensorPow magicT m) = ((Real.sqrt 2 : ℂ)⁻¹) • magicCat m := by
    rw [pauliProj_apply, hZact, magicCat_eq, smul_smul, inv_sqrt2_mul_inv_sqrt2]
  calc
    stabilizerRank (magicCat m)
      = stabilizerRank (((Real.sqrt 2 : ℂ)⁻¹) • magicCat m) :=
        (stabilizerRank_smul inv_sqrt2_ne_zero _).symm
    _ = stabilizerRank (pauliProj Zall (tensorPow magicT m)) := by rw [hproj]
    _ ≤ stabilizerRank (tensorPow magicT m) := stabilizerRank_pauliProj_le hZsq _

private lemma exp_neg_I_pi_div_four_mul_I :
    Complex.exp (-(Complex.I * Real.pi / 4)) * Complex.I =
      Complex.exp (Complex.I * Real.pi / 4) := by
  have h1 : Complex.I = Complex.exp (Complex.I * Real.pi / 4) *
      Complex.exp (Complex.I * Real.pi / 4) := by rw [← sq, exp_I_pi_div_four_sq]
  calc
    Complex.exp (-(Complex.I * Real.pi / 4)) * Complex.I
      = Complex.exp (-(Complex.I * Real.pi / 4)) *
          (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by
        exact congrArg (Complex.exp (-(Complex.I * Real.pi / 4)) * ·) h1
    _ = Complex.exp (Complex.I * Real.pi / 4) := by
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- Action of `cliffordA = e^{-iπ/4} S X` on `|T⟩`: `A |T⟩ = |T⟩` (`main.tex:97`, fn. 1). -/
theorem cliffordA_magicT : Matrix.toEuclideanLin cliffordA magicT = magicT := by
  ext u
  rw [cliffordA_eq, map_smul, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    toEuclideanLin_mul_apply, singleS_apply_ofLp, ← PauliOp.toLin_def, pauliOp_toLin_apply,
    magicT_eq, mkQubit_apply, mkQubit_apply]
  simp only [PauliOp.phase_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliX, ZMod.val_zero,
    pow_zero, Pi.zero_apply, zero_mul, Finset.prod_const_one, mul_one, one_mul]
  rcases zmod2_cases_m (u 0) with h0 | h1
  · have hu1 : (u + fun _ : Fin 1 ↦ (1 : ZMod 2)) 0 = 1 := by simp [h0]
    simp only [h0, hu1, ZMod.val_zero, pow_zero, one_mul, ↓reduceIte,
      show (1 : ZMod 2) ≠ 0 by decide]
    rw [mul_left_comm, ← Complex.exp_add]; simp
  · have hu0 : (u + fun _ : Fin 1 ↦ (1 : ZMod 2)) 0 = 0 := by
      simp only [Pi.add_apply, h1]; decide
    simp only [h1, hu0, ZMod.val_one, pow_one, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
    rw [← mul_assoc, exp_neg_I_pi_div_four_mul_I, mul_comm]

/-- Action of `cliffordA = e^{-iπ/4} S X` on `|T^⊥⟩`: `A |T^⊥⟩ = -|T^⊥⟩`. -/
theorem cliffordA_magicTPerp : Matrix.toEuclideanLin cliffordA magicTPerp = -magicTPerp := by
  ext u
  rw [cliffordA_eq, map_smul, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply,
    toEuclideanLin_mul_apply, singleS_apply_ofLp, ← PauliOp.toLin_def, pauliOp_toLin_apply,
    magicTPerp_eq, mkQubit_apply, mkQubit_apply]
  simp only [PauliOp.phase_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliX, ZMod.val_zero,
    pow_zero, Pi.zero_apply, zero_mul, Finset.prod_const_one, mul_one, one_mul]
  rcases zmod2_cases_m (u 0) with h0 | h1
  · have hu1 : (u + fun _ : Fin 1 ↦ (1 : ZMod 2)) 0 = 1 := by simp [h0]
    simp only [h0, hu1, ZMod.val_zero, pow_zero, one_mul, ↓reduceIte,
      show (1 : ZMod 2) ≠ 0 by decide]
    rw [mul_neg, mul_left_comm, ← Complex.exp_add]; simp
  · have hu0 : (u + fun _ : Fin 1 ↦ (1 : ZMod 2)) 0 = 0 := by
      simp only [Pi.add_apply, h1]; decide
    simp only [h1, hu0, ZMod.val_one, pow_one, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide,
      neg_neg]
    rw [← mul_assoc, exp_neg_I_pi_div_four_mul_I, mul_comm]

/-- **Eq. (94), lower bound** (`main.tex:94`): `χ(T^{⊗ m}) ≤ 2 * χ(cat_m)` for all `m ≥ 1`. -/
theorem stabilizerRank_magicT_le_two_mul_magicCat {m : ℕ} (hm : 1 ≤ m) :
    stabilizerRank (tensorPow magicT m) ≤ 2 * stabilizerRank (magicCat m) := by
  let e : Fin 1 ⊕ Fin (m - 1) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (m - 1) = m))
  have hsum : reindexState e.symm (magicCat m) +
      Matrix.toEuclideanLin (tensorLeftGate cliffordA) (reindexState e.symm (magicCat m)) =
      (Real.sqrt 2 : ℂ) • reindexState e.symm (tensorPow magicT m) := by
    rw [magicCat_eq, reindexState_smul, reindexState_add,
      reindexState_splitFirst_tensorPow magicT hm,
      reindexState_splitFirst_tensorPow magicTPerp hm,
      map_smul, map_add, tensorLeftGate_tensorProd, tensorLeftGate_tensorProd,
      cliffordA_magicT, cliffordA_magicTPerp, tensorProd_neg_left, ← smul_add]
    have hcancel : (tensorProd magicT (tensorPow magicT (m - 1)) +
        tensorProd magicTPerp (tensorPow magicTPerp (m - 1))) +
        (tensorProd magicT (tensorPow magicT (m - 1)) +
          -tensorProd magicTPerp (tensorPow magicTPerp (m - 1))) =
        (2 : ℂ) • tensorProd magicT (tensorPow magicT (m - 1)) := by
      rw [two_smul]; abel
    rw [hcancel, smul_smul]
    congr 1
    field_simp [sqrt2_ne_zero]; rw [sq, sqrt2_mul_sqrt2]
  calc
    stabilizerRank (tensorPow magicT m)
      = stabilizerRank (reindexState e.symm (tensorPow magicT m)) :=
        (stabilizerRank_reindex _ _).symm
    _ = stabilizerRank ((Real.sqrt 2 : ℂ) • reindexState e.symm (tensorPow magicT m)) :=
        (stabilizerRank_smul sqrt2_ne_zero _).symm
    _ = stabilizerRank (reindexState e.symm (magicCat m) +
          Matrix.toEuclideanLin (tensorLeftGate cliffordA) (reindexState e.symm (magicCat m))) := by
        rw [hsum]
    _ ≤ stabilizerRank (reindexState e.symm (magicCat m)) +
          stabilizerRank (Matrix.toEuclideanLin (tensorLeftGate cliffordA)
            (reindexState e.symm (magicCat m))) :=
        stabilizerRank_add_le _ _
    _ = stabilizerRank (magicCat m) + stabilizerRank (magicCat m) := by
        rw [stabilizerRank_clifford (isCliffordUnitary_tensorLeftGate isCliffordUnitary_cliffordA),
          stabilizerRank_reindex]
    _ = 2 * stabilizerRank (magicCat m) := by omega

end CatContraction

/-! ### 4. Decompositions of `|cat_2⟩`, `|cat_6⟩`, `|cat_2(F)⟩`, `|cat_6(F)⟩` -/

section CatDecompositions

/-- **Eq. (101)** (`main.tex:101`): `|cat_2⟩ = 2^{-1/2}(|00⟩ + i|11⟩)` is a stabilizer state. -/
theorem isStabilizerState_magicCat_two : IsStabilizerState (magicCat 2) := by
  have hEq : magicCat 2 = WithLp.toLp 2 fun x : Fin 2 → ZMod 2 ↦
      if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
      else if x = fun _ ↦ 1 then Complex.I ^ (1 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
      else 0 := by
    have h14 : (1 : ZMod 4).val = 1 := by decide
    have h1_iff : ∀ x : Fin 2 → ZMod 2, (x = fun _ ↦ 1) ↔ hammingNorm x = 2 := by decide
    have hw_le : ∀ x : Fin 2 → ZMod 2, hammingNorm x ≤ 2 := by decide
    ext x
    rw [magicCat_apply_of_pos (by omega)]
    simp only [Nat.reduceSub, pow_one, h14, hammingNorm_eq_zero.symm, h1_iff]
    have hle := hw_le x
    set w := hammingNorm x
    interval_cases w <;> simp [mul_comm]
  rw [hEq]
  exact isStabilizerState_ghzPhase (by omega) 1

/-- **Eq. (109), first half** (`main.tex:109`): `χ(cat_2) = 1`. -/
theorem stabilizerRank_magicCat_two : stabilizerRank (magicCat 2) = 1 :=
  stabilizerRank_eq_one_of_isStabilizerState isStabilizerState_magicCat_two

/-- **Eqs. (102)–(103)** (`main.tex:102-103`):
`|cat_6⟩ = 2^{-3/2}(|0^6⟩ - i|1^6⟩) + 2^{-1/2} e^{3iπ/4} (|E_6⟩ + i|K_6⟩)`. -/
theorem magicCat_six_decomp :
    magicCat 6 =
      ((2 : ℂ)⁻¹) •
        (WithLp.toLp 2 fun x : Fin 6 → ZMod 2 ↦
          if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
          else if x = fun _ ↦ 1 then Complex.I ^ (3 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
          else 0) +
      (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (3 * Complex.I * Real.pi / 4)) • evenWeightState 6 +
      (((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (3 * Complex.I * Real.pi / 4) * Complex.I) •
        czEvenWeightState 6 := by
  have h34 : (3 : ZMod 4).val = 3 := by decide
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, Complex.I_sq, pow_one]; ring
  have h25 : (Real.sqrt ((2 : ℝ) ^ 5) : ℂ) = 4 * (Real.sqrt 2 : ℂ) := by
    have hr : Real.sqrt ((2 : ℝ) ^ 5) = 4 * Real.sqrt 2 := by
      rw [show (2 : ℝ) ^ 5 = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    exact_mod_cast hr
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hcoef : ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (3 * Complex.I * Real.pi / 4) =
      (2 : ℂ)⁻¹ * (-1 + Complex.I) := by
    rw [exp_three_I_pi_div_four_eq, exp_I_pi_div_four_eq]
    linear_combination Complex.I * (1 + Complex.I) * inv_sqrt2_mul_inv_sqrt2 + (2 : ℂ)⁻¹ * hI2
  ext x
  rw [magicCat_apply_of_pos (by omega), PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    evenWeightState_apply, czEvenWeightState_apply]
  simp only [Nat.reduceSub, h34, hI3]
  have hw_le : hammingNorm x ≤ 6 := by
    simpa [hammingNorm] using Finset.card_le_univ (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0)
  by_cases hev : Even (hammingNorm x)
  · simp only [hev, ↓reduceIte, hammingNorm_eq_zero.symm, hammingNorm_eq_six_iff, h25, mul_inv,
      hcoef]
    rcases hev with ⟨k, hk⟩
    have hwk : hammingNorm x = 2 * k := by omega
    have hk_le : k ≤ 3 := by omega
    interval_cases k <;> simp only [hwk]
    · norm_num; linear_combination -((8 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * hI2)
    · norm_num; linear_combination (8 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * hI2
    · norm_num; linear_combination -((8 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * hI2)
    · norm_num; linear_combination (8 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * hI2
  · simp only [hev, ↓reduceIte, mul_zero, add_zero]
    have hx0 : x ≠ 0 := fun h ↦
      hev (by subst h; rw [show hammingNorm (0 : Fin 6 → ZMod 2) = 0 by decide]; exact ⟨0, rfl⟩)
    have hx1 : x ≠ fun _ ↦ 1 := fun h ↦ hev (by
      subst h; rw [show hammingNorm (fun _ : Fin 6 ↦ (1 : ZMod 2)) = 6 by decide]; exact ⟨3, rfl⟩)
    simp [hx0, hx1]

/-- **Eq. (109), second half** (`main.tex:109`): `χ(cat_6) ≤ 3`. -/
theorem stabilizerRank_magicCat_six_le : stabilizerRank (magicCat 6) ≤ 3 := by
  let φ₁ : QubitHilbert (Fin 6) := WithLp.toLp 2 fun x : Fin 6 → ZMod 2 ↦
    if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
    else if x = fun _ ↦ 1 then Complex.I ^ (3 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
    else 0
  let c₂ : ℂ := ((Real.sqrt 2 : ℂ)⁻¹) * Complex.exp (3 * Complex.I * Real.pi / 4)
  refine stabilizerRank_le_of_decomp ![φ₁, evenWeightState 6, czEvenWeightState 6]
    ![((2 : ℂ)⁻¹), c₂, c₂ * Complex.I]
    (fun i ↦ by
      fin_cases i
      · exact isStabilizerState_ghzPhase (by omega) 3
      · exact isStabilizerState_evenWeightState (by omega)
      · exact isStabilizerState_czEvenWeightState (by omega)) ?_
  rw [Fin.sum_univ_three]
  exact magicCat_six_decomp

/-- **Eq. (115)** (`main.tex:115`): `χ(T^{⊗ 6}) ≤ 6` (disproving `χ(T^{⊗ 6}) = 7`). -/
theorem stabilizerRank_magicT_six_le : stabilizerRank (tensorPow magicT 6) ≤ 6 :=
  (stabilizerRank_magicT_le_two_mul_magicCat (by omega)).trans
    (by have := stabilizerRank_magicCat_six_le; omega)

/-- Chain contraction bound (`main.tex:136`): `χ(cat_{4ℓ + 2}) ≤ 3^ℓ` for all `ℓ : ℕ`. -/
theorem stabilizerRank_magicCat_chain (ℓ : ℕ) :
    stabilizerRank (magicCat (4 * ℓ + 2)) ≤ 3 ^ ℓ := by
  induction ℓ with
  | zero =>
    simp only [pow_zero]
    exact le_of_eq stabilizerRank_magicCat_two
  | succ ℓ ih =>
    have hstep := stabilizerRank_genCat_contract_le norm_magicT norm_magicTPerp
      inner_magicT_perp (a := 4 * ℓ + 2) (b := 6) (by omega) (by omega)
    simp only [← magicCat_eq_genCat] at hstep
    have hidx : (4 * ℓ + 2 - 1) + (6 - 1) = 4 * (ℓ + 1) + 2 := by omega
    rw [hidx, stabilizerRank_magicCat_two, one_mul] at hstep
    rw [pow_succ]
    exact hstep.trans (Nat.mul_le_mul ih stabilizerRank_magicCat_six_le)

/-- `χ(cat_{10}) ≤ 9` (`main.tex:131`). -/
theorem stabilizerRank_magicCat_ten_le : stabilizerRank (magicCat 10) ≤ 9 := by
  simpa using stabilizerRank_magicCat_chain 2

/-- `χ(T^{⊗ 10}) ≤ 18` (`main.tex:131`). -/
theorem stabilizerRank_magicT_ten_le : stabilizerRank (tensorPow magicT 10) ≤ 18 :=
  (stabilizerRank_magicT_le_two_mul_magicCat (by omega)).trans
    (by have := stabilizerRank_magicCat_ten_le; omega)

private lemma cos_mul_sin_magicFBeta :
    Real.cos magicFBeta * Real.sin magicFBeta = (Real.sqrt 6)⁻¹ := by
  have h1 := Real.sin_two_mul magicFBeta
  rw [sin_two_mul_magicFBeta] at h1
  have hcs : Real.cos magicFBeta * Real.sin magicFBeta = Real.sqrt (2 / 3) / 2 := by linarith
  rw [hcs]
  have hsq : (Real.sqrt (2 / 3) / 2) ^ 2 = ((Real.sqrt 6)⁻¹) ^ 2 := by
    rw [div_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have hpos1 : 0 ≤ Real.sqrt (2 / 3) / 2 := by positivity
  have hpos2 : 0 ≤ (Real.sqrt 6)⁻¹ := by positivity
  nlinarith

private lemma cos_sq_sub_sin_sq_magicFBeta :
    Real.cos magicFBeta ^ 2 - Real.sin magicFBeta ^ 2 = (Real.sqrt 3)⁻¹ := by
  have h := Real.cos_two_mul magicFBeta
  rw [cos_two_mul_magicFBeta, one_div] at h
  linarith [Real.sin_sq_add_cos_sq magicFBeta]

private lemma cos_sq_mul_sin_sq_magicFBeta :
    Real.cos magicFBeta ^ 2 * Real.sin magicFBeta ^ 2 = (6 : ℝ)⁻¹ := by
  rw [← mul_pow, cos_mul_sin_magicFBeta, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

/-- **Eq. (142)** (`main.tex:142`): `|cat_2(F)⟩ = |cat_2⟩ = 2^{-1/2}(|00⟩ + i|11⟩)`. -/
theorem magicCatF_two_eq_magicCat_two : magicCatF 2 = magicCat 2 := by
  ext x
  rw [magicCatF_eq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, magicF_eq, magicFPerp_eq,
    tensorPow_mkQubit_apply, tensorPow_mkQubit_apply, magicCat_apply_of_pos (by omega)]
  have hcs1 : (Real.cos magicFBeta : ℂ) ^ 2 + (Real.sin magicFBeta : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq magicFBeta] :
      Real.cos magicFBeta ^ 2 + Real.sin magicFBeta ^ 2 = 1)
  have hw_le : hammingNorm x ≤ 2 := by
    simpa [hammingNorm] using Finset.card_le_univ (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ 0)
  set w := hammingNorm x
  interval_cases w
  · simp only [Nat.sub_zero, pow_zero, mul_one, show Even 0 from ⟨0, rfl⟩, ↓reduceIte,
      Nat.reduceSub, pow_one, Nat.zero_div]
    rw [hcs1, mul_one]
  · simp only [Nat.reduceSub, pow_one, Nat.not_even_one, ↓reduceIte]; ring
  · simp only [Nat.sub_self, pow_zero, one_mul, show Even 2 from ⟨1, rfl⟩, ↓reduceIte,
      Nat.reduceSub, pow_one, show (2 : ℕ) / 2 = 1 from rfl]
    rw [mul_pow, neg_eq_neg_one_mul, mul_pow, mul_pow, exp_I_pi_div_four_sq]
    have hneg : (-1 : ℂ) ^ 2 = 1 := by norm_num
    rw [hneg, one_mul]
    calc
      ((Real.sqrt 2 : ℂ)⁻¹) *
          (Complex.I * (Real.sin magicFBeta : ℂ) ^ 2 + Complex.I * (Real.cos magicFBeta : ℂ) ^ 2)
        = ((Real.sqrt 2 : ℂ)⁻¹) * Complex.I *
            ((Real.cos magicFBeta : ℂ) ^ 2 + (Real.sin magicFBeta : ℂ) ^ 2) := by ring
      _ = ((Real.sqrt 2 : ℂ)⁻¹) * Complex.I := by rw [hcs1, mul_one]

/-- `χ(cat_2(F)) = 1` (`main.tex:153`). -/
theorem stabilizerRank_magicCatF_two : stabilizerRank (magicCatF 2) = 1 := by
  rw [magicCatF_two_eq_magicCat_two, stabilizerRank_magicCat_two]

/-- First 6-qubit stabilizer state `|ψ₁⟩` from Eq. (148). -/
def magicFStab1 : QubitHilbert (Fin 6) :=
  WithLp.toLp 2 fun x : Fin 6 → ZMod 2 ↦
    if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
    else if x = fun _ ↦ 1 then Complex.I ^ (3 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
    else 0

/-- Second 6-qubit stabilizer state `|ψ₂⟩` from Eq. (149). -/
def magicFStab2 : QubitHilbert (Fin 6) :=
  WithLp.toLp 2 fun x : Fin 6 → ZMod 2 ↦ (8 : ℂ)⁻¹ * (-Complex.I) ^ (hammingNorm x % 2)

/-- Third 6-qubit stabilizer state `|ψ₃⟩` from Eq. (150). -/
def magicFStab3 : QubitHilbert (Fin 6) :=
  WithLp.toLp 2 fun x : Fin 6 → ZMod 2 ↦
    (8 : ℂ)⁻¹ * (-1 : ℂ) ^ (hammingNorm x * (hammingNorm x + 1) / 2)

/-- `|ψ₁⟩` (Eq. (148)) is a stabilizer state. -/
theorem isStabilizerState_magicFStab1 : IsStabilizerState magicFStab1 :=
  isStabilizerState_ghzPhase (by omega) 3

/-- Helper: transversal Hadamard `H^{⊗ 6}` is a Clifford unitary with standard Fourier action. -/
private lemma apply_allH_fin6 :
    ∃ U : Matrix (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) ℂ, IsCliffordUnitary U ∧
      ∀ (ψ : QubitHilbert (Fin 6)) (u : Fin 6 → ZMod 2),
        (Matrix.toEuclideanLin U ψ).ofLp u =
          (8 : ℂ)⁻¹ * ∑ v : Fin 6 → ZMod 2,
            (-1 : ℂ) ^ (∑ j : Fin 6, u j * v j).val * ψ.ofLp v := by
  have hH_set : ∀ S : Finset (Fin 6),
      ∃ U : Matrix (Fin 6 → ZMod 2) (Fin 6 → ZMod 2) ℂ, IsCliffordUnitary U ∧
        ∀ (ψ : QubitHilbert (Fin 6)) (u : Fin 6 → ZMod 2),
          (Matrix.toEuclideanLin U ψ).ofLp u =
            ((Real.sqrt ((2 : ℝ) ^ S.card) : ℂ)⁻¹) *
              ∑ v ∈ Finset.univ.filter (fun v : Fin 6 → ZMod 2 ↦ ∀ r ∉ S, u r = v r),
                (-1 : ℂ) ^ (∑ j ∈ S, u j * v j).val * ψ.ofLp v := by
    intro S
    induction S using Finset.induction with
    | empty =>
      refine ⟨1, isCliffordUnitary_one, fun ψ u ↦ ?_⟩
      rw [toEuclideanLin_one_apply]
      have hfil : Finset.univ.filter
          (fun v : Fin 6 → ZMod 2 ↦ ∀ r ∉ (∅ : Finset (Fin 6)), u r = v r) = {u} := by
        ext v; simp [funext_iff, eq_comm]
      rw [hfil]; simp
    | @insert q S hq ih =>
      obtain ⟨U, hU, hUact⟩ := ih
      refine ⟨singleH q * U, isCliffordUnitary_mul (isCliffordUnitary_singleH q) hU, fun ψ u ↦ ?_⟩
      rw [toEuclideanLin_mul_apply, singleH_apply_ofLp, hUact, hUact,
        Finset.card_insert_of_notMem hq, pow_succ, Real.sqrt_mul (by positivity)]
      push_cast; rw [mul_inv]
      let f0 : Finset (Fin 6 → ZMod 2) :=
        Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ ∀ r ∉ S, Function.update u q 0 r = v r
      let f1 : Finset (Fin 6 → ZMod 2) :=
        Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ ∀ r ∉ S, Function.update u q 1 r = v r
      let fall : Finset (Fin 6 → ZMod 2) :=
        Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ ∀ r ∉ insert q S, u r = v r
      have hdisj : Disjoint f0 f1 := by
        rw [Finset.disjoint_left]; intro v hv0 hv1
        have h0 := (Finset.mem_filter.mp hv0).2 q hq
        have h1 := (Finset.mem_filter.mp hv1).2 q hq
        simp only [Function.update_self] at h0 h1
        exact (by decide : (0 : ZMod 2) ≠ 1) (h0.trans h1.symm)
      have hunion : fall = f0 ∪ f1 := by
        ext v
        simp only [fall, f0, f1, Finset.mem_filter, mem_univ, true_and, Finset.mem_union]
        constructor
        · intro h
          rcases zmod2_cases_m (v q) with hvq | hvq
          · left; intro r hr
            by_cases hrq : r = q
            · subst hrq; simp [hvq]
            · simp [hrq, h r (by simp [hrq, hr])]
          · right; intro r hr
            by_cases hrq : r = q
            · subst hrq; simp [hvq]
            · simp [hrq, h r (by simp [hrq, hr])]
        · rintro (h | h) r hr
          · have hrq : r ≠ q := fun he ↦ hr (he ▸ Finset.mem_insert_self q S)
            have hrS : r ∉ S := fun hs ↦ hr (Finset.mem_insert_of_mem hs)
            simpa [hrq] using h r hrS
          · have hrq : r ≠ q := fun he ↦ hr (he ▸ Finset.mem_insert_self q S)
            have hrS : r ∉ S := fun hs ↦ hr (Finset.mem_insert_of_mem hs)
            simpa [hrq] using h r hrS
      have hsum0 : (∑ v ∈ f0, (-1 : ℂ) ^ (∑ j ∈ S, Function.update u q 0 j * v j).val * ψ.ofLp v) =
          ∑ v ∈ f0, (-1 : ℂ) ^ (∑ j ∈ insert q S, u j * v j).val * ψ.ofLp v := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvq : v q = 0 := by simpa using ((Finset.mem_filter.mp hv).2 q hq).symm
        have heq : (∑ j ∈ S, Function.update u q 0 j * v j) = ∑ j ∈ insert q S, u j * v j := by
          rw [Finset.sum_insert hq, hvq, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjq : j ≠ q := fun h ↦ hq (h ▸ hj)
          simp [hjq]
        rw [heq]
      have hsum1 : (-1 : ℂ) ^ (u q).val *
            (∑ v ∈ f1, (-1 : ℂ) ^ (∑ j ∈ S, Function.update u q 1 j * v j).val * ψ.ofLp v) =
          ∑ v ∈ f1, (-1 : ℂ) ^ (∑ j ∈ insert q S, u j * v j).val * ψ.ofLp v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvq : v q = 1 := by simpa using ((Finset.mem_filter.mp hv).2 q hq).symm
        rw [← mul_assoc]
        congr 1
        rw [Finset.sum_insert hq, hvq, mul_one]
        have hrest : ∑ j ∈ S, Function.update u q 1 j * v j = ∑ j ∈ S, u j * v j :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjq : j ≠ q := fun h ↦ hq (h ▸ hj); simp [hjq]
        rw [hrest]
        have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
        rcases zmod2_cases_m (u q) with h1 | h1 <;>
          rcases zmod2_cases_m (∑ j ∈ S, u j * v j) with h2 | h2 <;>
          simp [h1, h2, ZMod.val_one, h11]
      change ((Real.sqrt 2 : ℂ)⁻¹) *
          (((Real.sqrt ((2 : ℝ) ^ S.card) : ℂ)⁻¹) *
              ∑ v ∈ f0, (-1 : ℂ) ^ (∑ j ∈ S, Function.update u q 0 j * v j).val * ψ.ofLp v +
            (-1 : ℂ) ^ (u q).val * (((Real.sqrt ((2 : ℝ) ^ S.card) : ℂ)⁻¹) *
              ∑ v ∈ f1, (-1 : ℂ) ^ (∑ j ∈ S, Function.update u q 1 j * v j).val * ψ.ofLp v)) =
        ((Real.sqrt ((2 : ℝ) ^ S.card) : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) *
          ∑ v ∈ fall, (-1 : ℂ) ^ (∑ j ∈ insert q S, u j * v j).val * ψ.ofLp v
      rw [hunion, Finset.sum_union hdisj, ← hsum0, ← hsum1]
      ring
  obtain ⟨U, hU, hUact⟩ := hH_set Finset.univ
  refine ⟨U, hU, fun ψ u ↦ ?_⟩
  rw [hUact]
  have h8 : (Real.sqrt ((2 : ℝ) ^ (Finset.univ : Finset (Fin 6)).card) : ℂ) = 8 := by
    have : Real.sqrt ((2 : ℝ) ^ (Finset.univ : Finset (Fin 6)).card) = 8 := by
      rw [Finset.card_univ, Fintype.card_fin, show (2 : ℝ) ^ 6 = 8 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    exact_mod_cast this
  have hfil : Finset.univ.filter
      (fun v : Fin 6 → ZMod 2 ↦ ∀ r ∉ (Finset.univ : Finset (Fin 6)), u r = v r) =
      Finset.univ := by ext v; simp
  rw [h8, hfil]

/-- `|ψ₂⟩` (Eq. (149)) is a stabilizer state (`e^{-iπ/4} H^{⊗ 6} (2^{-1/2}(|0^6⟩ + i|1^6⟩))`). -/
theorem isStabilizerState_magicFStab2 : IsStabilizerState magicFStab2 := by
  obtain ⟨H6, hH6, hH6act⟩ := apply_allH_fin6
  let base : QubitHilbert (Fin 6) := WithLp.toLp 2 fun x : Fin 6 → ZMod 2 ↦
    if x = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
    else if x = fun _ ↦ 1 then Complex.I ^ (1 : ZMod 4).val * ((Real.sqrt 2 : ℂ)⁻¹)
    else 0
  have hbase : IsStabilizerState base := isStabilizerState_ghzPhase (by omega) 1
  let ω : ℂ := Complex.exp (-(Complex.I * Real.pi / 4))
  have hω : ‖ω‖ = 1 := by
    have h : -(Complex.I * Real.pi / 4) = (-(Real.pi / 4) : ℝ) * Complex.I := by push_cast; ring
    rw [show ω = Complex.exp (-(Complex.I * Real.pi / 4)) from rfl, h,
      Complex.norm_exp_ofReal_mul_I]
  have hU : IsCliffordUnitary (ω • H6) := isCliffordUnitary_smul hH6 hω
  suffices hEq : magicFStab2 = Matrix.toEuclideanLin (ω • H6) base by
    rw [hEq]; exact isStabilizerState_toEuclideanLin_of_clifford hU hbase
  have h14 : (1 : ZMod 4).val = 1 := by decide
  have hne01 : (0 : Fin 6 → ZMod 2) ≠ fun _ ↦ 1 := fun h ↦ by
    have := congrFun h 0; exact (by decide : (0 : ZMod 2) ≠ 1) this
  ext u
  rw [map_smul, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, hH6act]
  have hsupp : ∀ v : Fin 6 → ZMod 2, v ∉ ({0, fun _ ↦ 1} : Finset (Fin 6 → ZMod 2)) →
      (-1 : ℂ) ^ (∑ j : Fin 6, u j * v j).val * base.ofLp v = 0 := fun v hv ↦ by
    have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Finset.mem_insert_self _ _)
    have hv1 : v ≠ fun _ ↦ 1 := fun h ↦
      hv (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp [base, hv0, hv1]
  rw [← Finset.sum_subset (Finset.subset_univ ({0, fun _ ↦ 1} : Finset _))
    (fun v _ hv ↦ hsupp v hv), Finset.sum_pair hne01]
  have hbase0 : base.ofLp 0 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [base]
  have hbase1 : base.ofLp (fun _ ↦ 1) = Complex.I * (Real.sqrt 2 : ℂ)⁻¹ := by
    simp [base, hne01.symm, h14]
  rw [hbase0, hbase1]
  have hsum_u : (∑ j : Fin 6, u j * (1 : ZMod 2)) = (hammingNorm u : ZMod 2) := by
    simp only [mul_one, hammingNorm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 6 ↦ u j ≠ 0)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ ¬ u j ≠ 0), u j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ not_not.mp (Finset.mem_filter.mp hj).2
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ u j ≠ 0), u j =
        (Finset.univ.filter (fun j : Fin 6 ↦ u j ≠ 0)).card := by
      calc
        _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin 6 ↦ u j ≠ 0), (1 : ZMod 2) :=
            Finset.sum_congr rfl fun j hj ↦
              (zmod2_cases_m (u j)).resolve_left (Finset.mem_filter.mp hj).2
        _ = _ := by simp
    rw [h0, add_zero, h1]
  have hω_val : ω = ((Real.sqrt 2 : ℂ)⁻¹) * (1 - Complex.I) := by
    have harg : -(Complex.I * Real.pi / 4) = (-(Real.pi / 4) : ℝ) * Complex.I := by push_cast; ring
    rw [show ω = Complex.exp (-(Complex.I * Real.pi / 4)) from rfl, harg, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hinv : (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
      field_simp [sqrt2_ne_zero]; rw [sq, sqrt2_mul_sqrt2]
    push_cast; rw [hinv]; ring
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  change (8 : ℂ)⁻¹ * (-Complex.I) ^ (hammingNorm u % 2) = _
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, ZMod.val_zero, pow_zero, one_mul, hsum_u,
    hω_val]
  rcases Nat.mod_two_eq_zero_or_one (hammingNorm u) with hm0 | hm1
  · have hz : (hammingNorm u : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hm0
    rw [hm0, hz, ZMod.val_zero, pow_zero, pow_zero, one_mul, mul_one]
    linear_combination -((8 : ℂ)⁻¹ * (1 - Complex.I) * (1 + Complex.I) * inv_sqrt2_mul_inv_sqrt2) +
      (8 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * hI2
  · have hz : (hammingNorm u : ZMod 2) = 1 := by
      have hdiv := Nat.div_add_mod (hammingNorm u) 2
      rw [hm1] at hdiv; rw [← hdiv]; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    rw [hm1, hz, ZMod.val_one, pow_one, pow_one]
    linear_combination -((8 : ℂ)⁻¹ * (1 - Complex.I) * (1 - Complex.I) * inv_sqrt2_mul_inv_sqrt2) -
      (8 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * hI2

/-- `|ψ₃⟩` (Eq. (150)) is a stabilizer state (`Z^{⊗ 6} (∏_{i<j} CZ_{ij}) |+^6⟩`). -/
theorem isStabilizerState_magicFStab3 : IsStabilizerState magicFStab3 := by
  let U := diagPhaseGate (n := 6) (fun _ ↦ 2) (fun _ _ ↦ 1)
  have hU : IsCliffordUnitary U := isCliffordUnitary_diagPhaseGate _ _
  have hplus : IsStabilizerState (canonicalTwoStabState 6 0 0) :=
    isStabilizerState_canonicalTwoStabState (by omega)
  suffices hEq : magicFStab3 = Matrix.toEuclideanLin U (canonicalTwoStabState 6 0 0) by
    rw [hEq]; exact isStabilizerState_toEuclideanLin_of_clifford hU hplus
  have h8 : (Real.sqrt ((2 : ℝ) ^ (6 - 0 - 0)) : ℂ) = 8 := by
    have : Real.sqrt ((2 : ℝ) ^ (6 - 0 - 0)) = 8 := by
      rw [show (2 : ℝ) ^ (6 - 0 - 0) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact_mod_cast this
  have hmod : ∀ x : Fin 6 → ZMod 2,
      (hammingNorm x * (hammingNorm x + 1) / 2) % 2 =
        ((∑ j : Fin 6, (x j).val) + ∑ j : Fin 6, ∑ m ∈ Finset.Ioi j, (x j * x m).val) % 2 := by
    decide
  have hpow_mod : ∀ k : ℕ, (-1 : ℂ) ^ k = (-1 : ℂ) ^ (k % 2) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul]
    norm_num
  ext x
  rw [show U = diagPhaseGate (n := 6) (fun _ ↦ 2) (fun _ _ ↦ 1) from rfl,
    diagPhaseGate_apply_ofLp, canonicalTwoStabState_apply]
  simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, zero_le, add_zero, true_and,
    ↓reduceIte, h8, one_mul]
  change (8 : ℂ)⁻¹ * (-1 : ℂ) ^ (hammingNorm x * (hammingNorm x + 1) / 2) = _
  have hlin : (∏ j : Fin 6, Complex.I ^ ((2 : ZMod 4) * ((x j).val : ZMod 4)).val) =
      (-1 : ℂ) ^ (∑ j : Fin 6, (x j).val) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases zmod2_cases_m (x j) with h0 | h1
    · simp [h0]
    · rw [h1, show ((2 : ZMod 4) * ((1 : ZMod 2).val : ZMod 4)).val = 2 by decide,
        ZMod.val_one, Complex.I_sq, pow_one]
  have hquad : (∏ j : Fin 6, ∏ m ∈ Finset.Ioi j, (-1 : ℂ) ^ (x j * x m).val) =
      (-1 : ℂ) ^ (∑ j : Fin 6, ∑ m ∈ Finset.Ioi j, (x j * x m).val) := by
    simp only [Finset.prod_pow_eq_pow_sum]
  rw [hlin, hquad, mul_comm ((8 : ℂ)⁻¹), ← pow_add]
  congr 1
  rw [hpow_mod (hammingNorm x * (hammingNorm x + 1) / 2), hmod x, ← hpow_mod]

/-- **Eqs. (143)–(144)** (`main.tex:143-144`):
`|cat_6(F)⟩ = (2/3)|ψ₁⟩ + e^{3iπ/4}(2/3)|ψ₂⟩ - e^{iπ/4}(2/3)|ψ₃⟩`. -/
theorem magicCatF_six_decomp :
    magicCatF 6 =
      ((2 : ℂ) / 3) • magicFStab1 +
      (Complex.exp (3 * Complex.I * Real.pi / 4) * (2 / 3)) • magicFStab2 +
      (-(Complex.exp (Complex.I * Real.pi / 4) * (2 / 3))) • magicFStab3 := by
  have hc2s2 : (Real.cos magicFBeta : ℂ) ^ 2 + (Real.sin magicFBeta : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq magicFBeta] :
      Real.cos magicFBeta ^ 2 + Real.sin magicFBeta ^ 2 = 1)
  have hcs : (Real.cos magicFBeta : ℂ) * (Real.sin magicFBeta : ℂ) = (Real.sqrt 6 : ℂ)⁻¹ := by
    exact_mod_cast cos_mul_sin_magicFBeta
  have hc2_sub : (Real.cos magicFBeta : ℂ) ^ 2 - (Real.sin magicFBeta : ℂ) ^ 2 =
      (Real.sqrt 3 : ℂ)⁻¹ := by
    exact_mod_cast cos_sq_sub_sin_sq_magicFBeta
  have hc2s2_mul : (Real.cos magicFBeta : ℂ) ^ 2 * (Real.sin magicFBeta : ℂ) ^ 2 = (6 : ℂ)⁻¹ := by
    have h := congrArg ((↑) : ℝ → ℂ) cos_sq_mul_sin_sq_magicFBeta
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
      Complex.ofReal_ofNat] at h
    exact h
  have hc6s6 : (Real.cos magicFBeta : ℂ) ^ 6 + (Real.sin magicFBeta : ℂ) ^ 6 = 1 / 2 := by
    have h1 : (Real.cos magicFBeta : ℂ) ^ 6 + (Real.sin magicFBeta : ℂ) ^ 6 =
        ((Real.cos magicFBeta : ℂ) ^ 2 + (Real.sin magicFBeta : ℂ) ^ 2) ^ 3 -
          3 * ((Real.cos magicFBeta : ℂ) ^ 2 * (Real.sin magicFBeta : ℂ) ^ 2) *
            ((Real.cos magicFBeta : ℂ) ^ 2 + (Real.sin magicFBeta : ℂ) ^ 2) := by ring
    rw [h1, hc2s2, hc2s2_mul]; norm_num
  have hc4s4_sub : (Real.cos magicFBeta : ℂ) ^ 4 - (Real.sin magicFBeta : ℂ) ^ 4 =
      (Real.sqrt 3 : ℂ)⁻¹ := by
    have h1 : (Real.cos magicFBeta : ℂ) ^ 4 - (Real.sin magicFBeta : ℂ) ^ 4 =
        ((Real.cos magicFBeta : ℂ) ^ 2 - (Real.sin magicFBeta : ℂ) ^ 2) *
          ((Real.cos magicFBeta : ℂ) ^ 2 + (Real.sin magicFBeta : ℂ) ^ 2) := by ring
    rw [h1, hc2_sub, hc2s2, mul_one]
  have hsqrt63 : ((Real.sqrt 6 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = (3 * Real.sqrt 2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 6)⁻¹ * (Real.sqrt 3)⁻¹ = (3 * Real.sqrt 2)⁻¹ := by
      rw [← mul_inv, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6),
        show (6 : ℝ) * 3 = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    exact_mod_cast hr
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have h34 : (3 : ZMod 4).val = 3 := by decide
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, Complex.I_sq, pow_one]; ring
  ext x
  rw [magicCatF_eq, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.smul_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, magicF_eq, magicFPerp_eq, tensorPow_mkQubit_apply, tensorPow_mkQubit_apply]
  change _ = ((2 : ℂ) / 3) * (if x = 0 then (Real.sqrt 2 : ℂ)⁻¹ else
      if x = fun _ ↦ 1 then Complex.I ^ (3 : ZMod 4).val * (Real.sqrt 2 : ℂ)⁻¹ else 0) +
    (Complex.exp (3 * Complex.I * Real.pi / 4) * (2 / 3)) *
      ((8 : ℂ)⁻¹ * (-Complex.I) ^ (hammingNorm x % 2)) +
    (-(Complex.exp (Complex.I * Real.pi / 4) * (2 / 3))) *
      ((8 : ℂ)⁻¹ * (-1 : ℂ) ^ (hammingNorm x * (hammingNorm x + 1) / 2))
  simp only [hammingNorm_eq_zero.symm, hammingNorm_eq_six_iff, h34, hI3,
    exp_three_I_pi_div_four_eq]
  have hw_le : hammingNorm x ≤ 6 := by
    simpa [hammingNorm] using Finset.card_le_univ (Finset.univ.filter fun i : Fin 6 ↦ x i ≠ 0)
  set w := hammingNorm x
  have hω_sq := exp_I_pi_div_four_sq
  have hω_val := exp_I_pi_div_four_eq
  interval_cases w
  · simp only [Nat.sub_zero, pow_zero, mul_one, ↓reduceIte, Nat.zero_mod, zero_mul, Nat.zero_div]
    rw [hc6s6, hω_val]
    linear_combination -((12 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * hI2)
  · simp only [Nat.reduceSub, pow_one, one_ne_zero, show (1 : ℕ) ≠ 6 by omega, ↓reduceIte,
      Nat.mod_succ, Nat.reduceAdd, show (2 : ℕ) / 2 = 1 from rfl]
    have hL : (Real.cos magicFBeta : ℂ) ^ 5 *
          (Complex.exp (Complex.I * Real.pi / 4) * (Real.sin magicFBeta : ℂ)) +
        (Real.sin magicFBeta : ℂ) ^ 5 *
          (-(Complex.exp (Complex.I * Real.pi / 4) * (Real.cos magicFBeta : ℂ))) =
        Complex.exp (Complex.I * Real.pi / 4) *
          ((Real.cos magicFBeta : ℂ) * (Real.sin magicFBeta : ℂ)) *
          ((Real.cos magicFBeta : ℂ) ^ 4 - (Real.sin magicFBeta : ℂ) ^ 4) := by ring
    rw [hL, hcs, hc4s4_sub, mul_assoc (Complex.exp _), hsqrt63, mul_inv]
    linear_combination (3 : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi / 4) *
        inv_sqrt2_mul_inv_sqrt2 +
      (12 : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi / 4) * hI2
  · simp only [Nat.reduceSub, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 6 by omega, ↓reduceIte,
      Nat.mod_self, pow_zero, mul_one, Nat.reduceAdd, show (2 : ℕ) * 3 / 2 = 3 from rfl]
    have hL : (Real.cos magicFBeta : ℂ) ^ 4 *
          (Complex.exp (Complex.I * Real.pi / 4) * (Real.sin magicFBeta : ℂ)) ^ 2 +
        (Real.sin magicFBeta : ℂ) ^ 4 *
          (-(Complex.exp (Complex.I * Real.pi / 4) * (Real.cos magicFBeta : ℂ))) ^ 2 =
        Complex.exp (Complex.I * Real.pi / 4) ^ 2 *
          ((Real.cos magicFBeta : ℂ) ^ 2 * (Real.sin magicFBeta : ℂ) ^ 2) *
          ((Real.cos magicFBeta : ℂ) ^ 2 + (Real.sin magicFBeta : ℂ) ^ 2) := by ring
    rw [hL, hω_sq, hc2s2_mul, hc2s2, hω_val]
    have hneg13 : (-1 : ℂ) ^ 3 = -1 := by norm_num
    rw [hneg13]
    linear_combination -((12 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * hI2)
  · simp only [Nat.reduceSub, OfNat.ofNat_ne_zero, show (3 : ℕ) ≠ 6 by omega, ↓reduceIte,
      show (3 : ℕ) % 2 = 1 from rfl, pow_one, show (3 : ℕ) * (3 + 1) / 2 = 6 from rfl]
    have hL : (Real.cos magicFBeta : ℂ) ^ 3 *
          (Complex.exp (Complex.I * Real.pi / 4) * (Real.sin magicFBeta : ℂ)) ^ 3 +
        (Real.sin magicFBeta : ℂ) ^ 3 *
          (-(Complex.exp (Complex.I * Real.pi / 4) * (Real.cos magicFBeta : ℂ))) ^ 3 = 0 := by ring
    rw [hL, mul_zero]
    have hneg16 : (-1 : ℂ) ^ 6 = 1 := by norm_num
    rw [hneg16]
    linear_combination (12 : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi / 4) * hI2
  · simp only [Nat.reduceSub, OfNat.ofNat_ne_zero, show (4 : ℕ) ≠ 6 by omega, ↓reduceIte,
      show (4 : ℕ) % 2 = 0 from rfl, pow_zero, mul_one, show (4 : ℕ) * (4 + 1) / 2 = 10 from rfl]
    have hω4 : Complex.exp (Complex.I * Real.pi / 4) ^ 4 = -1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hω_sq, Complex.I_sq]
    have hL : (Real.cos magicFBeta : ℂ) ^ 2 *
          (Complex.exp (Complex.I * Real.pi / 4) * (Real.sin magicFBeta : ℂ)) ^ 4 +
        (Real.sin magicFBeta : ℂ) ^ 2 *
          (-(Complex.exp (Complex.I * Real.pi / 4) * (Real.cos magicFBeta : ℂ))) ^ 4 =
        Complex.exp (Complex.I * Real.pi / 4) ^ 4 *
          ((Real.cos magicFBeta : ℂ) ^ 2 * (Real.sin magicFBeta : ℂ) ^ 2) *
          ((Real.sin magicFBeta : ℂ) ^ 2 + (Real.cos magicFBeta : ℂ) ^ 2) := by ring
    rw [hL, hω4, hc2s2_mul, add_comm ((Real.sin magicFBeta : ℂ) ^ 2), hc2s2, hω_val]
    have hneg110 : (-1 : ℂ) ^ 10 = 1 := by norm_num
    rw [hneg110]
    linear_combination -((12 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * hI2)
  · simp only [Nat.reduceSub, OfNat.ofNat_ne_zero, show (5 : ℕ) ≠ 6 by omega, ↓reduceIte,
      show (5 : ℕ) % 2 = 1 from rfl, pow_one, show (5 : ℕ) * (5 + 1) / 2 = 15 from rfl]
    have hω5 : Complex.exp (Complex.I * Real.pi / 4) ^ 5 =
        -Complex.exp (Complex.I * Real.pi / 4) := by
      rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, pow_add, pow_mul, hω_sq, Complex.I_sq, pow_one]; ring
    have hL : (Real.cos magicFBeta : ℂ) *
          (Complex.exp (Complex.I * Real.pi / 4) * (Real.sin magicFBeta : ℂ)) ^ 5 +
        (Real.sin magicFBeta : ℂ) *
          (-(Complex.exp (Complex.I * Real.pi / 4) * (Real.cos magicFBeta : ℂ))) ^ 5 =
        -(Complex.exp (Complex.I * Real.pi / 4) ^ 5) *
          ((Real.cos magicFBeta : ℂ) * (Real.sin magicFBeta : ℂ)) *
          ((Real.cos magicFBeta : ℂ) ^ 4 - (Real.sin magicFBeta : ℂ) ^ 4) := by ring
    rw [hL, hω5, neg_neg, hcs, hc4s4_sub, mul_assoc (Complex.exp _), hsqrt63, mul_inv]
    have hneg115 : (-1 : ℂ) ^ 15 = -1 := by norm_num
    rw [hneg115]
    linear_combination (3 : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi / 4) *
        inv_sqrt2_mul_inv_sqrt2 +
      (12 : ℂ)⁻¹ * Complex.exp (Complex.I * Real.pi / 4) * hI2
  · simp only [Nat.sub_self, pow_zero, one_mul, OfNat.ofNat_ne_zero, ↓reduceIte,
      show (6 : ℕ) % 2 = 0 from rfl, mul_one, show (6 : ℕ) * (6 + 1) / 2 = 21 from rfl]
    have hω6 : Complex.exp (Complex.I * Real.pi / 4) ^ 6 = -Complex.I := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hω_sq, hI3]
    have hL : (Complex.exp (Complex.I * Real.pi / 4) * (Real.sin magicFBeta : ℂ)) ^ 6 +
        (-(Complex.exp (Complex.I * Real.pi / 4) * (Real.cos magicFBeta : ℂ))) ^ 6 =
        Complex.exp (Complex.I * Real.pi / 4) ^ 6 *
          ((Real.cos magicFBeta : ℂ) ^ 6 + (Real.sin magicFBeta : ℂ) ^ 6) := by ring
    rw [hL, hω6, hc6s6, hω_val]
    have hneg121 : (-1 : ℂ) ^ 21 = -1 := by norm_num
    rw [hneg121]
    linear_combination -((12 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * hI2)

/-- `χ(cat_6(F)) ≤ 3` (`main.tex:153`). -/
theorem stabilizerRank_magicCatF_six_le : stabilizerRank (magicCatF 6) ≤ 3 := by
  refine stabilizerRank_le_of_decomp ![magicFStab1, magicFStab2, magicFStab3]
    ![((2 : ℂ) / 3), Complex.exp (3 * Complex.I * Real.pi / 4) * (2 / 3),
      -(Complex.exp (Complex.I * Real.pi / 4) * (2 / 3))]
    (fun i ↦ by
      fin_cases i
      · exact isStabilizerState_magicFStab1
      · exact isStabilizerState_magicFStab2
      · exact isStabilizerState_magicFStab3) ?_
  rw [Fin.sum_univ_three]
  exact magicCatF_six_decomp

/-- Chain contraction bound for the `F`-magic cat state: `χ(cat_{4ℓ + 2}(F)) ≤ 3^ℓ`. -/
theorem stabilizerRank_magicCatF_chain (ℓ : ℕ) :
    stabilizerRank (magicCatF (4 * ℓ + 2)) ≤ 3 ^ ℓ := by
  induction ℓ with
  | zero =>
    simp only [pow_zero]
    exact le_of_eq stabilizerRank_magicCatF_two
  | succ ℓ ih =>
    have hstep := stabilizerRank_genCat_contract_le norm_magicF norm_magicFPerp
      inner_magicF_perp (a := 4 * ℓ + 2) (b := 6) (by omega) (by omega)
    simp only [← magicCatF_eq_genCat] at hstep
    have hidx : (4 * ℓ + 2 - 1) + (6 - 1) = 4 * (ℓ + 1) + 2 := by omega
    rw [hidx, stabilizerRank_magicCatF_two, one_mul] at hstep
    rw [pow_succ]
    exact hstep.trans (Nat.mul_le_mul ih stabilizerRank_magicCatF_six_le)

end CatDecompositions

/-! ### 5. Numerical exponent bound and Theorem 1 (`res magic`) -/

section Theorem1

/-- The magic-state stabilizer-rank exponent `α = log₂(3) / 4`. -/
def magicRankExponent : ℝ := Real.logb 2 3 / 4

/-- Equation lemma for `magicRankExponent`. -/
theorem magicRankExponent_eq : magicRankExponent = Real.logb 2 3 / 4 := by rfl

/-- `α = log₂(3) / 4 ≤ 0.3963` (`main.tex:160`), proved unconditionally via `3^135 < 2^214`. -/
theorem magicRankExponent_le : magicRankExponent ≤ 0.3963 := by
  rw [magicRankExponent_eq]
  have hpow : (3 : ℝ) ^ (135 : ℕ) < (2 : ℝ) ^ (214 : ℕ) := by norm_num
  have hlog : Real.logb 2 ((3 : ℝ) ^ (135 : ℕ)) < Real.logb 2 ((2 : ℝ) ^ (214 : ℕ)) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  norm_num at hlog
  linarith

private lemma pow_three_le_magicRankExponent_rpow (m : ℕ) :
    (3 : ℝ) ^ (m / 4 + 1) ≤ 3 * (2 : ℝ) ^ (magicRankExponent * (m : ℝ)) := by
  let ℓ : ℕ := m / 4 + 1
  have h3_eq : (3 : ℝ) ^ ℓ = (2 : ℝ) ^ (magicRankExponent * (4 * (ℓ : ℝ))) := by
    rw [magicRankExponent_eq, ← Real.rpow_natCast,
      show Real.logb 2 3 / 4 * (4 * (ℓ : ℝ)) = Real.logb 2 3 * (ℓ : ℝ) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        (by norm_num : (0 : ℝ) < 3)]
  have h4ℓ : (4 * (ℓ : ℝ)) ≤ (m : ℝ) + 4 := by
    have : 4 * ℓ ≤ m + 4 := by omega
    exact_mod_cast this
  have hα_pos : 0 ≤ magicRankExponent := by
    rw [magicRankExponent_eq]
    exact div_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) ≤ 3))
      (by norm_num)
  have h1 : (2 : ℝ) ^ (magicRankExponent * (4 * (ℓ : ℝ))) ≤
      (2 : ℝ) ^ (magicRankExponent * ((m : ℝ) + 4)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left h4ℓ hα_pos)
  have h2 : (2 : ℝ) ^ (magicRankExponent * ((m : ℝ) + 4)) =
      (2 : ℝ) ^ (magicRankExponent * (m : ℝ)) * (2 : ℝ) ^ (magicRankExponent * 4) := by
    rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h3 : (2 : ℝ) ^ (magicRankExponent * 4) = 3 := by
    rw [magicRankExponent_eq, div_mul_cancel₀ _ (by norm_num),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        (by norm_num : (0 : ℝ) < 3)]
  rw [h3] at h2
  linarith [h3_eq, h1, h2]

/-- Non-asymptotic upper bound `χ(T^{⊗ m}) ≤ 6 · 2^{α m}` for all `m : ℕ`. -/
theorem stabilizerRank_magicT_pow_le (m : ℕ) :
    (stabilizerRank (tensorPow magicT m) : ℝ) ≤
      6 * (2 : ℝ) ^ (magicRankExponent * (m : ℝ)) := by
  let ℓ : ℕ := m / 4 + 1
  have hm_le : m ≤ 4 * ℓ + 2 := by omega
  have hne : magicT ≠ 0 := fun h ↦ by
    have := norm_magicT; rw [h, norm_zero] at this; norm_num at this
  have hnat : stabilizerRank (tensorPow magicT m) ≤ 2 * 3 ^ ℓ :=
    (stabilizerRank_tensorPow_le_of_le hne hm_le).trans
      ((stabilizerRank_magicT_le_two_mul_magicCat (by omega)).trans
        (Nat.mul_le_mul_left 2 (stabilizerRank_magicCat_chain ℓ)))
  have hreal : (stabilizerRank (tensorPow magicT m) : ℝ) ≤ 2 * (3 : ℝ) ^ ℓ := by exact_mod_cast hnat
  linarith [hreal, pow_three_le_magicRankExponent_rpow m]

/-- Non-asymptotic upper bound `χ(F^{⊗ m}) ≤ 12 · 2^{α m}` for all `m : ℕ`. -/
theorem stabilizerRank_magicF_pow_le (m : ℕ) :
    (stabilizerRank (tensorPow magicF m) : ℝ) ≤
      12 * (2 : ℝ) ^ (magicRankExponent * (m : ℝ)) := by
  let ℓ : ℕ := m / 4 + 1
  have hm_le : m ≤ 4 * ℓ + 2 := by omega
  have hne : magicF ≠ 0 := fun h ↦ by
    have := norm_magicF; rw [h, norm_zero] at this; norm_num at this
  have hcat : stabilizerRank (genCat magicF magicFPerp (4 * ℓ + 2)) ≤ 3 ^ ℓ := by
    rw [← magicCatF_eq_genCat]; exact stabilizerRank_magicCatF_chain ℓ
  have hnat : stabilizerRank (tensorPow magicF m) ≤ 4 * 3 ^ ℓ :=
    (stabilizerRank_tensorPow_le_of_le hne hm_le).trans
      ((stabilizerRank_tensorPow_le_four_mul_genCat norm_magicF inner_magicF_perp
          (by omega)).trans
        (Nat.mul_le_mul_left 4 hcat))
  have hreal : (stabilizerRank (tensorPow magicF m) : ℝ) ≤ 4 * (3 : ℝ) ^ ℓ := by exact_mod_cast hnat
  linarith [hreal, pow_three_le_magicRankExponent_rpow m]

/-- **Theorem 1** (`res magic`, `main.tex:155-161`):
For `|ψ⟩ ∈ {|T⟩, |F⟩}`, `χ(ψ^{⊗ m}) = O(2^{α m})` where `α = log₂(3) / 4 ≤ 0.3963`. -/
theorem theorem_magic_states_bound {ψ : QubitHilbert (Fin 1)}
    (hψ : ψ = magicT ∨ ψ = magicF) :
    (fun m : ℕ ↦ (stabilizerRank (tensorPow ψ m) : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (2 : ℝ) ^ (magicRankExponent * (m : ℝ))) ∧
      magicRankExponent = Real.logb 2 3 / 4 ∧ magicRankExponent ≤ 0.3963 := by
  refine ⟨?_, magicRankExponent_eq, magicRankExponent_le⟩
  rcases hψ with rfl | rfl
  · rw [Asymptotics.isBigO_iff]
    refine ⟨6, Filter.Eventually.of_forall fun m ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact stabilizerRank_magicT_pow_le m
  · rw [Asymptotics.isBigO_iff]
    refine ⟨12, Filter.Eventually.of_forall fun m ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact stabilizerRank_magicF_pow_le m

end Theorem1

end Papers.arxiv_2106_07740
