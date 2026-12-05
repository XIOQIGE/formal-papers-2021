module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Yohann D'Anello, Simon
   Perdrix, "Quantum Algorithms and Oracles with the Scalable ZX-calculus", arXiv:2104.01043,
   https://arxiv.org/abs/2104.01043, DOI: https://doi.org/10.4204/EPTCS.343.10. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import Papers.arxiv_2104_01043.CPM
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalable ZX/ZH Arachnids and Core Equational Laws (§1.3–§1.4)

This module formalizes Section 1.3 (Arachnids) and the semantic formulas of Section 1.4 of
T. Carette, Y. D'Anello, and S. Perdrix, *Quantum Algorithms and Oracles with the Scalable
ZX-calculus* (`arXiv:2104.01043`, `main.tex` lines 214–279),
using the well-tempered scalar normalization (`★ = 1 / √2` in `CPM₂`, i.e., `2^{-1/4}` in
`FHilb₂`). Bialgebra laws, states, and gates continue in `Papers.arxiv_2104_01043.Gates`.

## Main definitions

- `Papers.arxiv_2104_01043.twoRpow`, `wellTemperedStarFHilb`, `wellTemperedStarCPM`:
  powers of `2` and the well-tempered star scalar (`main.tex:268`).
- `Papers.arxiv_2104_01043.blocksEquiv`, `bitInnerSign`, `hadamardPow`: block register
  indexing and `k`-qubit Hadamard transform `H^{⊗k}`.
- `Papers.arxiv_2104_01043.zSpider`, `xSpider`, `hBox` (and `CPM₂` lifts `zSpiderCPM`,
  `xSpiderCPM`, `hBoxCPM`): scalable green Z-spiders, red X-spiders, and yellow H-boxes
  of type `[k]^n → [k]^m` (`main.tex:219, 273–277`).

## Main results

- Divider/gatherer splitting (`dig`, `dir`, `dih`, `main.tex:225`), flexsymmetry (`fl`,
  `main.tex:231`), leg-bending (`dg`, `dr`, `dh`, `main.tex:237`), spider fusion (`gar`, `rar`,
  `hha`, `main.tex:243–246`), and color change (`hadamardPow_mul_zSpider_mul_hadamardPow`).
- Identification of `hadamardPow` with `Cslib.Quantum.hadamardTransform` and `Gate.hadamard`.
-/

public section

namespace Papers.arxiv_2104_01043

open Matrix Finset Cslib Cslib.Quantum

/-! ### Well-tempered powers of `2` and block indexing -/

/-- Real power `2^e` coerced to `ℂ`, used for well-tempered ZX/ZH scalar normalizations. -/
noncomputable def twoRpow (e : ℝ) : ℂ := ((2 : ℝ) ^ e : ℝ)

@[simp] theorem twoRpow_zero : twoRpow 0 = 1 := by simp [twoRpow]

theorem twoRpow_add (a b : ℝ) : twoRpow a * twoRpow b = twoRpow (a + b) := by
  simp only [twoRpow]
  rw [← Complex.ofReal_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

theorem twoRpow_natCast (n : ℕ) : twoRpow n = (2 : ℂ) ^ n := by
  simp [twoRpow]

theorem twoRpow_neg_half : twoRpow (-1 / 2 : ℝ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp only [twoRpow]
  congr 1
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]

theorem twoRpow_star (e : ℝ) : star (twoRpow e) = twoRpow e := by
  simp [twoRpow]

theorem twoRpow_ne_zero (e : ℝ) : twoRpow e ≠ 0 := by
  simp only [twoRpow, ne_eq, Complex.ofReal_eq_zero]
  exact ne_of_gt (Real.rpow_pos_of_pos (by norm_num) e)

theorem twoRpow_nonneg (e : ℝ) : (twoRpow e).im = 0 ∧ 0 ≤ (twoRpow e).re := by
  refine ⟨by simp [twoRpow], ?_⟩
  simp only [twoRpow, Complex.ofReal_re]
  exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) e)

theorem twoRpow_mul_two (e : ℝ) : twoRpow e * 2 = twoRpow (e + 1) := by
  rw [← twoRpow_add]
  simp [twoRpow]

/-- Well-tempered scalar `★` in `FHilb₂` (`2^{-1/4}`), squaring to `1 / √2` in `CPM₂`
(`main.tex:268`). -/
noncomputable def wellTemperedStarFHilb : Matrix (BitString 0) (BitString 0) ℂ :=
  twoRpow (-1 / 4 : ℝ) • (1 : Matrix (BitString 0) (BitString 0) ℂ)

/-- Well-tempered scalar `⟦★⟧ : ρ ↦ (1 / √2) ρ` in `CPM₂` (`main.tex:268`). -/
noncomputable def wellTemperedStarCPM : CPMMap 0 0 :=
  CPMMap.ofMatrix wellTemperedStarFHilb

theorem wellTemperedStarCPM_apply (ρ : Matrix (BitString 0) (BitString 0) ℂ) :
    wellTemperedStarCPM.apply ρ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ρ := by
  rw [wellTemperedStarCPM, CPMMap.ofMatrix_apply, wellTemperedStarFHilb,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, twoRpow_star, twoRpow_add]
  have h : (-1 / 4 : ℝ) + (-1 / 4 : ℝ) = -1 / 2 := by ring
  rw [h, twoRpow_neg_half]

/-- Equivalence splitting a register `BitString (n * k)` into `n` blocks of width `k`. -/
@[expose] def blocksEquiv (k n : ℕ) : BitString (n * k) ≃ (Fin n → BitString k) where
  toFun x i j := x ⟨i.val * k + j.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    calc i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * k := by ring
      _ ≤ n * k := Nat.mul_le_mul_right k hi⟩
  invFun f idx :=
    have hk : 0 < k := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt)
    f ⟨idx.val / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm n k))⟩
      ⟨idx.val % k, Nat.mod_lt idx.val hk⟩
  left_inv x := by
    funext idx
    dsimp only
    congr 1
    ext
    dsimp only
    have h := Nat.div_add_mod idx.val k
    linarith [Nat.mul_comm k (idx.val / k)]
  right_inv f := by
    funext i j
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    have hdiv : (i.val * k + j.val) / k = i.val := by
      rw [Nat.mul_comm i.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * k + j.val) % k = j.val := by
      rw [Nat.mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    dsimp only
    congr 1
    · ext; exact hdiv
    · ext; exact hmod

theorem blocksEquiv_symm_mul_add {k n : ℕ} (f : Fin n → BitString k) (i : Fin n) (j : Fin k) :
    blocksEquiv k n ((blocksEquiv k n).symm f) i j = f i j := by
  rw [(blocksEquiv k n).apply_symm_apply]

/-- Sign factor `(-1)^{y · x} = ∏_j (-1)^{y_j ∧ x_j}` on `k`-bit strings. -/
def bitInnerSign {k : ℕ} (y x : BitString k) : ℂ :=
  ∏ j : Fin k, if y j && x j then (-1 : ℂ) else 1

theorem bitInnerSign_apply {k : ℕ} (y x : BitString k) :
    bitInnerSign y x = ∏ j : Fin k, if y j && x j then (-1 : ℂ) else 1 := by
  rfl

theorem bitInnerSign_comm {k : ℕ} (y x : BitString k) :
    bitInnerSign y x = bitInnerSign x y := by
  simp only [bitInnerSign, Bool.and_comm]

theorem bitInnerSign_zero_left {k : ℕ} (x : BitString k) :
    bitInnerSign (fun _ ↦ false) x = 1 := by
  simp [bitInnerSign]

theorem bitInnerSign_zero_right {k : ℕ} (y : BitString k) :
    bitInnerSign y (fun _ ↦ false) = 1 := by
  simp [bitInnerSign]

theorem bitInnerSign_joinBits {a b : ℕ} (y₁ : BitString a) (y₂ : BitString b)
    (x₁ : BitString a) (x₂ : BitString b) :
    bitInnerSign (joinBits y₁ y₂) (joinBits x₁ x₂) =
      bitInnerSign y₁ x₁ * bitInnerSign y₂ x₂ := by
  simp only [bitInnerSign, Fin.prod_univ_add, joinBits_castAdd, joinBits_natAdd]

theorem blocksEquiv_apply {k n : ℕ} (x : BitString (n * k)) (i : Fin n) (j : Fin k) :
    blocksEquiv k n x i j = x ⟨i.val * k + j.val, by
      have hi : i.val + 1 ≤ n := i.isLt
      calc i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right k hi⟩ := by
  rfl

theorem blocksEquiv_one_castBits (k : ℕ) (y : BitString k) (r : Fin 1) :
    blocksEquiv k 1 (castBits (Nat.one_mul k).symm y) r = y := by
  funext j
  rw [blocksEquiv_apply, castBits_apply]
  congr 1; ext
  simp [Fin.eq_zero r]

private theorem bit_sign_xor (a b c : Bool) :
    (if a && (b ^^ c) then (-1 : ℂ) else 1) =
      (if a && b then (-1 : ℂ) else 1) * (if a && c then (-1 : ℂ) else 1) := by
  cases a <;> cases b <;> cases c <;> simp

theorem bitInnerSign_xor_right {k : ℕ} (y x₁ x₂ : BitString k) :
    bitInnerSign y (fun j ↦ x₁ j ^^ x₂ j) = bitInnerSign y x₁ * bitInnerSign y x₂ := by
  simp only [bitInnerSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ bit_sign_xor (y j) (x₁ j) (x₂ j)

theorem bitInnerSign_xor_left {k : ℕ} (y₁ y₂ x : BitString k) :
    bitInnerSign (fun j ↦ y₁ j ^^ y₂ j) x = bitInnerSign y₁ x * bitInnerSign y₂ x := by
  rw [bitInnerSign_comm (fun j ↦ y₁ j ^^ y₂ j), bitInnerSign_xor_right,
    bitInnerSign_comm x y₁, bitInnerSign_comm x y₂]

theorem bitInnerSign_eq_signVal_dotProduct {k : ℕ} (y x : BitString k) :
    bitInnerSign y x = ((Cslib.BitString.signVal (y ⬝ᵥ x) : ℝ) : ℂ) := by
  simp only [bitInnerSign, dotProduct]
  have h : ∀ (s : Finset (Fin k)),
      (∏ j ∈ s, if y j && x j then (-1 : ℂ) else 1) =
        ((Cslib.BitString.signVal (∑ j ∈ s, y j * x j) : ℝ) : ℂ) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [Cslib.BitString.signVal]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      have hmul : y a * x a = (y a && x a) := rfl
      have hff : (false + false : Bool) = false := rfl
      have hft : (false + true : Bool) = true := rfl
      have htf : (true + false : Bool) = true := rfl
      have htt : (true + true : Bool) = false := rfl
      have hadd : ∀ u v : Bool,
          Cslib.BitString.signVal (u + v) =
            Cslib.BitString.signVal u * Cslib.BitString.signVal v := by
        intro u v
        cases u <;> cases v <;> simp [Cslib.BitString.signVal, hff, hft, htf, htt]
      rw [hadd, Complex.ofReal_mul, hmul]
      cases y a <;> cases x a <;> simp [Cslib.BitString.signVal]
  exact h Finset.univ

theorem sum_bitInnerSign_mul {k : ℕ} (y x : BitString k) :
    ∑ u : BitString k, bitInnerSign y u * bitInnerSign u x =
      if y = x then (2 : ℂ) ^ k else 0 := by
  have hfac : ∑ u : BitString k, bitInnerSign y u * bitInnerSign u x =
      ∏ j : Fin k, ∑ b : Bool,
        (if y j && b then (-1 : ℂ) else 1) * (if b && x j then (-1 : ℂ) else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [bitInnerSign, ← Finset.prod_mul_distrib]
  rw [hfac]
  have hbit : ∀ j : Fin k,
      (∑ b : Bool, (if y j && b then (-1 : ℂ) else 1) * (if b && x j then (-1 : ℂ) else 1)) =
        if y j = x j then (2 : ℂ) else 0 := by
    intro j
    rw [Fintype.sum_bool]
    cases y j <;> cases x j <;> norm_num
  simp_rw [hbit]
  by_cases h : y = x
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j : Fin k, y j ≠ x j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem sum_bitInnerSign {k : ℕ} (y : BitString k) :
    ∑ u : BitString k, bitInnerSign y u = if y = fun _ ↦ false then (2 : ℂ) ^ k else 0 := by
  simpa [bitInnerSign_zero_right] using sum_bitInnerSign_mul y (fun _ ↦ false)

/-- The `k`-qubit Hadamard transform `H^{⊗k}` in `FHilb₂`. -/
noncomputable def hadamardPow (k : ℕ) : Matrix (BitString k) (BitString k) ℂ :=
  Matrix.of fun y x ↦ twoRpow (-(k : ℝ) / 2) * bitInnerSign y x

theorem hadamardPow_apply (k : ℕ) (y x : BitString k) :
    hadamardPow k y x = twoRpow (-(k : ℝ) / 2) * bitInnerSign y x := by
  rfl

theorem hadamardPow_conjTranspose (k : ℕ) : (hadamardPow k)ᴴ = hadamardPow k := by
  ext y x
  simp only [conjTranspose_apply, hadamardPow_apply, star_mul', twoRpow_star, bitInnerSign,
    star_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases hx : x j <;> cases hy : y j <;> simp

theorem hadamardPow_mul_self (k : ℕ) : hadamardPow k * hadamardPow k = 1 := by
  ext y x
  simp only [Matrix.mul_apply, hadamardPow_apply, Matrix.one_apply]
  have hmul : ∑ u : BitString k,
      (twoRpow (-(k : ℝ) / 2) * bitInnerSign y u) * (twoRpow (-(k : ℝ) / 2) * bitInnerSign u x) =
      twoRpow (-(k : ℝ)) * ∑ u : BitString k, bitInnerSign y u * bitInnerSign u x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    calc (twoRpow (-(k : ℝ) / 2) * bitInnerSign y u) *
            (twoRpow (-(k : ℝ) / 2) * bitInnerSign u x)
        = (twoRpow (-(k : ℝ) / 2) * twoRpow (-(k : ℝ) / 2)) *
            (bitInnerSign y u * bitInnerSign u x) := by ring
      _ = twoRpow (-(k : ℝ)) * (bitInnerSign y u * bitInnerSign u x) := by
          rw [twoRpow_add]; congr 2; ring
  rw [hmul, sum_bitInnerSign_mul]
  split_ifs
  · rw [← twoRpow_natCast, twoRpow_add]
    simp
  · simp

theorem hadamardPow_tensor (a b : ℕ) :
    fhilbTensor (hadamardPow a) (hadamardPow b) = hadamardPow (a + b) := by
  ext y x
  simp only [fhilbTensor_apply, hadamardPow_apply]
  have hy : y = joinBits (splitBits a b y).1 (splitBits a b y).2 := (joinBits_splitBits y).symm
  have hx : x = joinBits (splitBits a b x).1 (splitBits a b x).2 := (joinBits_splitBits x).symm
  conv_rhs => rw [hy, hx]
  rw [bitInnerSign_joinBits]
  have he : -(a : ℝ) / 2 + -(b : ℝ) / 2 = -((a + b : ℕ) : ℝ) / 2 := by push_cast; ring
  rw [← he, ← twoRpow_add]
  ring

/-- `hadamardPow k` agrees with `Cslib.Quantum.hadamardTransform` on `k`-qubit registers. -/
theorem hadamardPow_toEuclideanLin_eq_hadamardTransform (k : ℕ) (ψ : Qubits k) :
    (hadamardPow k).toEuclideanLin ψ =
      hadamardTransform (Equiv.prodPUnit (BitString k)).symm ψ := by
  ext y
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct,
    hadamardPow_apply, hadamardTransform_apply, Equiv.symm_symm, Equiv.prodPUnit_symm_apply,
    Equiv.prodPUnit_apply, Fintype.card_fin]
  have hpull : ∑ x : BitString k, twoRpow (-(k : ℝ) / 2) * bitInnerSign y x * ψ.ofLp x =
      twoRpow (-(k : ℝ) / 2) * ∑ x : BitString k, bitInnerSign y x * ψ.ofLp x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hpull]
  have hsc : twoRpow (-(k : ℝ) / 2) = (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) := by
    simp only [twoRpow]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  rw [hsc]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [bitInnerSign_comm, bitInnerSign_eq_signVal_dotProduct]
  rfl

theorem hadamardPow_one_eq_gate :
    hadamardPow 1 = (Gate.hadamard : Matrix (BitString 1) (BitString 1) ℂ) := by
  ext y x
  simp only [hadamardPow_apply, Gate.hadamard_apply, bitInnerSign, Fin.prod_univ_one,
    Nat.cast_one, twoRpow_neg_half, mul_comm]

/-! ### Scalable Green, Red, and Yellow Arachnids (`main.tex:214-279`) -/

/-- Single-wire green Z-spider of type `n → m` with phase `α : ℝ` (`main.tex:273`). -/
noncomputable def zSpider1 (n m : ℕ) (α : ℝ) : Matrix (BitString m) (BitString n) ℂ :=
  Matrix.of fun y x ↦
    twoRpow (((n + m : ℝ) - 2) / 4) *
      ((if (∀ i, x i = false) ∧ (∀ j, y j = false) then (1 : ℂ) else 0) +
       (if (∀ i, x i = true) ∧ (∀ j, y j = true) then Complex.exp (α * Complex.I) else 0))

/-- Single-wire red X-spider of type `n → m` with phase `α : ℝ` (`main.tex:275`). -/
noncomputable def xSpider1 (n m : ℕ) (α : ℝ) : Matrix (BitString m) (BitString n) ℂ :=
  Matrix.of fun y x ↦
    twoRpow ((2 - (n + m : ℝ)) / 4) *
      ((1 + Complex.exp (α * Complex.I) *
        (∏ i : Fin n, if x i then (-1 : ℂ) else 1) *
        (∏ j : Fin m, if y j then (-1 : ℂ) else 1)) / 2)

/-- Single-wire yellow H-box (harvestman) of type `n → m` with label `c : ℂ` (`main.tex:277`). -/
noncomputable def hBox1 (n m : ℕ) (c : ℂ) : Matrix (BitString m) (BitString n) ℂ :=
  Matrix.of fun y x ↦
    twoRpow (-(n + m : ℝ) / 4) *
      (if (∀ i, x i = true) ∧ (∀ j, y j = true) then c else 1)

/-- Scalable green Z-spider `Z_k(a) : [k]^n → [k]^m` in `FHilb₂` (`main.tex:273`). -/
noncomputable def zSpider (k n m : ℕ) (a : Fin k → ℝ) :
    Matrix (BitString (m * k)) (BitString (n * k)) ℂ :=
  Matrix.of fun y x ↦
    ∏ j : Fin k, zSpider1 n m (a j)
      (fun r ↦ blocksEquiv k m y r j) (fun l ↦ blocksEquiv k n x l j)

/-- Scalable red X-spider `X_k(a) : [k]^n → [k]^m` in `FHilb₂` (`main.tex:275`). -/
noncomputable def xSpider (k n m : ℕ) (a : Fin k → ℝ) :
    Matrix (BitString (m * k)) (BitString (n * k)) ℂ :=
  Matrix.of fun y x ↦
    ∏ j : Fin k, xSpider1 n m (a j)
      (fun r ↦ blocksEquiv k m y r j) (fun l ↦ blocksEquiv k n x l j)

/-- Scalable yellow H-box `H_k(c) : [k]^n → [k]^m` in `FHilb₂` (`main.tex:277`). -/
noncomputable def hBox (k n m : ℕ) (c : Fin k → ℂ) :
    Matrix (BitString (m * k)) (BitString (n * k)) ℂ :=
  Matrix.of fun y x ↦
    ∏ j : Fin k, hBox1 n m (c j)
      (fun r ↦ blocksEquiv k m y r j) (fun l ↦ blocksEquiv k n x l j)

/-- `CPM₂` interpretation of a scalable green Z-spider (`main.tex:273`). -/
noncomputable def zSpiderCPM (k n m : ℕ) (a : Fin k → ℝ) : CPMMap (n * k) (m * k) :=
  CPMMap.ofMatrix (zSpider k n m a)

/-- `CPM₂` interpretation of a scalable red X-spider (`main.tex:275`). -/
noncomputable def xSpiderCPM (k n m : ℕ) (a : Fin k → ℝ) : CPMMap (n * k) (m * k) :=
  CPMMap.ofMatrix (xSpider k n m a)

/-- `CPM₂` interpretation of a scalable yellow H-box (`main.tex:277`). -/
noncomputable def hBoxCPM (k n m : ℕ) (c : Fin k → ℂ) : CPMMap (n * k) (m * k) :=
  CPMMap.ofMatrix (hBox k n m c)

theorem zSpider1_apply (n m : ℕ) (α : ℝ) (y : BitString m) (x : BitString n) :
    zSpider1 n m α y x =
      twoRpow (((n + m : ℝ) - 2) / 4) *
        ((if (∀ i, x i = false) ∧ (∀ j, y j = false) then (1 : ℂ) else 0) +
         (if (∀ i, x i = true) ∧ (∀ j, y j = true) then Complex.exp (α * Complex.I) else 0)) := by
  rfl

theorem xSpider1_apply (n m : ℕ) (α : ℝ) (y : BitString m) (x : BitString n) :
    xSpider1 n m α y x =
      twoRpow ((2 - (n + m : ℝ)) / 4) *
        ((1 + Complex.exp (α * Complex.I) *
          (∏ i : Fin n, if x i then (-1 : ℂ) else 1) *
          (∏ j : Fin m, if y j then (-1 : ℂ) else 1)) / 2) := by
  rfl

theorem hBox1_apply (n m : ℕ) (c : ℂ) (y : BitString m) (x : BitString n) :
    hBox1 n m c y x =
      twoRpow (-(n + m : ℝ) / 4) *
        (if (∀ i, x i = true) ∧ (∀ j, y j = true) then c else 1) := by
  rfl

theorem zSpider_apply (k n m : ℕ) (a : Fin k → ℝ)
    (y : BitString (m * k)) (x : BitString (n * k)) :
    zSpider k n m a y x =
      ∏ j : Fin k, zSpider1 n m (a j)
        (fun r ↦ blocksEquiv k m y r j) (fun l ↦ blocksEquiv k n x l j) := by
  rfl

theorem xSpider_apply (k n m : ℕ) (a : Fin k → ℝ)
    (y : BitString (m * k)) (x : BitString (n * k)) :
    xSpider k n m a y x =
      ∏ j : Fin k, xSpider1 n m (a j)
        (fun r ↦ blocksEquiv k m y r j) (fun l ↦ blocksEquiv k n x l j) := by
  rfl

theorem hBox_apply (k n m : ℕ) (c : Fin k → ℂ)
    (y : BitString (m * k)) (x : BitString (n * k)) :
    hBox k n m c y x =
      ∏ j : Fin k, hBox1 n m (c j)
        (fun r ↦ blocksEquiv k m y r j) (fun l ↦ blocksEquiv k n x l j) := by
  rfl

/-- Explicit global sum form of `zSpider` matching `main.tex:273`. -/
theorem zSpider_apply_eq_sum (k n m : ℕ) (a : Fin k → ℝ)
    (y : BitString (m * k)) (x : BitString (n * k)) :
    zSpider k n m a y x =
      twoRpow ((k : ℝ) * ((n + m : ℝ) - 2) / 4) *
        ∑ w : BitString k,
          (if (∀ l : Fin n, blocksEquiv k n x l = w) ∧ (∀ r : Fin m, blocksEquiv k m y r = w)
            then Complex.exp ((∑ j : Fin k, if w j then a j else 0) * Complex.I) else 0) := by
  have hpow : ∏ _j : Fin k, twoRpow (((n + m : ℝ) - 2) / 4) =
      twoRpow ((k : ℝ) * ((n + m : ℝ) - 2) / 4) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [twoRpow]
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  have hsum : ∏ j : Fin k,
        ((if (∀ l, blocksEquiv k n x l j = false) ∧ (∀ r, blocksEquiv k m y r j = false)
            then (1 : ℂ) else 0) +
         (if (∀ l, blocksEquiv k n x l j = true) ∧ (∀ r, blocksEquiv k m y r j = true)
            then Complex.exp (a j * Complex.I) else 0)) =
      ∑ w : BitString k,
        (if (∀ l : Fin n, blocksEquiv k n x l = w) ∧ (∀ r : Fin m, blocksEquiv k m y r = w)
          then Complex.exp ((∑ j : Fin k, if w j then a j else 0) * Complex.I) else 0) := by
    have hbit : ∀ j : Fin k,
        ((if (∀ l, blocksEquiv k n x l j = false) ∧ (∀ r, blocksEquiv k m y r j = false)
            then (1 : ℂ) else 0) +
         (if (∀ l, blocksEquiv k n x l j = true) ∧ (∀ r, blocksEquiv k m y r j = true)
            then Complex.exp (a j * Complex.I) else 0)) =
        ∑ b : Bool, if (∀ l, blocksEquiv k n x l j = b) ∧ (∀ r, blocksEquiv k m y r j = b)
          then Complex.exp (((if b then a j else 0) : ℝ) * Complex.I) else 0 := by
      intro j
      rw [Fintype.sum_bool, add_comm]
      simp
    simp_rw [hbit]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : (∀ l : Fin n, blocksEquiv k n x l = w) ∧ (∀ r : Fin m, blocksEquiv k m y r = w)
    · have hprod : ∏ j : Fin k,
          (if (∀ l, blocksEquiv k n x l j = w j) ∧ (∀ r, blocksEquiv k m y r j = w j)
            then Complex.exp (((if w j then a j else 0) : ℝ) * Complex.I) else 0) =
          ∏ j : Fin k, Complex.exp (((if w j then a j else 0) : ℝ) * Complex.I) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : (∀ l, blocksEquiv k n x l j = w j) ∧ (∀ r, blocksEquiv k m y r j = w j) :=
          ⟨fun l ↦ congrFun (hw.1 l) j, fun r ↦ congrFun (hw.2 r) j⟩
        simp [hj]
      rw [hprod, ← Complex.exp_sum, ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      congr 1
      rw [← Finset.sum_mul, Complex.ofReal_sum]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      have hex : ∃ j : Fin k,
          ¬((∀ l, blocksEquiv k n x l j = w j) ∧ (∀ r, blocksEquiv k m y r j = w j)) := by
        by_contra hall; push Not at hall
        exact hw ⟨fun l ↦ funext fun j ↦ (hall j).1 l, fun r ↦ funext fun j ↦ (hall j).2 r⟩
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  rw [zSpider_apply]
  simp only [zSpider1_apply, Finset.prod_mul_distrib, hpow, hsum]

/-- Explicit `exp(i(a_j + π ∑ x_{i,j}))` form of `xSpider1` (`main.tex:275`, with the explicit
factor `π` on the bit sum). -/
theorem xSpider1_eq_exp_pi (n m : ℕ) (α : ℝ) (y : BitString m) (x : BitString n) :
    xSpider1 n m α y x =
      twoRpow ((2 - (n + m : ℝ)) / 4) *
        ((1 + Complex.exp ((α + (((Finset.univ.filter fun i ↦ x i = true).card +
          (Finset.univ.filter fun j ↦ y j = true).card : ℕ) : ℝ) * Real.pi) * Complex.I)) / 2) := by
  have hprod : ∀ {p : ℕ} (v : BitString p),
      (∏ i : Fin p, if v i then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ (Finset.univ.filter fun i ↦ v i = true).card := by
    intro p v
    have : (∏ i : Fin p, if v i then (-1 : ℂ) else 1) =
        ∏ i ∈ Finset.univ.filter (fun i ↦ v i = true), (-1 : ℂ) := by
      rw [← Finset.prod_filter]
    rw [this, Finset.prod_const]
  rw [xSpider1_apply, hprod x, hprod y]
  congr 2
  have hexp :
      Complex.exp ((α + (((Finset.univ.filter fun i ↦ x i = true).card +
        (Finset.univ.filter fun j ↦ y j = true).card : ℕ) : ℝ) * Real.pi) * Complex.I) =
      Complex.exp (α * Complex.I) *
        (-1 : ℂ) ^ (Finset.univ.filter fun i ↦ x i = true).card *
        (-1 : ℂ) ^ (Finset.univ.filter fun j ↦ y j = true).card := by
    push_cast
    rw [add_mul, Complex.exp_add, add_mul, add_mul, Complex.exp_add, mul_assoc, mul_assoc,
      Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_pi_mul_I, mul_assoc]
  rw [hexp]

/-! ### Color change: `H^{⊗km} ∘ Z_k(a) ∘ H^{⊗kn} = X_k(a)` -/

/-- Single-wire color change: conjugating `zSpider1` by Hadamards yields `xSpider1`. -/
theorem hadamardPow_mul_zSpider1_mul_hadamardPow (n m : ℕ) (α : ℝ) :
    hadamardPow m * zSpider1 n m α * hadamardPow n = xSpider1 n m α := by
  ext y x
  simp only [Matrix.mul_apply, hadamardPow_apply, zSpider1_apply, xSpider1_apply]
  have hstep : ∑ v : BitString n,
      (∑ u : BitString m,
        (twoRpow (-(m : ℝ) / 2) * bitInnerSign y u) *
          (twoRpow (((n + m : ℝ) - 2) / 4) *
            ((if (∀ i, v i = false) ∧ (∀ j, u j = false) then (1 : ℂ) else 0) +
             (if (∀ i, v i = true) ∧ (∀ j, u j = true)
               then Complex.exp (α * Complex.I) else 0)))) *
        (twoRpow (-(n : ℝ) / 2) * bitInnerSign v x) =
      twoRpow (-(m : ℝ) / 2 + ((n + m : ℝ) - 2) / 4 + -(n : ℝ) / 2) *
        (1 + Complex.exp (α * Complex.I) *
          (∏ i : Fin n, if x i then (-1 : ℂ) else 1) *
          (∏ j : Fin m, if y j then (-1 : ℂ) else 1)) := by
    have hpull : ∀ v : BitString n,
        (∑ u : BitString m,
          (twoRpow (-(m : ℝ) / 2) * bitInnerSign y u) *
            (twoRpow (((n + m : ℝ) - 2) / 4) *
              ((if (∀ i, v i = false) ∧ (∀ j, u j = false) then (1 : ℂ) else 0) +
               (if (∀ i, v i = true) ∧ (∀ j, u j = true)
                 then Complex.exp (α * Complex.I) else 0)))) *
          (twoRpow (-(n : ℝ) / 2) * bitInnerSign v x) =
        twoRpow (-(m : ℝ) / 2 + ((n + m : ℝ) - 2) / 4 + -(n : ℝ) / 2) *
          ((if ∀ i, v i = false then bitInnerSign y (fun _ ↦ false) * bitInnerSign v x else 0) +
           (if ∀ i, v i = true then
              Complex.exp (α * Complex.I) * bitInnerSign y (fun _ ↦ true) * bitInnerSign v x
            else 0)) := by
      intro v
      have hsc : twoRpow (-(m : ℝ) / 2) * twoRpow (((n + m : ℝ) - 2) / 4) *
          twoRpow (-(n : ℝ) / 2) =
          twoRpow (-(m : ℝ) / 2 + ((n + m : ℝ) - 2) / 4 + -(n : ℝ) / 2) := by
        rw [twoRpow_add, twoRpow_add]
      have hu1 : ∑ u : BitString m,
          bitInnerSign y u * (if (∀ i, v i = false) ∧ (∀ j, u j = false) then (1 : ℂ) else 0) =
          if ∀ i, v i = false then bitInnerSign y (fun _ ↦ false) else 0 := by
        rw [Finset.sum_eq_single (fun _ ↦ false)]
        · by_cases hv : ∀ i, v i = false <;> simp [hv]
        · intro u _ hu
          have hne : ¬∀ j, u j = false := fun h ↦ hu (funext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hu2 : ∑ u : BitString m,
          bitInnerSign y u *
            (if (∀ i, v i = true) ∧ (∀ j, u j = true) then Complex.exp (α * Complex.I) else 0) =
          if ∀ i, v i = true then Complex.exp (α * Complex.I) * bitInnerSign y (fun _ ↦ true)
          else 0 := by
        rw [Finset.sum_eq_single (fun _ ↦ true)]
        · by_cases hv : ∀ i, v i = true <;> simp [hv, mul_comm]
        · intro u _ hu
          have hne : ¬∀ j, u j = true := fun h ↦ hu (funext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hre : ∑ u : BitString m,
          (twoRpow (-(m : ℝ) / 2) * bitInnerSign y u) *
            (twoRpow (((n + m : ℝ) - 2) / 4) *
              ((if (∀ i, v i = false) ∧ (∀ j, u j = false) then (1 : ℂ) else 0) +
               (if (∀ i, v i = true) ∧ (∀ j, u j = true)
                 then Complex.exp (α * Complex.I) else 0))) =
          twoRpow (-(m : ℝ) / 2) * twoRpow (((n + m : ℝ) - 2) / 4) *
            ((∑ u : BitString m, bitInnerSign y u *
              (if (∀ i, v i = false) ∧ (∀ j, u j = false) then (1 : ℂ) else 0)) +
             (∑ u : BitString m, bitInnerSign y u *
              (if (∀ i, v i = true) ∧ (∀ j, u j = true)
                then Complex.exp (α * Complex.I) else 0))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hre, hu1, hu2, ← hsc]
      split_ifs <;> ring
    simp_rw [hpull]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    have hv1 : ∑ v : BitString n,
        (if ∀ i, v i = false then bitInnerSign y (fun _ ↦ false) * bitInnerSign v x else 0) =
        1 := by
      rw [Finset.sum_eq_single (fun _ ↦ false)]
      · simp [bitInnerSign_zero_left, bitInnerSign_zero_right]
      · intro v _ hv
        have hne : ¬∀ i, v i = false := fun h ↦ hv (funext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hv2 : ∑ v : BitString n,
        (if ∀ i, v i = true then
          Complex.exp (α * Complex.I) * bitInnerSign y (fun _ ↦ true) * bitInnerSign v x
        else 0) =
        Complex.exp (α * Complex.I) *
          (∏ i : Fin n, if x i then (-1 : ℂ) else 1) *
          (∏ j : Fin m, if y j then (-1 : ℂ) else 1) := by
      rw [Finset.sum_eq_single (fun _ ↦ true)]
      · simp [bitInnerSign]; ring
      · intro v _ hv
        have hne : ¬∀ i, v i = true := fun h ↦ hv (funext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hv1, hv2]
  rw [hstep]
  have h2 : twoRpow (-(m : ℝ) / 2 + ((n + m : ℝ) - 2) / 4 + -(n : ℝ) / 2) =
      twoRpow ((2 - (n + m : ℝ)) / 4) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), twoRpow_mul_two]
    congr 1; ring
  rw [h2]; ring

/-- Scalable color change: `H^{⊗(mk)} * Z_k(a) * H^{⊗(nk)} = X_k(a)`. -/
theorem hadamardPow_mul_zSpider_mul_hadamardPow (k n m : ℕ) (a : Fin k → ℝ) :
    hadamardPow (m * k) * zSpider k n m a * hadamardPow (n * k) = xSpider k n m a := by
  ext y x
  simp only [Matrix.mul_apply, hadamardPow_apply, zSpider_apply, xSpider_apply]
  have hbitSign : ∀ {p : ℕ} (a b : BitString (p * k)),
      bitInnerSign a b =
        ∏ j : Fin k, bitInnerSign (fun i : Fin p ↦ blocksEquiv k p a i j)
          (fun i : Fin p ↦ blocksEquiv k p b i j) := by
    intro p a b
    simp only [bitInnerSign]
    rw [Finset.prod_comm, ← Fintype.prod_prod_type']
    have hk_of : ∀ idx : Fin (p * k), 0 < k := fun idx ↦
      Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt)
    let e : Fin (p * k) ≃ Fin p × Fin k :=
      { toFun := fun idx ↦
          (⟨idx.val / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm p k))⟩,
           ⟨idx.val % k, Nat.mod_lt idx.val (hk_of idx)⟩)
        invFun := fun q ↦ ⟨q.1.val * k + q.2.val, by
          calc q.1.val * k + q.2.val < q.1.val * k + k := Nat.add_lt_add_left q.2.isLt _
            _ = (q.1.val + 1) * k := by ring
            _ ≤ p * k := Nat.mul_le_mul_right k q.1.isLt⟩
        left_inv := fun idx ↦ by
          ext; dsimp only
          linarith [Nat.div_add_mod idx.val k, Nat.mul_comm k (idx.val / k)]
        right_inv := fun ⟨i, j⟩ ↦ by
          have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
          ext
          · dsimp only
            rw [Nat.mul_comm i.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
          · dsimp only
            rw [Nat.mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] }
    exact Fintype.prod_equiv e _ _ fun idx ↦ by
      have hk := hk_of idx
      simp only [blocksEquiv, Equiv.coe_fn_mk, e]
      have heq : (⟨idx.val / k * k + idx.val % k, by
          have h1 := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm p k))
          have h2 := Nat.mod_lt idx.val hk
          calc idx.val / k * k + idx.val % k < idx.val / k * k + k := Nat.add_lt_add_left h2 _
            _ = (idx.val / k + 1) * k := by ring
            _ ≤ p * k := Nat.mul_le_mul_right k h1⟩ : Fin (p * k)) = idx := by
        ext; dsimp only
        linarith [Nat.div_add_mod idx.val k, Nat.mul_comm k (idx.val / k)]
      simp only [heq]
  have hpowM : twoRpow (-((m * k : ℕ) : ℝ) / 2) = ∏ _j : Fin k, twoRpow (-(m : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [twoRpow]
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 2; push_cast; ring
  have hpowN : twoRpow (-((n * k : ℕ) : ℝ) / 2) = ∏ _j : Fin k, twoRpow (-(n : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [twoRpow]
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 2; push_cast; ring
  have hrhs : ∀ j : Fin k,
      xSpider1 n m (a j) (fun r ↦ blocksEquiv k m y r j) (fun l ↦ blocksEquiv k n x l j) =
      ∑ v : BitString n,
        (∑ u : BitString m,
          (twoRpow (-(m : ℝ) / 2) * bitInnerSign (fun r ↦ blocksEquiv k m y r j) u) *
            zSpider1 n m (a j) u v) *
          (twoRpow (-(n : ℝ) / 2) * bitInnerSign v (fun l ↦ blocksEquiv k n x l j)) := by
    intro j
    have h1 := congrFun (congrFun (hadamardPow_mul_zSpider1_mul_hadamardPow n m (a j))
      (fun r ↦ blocksEquiv k m y r j)) (fun l ↦ blocksEquiv k n x l j)
    simpa [Matrix.mul_apply, hadamardPow_apply] using h1.symm
  simp_rw [hrhs]
  rw [Fintype.prod_sum]
  let eN : BitString (n * k) ≃ (Fin k → BitString n) :=
    (blocksEquiv k n).trans (Equiv.piComm fun _ _ ↦ Bool)
  let eM : BitString (m * k) ≃ (Fin k → BitString m) :=
    (blocksEquiv k m).trans (Equiv.piComm fun _ _ ↦ Bool)
  refine Fintype.sum_equiv eN _ _ fun v ↦ ?_
  rw [Finset.prod_mul_distrib, Fintype.prod_sum]
  congr 1
  · refine Fintype.sum_equiv eM _ _ fun u ↦ ?_
    rw [hpowM, hbitSign y u, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rfl
  · rw [hpowN, hbitSign v x, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rfl

/-! ### Divider/Gatherer splitting (`dig`, `dir`, `dih`, `main.tex:225`) -/

/-- Splitting a `(k₁ + k₂)`-wide green Z-spider via dividers/gatherers (`dig`, `main.tex:225`). -/
theorem zSpider_split (k₁ k₂ n m : ℕ) (a : Fin (k₁ + k₂) → ℝ)
    (y : BitString (m * (k₁ + k₂))) (x : BitString (n * (k₁ + k₂))) :
    zSpider (k₁ + k₂) n m a y x =
      zSpider k₁ n m (fun j ↦ a (Fin.castAdd k₂ j))
          ((blocksEquiv k₁ m).symm fun r j ↦ blocksEquiv (k₁ + k₂) m y r (Fin.castAdd k₂ j))
          ((blocksEquiv k₁ n).symm fun l j ↦ blocksEquiv (k₁ + k₂) n x l (Fin.castAdd k₂ j)) *
      zSpider k₂ n m (fun j ↦ a (Fin.natAdd k₁ j))
          ((blocksEquiv k₂ m).symm fun r j ↦ blocksEquiv (k₁ + k₂) m y r (Fin.natAdd k₁ j))
          ((blocksEquiv k₂ n).symm fun l j ↦ blocksEquiv (k₁ + k₂) n x l (Fin.natAdd k₁ j)) := by
  simp only [zSpider_apply, blocksEquiv_symm_mul_add, Fin.prod_univ_add]

/-- Splitting a `(k₁ + k₂)`-wide red X-spider via dividers/gatherers (`dir`, `main.tex:225`). -/
theorem xSpider_split (k₁ k₂ n m : ℕ) (a : Fin (k₁ + k₂) → ℝ)
    (y : BitString (m * (k₁ + k₂))) (x : BitString (n * (k₁ + k₂))) :
    xSpider (k₁ + k₂) n m a y x =
      xSpider k₁ n m (fun j ↦ a (Fin.castAdd k₂ j))
          ((blocksEquiv k₁ m).symm fun r j ↦ blocksEquiv (k₁ + k₂) m y r (Fin.castAdd k₂ j))
          ((blocksEquiv k₁ n).symm fun l j ↦ blocksEquiv (k₁ + k₂) n x l (Fin.castAdd k₂ j)) *
      xSpider k₂ n m (fun j ↦ a (Fin.natAdd k₁ j))
          ((blocksEquiv k₂ m).symm fun r j ↦ blocksEquiv (k₁ + k₂) m y r (Fin.natAdd k₁ j))
          ((blocksEquiv k₂ n).symm fun l j ↦ blocksEquiv (k₁ + k₂) n x l (Fin.natAdd k₁ j)) := by
  simp only [xSpider_apply, blocksEquiv_symm_mul_add, Fin.prod_univ_add]

/-- Splitting a `(k₁ + k₂)`-wide yellow H-box via dividers/gatherers (`dih`, `main.tex:225`). -/
theorem hBox_split (k₁ k₂ n m : ℕ) (c : Fin (k₁ + k₂) → ℂ)
    (y : BitString (m * (k₁ + k₂))) (x : BitString (n * (k₁ + k₂))) :
    hBox (k₁ + k₂) n m c y x =
      hBox k₁ n m (fun j ↦ c (Fin.castAdd k₂ j))
          ((blocksEquiv k₁ m).symm fun r j ↦ blocksEquiv (k₁ + k₂) m y r (Fin.castAdd k₂ j))
          ((blocksEquiv k₁ n).symm fun l j ↦ blocksEquiv (k₁ + k₂) n x l (Fin.castAdd k₂ j)) *
      hBox k₂ n m (fun j ↦ c (Fin.natAdd k₁ j))
          ((blocksEquiv k₂ m).symm fun r j ↦ blocksEquiv (k₁ + k₂) m y r (Fin.natAdd k₁ j))
          ((blocksEquiv k₂ n).symm fun l j ↦ blocksEquiv (k₁ + k₂) n x l (Fin.natAdd k₁ j)) := by
  simp only [hBox_apply, blocksEquiv_symm_mul_add, Fin.prod_univ_add]

/-! ### Flexsymmetry (`fl`, `main.tex:231`) and Leg-bending (`dg`, `dr`, `dh`, `main.tex:237`) -/

/-- Permute `n` wire blocks of width `k` by `σ : Equiv.Perm (Fin n)`. -/
def permBlocks (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    BitString (n * k) ≃ BitString (n * k) :=
  (blocksEquiv k n).trans ((Equiv.arrowCongr σ (Equiv.refl _)).trans (blocksEquiv k n).symm)

theorem blocksEquiv_permBlocks (k n : ℕ) (σ : Equiv.Perm (Fin n)) (x : BitString (n * k))
    (i : Fin n) :
    blocksEquiv k n (permBlocks k n σ x) i = blocksEquiv k n x (σ.symm i) := by
  simp [permBlocks]

/-- Flexsymmetry of green Z-spiders under arbitrary input/output leg permutations
(`fl`, `main.tex:231`). -/
theorem zSpider_flexsymmetric (k n m : ℕ) (a : Fin k → ℝ)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (y : BitString (m * k)) (x : BitString (n * k)) :
    zSpider k n m a (permBlocks k m τ y) (permBlocks k n σ x) = zSpider k n m a y x := by
  simp only [zSpider_apply, zSpider1_apply, blocksEquiv_permBlocks]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hσ : ∀ b : Bool, (∀ i : Fin n, blocksEquiv k n x (σ.symm i) j = b) ↔
      (∀ i : Fin n, blocksEquiv k n x i j = b) := fun b ↦
    ⟨fun h i ↦ by simpa using h (σ i), fun h i ↦ h (σ.symm i)⟩
  have hτ : ∀ b : Bool, (∀ r : Fin m, blocksEquiv k m y (τ.symm r) j = b) ↔
      (∀ r : Fin m, blocksEquiv k m y r j = b) := fun b ↦
    ⟨fun h r ↦ by simpa using h (τ r), fun h r ↦ h (τ.symm r)⟩
  simp only [hσ, hτ]

/-- Flexsymmetry of red X-spiders (`fl`, `main.tex:231`). -/
theorem xSpider_flexsymmetric (k n m : ℕ) (a : Fin k → ℝ)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (y : BitString (m * k)) (x : BitString (n * k)) :
    xSpider k n m a (permBlocks k m τ y) (permBlocks k n σ x) = xSpider k n m a y x := by
  simp only [xSpider_apply, xSpider1_apply, blocksEquiv_permBlocks]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hσ : (∏ i : Fin n, if blocksEquiv k n x (σ.symm i) j then (-1 : ℂ) else 1) =
      ∏ i : Fin n, if blocksEquiv k n x i j then (-1 : ℂ) else 1 :=
    Fintype.prod_equiv σ.symm _ _ fun _ ↦ rfl
  have hτ : (∏ r : Fin m, if blocksEquiv k m y (τ.symm r) j then (-1 : ℂ) else 1) =
      ∏ r : Fin m, if blocksEquiv k m y r j then (-1 : ℂ) else 1 :=
    Fintype.prod_equiv τ.symm _ _ fun _ ↦ rfl
  rw [hσ, hτ]

/-- Flexsymmetry of yellow H-boxes (`fl`, `main.tex:231`). -/
theorem hBox_flexsymmetric (k n m : ℕ) (c : Fin k → ℂ)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (y : BitString (m * k)) (x : BitString (n * k)) :
    hBox k n m c (permBlocks k m τ y) (permBlocks k n σ x) = hBox k n m c y x := by
  simp only [hBox_apply, hBox1_apply, blocksEquiv_permBlocks]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hσ : (∀ i : Fin n, blocksEquiv k n x (σ.symm i) j = true) ↔
      (∀ i : Fin n, blocksEquiv k n x i j = true) :=
    ⟨fun h i ↦ by simpa using h (σ i), fun h i ↦ h (σ.symm i)⟩
  have hτ : (∀ r : Fin m, blocksEquiv k m y (τ.symm r) j = true) ↔
      (∀ r : Fin m, blocksEquiv k m y r j = true) :=
    ⟨fun h r ↦ by simpa using h (τ r), fun h r ↦ h (τ.symm r)⟩
  simp only [hσ, hτ]

private theorem blocksEquiv_joinBits_snoc {k p : ℕ} (z : BitString (p * k)) (w : BitString k)
    (r : Fin (p + 1)) :
    blocksEquiv k (p + 1) (castBits (by ring) (joinBits z w)) r =
      @Fin.snoc p (fun _ ↦ BitString k) (blocksEquiv k p z) w r := by
  funext j
  simp only [blocksEquiv, Equiv.coe_fn_mk, castBits_apply, Fin.snoc]
  by_cases hr : r.val < p
  · have hlt : r.val * k + j.val < p * k := by
      calc r.val * k + j.val < r.val * k + k := Nat.add_lt_add_left j.isLt _
        _ = (r.val + 1) * k := by ring
        _ ≤ p * k := Nat.mul_le_mul_right k hr
    have hidx : Fin.cast (by ring : p * k + k = (p + 1) * k).symm
        ⟨r.val * k + j.val, by
          calc r.val * k + j.val < r.val * k + k := Nat.add_lt_add_left j.isLt _
            _ = (r.val + 1) * k := by ring
            _ ≤ (p + 1) * k := Nat.mul_le_mul_right k r.isLt⟩ =
        Fin.castAdd k ⟨r.val * k + j.val, hlt⟩ := by ext; rfl
    rw [hidx, joinBits_castAdd]; simp [hr]
  · have hrp : r.val = p := by omega
    have hidx : Fin.cast (by ring : p * k + k = (p + 1) * k).symm
        ⟨r.val * k + j.val, by
          calc r.val * k + j.val < r.val * k + k := Nat.add_lt_add_left j.isLt _
            _ = (r.val + 1) * k := by ring
            _ ≤ (p + 1) * k := Nat.mul_le_mul_right k r.isLt⟩ =
        Fin.natAdd (p * k) j := by ext; simp [hrp]
    rw [hidx, joinBits_natAdd]; simp [hr]

/-- Leg-bending (`dg`, `main.tex:237`): moving an output leg of `zSpider` to an input leg
via `fhilbCap` preserves the spider entrywise. -/
theorem zSpider_bend_leg (k n m : ℕ) (a : Fin k → ℝ)
    (y : BitString (m * k)) (x : BitString (n * k)) (w : BitString k) :
    zSpider k n (m + 1) a (castBits (by ring) (joinBits y w)) x =
      zSpider k (n + 1) m a y (castBits (by ring) (joinBits x w)) := by
  simp only [zSpider_apply, zSpider1_apply, blocksEquiv_joinBits_snoc]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hexp : (((n + (m + 1 : ℕ) : ℝ) - 2) / 4) = ((((n + 1 : ℕ) + m : ℝ) - 2) / 4) := by
    push_cast; ring
  have hiff : ∀ b : Bool,
      ((∀ l : Fin n, blocksEquiv k n x l j = b) ∧
        (∀ r : Fin (m + 1), @Fin.snoc m (fun _ ↦ BitString k) (blocksEquiv k m y) w r j = b)) ↔
      ((∀ l : Fin (n + 1), @Fin.snoc n (fun _ ↦ BitString k) (blocksEquiv k n x) w l j = b) ∧
        (∀ r : Fin m, blocksEquiv k m y r j = b)) := by
    intro b
    simp only [Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
    tauto
  simp only [hexp, hiff false, hiff true]

/-- Leg-bending (`dr`, `main.tex:237`) for red X-spiders. -/
theorem xSpider_bend_leg (k n m : ℕ) (a : Fin k → ℝ)
    (y : BitString (m * k)) (x : BitString (n * k)) (w : BitString k) :
    xSpider k n (m + 1) a (castBits (by ring) (joinBits y w)) x =
      xSpider k (n + 1) m a y (castBits (by ring) (joinBits x w)) := by
  simp only [xSpider_apply, xSpider1_apply, blocksEquiv_joinBits_snoc]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hexp : ((2 - (n + (m + 1 : ℕ) : ℝ)) / 4) = ((2 - ((n + 1 : ℕ) + m : ℝ)) / 4) := by
    push_cast; ring
  rw [hexp, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- Leg-bending (`dh`, `main.tex:237`) for yellow H-boxes. -/
theorem hBox_bend_leg (k n m : ℕ) (c : Fin k → ℂ)
    (y : BitString (m * k)) (x : BitString (n * k)) (w : BitString k) :
    hBox k n (m + 1) c (castBits (by ring) (joinBits y w)) x =
      hBox k (n + 1) m c y (castBits (by ring) (joinBits x w)) := by
  simp only [hBox_apply, hBox1_apply, blocksEquiv_joinBits_snoc]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hexp : (-(n + (m + 1 : ℕ) : ℝ) / 4) = (-((n + 1 : ℕ) + m : ℝ) / 4) := by
    push_cast; ring
  have hiff : ((∀ l : Fin n, blocksEquiv k n x l j = true) ∧
        (∀ r : Fin (m + 1),
          @Fin.snoc m (fun _ ↦ BitString k) (blocksEquiv k m y) w r j = true)) ↔
      ((∀ l : Fin (n + 1),
          @Fin.snoc n (fun _ ↦ BitString k) (blocksEquiv k n x) w l j = true) ∧
        (∀ r : Fin m, blocksEquiv k m y r j = true)) := by
    simp only [Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
    tauto
  simp only [hexp, hiff]

/-! ### Fusion rules (`gar`, `rar`, `hha`, `main.tex:243-246`) -/

/-- Single-wire Z-spider fusion (`gar`): connecting one leg gives scalar-exact fusion. -/
theorem zSpider1_fusion (n m : ℕ) (α β : ℝ) :
    zSpider1 1 m β * zSpider1 n 1 α = zSpider1 n m (α + β) := by
  ext y x
  simp only [Matrix.mul_apply, zSpider1_apply, Nat.cast_one]
  have hsum : ∑ u : BitString 1,
      (twoRpow (((1 + m : ℝ) - 2) / 4) *
        ((if (∀ i, u i = false) ∧ (∀ j, y j = false) then (1 : ℂ) else 0) +
         (if (∀ i, u i = true) ∧ (∀ j, y j = true) then Complex.exp (β * Complex.I) else 0))) *
      (twoRpow (((n + 1 : ℝ) - 2) / 4) *
        ((if (∀ i, x i = false) ∧ (∀ j, u j = false) then (1 : ℂ) else 0) +
         (if (∀ i, x i = true) ∧ (∀ j, u j = true) then Complex.exp (α * Complex.I) else 0))) =
      twoRpow (((1 + m : ℝ) - 2) / 4 + ((n + 1 : ℝ) - 2) / 4) *
        ((if (∀ i, x i = false) ∧ (∀ j, y j = false) then (1 : ℂ) else 0) +
         (if (∀ i, x i = true) ∧ (∀ j, y j = true)
           then Complex.exp (α * Complex.I) * Complex.exp (β * Complex.I) else 0)) := by
    let e1 : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [← e1.symm.sum_comp, Fintype.sum_bool]
    have hf : ∀ b : Bool, (∀ i : Fin 1, (e1.symm b) i = false) ↔ b = false := by
      intro b; cases b <;> simp [e1]
    have ht : ∀ b : Bool, (∀ i : Fin 1, (e1.symm b) i = true) ↔ b = true := by
      intro b; cases b <;> simp [e1]
    simp only [hf, ht, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, and_false,
      and_true, ↓reduceIte, ← twoRpow_add]
    split_ifs <;> first | (exfalso; tauto) | ring
  rw [hsum]
  have hexp : (((1 + m : ℝ) - 2) / 4 + ((n + 1 : ℝ) - 2) / 4) = ((n + m : ℝ) - 2) / 4 := by ring
  rw [hexp, ← Complex.exp_add, ← add_mul, Complex.ofReal_add]

/-- Scalable Z-spider fusion (`gar`, `main.tex:243`):
`Z_k(b)_{1→m} * Z_k(a)_{n→1} = Z_k(a + b)_{n→m}` with exact scalar `1`. -/
theorem zSpider_fusion (k n m : ℕ) (a b : Fin k → ℝ) :
    zSpider k 1 m b * zSpider k n 1 a = zSpider k n m (a + b) := by
  ext y x
  simp only [Matrix.mul_apply, zSpider_apply, Pi.add_apply]
  have h1 : ∀ j : Fin k,
      zSpider1 n m (a j + b j) (fun r ↦ blocksEquiv k m y r j) (fun l ↦ blocksEquiv k n x l j) =
        ∑ u : BitString 1,
          zSpider1 1 m (b j) (fun r ↦ blocksEquiv k m y r j) u *
          zSpider1 n 1 (a j) u (fun l ↦ blocksEquiv k n x l j) := by
    intro j
    exact (congrFun (congrFun (zSpider1_fusion n m (a j) (b j)) _) _).symm
  simp_rw [h1]
  rw [Fintype.prod_sum]
  let e1 : BitString (1 * k) ≃ (Fin k → BitString 1) :=
    (blocksEquiv k 1).trans (Equiv.piComm fun _ _ ↦ Bool)
  refine Fintype.sum_equiv e1 _ _ fun u ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rfl

/-- Scalable X-spider fusion (`rar`, `main.tex:243`):
`X_k(b)_{1→m} * X_k(a)_{n→1} = X_k(a + b)_{n→m}` with exact scalar `1`. -/
theorem xSpider_fusion (k n m : ℕ) (a b : Fin k → ℝ) :
    xSpider k 1 m b * xSpider k n 1 a = xSpider k n m (a + b) := by
  rw [← hadamardPow_mul_zSpider_mul_hadamardPow, ← hadamardPow_mul_zSpider_mul_hadamardPow,
    ← hadamardPow_mul_zSpider_mul_hadamardPow]
  calc hadamardPow (m * k) * zSpider k 1 m b * hadamardPow (1 * k) *
        (hadamardPow (1 * k) * zSpider k n 1 a * hadamardPow (n * k))
      = hadamardPow (m * k) * zSpider k 1 m b *
          (hadamardPow (1 * k) * hadamardPow (1 * k)) * zSpider k n 1 a *
          hadamardPow (n * k) := by simp only [Matrix.mul_assoc]
    _ = hadamardPow (m * k) * (zSpider k 1 m b * zSpider k n 1 a) * hadamardPow (n * k) := by
        simp only [hadamardPow_mul_self, Matrix.mul_one, Matrix.mul_assoc]
    _ = hadamardPow (m * k) * zSpider k n m (a + b) * hadamardPow (n * k) := by
        rw [zSpider_fusion]

/-- Single-wire yellow H-box fusion (`hha`, `main.tex:243, 246`):
`H_1(c)_{1→m} * H * H_1(-1)_{n→1} = H_1(c)_{n→m}` with exact scalar `1`. -/
theorem hBox1_fusion (n m : ℕ) (c : ℂ) :
    hBox1 1 m c * hadamardPow 1 * hBox1 n 1 (-1) = hBox1 n m c := by
  ext y x
  simp only [Matrix.mul_apply, hBox1_apply, hadamardPow_apply, bitInnerSign, Fin.prod_univ_one,
    Nat.cast_one]
  let e1 : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have hinner : ∀ v : BitString 1,
      ∑ u : BitString 1,
        (twoRpow (-(1 + m : ℝ) / 4) *
          (if (∀ i, u i = true) ∧ (∀ j, y j = true) then c else 1)) *
        (twoRpow (-(1 : ℝ) / 2) * (if u 0 && v 0 then (-1 : ℂ) else 1)) =
      twoRpow (-(1 + m : ℝ) / 4 + -(1 : ℝ) / 2) *
        (1 + (if ∀ j, y j = true then c else 1) * (if v 0 then (-1 : ℂ) else 1)) := by
    intro v
    rw [← e1.symm.sum_comp, Fintype.sum_bool, add_comm]
    have h1 : ¬((∀ i : Fin 1, e1.symm false i = true) ∧ ∀ j, y j = true) :=
      fun h ↦ Bool.false_ne_true (h.1 0)
    have h2 : ((∀ i : Fin 1, e1.symm true i = true) ∧ ∀ j, y j = true) ↔ ∀ j, y j = true :=
      ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ rfl, h⟩⟩
    have h3 : (e1.symm false 0 && v 0) = false := rfl
    have h4 : (e1.symm true 0 && v 0) = v 0 := Bool.true_and _
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [← twoRpow_add]
    ring
  simp_rw [hinner]
  rw [← e1.symm.sum_comp, Fintype.sum_bool]
  have h1 : ¬((∀ i : Fin n, x i = true) ∧ ∀ j : Fin 1, e1.symm false j = true) :=
    fun h ↦ Bool.false_ne_true (h.2 0)
  have h2 : ((∀ i : Fin n, x i = true) ∧ ∀ j : Fin 1, e1.symm true j = true) ↔
      ∀ i : Fin n, x i = true :=
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ rfl⟩⟩
  have h3 : e1.symm false 0 = false := rfl
  have h4 : e1.symm true 0 = true := rfl
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
  have hsc : twoRpow (-(1 + m : ℝ) / 4 + -(1 : ℝ) / 2) * twoRpow (-(n + 1 : ℝ) / 4) * 2 =
      twoRpow (-(n + m : ℝ) / 4) := by
    rw [twoRpow_add, twoRpow_mul_two]
    congr 1; ring
  rw [← hsc]
  split_ifs <;> first | (exfalso; tauto) | ring

/-- Scalable yellow H-box fusion (`hha`, `main.tex:243, 246`):
`H_k(c)_{1→m} * H^{⊗k} * H_k(-1)_{n→1} = H_k(c)_{n→m}` with exact scalar `1`. -/
theorem hBox_fusion (k n m : ℕ) (c : Fin k → ℂ) :
    hBox k 1 m c * hadamardPow (1 * k) * hBox k n 1 (fun _ ↦ -1) = hBox k n m c := by
  ext y x
  simp only [Matrix.mul_apply, hBox_apply, hadamardPow_apply]
  have h1 : ∀ j : Fin k,
      hBox1 n m (c j) (fun r ↦ blocksEquiv k m y r j) (fun l ↦ blocksEquiv k n x l j) =
        ∑ v : BitString 1,
          (∑ u : BitString 1,
            hBox1 1 m (c j) (fun r ↦ blocksEquiv k m y r j) u *
              (twoRpow (-(1 : ℝ) / 2) * bitInnerSign u v)) *
            hBox1 n 1 (-1) v (fun l ↦ blocksEquiv k n x l j) := by
    intro j
    have h := congrFun (congrFun (hBox1_fusion n m (c j))
      (fun r ↦ blocksEquiv k m y r j)) (fun l ↦ blocksEquiv k n x l j)
    simpa [Matrix.mul_apply, hadamardPow_apply] using h.symm
  simp_rw [h1]
  rw [Fintype.prod_sum]
  let e1 : BitString (1 * k) ≃ (Fin k → BitString 1) :=
    (blocksEquiv k 1).trans (Equiv.piComm fun _ _ ↦ Bool)
  have hpow1 : twoRpow (-((1 * k : ℕ) : ℝ) / 2) = ∏ _j : Fin k, twoRpow (-(1 : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [twoRpow]
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 2; push_cast; ring
  have hsign1 : ∀ u v : BitString (1 * k),
      bitInnerSign u v = ∏ j : Fin k, bitInnerSign (e1 u j) (e1 v j) := by
    intro u v
    simp only [bitInnerSign, Fin.prod_univ_one]
    let eK : Fin (1 * k) ≃ Fin k := finCongr (Nat.one_mul k)
    refine Fintype.prod_equiv eK _ _ fun idx ↦ ?_
    have hidx : ∀ w : BitString (1 * k), e1 w (eK idx) 0 = w idx := fun w ↦ by
      change w ⟨(0 : Fin 1).val * k + (eK idx).val, _⟩ = w idx
      exact congrArg w (by ext; simp [eK])
    rw [hidx u, hidx v]
  refine Fintype.sum_equiv e1 _ _ fun v ↦ ?_
  rw [Finset.prod_mul_distrib, Fintype.prod_sum]
  congr 1
  refine Fintype.sum_equiv e1 _ _ fun u ↦ ?_
  rw [hpow1, hsign1 u v, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rfl

end Papers.arxiv_2104_01043
