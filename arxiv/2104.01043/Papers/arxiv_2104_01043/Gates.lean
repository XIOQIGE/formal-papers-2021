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
public import Papers.arxiv_2104_01043.Arachnids
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalable ZX/ZH Bialgebra Laws, Quantum States, and Gates (§1.3–§1.4)

This module continues `Papers.arxiv_2104_01043.Arachnids` with the convenience `[k]`-wire
arachnids, the three bialgebra laws (`rgb`, `hgb`, `hgr`, `main.tex:251`), the single-qubit
states (`|0⟩`, `|1⟩`, `|+⟩`, `|-⟩`, `main.tex:286-305`), and exact matrix identifications of
the diagrammatic quantum gates (`NOT`, `Z`, `CNOT`, `CZ`, `Toffoli`, `main.tex:327-359`)
against `Cslib.Quantum`.

## Main definitions

- `Papers.arxiv_2104_01043.zState`, `zEffect`, `zPhase`, `zCopy`, `zMerge`, `xBasisState`,
  `xPhase`, `xXor`, `xSplit`, `hBox21`, `hBox12`: cast-free `[k]`-wire arachnids.
- `Papers.arxiv_2104_01043.ketZeroMat`, `ketOneMat`, `ketPlusMat`, `ketMinusMat`, `czMatrix`:
  diagrammatic qubit states and `CZ` gate (`main.tex:286-343`).

## Main results

- `Papers.arxiv_2104_01043.bialgebra_rgb`, `hBox_zMerge_absorb`, `bialgebra_hgr`: scalar-exact
  scalable bialgebra laws (`main.tex:251`).
- `Papers.arxiv_2104_01043.ketZero_density_apply`, `ketOne_density_apply`,
  `ketPlus_density_apply`, `ketMinus_density_apply`: exact `CPM₂` state density matrices.
- `Papers.arxiv_2104_01043.xPhase_pi_eq_gate_not`, `zPhase_pi_eq_pauliZ`,
  `diagram_cnot_eq_gate_cnot`, `diagram_cz_eq_czMatrix`, `diagram_toffoli_eq_gate_toffoli`.
-/

public section

namespace Papers.arxiv_2104_01043

open Matrix Finset Cslib Cslib.Quantum

/-! ### Convenience `[k]`-wire arachnids (free of `1 * k` casts) -/

/-- `0 → 1` green Z-spider `Z_k(a) : 0 → k` (`main.tex:273`). -/
noncomputable def zState (k : ℕ) (a : Fin k → ℝ) : Matrix (BitString k) (BitString 0) ℂ :=
  Matrix.of fun y _ ↦
    twoRpow (-(k : ℝ) / 4) * Complex.exp ((∑ j : Fin k, if y j then a j else 0) * Complex.I)

/-- `1 → 0` green Z-effect `Z_k(a) : k → 0` (`main.tex:273`). -/
noncomputable def zEffect (k : ℕ) (a : Fin k → ℝ) : Matrix (BitString 0) (BitString k) ℂ :=
  Matrix.of fun _ x ↦
    twoRpow (-(k : ℝ) / 4) * Complex.exp ((∑ j : Fin k, if x j then a j else 0) * Complex.I)

/-- `1 → 1` green Z-phase gate `Z_k(a) : k → k` (`main.tex:273`). -/
noncomputable def zPhase (k : ℕ) (a : Fin k → ℝ) : Matrix (BitString k) (BitString k) ℂ :=
  Matrix.diagonal fun x ↦ Complex.exp ((∑ j : Fin k, if x j then a j else 0) * Complex.I)

/-- `1 → 2` green Z-copy spider `Z_{1→2}(0) : k → k + k` (`main.tex:273`). -/
noncomputable def zCopy (k : ℕ) : Matrix (BitString (k + k)) (BitString k) ℂ :=
  Matrix.of fun y x ↦
    if (splitBits k k y).1 = x ∧ (splitBits k k y).2 = x then twoRpow ((k : ℝ) / 4) else 0

/-- `2 → 1` green Z-merge spider `Z_{2→1}(0) : k + k → k` (`main.tex:273`). -/
noncomputable def zMerge (k : ℕ) : Matrix (BitString k) (BitString (k + k)) ℂ :=
  Matrix.of fun y x ↦
    if (splitBits k k x).1 = y ∧ (splitBits k k x).2 = y then twoRpow ((k : ℝ) / 4) else 0

/-- `0 → 1` red X-basis state `X_k(π·v) = 2^{k/4} |v⟩` for `v : BitString k`. -/
noncomputable def xBasisState (k : ℕ) (v : BitString k) : Matrix (BitString k) (BitString 0) ℂ :=
  Matrix.of fun y _ ↦ if y = v then twoRpow ((k : ℝ) / 4) else 0

/-- `1 → 1` red X-phase gate `X_k(a) = H^{⊗k} Z_k(a) H^{⊗k} : k → k`. -/
noncomputable def xPhase (k : ℕ) (a : Fin k → ℝ) : Matrix (BitString k) (BitString k) ℂ :=
  hadamardPow k * zPhase k a * hadamardPow k

/-- `2 → 1` red X-XOR spider `X_{2→1}(0) : k + k → k` (`|x₁, x₂⟩ ↦ 2^{-k/4} |x₁ ⊕ x₂⟩`). -/
noncomputable def xXor (k : ℕ) : Matrix (BitString k) (BitString (k + k)) ℂ :=
  Matrix.of fun y x ↦
    if y = (fun j ↦ (splitBits k k x).1 j ^^ (splitBits k k x).2 j)
      then twoRpow (-(k : ℝ) / 4) else 0

/-- `1 → 2` red X-split spider `X_{1→2}(0) : k → k + k` (`|x⟩ ↦ 2^{-k/4} ∑_{y₁⊕y₂=x} |y₁, y₂⟩`). -/
noncomputable def xSplit (k : ℕ) : Matrix (BitString (k + k)) (BitString k) ℂ :=
  Matrix.of fun y x ↦
    if x = (fun j ↦ (splitBits k k y).1 j ^^ (splitBits k k y).2 j)
      then twoRpow (-(k : ℝ) / 4) else 0

/-- `2 → 1` yellow H-box `H_k(-1)_{2→1} : k + k → k`. -/
noncomputable def hBox21 (k : ℕ) : Matrix (BitString k) (BitString (k + k)) ℂ :=
  Matrix.of fun y x ↦
    twoRpow (-3 * (k : ℝ) / 4) *
      ∏ j : Fin k, if (splitBits k k x).1 j && (splitBits k k x).2 j && y j then (-1 : ℂ) else 1

/-- `1 → 2` yellow H-box `H_k(-1)_{1→2} : k → k + k`. -/
noncomputable def hBox12 (k : ℕ) : Matrix (BitString (k + k)) (BitString k) ℂ :=
  Matrix.of fun y x ↦
    twoRpow (-3 * (k : ℝ) / 4) *
      ∏ j : Fin k, if x j && (splitBits k k y).1 j && (splitBits k k y).2 j then (-1 : ℂ) else 1

/-- Entry formula for `zState`. -/
theorem zState_apply (k : ℕ) (a : Fin k → ℝ) (y : BitString k) (u : BitString 0) :
    zState k a y u =
      twoRpow (-(k : ℝ) / 4) * Complex.exp ((∑ j : Fin k, if y j then a j else 0) * Complex.I) := by
  rfl

/-- Entry formula for `zEffect`. -/
theorem zEffect_apply (k : ℕ) (a : Fin k → ℝ) (u : BitString 0) (x : BitString k) :
    zEffect k a u x =
      twoRpow (-(k : ℝ) / 4) * Complex.exp ((∑ j : Fin k, if x j then a j else 0) * Complex.I) := by
  rfl

/-- Entry formula for `zPhase`. -/
theorem zPhase_apply (k : ℕ) (a : Fin k → ℝ) (y x : BitString k) :
    zPhase k a y x =
      if y = x then Complex.exp ((∑ j : Fin k, if y j then a j else 0) * Complex.I) else 0 := by
  simp [zPhase, Matrix.diagonal_apply]

/-- Entry formula for `zCopy`. -/
theorem zCopy_apply (k : ℕ) (y : BitString (k + k)) (x : BitString k) :
    zCopy k y x =
      if (splitBits k k y).1 = x ∧ (splitBits k k y).2 = x then twoRpow ((k : ℝ) / 4) else 0 := by
  rfl

/-- Entry formula for `zMerge`. -/
theorem zMerge_apply (k : ℕ) (y : BitString k) (x : BitString (k + k)) :
    zMerge k y x =
      if (splitBits k k x).1 = y ∧ (splitBits k k x).2 = y then twoRpow ((k : ℝ) / 4) else 0 := by
  rfl

/-- Entry formula for `xBasisState`. -/
theorem xBasisState_apply (k : ℕ) (v y : BitString k) (u : BitString 0) :
    xBasisState k v y u = if y = v then twoRpow ((k : ℝ) / 4) else 0 := by
  rfl

/-- Entry formula for `xXor`. -/
theorem xXor_apply (k : ℕ) (y : BitString k) (x : BitString (k + k)) :
    xXor k y x =
      if y = (fun j ↦ (splitBits k k x).1 j ^^ (splitBits k k x).2 j)
        then twoRpow (-(k : ℝ) / 4) else 0 := by
  rfl

/-- Entry formula for `xSplit`. -/
theorem xSplit_apply (k : ℕ) (y : BitString (k + k)) (x : BitString k) :
    xSplit k y x =
      if x = (fun j ↦ (splitBits k k y).1 j ^^ (splitBits k k y).2 j)
        then twoRpow (-(k : ℝ) / 4) else 0 := by
  rfl

/-- Entry formula for `hBox21`. -/
theorem hBox21_apply (k : ℕ) (y : BitString k) (x : BitString (k + k)) :
    hBox21 k y x =
      twoRpow (-3 * (k : ℝ) / 4) *
        ∏ j : Fin k,
          if (splitBits k k x).1 j && (splitBits k k x).2 j && y j then (-1 : ℂ) else 1 := by
  rfl

/-- Entry formula for `hBox12`. -/
theorem hBox12_apply (k : ℕ) (y : BitString (k + k)) (x : BitString k) :
    hBox12 k y x =
      twoRpow (-3 * (k : ℝ) / 4) *
        ∏ j : Fin k,
          if x j && (splitBits k k y).1 j && (splitBits k k y).2 j then (-1 : ℂ) else 1 := by
  rfl

/-- Definition of `xPhase` as `H^{⊗k} Z_k(a) H^{⊗k}`. -/
theorem xPhase_eq_hadamardPow_mul (k : ℕ) (a : Fin k → ℝ) :
    xPhase k a = hadamardPow k * zPhase k a * hadamardPow k := by
  rfl

theorem zState_eq_zSpider (k : ℕ) (a : Fin k → ℝ) :
    zState k a =
      (zSpider k 0 1 a).submatrix
        (castBits (Nat.one_mul k).symm) (castBits (Nat.zero_mul k).symm) := by
  ext y u
  simp only [Matrix.submatrix_apply, zSpider_apply_eq_sum, zState, Matrix.of_apply,
    Nat.cast_zero, Nat.cast_one, zero_add]
  have hexp : (k : ℝ) * ((1 : ℝ) - 2) / 4 = -(k : ℝ) / 4 := by ring
  rw [hexp]
  congr 1
  rw [Finset.sum_eq_single y]
  · have hcond : (∀ l : Fin 0, blocksEquiv k 0 (castBits (Nat.zero_mul k).symm u) l = y) ∧
        (∀ r : Fin 1, blocksEquiv k 1 (castBits (Nat.one_mul k).symm y) r = y) :=
      ⟨fun l ↦ Fin.elim0 l, fun r ↦ blocksEquiv_one_castBits k y r⟩
    simp [hcond]
  · intro w _ hw
    have hne : ¬∀ r : Fin 1, blocksEquiv k 1 (castBits (Nat.one_mul k).symm y) r = w := by
      intro hall
      exact hw (by simpa [blocksEquiv_one_castBits] using (hall 0).symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem xBasisState_eq_xSpider (k : ℕ) (v : BitString k) :
    xBasisState k v =
      (xSpider k 0 1 (fun j ↦ if v j then Real.pi else 0)).submatrix
        (castBits (Nat.one_mul k).symm) (castBits (Nat.zero_mul k).symm) := by
  ext y u
  simp only [Matrix.submatrix_apply, xSpider_apply, xBasisState, Matrix.of_apply, xSpider1_apply,
    Nat.cast_zero, Nat.cast_one, zero_add, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    Fin.prod_univ_one]
  have hpow : ∏ _j : Fin k, twoRpow ((2 - (1 : ℝ)) / 4) = twoRpow ((k : ℝ) / 4) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow_nat : ∀ n : ℕ, (twoRpow ((2 - (1 : ℝ)) / 4)) ^ n = twoRpow ((n : ℝ) / 4) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, twoRpow_add]
        congr 1; push_cast; ring
    exact hpow_nat k
  rw [Finset.prod_mul_distrib, hpow]
  have hbit : ∀ j : Fin k,
      (1 + Complex.exp ((if v j then Real.pi else 0) * Complex.I) *
        (if blocksEquiv k 1 (castBits (Nat.one_mul k).symm y) 0 j then (-1 : ℂ) else 1)) / 2 =
      if y j = v j then (1 : ℂ) else 0 := by
    intro j
    rw [blocksEquiv_one_castBits]
    cases y j <;> cases v j <;> simp [Complex.exp_pi_mul_I]
  simp_rw [hbit]
  by_cases h : y = v
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j : Fin k, y j ≠ v j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]

theorem zPhase_eq_zSpider (k : ℕ) (a : Fin k → ℝ) :
    zPhase k a =
      (zSpider k 1 1 a).submatrix
        (castBits (Nat.one_mul k).symm) (castBits (Nat.one_mul k).symm) := by
  ext y x
  simp only [Matrix.submatrix_apply, zSpider_apply_eq_sum, zPhase, Matrix.diagonal_apply,
    Nat.cast_one]
  have hexp : (k : ℝ) * ((1 + 1 : ℝ) - 2) / 4 = 0 := by ring
  rw [hexp, twoRpow_zero, one_mul]
  rw [Finset.sum_eq_single y]
  · have hiff : ((∀ l : Fin 1, blocksEquiv k 1 (castBits (Nat.one_mul k).symm x) l = y) ∧
        (∀ r : Fin 1, blocksEquiv k 1 (castBits (Nat.one_mul k).symm y) r = y)) ↔ y = x := by
      simp [blocksEquiv_one_castBits, eq_comm]
    simp only [hiff]
  · intro w _ hw
    have hne : ¬∀ r : Fin 1, blocksEquiv k 1 (castBits (Nat.one_mul k).symm y) r = w := by
      intro hall
      exact hw (by simpa [blocksEquiv_one_castBits] using (hall 0).symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem xPhase_apply_ket_basis (k : ℕ) (v : BitString k) (x : BitString k) :
    (xPhase k (fun j ↦ if v j then Real.pi else 0)) *ᵥ (fun u ↦ if u = x then (1 : ℂ) else 0) =
      fun y ↦ if y = (fun j ↦ x j ^^ v j) then (1 : ℂ) else 0 := by
  funext y
  simp only [xPhase, mulVec, dotProduct, Matrix.mul_apply, hadamardPow_apply, zPhase,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one]
    have hsum : ∑ u : BitString k,
        (∑ w : BitString k,
          (twoRpow (-(k : ℝ) / 2) * bitInnerSign y w) *
            (if w = u then
              Complex.exp ((∑ j : Fin k, if w j then if v j then Real.pi else 0 else 0) *
                Complex.I) else 0)) *
        (twoRpow (-(k : ℝ) / 2) * bitInnerSign u x) =
        twoRpow (-(k : ℝ)) * ∑ u : BitString k,
          bitInnerSign y u * bitInnerSign v u * bitInnerSign u x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte]
        have hv : Complex.exp ((∑ j : Fin k, if u j then if v j then Real.pi else 0 else 0) *
            Complex.I) = bitInnerSign v u := by
          rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, bitInnerSign_apply]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          cases v j <;> cases u j <;> simp [Complex.exp_pi_mul_I]
        rw [hv]
        calc twoRpow (-(k : ℝ) / 2) * bitInnerSign y u * bitInnerSign v u *
              (twoRpow (-(k : ℝ) / 2) * bitInnerSign u x)
            = (twoRpow (-(k : ℝ) / 2) * twoRpow (-(k : ℝ) / 2)) *
                (bitInnerSign y u * bitInnerSign v u * bitInnerSign u x) := by ring
          _ = twoRpow (-(k : ℝ)) *
                (bitInnerSign y u * bitInnerSign v u * bitInnerSign u x) := by
              rw [twoRpow_add]; congr 2; ring
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hcombine : ∑ u : BitString k, bitInnerSign y u * bitInnerSign v u * bitInnerSign u x =
        ∑ u : BitString k, bitInnerSign (fun j ↦ x j ^^ v j) u * bitInnerSign u y := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [bitInnerSign_xor_left, bitInnerSign_comm y u, bitInnerSign_comm v u,
        bitInnerSign_comm x u]
      ring
    rw [hcombine, sum_bitInnerSign_mul]
    by_cases h : y = (fun j ↦ x j ^^ v j)
    · simp only [h, ↓reduceIte, ← twoRpow_natCast, twoRpow_add]; simp
    · simp [h, Ne.symm h]
  · intro u _ hu; simp [hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Bialgebra laws (`rgb`, `hgb`, `hgr`, `main.tex:251`) -/

private theorem castBits_joinBits4 {k : ℕ} (a b c d : BitString k) :
    castBits (show (k + k) + (k + k) = k + (k + k) + k by omega)
        (joinBits (joinBits a b) (joinBits c d)) =
      joinBits (joinBits a (joinBits b c)) d := by
  funext i
  simp only [castBits_apply]
  by_cases h1 : i.val < k
  · have hi1 : i = Fin.castAdd k (Fin.castAdd (k + k) ⟨i.val, h1⟩) := by ext; rfl
    have hi2 : Fin.cast (show k + (k + k) + k = (k + k) + (k + k) by omega) i =
        Fin.castAdd (k + k) (Fin.castAdd k ⟨i.val, h1⟩) := by ext; rfl
    rw [hi2, joinBits_castAdd, joinBits_castAdd]
    conv_rhs => rw [hi1]
    rw [joinBits_castAdd, joinBits_castAdd]
  · by_cases h2 : i.val < k + k
    · have hk2 : i.val - k < k := by omega
      have hi1 : i = Fin.castAdd k (Fin.natAdd k (Fin.castAdd k ⟨i.val - k, hk2⟩)) := by
        ext; simp; omega
      have hi2 : Fin.cast (show k + (k + k) + k = (k + k) + (k + k) by omega) i =
          Fin.castAdd (k + k) (Fin.natAdd k ⟨i.val - k, hk2⟩) := by ext; simp; omega
      rw [hi2, joinBits_castAdd, joinBits_natAdd]
      conv_rhs => rw [hi1]
      rw [joinBits_castAdd, joinBits_natAdd, joinBits_castAdd]
    · by_cases h3 : i.val < k + (k + k)
      · have hk3 : i.val - (k + k) < k := by omega
        have hi1 : i = Fin.castAdd k (Fin.natAdd k (Fin.natAdd k ⟨i.val - (k + k), hk3⟩)) := by
          ext; simp; omega
        have hi2 : Fin.cast (show k + (k + k) + k = (k + k) + (k + k) by omega) i =
            Fin.natAdd (k + k) (Fin.castAdd k ⟨i.val - (k + k), hk3⟩) := by ext; simp; omega
        rw [hi2, joinBits_natAdd, joinBits_castAdd]
        conv_rhs => rw [hi1]
        rw [joinBits_castAdd, joinBits_natAdd, joinBits_natAdd]
      · have hk4 : i.val - (k + (k + k)) < k := by omega
        have hi1 : i = Fin.natAdd (k + (k + k)) ⟨i.val - (k + (k + k)), hk4⟩ := by
          ext; simp; omega
        have hi2 : Fin.cast (show k + (k + k) + k = (k + k) + (k + k) by omega) i =
            Fin.natAdd (k + k) (Fin.natAdd k ⟨i.val - (k + (k + k)), hk4⟩) := by ext; simp; omega
        rw [hi2, joinBits_natAdd, joinBits_natAdd]
        conv_rhs => rw [hi1]
        rw [joinBits_natAdd]

/-- **Red–Green Bialgebra (`rgb`, `main.tex:251`)**: scalar-exact bialgebra between green Z-copy
and red X-XOR on `[k]`-wire bundles. -/
theorem bialgebra_rgb (k : ℕ) :
    fhilbTensor (xXor k) (xXor k) *
      ((fhilbTensor (fhilbTensor (1 : Matrix (BitString k) (BitString k) ℂ) (fhilbSwap k k))
          (1 : Matrix (BitString k) (BitString k) ℂ)).submatrix
        (castBits (show (k + k) + (k + k) = k + (k + k) + k by omega))
        (castBits (show (k + k) + (k + k) = k + (k + k) + k by omega))) *
      fhilbTensor (zCopy k) (zCopy k) =
    zCopy k * xXor k := by
  ext y x
  simp only [Matrix.mul_apply, fhilbTensor_apply, Matrix.submatrix_apply, xXor, zCopy,
    Matrix.of_apply, fhilbSwap_apply, Matrix.one_apply]
  rcases hx_s : splitBits k k x with ⟨x1, x2⟩
  rcases hy_s : splitBits k k y with ⟨y1, y2⟩
  have hx : x = joinBits x1 x2 := eq_joinBits_of_split hx_s
  have hy : y = joinBits y1 y2 := eq_joinBits_of_split hy_s
  have hrhs : ∑ u : BitString k,
      (if (y1, y2).1 = u ∧ (y1, y2).2 = u then twoRpow ((k : ℝ) / 4) else 0) *
      (if u = fun j ↦ (x1, x2).1 j ^^ (x1, x2).2 j then twoRpow (-(k : ℝ) / 4) else 0) =
      if y1 = (fun j ↦ x1 j ^^ x2 j) ∧ y2 = (fun j ↦ x1 j ^^ x2 j) then 1 else 0 := by
    rw [Finset.sum_eq_single (fun j ↦ x1 j ^^ x2 j)]
    · simp only [↓reduceIte]
      by_cases h : y1 = (fun j ↦ x1 j ^^ x2 j) ∧ y2 = (fun j ↦ x1 j ^^ x2 j)
      · simp only [h, and_self, ↓reduceIte]
        rw [twoRpow_add, show (k : ℝ) / 4 + -(k : ℝ) / 4 = 0 by ring, twoRpow_zero]
      · simp [h]
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs]
  let z0 : BitString ((k + k) + (k + k)) := joinBits (joinBits x1 x1) (joinBits x2 x2)
  let w0 : BitString ((k + k) + (k + k)) := joinBits (joinBits x1 x2) (joinBits x1 x2)
  rw [Finset.sum_eq_single z0]
  · have hstep : ∑ w : BitString ((k + k) + (k + k)),
        ((if (y1, y2).1 = fun j ↦ (splitBits k k (splitBits (k + k) (k + k) w).1).1 j ^^
            (splitBits k k (splitBits (k + k) (k + k) w).1).2 j
          then twoRpow (-(k : ℝ) / 4) else 0) *
         (if (y1, y2).2 = fun j ↦ (splitBits k k (splitBits (k + k) (k + k) w).2).1 j ^^
            (splitBits k k (splitBits (k + k) (k + k) w).2).2 j
          then twoRpow (-(k : ℝ) / 4) else 0)) *
        ((if (splitBits k (k + k) (splitBits (k + (k + k)) k
              (castBits (show (k + k) + (k + k) = k + (k + k) + k by omega) w)).1).1 =
            (splitBits k (k + k) (splitBits (k + (k + k)) k
              (castBits (show (k + k) + (k + k) = k + (k + k) + k by omega) z0)).1).1
          then (1 : ℂ) else 0) *
         (if (splitBits k (k + k) (splitBits (k + (k + k)) k
              (castBits (show (k + k) + (k + k) = k + (k + k) + k by omega) w)).1).2 =
            swapBits k k (splitBits k (k + k) (splitBits (k + (k + k)) k
              (castBits (show (k + k) + (k + k) = k + (k + k) + k by omega) z0)).1).2
          then 1 else 0) *
         (if (splitBits (k + (k + k)) k
              (castBits (show (k + k) + (k + k) = k + (k + k) + k by omega) w)).2 =
            (splitBits (k + (k + k)) k
              (castBits (show (k + k) + (k + k) = k + (k + k) + k by omega) z0)).2
          then 1 else 0)) =
        (if y1 = (fun j ↦ x1 j ^^ x2 j) ∧ y2 = (fun j ↦ x1 j ^^ x2 j)
          then twoRpow (-(k : ℝ) / 4) * twoRpow (-(k : ℝ) / 4) else 0) := by
      rw [Finset.sum_eq_single w0]
      · simp only [z0, w0, castBits_joinBits4, splitBits_joinBits, swapBits_joinBits, ↓reduceIte,
          mul_one]
        by_cases h1 : y1 = fun j ↦ x1 j ^^ x2 j <;> by_cases h2 : y2 = fun j ↦ x1 j ^^ x2 j <;>
          simp [h1, h2]
      · intro w _ hw
        rcases hw_s : splitBits (k + k) (k + k) w with ⟨wL, wR⟩
        rcases hwL_s : splitBits k k wL with ⟨a, b⟩
        rcases hwR_s : splitBits k k wR with ⟨c, d⟩
        have hweq : w = joinBits (joinBits a b) (joinBits c d) := by
          rw [eq_joinBits_of_split hw_s, eq_joinBits_of_split hwL_s, eq_joinBits_of_split hwR_s]
        rw [hweq, castBits_joinBits4,
          show z0 = joinBits (joinBits x1 x1) (joinBits x2 x2) from rfl, castBits_joinBits4]
        simp only [splitBits_joinBits, swapBits_joinBits]
        by_cases ha : a = x1
        · by_cases hbc : joinBits b c = joinBits x2 x1
          · have hbc' : b = x2 ∧ c = x1 := joinBits_inj.mp hbc
            by_cases hd : d = x2
            · exact absurd (by rw [hweq, ha, hbc'.1, hbc'.2, hd]) hw
            · simp [hd]
          · simp [hbc]
        · simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstep]
    simp only [z0, splitBits_joinBits, ↓reduceIte, and_self]
    by_cases h : y1 = (fun j ↦ x1 j ^^ x2 j) ∧ y2 = (fun j ↦ x1 j ^^ x2 j)
    · simp only [h]
      calc twoRpow (-(k : ℝ) / 4) * twoRpow (-(k : ℝ) / 4) *
            (twoRpow ((k : ℝ) / 4) * twoRpow ((k : ℝ) / 4))
          = (twoRpow (-(k : ℝ) / 4) * twoRpow ((k : ℝ) / 4)) *
            (twoRpow (-(k : ℝ) / 4) * twoRpow ((k : ℝ) / 4)) := by ring
        _ = 1 := by rw [twoRpow_add, show -(k : ℝ) / 4 + (k : ℝ) / 4 = 0 by ring]; simp
    · simp [h]
  · intro z _ hz
    rcases hz_s : splitBits (k + k) (k + k) z with ⟨zL, zR⟩
    rcases hzL_s : splitBits k k zL with ⟨a, b⟩
    rcases hzR_s : splitBits k k zR with ⟨c, d⟩
    have hzeq : z = joinBits (joinBits a b) (joinBits c d) := by
      rw [eq_joinBits_of_split hz_s, eq_joinBits_of_split hzL_s, eq_joinBits_of_split hzR_s]
    by_cases h1 : a = x1 ∧ b = x1
    · by_cases h2 : c = x2 ∧ d = x2
      · exact absurd (by rw [hzeq, h1.1, h1.2, h2.1, h2.2]) hz
      · simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Yellow–Green absorption (`hgb`, `main.tex:251`)**: contracting two legs of `hBox12 k`
into a green Z-spider `zMerge k` absorbs the parallel legs (`x ∧ y ∧ y = x ∧ y`) with exact
scalar `1`. -/
theorem hBox_zMerge_absorb (k : ℕ) :
    zMerge k * hBox12 k = hadamardPow k := by
  ext y x
  simp only [Matrix.mul_apply, zMerge, hBox12, hadamardPow_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (joinBits y y)]
  · simp only [splitBits_joinBits, and_self, ↓reduceIte, Bool.and_assoc, Bool.and_self]
    rw [← mul_assoc, twoRpow_add]
    have he : (k : ℝ) / 4 + -3 * (k : ℝ) / 4 = -(k : ℝ) / 2 := by ring
    rw [he, bitInnerSign_apply]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ by rw [Bool.and_comm]
  · intro z _ hz
    have hne : ¬((splitBits k k z).1 = y ∧ (splitBits k k z).2 = y) := by
      rintro ⟨h1, h2⟩
      exact hz (by rw [← joinBits_splitBits z, h1, h2])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Yellow–Green–Red bialgebra (`hgr`, `main.tex:251`)**: copying the inputs of `hBox21 k`
with green `zCopy` splits the output via red `xSplit` with exact scalar `1`. -/
theorem bialgebra_hgr (k : ℕ) :
    fhilbTensor (hBox21 k) (hBox21 k) *
      ((fhilbTensor (fhilbTensor (1 : Matrix (BitString k) (BitString k) ℂ) (fhilbSwap k k))
          (1 : Matrix (BitString k) (BitString k) ℂ)).submatrix
        (castBits (show (k + k) + (k + k) = k + (k + k) + k by omega))
        (castBits (show (k + k) + (k + k) = k + (k + k) + k by omega))) *
      fhilbTensor (zCopy k) (zCopy k) =
    xSplit k * hBox21 k := by
  ext y x
  simp only [Matrix.mul_apply, fhilbTensor_apply, Matrix.submatrix_apply, hBox21, zCopy, xSplit,
    Matrix.of_apply, fhilbSwap_apply, Matrix.one_apply]
  rcases hx_s : splitBits k k x with ⟨x1, x2⟩
  rcases hy_s : splitBits k k y with ⟨y1, y2⟩
  have hrhs : ∑ u : BitString k,
      (if u = fun j ↦ (y1, y2).1 j ^^ (y1, y2).2 j then twoRpow (-(k : ℝ) / 4) else 0) *
      (twoRpow (-3 * (k : ℝ) / 4) *
        ∏ j : Fin k, if (x1, x2).1 j && (x1, x2).2 j && u j then (-1 : ℂ) else 1) =
      twoRpow (-(k : ℝ)) *
        ∏ j : Fin k,
          (if x1 j && x2 j && y1 j then (-1 : ℂ) else 1) *
          (if x1 j && x2 j && y2 j then (-1 : ℂ) else 1) := by
    rw [Finset.sum_eq_single (fun j ↦ y1 j ^^ y2 j)]
    · simp only [↓reduceIte, ← mul_assoc, twoRpow_add]
      have he : -(k : ℝ) / 4 + -3 * (k : ℝ) / 4 = -(k : ℝ) := by ring
      rw [he]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h4 : ∀ a b c d : Bool,
          (if a && b && (c ^^ d) then (-1 : ℂ) else 1) =
            (if a && b && c then (-1 : ℂ) else 1) * (if a && b && d then (-1 : ℂ) else 1) := by
        rintro (_ | _) (_ | _) (_ | _) (_ | _) <;> norm_num
      exact h4 (x1 j) (x2 j) (y1 j) (y2 j)
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs]
  let z0 : BitString ((k + k) + (k + k)) := joinBits (joinBits x1 x1) (joinBits x2 x2)
  let w0 : BitString ((k + k) + (k + k)) := joinBits (joinBits x1 x2) (joinBits x1 x2)
  rw [Finset.sum_eq_single z0]
  · rw [Finset.sum_eq_single w0]
    · simp only [z0, w0, castBits_joinBits4, splitBits_joinBits, swapBits_joinBits, ↓reduceIte,
        and_self, mul_one, Finset.prod_mul_distrib]
      have hsc : twoRpow (-3 * (k : ℝ) / 4) * twoRpow (-3 * (k : ℝ) / 4) *
          (twoRpow ((k : ℝ) / 4) * twoRpow ((k : ℝ) / 4)) = twoRpow (-(k : ℝ)) := by
        rw [twoRpow_add, twoRpow_add, twoRpow_add]
        congr 1; ring
      rw [← hsc]; ring
    · intro w _ hw
      rcases hw_s : splitBits (k + k) (k + k) w with ⟨wL, wR⟩
      rcases hwL_s : splitBits k k wL with ⟨a, b⟩
      rcases hwR_s : splitBits k k wR with ⟨c, d⟩
      have hweq : w = joinBits (joinBits a b) (joinBits c d) := by
        rw [eq_joinBits_of_split hw_s, eq_joinBits_of_split hwL_s, eq_joinBits_of_split hwR_s]
      rw [hweq, castBits_joinBits4,
        show z0 = joinBits (joinBits x1 x1) (joinBits x2 x2) from rfl, castBits_joinBits4]
      simp only [splitBits_joinBits, swapBits_joinBits]
      by_cases ha : a = x1
      · by_cases hbc : joinBits b c = joinBits x2 x1
        · have hbc' : b = x2 ∧ c = x1 := joinBits_inj.mp hbc
          by_cases hd : d = x2
          · exact absurd (by rw [hweq, ha, hbc'.1, hbc'.2, hd]) hw
          · simp [hd]
        · simp [hbc]
      · simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    rcases hz_s : splitBits (k + k) (k + k) z with ⟨zL, zR⟩
    rcases hzL_s : splitBits k k zL with ⟨a, b⟩
    rcases hzR_s : splitBits k k zR with ⟨c, d⟩
    have hzeq : z = joinBits (joinBits a b) (joinBits c d) := by
      rw [eq_joinBits_of_split hz_s, eq_joinBits_of_split hzL_s, eq_joinBits_of_split hzR_s]
    by_cases h1 : a = x1 ∧ b = x1
    · by_cases h2 : c = x2 ∧ d = x2
      · exact absurd (by rw [hzeq, h1.1, h1.2, h2.1, h2.2]) hz
      · simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Common quantum states and gates (§1.4, `main.tex:286-359`) -/

/-- `|0⟩` state matrix `★ · X_{0→1}(0) : 0 → 1` (`main.tex:288-294`). -/
noncomputable def ketZeroMat : Matrix (BitString 1) (BitString 0) ℂ :=
  twoRpow (-1 / 4 : ℝ) • xBasisState 1 (fun _ ↦ false)

/-- `|1⟩` state matrix `★ · X_{0→1}(π) : 0 → 1` (`main.tex:288-296`). -/
noncomputable def ketOneMat : Matrix (BitString 1) (BitString 0) ℂ :=
  twoRpow (-1 / 4 : ℝ) • xBasisState 1 (fun _ ↦ true)

/-- `|+⟩` state matrix `★ · Z_{0→1}(0) : 0 → 1` (`main.tex:288-299`). -/
noncomputable def ketPlusMat : Matrix (BitString 1) (BitString 0) ℂ :=
  twoRpow (-1 / 4 : ℝ) • zState 1 (fun _ ↦ 0)

/-- `|-⟩` state matrix `★ · Z_{0→1}(π) : 0 → 1` (`main.tex:288-303`). -/
noncomputable def ketMinusMat : Matrix (BitString 1) (BitString 0) ℂ :=
  twoRpow (-1 / 4 : ℝ) • zState 1 (fun _ ↦ Real.pi)

/-- Entry formula for `ketZeroMat`. -/
theorem ketZeroMat_apply (y : BitString 1) (u : BitString 0) :
    ketZeroMat y u = if y 0 = false then 1 else 0 := by
  simp only [ketZeroMat, Matrix.smul_apply, smul_eq_mul, xBasisState_apply, Nat.cast_one]
  have hiff : y = (fun _ ↦ false) ↔ y 0 = false :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h⟩
  simp only [hiff]
  split_ifs
  · rw [twoRpow_add, show (-1 / 4 : ℝ) + 1 / 4 = 0 by ring, twoRpow_zero]
  · simp

/-- Entry formula for `ketOneMat`. -/
theorem ketOneMat_apply (y : BitString 1) (u : BitString 0) :
    ketOneMat y u = if y 0 = true then 1 else 0 := by
  simp only [ketOneMat, Matrix.smul_apply, smul_eq_mul, xBasisState_apply, Nat.cast_one]
  have hiff : y = (fun _ ↦ true) ↔ y 0 = true :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h⟩
  simp only [hiff]
  split_ifs
  · rw [twoRpow_add, show (-1 / 4 : ℝ) + 1 / 4 = 0 by ring, twoRpow_zero]
  · simp

/-- Entry formula for `ketPlusMat`. -/
theorem ketPlusMat_apply (y : BitString 1) (u : BitString 0) :
    ketPlusMat y u = twoRpow (-1 / 2 : ℝ) := by
  simp only [ketPlusMat, Matrix.smul_apply, smul_eq_mul, zState_apply, Nat.cast_one,
    Fin.sum_univ_one, ite_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [twoRpow_add]
  congr 1; ring

/-- Entry formula for `ketMinusMat`. -/
theorem ketMinusMat_apply (y : BitString 1) (u : BitString 0) :
    ketMinusMat y u = twoRpow (-1 / 2 : ℝ) * if y 0 then (-1 : ℂ) else 1 := by
  simp only [ketMinusMat, Matrix.smul_apply, smul_eq_mul, zState_apply, Nat.cast_one,
    Fin.sum_univ_one]
  rw [← mul_assoc, twoRpow_add, show (-1 / 4 : ℝ) + -(1 : ℝ) / 4 = -1 / 2 by ring]
  cases y 0 <;> simp [Complex.exp_pi_mul_I]

/-- Density matrix of `|0⟩` matches the table in `main.tex:286-305`. -/
theorem ketZero_density_apply (y y' : BitString 1) :
    (CPMMap.ofMatrix ketZeroMat).apply 1 y y' =
      if y 0 = false ∧ y' 0 = false then 1 else 0 := by
  simp only [CPMMap.ofMatrix_apply, Matrix.mul_one, ketZeroMat, xBasisState, Matrix.smul_apply,
    Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.elim0 : BitString 0)]
  · have hiff : ∀ z : BitString 1, z = (fun _ ↦ false) ↔ z 0 = false := fun z ↦
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h⟩
    have h1 : twoRpow (-1 / 4 : ℝ) * twoRpow (1 / 4 : ℝ) = 1 := by
      rw [twoRpow_add, show (-1 / 4 : ℝ) + 1 / 4 = 0 by ring, twoRpow_zero]
    simp only [hiff, Nat.cast_one]
    by_cases hy : y 0 = false <;> by_cases hy' : y' 0 = false
    · simp only [hy, hy', and_self, ↓reduceIte, h1, star_one, mul_one]
    · simp [hy, hy']
    · simp [hy, hy']
    · simp [hy, hy']
  · intro u _ hu; exact absurd (eq_bitString_zero u Fin.elim0) hu
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Density matrix of `|1⟩` matches the table in `main.tex:286-305`. -/
theorem ketOne_density_apply (y y' : BitString 1) :
    (CPMMap.ofMatrix ketOneMat).apply 1 y y' =
      if y 0 = true ∧ y' 0 = true then 1 else 0 := by
  simp only [CPMMap.ofMatrix_apply, Matrix.mul_one, ketOneMat, xBasisState, Matrix.smul_apply,
    Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.elim0 : BitString 0)]
  · have hiff : ∀ z : BitString 1, z = (fun _ ↦ true) ↔ z 0 = true := fun z ↦
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h⟩
    have h1 : twoRpow (-1 / 4 : ℝ) * twoRpow (1 / 4 : ℝ) = 1 := by
      rw [twoRpow_add, show (-1 / 4 : ℝ) + 1 / 4 = 0 by ring, twoRpow_zero]
    simp only [hiff, Nat.cast_one]
    by_cases hy : y 0 = true <;> by_cases hy' : y' 0 = true
    · simp only [hy, hy', and_self, ↓reduceIte, h1, star_one, mul_one]
    · simp [hy, hy']
    · simp [hy, hy']
    · simp [hy, hy']
  · intro u _ hu; exact absurd (eq_bitString_zero u Fin.elim0) hu
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Density matrix of `|+⟩` matches the table in `main.tex:286-305`. -/
theorem ketPlus_density_apply (y y' : BitString 1) :
    (CPMMap.ofMatrix ketPlusMat).apply 1 y y' = (1 / 2 : ℂ) := by
  simp only [CPMMap.ofMatrix_apply, Matrix.mul_one, ketPlusMat, zState, Matrix.smul_apply,
    Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.elim0 : BitString 0)]
  · simp only [Fin.sum_univ_one, ite_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one, Nat.cast_one, star_mul', twoRpow_star]
    have h1 : twoRpow (-1 / 4 : ℝ) * twoRpow (-1 / 4 : ℝ) *
        (twoRpow (-1 / 4 : ℝ) * twoRpow (-1 / 4 : ℝ)) = (1 / 2 : ℂ) := by
      rw [twoRpow_add, twoRpow_add]
      have he : (-1 / 4 : ℝ) + -1 / 4 + (-1 / 4 + -1 / 4) = -1 := by ring
      rw [he]
      have h2 : twoRpow (-1 : ℝ) * 2 = 1 := by
        rw [twoRpow_mul_two, show (-1 : ℝ) + 1 = 0 by ring, twoRpow_zero]
      exact eq_div_of_mul_eq (by norm_num) h2
    exact h1
  · intro u _ hu; exact absurd (eq_bitString_zero u Fin.elim0) hu
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Density matrix of `|-⟩` matches the table in `main.tex:286-305`. -/
theorem ketMinus_density_apply (y y' : BitString 1) :
    (CPMMap.ofMatrix ketMinusMat).apply 1 y y' =
      if y 0 = y' 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ) := by
  simp only [CPMMap.ofMatrix_apply, Matrix.mul_one, ketMinusMat, zState, Matrix.smul_apply,
    Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.elim0 : BitString 0)]
  · simp only [Fin.sum_univ_one, Nat.cast_one, star_mul', twoRpow_star]
    have h1 : twoRpow (-1 / 4 : ℝ) * twoRpow (-1 / 4 : ℝ) *
        (twoRpow (-1 / 4 : ℝ) * twoRpow (-1 / 4 : ℝ)) = (1 / 2 : ℂ) := by
      rw [twoRpow_add, twoRpow_add]
      have he : (-1 / 4 : ℝ) + -1 / 4 + (-1 / 4 + -1 / 4) = -1 := by ring
      rw [he]
      have h2 : twoRpow (-1 : ℝ) * 2 = 1 := by
        rw [twoRpow_mul_two, show (-1 : ℝ) + 1 = 0 by ring, twoRpow_zero]
      exact eq_div_of_mul_eq (by norm_num) h2
    cases hy : y 0 <;> cases hy' : y' 0 <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Complex.ofReal_zero,
        zero_mul, Complex.exp_zero, Complex.exp_pi_mul_I, star_one, star_neg] <;>
      · rw [← h1]; ring
  · intro u _ hu; exact absurd (eq_bitString_zero u Fin.elim0) hu
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Diagrammatic `NOT` gate `X_1(π)` equals `Cslib.Quantum.Gate.not` (`main.tex:327`). -/
theorem xPhase_pi_eq_gate_not :
    xPhase 1 (fun _ ↦ Real.pi) = (Gate.not : Matrix (BitString 1) (BitString 1) ℂ) := by
  ext y x
  have h := congrFun (xPhase_apply_ket_basis 1 (fun _ ↦ true) x) y
  simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h
  rw [h, Gate.not_apply]
  have heq : (y = fun j ↦ x j ^^ true) ↔ (y = fun _ ↦ !x 0) := by
    simp [funext_iff, Fin.forall_fin_one]
  simp only [heq]

/-- Diagrammatic `Z` gate `Z_1(π)` equals `Cslib.Quantum.pauliZ` (`main.tex:330`). -/
theorem zPhase_pi_eq_pauliZ :
    zPhase 1 (fun _ ↦ Real.pi) =
      pauliZ.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) := by
  ext y x
  simp only [zPhase, Matrix.diagonal_apply, Matrix.submatrix_apply, pauliZ_apply,
    Equiv.funUnique_apply, Fin.sum_univ_one]
  have hiff : y = x ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h⟩
  simp only [hiff]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [Complex.exp_pi_mul_I]

/-- Diagrammatic `CNOT` (`(zCopy 1 ⊗ I_1) ≫ (I_1 ⊗ xXor 1)`) equals `Cslib.Quantum.Gate.cnot`
(`main.tex:338`). -/
theorem diagram_cnot_eq_gate_cnot :
    fhilbTensor (1 : Matrix (BitString 1) (BitString 1) ℂ) (xXor 1) *
      ((fhilbTensor (zCopy 1) (1 : Matrix (BitString 1) (BitString 1) ℂ)).submatrix
        (castBits (Nat.add_assoc 1 1 1).symm) id) =
    (Gate.cnot : Matrix (BitString 2) (BitString 2) ℂ) := by
  ext y x
  simp only [Matrix.mul_apply, fhilbTensor_apply, Matrix.submatrix_apply, id_eq, zCopy, xXor,
    Matrix.of_apply, Matrix.one_apply, Gate.cnot_apply]
  let a : BitString 1 := fun _ ↦ x 0
  let b : BitString 1 := fun _ ↦ x 1
  let z0 : BitString (1 + (1 + 1)) := joinBits a (joinBits a b)
  rw [Finset.sum_eq_single z0]
  · have hzc : castBits (Nat.add_assoc 1 1 1).symm z0 = joinBits (joinBits a a) b := by
      have h := congrArg (castBits (Nat.add_assoc 1 1 1).symm) (castBits_joinBits_assoc a a b)
      rw [castBits_trans, castBits_rfl] at h
      exact h.symm
    have hxab : x = joinBits a b := by
      funext i
      fin_cases i
      · exact (joinBits_castAdd a b 0).symm
      · exact (joinBits_natAdd a b 0).symm
    rw [hzc, hxab]
    simp only [z0, splitBits_joinBits, ↓reduceIte, and_self, mul_one, Nat.cast_one]
    have hpow : twoRpow (-(1 : ℝ) / 4) * twoRpow ((1 : ℝ) / 4) = 1 := by
      rw [twoRpow_add, show -(1 : ℝ) / 4 + 1 / 4 = 0 by ring, twoRpow_zero]
    have hy_iff : (splitBits 1 1 y).1 = a ∧
        (splitBits 1 1 y).2 = (fun j ↦ a j ^^ b j) ↔
        y = Function.update (joinBits a b) 1 (joinBits a b 1 ^^ joinBits a b 0) := by
      have h0 : joinBits a b 0 = x 0 := joinBits_castAdd a b 0
      have h1 : joinBits a b 1 = x 1 := joinBits_natAdd a b 0
      have hs1 : (splitBits 1 1 y).1 0 = y 0 := rfl
      have hs2 : (splitBits 1 1 y).2 0 = y 1 := rfl
      constructor
      · rintro ⟨ha0, hb0⟩
        funext i
        fin_cases i
        · have := congrFun ha0 0
          rw [hs1] at this
          simpa [Function.update_apply, h0, a] using this
        · have := congrFun hb0 0
          rw [hs2] at this
          simpa [Function.update_apply, h0, h1, a, b, Bool.xor_comm] using this
      · intro hy
        refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
        · rw [Fin.eq_zero j, hs1]
          have := congrFun hy 0
          simpa [Function.update_apply, h0, a] using this
        · rw [Fin.eq_zero j, hs2]
          have := congrFun hy 1
          simpa [Function.update_apply, h0, h1, a, b, Bool.xor_comm] using this
    by_cases h1 : (splitBits 1 1 y).1 = a
    · by_cases h2 : (splitBits 1 1 y).2 = (fun j ↦ a j ^^ b j)
      · have hy := hy_iff.mp ⟨h1, h2⟩
        simp only [h1, h2, ↓reduceIte]
        rw [hy]
        simp only [↓reduceIte, one_mul]
        exact hpow
      · have hy : y ≠ Function.update (joinBits a b) 1 (joinBits a b 1 ^^ joinBits a b 0) :=
          fun h ↦ h2 (hy_iff.mpr h).2
        simp only [h1, h2, hy, ↓reduceIte, mul_zero, zero_mul]
    · have hy : y ≠ Function.update (joinBits a b) 1 (joinBits a b 1 ^^ joinBits a b 0) :=
        fun h ↦ h1 (hy_iff.mpr h).1
      simp only [h1, hy, ↓reduceIte, zero_mul]
  · intro z _ hz
    rcases hz_s : splitBits 1 (1 + 1) z with ⟨z1, z23⟩
    rcases hz23_s : splitBits 1 1 z23 with ⟨z2, z3⟩
    have hzeq : z = joinBits z1 (joinBits z2 z3) := by
      rw [eq_joinBits_of_split hz_s, eq_joinBits_of_split hz23_s]
    have hzc : castBits (Nat.add_assoc 1 1 1).symm z = joinBits (joinBits z1 z2) z3 := by
      rw [hzeq]
      have h := congrArg (castBits (Nat.add_assoc 1 1 1).symm) (castBits_joinBits_assoc z1 z2 z3)
      rw [castBits_trans, castBits_rfl] at h
      exact h.symm
    have hxab : x = joinBits a b := by
      funext i
      fin_cases i
      · exact (joinBits_castAdd a b 0).symm
      · exact (joinBits_natAdd a b 0).symm
    rw [hzc, hxab]
    simp only [splitBits_joinBits]
    by_cases h1 : z1 = a ∧ z2 = a
    · by_cases h2 : z3 = b
      · exact absurd (by rw [hzeq, h1.1, h1.2, h2]) hz
      · simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Diagrammatic `CZ` gate (`|x₀, x₁⟩ ↦ (-1)^{x₀ ∧ x₁} |x₀, x₁⟩`, `main.tex:343`). -/
noncomputable def czMatrix : Matrix (BitString 2) (BitString 2) ℂ :=
  Matrix.diagonal fun x ↦ if x 0 && x 1 then (-1 : ℂ) else 1

theorem diagram_cz_eq_czMatrix :
    fhilbTensor (1 : Matrix (BitString 1) (BitString 1) ℂ) (hadamardPow 1) *
      (Gate.cnot : Matrix (BitString 2) (BitString 2) ℂ) *
      fhilbTensor (1 : Matrix (BitString 1) (BitString 1) ℂ) (hadamardPow 1) =
    czMatrix := by
  ext y x
  simp only [Matrix.mul_apply, fhilbTensor_apply, Gate.cnot_apply, hadamardPow_apply,
    bitInnerSign_apply, Fin.prod_univ_one, Matrix.one_apply, czMatrix, Matrix.diagonal_apply,
    Nat.cast_one, twoRpow_neg_half]
  have h1 : ∀ z : BitString 2,
      (∑ u : BitString 2,
        ((if (splitBits 1 1 y).1 = (splitBits 1 1 u).1 then (1 : ℂ) else 0) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            if (splitBits 1 1 y).2 0 && (splitBits 1 1 u).2 0 then (-1 : ℂ) else 1)) *
        (if u = Function.update z 1 (z 1 ^^ z 0) then 1 else 0)) =
      (if y 0 = z 0 then (1 : ℂ) else 0) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if y 1 && (z 1 ^^ z 0) then (-1 : ℂ) else 1) := by
    intro z
    rw [Finset.sum_eq_single (Function.update z 1 (z 1 ^^ z 0))]
    · have h0 : (splitBits 1 1 y).1 = (splitBits 1 1 (Function.update z 1 (z 1 ^^ z 0))).1 ↔
          y 0 = z 0 := by
        have hy0 : (splitBits 1 1 y).1 0 = y 0 := rfl
        have hz0 : (splitBits 1 1 (Function.update z 1 (z 1 ^^ z 0))).1 0 = z 0 := rfl
        simp only [funext_iff, Fin.forall_fin_one, hy0, hz0]
      have h2 : (splitBits 1 1 y).2 0 = y 1 := rfl
      have h3 : (splitBits 1 1 (Function.update z 1 (z 1 ^^ z 0))).2 0 = (z 1 ^^ z 0) := rfl
      simp only [h0, h2, h3, ↓reduceIte, mul_one]
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  have h2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  let e2 : BitString 2 ≃ Bool × Bool := finTwoArrowEquiv Bool
  rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  have hyx : y = x ↔ y 0 = x 0 ∧ y 1 = x 1 := by
    simp [funext_iff, Fin.forall_fin_two]
  simp only [hyx]
  have hsp : ∀ z : BitString 2,
      (splitBits 1 1 z).1 = (splitBits 1 1 x).1 ↔ z 0 = x 0 := fun z ↦ by
    have hz0 : (splitBits 1 1 z).1 0 = z 0 := rfl
    have hx0 : (splitBits 1 1 x).1 0 = x 0 := rfl
    simp only [funext_iff, Fin.forall_fin_one, hz0, hx0]
  have hsp2 : ∀ z : BitString 2, (splitBits 1 1 z).2 0 = z 1 := fun _ ↦ rfl
  have he2_0 : ∀ a b : Bool, e2.symm (a, b) 0 = a := fun _ _ ↦ rfl
  have he2_1 : ∀ a b : Bool, e2.symm (a, b) 1 = b := fun _ _ ↦ rfl
  simp only [hsp, hsp2, he2_0, he2_1]
  have h2sq : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by rw [sq, h2]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp only [Bool.and_false, Bool.and_true,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, and_false, false_and,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;>
    first | (ring_nf; rw [h2sq]; norm_num) | ring

/-- Diagrammatic `Toffoli` gate (`(zCopy 1 ⊗ zCopy 1 ⊗ I_1)` + `hBox21 1` + `H` + `xXor 1`)
equals `Cslib.Quantum.Gate.toffoli` (`main.tex:348`). -/
theorem diagram_toffoli_eq_gate_toffoli :
    let hAnd : Matrix (BitString 1) (BitString 2) ℂ := hadamardPow 1 * hBox21 1
    let toffoliDiag : Matrix (BitString 3) (BitString 3) ℂ :=
      Matrix.of fun y x ↦
        ∑ u : BitString 1,
          (if y 0 = x 0 ∧ y 1 = x 1 then (1 : ℂ) else 0) *
          (xXor 1 (fun _ ↦ y 2) (joinBits u (fun _ ↦ x 2))) *
          (twoRpow (1 / 2 : ℝ) * hAnd u (fun i ↦ x (Fin.castAdd 1 i)))
    toffoliDiag = (Gate.toffoli : Matrix (BitString 3) (BitString 3) ℂ) := by
  intro hAnd toffoliDiag
  ext y x
  have htof : (Gate.toffoli : Matrix (BitString 3) (BitString 3) ℂ) y x =
      if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 := by
    simp only [Gate.toffoli, Gate.ofInvolutive, Gate.ofPerm_apply]
    rfl
  rw [htof]
  simp only [toffoliDiag, Matrix.of_apply]
  have hhAnd : ∀ (u : BitString 1) (ab : BitString 2),
      hAnd u ab = if u 0 = (ab 0 && ab 1) then twoRpow (-1 / 4 : ℝ) else 0 := by
    intro u ab
    simp only [hAnd, Matrix.mul_apply, hadamardPow_apply, hBox21, Matrix.of_apply,
      bitInnerSign_apply, Fin.prod_univ_one, Nat.cast_one]
    let e1 : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [← e1.symm.sum_comp, Fintype.sum_bool]
    have hsc : twoRpow (-1 / 2 : ℝ) * twoRpow (-3 / 4 : ℝ) * 2 = twoRpow (-1 / 4 : ℝ) := by
      rw [twoRpow_add, twoRpow_mul_two]; congr 1; ring
    have he0 : e1.symm false 0 = false := rfl
    have he1 : e1.symm true 0 = true := rfl
    have hsp0 : (splitBits 1 1 ab).1 0 = ab 0 := rfl
    have hsp1 : (splitBits 1 1 ab).2 0 = ab 1 := rfl
    simp only [he0, he1, hsp0, hsp1]
    cases hu : u 0 <;> cases hab0 : ab 0 <;> cases hab1 : ab 1 <;>
      simp only [Bool.and_false, Bool.and_true,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, mul_neg] <;>
      first | (rw [← hsc]; ring) | ring
  simp_rw [hhAnd]
  let e1 : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← e1.symm.sum_comp, Fintype.sum_bool]
  have he0 : e1.symm false 0 = false := rfl
  have he1 : e1.symm true 0 = true := rfl
  have hx0' : (fun i : Fin 2 ↦ x (Fin.castAdd 1 i)) 0 = x 0 := rfl
  have hx1' : (fun i : Fin 2 ↦ x (Fin.castAdd 1 i)) 1 = x 1 := rfl
  simp only [xXor, Matrix.of_apply, splitBits_joinBits, Nat.cast_one, he0, he1, hx0', hx1']
  have hpow : twoRpow (-(1 : ℝ) / 4) * (twoRpow (1 / 2 : ℝ) * twoRpow (-1 / 4 : ℝ)) = 1 := by
    rw [twoRpow_add, twoRpow_add, show (-(1 : ℝ) / 4) + (1 / 2 + -1 / 4) = 0 by ring, twoRpow_zero]
  have hy_iff : y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) ↔
      y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = (x 2 ^^ (x 0 && x 1)) := by
    constructor
    · intro h
      exact ⟨by simpa [Function.update_apply] using congrFun h 0,
             by simpa [Function.update_apply] using congrFun h 1,
             by simpa [Function.update_apply] using congrFun h 2⟩
    · rintro ⟨h0, h1, h2⟩
      funext i
      fin_cases i
      · simpa [Function.update_apply] using h0
      · simpa [Function.update_apply] using h1
      · simpa [Function.update_apply] using h2
  simp only [hy_iff]
  have hfun : ∀ b : Bool,
      ((fun _ : Fin 1 ↦ y 2) = fun j : Fin 1 ↦ e1.symm b j ^^ x 2) ↔ y 2 = (x 2 ^^ b) := by
    intro b
    have hb : e1.symm b 0 = b := rfl
    simp [funext_iff, Fin.forall_fin_one, hb, Bool.xor_comm]
  simp only [hfun]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;>
    simp only [Bool.and_false, Bool.and_true,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, and_false, false_and,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, hpow]

end Papers.arxiv_2104_01043
