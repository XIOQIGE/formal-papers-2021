module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Liu, Chengqing Li, Qiao Hu,
   "Cryptanalyzing two image encryption algorithms based on a first-order time-delay system",
   arXiv:2109.11718, https://arxiv.org/abs/2109.11718, DOI:
   https://doi.org/10.1109/MMUL.2021.3114589. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2109_11718.Defs
public import Papers.arxiv_2109_11718.IEATD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chosen-Plaintext Attack on IEACD (`arXiv:2109.11718`, Section 4.2)

This module formalizes Section 4.2 (`main.tex:553-748`) of Sheng Liu, Chengqing Li, and
Qiao Hu, *"Cryptanalyzing two image encryption algorithms based on a first-order time-delay
system"* (`arXiv:2109.11718`), strictly under standard Lean axioms:

1. **Section 4.2.1 (`ssec:IEACD:recover-z`, `main.tex:560-700`)**:
   - Exact differential propagation through Round 1 (`eq:attack:first1` corrected, plus public
     counterexample to the literal `z'(i-1)` typo at `main.tex:573`; three-case `eq:attack:first2`,
     `main.tex:581-589`).
   - Master cipher-differential equations `eq:attack:diffb`, `eq:attack:diff1`, `eq:attack:diff2`
     (`main.tex:596-606`), `eq:hold`, `eq:hold2`, `eq:attack:diff2b`, and `eq:ub` (`main.tex:649`).
   - Candidate-set soundness and singleton recovery for `z'(b-1)`, `{z'(i)}_{i=0}^{b-2}`, and
     `{z'(i)}_{i=b+1}^{HW-1}`, covering both `b ≥ 2` and `b = 1`, and reconstruction of `Z`.
   - Exact analysis of the `b = 0` failure case (`main.tex:668-677`): non-identifiability from
     XOR alone and exact failure probability `1 / HW`.
   - Exact combinatorial counts (`256 / 65536 = 1 / 256` per pair, `1 / 256^{M_p}` across `M_p`
     independent pairs), success probabilities `P_s` and `P_z` with verified `0.993 < P_z < 0.9931`
     at `H = W = 256, M_p = 5, s = 40`, and `O(M_p · (HW)^2)` time complexity.
2. **Section 4.2.2 (`main.tex:701-722`)**:
   - Exact recovery of `I^*`, `{Y(j)}_{j=1}^{HW-1}`, `Y(0) = Y(N₀)`, `N₀` (via zero-ignoring KPA
     verification), and `C mod 256`.
   - Full IEACD equivalent-key decryption `ieacdDecryptEquiv` using `(N₀, C mod 256, Z, Y^L)` and
     proof of exact inversion `ieacdDecryptEquiv_ieacdEncrypt`.

## Main definitions

* `diffModAdd`: differential modular-addition term `I^*_{0⊕1⊕z'}(u(i-1))` (`main.tex:566`).
* `candPredAtB`, `candPredBeforeB`, `candSuccAfterB`: multi-pair candidate sets for `Z'`.
* `probSingleElemUnique`, `probRecoverZ`, `ieacdAttackOps`: `P_s`, `P_z`, and attack cost.
* `recoverIStar`, `recoverKeystreamPos`, `kpaVerifyN0IgnoreZero`, `recoverC`, `ieacdDecryptEquiv`:
  Section 4.2.2 key-recovery and equivalent-key decryption algorithms.

## Main results

* `ieacd_eq_attack_first1`, `ieacd_eq_attack_first1_literal_false`, `ieacd_eq_attack_first2_*`,
  `ieacd_eq_attack_diffb`, `ieacd_eq_attack_diff1`, `ieacd_eq_attack_diff2`, `ieacd_eq_ub`.
* `mem_candPredAtB`, `mem_candPredBeforeB`, `mem_candSuccAfterB`, `recoverZ_from_zPrime`.
* `b_zero_xor_insufficient_for_modAdd`, `card_bad_index_b_zero`.
* `card_modAdd_xor_eq`, `card_modAdd_xor_eq_multi`, `probRecoverZ_256_5_bounds`,
  `ieacdAttackOps_closed_form`.
* `recoverIStar_eq`, `recoverKeystreamPos_eq`, `kpaVerifyN0IgnoreZero_sound`, `recoverC_eq`,
  `ieacdDecryptEquiv_ieacdEncrypt`.
-/

public section

namespace Papers.arxiv_2109_11718

/-! ### Section 4.2.1: Differential propagation equations (`main.tex:555-658`) -/

/-- Differential modular-addition term
`I^*_{0⊕1⊕z'}(u(i-1)) = (I^*_0(u(i-1)) ⊞ z'(i)) ⊕ (I^*_1(u(i-1)) ⊞ z'(i))` (`main.tex:566`). -/
@[expose] public def diffModAdd {n : ℕ} (A₀ A₁ : Image n) (u z' : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k + 1 < n) : Pixel :=
  modAdd (A₀ (u ⟨k, Nat.lt_of_succ_lt hk⟩)) (z' ⟨k + 1, hk⟩).val ^^^
    modAdd (A₁ (u ⟨k, Nat.lt_of_succ_lt hk⟩)) (z' ⟨k + 1, hk⟩).val

/-- Corrected Equation `eq:attack:first1` (`main.tex:569-576`): for `k + 1 < n`, assuming
`Y₀ = Y₁`, `I₀, I₁` differ only at `a = z'(b)`:
`I^*_{0⊕1}(u(k+1)) = I^*_{0⊕1⊕z'}(u(k)) ⊕ (if k + 1 = b then I_{0⊕1}(z'(k+1)) else 0)`. -/
public theorem ieacd_eq_attack_first1 {n : ℕ} (hn : Even n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n))
    {I₀ I₁ : Image n} {a : Fin n}
    (hdiff : ∀ j : Fin n, j ≠ a → I₀ j = I₁ j)
    (hY : blockKeystream y (permuteStep1 z I₀) N₀ hN₀ =
          blockKeystream y (permuteStep1 z I₁) N₀ hN₀)
    {k : ℕ} (hk : k + 1 < n) :
    let u := crossoverPerm hn
    let z' := composedPerm hn z
    let b := z'.symm a
    let I₀ast := ieacdIStar hn y N₀ hN₀ C z I₀
    let I₁ast := ieacdIStar hn y N₀ hN₀ C z I₁
    xorImage I₀ast I₁ast (u ⟨k + 1, hk⟩) =
      diffModAdd I₀ast I₁ast u z' k hk ^^^
        if k + 1 = b.val then xorImage I₀ I₁ (z' ⟨k + 1, hk⟩) else 0 := by
  dsimp only
  have h0 := ieacd_eq_first_succ hn y N₀ hN₀ C z I₀ hk
  have h1 := ieacd_eq_first_succ hn y N₀ hN₀ C z I₁ hk
  change ieacdIStar hn y N₀ hN₀ C z I₀ (crossoverPerm hn ⟨k + 1, hk⟩) ^^^
    ieacdIStar hn y N₀ hN₀ C z I₁ (crossoverPerm hn ⟨k + 1, hk⟩) = _
  rw [h0, h1, hY]
  set p₀ := I₀ (composedPerm hn z ⟨k + 1, hk⟩)
  set p₁ := I₁ (composedPerm hn z ⟨k + 1, hk⟩)
  set yk := blockKeystream y (permuteStep1 z I₁) N₀ hN₀ (crossoverPerm hn ⟨k + 1, hk⟩)
  set m₀ := modAdd (ieacdIStar hn y N₀ hN₀ C z I₀ (crossoverPerm hn ⟨k, Nat.lt_of_succ_lt hk⟩))
    (composedPerm hn z ⟨k + 1, hk⟩).val
  set m₁ := modAdd (ieacdIStar hn y N₀ hN₀ C z I₁ (crossoverPerm hn ⟨k, Nat.lt_of_succ_lt hk⟩))
    (composedPerm hn z ⟨k + 1, hk⟩).val
  have halg : (p₀ ^^^ yk ^^^ m₀) ^^^ (p₁ ^^^ yk ^^^ m₁) = (m₀ ^^^ m₁) ^^^ (p₀ ^^^ p₁) := by
    calc
      (p₀ ^^^ yk ^^^ m₀) ^^^ (p₁ ^^^ yk ^^^ m₁)
        = (p₀ ^^^ m₀ ^^^ yk) ^^^ (p₁ ^^^ m₁ ^^^ yk) := by
          rw [BitVec.xor_assoc p₀ yk m₀, BitVec.xor_comm yk m₀, ← BitVec.xor_assoc p₀ m₀ yk,
            BitVec.xor_assoc p₁ yk m₁, BitVec.xor_comm yk m₁, ← BitVec.xor_assoc p₁ m₁ yk]
      _ = (p₀ ^^^ m₀) ^^^ (p₁ ^^^ m₁) := by
          rw [← BitVec.xor_assoc (p₀ ^^^ m₀ ^^^ yk) (p₁ ^^^ m₁) yk,
            BitVec.xor_comm (p₀ ^^^ m₀ ^^^ yk) (p₁ ^^^ m₁),
            ← BitVec.xor_assoc (p₁ ^^^ m₁) (p₀ ^^^ m₀) yk,
            BitVec.xor_assoc ((p₁ ^^^ m₁) ^^^ (p₀ ^^^ m₀)) yk yk,
            BitVec.xor_self, BitVec.xor_zero, BitVec.xor_comm]
      _ = (m₀ ^^^ m₁) ^^^ (p₀ ^^^ p₁) := by
          rw [BitVec.xor_assoc p₀ m₀ (p₁ ^^^ m₁), ← BitVec.xor_assoc m₀ p₁ m₁,
            BitVec.xor_comm m₀ p₁, BitVec.xor_assoc p₁ m₀ m₁,
            ← BitVec.xor_assoc p₀ p₁ (m₀ ^^^ m₁), BitVec.xor_comm (p₀ ^^^ p₁) (m₀ ^^^ m₁)]
  rw [halg]
  change (m₀ ^^^ m₁) ^^^ (p₀ ^^^ p₁) = (m₀ ^^^ m₁) ^^^ _
  by_cases hkb : k + 1 = ((composedPerm hn z).symm a).val
  · simp [hkb, xorImage_apply, p₀, p₁]
  · have hne : composedPerm hn z ⟨k + 1, hk⟩ ≠ a := by
      intro heq
      have hidx : (⟨k + 1, hk⟩ : Fin n) = (composedPerm hn z).symm a :=
        (Equiv.eq_symm_apply _).mpr heq
      exact hkb (congrArg Fin.val hidx)
    have hp : p₀ = p₁ := hdiff _ hne
    simp [hkb, hp]

/-- Equation `eq:attack:first2`, Case 1 (`main.tex:585`): for all `0 ≤ i < b`,
`I^*_0(u(i)) = I^*_1(u(i))`, i.e., `I^*_{0⊕1}(u(i)) = 0`. -/
public theorem ieacd_eq_attack_first2_lt {n : ℕ} (hn : Even n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n))
    {I₀ I₁ : Image n} {a : Fin n}
    (hdiff : ∀ j : Fin n, j ≠ a → I₀ j = I₁ j)
    (hY : blockKeystream y (permuteStep1 z I₀) N₀ hN₀ =
          blockKeystream y (permuteStep1 z I₁) N₀ hN₀)
    {i : Fin n} (hi : i.val < ((composedPerm hn z).symm a).val) :
    xorImage (ieacdIStar hn y N₀ hN₀ C z I₀) (ieacdIStar hn y N₀ hN₀ C z I₁)
      (crossoverPerm hn i) = 0 := by
  set u := crossoverPerm hn
  set z' := composedPerm hn z
  set b := z'.symm a
  have haux : ∀ k (hk : k < n), k < b.val →
      ieacdIStar hn y N₀ hN₀ C z I₀ (u ⟨k, hk⟩) =
        ieacdIStar hn y N₀ hN₀ C z I₁ (u ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk hlt
      rw [ieacd_eq_first_zero hn hk y N₀ hN₀ C z I₀,
        ieacd_eq_first_zero hn hk y N₀ hN₀ C z I₁, hY]
      have hne : z' ⟨0, hk⟩ ≠ a := by
        intro heq
        have hidx : (⟨0, hk⟩ : Fin n) = b := by simpa [b] using congrArg z'.symm heq
        have hval := congrArg Fin.val hidx
        dsimp at hval; omega
      rw [hdiff _ hne]
    | succ k' ih =>
      intro hk hlt
      have hprev := ih (Nat.lt_of_succ_lt hk) (by omega)
      rw [ieacd_eq_first_succ hn y N₀ hN₀ C z I₀ hk,
        ieacd_eq_first_succ hn y N₀ hN₀ C z I₁ hk, hY, hprev]
      have hne : z' ⟨k' + 1, hk⟩ ≠ a := by
        intro heq
        have hidx : (⟨k' + 1, hk⟩ : Fin n) = b := by simpa [b] using congrArg z'.symm heq
        have hval := congrArg Fin.val hidx
        dsimp at hval; omega
      rw [hdiff _ hne]
  have heq := haux i.val i.isLt hi
  simp [xorImage_apply, heq]

/-- Equation `eq:attack:first2`, Case 2 (`main.tex:586, 674`): at `i = b` (for EVERY `b : Fin n`,
including `b = 0`, `b = 1`, and `b > 1`), `I^*_{0⊕1}(u(b)) = I_{0⊕1}(z'(b)) = I_{0⊕1}(a)`. -/
public theorem ieacd_eq_attack_first2_eq {n : ℕ} (hn : Even n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n))
    {I₀ I₁ : Image n} {a : Fin n}
    (hdiff : ∀ j : Fin n, j ≠ a → I₀ j = I₁ j)
    (hY : blockKeystream y (permuteStep1 z I₀) N₀ hN₀ =
          blockKeystream y (permuteStep1 z I₁) N₀ hN₀) :
    let u := crossoverPerm hn
    let z' := composedPerm hn z
    let b := z'.symm a
    xorImage (ieacdIStar hn y N₀ hN₀ C z I₀) (ieacdIStar hn y N₀ hN₀ C z I₁) (u b) =
      xorImage I₀ I₁ (z' b) := by
  dsimp only
  set u := crossoverPerm hn
  set z' := composedPerm hn z
  set b := z'.symm a
  rcases Nat.eq_zero_or_pos b.val with hb0 | hbpos
  · have hb_eq : b = ⟨0, hb0 ▸ b.isLt⟩ := Fin.ext hb0
    rw [hb_eq]
    have h0 := ieacd_eq_first_zero hn (hb0 ▸ b.isLt) y N₀ hN₀ C z I₀
    have h1 := ieacd_eq_first_zero hn (hb0 ▸ b.isLt) y N₀ hN₀ C z I₁
    change ieacdIStar hn y N₀ hN₀ C z I₀ (u ⟨0, _⟩) ^^^
      ieacdIStar hn y N₀ hN₀ C z I₁ (u ⟨0, _⟩) = _
    rw [h0, h1, hY]
    set p₀ := I₀ (z' ⟨0, _⟩)
    set p₁ := I₁ (z' ⟨0, _⟩)
    set y0 := blockKeystream y (permuteStep1 z I₁) N₀ hN₀ (u ⟨0, _⟩)
    set m0 := modAdd (BitVec.ofNat 8 C) (z' ⟨0, _⟩).val
    change (p₀ ^^^ y0 ^^^ m0) ^^^ (p₁ ^^^ y0 ^^^ m0) = p₀ ^^^ p₁
    rw [BitVec.xor_assoc p₀ y0 m0, BitVec.xor_assoc p₁ y0 m0]
    set t := y0 ^^^ m0
    rw [← BitVec.xor_assoc (p₀ ^^^ t) p₁ t, BitVec.xor_comm (p₀ ^^^ t) p₁,
      ← BitVec.xor_assoc p₁ p₀ t, BitVec.xor_assoc (p₁ ^^^ p₀) t t,
      BitVec.xor_self, BitVec.xor_zero, BitVec.xor_comm]
  · have hpred_lt : b.val - 1 + 1 < n := by have := b.isLt; omega
    have hb_eq : b = ⟨b.val - 1 + 1, hpred_lt⟩ := Fin.ext (by dsimp only; omega)
    have hf1 := ieacd_eq_attack_first1 hn y N₀ hN₀ C z hdiff hY hpred_lt
    dsimp only at hf1
    have hprev_lt : (⟨b.val - 1, by have := b.isLt; omega⟩ : Fin n).val <
        ((composedPerm hn z).symm a).val := by
      change b.val - 1 < b.val
      omega
    have hprev_xor := ieacd_eq_attack_first2_lt hn y N₀ hN₀ C z hdiff hY hprev_lt
    have hprev_eq :
        ieacdIStar hn y N₀ hN₀ C z I₀ (u ⟨b.val - 1, by have := b.isLt; omega⟩) =
          ieacdIStar hn y N₀ hN₀ C z I₁ (u ⟨b.val - 1, by have := b.isLt; omega⟩) :=
      xor_eq_zero_iff.mp hprev_xor
    have hdm : diffModAdd (ieacdIStar hn y N₀ hN₀ C z I₀) (ieacdIStar hn y N₀ hN₀ C z I₁)
        u z' (b.val - 1) hpred_lt = 0 := by
      unfold diffModAdd
      rw [hprev_eq]
      exact BitVec.xor_self
    have hcond : b.val - 1 + 1 = b.val := by omega
    rw [hb_eq, hf1, hdm]
    simp [hcond, b, z']

/-- Equation `eq:attack:first2`, Case 3 (`main.tex:587`): for `b < k + 1 < n`,
`I^*_{0⊕1}(u(k+1)) = I^*_{0⊕1⊕z'}(u(k))`. -/
public theorem ieacd_eq_attack_first2_gt {n : ℕ} (hn : Even n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n))
    {I₀ I₁ : Image n} {a : Fin n}
    (hdiff : ∀ j : Fin n, j ≠ a → I₀ j = I₁ j)
    (hY : blockKeystream y (permuteStep1 z I₀) N₀ hN₀ =
          blockKeystream y (permuteStep1 z I₁) N₀ hN₀)
    {k : ℕ} (hk : k + 1 < n) (hgt : ((composedPerm hn z).symm a).val < k + 1) :
    let u := crossoverPerm hn
    let z' := composedPerm hn z
    let I₀ast := ieacdIStar hn y N₀ hN₀ C z I₀
    let I₁ast := ieacdIStar hn y N₀ hN₀ C z I₁
    xorImage I₀ast I₁ast (u ⟨k + 1, hk⟩) = diffModAdd I₀ast I₁ast u z' k hk := by
  dsimp only
  have hf1 := ieacd_eq_attack_first1 hn y N₀ hN₀ C z hdiff hY hk
  dsimp only at hf1
  have hne : k + 1 ≠ ((composedPerm hn z).symm a).val := by omega
  rw [hf1]
  simp only [hne, ↓reduceIte, xor_zero]

/-- Source note on `eq:attack:first1` (`main.tex:573`): the literal `i = b` branch in
`main.tex:573` prints `I_{0⊕1}(z'(i - 1))` instead of `I_{0⊕1}(z'(i))`. Whenever `b > 0` and
`I₀ a ≠ I₁ a`, `z'(b - 1) ≠ a`, so the literal RHS equals `0` whereas the LHS equals
`I_{0⊕1}(a) ≠ 0`. -/
public theorem ieacd_eq_attack_first1_literal_false {n : ℕ} (hn : Even n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n))
    {I₀ I₁ : Image n} {a : Fin n}
    (hdiff : ∀ j : Fin n, j ≠ a → I₀ j = I₁ j)
    (hne_a : I₀ a ≠ I₁ a)
    (hY : blockKeystream y (permuteStep1 z I₀) N₀ hN₀ =
          blockKeystream y (permuteStep1 z I₁) N₀ hN₀)
    (hb : 0 < ((composedPerm hn z).symm a).val) :
    let u := crossoverPerm hn
    let z' := composedPerm hn z
    let b := z'.symm a
    let I₀ast := ieacdIStar hn y N₀ hN₀ C z I₀
    let I₁ast := ieacdIStar hn y N₀ hN₀ C z I₁
    xorImage I₀ast I₁ast (u b) ≠
      diffModAdd I₀ast I₁ast u z' (b.val - 1) (by have := b.isLt; omega) ^^^
        xorImage I₀ I₁ (z' ⟨b.val - 1, by have := b.isLt; omega⟩) := by
  dsimp only
  set u := crossoverPerm hn
  set z' := composedPerm hn z
  set b := z'.symm a
  have hb_pos : 0 < b.val := hb
  have hlt_n : b.val - 1 + 1 < n := by have := b.isLt; omega
  have hlhs := ieacd_eq_attack_first2_eq hn y N₀ hN₀ C z hdiff hY
  dsimp only at hlhs
  have hprev_xor := ieacd_eq_attack_first2_lt hn y N₀ hN₀ C z hdiff hY
    (i := ⟨b.val - 1, by have := b.isLt; omega⟩) (by dsimp only [b, z']; omega)
  have hprev_eq :
      ieacdIStar hn y N₀ hN₀ C z I₀ (u ⟨b.val - 1, by have := b.isLt; omega⟩) =
        ieacdIStar hn y N₀ hN₀ C z I₁ (u ⟨b.val - 1, by have := b.isLt; omega⟩) :=
    xor_eq_zero_iff.mp hprev_xor
  have hdm : diffModAdd (ieacdIStar hn y N₀ hN₀ C z I₀) (ieacdIStar hn y N₀ hN₀ C z I₁)
      u z' (b.val - 1) hlt_n = 0 := by
    unfold diffModAdd
    rw [hprev_eq]
    exact BitVec.xor_self
  have hne_prev : z' ⟨b.val - 1, by have := b.isLt; omega⟩ ≠ a := by
    intro heq
    have hidx : (⟨b.val - 1, by have := b.isLt; omega⟩ : Fin n) = b := by
      simpa [b] using congrArg z'.symm heq
    have hv := congrArg Fin.val hidx
    dsimp at hv; omega
  have hxor_prev : xorImage I₀ I₁ (z' ⟨b.val - 1, by have := b.isLt; omega⟩) = 0 := by
    simp [xorImage_apply, hdiff _ hne_prev]
  rw [hlhs, hdm, hxor_prev, zero_xor]
  have hza : z' b = a := Equiv.apply_symm_apply z' a
  rw [hza]
  intro hzero
  exact hne_a (xor_eq_zero_iff.mp hzero)

/-- Master cipher-differential identity (`main.tex:591-594`): for all `0 < k + 1 < n`,
`I'_{0⊕1}(z'(k+1)) = (I'_0(z'(k)) ⊞ z'(k+1)) ⊕ (I'_1(z'(k)) ⊞ z'(k+1)) ⊕ I^*_{0⊕1}(u(k+1))`. -/
public theorem ieacd_cipher_diff_succ {n : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n)) (I₀ I₁ : Image n)
    {k : ℕ} (hk : k + 1 < n) :
    let z' := composedPerm hn z
    let u := crossoverPerm hn
    let I₀' := ieacdEncrypt hn hpos y N₀ hN₀ C z I₀
    let I₁' := ieacdEncrypt hn hpos y N₀ hN₀ C z I₁
    xorImage I₀' I₁' (z' ⟨k + 1, hk⟩) =
      (modAdd (I₀' (z' ⟨k, Nat.lt_of_succ_lt hk⟩)) (z' ⟨k + 1, hk⟩).val ^^^
        modAdd (I₁' (z' ⟨k, Nat.lt_of_succ_lt hk⟩)) (z' ⟨k + 1, hk⟩).val) ^^^
      xorImage (ieacdIStar hn y N₀ hN₀ C z I₀) (ieacdIStar hn y N₀ hN₀ C z I₁)
        (u ⟨k + 1, hk⟩) := by
  dsimp only
  have h0 := ieacd_eq_second_succ hn hpos y N₀ hN₀ C z I₀ hk
  have h1 := ieacd_eq_second_succ hn hpos y N₀ hN₀ C z I₁ hk
  change ieacdEncrypt hn hpos y N₀ hN₀ C z I₀ (composedPerm hn z ⟨k + 1, hk⟩) ^^^
    ieacdEncrypt hn hpos y N₀ hN₀ C z I₁ (composedPerm hn z ⟨k + 1, hk⟩) = _
  rw [h0, h1]
  set s₀ := ieacdIStar hn y N₀ hN₀ C z I₀ (crossoverPerm hn ⟨k + 1, hk⟩)
  set s₁ := ieacdIStar hn y N₀ hN₀ C z I₁ (crossoverPerm hn ⟨k + 1, hk⟩)
  set m₀ := modAdd (ieacdEncrypt hn hpos y N₀ hN₀ C z I₀
    (composedPerm hn z ⟨k, Nat.lt_of_succ_lt hk⟩)) (composedPerm hn z ⟨k + 1, hk⟩).val
  set m₁ := modAdd (ieacdEncrypt hn hpos y N₀ hN₀ C z I₁
    (composedPerm hn z ⟨k, Nat.lt_of_succ_lt hk⟩)) (composedPerm hn z ⟨k + 1, hk⟩).val
  change (s₀ ^^^ m₀) ^^^ (s₁ ^^^ m₁) = (m₀ ^^^ m₁) ^^^ (s₀ ^^^ s₁)
  rw [BitVec.xor_assoc s₀ m₀ (s₁ ^^^ m₁), ← BitVec.xor_assoc m₀ s₁ m₁,
    BitVec.xor_comm m₀ s₁, BitVec.xor_assoc s₁ m₀ m₁, ← BitVec.xor_assoc s₀ s₁ (m₀ ^^^ m₁),
    BitVec.xor_comm (s₀ ^^^ s₁) (m₀ ^^^ m₁)]

/-- Equation `eq:attack:diffb` / `eq:hold` (`main.tex:602, 614`): for `b > 0`,
`I'_{0⊕1}(a) = (I'_0(z'(b-1)) ⊞ a) ⊕ (I'_1(z'(b-1)) ⊞ a) ⊕ I_{0⊕1}(a)`. -/
public theorem ieacd_eq_attack_diffb {n : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n))
    {I₀ I₁ : Image n} {a : Fin n}
    (hdiff : ∀ j : Fin n, j ≠ a → I₀ j = I₁ j)
    (hY : blockKeystream y (permuteStep1 z I₀) N₀ hN₀ =
          blockKeystream y (permuteStep1 z I₁) N₀ hN₀)
    (hb : 0 < ((composedPerm hn z).symm a).val) :
    let z' := composedPerm hn z
    let b := z'.symm a
    let I₀' := ieacdEncrypt hn hpos y N₀ hN₀ C z I₀
    let I₁' := ieacdEncrypt hn hpos y N₀ hN₀ C z I₁
    xorImage I₀' I₁' a =
      (modAdd (I₀' (z' ⟨b.val - 1, by have := b.isLt; omega⟩)) a.val ^^^
        modAdd (I₁' (z' ⟨b.val - 1, by have := b.isLt; omega⟩)) a.val) ^^^
      xorImage I₀ I₁ a := by
  dsimp only
  set z' := composedPerm hn z
  set b := z'.symm a
  have hb_pos : 0 < b.val := hb
  have hk : b.val - 1 + 1 < n := by have := b.isLt; omega
  have hb_eq : (⟨b.val - 1 + 1, hk⟩ : Fin n) = b := Fin.ext (by dsimp only; omega)
  have hza : z' b = a := Equiv.apply_symm_apply z' a
  have hmain := ieacd_cipher_diff_succ hn hpos y N₀ hN₀ C z I₀ I₁ hk
  dsimp only at hmain
  rw [hb_eq, hza] at hmain
  have hf2 := ieacd_eq_attack_first2_eq hn y N₀ hN₀ C z hdiff hY
  dsimp only at hf2
  rw [hza] at hf2
  rw [hmain, hf2]

/-- Equation `eq:attack:diff1` / `eq:hold2` (`main.tex:603, 624-626`): for `0 < k + 1 < b`,
`I'_{0⊕1}(z'(k+1)) = (I'_0(z'(k)) ⊞ z'(k+1)) ⊕ (I'_1(z'(k)) ⊞ z'(k+1))`. -/
public theorem ieacd_eq_attack_diff1 {n : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n))
    {I₀ I₁ : Image n} {a : Fin n}
    (hdiff : ∀ j : Fin n, j ≠ a → I₀ j = I₁ j)
    (hY : blockKeystream y (permuteStep1 z I₀) N₀ hN₀ =
          blockKeystream y (permuteStep1 z I₁) N₀ hN₀)
    {k : ℕ} (hk : k + 1 < n) (hlt : k + 1 < ((composedPerm hn z).symm a).val) :
    let z' := composedPerm hn z
    let I₀' := ieacdEncrypt hn hpos y N₀ hN₀ C z I₀
    let I₁' := ieacdEncrypt hn hpos y N₀ hN₀ C z I₁
    xorImage I₀' I₁' (z' ⟨k + 1, hk⟩) =
      modAdd (I₀' (z' ⟨k, Nat.lt_of_succ_lt hk⟩)) (z' ⟨k + 1, hk⟩).val ^^^
        modAdd (I₁' (z' ⟨k, Nat.lt_of_succ_lt hk⟩)) (z' ⟨k + 1, hk⟩).val := by
  dsimp only
  have hmain := ieacd_cipher_diff_succ hn hpos y N₀ hN₀ C z I₀ I₁ hk
  dsimp only at hmain
  have hf2 := ieacd_eq_attack_first2_lt hn y N₀ hN₀ C z hdiff hY (i := ⟨k + 1, hk⟩) hlt
  rw [hmain, hf2, xor_zero]

/-- Equation `eq:attack:diff2` / `eq:attack:diff2b` (`main.tex:604, 642-645, 670-672`): for
`b < k + 1 < n` (including `b = 0, k = 0`),
`I'_{0⊕1}(z'(k+1)) = (I'_0(z'(k)) ⊞ z'(k+1)) ⊕ (I'_1(z'(k)) ⊞ z'(k+1)) ⊕ I^*_{0⊕1⊕z'}(u(k))`. -/
public theorem ieacd_eq_attack_diff2 {n : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n))
    {I₀ I₁ : Image n} {a : Fin n}
    (hdiff : ∀ j : Fin n, j ≠ a → I₀ j = I₁ j)
    (hY : blockKeystream y (permuteStep1 z I₀) N₀ hN₀ =
          blockKeystream y (permuteStep1 z I₁) N₀ hN₀)
    {k : ℕ} (hk : k + 1 < n) (hgt : ((composedPerm hn z).symm a).val < k + 1) :
    let z' := composedPerm hn z
    let u := crossoverPerm hn
    let I₀' := ieacdEncrypt hn hpos y N₀ hN₀ C z I₀
    let I₁' := ieacdEncrypt hn hpos y N₀ hN₀ C z I₁
    let I₀ast := ieacdIStar hn y N₀ hN₀ C z I₀
    let I₁ast := ieacdIStar hn y N₀ hN₀ C z I₁
    xorImage I₀' I₁' (z' ⟨k + 1, hk⟩) =
      (modAdd (I₀' (z' ⟨k, Nat.lt_of_succ_lt hk⟩)) (z' ⟨k + 1, hk⟩).val ^^^
        modAdd (I₁' (z' ⟨k, Nat.lt_of_succ_lt hk⟩)) (z' ⟨k + 1, hk⟩).val) ^^^
      diffModAdd I₀ast I₁ast u z' k hk := by
  dsimp only
  have hmain := ieacd_cipher_diff_succ hn hpos y N₀ hN₀ C z I₀ I₁ hk
  dsimp only at hmain
  have hf2 := ieacd_eq_attack_first2_gt hn y N₀ hN₀ C z hdiff hY hk hgt
  dsimp only at hf2
  rw [hmain, hf2]

/-- Equation `eq:ub` (`main.tex:649`): for every `k + 1 < n`, `I^*(u(k+1))` is directly
computable from the ciphertext `I'` and adjacent permutation entries `z'(k), z'(k+1)`. -/
public theorem ieacd_eq_ub {n : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n)
    {k : ℕ} (hk : k + 1 < n) :
    let z' := composedPerm hn z
    let I' := ieacdEncrypt hn hpos y N₀ hN₀ C z I
    ieacdIStar hn y N₀ hN₀ C z I (crossoverPerm hn ⟨k + 1, hk⟩) =
      I' (z' ⟨k + 1, hk⟩) ^^^
        modAdd (I' (z' ⟨k, Nat.lt_of_succ_lt hk⟩)) (z' ⟨k + 1, hk⟩).val := by
  dsimp only
  rw [ieacd_eq_second_succ hn hpos y N₀ hN₀ C z I hk]
  exact (xor_cancel_right _ _).symm

/-! ### Candidate-set soundness and reconstruction of `Z'` and `Z` (`main.tex:610-667`) -/

/-- Candidate set for `z'(b - 1)` from `M_p` chosen-plaintext/ciphertext pairs via Eq. `eq:hold`
(`main.tex:614-619`). -/
public def candPredAtB {n Mp : ℕ} (a : Fin n)
    (I₀ I₁ I₀' I₁' : Fin Mp → Image n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦
    j ≠ a ∧ ∀ m : Fin Mp,
      xorImage (I₀' m) (I₁' m) a =
        (modAdd (I₀' m j) a.val ^^^ modAdd (I₁' m j) a.val) ^^^ xorImage (I₀ m) (I₁ m) a

/-- Candidate set for `z'(k)` given `cur = z'(k + 1)` (`0 < k + 1 < b`) via Eq. `eq:attack:diff1`
/ `eq:hold2` (`main.tex:624-632`). -/
public def candPredBeforeB {n Mp : ℕ} (cur : Fin n)
    (I₀' I₁' : Fin Mp → Image n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦
    j ≠ cur ∧ ∀ m : Fin Mp,
      xorImage (I₀' m) (I₁' m) cur = modAdd (I₀' m j) cur.val ^^^ modAdd (I₁' m j) cur.val

/-- Candidate set for `z'(k + 1)` given `prev = z'(k - 1)` and `cur = z'(k)` (`k ≥ b ≥ 1`) via
Eq. `eq:ub` and Eq. `eq:attack:diff2` (`main.tex:639-657`). -/
public def candSuccAfterB {n Mp : ℕ} (prev cur : Fin n)
    (I₀' I₁' : Fin Mp → Image n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦
    j ≠ cur ∧ ∀ m : Fin Mp,
      let s₀ := I₀' m cur ^^^ modAdd (I₀' m prev) cur.val
      let s₁ := I₁' m cur ^^^ modAdd (I₁' m prev) cur.val
      xorImage (I₀' m) (I₁' m) j =
        (modAdd (I₀' m cur) j.val ^^^ modAdd (I₁' m cur) j.val) ^^^
          (modAdd s₀ j.val ^^^ modAdd s₁ j.val)

/-- Soundness for `z'(b - 1)` (`main.tex:614-619`): the true predecessor `z'(b - 1)` always
belongs to `candPredAtB`; hence when the intersection has cardinality `1`, it uniquely determines
`z'(b - 1)`. -/
public theorem mem_candPredAtB {n Mp : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n))
    {I₀ I₁ : Fin Mp → Image n} {a : Fin n}
    (hdiff : ∀ m j, j ≠ a → I₀ m j = I₁ m j)
    (hY : ∀ m, blockKeystream y (permuteStep1 z (I₀ m)) N₀ hN₀ =
               blockKeystream y (permuteStep1 z (I₁ m)) N₀ hN₀)
    (hb : 0 < ((composedPerm hn z).symm a).val) :
    let z' := composedPerm hn z
    let b := z'.symm a
    z' ⟨b.val - 1, by have := b.isLt; omega⟩ ∈
      candPredAtB a I₀ I₁
        (fun m ↦ ieacdEncrypt hn hpos y N₀ hN₀ C z (I₀ m))
        (fun m ↦ ieacdEncrypt hn hpos y N₀ hN₀ C z (I₁ m)) := by
  dsimp only
  set z' := composedPerm hn z
  set b := z'.symm a
  have hb_pos : 0 < b.val := hb
  unfold candPredAtB
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro heq
    have hidx : (⟨b.val - 1, by have := b.isLt; omega⟩ : Fin n) = b :=
      (Equiv.eq_symm_apply z').mpr heq
    have hv := congrArg Fin.val hidx
    dsimp at hv; omega
  · intro m
    exact ieacd_eq_attack_diffb hn hpos y N₀ hN₀ C z (hdiff m) (hY m) hb

/-- Soundness for `{z'(i)}_{i=0}^{b-2}` (`main.tex:621-635`): the true predecessor `z'(k)`
always belongs to `candPredBeforeB (z'(k + 1))`. -/
public theorem mem_candPredBeforeB {n Mp : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n))
    {I₀ I₁ : Fin Mp → Image n} {a : Fin n}
    (hdiff : ∀ m j, j ≠ a → I₀ m j = I₁ m j)
    (hY : ∀ m, blockKeystream y (permuteStep1 z (I₀ m)) N₀ hN₀ =
               blockKeystream y (permuteStep1 z (I₁ m)) N₀ hN₀)
    {k : ℕ} (hk : k + 1 < n) (hlt : k + 1 < ((composedPerm hn z).symm a).val) :
    let z' := composedPerm hn z
    z' ⟨k, Nat.lt_of_succ_lt hk⟩ ∈
      candPredBeforeB (z' ⟨k + 1, hk⟩)
        (fun m ↦ ieacdEncrypt hn hpos y N₀ hN₀ C z (I₀ m))
        (fun m ↦ ieacdEncrypt hn hpos y N₀ hN₀ C z (I₁ m)) := by
  intro z'
  unfold candPredBeforeB
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro heq
    have hv := congrArg Fin.val (z'.injective heq)
    dsimp at hv; omega
  · intro m
    exact ieacd_eq_attack_diff1 hn hpos y N₀ hN₀ C z (hdiff m) (hY m) hk hlt

/-- Soundness for `{z'(i)}_{i=b+1}^{HW-1}` (`main.tex:637-657`, covering both `b ≥ 2` and
`b = 1` at `main.tex:666`): the true successor `z'(k + 1)` always belongs to
`candSuccAfterB (z'(k - 1)) (z'(k))` for every `1 ≤ b ≤ k` with `k + 1 < n`. -/
public theorem mem_candSuccAfterB {n Mp : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n))
    {I₀ I₁ : Fin Mp → Image n} {a : Fin n}
    (hdiff : ∀ m j, j ≠ a → I₀ m j = I₁ m j)
    (hY : ∀ m, blockKeystream y (permuteStep1 z (I₀ m)) N₀ hN₀ =
               blockKeystream y (permuteStep1 z (I₁ m)) N₀ hN₀)
    {k : ℕ} (hk1 : 0 < k) (hk : k + 1 < n) (hge : ((composedPerm hn z).symm a).val ≤ k) :
    let z' := composedPerm hn z
    z' ⟨k + 1, hk⟩ ∈
      candSuccAfterB (z' ⟨k - 1, by omega⟩) (z' ⟨k, Nat.lt_of_succ_lt hk⟩)
        (fun m ↦ ieacdEncrypt hn hpos y N₀ hN₀ C z (I₀ m))
        (fun m ↦ ieacdEncrypt hn hpos y N₀ hN₀ C z (I₁ m)) := by
  intro z'
  unfold candSuccAfterB
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro heq
    have hv := congrArg Fin.val (z'.injective heq)
    dsimp at hv; omega
  · intro m
    dsimp only
    have hk_pred : k - 1 + 1 < n := by omega
    have hk_eq : (⟨k - 1 + 1, hk_pred⟩ : Fin n) = ⟨k, Nat.lt_of_succ_lt hk⟩ :=
      Fin.ext (by dsimp only; omega)
    have hs0 := ieacd_eq_ub hn hpos y N₀ hN₀ C z (I₀ m) hk_pred
    have hs1 := ieacd_eq_ub hn hpos y N₀ hN₀ C z (I₁ m) hk_pred
    dsimp only at hs0 hs1
    rw [hk_eq] at hs0 hs1
    rw [← hs0, ← hs1]
    exact ieacd_eq_attack_diff2 hn hpos y N₀ hN₀ C z (hdiff m) (hY m) hk (by omega)

/-- Singleton extraction principle (`main.tex:619`): if a true element `x` belongs to a candidate
set `S` and `S.card = 1`, then `S = {x}` (so every member of `S` equals `x`). -/
public theorem eq_of_mem_of_card_eq_one {α : Type*} {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (hcard : S.card = 1) : y = x := by
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard
  have hxw : x = w := Finset.mem_singleton.mp hx
  have hyw : y = w := Finset.mem_singleton.mp hy
  rw [hyw, hxw]

/-- Reconstructing `Z` from `Z'` (`main.tex:662`): once `z' = composedPerm hn z` is recovered,
`z = (crossoverPerm hn).symm.trans z'` restores `z` identically. -/
public theorem recoverZ_from_zPrime {n : ℕ} (hn : Even n) (z : Equiv.Perm (Fin n)) :
    (crossoverPerm hn).symm.trans (composedPerm hn z) = z := by
  ext i
  simp [composedPerm_apply]

/-! ### Special case `b = 0` (`main.tex:668-677`) -/

/-- Non-identifiability at `b = 0` (`main.tex:674-675`): knowing only the XOR
`I^*_0(u(0)) ⊕ I^*_1(u(0)) = d` does NOT determine `(I^*_0(u(0)) ⊞ z'(1)) ⊕ (I^*_1(u(0)) ⊞ z'(1))`
because modulo-256 addition does not distribute over bitwise XOR. -/
public theorem b_zero_xor_insufficient_for_modAdd :
    ∃ x₀ x₁ y₀ y₁ : Pixel,
      x₀ ^^^ x₁ = (1 : Pixel) ∧
      y₀ ^^^ y₁ = (1 : Pixel) ∧
      modAdd x₀ 1 ^^^ modAdd x₁ 1 ≠ modAdd y₀ 1 ^^^ modAdd y₁ 1 := by
  refine ⟨0, 1, 2, 3, by decide, by decide, by decide⟩

/-- Probability of the failure case `b = 0` under a uniformly chosen index `a ∈ Fin n`
(`main.tex:676`): exactly `1` of the `n` indices has `(z')⁻¹(a) = 0`, giving probability `1 / n`
(and `1.52 × 10^{-5} < 1 / 65536 < 1.53 × 10^{-5}` at `H = W = 256`). -/
public theorem card_bad_index_b_zero {n : ℕ} (hpos : 0 < n) (z' : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun a : Fin n ↦ z'.symm a = ⟨0, hpos⟩)).card = 1 := by
  have hEq : Finset.univ.filter (fun a : Fin n ↦ z'.symm a = ⟨0, hpos⟩) =
      {z' ⟨0, hpos⟩} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact z'.symm_apply_eq
  rw [hEq, Finset.card_singleton]

/-- Numerical check at `H = W = 256` (`main.tex:676`): `1 / 65536 ∈ (1.52e-5, 1.53e-5)`. -/
public theorem bad_index_prob_256_bounds :
    (1.52e-5 : ℝ) < (1 : ℝ) / (256 * 256) ∧ (1 : ℝ) / (256 * 256) < (1.53e-5 : ℝ) := by
  norm_num

/-! ### Exact combinatorial counting, `P_s`, `P_z`, and `O(M_p · (HW)^2)` (`main.tex:686-699`) -/

/-- Exact 256-of-65536 counting theorem for Eq. `eq:attack:diff1` (`main.tex:686-687`):
for EVERY shift byte `k` and target byte `t`, among all `65536` pairs `(x, y) ∈ Pixel × Pixel`,
exactly `256` satisfy `(x + k) ⊕ (y + k) = t`. -/
public theorem card_modAdd_xor_eq (k t : Pixel) :
    Fintype.card (Pixel × Pixel) = 65536 ∧
    (Finset.univ.filter (fun p : Pixel × Pixel ↦ (p.1 + k) ^^^ (p.2 + k) = t)).card = 256 := by
  have htot : Fintype.card (Pixel × Pixel) = 65536 := by
    rw [Fintype.card_prod]
    have h8 : Fintype.card Pixel = 256 := by
      simpa using Fintype.card_congr (BitVec.equivFin (m := 8)).toEquiv
    rw [h8]
  refine ⟨htot, ?_⟩
  let f : Pixel → Pixel × Pixel := fun x ↦ (x, ((x + k) ^^^ t) - k)
  have himg : Finset.univ.filter (fun p : Pixel × Pixel ↦ (p.1 + k) ^^^ (p.2 + k) = t) =
      Finset.univ.image f := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨x, ?_⟩
      dsimp only [f]
      rw [Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      have hyk : y + k = (x + k) ^^^ t := (xor_eq_iff_right_eq (x + k) (y + k) t).mp h
      rw [← hyk, add_sub_cancel_right]
    · rintro ⟨x', hx'⟩
      have h1 : x' = x := congrArg Prod.fst hx'
      have h2 : ((x' + k) ^^^ t) - k = y := congrArg Prod.snd hx'
      subst h1
      rw [← h2, sub_add_cancel, xor_cancel_left]
  rw [himg, Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ congrArg Prod.fst h), Finset.card_univ]
  simpa using Fintype.card_congr (BitVec.equivFin (m := 8)).toEquiv

/-- Same exact `256`-of-`65536` solution count for Eq. `eq:attack:diffb` (`main.tex:690`). -/
public theorem card_eq_diffb_solutions (k d t : Pixel) :
    (Finset.univ.filter (fun p : Pixel × Pixel ↦ ((p.1 + k) ^^^ (p.2 + k)) ^^^ d = t)).card =
      256 := by
  have hEq :
      Finset.univ.filter (fun p : Pixel × Pixel ↦ ((p.1 + k) ^^^ (p.2 + k)) ^^^ d = t) =
      Finset.univ.filter (fun p : Pixel × Pixel ↦ (p.1 + k) ^^^ (p.2 + k) = t ^^^ d) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact xor_eq_iff_left_eq _ d t
  rw [hEq]
  exact (card_modAdd_xor_eq k (t ^^^ d)).2

/-- Same exact `256`-of-`65536` solution count for Eq. `eq:attack:diff2` (`main.tex:690`). -/
public theorem card_eq_diff2_solutions (rhs : Pixel) :
    (Finset.univ.filter (fun p : Pixel × Pixel ↦ p.1 ^^^ p.2 = rhs)).card = 256 := by
  simpa using (card_modAdd_xor_eq 0 rhs).2

/-- Exact false-positive count across `M_p` independent uniform cipher-image pairs
(`main.tex:688-689`): exactly `256 ^ M_p` tuples out of `65536 ^ M_p` pass all `M_p` checks,
yielding false-positive probability `1 / 256 ^ M_p`. -/
public theorem card_modAdd_xor_eq_multi (Mp : ℕ) (k t : Fin Mp → Pixel) :
    let S := Finset.univ.filter (fun P : Fin Mp → Pixel × Pixel ↦
      ∀ m : Fin Mp, ((P m).1 + k m) ^^^ ((P m).2 + k m) = t m)
    S.card = 256 ^ Mp ∧
    Fintype.card (Fin Mp → Pixel × Pixel) = 65536 ^ Mp ∧
    (S.card : ℝ) / (Fintype.card (Fin Mp → Pixel × Pixel) : ℝ) = 1 / (256 : ℝ) ^ Mp := by
  intro S
  have hpi : S = Fintype.piFinset (fun m : Fin Mp ↦
      Finset.univ.filter (fun p : Pixel × Pixel ↦ (p.1 + k m) ^^^ (p.2 + k m) = t m)) := by
    ext P
    simp [S, Fintype.mem_piFinset]
  have hcardS : S.card = 256 ^ Mp := by
    rw [hpi, Fintype.card_piFinset]
    have hfactor : ∀ m : Fin Mp,
        (Finset.univ.filter (fun p : Pixel × Pixel ↦ (p.1 + k m) ^^^ (p.2 + k m) = t m)).card =
          256 := fun m ↦ (card_modAdd_xor_eq (k m) (t m)).2
    simp only [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcardTot : Fintype.card (Fin Mp → Pixel × Pixel) = 65536 ^ Mp := by
    rw [Fintype.card_fun, (card_modAdd_xor_eq 0 0).1, Fintype.card_fin]
  refine ⟨hcardS, hcardTot, ?_⟩
  rw [hcardS, hcardTot]
  push_cast
  have h65536 : (65536 : ℝ) = 256 * 256 := by norm_num
  rw [h65536, mul_pow]
  have hne : (256 : ℝ) ^ Mp ≠ 0 := by positivity
  field_simp [hne]

/-- Probability `P_s = (1 - 1 / 256^{M_p})^{HW - 2}` that a single element has a unique candidate
(`main.tex:693`). -/
public noncomputable def probSingleElemUnique (n Mp : ℕ) : ℝ :=
  (1 - (1 : ℝ) / (256 : ℝ) ^ Mp) ^ (n - 2)

/-- Overall probability `P_z = (1 - 1 / HW) * (1 - P_c)^{M_p} * P_s^{HW}` of exact `Z'` recovery
(`main.tex:696`). -/
public noncomputable def probRecoverZ (n Mp : ℕ) (Pc : ℝ) : ℝ :=
  (1 - 1 / (n : ℝ)) * (1 - Pc) ^ Mp * (probSingleElemUnique n Mp) ^ n

/-- Elementary Bernoulli lower bound: `1 - k * x ≤ (1 - x)^k` for `x ≤ 1`. -/
private theorem one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have hquad : 1 - ((m + 1 : ℕ) : ℝ) * x ≤ (1 - (m : ℝ) * x) * (1 - x) := by
      push_cast
      have hmx2 : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
      nlinarith
    exact le_trans hquad hmul

/-- Elementary upper bound: `(1 - x)^k * (1 + k * x) ≤ 1` for `0 ≤ x ≤ 1`. -/
private theorem pow_one_sub_mul_one_add_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k * (1 + (k : ℝ) * x) ≤ 1 := by
  have h1 : 1 + (k : ℝ) * x ≤ (1 + x) ^ k := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hmul : (1 + (m : ℝ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hquad : 1 + ((m + 1 : ℕ) : ℝ) * x ≤ (1 + (m : ℝ) * x) * (1 + x) := by
        push_cast
        have hmx2 : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
        nlinarith
      exact le_trans hquad hmul
  have hnonneg : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith) k
  calc
    (1 - x) ^ k * (1 + (k : ℝ) * x)
      ≤ (1 - x) ^ k * (1 + x) ^ k := mul_le_mul_of_nonneg_left h1 hnonneg
    _ = ((1 - x) * (1 + x)) ^ k := (mul_pow _ _ _).symm
    _ = (1 - x ^ 2) ^ k := by ring
    _ ≤ 1 ^ k := pow_le_pow_left₀ (by nlinarith) (by nlinarith) k
    _ = 1 := one_pow k

/-- Verified numerical success probability at `H = W = 256`, `M_p = 5`, `s = 40` (`main.tex:697`):
`0.993 < P_z < 0.9931` (matching the paper's `P_z ≈ 0.993`). -/
public theorem probRecoverZ_256_5_bounds :
    (0.993 : ℝ) < probRecoverZ (256 * 256) 5 ((40 : ℝ) / (256 * 256)) ∧
    probRecoverZ (256 * 256) 5 ((40 : ℝ) / (256 * 256)) < (0.9931 : ℝ) := by
  unfold probRecoverZ probSingleElemUnique
  rw [← pow_mul]
  set x : ℝ := (1 : ℝ) / (256 : ℝ) ^ (5 : ℕ)
  set M : ℕ := (256 * 256 - 2) * (256 * 256)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by norm_num [x]
  have hlow_ps : 1 - (M : ℝ) * x ≤ (1 - x) ^ M := one_sub_mul_le_pow hx1 M
  have hup_ps : (1 - x) ^ M ≤ 1 / (1 + (M : ℝ) * x) := by
    have hpos : 0 < 1 + (M : ℝ) * x := by positivity
    rw [le_div_iff₀ hpos]
    exact pow_one_sub_mul_one_add_le_one hx0 hx1 M
  have hA_pos : 0 < (1 - 1 / ((256 * 256 : ℕ) : ℝ)) *
      (1 - (40 : ℝ) / (256 * 256)) ^ (5 : ℕ) := by norm_num
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlow_ps (le_of_lt hA_pos)
    have hnum : (0.993 : ℝ) <
        (1 - 1 / ((256 * 256 : ℕ) : ℝ)) * (1 - (40 : ℝ) / (256 * 256)) ^ (5 : ℕ) *
          (1 - (M : ℝ) * x) := by norm_num [M, x]
    exact lt_of_lt_of_le hnum hmul
  · have hmul := mul_le_mul_of_nonneg_left hup_ps (le_of_lt hA_pos)
    have hnum :
        (1 - 1 / ((256 * 256 : ℕ) : ℝ)) * (1 - (40 : ℝ) / (256 * 256)) ^ (5 : ℕ) *
          (1 / (1 + (M : ℝ) * x)) < (0.9931 : ℝ) := by norm_num [M, x]
    exact lt_of_le_of_lt hmul hnum

/-- Exact equation-check operation count across the `n - 1` neighbor-recovery steps with
candidate pruning across `M_p` pairs (`main.tex:699`). -/
@[expose] public def ieacdAttackOps (n Mp : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n - 1), Mp * (n - 1 - k)

/-- Exact closed-form complexity `2 * ieacdAttackOps n Mp = Mp * n * (n - 1)` and upper bound
`ieacdAttackOps n Mp ≤ Mp * n ^ 2`, establishing `O(M_p · (HW)^2)` time complexity
(`main.tex:699`). -/
public theorem ieacdAttackOps_closed_form (n Mp : ℕ) :
    2 * ieacdAttackOps n Mp = Mp * n * (n - 1) ∧ ieacdAttackOps n Mp ≤ Mp * n ^ 2 := by
  have hcf : 2 * ieacdAttackOps n Mp = Mp * n * (n - 1) := by
    unfold ieacdAttackOps
    induction n with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        rw [Finset.sum_range_succ']
        have hstep : ∀ k ∈ Finset.range r, Mp * (r + 1 - (k + 1)) = Mp * (r - k) := by
          intro k _; congr 1; omega
        rw [Finset.sum_congr rfl hstep]
        have h0 : r + 1 - 0 = r + 1 := by omega
        rw [h0]
        nlinarith
  refine ⟨hcf, ?_⟩
  have hle : Mp * n * (n - 1) ≤ 2 * (Mp * n ^ 2) := by
    have hn : n - 1 ≤ n := Nat.sub_le n 1
    have hmul : Mp * n * (n - 1) ≤ Mp * n * n := Nat.mul_le_mul_left _ hn
    have hsq : Mp * n * n = Mp * n ^ 2 := by ring
    omega
  omega

/-! ### Section 4.2.2: Recovery of `I^*`, `Y`, `N₀`, `C`, and decryption (`main.tex:701-722`) -/

/-- Recover `I^*` completely from `Z` and cipher-image `I'` (`eq:ub` at `main.tex:649` for
`i > 0`, and `main.tex:706` for `i = 0`). Requires `n ≥ 2` so `n - 1 > 0`. -/
@[expose] public def recoverIStar {n : ℕ} (hn : Even n) (h2 : 2 ≤ n)
    (z : Equiv.Perm (Fin n)) (I' : Image n) : Image n :=
  let u := crossoverPerm hn
  let z' := composedPerm hn z
  fun j ↦
    let idx := u.symm j
    if h0 : idx.val = 0 then
      let lastIStar :=
        I' (z' ⟨n - 1, by omega⟩) ^^^
          modAdd (I' (z' ⟨n - 2, by omega⟩)) (z' ⟨n - 1, by omega⟩).val
      I' (z' ⟨0, by omega⟩) ^^^ modAdd lastIStar (z' ⟨0, by omega⟩).val
    else
      I' (z' idx) ^^^ modAdd (I' (z' ⟨idx.val - 1, by omega⟩)) (z' idx).val

/-- Exactness of `recoverIStar` (`main.tex:649, 704-707`): recovers 100% of `ieacdIStar`. -/
public theorem recoverIStar_eq {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n) :
    recoverIStar hn h2 z (ieacdEncrypt hn (by omega) y N₀ hN₀ C z I) =
      ieacdIStar hn y N₀ hN₀ C z I := by
  funext j
  set u := crossoverPerm hn
  set z' := composedPerm hn z
  set idx := u.symm j
  have hj : j = u idx := (u.apply_symm_apply j).symm
  unfold recoverIStar
  dsimp only
  change (if h0 : idx.val = 0 then _ else _) = _
  by_cases h0 : idx.val = 0
  · simp only [h0, dite_true]
    have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext h0
    have hlast_k : n - 2 + 1 < n := by omega
    have hlast_eq : (⟨n - 2 + 1, hlast_k⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hlast := ieacd_eq_ub hn (by omega) y N₀ hN₀ C z I hlast_k
    dsimp only at hlast
    rw [hlast_eq] at hlast
    rw [← hlast, hj, hidx0, ieacd_eq_second_zero hn (by omega) y N₀ hN₀ C z I]
    exact xor_cancel_right _ _
  · simp only [h0, dite_false]
    have hk : idx.val - 1 + 1 < n := by have := idx.isLt; omega
    have hidx_eq : (⟨idx.val - 1 + 1, hk⟩ : Fin n) = idx := Fin.ext (by dsimp only; omega)
    have hub := ieacd_eq_ub hn (by omega) y N₀ hN₀ C z I hk
    dsimp only at hub
    rw [hidx_eq] at hub
    rw [hj, hub]
    simp [u]

/-- Recover `{Y(j)}_{j=1}^{HW-1}` from `(Z, I, I')` (`main.tex:708-712`). At `j = 0`, places `0`
as placeholder (subsequently filled by `Y(0) = Y(N₀)` at `main.tex:713`). -/
@[expose] public def recoverKeystreamPos {n : ℕ} (hn : Even n) (h2 : 2 ≤ n)
    (z : Equiv.Perm (Fin n)) (I I' : Image n) : Image n :=
  let u := crossoverPerm hn
  let z' := composedPerm hn z
  let Iast := recoverIStar hn h2 z I'
  fun j ↦
    let idx := u.symm j
    if h0 : idx.val = 0 then
      0
    else
      Iast j ^^^ I (z' idx) ^^^
        modAdd (Iast (u ⟨idx.val - 1, by omega⟩)) (z' idx).val

/-- Exact recovery of every nonzero-index entry of `Y` (`main.tex:708-712`): for EVERY `j : Fin n`
with `j.val ≠ 0`, `recoverKeystreamPos hn h2 z I I' j = Y(j)`. -/
public theorem recoverKeystreamPos_eq {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n)
    {j : Fin n} (hj0 : j.val ≠ 0) :
    recoverKeystreamPos hn h2 z I (ieacdEncrypt hn (by omega) y N₀ hN₀ C z I) j =
      blockKeystream y (permuteStep1 z I) N₀ hN₀ j := by
  set u := crossoverPerm hn
  set z' := composedPerm hn z
  set idx := u.symm j
  have hne0 : idx.val ≠ 0 := by
    intro h0
    have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext h0
    have hj_eq : j = u ⟨0, by omega⟩ := by rw [← hidx0]; exact (u.apply_symm_apply j).symm
    rw [crossoverPerm_zero hn (by omega)] at hj_eq
    exact hj0 (congrArg Fin.val hj_eq)
  unfold recoverKeystreamPos
  dsimp only
  change (if h0 : idx.val = 0 then _ else _) = _
  simp only [hne0, dite_false, recoverIStar_eq]
  have hk : idx.val - 1 + 1 < n := by have := idx.isLt; omega
  have hidx_eq : (⟨idx.val - 1 + 1, hk⟩ : Fin n) = idx := Fin.ext (by dsimp only; omega)
  have hj_eq : j = u idx := (u.apply_symm_apply j).symm
  have hf := ieacd_eq_first_succ hn y N₀ hN₀ C z I hk
  rw [hidx_eq, ← hj_eq] at hf
  rw [hf]
  set p := I (z' idx)
  set yj := blockKeystream y (permuteStep1 z I) N₀ hN₀ j
  set m := modAdd (ieacdIStar hn y N₀ hN₀ C z I (u ⟨idx.val - 1, by omega⟩)) (z' idx).val
  change (p ^^^ yj ^^^ m) ^^^ p ^^^ m = yj
  rw [BitVec.xor_comm (p ^^^ yj ^^^ m) p, ← BitVec.xor_assoc p (p ^^^ yj) m,
    xor_cancel_left, xor_cancel_right]

/-- Keystream identity `Y(0) = Y(N₀)` whenever `0 < N₀ < n` (`main.tex:713`): both indices are
position `0` of their respective blocks (`Y^(0)(0) = y(0) = Y^(1)(0)`). -/
public theorem blockKeystream_zero_eq_at_N0 (y : ℕ → Pixel) {n : ℕ} (I : Image n)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hlt : N₀ < n) :
    blockKeystream y I N₀ hN₀ ⟨0, by omega⟩ = blockKeystream y I N₀ hN₀ ⟨N₀, hlt⟩ := by
  have hstep : 0 + N₀ < n := by omega
  have hEq := partitionAux_of_step I (pos := 0) (len := N₀) hN₀ hstep
  have hne1 := (partitionAux_ne_nil_iff I (0 + N₀) (N₀ + blockMeanFloor I 0 N₀) (by omega)).mpr
    hstep
  have hk0 : 0 < (blockLengths I N₀ hN₀).length := by
    rw [blockLengths_eq_partitionAux, hEq]; simp
  have hi0 : 0 < (blockLengths I N₀ hN₀)[0] := by
    simpa [blockLengths_eq_partitionAux, hEq] using hN₀
  have hk1 : 1 < (blockLengths I N₀ hN₀).length := by
    rw [blockLengths_eq_partitionAux, hEq, List.length_cons]
    exact Nat.succ_lt_succ (List.length_pos_of_ne_nil hne1)
  have hi1 : 0 < (blockLengths I N₀ hN₀)[1] :=
    blockLengths_pos I N₀ hN₀ _ (List.getElem_mem hk1)
  have h0 := blockKeystream_prefixSum_add y I N₀ hN₀ hk0 hi0 (by simp; omega)
  have h1 := blockKeystream_prefixSum_add y I N₀ hN₀ hk1 hi1
    (by simp [blockLengths_eq_partitionAux, hEq]; omega)
  have hsum0 : ((blockLengths I N₀ hN₀).take 0).sum + 0 = 0 := by simp
  have hsum1 : ((blockLengths I N₀ hN₀).take 1).sum + 0 = N₀ := by
    simp [blockLengths_eq_partitionAux, hEq]
  have hf0 : (⟨((blockLengths I N₀ hN₀).take 0).sum + 0, by simp; omega⟩ : Fin n) =
      ⟨0, by omega⟩ := Fin.ext hsum0
  have hf1 : (⟨((blockLengths I N₀ hN₀).take 1).sum + 0,
      by simp [blockLengths_eq_partitionAux, hEq]; omega⟩ : Fin n) = ⟨N₀, hlt⟩ := Fin.ext hsum1
  rw [hf0] at h0
  rw [hf1] at h1
  rw [h0, h1]

/-- Modified Step-2a check ignoring index `0` (`main.tex:713`): checks `Y(i) = Y(j + i)` for
`i = 1, ..., j - 1`. -/
@[expose] public def sliceMatchesNextIgnoreZero {n : ℕ} (Y : Image n) (j : ℕ) : Bool :=
  (List.range (j - 1)).all fun r ↦
    let i := r + 1
    if h₂ : j + i < n then
      decide (Y ⟨i, by omega⟩ = Y ⟨j + i, h₂⟩)
    else
      false

/-- Modified KPA verifier for `N₀` ignoring the unrecovered entry `Y(0)` (`main.tex:713`). -/
@[expose] public def kpaVerifyN0IgnoreZero {n : ℕ} (I Y : Image n) (j : ℕ) : Bool :=
  if hj : 0 < j ∧ 2 * j ≤ n then
    if sliceMatchesNextIgnoreZero Y j then
      kpaVerifyLoop I Y j (j + blockMeanFloor I 0 j) (by omega)
    else
      false
  else
    false

/-- Soundness of zero-ignoring `N₀` verification on IEACD (`main.tex:713`): on `I^⋆` and the
recovered partial keystream `recoverKeystreamPos` (missing only `Y(0)`), the true secret key
`1 ≤ N₀` with `2 * N₀ ≤ n` always passes `kpaVerifyN0IgnoreZero`. -/
public theorem kpaVerifyN0IgnoreZero_sound {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) (y : ℕ → Pixel)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (h2N₀ : 2 * N₀ ≤ n) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n) :
    let Istar := permuteStep1 z I
    let I' := ieacdEncrypt hn (by omega) y N₀ hN₀ C z I
    let Yrec := recoverKeystreamPos hn h2 z I I'
    kpaVerifyN0IgnoreZero Istar Yrec N₀ = true := by
  dsimp only
  set Istar := permuteStep1 z I
  set I' := ieacdEncrypt hn (by omega) y N₀ hN₀ C z I
  set Yrec := recoverKeystreamPos hn h2 z I I'
  have hfull := kpaVerifyN0_sound y Istar hN₀ h2N₀
  rw [xorImage_ieatdEncrypt] at hfull
  set Ytrue := blockKeystream y Istar N₀ hN₀
  have hsplit := (kpaVerifyN0_eq_true_iff Istar Ytrue hN₀ h2N₀).mp hfull
  have hcond : 0 < N₀ ∧ 2 * N₀ ≤ n := ⟨hN₀, h2N₀⟩
  unfold kpaVerifyN0IgnoreZero
  simp only [hcond, and_self, dite_true]
  have hmatch_rec : sliceMatchesNextIgnoreZero Yrec N₀ = true := by
    unfold sliceMatchesNextIgnoreZero
    rw [List.all_eq_true]
    intro r hr
    have hr' : r < N₀ - 1 := List.mem_range.mp hr
    have h₂ : N₀ + (r + 1) < n := by omega
    simp only [h₂, dite_true, decide_eq_true_eq]
    have h1 := recoverKeystreamPos_eq hn h2 y N₀ hN₀ C z I
      (j := ⟨r + 1, by omega⟩) (by dsimp only; omega)
    have h2' := recoverKeystreamPos_eq hn h2 y N₀ hN₀ C z I
      (j := ⟨N₀ + (r + 1), h₂⟩) (by dsimp only; omega)
    change recoverKeystreamPos hn h2 z I I' ⟨r + 1, by omega⟩ =
      recoverKeystreamPos hn h2 z I I' ⟨N₀ + (r + 1), h₂⟩
    rw [h1, h2']
    have hm := (sliceMatchesNext_eq_true_iff Ytrue 0 N₀).mp hsplit.1 (r + 1) (by omega)
    obtain ⟨_, heq⟩ := hm
    simpa [Ytrue] using heq
  have hloop_eq :
      kpaVerifyLoop Istar Yrec N₀ (N₀ + blockMeanFloor Istar 0 N₀) (by omega) =
        kpaVerifyLoop Istar Ytrue N₀ (N₀ + blockMeanFloor Istar 0 N₀) (by omega) := by
    apply kpaVerifyLoop_congr
    intro idx hidx
    exact recoverKeystreamPos_eq hn h2 y N₀ hN₀ C z I (by omega)
  simp only [hmatch_rec, ↓reduceIte, hloop_eq, hsplit.2]

/-- Recover `C mod 256` from `(Z, I, I', N₀)` (`main.tex:715-718`):
`C = (I^*(u(0)) ⊕ I(z'(0)) ⊕ Y(u(0))) ⊟ z'(0)`, using `Y(u(0)) = Y(0) = Y(N₀)`. -/
@[expose] public def recoverC {n : ℕ} (hn : Even n) (h2 : 2 ≤ n)
    (z : Equiv.Perm (Fin n)) (I I' : Image n) (N₀ : ℕ) (hN₀_lt : N₀ < n) : Pixel :=
  let u := crossoverPerm hn
  let z' := composedPerm hn z
  let Iast := recoverIStar hn h2 z I'
  let Y0 := recoverKeystreamPos hn h2 z I I' ⟨N₀, hN₀_lt⟩
  modSub (Iast (u ⟨0, by omega⟩) ^^^ I (z' ⟨0, by omega⟩) ^^^ Y0) (z' ⟨0, by omega⟩).val

/-- Exactness of `recoverC` (`main.tex:715-718`): recovers `BitVec.ofNat 8 C` (i.e. `C mod 256`)
identically for any `0 < N₀ < n`. -/
public theorem recoverC_eq {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) (y : ℕ → Pixel)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hN₀_lt : N₀ < n) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n) :
    recoverC hn h2 z I (ieacdEncrypt hn (by omega) y N₀ hN₀ C z I) N₀ hN₀_lt =
      BitVec.ofNat 8 C := by
  unfold recoverC
  dsimp only
  rw [recoverIStar_eq hn h2 y N₀ hN₀ C z I,
    recoverKeystreamPos_eq hn h2 y N₀ hN₀ C z I (j := ⟨N₀, hN₀_lt⟩) (by dsimp only; omega),
    ← blockKeystream_zero_eq_at_N0 y (permuteStep1 z I) hN₀ hN₀_lt,
    ieacd_eq_first_zero hn (by omega) y N₀ hN₀ C z I,
    crossoverPerm_zero hn (by omega)]
  set p := I (composedPerm hn z ⟨0, by omega⟩)
  set y0 := blockKeystream y (permuteStep1 z I) N₀ hN₀ ⟨0, by omega⟩
  set m := modAdd (BitVec.ofNat 8 C) (composedPerm hn z ⟨0, by omega⟩).val
  have hcancel : (p ^^^ y0 ^^^ m) ^^^ p ^^^ y0 = m := by
    rw [BitVec.xor_comm (p ^^^ y0 ^^^ m) p, ← BitVec.xor_assoc p (p ^^^ y0) m,
      xor_cancel_left, BitVec.xor_comm y0 m, xor_cancel_right]
  rw [hcancel]
  exact modSub_modAdd (BitVec.ofNat 8 C) (composedPerm hn z ⟨0, by omega⟩).val

/-- Full IEACD decryption using the recovered equivalent secret key `(N₀, C_byte, Z, Y^L)`
(`main.tex:719-721`): inverts Step 4 + Step 3c (`recoverIStar`), Step 3b, Step 2
(`ieatdDecryptEquiv`), and Step 1 (`z.symm`). -/
@[expose] public def ieacdDecryptEquiv {n : ℕ} (hn : Even n) (h2 : 2 ≤ n)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C_byte : Pixel) (z : Equiv.Perm (Fin n)) (yL : List Pixel)
    (I' : Image n) : Image n :=
  let u := crossoverPerm hn
  let z' := composedPerm hn z
  let Iast := recoverIStar hn h2 z I'
  let I_ss : Image n := fun j ↦
    let idx := u.symm j
    if h0 : idx.val = 0 then
      Iast j ^^^ modAdd C_byte (z' ⟨0, by omega⟩).val
    else
      Iast j ^^^ modAdd (Iast (u ⟨idx.val - 1, by omega⟩)) (z' idx).val
  let Istar := ieatdDecryptEquiv N₀ hN₀ yL I_ss
  fun k ↦ Istar (z.symm k)

/-- End-to-end equivalent-key decryption theorem for IEACD (`main.tex:719-721`): given the
recovered equivalent key `(N₀, BitVec.ofNat 8 C, Z, yL)` where `yL` agrees with the master
keystream `y` on `0 .. yL.length - 1`, `ieacdDecryptEquiv` recovers 100% of any plain-image `I`
whose permuted image `I^⋆` has all block lengths `≤ yL.length`. -/
public theorem ieacdDecryptEquiv_ieacdEncrypt {n : ℕ} (hn : Even n) (h2 : 2 ≤ n)
    (y : ℕ → Pixel) (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n))
    (yL : List Pixel) (hyL : ∀ i (hi : i < yL.length), yL[i] = y i)
    (I : Image n) (hmax : maxBlockLen (permuteStep1 z I) N₀ hN₀ ≤ yL.length) :
    ieacdDecryptEquiv hn h2 N₀ hN₀ (BitVec.ofNat 8 C) z yL
      (ieacdEncrypt hn (by omega) y N₀ hN₀ C z I) = I := by
  unfold ieacdDecryptEquiv
  dsimp only
  rw [recoverIStar_eq hn h2 y N₀ hN₀ C z I]
  set u := crossoverPerm hn
  set z' := composedPerm hn z
  have hIss :
      (fun j : Fin n ↦
        if h0 : (u.symm j).val = 0 then
          ieacdIStar hn y N₀ hN₀ C z I j ^^^ modAdd (BitVec.ofNat 8 C) (z' ⟨0, by omega⟩).val
        else
          ieacdIStar hn y N₀ hN₀ C z I j ^^^
            modAdd (ieacdIStar hn y N₀ hN₀ C z I (u ⟨(u.symm j).val - 1, by omega⟩))
              (z' (u.symm j)).val) =
      confusionStep2 y N₀ hN₀ (permuteStep1 z I) := by
    funext j
    set idx := u.symm j
    have hj : j = u idx := (u.apply_symm_apply j).symm
    change (if h0 : idx.val = 0 then _ else _) = _
    by_cases h0 : idx.val = 0
    · simp only [h0, dite_true]
      have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext h0
      rw [hj, hidx0, ieacdIStar_apply_zero hn (by omega) y N₀ hN₀ C z I]
      simp only [composedPerm_apply, z', u]
      exact xor_cancel_right _ _
    · simp only [h0, dite_false]
      have hk : idx.val - 1 + 1 < n := by have := idx.isLt; omega
      have hidx_eq : (⟨idx.val - 1 + 1, hk⟩ : Fin n) = idx := Fin.ext (by dsimp only; omega)
      rw [hj, ← hidx_eq, ieacdIStar_apply_succ hn y N₀ hN₀ C z I hk]
      simp only [Equiv.symm_apply_apply, hidx_eq, composedPerm_apply, z', u]
      exact xor_cancel_right _ _
  rw [hIss, confusionStep2_eq_ieatdEncrypt,
    ieatdDecryptEquiv_ieatdEncrypt y (permuteStep1 z I) N₀ hN₀ yL hyL hmax]
  funext k
  simp [permuteStep1_apply]

end Papers.arxiv_2109_11718
