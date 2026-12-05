module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "A note on
   circular wirelength for hypercubes", arXiv:2108.08177, https://arxiv.org/abs/2108.08177, DOI:
   https://doi.org/10.1007/s10473-023-0223-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08177.TypeSequence

import Mathlib.Algebra.BigOperators.Fin

/-!
# Reflected Gray Code, Half-Plane Images, and Gray Partition-Path Type Sequence

This module formalizes the reflected Gray code `\xi_n`, its Hamilton-cycle property on $Q_n$, its
half-plane images, its partition path `grayPath`, the four quadrant intersection counts (together
with the disproof and repair of the line-493 half-plane typo), and the Gray-code type sequence
`\eqref{typegray}` from Section 2.4 of Qinghui Liu and Zhiyi Tang, *A note on circular wirelength
for hypercubes* (`arXiv:2108.08177v1`).

## Main declarations

* `Papers.arxiv_2108_08177.grayParityVec`, `Papers.arxiv_2108_08177.msbToNat`,
  `Papers.arxiv_2108_08177.grayCode`, `Papers.arxiv_2108_08177.grayEquiv`,
  `Papers.arxiv_2108_08177.grayEmbedding`:
  prefix-XOR Gray map $\xi_n(x) = (y)_2 + 1$, bijection `(Fin n → Bool) ≃ Fin (2 ^ n)`, and
  graph embedding `Q_n → C_{2^n}`.
* `Papers.arxiv_2108_08177.grayPath`, `Papers.arxiv_2108_08177.isPartitionPath_grayPath`,
  `Papers.arxiv_2108_08177.hypercubeType_grayPath_castSucc`:
  partition path `G` and exact type sequence `\eqref{typegray}`.
* `Papers.arxiv_2108_08177.not_card_grayPath_inter_hypercubeSlice_one_eq`,
  `Papers.arxiv_2108_08177.card_grayPath_q3_inter_hypercubeSlice_one_false`:
  disproof of the line-493 typo `|G_{2^{n-2}+i+1} ∩ H_{n,2,1}| = i` together with the repaired
  `H_{n,2,0}` intersection count.

## Source correspondence

* `cwl-2021.tex` (`arXiv:2108.08177v1`), Section 2.4
  (`\label{graycode}`, `\eqref{typegray}`, lines 448--502).

## Formalization Notes

* Section 2.4, line 493 of `arXiv:2108.08177v1`: the text writes
  `|G_{2^{n-2}+i+1} ∩ H_{n,2,1}| = |{2^n - 2^{n-2} + 1, ..., 2^n - 2^{n-2} + i}| = i`, whereas
  line 478 places `{2^n - 2^{n-2} + 1, ..., 2^n}` inside `\xi_n(H_{n,2,0})`, not
  `\xi_n(H_{n,2,1})`. For `3 ≤ n` and `1 ≤ i ≤ 2^{n-3}`, the intersection with `H_{n,2,1}` has
  cardinality `2^{n-1} - i ≠ i`, while the intersection with `H_{n,2,0}` has cardinality `i`.
-/

public section

namespace Papers.arxiv_2108_08177

open Finset SimpleGraph

private lemma two_pow_eq_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hn]
  rw [pow_succ']

private lemma two_pow_relations {n : ℕ} (hn : 3 ≤ n) :
    2 ^ n = 8 * 2 ^ (n - 3) ∧
    2 ^ (n - 1) = 4 * 2 ^ (n - 3) ∧
    2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_add]; ring
  · conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ n - 1)]
    rw [pow_add, show n - 1 - 2 = n - 3 by omega]; ring
  · conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 2)]
    rw [pow_add, show n - 2 - 1 = n - 3 by omega]; ring

/-! ### 1. Reflected Gray Code `\xi_n`, Prefix-Parity Formula, and Hamilton Cycle -/

/-- Prefix-XOR vector `y` of `x : Fin n → Bool` (`y i = x 0 ⊕ ... ⊕ x i`). -/
def grayParityVec : {n : ℕ} → (Fin n → Bool) → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | _ + 1, x => Fin.cons (x 0) fun k ↦ xor (x 0) (grayParityVec (Fin.tail x) k)

@[simp]
theorem grayParityVec_zero {n : ℕ} (x : Fin (n + 1) → Bool) :
    grayParityVec x 0 = x 0 := by rfl

@[simp]
theorem grayParityVec_succ {n : ℕ} (x : Fin (n + 1) → Bool) (k : Fin n) :
    grayParityVec x k.succ = xor (x 0) (grayParityVec (Fin.tail x) k) := by rfl

/-- Faithful characterization of `grayParityVec x i`: `true` iff `x 0 + ⋯ + x i` is odd. -/
theorem grayParityVec_eq_true_iff_odd {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    grayParityVec x i = true ↔
      Odd (Finset.univ.filter fun r : Fin n ↦ r ≤ i ∧ x r = true).card := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · have hfilt : (Finset.univ.filter fun r : Fin (m + 1) ↦ r ≤ 0 ∧ x r = true) =
          if x 0 = true then {0} else ∅ := by
        ext r
        simp only [mem_filter, mem_univ, true_and, le_zero_iff]
        by_cases hr : r = 0 <;> cases hx : x 0 <;> simp [hr, hx]
      rw [grayParityVec_zero, hfilt]
      cases hx : x 0 <;> simp
    · let A := Finset.univ.filter fun r : Fin (m + 1) ↦ r ≤ k.succ ∧ x r = true
      let B := Finset.univ.filter fun r' : Fin m ↦ r' ≤ k ∧ Fin.tail x r' = true
      let B' := B.image Fin.succ
      have hB'_card : B'.card = B.card :=
        Finset.card_image_of_injective B (Fin.succ_injective m)
      have h0not : (0 : Fin (m + 1)) ∉ B' := by
        simp only [B', mem_image]
        rintro ⟨r', _, h0⟩
        exact Fin.succ_ne_zero r' h0
      have hB'_iff : ∀ r : Fin m, r.succ ∈ B' ↔ r ≤ k ∧ x r.succ = true := fun r ↦ by
        simp only [B', B, mem_image, mem_filter, mem_univ, true_and, Fin.succ_inj, exists_eq_right]
        rfl
      have hih := ih (Fin.tail x) k
      rw [grayParityVec_succ]
      change _ = true ↔ Odd A.card
      cases hx : x 0
      · have hAB : A = B' := by
          ext r
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · simp [A, h0not, hx]
          · simp only [A, mem_filter, mem_univ, true_and, Fin.succ_le_succ_iff, hB'_iff r']
        rw [hAB, hB'_card]
        simpa [hx] using hih
      · have hAB : A = insert 0 B' := by
          ext r
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · simp [A, hx]
          · simp only [A, mem_filter, mem_univ, true_and, Fin.succ_le_succ_iff, mem_insert,
              Fin.succ_ne_zero, false_or, hB'_iff r']
        rw [hAB, card_insert_of_notMem h0not, hB'_card]
        change grayParityVec (Fin.tail x) k = true ↔ Odd B.card at hih
        rw [Nat.odd_add_one, ← hih]
        cases grayParityVec (Fin.tail x) k <;> simp

/-- Integer `(y)_2` with MSB-first binary expansion `y : Fin n → Bool`. -/
def msbToNat {n : ℕ} (y : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if y i then 2 ^ (n - 1 - i.val) else 0

theorem msbToNat_def {n : ℕ} (y : Fin n → Bool) :
    msbToNat y = ∑ i : Fin n, if y i then 2 ^ (n - 1 - i.val) else 0 := by rfl

@[simp]
theorem msbToNat_zero (y : Fin 0 → Bool) : msbToNat y = 0 := by
  simp [msbToNat_def]

theorem msbToNat_succ {n : ℕ} (y : Fin (n + 1) → Bool) :
    msbToNat y = (if y 0 then 2 ^ n else 0) + msbToNat (Fin.tail y) := by
  rw [msbToNat_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ, Fin.tail, msbToNat_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [show n - (k.val + 1) = n - 1 - k.val by omega]
  rfl

theorem msbToNat_lt_two_pow {n : ℕ} (y : Fin n → Bool) : msbToNat y < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [msbToNat_succ, pow_succ']
    have := ih (Fin.tail y)
    cases y 0 <;> simp <;> omega

private theorem msbToNat_add_not {n : ℕ} (y : Fin n → Bool) :
    msbToNat y + msbToNat (fun i ↦ !(y i)) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [msbToNat_succ y, msbToNat_succ (fun i ↦ !(y i))]
    have ih' := ih (Fin.tail y)
    have htail : Fin.tail (fun i ↦ !(y i)) = fun i ↦ !(Fin.tail y i) := rfl
    rw [htail]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']
    cases y 0 <;> simp <;> omega

private def vecToGrayIdx : (n : ℕ) → (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => 0
  | n + 1, x =>
    let u := vecToGrayIdx n (Fin.tail x)
    if x 0 = false then
      ⟨u.val, lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by decide) (by omega))⟩
    else
      ⟨2 ^ (n + 1) - 1 - u.val, by have := u.isLt; rw [pow_succ']; omega⟩

private def grayIdxToVec : (n : ℕ) → Fin (2 ^ n) → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, k =>
    if hk : k.val < 2 ^ n then Fin.cons false (grayIdxToVec n ⟨k.val, hk⟩)
    else Fin.cons true (grayIdxToVec n ⟨2 ^ (n + 1) - 1 - k.val, by rw [pow_succ'] at *; omega⟩)

private lemma vecToGrayIdx_grayIdxToVec :
    ∀ (n : ℕ) (k : Fin (2 ^ n)), vecToGrayIdx n (grayIdxToVec n k) = k
  | 0, k => by fin_cases k; rfl
  | n + 1, k => by
    dsimp only [grayIdxToVec]
    split_ifs with hk
    · have ih := vecToGrayIdx_grayIdxToVec n ⟨k.val, hk⟩
      simp only [vecToGrayIdx, Fin.cons_zero, ↓reduceIte, Fin.tail_cons]
      ext; dsimp; exact congrArg Fin.val ih
    · have hk_lt := k.isLt
      have ih := vecToGrayIdx_grayIdxToVec n
        ⟨2 ^ (n + 1) - 1 - k.val, by rw [pow_succ'] at *; omega⟩
      simp only [vecToGrayIdx, Fin.cons_zero, Bool.true_eq_false, ↓reduceIte, Fin.tail_cons]
      ext; dsimp
      have hih := congrArg Fin.val ih
      dsimp at hih
      rw [hih, pow_succ'] at *; omega

private lemma grayIdxToVec_vecToGrayIdx :
    ∀ (n : ℕ) (x : Fin n → Bool), grayIdxToVec n (vecToGrayIdx n x) = x
  | 0, x => by ext i; exact i.elim0
  | n + 1, x => by
    let u := vecToGrayIdx n (Fin.tail x)
    have ih := grayIdxToVec_vecToGrayIdx n (Fin.tail x)
    have hu_lt : u.val < 2 ^ n := u.isLt
    cases hx : x 0
    · have hvec : vecToGrayIdx (n + 1) x =
          ⟨u.val, lt_of_lt_of_le hu_lt (Nat.pow_le_pow_right (by decide) (by omega))⟩ := by
        simp [vecToGrayIdx, hx, u]
      rw [hvec, grayIdxToVec]
      split_ifs with hlt
      · simp only [Fin.eta]
        ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩
        · simp [hx]
        · dsimp only [Fin.cons_succ, u]
          rw [ih]; rfl
      · exact absurd hu_lt hlt
    · have hnot : ¬ (2 ^ (n + 1) - 1 - u.val < 2 ^ n) := by rw [pow_succ']; omega
      have hvec : vecToGrayIdx (n + 1) x =
          ⟨2 ^ (n + 1) - 1 - u.val, by rw [pow_succ']; omega⟩ := by
        simp [vecToGrayIdx, hx, u]
      rw [hvec, grayIdxToVec]
      split_ifs with hlt
      · exact absurd hlt hnot
      · have hidx : (⟨2 ^ (n + 1) - 1 - (2 ^ (n + 1) - 1 - u.val),
            by rw [pow_succ']; omega⟩ : Fin (2 ^ n)) = u := by
          ext; dsimp; rw [pow_succ'] at *; omega
        rw [hidx]
        ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩
        · simp [hx]
        · dsimp only [Fin.cons_succ, u]
          rw [ih]; rfl

/-- Zero-indexed reflected Gray code bijection `(Fin n → Bool) ≃ Fin (2 ^ n)`. -/
def grayEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun := vecToGrayIdx n
  invFun := grayIdxToVec n
  left_inv := grayIdxToVec_vecToGrayIdx n
  right_inv := vecToGrayIdx_grayIdxToVec n

/-- One-indexed reflected Gray code numbering `\xi_n(x) = (y)_2 + 1` in Section 2.4 of
`arXiv:2108.08177v1`. -/
def grayCode (n : ℕ) (x : Fin n → Bool) : ℕ :=
  msbToNat (grayParityVec x) + 1

theorem grayCode_def (n : ℕ) (x : Fin n → Bool) :
    grayCode n x = msbToNat (grayParityVec x) + 1 := by rfl

/-- Exact agreement between `(grayEquiv n x).val` and the binary expansion `msbToNat (grayParityVec
x)`. -/
theorem grayEquiv_val_eq_msbToNat :
    ∀ (n : ℕ) (x : Fin n → Bool), (grayEquiv n x).val = msbToNat (grayParityVec x)
  | 0, x => by simp [grayEquiv, vecToGrayIdx]
  | n + 1, x => by
    change (vecToGrayIdx (n + 1) x).val = msbToNat (grayParityVec x)
    have ih := grayEquiv_val_eq_msbToNat n (Fin.tail x)
    change (vecToGrayIdx n (Fin.tail x)).val = msbToNat (grayParityVec (Fin.tail x)) at ih
    have hlt := msbToNat_lt_two_pow (grayParityVec (Fin.tail x))
    rw [grayParityVec, msbToNat_succ, Fin.cons_zero, Fin.tail_cons]
    dsimp only [vecToGrayIdx]
    cases hx : x 0
    · simp only [↓reduceIte, Bool.false_eq_true, zero_add, Bool.false_xor]
      exact ih
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hnot := msbToNat_add_not (grayParityVec (Fin.tail x))
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
      have hxor : (fun k ↦ xor true (grayParityVec (Fin.tail x) k)) =
          fun k ↦ !(grayParityVec (Fin.tail x) k) := by
        funext k; simp only [Bool.true_xor]
      rw [hxor]
      omega

theorem grayCode_eq_grayEquiv_add_one (n : ℕ) (x : Fin n → Bool) :
    grayCode n x = (grayEquiv n x).val + 1 := by
  rw [grayCode_def, grayEquiv_val_eq_msbToNat]

theorem grayEquiv_zero (x : Fin 0 → Bool) : grayEquiv 0 x = 0 :=
  Fin.ext (by simp [grayEquiv, vecToGrayIdx])

@[simp]
theorem grayEquiv_cons_false {n : ℕ} (x : Fin n → Bool) :
    (grayEquiv (n + 1) (Fin.cons false x)).val = (grayEquiv n x).val := by
  change (vecToGrayIdx (n + 1) (Fin.cons false x)).val = (vecToGrayIdx n x).val
  simp [vecToGrayIdx]

@[simp]
theorem grayEquiv_cons_true {n : ℕ} (x : Fin n → Bool) :
    (grayEquiv (n + 1) (Fin.cons true x)).val = 2 ^ (n + 1) - 1 - (grayEquiv n x).val := by
  change (vecToGrayIdx (n + 1) (Fin.cons true x)).val =
    2 ^ (n + 1) - 1 - (vecToGrayIdx n x).val
  simp [vecToGrayIdx]

theorem grayEquiv_symm_lt {n : ℕ} {k : Fin (2 ^ (n + 1))} (hk : k.val < 2 ^ n) :
    (grayEquiv (n + 1)).symm k = Fin.cons false ((grayEquiv n).symm ⟨k.val, hk⟩) := by
  change grayIdxToVec (n + 1) k = Fin.cons false (grayIdxToVec n ⟨k.val, hk⟩)
  simp [grayIdxToVec, hk]

theorem grayEquiv_symm_ge {n : ℕ} {k : Fin (2 ^ (n + 1))} (hk : ¬ k.val < 2 ^ n) :
    (grayEquiv (n + 1)).symm k =
      Fin.cons true ((grayEquiv n).symm
        ⟨2 ^ (n + 1) - 1 - k.val, by have := k.isLt; rw [pow_succ'] at *; omega⟩) := by
  change grayIdxToVec (n + 1) k =
    Fin.cons true (grayIdxToVec n ⟨2 ^ (n + 1) - 1 - k.val, _⟩)
  simp [grayIdxToVec, hk]

private lemma adj_cons {n : ℕ} (b : Bool) {u v : Fin n → Bool}
    (h : (hypercubeGraph n).Adj u v) :
    (hypercubeGraph (n + 1)).Adj (Fin.cons b u) (Fin.cons b v) := by
  obtain ⟨i, hne, heq⟩ := hypercubeGraph_adj.mp h
  refine hypercubeGraph_adj.mpr ⟨i.succ, by simpa using hne, fun j hj ↦ ?_⟩
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩
  · rfl
  · exact heq q fun hq ↦ hj (congrArg Fin.succ hq)

private lemma grayEquiv_symm_adj_step :
    ∀ {n i : ℕ} (hi : i + 1 < 2 ^ n),
      (hypercubeGraph n).Adj
        ((grayEquiv n).symm ⟨i, Nat.lt_of_succ_lt hi⟩)
        ((grayEquiv n).symm ⟨i + 1, hi⟩)
  | 0, _, hi => by simp at hi
  | n + 1, i, hi => by
    by_cases h1 : i + 1 < 2 ^ n
    · rw [grayEquiv_symm_lt (Nat.lt_of_succ_lt h1), grayEquiv_symm_lt h1]
      exact adj_cons false (grayEquiv_symm_adj_step h1)
    · by_cases heq : i + 1 = 2 ^ n
      · have h0 : i < 2 ^ n := by omega
        have hidx : (⟨2 ^ (n + 1) - 1 - (i + 1),
            by rw [pow_succ'] at *; omega⟩ : Fin (2 ^ n)) = ⟨i, h0⟩ := by
          ext; dsimp; rw [pow_succ'] at *; omega
        rw [grayEquiv_symm_lt h0, grayEquiv_symm_ge h1, hidx]
        exact hypercubeGraph_adj.mpr ⟨0, by simp, fun j hj ↦ by
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩
          · exact (hj rfl).elim
          · rfl⟩
      · have hnot0 : ¬ i < 2 ^ n := by omega
        let b : ℕ := 2 ^ (n + 1) - 1 - (i + 1)
        have hb : b + 1 < 2 ^ n := by dsimp [b]; rw [pow_succ'] at *; omega
        have ha : 2 ^ (n + 1) - 1 - i = b + 1 := by dsimp [b]; rw [pow_succ'] at *; omega
        rw [grayEquiv_symm_ge hnot0, grayEquiv_symm_ge h1]
        have hcongr :
            (⟨2 ^ (n + 1) - 1 - i, by rw [pow_succ'] at *; omega⟩ : Fin (2 ^ n)) =
              ⟨b + 1, hb⟩ := Fin.ext ha
        rw [hcongr]
        exact adj_cons true (grayEquiv_symm_adj_step hb).symm

private lemma grayEquiv_symm_zero :
    ∀ n : ℕ, (grayEquiv n).symm 0 = fun _ ↦ false
  | 0 => by ext i; exact i.elim0
  | n + 1 => by
    have h0 : (0 : Fin (2 ^ (n + 1))).val < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
    rw [grayEquiv_symm_lt h0]
    have hmk : (⟨(0 : Fin (2 ^ (n + 1))).val, h0⟩ : Fin (2 ^ n)) = 0 := rfl
    rw [hmk, grayEquiv_symm_zero n]
    ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩ <;> simp

private lemma grayEquiv_symm_last {n : ℕ} (hn : 1 ≤ n) :
    (grayEquiv n).symm ⟨2 ^ n - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩ =
      fun j ↦ decide (j.val = 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnot : ¬ 2 ^ (m + 1) - 1 < 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']; omega
  rw [grayEquiv_symm_ge hnot]
  have hidx : (⟨2 ^ (m + 1) - 1 - (2 ^ (m + 1) - 1),
      by rw [pow_succ']; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega⟩ : Fin (2 ^ m)) = 0 := by
    ext; simp
  rw [hidx, grayEquiv_symm_zero m]
  ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩ <;> simp

/-- For `1 ≤ n`, consecutive entries modulo `2 ^ n` in `(grayEquiv n).symm` are adjacent in
`hypercubeGraph n` (the Gray code traces a Hamilton cycle on $Q_n$). -/
theorem grayEquiv_symm_adj_add_one {n : ℕ} (hn : 1 ≤ n) (k : Fin (2 ^ n)) :
    (hypercubeGraph n).Adj ((grayEquiv n).symm k) ((grayEquiv n).symm (k + 1)) := by
  have h2n : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  have h1val : (1 : Fin (2 ^ n)).val = 1 :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le (by decide) h2n)
  by_cases hlt : k.val + 1 < 2 ^ n
  · have hsucc : k + 1 = ⟨k.val + 1, hlt⟩ := by
      ext; rw [Fin.val_add, h1val]; exact Nat.mod_eq_of_lt hlt
    rw [hsucc]
    exact grayEquiv_symm_adj_step hlt
  · have hlast : k.val = 2 ^ n - 1 := by have := k.isLt; omega
    have hk_eq : k = ⟨2 ^ n - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩ := Fin.ext hlast
    have hadd0 : k + 1 = 0 := by
      ext; rw [Fin.val_add, hlast, h1val, Nat.sub_add_cancel (by omega), Nat.mod_self, Fin.val_zero]
    rw [hadd0, hk_eq, grayEquiv_symm_last hn, grayEquiv_symm_zero n]
    refine hypercubeGraph_adj.mpr ⟨⟨0, hn⟩, by simp, fun j hj ↦ ?_⟩
    have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj0]

/-- Reflected Gray code graph embedding `\xi_n : Q_n → C_{2^n}`. -/
noncomputable def grayEmbedding (n : ℕ) :
    GraphEmbedding (hypercubeGraph n) (cycleGraph (2 ^ n)) :=
  GraphEmbedding.ofEquiv
    (by rw [← Nat.sub_add_cancel Nat.one_le_two_pow]; exact connected_cycleGraph_add_one)
    (grayEquiv n)

@[simp]
theorem grayEmbedding_toEquiv (n : ℕ) : (grayEmbedding n).toEquiv = grayEquiv n :=
  GraphEmbedding.ofEquiv_toEquiv _ _

/-! ### 2. Half-Plane Images and Gray Partition Path Intersections -/

/-- Image of $H_{n,1,0}$ under `grayEquiv n`: `{0, ..., 2^{n-1} - 1}`. -/
theorem mem_hypercubeSlice_zero_false_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    x ∈ Subcube.hypercubeSlice ⟨0, hn⟩ false ↔ (grayEquiv n x).val < 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Subcube.mem_hypercubeSlice_iff, Nat.add_sub_cancel]
  have hx_eq : x = Fin.cons (x 0) (Fin.tail x) := by
    ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩ <;> simp [Fin.tail]
  rw [show (⟨0, hn⟩ : Fin (m + 1)) = 0 from rfl]
  rw [hx_eq]
  cases hx0 : x 0
  · simp [grayEquiv_cons_false, (grayEquiv m (Fin.tail x)).isLt]
  · simp only [Fin.cons_zero, Bool.true_eq_false, false_iff, not_lt]
    rw [grayEquiv_cons_true, pow_succ']
    have := (grayEquiv m (Fin.tail x)).isLt
    omega

/-- Image of $H_{n,1,1}$ under `grayEquiv n`: `{2^{n-1}, ..., 2^n - 1}`. -/
theorem mem_hypercubeSlice_zero_true_iff {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    x ∈ Subcube.hypercubeSlice ⟨0, hn⟩ true ↔ 2 ^ (n - 1) ≤ (grayEquiv n x).val := by
  rw [← Bool.not_false, ← hypercubeSlice_compl, mem_compl,
    mem_hypercubeSlice_zero_false_iff hn, not_lt]

/-- Image of $H_{n,2,0}$ under `grayEquiv n`:
`{0, ..., 2^{n-2} - 1} ∪ {2^n - 2^{n-2}, ..., 2^n - 1}`. -/
theorem mem_hypercubeSlice_one_false_iff {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Bool) :
    x ∈ Subcube.hypercubeSlice ⟨1, by omega⟩ false ↔
      (grayEquiv n x).val < 2 ^ (n - 2) ∨ 2 ^ n - 2 ^ (n - 2) ≤ (grayEquiv n x).val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [show m + 2 - 2 = m by omega]
  rw [Subcube.mem_hypercubeSlice_iff]
  have hx_eq : x = Fin.cons (x 0) (Fin.tail x) := by
    ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩ <;> simp [Fin.tail]
  have htail := mem_hypercubeSlice_zero_false_iff (by omega : 1 ≤ m + 1) (Fin.tail x)
  rw [Subcube.mem_hypercubeSlice_iff, Nat.add_sub_cancel] at htail
  have h1 : Fin.tail x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := rfl
  rw [h1] at htail
  have htail_lt := (grayEquiv (m + 1) (Fin.tail x)).isLt
  have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  have hpow2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
  conv_rhs => rw [hx_eq]
  cases hx0 : x 0
  · rw [grayEquiv_cons_false, htail]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · omega
  · rw [grayEquiv_cons_true, htail]
    constructor
    · intro h; right; omega
    · rintro (h | h) <;> omega

/-- Image of $H_{n,2,1}$ under `grayEquiv n`: `{2^{n-2}, ..., 2^n - 2^{n-2} - 1}`. -/
theorem mem_hypercubeSlice_one_true_iff {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Bool) :
    x ∈ Subcube.hypercubeSlice ⟨1, by omega⟩ true ↔
      2 ^ (n - 2) ≤ (grayEquiv n x).val ∧ (grayEquiv n x).val < 2 ^ n - 2 ^ (n - 2) := by
  rw [← Bool.not_false, ← hypercubeSlice_compl, mem_compl,
    mem_hypercubeSlice_one_false_iff hn, not_or, not_lt, not_le]

/-- Reflected Gray-code partition path `G = equivToPartitionPath hn (grayEquiv n)`. -/
def grayPath (n : ℕ) (hn : 1 ≤ n) : Fin (2 ^ (n - 1) + 1) → derivedVertices n :=
  equivToPartitionPath hn (grayEquiv n)

theorem grayPath_def (n : ℕ) (hn : 1 ≤ n) :
    grayPath n hn = equivToPartitionPath hn (grayEquiv n) := by rfl

theorem isPartitionPath_grayPath {n : ℕ} (hn : 1 ≤ n) : IsPartitionPath hn (grayPath n hn) :=
  isPartitionPath_equivToPartitionPath hn (grayEquiv n)

/-- Natural-number interval characterization of `y ∈ circularArc n i`. -/
theorem mem_circularArc_iff_nat {n : ℕ} (hn : 1 ≤ n) {i : Fin (2 ^ (n - 1))}
    {y : Fin (2 ^ n)} :
    y ∈ circularArc n i ↔ i.val ≤ y.val ∧ y.val < i.val + 2 ^ (n - 1) := by
  have hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
  have hi := i.isLt
  have hy := y.isLt
  have h2pow := two_pow_eq_two_mul hn
  rw [mem_circularArc_iff]
  change (y - Fin.castLE hle i).val < 2 ^ (n - 1) ↔ _
  by_cases hiy : i.val ≤ y.val
  · have hsub : (y - Fin.castLE hle i).val = y.val - i.val := by
      rw [Fin.val_sub, Fin.val_castLE]
      have : 2 ^ n - i.val + y.val = 2 ^ n + (y.val - i.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega
  · have hsub : (y - Fin.castLE hle i).val = 2 ^ n - i.val + y.val := by
      rw [Fin.val_sub, Fin.val_castLE, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega

/-- Cardinality of `[a, b)` filtered inside `Fin N` when `a ≤ b ≤ N`. -/
theorem card_filter_fin_Ico {N a b : ℕ} (_ : a ≤ b) (hb : b ≤ N) :
    (Finset.univ.filter fun k : Fin N ↦ a ≤ k.val ∧ k.val < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun k _ ↦ k.val)
    (fun k hk ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩)

private lemma card_grayPath_inter_eq_card_filter {n : ℕ} (hn : 1 ≤ n)
    (j : Fin (2 ^ (n - 1))) (P : Fin (2 ^ n) → Prop) [DecidablePred P]
    {H : Finset (Fin n → Bool)} (hHP : ∀ x, x ∈ H ↔ P (grayEquiv n x)) :
    ((grayPath n hn j.castSucc).1 ∩ H).card =
      (Finset.univ.filter fun k : Fin (2 ^ n) ↦
        (j.val ≤ k.val ∧ k.val < j.val + 2 ^ (n - 1)) ∧ P k).card := by
  rw [grayPath_def, equivToPartitionPath_apply_castSucc]
  refine Finset.card_bij (fun x _ ↦ grayEquiv n x) ?_ (fun _ _ _ _ h ↦ (grayEquiv n).injective h)
    ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    rw [mem_filter] at hx1 ⊢
    exact ⟨mem_univ _, (mem_circularArc_iff_nat hn).mp hx1.2, (hHP x).mp hx2⟩
  · intro k hk
    obtain ⟨hk1, hk2⟩ := (mem_filter.mp hk).2
    refine ⟨(grayEquiv n).symm k, mem_inter.mpr ⟨?_, ?_⟩, (grayEquiv n).apply_symm_apply k⟩
    · rw [mem_filter]
      exact ⟨mem_univ _,
        (mem_circularArc_iff_nat hn).mpr (by simpa [(grayEquiv n).apply_symm_apply k] using hk1)⟩
    · exact (hHP _).mpr (by simpa [(grayEquiv n).apply_symm_apply k] using hk2)

/-- First quadrant intersection count (line 490): `|G_{j+1} ∩ H_{n,1,1}| = j`. -/
theorem card_grayPath_q1_inter_hypercubeSlice_zero_true {n : ℕ} (hn : 3 ≤ n)
    {j : Fin (2 ^ (n - 1))} (_hj : j.val ≤ 2 ^ (n - 3)) :
    ((grayPath n (by omega) j.castSucc).1 ∩
      Subcube.hypercubeSlice ⟨0, by omega⟩ true).card = j.val := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨h2n, h2n1, _⟩ := two_pow_relations hn
  have hfilt : (Finset.univ.filter fun k : Fin (2 ^ n) ↦
      (j.val ≤ k.val ∧ k.val < j.val + 2 ^ (n - 1)) ∧ 2 ^ (n - 1) ≤ k.val) =
      Finset.univ.filter fun k : Fin (2 ^ n) ↦
        2 ^ (n - 1) ≤ k.val ∧ k.val < 2 ^ (n - 1) + j.val := by
    ext k; simp only [mem_filter, mem_univ, true_and]; omega
  rw [card_grayPath_inter_eq_card_filter hn1 j (fun k ↦ 2 ^ (n - 1) ≤ k.val)
      (mem_hypercubeSlice_zero_true_iff hn1), hfilt]
  rw [card_filter_fin_Ico (by omega) (by omega)]
  omega

/-- Second quadrant intersection count (line 492): `|G_{j+1} ∩ H_{n,2,0}| = 2^{n-2} - j`. -/
theorem card_grayPath_q2_inter_hypercubeSlice_one_false {n : ℕ} (hn : 3 ≤ n)
    {j : Fin (2 ^ (n - 1))} (_hj1 : 2 ^ (n - 3) ≤ j.val) (hj2 : j.val ≤ 2 ^ (n - 2)) :
    ((grayPath n (by omega) j.castSucc).1 ∩
      Subcube.hypercubeSlice ⟨1, by omega⟩ false).card = 2 ^ (n - 2) - j.val := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨h2n, h2n1, h2n2⟩ := two_pow_relations hn
  have hfilt : (Finset.univ.filter fun k : Fin (2 ^ n) ↦
      (j.val ≤ k.val ∧ k.val < j.val + 2 ^ (n - 1)) ∧
        (k.val < 2 ^ (n - 2) ∨ 2 ^ n - 2 ^ (n - 2) ≤ k.val)) =
      Finset.univ.filter fun k : Fin (2 ^ n) ↦ j.val ≤ k.val ∧ k.val < 2 ^ (n - 2) := by
    ext k; simp only [mem_filter, mem_univ, true_and]; omega
  rw [card_grayPath_inter_eq_card_filter hn1 j
      (fun k ↦ k.val < 2 ^ (n - 2) ∨ 2 ^ n - 2 ^ (n - 2) ≤ k.val)
      (mem_hypercubeSlice_one_false_iff (by omega)), hfilt]
  rw [card_filter_fin_Ico (by omega) (by omega)]

/-- Third quadrant intersection count over `j : Fin (2 ^ (n - 1))`:
`|G_{j+1} ∩ H_{n,2,0}| = j - 2^{n-2}`. -/
theorem card_grayPath_q3_inter_hypercubeSlice_one_false_fin {n : ℕ} (hn : 3 ≤ n)
    {j : Fin (2 ^ (n - 1))} (hj1 : 2 ^ (n - 2) ≤ j.val) (hj2 : j.val ≤ 3 * 2 ^ (n - 3)) :
    ((grayPath n (by omega) j.castSucc).1 ∩
      Subcube.hypercubeSlice ⟨1, by omega⟩ false).card = j.val - 2 ^ (n - 2) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨h2n, h2n1, h2n2⟩ := two_pow_relations hn
  have hfilt : (Finset.univ.filter fun k : Fin (2 ^ n) ↦
      (j.val ≤ k.val ∧ k.val < j.val + 2 ^ (n - 1)) ∧
        (k.val < 2 ^ (n - 2) ∨ 2 ^ n - 2 ^ (n - 2) ≤ k.val)) =
      Finset.univ.filter fun k : Fin (2 ^ n) ↦
        2 ^ n - 2 ^ (n - 2) ≤ k.val ∧ k.val < 2 ^ n - 2 ^ (n - 2) + (j.val - 2 ^ (n - 2)) := by
    ext k; simp only [mem_filter, mem_univ, true_and]; omega
  rw [card_grayPath_inter_eq_card_filter hn1 j
      (fun k ↦ k.val < 2 ^ (n - 2) ∨ 2 ^ n - 2 ^ (n - 2) ≤ k.val)
      (mem_hypercubeSlice_one_false_iff (by omega)), hfilt]
  rw [card_filter_fin_Ico (by omega) (by omega)]
  omega

/-- Sharp repair of line 493 of `arXiv:2108.08177v1` (using `H_{n,2,0}` instead of `H_{n,2,1}`):
for `3 ≤ n` and `i ≤ 2 ^ (n - 3)`, `|(G_{2^{n-2}+i+1} ∩ H_{n,2,0})| = i`. -/
theorem card_grayPath_q3_inter_hypercubeSlice_one_false {n i : ℕ} (hn : 3 ≤ n)
    (hi : i ≤ 2 ^ (n - 3)) (hlt : 2 ^ (n - 2) + i < 2 ^ (n - 1)) :
    ((grayPath n (by omega) (⟨2 ^ (n - 2) + i, hlt⟩ : Fin (2 ^ (n - 1))).castSucc).1 ∩
      Subcube.hypercubeSlice ⟨1, by omega⟩ false).card = i := by
  obtain ⟨_, _, h2n2⟩ := two_pow_relations hn
  have h := card_grayPath_q3_inter_hypercubeSlice_one_false_fin hn
    (j := ⟨2 ^ (n - 2) + i, hlt⟩)
    (by change 2 ^ (n - 2) ≤ 2 ^ (n - 2) + i; omega)
    (by change 2 ^ (n - 2) + i ≤ 3 * 2 ^ (n - 3); omega)
  simpa using h

/-- Disproof of the line-493 typo in `arXiv:2108.08177v1`: for `3 ≤ n` and `1 ≤ i ≤ 2 ^ (n - 3)`,
`|G_{2^{n-2}+i+1} ∩ H_{n,2,1}| = 2^{n-1} - i ≠ i` (with `n = 3, i = 1` giving `3 ≠ 1`). -/
theorem not_card_grayPath_inter_hypercubeSlice_one_eq :
    (∀ {n i : ℕ} (hn : 3 ≤ n) (_ : 1 ≤ i) (_hi : i ≤ 2 ^ (n - 3))
      (hlt : 2 ^ (n - 2) + i < 2 ^ (n - 1)),
      ((grayPath n (by omega) (⟨2 ^ (n - 2) + i, hlt⟩ : Fin (2 ^ (n - 1))).castSucc).1 ∩
        Subcube.hypercubeSlice ⟨1, by omega⟩ true).card = 2 ^ (n - 1) - i) ∧
    (∀ {n i : ℕ} (hn : 3 ≤ n) (_ : 1 ≤ i) (_hi : i ≤ 2 ^ (n - 3))
      (hlt : 2 ^ (n - 2) + i < 2 ^ (n - 1)),
      ((grayPath n (by omega) (⟨2 ^ (n - 2) + i, hlt⟩ : Fin (2 ^ (n - 1))).castSucc).1 ∩
        Subcube.hypercubeSlice ⟨1, by omega⟩ true).card ≠ i) := by
  have hexact : ∀ {n i : ℕ} (hn : 3 ≤ n) (_ : 1 ≤ i) (_hi : i ≤ 2 ^ (n - 3))
      (hlt : 2 ^ (n - 2) + i < 2 ^ (n - 1)),
      ((grayPath n (by omega) (⟨2 ^ (n - 2) + i, hlt⟩ : Fin (2 ^ (n - 1))).castSucc).1 ∩
        Subcube.hypercubeSlice ⟨1, by omega⟩ true).card = 2 ^ (n - 1) - i := by
    intro n i hn _ _hi hlt
    have hn1 : 1 ≤ n := by omega
    obtain ⟨h2n, h2n1, h2n2⟩ := two_pow_relations hn
    let j : Fin (2 ^ (n - 1)) := ⟨2 ^ (n - 2) + i, hlt⟩
    change ((grayPath n hn1 j.castSucc).1 ∩ Subcube.hypercubeSlice ⟨1, by omega⟩ true).card = _
    have hfilt : (Finset.univ.filter fun k : Fin (2 ^ n) ↦
        (j.val ≤ k.val ∧ k.val < j.val + 2 ^ (n - 1)) ∧
          (2 ^ (n - 2) ≤ k.val ∧ k.val < 2 ^ n - 2 ^ (n - 2))) =
        Finset.univ.filter fun k : Fin (2 ^ n) ↦
          2 ^ (n - 2) + i ≤ k.val ∧ k.val < 2 ^ n - 2 ^ (n - 2) := by
      ext k; simp only [mem_filter, mem_univ, true_and]; dsimp [j]; omega
    rw [card_grayPath_inter_eq_card_filter hn1 j
        (fun k ↦ 2 ^ (n - 2) ≤ k.val ∧ k.val < 2 ^ n - 2 ^ (n - 2))
        (mem_hypercubeSlice_one_true_iff (n := n) (by omega)), hfilt]
    rw [card_filter_fin_Ico (by omega) (by omega)]
    omega
  refine ⟨hexact, fun hn hi1 hi hlt ↦ ?_⟩
  rw [hexact hn hi1 hi hlt]
  obtain ⟨_, h2n1, _⟩ := two_pow_relations hn
  omega

/-- Fourth quadrant intersection count (line 491): `|G_{j+1} ∩ H_{n,1,0}| = 2^{n-1} - j`. -/
theorem card_grayPath_q4_inter_hypercubeSlice_zero_false {n : ℕ} (hn : 3 ≤ n)
    {j : Fin (2 ^ (n - 1))} (hj : 3 * 2 ^ (n - 3) ≤ j.val) :
    ((grayPath n (by omega) j.castSucc).1 ∩
      Subcube.hypercubeSlice ⟨0, by omega⟩ false).card = 2 ^ (n - 1) - j.val := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨h2n, h2n1, _⟩ := two_pow_relations hn
  have hj_lt := j.isLt
  have hfilt : (Finset.univ.filter fun k : Fin (2 ^ n) ↦
      (j.val ≤ k.val ∧ k.val < j.val + 2 ^ (n - 1)) ∧ k.val < 2 ^ (n - 1)) =
      Finset.univ.filter fun k : Fin (2 ^ n) ↦ j.val ≤ k.val ∧ k.val < 2 ^ (n - 1) := by
    ext k; simp only [mem_filter, mem_univ, true_and]; omega
  rw [card_grayPath_inter_eq_card_filter hn1 j (fun k ↦ k.val < 2 ^ (n - 1))
      (mem_hypercubeSlice_zero_false_iff hn1), hfilt]
  rw [card_filter_fin_Ico (by omega) (by omega)]

private lemma grayTypeModel_shift_mod {K v : ℕ} (hgt : K < v) (hlt : v < 4 * K) :
    (v + 3 * K) % (4 * K) = v - K := by
  have heq : v + 3 * K = (v - K) + 4 * K := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Equation `\eqref{typegray}`: for `3 ≤ n`, the type sequence of `grayPath n hn` equals the
cyclic shift of `grayTypeModel (2 ^ (n - 3))` by `3 * 2 ^ (n - 3)`. -/
theorem hypercubeType_grayPath_castSucc {n : ℕ} (hn : 3 ≤ n) (j : Fin (2 ^ (n - 1))) :
    hypercubeType (grayPath n (by omega) j.castSucc).1 =
      grayTypeModel (2 ^ (n - 3))
        ⟨(j.val + 3 * 2 ^ (n - 3)) % (4 * 2 ^ (n - 3)),
          Nat.mod_lt _ (by positivity)⟩ := by
  have hn1 : 1 ≤ n := by omega
  have hK : 0 < 2 ^ (n - 3) := by positivity
  obtain ⟨_, h2n1, h2n2⟩ := two_pow_relations hn
  have hj := j.isLt
  have hGcard : (grayPath n hn1 j.castSucc).1.card = 2 ^ (n - 1) := (grayPath n hn1 j.castSucc).2
  let idx : Fin (4 * 2 ^ (n - 3)) :=
    ⟨(j.val + 3 * 2 ^ (n - 3)) % (4 * 2 ^ (n - 3)), Nat.mod_lt _ (by positivity)⟩
  have hidx : idx.val = (j.val + 3 * 2 ^ (n - 3)) % (4 * 2 ^ (n - 3)) := rfl
  change hypercubeType (grayPath n hn1 j.castSucc).1 = grayTypeModel (2 ^ (n - 3)) idx
  by_cases hc1 : j.val ≤ 2 ^ (n - 3)
  · have hcard := card_grayPath_q1_inter_hypercubeSlice_zero_true hn hc1
    have ht : hypercubeType (grayPath n hn1 j.castSucc).1 = j.val := by
      rw [← hcard]
      exact hypercubeType_eq_of_card_inter_le_nat hn hGcard
        (mem_halfPlanes_iff.mpr ⟨⟨0, hn1⟩, true, rfl⟩) (by rw [hcard]; exact hc1)
    rcases eq_or_lt_of_le hc1 with heq | hlt1
    · have hmod0 : (j.val + 3 * 2 ^ (n - 3)) % (4 * 2 ^ (n - 3)) = 0 := by
        rw [heq, show 2 ^ (n - 3) + 3 * 2 ^ (n - 3) = 4 * 2 ^ (n - 3) by ring, Nat.mod_self]
      rw [ht, grayTypeModel_def, hidx, hmod0, heq]
      split_ifs <;> omega
    · rw [ht, grayTypeModel_def, hidx,
        Nat.mod_eq_of_lt (show j.val + 3 * 2 ^ (n - 3) < 4 * 2 ^ (n - 3) by omega)]
      split_ifs <;> omega
  · by_cases hc2 : j.val ≤ 2 ^ (n - 2)
    · have hcard := card_grayPath_q2_inter_hypercubeSlice_one_false hn (by omega) hc2
      have ht : hypercubeType (grayPath n hn1 j.castSucc).1 = 2 ^ (n - 2) - j.val := by
        rw [← hcard]
        exact hypercubeType_eq_of_card_inter_le_nat hn hGcard
          (mem_halfPlanes_iff.mpr ⟨⟨1, by omega⟩, false, rfl⟩) (by rw [hcard]; omega)
      rw [ht, grayTypeModel_def, hidx,
        grayTypeModel_shift_mod (show 2 ^ (n - 3) < j.val by omega)
          (show j.val < 4 * 2 ^ (n - 3) by omega)]
      split_ifs <;> omega
    · by_cases hc3 : j.val ≤ 3 * 2 ^ (n - 3)
      · have hcard := card_grayPath_q3_inter_hypercubeSlice_one_false_fin hn (by omega) hc3
        have ht : hypercubeType (grayPath n hn1 j.castSucc).1 = j.val - 2 ^ (n - 2) := by
          rw [← hcard]
          exact hypercubeType_eq_of_card_inter_le_nat hn hGcard
            (mem_halfPlanes_iff.mpr ⟨⟨1, by omega⟩, false, rfl⟩) (by rw [hcard]; omega)
        rw [ht, grayTypeModel_def, hidx,
          grayTypeModel_shift_mod (show 2 ^ (n - 3) < j.val by omega)
            (show j.val < 4 * 2 ^ (n - 3) by omega)]
        split_ifs <;> omega
      · have hcard := card_grayPath_q4_inter_hypercubeSlice_zero_false hn (j := j) (by omega)
        have ht : hypercubeType (grayPath n hn1 j.castSucc).1 = 2 ^ (n - 1) - j.val := by
          rw [← hcard]
          exact hypercubeType_eq_of_card_inter_le_nat hn hGcard
            (mem_halfPlanes_iff.mpr ⟨⟨0, hn1⟩, false, rfl⟩) (by rw [hcard]; omega)
        rw [ht, grayTypeModel_def, hidx,
          grayTypeModel_shift_mod (show 2 ^ (n - 3) < j.val by omega)
            (show j.val < 4 * 2 ^ (n - 3) by omega)]
        split_ifs <;> omega

end Papers.arxiv_2108_08177
