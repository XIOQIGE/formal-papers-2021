module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.PiecewiseLinear
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring.Basic

/-!
# Section 6.2 (continued): Permuting Binary Bits with Piecewise Linear Bijections

This module proves **Lemma 24 (`lem:plb-permute`)** of David Eppstein,
*The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`):

* `Papers.arxiv_2112_11607.rotLowPL`: 4-piece PLB left-rotating the low `k - 1` bits while
  fixing bit `k - 1`.
* `Papers.arxiv_2112_11607.permuteToMSBsAux` & `permuteToMSBsAux_spec`: constructive sequence of
  `≤ |cs| * k` (forward) and `≤ 2 * |cs| * k` (inverse) PLBs of `≤ 4` pieces each placing any
  nodup list `cs : List (Fin k)` into the `cs.length` most significant bit positions in exact order.
* `Papers.arxiv_2112_11607.lem_plb_permute`: **Lemma 24 (`lem:plb-permute`)** for any subset
  `C : Finset (Fin k)`.
-/

namespace Papers.arxiv_2112_11607

/-! ### Low-bit circular shift `rotLowPL` -/

/-- Identity piecewise linear bijection on `[0, n)` with `1` piece (for `n ≥ 1`). -/
@[expose] public def idPL (n : ℕ) : PLMap where
  domLo := 0
  domHi := (n : ℤ)
  pieces := [⟨0, (n : ℤ), 1, 0⟩]

/-- Left circular shift on the low `k - 1` bits of a `k`-bit number in `[0, 2 ^ k)`, fixing the
most significant bit `k - 1`. Uses at most `4` pieces (`4` pieces for `k ≥ 2`, `1` piece for
`k ≤ 1`). -/
@[expose] public def rotLowPL (k : ℕ) : PLMap where
  domLo := 0
  domHi := (2 ^ k : ℕ)
  pieces :=
    if k ≤ 1 then [⟨0, (2 ^ k : ℕ), 1, 0⟩]
    else
      let q : ℤ := (2 ^ (k - 2) : ℕ)
      let h : ℤ := (2 ^ (k - 1) : ℕ)
      let f : ℤ := (2 ^ k : ℕ)
      [⟨0, q, 2, 0⟩,
       ⟨q, h, 2, 1 - h⟩,
       ⟨h, h + q, 2, -h⟩,
       ⟨h + q, f, 2, 1 - f⟩]

/-- Bitwise left rotation of the low `k - 1` bits of `x ∈ [0, 2 ^ k)`, fixing bit `k - 1`. -/
@[expose] public def bitRotLow (k x : ℕ) : ℕ :=
  if k ≤ 1 then x
  else (x / 2 ^ (k - 1)) * 2 ^ (k - 1) + bitRotLeft (k - 1) (x % 2 ^ (k - 1))

public theorem rotLeftPL_valid (k : ℕ) :
    IsPLBijection (rotLeftPL k) ∧ (rotLeftPL k).domLo = 0 ∧
    (rotLeftPL k).domHi = (2 ^ k : ℕ) ∧ (rotLeftPL k).pieces.length ≤ 2 := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨⟨by decide, ?_, ?_, ?_⟩, rfl, rfl, by decide⟩
    · intro p hp; simp only [rotLeftPL_def, ↓reduceIte, List.mem_singleton] at hp; subst hp
      exact ⟨le_rfl, by decide, le_rfl, Or.inl (by decide), fun x h1 h2 => by
        dsimp [PLPiece.apply_def, rotLeftPL_def] at h1 h2 ⊢; omega⟩
    · intro x h1 h2; exact ⟨⟨0, 1, 1, 0⟩, by simp [rotLeftPL_def], h1, h2⟩
    · simp [rotLeftPL_def]
  · have h := obs_rot k (by omega)
    exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩

public theorem rotLowPL_spec (k : ℕ) :
    IsPLBijection (rotLowPL k) ∧
    (rotLowPL k).domLo = 0 ∧
    (rotLowPL k).domHi = (2 ^ k : ℕ) ∧
    (rotLowPL k).pieces.length ≤ 4 ∧
    ∀ x : ℕ, x < 2 ^ k → (rotLowPL k).eval x = (bitRotLow k x : ℤ) := by
  by_cases hk : k ≤ 1
  · refine ⟨⟨by simp [rotLowPL], ?_, ?_, ?_⟩, rfl, rfl, by simp [rotLowPL, hk], ?_⟩
    · intro p hp
      simp only [rotLowPL, hk, ↓reduceIte, List.mem_singleton] at hp; subst hp
      have hpos : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.two_pow_pos k)
      exact ⟨le_rfl, by dsimp; exact hpos, le_rfl, Or.inl (by dsimp; omega),
        fun x h1 h2 => by dsimp [PLPiece.apply_def, rotLowPL] at h1 h2 ⊢; omega⟩
    · intro x h1 h2; exact ⟨⟨0, (2 ^ k : ℕ), 1, 0⟩, by simp [rotLowPL, hk], h1, h2⟩
    · simp [rotLowPL, hk]
    · intro x hx
      simp only [rotLowPL, bitRotLow, PLMap.eval_def, hk, ↓reduceIte]
      have hc : (PLPiece.mk 0 ((2 ^ k : ℕ) : ℤ) 1 0).contains x = true := by
        simp only [PLPiece.contains_def, decide_eq_true_eq]
        exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hx⟩
      rw [List.find?_cons, hc]
      simp [PLPiece.apply_def]
  · have hk2 : 2 ≤ k := by omega
    have hq_pos : 0 < 2 ^ (k - 2) := Nat.two_pow_pos _
    have hh_eq : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    have hf_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hqZ : (0 : ℤ) < ((2 ^ (k - 2) : ℕ) : ℤ) := by exact_mod_cast hq_pos
    have hhZ : ((2 ^ (k - 1) : ℕ) : ℤ) = 2 * ((2 ^ (k - 2) : ℕ) : ℤ) := by exact_mod_cast hh_eq
    have hfZ : ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast hf_eq
    have hqZ' : (0 : ℤ) < (2 : ℤ) ^ (k - 2) := by simp
    have hhZ' : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by simpa using hhZ
    have hfZ' : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by simpa using hfZ
    refine ⟨?_, rfl, rfl, by simp [rotLowPL, hk], ?_⟩
    · refine ⟨by simp [rotLowPL], ?_, ?_, ?_⟩
      · intro p hp
        simp only [rotLowPL, hk, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          exact ⟨by dsimp [rotLowPL]; omega, by dsimp; omega, by dsimp [rotLowPL]; omega,
            Or.inl (by dsimp; omega), fun x h1 h2 => by
              dsimp [PLPiece.apply_def, rotLowPL] at h1 h2 ⊢; omega⟩
      · intro x h1 h2
        simp only [rotLowPL, hk, ↓reduceIte] at h1 h2 ⊢
        set q : ℤ := ((2 ^ (k - 2) : ℕ) : ℤ)
        set h : ℤ := ((2 ^ (k - 1) : ℕ) : ℤ)
        set f : ℤ := ((2 ^ k : ℕ) : ℤ)
        by_cases c1 : x < q
        · exact ⟨⟨0, q, 2, 0⟩, by simp, h1, c1⟩
        · by_cases c2 : x < h
          · exact ⟨⟨q, h, 2, 1 - h⟩, by simp, by dsimp only; omega, c2⟩
          · by_cases c3 : x < h + q
            · exact ⟨⟨h, h + q, 2, -h⟩, by simp, by dsimp only; omega, c3⟩
            · exact ⟨⟨h + q, f, 2, 1 - f⟩, by simp, by dsimp only; omega, h2⟩
      · simp only [rotLowPL, hk, ↓reduceIte, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil,
          and_true, false_implies, implies_true]
        refine ⟨⟨⟨fun _ hx => by omega,
            Set.disjoint_left.mpr fun y ⟨x1, hx1, hx2, hy1⟩ ⟨x2, hx3, hx4, hy2⟩ => by
              dsimp only [PLPiece.apply_def] at hx1 hx2 hx3 hx4 hy1 hy2; omega⟩,
          ⟨fun _ hx => by omega,
            Set.disjoint_left.mpr fun y ⟨x1, hx1, hx2, hy1⟩ ⟨x2, hx3, hx4, hy2⟩ => by
              dsimp only [PLPiece.apply_def] at hx1 hx2 hx3 hx4 hy1 hy2; omega⟩,
          ⟨fun _ hx => by omega,
            Set.disjoint_left.mpr fun y ⟨x1, hx1, hx2, hy1⟩ ⟨x2, hx3, hx4, hy2⟩ => by
              dsimp only [PLPiece.apply_def] at hx1 hx2 hx3 hx4 hy1 hy2; omega⟩⟩,
          ⟨⟨fun _ hx => by omega,
            Set.disjoint_left.mpr fun y ⟨x1, hx1, hx2, hy1⟩ ⟨x2, hx3, hx4, hy2⟩ => by
              dsimp only [PLPiece.apply_def] at hx1 hx2 hx3 hx4 hy1 hy2; omega⟩,
          ⟨fun _ hx => by omega,
            Set.disjoint_left.mpr fun y ⟨x1, hx1, hx2, hy1⟩ ⟨x2, hx3, hx4, hy2⟩ => by
              dsimp only [PLPiece.apply_def] at hx1 hx2 hx3 hx4 hy1 hy2; omega⟩⟩,
          ⟨fun _ hx => by omega,
            Set.disjoint_left.mpr fun y ⟨x1, hx1, hx2, hy1⟩ ⟨x2, hx3, hx4, hy2⟩ => by
              dsimp only [PLPiece.apply_def] at hx1 hx2 hx3 hx4 hy1 hy2; omega⟩⟩
    · intro x hx
      have hk1_ne : k - 1 ≠ 0 := by omega
      have hdiv_mod : x = (x / 2 ^ (k - 1)) * 2 ^ (k - 1) + x % 2 ^ (k - 1) := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod x (2 ^ (k - 1))).symm
      set r := x % 2 ^ (k - 1)
      have hr_lt : r < 2 ^ (k - 1) := Nat.mod_lt x (Nat.two_pow_pos _)
      have hdiv_le : x / 2 ^ (k - 1) ≤ 1 :=
        Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
      simp only [rotLowPL, bitRotLow, PLMap.eval_def, hk, ↓reduceIte, bitRotLeft_def, hk1_ne]
      have hk2_eq : k - 1 - 1 = k - 2 := by omega
      rw [hk2_eq]
      set q : ℤ := ((2 ^ (k - 2) : ℕ) : ℤ)
      set h : ℤ := ((2 ^ (k - 1) : ℕ) : ℤ)
      set f : ℤ := ((2 ^ k : ℕ) : ℤ)
      by_cases hb : x < 2 ^ (k - 1)
      · have hdiv0 : x / 2 ^ (k - 1) = 0 := Nat.div_eq_of_lt hb
        rw [hdiv0, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hb]
        by_cases hxq : x < 2 ^ (k - 2)
        · have hc1 : (PLPiece.mk 0 q 2 0).contains x = true := by
            simp only [PLPiece.contains_def, decide_eq_true_eq, q]
            exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hxq⟩
          rw [List.find?_cons, hc1]
          dsimp only [PLPiece.apply_def]
          have hd0 : x / 2 ^ (k - 2) = 0 := Nat.div_eq_of_lt hxq
          have hm0 : 2 * x % 2 ^ (k - 1) = 2 * x := Nat.mod_eq_of_lt (by omega)
          rw [hd0, hm0]; simp only [add_zero, Nat.cast_mul, Nat.cast_ofNat]
        · have hc1 : (PLPiece.mk 0 q 2 0).contains x = false := by
            simp only [PLPiece.contains_def, decide_eq_false_iff_not, not_and_or, not_le, not_lt, q]
            exact Or.inr (Nat.cast_le.mpr (by omega))
          have hc2 : (PLPiece.mk q h 2 (1 - h)).contains x = true := by
            simp only [PLPiece.contains_def, decide_eq_true_eq, q, h]
            exact ⟨Nat.cast_le.mpr (by omega), Nat.cast_lt.mpr hb⟩
          rw [List.find?_cons, hc1, List.find?_cons, hc2]
          dsimp only [PLPiece.apply_def]
          have hd1 : x / 2 ^ (k - 2) = 1 := Nat.le_antisymm
            (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega)))
            ((Nat.le_div_iff_mul_le hq_pos).mpr (by omega))
          have hm1 : 2 * x % 2 ^ (k - 1) = 2 * x - 2 ^ (k - 1) := by
            have hs : 2 * x = 2 ^ (k - 1) + (2 * x - 2 ^ (k - 1)) := by omega
            conv_lhs => rw [hs]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hd1, hm1]
          have hsubZ : ((2 * x - 2 ^ (k - 1) : ℕ) : ℤ) = 2 * (x : ℤ) - h := by
            rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
          push_cast; linarith
      · have hdiv1 : x / 2 ^ (k - 1) = 1 := Nat.le_antisymm hdiv_le
          ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega))
        have hrx : x = 2 ^ (k - 1) + r := by rw [hdiv1, Nat.one_mul] at hdiv_mod; exact hdiv_mod
        rw [hdiv1, Nat.one_mul]
        have hc1 : (PLPiece.mk 0 q 2 0).contains x = false := by
          simp only [PLPiece.contains_def, decide_eq_false_iff_not, not_and_or, not_le, not_lt, q]
          exact Or.inr (Nat.cast_le.mpr (by omega))
        have hc2 : (PLPiece.mk q h 2 (1 - h)).contains x = false := by
          simp only [PLPiece.contains_def, decide_eq_false_iff_not, not_and_or, not_le, not_lt, h]
          exact Or.inr (Nat.cast_le.mpr (by omega))
        by_cases hrq : r < 2 ^ (k - 2)
        · have hc3 : (PLPiece.mk h (h + q) 2 (-h)).contains x = true := by
            simp only [PLPiece.contains_def, decide_eq_true_eq, h, q]
            exact ⟨Nat.cast_le.mpr (by omega),
              by exact_mod_cast (by omega : x < 2 ^ (k - 1) + 2 ^ (k - 2))⟩
          rw [List.find?_cons, hc1, List.find?_cons, hc2, List.find?_cons, hc3]
          dsimp only [PLPiece.apply_def]
          have hd0 : r / 2 ^ (k - 2) = 0 := Nat.div_eq_of_lt hrq
          have hm0 : 2 * r % 2 ^ (k - 1) = 2 * r := Nat.mod_eq_of_lt (by omega)
          rw [hd0, hm0]
          have hxZ : (x : ℤ) = h + (r : ℤ) := by dsimp only [h]; exact_mod_cast hrx
          push_cast; linarith
        · have hc3 : (PLPiece.mk h (h + q) 2 (-h)).contains x = false := by
            simp only [PLPiece.contains_def, decide_eq_false_iff_not, not_and_or, not_le, not_lt, h,
              q]
            exact Or.inr (by exact_mod_cast (by omega : 2 ^ (k - 1) + 2 ^ (k - 2) ≤ x))
          have hc4 : (PLPiece.mk (h + q) f 2 (1 - f)).contains x = true := by
            simp only [PLPiece.contains_def, decide_eq_true_eq, h, q, f]
            exact ⟨by exact_mod_cast (by omega : 2 ^ (k - 1) + 2 ^ (k - 2) ≤ x),
              Nat.cast_lt.mpr hx⟩
          rw [List.find?_cons, hc1, List.find?_cons, hc2, List.find?_cons, hc3,
            List.find?_cons, hc4]
          dsimp only [PLPiece.apply_def]
          have hd1 : r / 2 ^ (k - 2) = 1 := Nat.le_antisymm
            (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega)))
            ((Nat.le_div_iff_mul_le hq_pos).mpr (by omega))
          have hm1 : 2 * r % 2 ^ (k - 1) = 2 * r - 2 ^ (k - 1) := by
            have hs : 2 * r = 2 ^ (k - 1) + (2 * r - 2 ^ (k - 1)) := by omega
            conv_lhs => rw [hs]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hd1, hm1]
          have hxZ : (x : ℤ) = h + (r : ℤ) := by dsimp only [h]; exact_mod_cast hrx
          have hsubZ : ((2 * r - 2 ^ (k - 1) : ℕ) : ℤ) = 2 * (r : ℤ) - h := by
            rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
          push_cast; linarith

/-! ### Bit-level semantics of `bitRotLeft` and `bitRotLow` -/

/-- The bit permutation on `Fin k` induced by one left circular shift (`rotLeftPL k`):
moves bit `i` to `(i + 1) % k`. -/
@[expose] public def rotLeftPerm (k : ℕ) : Equiv.Perm (Fin k) where
  toFun i := ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.isLt; omega))⟩
  invFun j := ⟨(j.val + k - 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := j.isLt; omega))⟩
  left_inv i := by
    ext; dsimp only
    have hi := i.isLt
    by_cases h : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + k - 1 = i.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.val + 1 = k := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv j := by
    ext; dsimp only
    have hj := j.isLt
    by_cases h : j.val = 0
    · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (show k - 1 < k by omega),
        show k - 1 + 1 = k by omega, Nat.mod_self]
    · rw [show j.val + k - 1 = (j.val - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show j.val - 1 < k by omega),
        show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]

/-- The bit permutation on `Fin k` induced by one low-bit left circular shift (`rotLowPL k`):
fixes bit `k - 1` and moves bit `i < k - 1` to `(i + 1) % (k - 1)`. -/
@[expose] public def rotLowPerm (k : ℕ) : Equiv.Perm (Fin k) where
  toFun i :=
    if h : i.val + 1 < k then
      ⟨(i.val + 1) % (k - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
    else i
  invFun j :=
    if h : j.val + 1 < k then
      ⟨(j.val + (k - 1) - 1) % (k - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
    else j
  left_inv i := by
    ext; dsimp only
    by_cases h : i.val + 1 < k
    · have h1 : (i.val + 1) % (k - 1) + 1 < k := by
        have := Nat.mod_lt (i.val + 1) (by omega : 0 < k - 1); omega
      simp only [h, h1, ↓reduceDIte]
      by_cases h2 : i.val + 1 < k - 1
      · rw [Nat.mod_eq_of_lt h2, show i.val + 1 + (k - 1) - 1 = i.val + (k - 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val < k - 1 by omega)]
      · have heq : i.val + 1 = k - 1 := by omega
        rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (show k - 1 - 1 < k - 1 by omega)]
        omega
    · simp [h]
  right_inv j := by
    ext; dsimp only
    by_cases h : j.val + 1 < k
    · have h1 : (j.val + (k - 1) - 1) % (k - 1) + 1 < k := by
        have := Nat.mod_lt (j.val + (k - 1) - 1) (by omega : 0 < k - 1); omega
      simp only [h, h1, ↓reduceDIte]
      by_cases h0 : j.val = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show k - 1 - 1 < k - 1 by omega),
          show k - 1 - 1 + 1 = k - 1 by omega, Nat.mod_self]
      · rw [show j.val + (k - 1) - 1 = (j.val - 1) + (k - 1) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show j.val - 1 < k - 1 by omega),
          show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt (show j.val < k - 1 by omega)]
    · simp [h]

/-- Apply a bit permutation `π : Equiv.Perm (Fin k)` to a `k`-bit natural `x < 2 ^ k`:
bit `π i` of `applyBitPerm π x` equals bit `i` of `x` (i.e., bit `j` is `x.testBit (π.symm j)`). -/
@[expose] public def applyBitPerm {k : ℕ} (π : Equiv.Perm (Fin k)) (x : ℕ) : ℕ :=
  (List.finRange k).foldl (fun acc j => if x.testBit (π.symm j).val then acc + 2 ^ j.val else acc) 0

private theorem testBit_mul_two_pow_add {q r m : ℕ} (hr : r < 2 ^ m) (t : ℕ) :
    (q * 2 ^ m + r).testBit t = if t < m then r.testBit t else q.testBit (t - m) := by
  by_cases ht : t < m
  · simp only [ht, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ m = 2 ^ (m - t) * 2 ^ t := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt ht)]
    have hdiv : (q * 2 ^ m + r) / 2 ^ t = q * 2 ^ (m - t) + r / 2 ^ t := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (q * 2 ^ (m - t)) (2 ^ t),
        Nat.mul_add_div (Nat.two_pow_pos t)]
    have heven : 2 ∣ 2 ^ (m - t) := by
      rw [show m - t = (m - t - 1) + 1 by omega, pow_succ']
      exact dvd_mul_right 2 _
    obtain ⟨c, hc⟩ := heven
    rw [hdiv, hc, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc, Nat.mul_add_mod]
  · simp only [ht, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hge : m ≤ t := Nat.le_of_not_lt ht
    have hpow : 2 ^ t = 2 ^ m * 2 ^ (t - m) := by
      rw [← pow_add, Nat.add_sub_of_le hge]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm q (2 ^ m),
      Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem add_two_pow_testBit {acc a : ℕ} (ha0 : acc.testBit a = false) (i : ℕ) :
    (acc + 2 ^ a).testBit i = if i = a then true else acc.testBit i := by
  have hmod0 : (acc / 2 ^ a) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at ha0
    omega
  have hsplit : acc = (acc / 2 ^ a) * 2 ^ a + acc % 2 ^ a := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod acc (2 ^ a)).symm
  have hadd : acc + 2 ^ a = (acc / 2 ^ a + 1) * 2 ^ a + acc % 2 ^ a := by
    calc acc + 2 ^ a
        = (acc / 2 ^ a) * 2 ^ a + acc % 2 ^ a + 2 ^ a := by rw [← hsplit]
      _ = (acc / 2 ^ a + 1) * 2 ^ a + acc % 2 ^ a := by ring
  rw [hadd, testBit_mul_two_pow_add (Nat.mod_lt _ (Nat.two_pow_pos a))]
  by_cases hi : i < a
  · have hne : i ≠ a := by omega
    simp only [hi, hne, ↓reduceIte, Nat.testBit_mod_two_pow, decide_true, Bool.true_and]
  · simp only [hi, ↓reduceIte]
    by_cases heq : i = a
    · subst heq
      simp only [↓reduceIte, Nat.sub_self, Nat.testBit_zero, decide_eq_true_eq]
      omega
    · simp only [heq, ↓reduceIte]
      have hge : 1 ≤ i - a := by omega
      have hdiv2 : (acc / 2 ^ a + 1) / 2 = (acc / 2 ^ a) / 2 := by omega
      have hsub : i - a = (i - a - 1) + 1 := by omega
      rw [hsub, Nat.testBit_succ, hdiv2, ← Nat.testBit_succ, ← Nat.add_one, ← hsub,
        Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

public theorem testBit_applyBitPerm {k : ℕ} (π : Equiv.Perm (Fin k)) (x : ℕ) (j : Fin k) :
    (applyBitPerm π x).testBit j.val = x.testBit (π.symm j).val := by
  have hgen : ∀ (l : List (Fin k)) (acc : ℕ), l.Nodup →
      (∀ a ∈ l, acc.testBit a.val = false) →
      ∀ m : Fin k,
        (l.foldl (fun a i => if x.testBit (π.symm i).val then a + 2 ^ i.val else a) acc).testBit
            m.val =
          if m ∈ l then x.testBit (π.symm m).val else acc.testBit m.val := by
    intro l
    induction l with
    | nil => intro acc _ _ m; simp
    | cons a as ih =>
      intro acc hnd hzero m
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      have ha0 : acc.testBit a.val = false := hzero a List.mem_cons_self
      set acc' := if x.testBit (π.symm a).val then acc + 2 ^ a.val else acc
      have hzero' : ∀ b ∈ as, acc'.testBit b.val = false := by
        intro b hb
        have hne : b.val ≠ a.val := fun h => hnd.1 (Fin.ext h ▸ hb)
        dsimp only [acc']
        split_ifs
        · rw [add_two_pow_testBit ha0, ite_eq_right hne]; exact hzero b (List.mem_cons_of_mem _ hb)
        · exact hzero b (List.mem_cons_of_mem _ hb)
      rw [ih acc' hnd.2 hzero' m]
      by_cases hm : m ∈ as
      · have hma : m ∈ a :: as := List.mem_cons_of_mem _ hm
        simp [hm, hma]
      · by_cases hma : m = a
        · subst hma
          simp only [hm, ↓reduceIte, List.mem_cons_self, acc']
          split_ifs with hbit
          · rw [add_two_pow_testBit ha0, ite_eq_left rfl, hbit]
          · rw [ha0, Bool.eq_false_iff.mpr hbit]
        · have hnot : m ∉ a :: as := by simp [hm, hma]
          have hne : m.val ≠ a.val := fun h => hma (Fin.ext h)
          simp only [hm, hnot, ↓reduceIte, acc']
          split_ifs
          · rw [add_two_pow_testBit ha0, ite_eq_right hne]
          · rfl
  have := hgen (List.finRange k) 0 (List.nodup_finRange k) (fun _ _ => Nat.zero_testBit _) j
  simpa [applyBitPerm, List.mem_finRange] using this

public theorem applyBitPerm_lt {k : ℕ} (π : Equiv.Perm (Fin k)) (x : ℕ) :
    applyBitPerm π x < 2 ^ k := by
  have hgen : ∀ (l : List (Fin k)) (acc : ℕ), l.Nodup →
      (∀ t ≥ k, acc.testBit t = false) →
      (∀ a ∈ l, acc.testBit a.val = false) →
      ∀ t ≥ k,
        (l.foldl (fun a i => if x.testBit (π.symm i).val then a + 2 ^ i.val else a) acc).testBit
            t = false := by
    intro l
    induction l with
    | nil => intro acc _ hge _ t ht; exact hge t ht
    | cons a as ih =>
      intro acc hnd hge hzero t ht
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      have ha0 : acc.testBit a.val = false := hzero a List.mem_cons_self
      set acc' := if x.testBit (π.symm a).val then acc + 2 ^ a.val else acc
      refine ih acc' hnd.2 (fun u hu => ?_) (fun b hb => ?_) t ht
      · have hne : u ≠ a.val := by have := a.isLt; omega
        dsimp only [acc']; split_ifs
        · rw [add_two_pow_testBit ha0, ite_eq_right hne]; exact hge u hu
        · exact hge u hu
      · have hne : b.val ≠ a.val := fun h => hnd.1 (Fin.ext h ▸ hb)
        dsimp only [acc']; split_ifs
        · rw [add_two_pow_testBit ha0, ite_eq_right hne]; exact hzero b (List.mem_cons_of_mem _ hb)
        · exact hzero b (List.mem_cons_of_mem _ hb)
  have hge := hgen (List.finRange k) 0 (List.nodup_finRange k)
    (fun _ _ => Nat.zero_testBit _) (fun _ _ => Nat.zero_testBit _)
  by_contra hnot
  have hle : 2 ^ k ≤ applyBitPerm π x := Nat.le_of_not_lt hnot
  have hne : applyBitPerm π x ≠ 0 := by have := Nat.two_pow_pos k; omega
  have hlog : k ≤ Nat.log2 (applyBitPerm π x) := by rw [Nat.le_log2 hne]; exact hle
  have hdiv1 : applyBitPerm π x / 2 ^ Nat.log2 (applyBitPerm π x) = 1 := by
    have hlo : 2 ^ Nat.log2 (applyBitPerm π x) ≤ applyBitPerm π x := Nat.log2_self_le hne
    have hhi : applyBitPerm π x < 2 ^ (Nat.log2 (applyBitPerm π x) + 1) := Nat.lt_log2_self
    rw [pow_succ] at hhi
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hhi))
      ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega))
  have htop : (applyBitPerm π x).testBit (Nat.log2 (applyBitPerm π x)) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv1]; rfl
  have hf : (applyBitPerm π x).testBit (Nat.log2 (applyBitPerm π x)) = false := hge _ hlog
  rw [htop] at hf; cases hf

public theorem nat_eq_of_testBit_lt {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : ∀ j : Fin k, x.testBit j.val = y.testBit j.val) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact h ⟨i, hi⟩
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))]

public theorem applyBitPerm_one {k x : ℕ} (hx : x < 2 ^ k) :
    applyBitPerm (1 : Equiv.Perm (Fin k)) x = x :=
  nat_eq_of_testBit_lt (applyBitPerm_lt 1 x) hx fun j => by
    rw [testBit_applyBitPerm]; rfl

public theorem applyBitPerm_mul {k : ℕ} (π₁ π₂ : Equiv.Perm (Fin k)) (x : ℕ) :
    applyBitPerm (π₁ * π₂) x = applyBitPerm π₁ (applyBitPerm π₂ x) :=
  nat_eq_of_testBit_lt (applyBitPerm_lt _ x) (applyBitPerm_lt _ _) fun j => by
    rw [testBit_applyBitPerm, testBit_applyBitPerm, testBit_applyBitPerm]
    rfl

private theorem testBit_bitRotLeft {k x : ℕ} (hx : x < 2 ^ k) (j : Fin k) :
    (bitRotLeft k x).testBit j.val = x.testBit ((rotLeftPerm k).symm j).val := by
  have hk : 1 ≤ k := by have := j.isLt; omega
  have hk0 : k ≠ 0 := by omega
  simp only [bitRotLeft_def, hk0, ↓reduceIte, rotLeftPerm, Equiv.coe_fn_symm_mk]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hmsb_le : x / 2 ^ (k - 1) ≤ 1 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
  have hmod_even : (2 * x) % 2 ^ k = 2 * (x % 2 ^ (k - 1)) := by
    rw [hpow, Nat.mul_mod_mul_left]
  rw [hmod_even]
  have hbit_add : ∀ t, (2 * (x % 2 ^ (k - 1)) + x / 2 ^ (k - 1)).testBit t =
      if t = 0 then decide (x / 2 ^ (k - 1) = 1) else (x % 2 ^ (k - 1)).testBit (t - 1) := by
    intro t
    cases t with
    | zero =>
      simp only [Nat.testBit_zero, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod,
        ↓reduceIte]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmsb_le with h0 | h1
      · simp [h0]
      · simp [h1]
    | succ t =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.testBit_succ]
      have hdiv2 : (2 * (x % 2 ^ (k - 1)) + x / 2 ^ (k - 1)) / 2 = x % 2 ^ (k - 1) := by
        rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega : x / 2 ^ (k - 1) < 2),
          Nat.add_zero]
      rw [hdiv2]
  rw [hbit_add]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmsb_le with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp only [hj0, ↓reduceIte]
    have hj_lt : j.val - 1 < k - 1 := by have := j.isLt; omega
    have hidx : (j.val + k - 1) % k = j.val - 1 := by
      rw [show j.val + k - 1 = (j.val - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hidx, Nat.testBit_mod_two_pow, decide_eq_true hj_lt, Bool.true_and]

private theorem bitRotLeft_eq_applyBitPerm {k x : ℕ} (hx : x < 2 ^ k) :
    bitRotLeft k x = applyBitPerm (rotLeftPerm k) x := by
  have hlt : bitRotLeft k x < 2 ^ k := by
    simp only [bitRotLeft_def]; split_ifs with hk
    · exact hx
    · have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have h1 : (2 * x) % 2 ^ k = 2 * (x % 2 ^ (k - 1)) := by rw [hpow, Nat.mul_mod_mul_left]
      have h2 : x % 2 ^ (k - 1) < 2 ^ (k - 1) := Nat.mod_lt x (Nat.two_pow_pos _)
      have h3 : x / 2 ^ (k - 1) ≤ 1 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
      omega
  exact nat_eq_of_testBit_lt hlt (applyBitPerm_lt _ x) fun j => by
    rw [testBit_bitRotLeft hx j, testBit_applyBitPerm]

private theorem bitRotLow_eq_applyBitPerm {k x : ℕ} (hx : x < 2 ^ k) :
    bitRotLow k x = applyBitPerm (rotLowPerm k) x := by
  by_cases hk : k ≤ 1
  · have hperm1 : rotLowPerm k = 1 := by
      ext i; simp only [rotLowPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
      have : ¬ (i.val + 1 < k) := by have := i.isLt; omega
      simp [this]
    rw [hperm1, applyBitPerm_one hx]
    simp [bitRotLow, hk]
  · have hk2 : 2 ≤ k := by omega
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    set r := x % 2 ^ (k - 1)
    have hr_lt : r < 2 ^ (k - 1) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hrot_lt : bitRotLeft (k - 1) r < 2 ^ (k - 1) := by
      rw [bitRotLeft_eq_applyBitPerm hr_lt]; exact applyBitPerm_lt _ _
    have hdiv_le : x / 2 ^ (k - 1) ≤ 1 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
    have hmul_le : (x / 2 ^ (k - 1)) * 2 ^ (k - 1) ≤ 2 ^ (k - 1) := by nlinarith
    have hlt : bitRotLow k x < 2 ^ k := by
      simp only [bitRotLow, hk, ↓reduceIte]
      have hrot_lt' : bitRotLeft (k - 1) (x % 2 ^ (k - 1)) < 2 ^ (k - 1) := hrot_lt
      omega
    refine nat_eq_of_testBit_lt hlt (applyBitPerm_lt _ x) fun j => ?_
    rw [testBit_applyBitPerm]
    simp only [bitRotLow, hk, ↓reduceIte, rotLowPerm, Equiv.coe_fn_symm_mk]
    rw [testBit_mul_two_pow_add hrot_lt]
    by_cases hj : j.val + 1 < k
    · have hj' : j.val < k - 1 := by omega
      simp only [hj, hj', ↓reduceDIte, ↓reduceIte]
      have hbl := testBit_bitRotLeft hr_lt ⟨j.val, hj'⟩
      simp only [rotLeftPerm, Equiv.coe_fn_symm_mk] at hbl
      rw [hbl, Nat.testBit_mod_two_pow]
      have hlt' : (j.val + (k - 1) - 1) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
      simp [hlt']
    · have hjeq : j.val = k - 1 := by have := j.isLt; omega
      have hnot : ¬ (j.val < k - 1) := by omega
      simp only [hj, hnot, ↓reduceDIte, ↓reduceIte]
      rw [hjeq, Nat.sub_self, Nat.testBit_div_two_pow, Nat.zero_add]

/-! ### Constructive MSB-moving PLB sequence and Lemma 24 (`lem:plb-permute`) -/

/-- One atomic step moving the bit currently at position `i` to the MSB `k - 1` while shifting
any contiguous top block of bits down and back up to `[k - m - 1, k - 2]`. -/
@[expose] public def movePosToMSBPLBs (k i : ℕ) : List PLMap :=
  List.replicate (k - 1 - i) (rotLeftPL k) ++ List.replicate i (rotLowPL k)

/-- Exact inverse of `movePosToMSBPLBs k i`. -/
@[expose] public def movePosToMSBInvPLBs (k i : ℕ) : List PLMap :=
  List.replicate (if i = 0 ∨ k ≤ 1 then 0 else k - 1 - i) (rotLowPL k) ++
  List.replicate (if k ≤ 1 then 0 else (i + 1) % k) (rotLeftPL k)

/-- The permutation on `Fin k` realized by `movePosToMSBPLBs k i`. -/
@[expose] public def movePosToMSBPerm (k i : ℕ) : Equiv.Perm (Fin k) :=
  (rotLowPerm k) ^ i * (rotLeftPerm k) ^ (k - 1 - i)

private theorem rotLeftPerm_pow_val (k r : ℕ) (a : Fin k) :
    ((rotLeftPerm k ^ r) a).val = (a.val + r) % k := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt a.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hstep (b : Fin k) : ((rotLeftPerm k) b).val = (b.val + 1) % k := rfl
    rw [hstep, ih, Nat.mod_add_mod, add_assoc]

private theorem rotLowPerm_pow_val (k r : ℕ) (a : Fin k) :
    ((rotLowPerm k ^ r) a).val =
      if a.val + 1 < k then (a.val + r) % (k - 1) else a.val := by
  have hstep (b : Fin k) :
      ((rotLowPerm k) b).val = if b.val + 1 < k then (b.val + 1) % (k - 1) else b.val := by
    dsimp only [rotLowPerm, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  induction r with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.add_zero]
    split_ifs with h
    · exact (Nat.mod_eq_of_lt (by omega)).symm
    · rfl
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
    by_cases h : a.val + 1 < k
    · have hlt : (a.val + r) % (k - 1) + 1 < k := by
        have := Nat.mod_lt (a.val + r) (by omega : 0 < k - 1); omega
      simp only [h, hlt, ↓reduceIte]
      rw [Nat.mod_add_mod, add_assoc]
    · simp only [h, ↓reduceIte]

private theorem rotLeftPerm_pow_k (k : ℕ) : (rotLeftPerm k) ^ k = 1 := by
  ext a
  rw [rotLeftPerm_pow_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  rfl

private theorem rotLowPerm_pow_sub_one (k : ℕ) : (rotLowPerm k) ^ (k - 1) = 1 := by
  ext a
  rw [rotLowPerm_pow_val]
  split_ifs with h
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; rfl
  · rfl

private theorem movePosToMSBPerm_self {k i : ℕ} (hi : i < k) :
    (movePosToMSBPerm k i ⟨i, hi⟩).val = k - 1 := by
  unfold movePosToMSBPerm
  rw [Equiv.Perm.mul_apply, rotLowPerm_pow_val, rotLeftPerm_pow_val]
  have h1 : (i + (k - 1 - i)) % k = k - 1 := by
    rw [show i + (k - 1 - i) = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hnot : ¬ (k - 1 + 1 < k) := by omega
  rw [h1, ite_eq_right hnot]

private theorem movePosToMSBPerm_top {k i p : ℕ} (hi : i < p) (hp : p < k) :
    (movePosToMSBPerm k i ⟨p, hp⟩).val = p - 1 := by
  unfold movePosToMSBPerm
  rw [Equiv.Perm.mul_apply, rotLowPerm_pow_val, rotLeftPerm_pow_val]
  have h1 : (p + (k - 1 - i)) % k = p - 1 - i := by
    rw [show p + (k - 1 - i) = (p - 1 - i) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  have h2 : p - 1 - i + 1 < k := by omega
  rw [ite_eq_left h2, show p - 1 - i + i = p - 1 by omega, Nat.mod_eq_of_lt (by omega)]

public theorem evalPLBSeq_append (Ts₁ Ts₂ : List PLMap) (x : ℤ) :
    evalPLBSeq (Ts₁ ++ Ts₂) x = evalPLBSeq Ts₂ (evalPLBSeq Ts₁ x) := by
  simp [evalPLBSeq_def, List.foldl_append]

private theorem evalPLBSeq_replicate_rotLeft (k r x : ℕ) (hx : x < 2 ^ k) :
    evalPLBSeq (List.replicate r (rotLeftPL k)) x =
      (applyBitPerm ((rotLeftPerm k) ^ r) x : ℤ) := by
  induction r generalizing x with
  | zero => simp [evalPLBSeq_def, applyBitPerm_one hx]
  | succ r ih =>
    rw [List.replicate_succ, evalPLBSeq_def, List.foldl_cons]
    have h1 : (rotLeftPL k).eval x = (applyBitPerm (rotLeftPerm k) x : ℤ) := by
      by_cases hk : k = 0
      · subst hk
        have hx0 : x = 0 := by omega
        subst hx0
        have hperm : rotLeftPerm 0 = 1 := by ext i; exact Fin.elim0 i
        rw [hperm, applyBitPerm_one (by decide)]
        decide
      · rw [(obs_rot k (by omega)).2.2.2.2 x hx, bitRotLeft_eq_applyBitPerm hx]
    rw [h1]
    change evalPLBSeq (List.replicate r (rotLeftPL k)) _ = _
    rw [ih _ (applyBitPerm_lt _ _), ← applyBitPerm_mul, pow_succ]

private theorem evalPLBSeq_replicate_rotLow (k r x : ℕ) (hx : x < 2 ^ k) :
    evalPLBSeq (List.replicate r (rotLowPL k)) x =
      (applyBitPerm ((rotLowPerm k) ^ r) x : ℤ) := by
  induction r generalizing x with
  | zero => simp [evalPLBSeq_def, applyBitPerm_one hx]
  | succ r ih =>
    rw [List.replicate_succ, evalPLBSeq_def, List.foldl_cons]
    rw [(rotLowPL_spec k).2.2.2.2 x hx, bitRotLow_eq_applyBitPerm hx]
    change evalPLBSeq (List.replicate r (rotLowPL k)) _ = _
    rw [ih _ (applyBitPerm_lt _ _), ← applyBitPerm_mul, pow_succ]

private theorem evalPLBSeq_movePosToMSB {k i x : ℕ} (hx : x < 2 ^ k) :
    evalPLBSeq (movePosToMSBPLBs k i) x = (applyBitPerm (movePosToMSBPerm k i) x : ℤ) := by
  unfold movePosToMSBPLBs movePosToMSBPerm
  rw [evalPLBSeq_append, evalPLBSeq_replicate_rotLeft k _ x hx,
    evalPLBSeq_replicate_rotLow k _ _ (applyBitPerm_lt _ _), ← applyBitPerm_mul]

private theorem evalPLBSeq_movePosToMSBInv {k i x : ℕ} (hi : i < k) (hx : x < 2 ^ k) :
    evalPLBSeq (movePosToMSBInvPLBs k i) x =
      (applyBitPerm (movePosToMSBPerm k i)⁻¹ x : ℤ) := by
  unfold movePosToMSBInvPLBs movePosToMSBPerm
  rw [evalPLBSeq_append, evalPLBSeq_replicate_rotLow k _ x hx,
    evalPLBSeq_replicate_rotLeft k _ _ (applyBitPerm_lt _ _), ← applyBitPerm_mul]
  congr 2
  rw [mul_inv_rev]
  have h1 : (rotLowPerm k) ^ (if i = 0 ∨ k ≤ 1 then 0 else k - 1 - i) = ((rotLowPerm k) ^ i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    split_ifs with h
    · rcases h with rfl | hk1
      · simp
      · have hi0 : i = 0 := by omega
        subst hi0; simp
    · rw [show k - 1 - i + i = k - 1 by omega, rotLowPerm_pow_sub_one]
  have h2 : (rotLeftPerm k) ^ (if k ≤ 1 then 0 else (i + 1) % k) =
      ((rotLeftPerm k) ^ (k - 1 - i))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    split_ifs with h
    · have hi0 : i = 0 := by omega
      have hsub : k - 1 - i = 0 := by omega
      rw [hsub]; simp
    · by_cases hi_top : i = k - 1
      · rw [hi_top, show k - 1 + 1 = k by omega, Nat.mod_self, show k - 1 - (k - 1) = 0 by omega]
        simp
      · rw [Nat.mod_eq_of_lt (by omega), show i + 1 + (k - 1 - i) = k by omega, rotLeftPerm_pow_k]
  rw [h1, h2]

/-- Constructive recursion moving a nodup list `cs : List (Fin k)` of bit positions into the top
`cs.length` MSB positions (in exact order: `cs[0]` goes to `k - 1`, `cs[1]` to `k - 2`, …,
`cs[r - 1]` to `k - r`), returning `(forwardPLBs, inversePLBs, bitPerm)`. -/
@[expose] public def permuteToMSBsAux (k : ℕ) :
    List (Fin k) → List PLMap × List PLMap × Equiv.Perm (Fin k)
  | [] => ([], [], 1)
  | c :: cs =>
    let (fwd, inv, π) := permuteToMSBsAux k cs
    let i := (π c).val
    (fwd ++ movePosToMSBPLBs k i,
     movePosToMSBInvPLBs k i ++ inv,
     movePosToMSBPerm k i * π)

public theorem permuteToMSBsAux_spec (k : ℕ) (cs : List (Fin k)) (hnd : cs.Nodup) :
    let res := permuteToMSBsAux k cs
    (∀ T ∈ res.1, IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ) ∧ T.pieces.length ≤ 4) ∧
    (∀ T ∈ res.2.1, IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ) ∧ T.pieces.length ≤ 4) ∧
    res.1.length ≤ cs.length * k ∧
    res.2.1.length ≤ 2 * cs.length * k ∧
    (∀ x : ℕ, x < 2 ^ k → evalPLBSeq res.1 x = (applyBitPerm res.2.2 x : ℤ)) ∧
    (∀ x : ℕ, x < 2 ^ k → evalPLBSeq res.2.1 x = (applyBitPerm res.2.2⁻¹ x : ℤ)) ∧
    (∀ (j : ℕ) (hj : j < cs.length), (res.2.2 cs[j]).val = k - 1 - j) := by
  induction cs with
  | nil =>
    dsimp only [permuteToMSBsAux]
    refine ⟨fun _ h => (by cases h), fun _ h => (by cases h), by simp, by simp,
      fun x hx => by simp [evalPLBSeq_def, applyBitPerm_one hx],
      fun x hx => by simp [evalPLBSeq_def, applyBitPerm_one hx],
      fun j hj => (by simp at hj)⟩
  | cons c cs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hfwd_v, hinv_v, hfwd_len, hinv_len, hfwd_ev, hinv_ev, hpos⟩ := ih hnd.2
    have hi_lt : ((permuteToMSBsAux k cs).2.2 c).val < k := ((permuteToMSBsAux k cs).2.2 c).isLt
    set i := ((permuteToMSBsAux k cs).2.2 c).val with hi_def
    have hi_below : i < k - cs.length := by
      by_contra hge
      have hge' : k - cs.length ≤ i := Nat.le_of_not_lt hge
      set j := k - 1 - i
      have hj : j < cs.length := by omega
      have heq_val : ((permuteToMSBsAux k cs).2.2 cs[j]).val =
          ((permuteToMSBsAux k cs).2.2 c).val := by
        rw [hpos j hj]; dsimp only [j, i]; omega
      have heq : cs[j] = c := (permuteToMSBsAux k cs).2.2.injective (Fin.ext heq_val)
      exact hnd.1 (heq ▸ List.getElem_mem hj)
    have hmove_v : ∀ T ∈ movePosToMSBPLBs k i,
        IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ) ∧ T.pieces.length ≤ 4 := by
      intro T hT
      simp only [movePosToMSBPLBs, List.mem_append, List.mem_replicate] at hT
      rcases hT with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have h := rotLeftPL_valid k; exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩
      · have h := rotLowPL_spec k; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    have hmoveInv_v : ∀ T ∈ movePosToMSBInvPLBs k i,
        IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ) ∧ T.pieces.length ≤ 4 := by
      intro T hT
      simp only [movePosToMSBInvPLBs, List.mem_append, List.mem_replicate] at hT
      rcases hT with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have h := rotLowPL_spec k; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      · have h := rotLeftPL_valid k; exact ⟨h.1, h.2.1, h.2.2.1, by omega⟩
    dsimp only [permuteToMSBsAux]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro T hT
      rcases List.mem_append.mp hT with h1 | h2
      · exact hfwd_v T h1
      · exact hmove_v T h2
    · intro T hT
      rcases List.mem_append.mp hT with h1 | h2
      · exact hmoveInv_v T h1
      · exact hinv_v T h2
    · simp only [List.length_append, movePosToMSBPLBs, List.length_replicate, List.length_cons]
      have hmul : (cs.length + 1) * k = cs.length * k + k := by ring
      omega
    · simp only [List.length_append, movePosToMSBInvPLBs, List.length_replicate, List.length_cons]
      have h1 : (if i = 0 ∨ k ≤ 1 then 0 else k - 1 - i) ≤ k := by split_ifs <;> omega
      have h2 : (if k ≤ 1 then 0 else (i + 1) % k) ≤ k := by
        split_ifs
        · omega
        · exact Nat.le_of_lt (Nat.mod_lt _ (by omega))
      have hmul : 2 * (cs.length + 1) * k = 2 * cs.length * k + 2 * k := by ring
      calc (if i = 0 ∨ k ≤ 1 then 0 else k - 1 - i) + (if k ≤ 1 then 0 else (i + 1) % k) +
            (permuteToMSBsAux k cs).2.1.length
          ≤ k + k + 2 * cs.length * k := by omega
        _ = 2 * (cs.length + 1) * k := by omega
    · intro x hx
      rw [evalPLBSeq_append, hfwd_ev x hx, evalPLBSeq_movePosToMSB (applyBitPerm_lt _ _),
        ← applyBitPerm_mul]
    · intro x hx
      rw [evalPLBSeq_append, evalPLBSeq_movePosToMSBInv hi_lt hx,
        hinv_ev _ (applyBitPerm_lt _ _), ← applyBitPerm_mul, mul_inv_rev]
    · intro j hj
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, Equiv.Perm.mul_apply]
        have hself := movePosToMSBPerm_self hi_lt
        rw [Fin.eta] at hself
        exact hself
      | succ j =>
        simp only [List.getElem_cons_succ, Equiv.Perm.mul_apply]
        have hj' : j < cs.length := by simp at hj; omega
        have hp_eq := hpos j hj'
        have h1 : i < ((permuteToMSBsAux k cs).2.2 cs[j]).val := by omega
        have h2 := movePosToMSBPerm_top h1 ((permuteToMSBsAux k cs).2.2 cs[j]).isLt
        rw [Fin.eta] at h2
        rw [← hi_def, h2, hp_eq]
        omega

/-- **Lemma 24 (`lem:plb-permute`)**: For any subset `C ⊆ Fin k` of bit positions in `k`-bit binary
values `[0, 2 ^ k)`, there exists a bit permutation `π : Equiv.Perm (Fin k)` mapping `C` onto the
`|C|` most significant bit positions `{j | k - |C| ≤ j.val}` such that both `applyBitPerm π` and
its inverse `applyBitPerm π⁻¹` are compositions of `≤ 2 * |C| * k` piecewise linear bijections on
`[0, 2 ^ k)` with at most `4` pieces each. -/
public theorem lem_plb_permute (k : ℕ) (C : Finset (Fin k)) :
    ∃ (π : Equiv.Perm (Fin k)) (TsFwd TsInv : List PLMap),
      (∀ c : Fin k, c ∈ C ↔ k - C.card ≤ (π c).val) ∧
      TsFwd.length ≤ C.card * k ∧
      TsInv.length ≤ 2 * C.card * k ∧
      (∀ T ∈ TsFwd, IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ) ∧ T.pieces.length ≤ 4) ∧
      (∀ T ∈ TsInv, IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ) ∧ T.pieces.length ≤ 4) ∧
      (∀ x : ℕ, x < 2 ^ k → evalPLBSeq TsFwd x = (applyBitPerm π x : ℤ)) ∧
      (∀ x : ℕ, x < 2 ^ k → evalPLBSeq TsInv x = (applyBitPerm π⁻¹ x : ℤ)) := by
  let cs := C.toList
  have hnd : cs.Nodup := C.nodup_toList
  have hlen : cs.length = C.card := Finset.length_toList C
  have hspec := permuteToMSBsAux_spec k cs hnd
  set res := permuteToMSBsAux k cs
  refine ⟨res.2.2, res.1, res.2.1, ?_, hlen ▸ hspec.2.2.1, hlen ▸ hspec.2.2.2.1,
    hspec.1, hspec.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩
  intro c
  constructor
  · intro hc
    have hmem : c ∈ cs := Finset.mem_toList.mpr hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [hspec.2.2.2.2.2.2 j hj]
    omega
  · intro hge
    set j := k - 1 - (res.2.2 c).val
    have hj : j < cs.length := by have := (res.2.2 c).isLt; omega
    have heq_val : (res.2.2 cs[j]).val = (res.2.2 c).val := by
      rw [hspec.2.2.2.2.2.2 j hj]; have := (res.2.2 c).isLt; omega
    have heq : cs[j] = c := res.2.2.injective (Fin.ext heq_val)
    exact Finset.mem_toList.mp (heq ▸ List.getElem_mem hj)

public theorem idPL_def (n : ℕ) :
    idPL n = { domLo := 0, domHi := (n : ℤ), pieces := [⟨0, (n : ℤ), 1, 0⟩] } := rfl

public theorem rotLowPL_def (k : ℕ) :
    rotLowPL k =
      { domLo := 0, domHi := (2 ^ k : ℕ),
        pieces := if k ≤ 1 then [⟨0, (2 ^ k : ℕ), 1, 0⟩]
          else
            let q : ℤ := (2 ^ (k - 2) : ℕ)
            let h : ℤ := (2 ^ (k - 1) : ℕ)
            let f : ℤ := (2 ^ k : ℕ)
            [⟨0, q, 2, 0⟩, ⟨q, h, 2, 1 - h⟩, ⟨h, h + q, 2, -h⟩, ⟨h + q, f, 2, 1 - f⟩] } := rfl

public theorem rotLowPerm_apply (k : ℕ) (i : Fin k) :
    rotLowPerm k i =
      if h : i.val + 1 < k then
        ⟨(i.val + 1) % (k - 1), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
      else i := rfl

public theorem movePosToMSBInvPLBs_def (k i : ℕ) :
    movePosToMSBInvPLBs k i =
      List.replicate (if i = 0 ∨ k ≤ 1 then 0 else k - 1 - i) (rotLowPL k) ++
      List.replicate (if k ≤ 1 then 0 else (i + 1) % k) (rotLeftPL k) := rfl

public theorem movePosToMSBPerm_def (k i : ℕ) :
    movePosToMSBPerm k i = (rotLowPerm k) ^ i * (rotLeftPerm k) ^ (k - 1 - i) := rfl

public theorem permuteToMSBsAux_nil (k : ℕ) : permuteToMSBsAux k [] = ([], [], 1) := rfl

public theorem permuteToMSBsAux_cons (k : ℕ) (c : Fin k) (cs : List (Fin k)) :
    permuteToMSBsAux k (c :: cs) =
      let (fwd, inv, π) := permuteToMSBsAux k cs
      let i := (π c).val
      (fwd ++ movePosToMSBPLBs k i,
       movePosToMSBInvPLBs k i ++ inv,
       movePosToMSBPerm k i * π) := rfl

end Papers.arxiv_2112_11607
