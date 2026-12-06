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

public import Papers.arxiv_2112_11607.ReductionBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Self-Inverse Bennett Pebble Game Machinery

This helper module provides the fixed-width register array, base-3 trit counter, slot decoder,
self-inverse Bennett pebble game (`bennettCore`), and all polynomial-time computability
certificates used by `FPPSPACEEquiv.lean` to prove **Theorem 13 (`thm:FPPS`)**:
`IB_canon = FP_PSPACE`.
-/

namespace Papers.arxiv_2112_11607

open Turing Turing.MultiTapeTM Cslib

/-! ### Fixed-width register array and XOR helpers -/

public theorem xorBits_invol {a b : List Bool} (h : a.length = b.length) :
    xorBits (xorBits a b) b = a := by
  induction a generalizing b with
  | nil => cases b <;> simp [xorBits_def] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [xorBits_def, List.zipWith_cons_cons, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact congrArg (x :: ·) (ih h)

/-- Read register `i` of fixed width `M` from a flat bitstring `regs`. -/
@[expose] public def getReg (regs : List Bool) (M i : ℕ) : List Bool :=
  (regs.drop (i * M)).take M

public theorem getReg_def (regs : List Bool) (M i : ℕ) :
    getReg regs M i = (regs.drop (i * M)).take M := rfl

/-- Overwrite register `i` of fixed width `M` in a flat bitstring `regs` with `val`. -/
@[expose] public def setReg (regs : List Bool) (M i : ℕ) (val : List Bool) : List Bool :=
  regs.take (i * M) ++ val ++ regs.drop ((i + 1) * M)

public theorem setReg_def (regs : List Bool) (M i : ℕ) (val : List Bool) :
    setReg regs M i val = regs.take (i * M) ++ val ++ regs.drop ((i + 1) * M) := rfl

public theorem length_getReg {regs : List Bool} {M m i : ℕ}
    (hlen : regs.length = m * M) (hi : i < m) :
    (getReg regs M i).length = M := by
  unfold getReg
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : (i + 1) * M ≤ m * M := Nat.mul_le_mul_right M hi
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

public theorem length_setReg {regs val : List Bool} {M m i : ℕ}
    (hlen : regs.length = m * M) (hi : i < m) (hval : val.length = M) :
    (setReg regs M i val).length = m * M := by
  unfold setReg
  have h1 : (i + 1) * M ≤ m * M := Nat.mul_le_mul_right M hi
  have h2 : i * M ≤ m * M := (Nat.mul_le_mul_right M (Nat.le_succ i)).trans h1
  have htake : (regs.take (i * M)).length = i * M := by simp [hlen, h2]
  have h3 : (i + 1) * M = i * M + M := by ring
  simp only [List.length_append, htake, hval, List.length_drop, hlen]
  omega

public theorem getReg_setReg_eq {regs val : List Bool} {M m i : ℕ}
    (hlen : regs.length = m * M) (hi : i < m) (hval : val.length = M) :
    getReg (setReg regs M i val) M i = val := by
  unfold getReg setReg
  have hle : i * M ≤ regs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right M (Nat.le_of_lt hi)
  have htake : (regs.take (i * M)).length = i * M := by simp [hle]
  rw [List.append_assoc, List.drop_left' htake, List.take_left' hval]

public theorem getReg_setReg_ne {regs val : List Bool} {M m i j : ℕ}
    (hlen : regs.length = m * M) (hi : i < m) (_hj : j < m) (hne : j ≠ i) (hval : val.length = M) :
    getReg (setReg regs M i val) M j = getReg regs M j := by
  unfold getReg setReg
  have hle_i : i * M ≤ regs.length := by rw [hlen]; exact Nat.mul_le_mul_right M (Nat.le_of_lt hi)
  have htake : (regs.take (i * M)).length = i * M := by simp [hle_i]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hjm : (j + 1) * M ≤ i * M := Nat.mul_le_mul_right M hlt
    rw [Nat.add_mul, Nat.one_mul] at hjm
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp [htake]; omega), List.drop_take, List.take_take,
      Nat.min_eq_left (by omega)]
  · have him : (i + 1) * M ≤ j * M := Nat.mul_le_mul_right M hgt
    have hpre : (regs.take (i * M) ++ val).length = (i + 1) * M := by
      simp [htake, hval, Nat.add_mul]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpre, List.drop_drop,
      show (i + 1) * M + (j * M - (i + 1) * M) = j * M by omega]

public theorem setReg_setReg_eq {regs val1 val2 : List Bool} {M m i : ℕ}
    (hlen : regs.length = m * M) (hi : i < m) (hv1 : val1.length = M) :
    setReg (setReg regs M i val1) M i val2 = setReg regs M i val2 := by
  unfold setReg
  have hle_i : i * M ≤ regs.length := by rw [hlen]; exact Nat.mul_le_mul_right M (Nat.le_of_lt hi)
  have htake : (regs.take (i * M)).length = i * M := by simp [hle_i]
  have hpre : (regs.take (i * M) ++ val1).length = (i + 1) * M := by
    simp [htake, hv1, Nat.add_mul]
  rw [List.append_assoc (regs.take (i * M)), List.take_left' htake,
    ← List.append_assoc (regs.take (i * M)), List.drop_left' hpre]

public theorem setReg_getReg (regs : List Bool) (M i : ℕ) :
    setReg regs M i (getReg regs M i) = regs := by
  unfold setReg getReg
  have h1 : regs.take (i * M) ++ (regs.drop (i * M)).take M = regs.take ((i + 1) * M) := by
    rw [Nat.add_mul, Nat.one_mul, List.take_add]
  rw [h1, List.take_append_drop]

/-- XOR `F (getReg regs M src)` into register `dst` of `regs`. -/
@[expose] public def xorReg (F : List Bool → List Bool) (M src dst : ℕ)
    (regs : List Bool) : List Bool :=
  setReg regs M dst (xorBits (getReg regs M dst) (F (getReg regs M src)))

public theorem xorReg_def (F : List Bool → List Bool) (M src dst : ℕ)
    (regs : List Bool) :
    xorReg F M src dst regs =
      setReg regs M dst (xorBits (getReg regs M dst) (F (getReg regs M src))) := rfl

public theorem length_xorReg {F : List Bool → List Bool} {M m src dst : ℕ} {regs : List Bool}
    (hF : ∀ u, (F u).length = M) (hlen : regs.length = m * M) (hdst : dst < m) :
    (xorReg F M src dst regs).length = m * M := by
  refine length_setReg hlen hdst ?_
  exact (length_xorBits (by rw [length_getReg hlen hdst, hF])).trans (length_getReg hlen hdst)

public theorem xorReg_invol {F : List Bool → List Bool} {M m src dst : ℕ} {regs : List Bool}
    (hF : ∀ u, (F u).length = M) (hlen : regs.length = m * M)
    (hsrc : src < m) (hdst : dst < m) (hne : src ≠ dst) :
    xorReg F M src dst (xorReg F M src dst regs) = regs := by
  unfold xorReg
  have hv1 : (xorBits (getReg regs M dst) (F (getReg regs M src))).length = M :=
    (length_xorBits (by rw [length_getReg hlen hdst, hF])).trans (length_getReg hlen hdst)
  have hsrc_eq : getReg (setReg regs M dst (xorBits (getReg regs M dst) (F (getReg regs M src))))
      M src = getReg regs M src :=
    getReg_setReg_ne hlen hdst hsrc hne hv1
  have hdst_eq : getReg (setReg regs M dst (xorBits (getReg regs M dst) (F (getReg regs M src))))
      M dst = xorBits (getReg regs M dst) (F (getReg regs M src)) :=
    getReg_setReg_eq hlen hdst hv1
  rw [hsrc_eq, hdst_eq, xorBits_invol (by rw [length_getReg hlen hdst, hF]),
    setReg_setReg_eq hlen hdst hv1, setReg_getReg]

/-! ### Base-3 trit counters and Bennett slot decoder -/

/-- Two-bit encoding of a base-3 digit (`0 ↦ [0,0]`, `1 ↦ [1,0]`, `2 ↦ [0,1]`). -/
@[expose] public def tritBits : ℕ → List Bool
  | 0 => [false, false]
  | 1 => [true, false]
  | _ => [false, true]

/-- Validity check: a bitstring consists of 2-bit pairs none of which is `[true, true]`. -/
@[expose] public def isValidTrits : List Bool → Bool
  | [] => true
  | b0 :: b1 :: rest => !(b0 && b1) && isValidTrits rest
  | _ => false

/-- Increment an LSB-first base-3 trit word modulo `3 ^ d` with carry `c`. -/
@[expose] public def incTritsAux : Bool → List Bool → List Bool
  | false, t => t
  | true, false :: false :: rest => true :: false :: rest
  | true, true :: false :: rest => false :: true :: rest
  | true, false :: true :: rest => false :: false :: incTritsAux true rest
  | true, t => t

/-- Decrement an LSB-first base-3 trit word modulo `3 ^ d` with borrow `c`. -/
@[expose] public def decTritsAux : Bool → List Bool → List Bool
  | false, t => t
  | true, false :: true :: rest => true :: false :: rest
  | true, true :: false :: rest => false :: false :: rest
  | true, false :: false :: rest => false :: true :: decTritsAux true rest
  | true, t => t

/-- Increment an LSB-first base-3 trit list (2 bits per trit) modulo `3^d`. -/
@[expose] public def incTrits (t : List Bool) : List Bool := incTritsAux true t
/-- Decrement an LSB-first base-3 trit list (2 bits per trit) modulo `3^d`. -/
@[expose] public def decTrits (t : List Bool) : List Bool := decTritsAux true t

/-- Encode `n` in `d` LSB-first base-3 trits (2 bits per trit). -/
@[expose] public def natToTrits : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, n => tritBits (n % 3) ++ natToTrits d (n / 3)

public theorem length_incTrits (t : List Bool) : (incTrits t).length = t.length := by
  unfold incTrits
  induction t using List.twoStepInduction with
  | nil => rfl
  | singleton b => cases b <;> rfl
  | cons_cons b0 b1 rest ih =>
    cases b0 <;> cases b1 <;> simp [incTritsAux, ih]

public theorem length_decTrits (t : List Bool) : (decTrits t).length = t.length := by
  unfold decTrits
  induction t using List.twoStepInduction with
  | nil => rfl
  | singleton b => cases b <;> rfl
  | cons_cons b0 b1 rest ih =>
    cases b0 <;> cases b1 <;> simp [decTritsAux, ih]

public theorem isValidTrits_incTrits {t : List Bool} (h : isValidTrits t = true) :
    isValidTrits (incTrits t) = true := by
  unfold incTrits
  induction t using List.twoStepInduction with
  | nil => rfl
  | singleton b => simp [isValidTrits] at h
  | cons_cons b0 b1 rest ih =>
    cases b0 <;> cases b1 <;> simp only [isValidTrits, incTritsAux, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.not_false, Bool.not_true] at h ⊢
    · exact h
    · exact ih h
    · exact h
    · exact absurd h (by decide)

public theorem isValidTrits_decTrits {t : List Bool} (h : isValidTrits t = true) :
    isValidTrits (decTrits t) = true := by
  unfold decTrits
  induction t using List.twoStepInduction with
  | nil => rfl
  | singleton b => simp [isValidTrits] at h
  | cons_cons b0 b1 rest ih =>
    cases b0 <;> cases b1 <;> simp only [isValidTrits, decTritsAux, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.not_false, Bool.not_true] at h ⊢
    · exact ih h
    · exact h
    · exact h
    · exact absurd h (by decide)

public theorem decTrits_incTrits {t : List Bool} (h : isValidTrits t = true) :
    decTrits (incTrits t) = t := by
  unfold decTrits incTrits
  induction t using List.twoStepInduction with
  | nil => rfl
  | singleton b => simp [isValidTrits] at h
  | cons_cons b0 b1 rest ih =>
    cases b0 <;> cases b1 <;> simp only [isValidTrits, incTritsAux, decTritsAux, Bool.and_false,
      Bool.false_and, Bool.and_true, Bool.true_and, Bool.not_false, Bool.not_true] at h ⊢
    exact congrArg (false :: true :: ·) (ih h)

public theorem incTrits_decTrits {t : List Bool} (h : isValidTrits t = true) :
    incTrits (decTrits t) = t := by
  unfold decTrits incTrits
  induction t using List.twoStepInduction with
  | nil => rfl
  | singleton b => simp [isValidTrits] at h
  | cons_cons b0 b1 rest ih =>
    cases b0 <;> cases b1 <;> simp only [isValidTrits, incTritsAux, decTritsAux, Bool.and_false,
      Bool.false_and, Bool.and_true, Bool.true_and, Bool.not_false, Bool.not_true] at h ⊢
    exact congrArg (false :: false :: ·) (ih h)

public theorem natToTrits_zero (d : ℕ) : natToTrits d 0 = List.replicate (2 * d) false := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [natToTrits, Nat.zero_mod, Nat.zero_div, tritBits, ih]
    rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
    rfl

public theorem length_natToTrits (d n : ℕ) : (natToTrits d n).length = 2 * d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    have htb : (tritBits (n % 3)).length = 2 := by
      rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;>
        simp [h, tritBits]
    simp [natToTrits, htb, ih]; omega

public theorem isValidTrits_natToTrits (d n : ℕ) : isValidTrits (natToTrits d n) = true := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;>
      simp [natToTrits, h, tritBits, isValidTrits, ih]

public theorem incTrits_natToTrits (d n : ℕ) :
    incTrits (natToTrits d n) = natToTrits d (n + 1) := by
  unfold incTrits
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
    · have hm : (n + 1) % 3 = 1 := by omega
      have hd : (n + 1) / 3 = n / 3 := by omega
      simp [natToTrits, h, hm, hd, tritBits, incTritsAux]
    · have hm : (n + 1) % 3 = 2 := by omega
      have hd : (n + 1) / 3 = n / 3 := by omega
      simp [natToTrits, h, hm, hd, tritBits, incTritsAux]
    · have hm : (n + 1) % 3 = 0 := by omega
      have hd : (n + 1) / 3 = n / 3 + 1 := by omega
      simp [natToTrits, h, hm, hd, tritBits, incTritsAux, ih]

public theorem natToTrits_mod (d n : ℕ) : natToTrits d (n % 3 ^ d) = natToTrits d n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ']
    have hmod : (n % (3 * 3 ^ d)) % 3 = n % 3 := Nat.mod_mod_of_dvd n ⟨3 ^ d, rfl⟩
    have hdiv : (n % (3 * 3 ^ d)) / 3 = (n / 3) % 3 ^ d := by rw [Nat.mod_mul_right_div_self]
    simp [natToTrits, hpow, hmod, hdiv, ih]

public theorem natToTrits_split (d k b : ℕ) (hk : k < 3 ^ d) :
    natToTrits (d + 1) (k + b * 3 ^ d) = natToTrits d k ++ tritBits (b % 3) := by
  induction d generalizing k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp [natToTrits]
  | succ d ih =>
    have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ']
    have hmod : (k + b * (3 * 3 ^ d)) % 3 = k % 3 := by
      rw [show k + b * (3 * 3 ^ d) = k + 3 * (b * 3 ^ d) by ring, Nat.add_mul_mod_self_left]
    have hdiv : (k + b * (3 * 3 ^ d)) / 3 = k / 3 + b * 3 ^ d := by
      rw [show k + b * (3 * 3 ^ d) = k + 3 * (b * 3 ^ d) by ring,
        Nat.add_mul_div_left _ _ (by decide)]
    have hk' : k / 3 < 3 ^ d := by rw [hpow] at hk; omega
    rw [hpow]
    conv_lhs => unfold natToTrits
    rw [hmod, hdiv, ih (k / 3) hk', ← List.append_assoc]
    rfl

/-- Decode the `(src, dst)` register pair from a reversed LSB-first trit word. -/
@[expose] public def decodeSlotRev : List Bool → ℕ → ℕ → ℕ → ℕ × ℕ
  | b1 :: b0 :: rest, src, dst, spare =>
    if !b1 && b0 then decodeSlotRev rest spare dst (spare + 1)
    else decodeSlotRev rest src spare (spare + 1)
  | _, src, dst, _ => (src, dst)

/-- Decode the `(src, dst)` register pair from an LSB-first trit word `t`. -/
@[expose] public def decodeSlot (t : List Bool) (src dst spare : ℕ) : ℕ × ℕ :=
  decodeSlotRev t.reverse src dst spare

public theorem decodeSlotRev_bounds (u : List Bool) (src dst spare : ℕ)
    (hsrc : src < spare) (hdst : dst < spare) (hne : src ≠ dst) :
    let p := decodeSlotRev u src dst spare
    p.1 < spare + u.length / 2 ∧ p.2 < spare + u.length / 2 ∧ p.1 ≠ p.2 := by
  induction u using List.twoStepInduction generalizing src dst spare with
  | nil => exact ⟨by simpa [decodeSlotRev] using hsrc, by simpa [decodeSlotRev] using hdst, hne⟩
  | singleton b =>
    exact ⟨by simpa [decodeSlotRev] using hsrc, by simpa [decodeSlotRev] using hdst, hne⟩
  | cons_cons b1 b0 rest ih =>
    dsimp only [decodeSlotRev]
    have hlen : (b1 :: b0 :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
    split_ifs
    · have h := ih spare dst (spare + 1) (by omega) (by omega) (by omega)
      refine ⟨by rw [hlen]; omega, by rw [hlen]; omega, h.2.2⟩
    · have h := ih src spare (spare + 1) (by omega) (by omega) (by omega)
      refine ⟨by rw [hlen]; omega, by rw [hlen]; omega, h.2.2⟩

public theorem decodeSlot_bounds (t : List Bool) (src dst spare : ℕ)
    (hsrc : src < spare) (hdst : dst < spare) (hne : src ≠ dst) :
    let p := decodeSlot t src dst spare
    p.1 < spare + t.length / 2 ∧ p.2 < spare + t.length / 2 ∧ p.1 ≠ p.2 := by
  simpa [decodeSlot, List.length_reverse] using
    decodeSlotRev_bounds t.reverse src dst spare hsrc hdst hne

/-! ### Abstract Bennett Pebble Game correctness -/

/-- One step of Bennett's pebble game on `(t, regs)` parameterized by `(src, dst, spare)`. -/
@[expose] public def bennettCore (F : List Bool → List Bool) (M src dst spare : ℕ)
    (st : List Bool × List Bool) : List Bool × List Bool :=
  let slot := decodeSlot st.1 src dst spare
  (incTrits st.1, xorReg F M slot.1 slot.2 st.2)

public theorem bennettCore_def (F : List Bool → List Bool) (M src dst spare : ℕ)
    (st : List Bool × List Bool) :
    bennettCore F M src dst spare st =
      let slot := decodeSlot st.1 src dst spare
      (incTrits st.1, xorReg F M slot.1 slot.2 st.2) := rfl

/-- Two flat register arrays of length `m * M` are equal if they agree on every register `q < m`. -/
private theorem eq_of_getReg_eq {a b : List Bool} {M m : ℕ}
    (ha : a.length = m * M) (hb : b.length = m * M)
    (hget : ∀ q < m, getReg a M q = getReg b M q) : a = b := by
  refine List.ext_getElem (ha.trans hb.symm) fun idx hidx1 hidx2 => ?_
  have hMpos : 0 < M := by
    by_contra h0; have hM : M = 0 := by omega
    rw [ha, hM, Nat.mul_zero] at hidx1; omega
  set q := idx / M
  set r := idx % M
  have hqr : idx = q * M + r := by
    dsimp only [q, r]
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod idx M).symm
  have hrM : r < M := Nat.mod_lt idx hMpos
  have hqm : q < m := (Nat.div_lt_iff_lt_mul hMpos).mpr (by omega)
  have hreg : ∀ (xs : List Bool) (hxs : xs.length = m * M) (hi : idx < xs.length),
      xs[idx]'hi = (getReg xs M q)[r]'(by rw [length_getReg hxs hqm]; exact hrM) := by
    intro xs hxs hi
    simp only [getReg, List.getElem_take, List.getElem_drop]
    congr 1
  rw [hreg a ha hidx1, hreg b hb hidx2]
  have hq := hget q hqm
  exact congrArg (fun l : List Bool => l.getD r false) hq |> fun h => by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, length_getReg ha hqm,
      length_getReg hb hqm, hrM] using h

/-- **Bennett Pebble Game induction**: iterating `bennettCore F M src dst spare` for `3 ^ d` steps
starting from counter `0` and zeroed spares `[spare, spare + d)` XORs `F^[2^d] R[src]` into
`R[dst]` and leaves the counter at `0` and every other register (including all spares) unchanged. -/
public theorem bennettCore_iterate_three_pow
    (F : List Bool → List Bool) (M m : ℕ) (hF : ∀ u, (F u).length = M) :
    ∀ (d src dst spare : ℕ) (regs : List Bool),
      regs.length = m * M →
      src < spare → dst < spare → src ≠ dst → spare + d ≤ m →
      (∀ j, spare ≤ j → j < spare + d → getReg regs M j = List.replicate M false) →
      (bennettCore F M src dst spare)^[3 ^ d] (natToTrits d 0, regs) =
        (natToTrits d 0,
          setReg regs M dst (xorBits (getReg regs M dst) (F^[2 ^ d] (getReg regs M src)))) := by
  intro d
  induction d with
  | zero =>
    intro src dst spare regs _ _ _ _ _ _
    simp [bennettCore, natToTrits, decodeSlot, decodeSlotRev, incTrits, incTritsAux, xorReg]
  | succ d ih =>
    intro src dst spare regs hlen hsrc hdst hne hsp hzeros
    have hlift : ∀ (b : ℕ) (hb : b < 3) (s' d' : ℕ),
        (∀ low, decodeSlot (low ++ tritBits b) src dst spare = decodeSlot low s' d' (spare + 1)) →
        ∀ (k : ℕ), k ≤ 3 ^ d → ∀ (r0 : List Bool),
          (bennettCore F M src dst spare)^[k] (natToTrits (d + 1) (b * 3 ^ d), r0) =
            let res := (bennettCore F M s' d' (spare + 1))^[k] (natToTrits d 0, r0)
            (if k = 3 ^ d then natToTrits (d + 1) ((b + 1) * 3 ^ d)
             else res.1 ++ tritBits b, res.2) := by
      intro b hb s' d' hdec k hk r0
      have hcnt : ∀ t, ((bennettCore F M s' d' (spare + 1))^[t] (natToTrits d 0, r0)).1 =
          natToTrits d t := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [Function.iterate_succ_apply', bennettCore, iht, incTrits_natToTrits]
      induction k with
      | zero =>
        have h3pos : 0 < 3 ^ d := Nat.pow_pos (by decide)
        have hne0 : (0 : ℕ) ≠ 3 ^ d := by omega
        have hsp0 := natToTrits_split d 0 b h3pos
        simp only [zero_add, Nat.mod_eq_of_lt hb] at hsp0
        simp [hne0, hsp0]
      | succ k ihk =>
        have hlt : k < 3 ^ d := by omega
        have hkne : k ≠ 3 ^ d := by omega
        rw [Function.iterate_succ_apply', ihk (by omega)]
        simp only [hkne, ↓reduceIte]
        rw [Function.iterate_succ_apply']
        set prev := (bennettCore F M s' d' (spare + 1))^[k] (natToTrits d 0, r0)
        have hprev1 : prev.1 = natToTrits d k := hcnt k
        dsimp only [bennettCore]
        rw [hdec prev.1]
        have hsp_k : prev.1 ++ tritBits b = natToTrits (d + 1) (k + b * 3 ^ d) := by
          rw [hprev1, natToTrits_split d k b hlt, Nat.mod_eq_of_lt hb]
        rw [hsp_k, incTrits_natToTrits]
        refine Prod.ext ?_ rfl
        by_cases htop : k + 1 = 3 ^ d
        · simp only [htop, ↓reduceIte]
          congr 1; rw [show k + b * 3 ^ d + 1 = (k + 1) + b * 3 ^ d by ring, htop]; ring
        · simp only [htop, ↓reduceIte]
          rw [show k + b * 3 ^ d + 1 = (k + 1) + b * 3 ^ d by ring,
            natToTrits_split d (k + 1) b (by omega), Nat.mod_eq_of_lt hb, hprev1,
            incTrits_natToTrits]
    have hdec0 : ∀ low, decodeSlot (low ++ tritBits 0) src dst spare =
        decodeSlot low src spare (spare + 1) := fun low => by
      simp [decodeSlot, tritBits, List.reverse_append, decodeSlotRev]
    have hdec1 : ∀ low, decodeSlot (low ++ tritBits 1) src dst spare =
        decodeSlot low spare dst (spare + 1) := fun low => by
      simp [decodeSlot, tritBits, List.reverse_append, decodeSlotRev]
    have hdec2 : ∀ low, decodeSlot (low ++ tritBits 2) src dst spare =
        decodeSlot low src spare (spare + 1) := fun low => by
      simp [decodeSlot, tritBits, List.reverse_append, decodeSlotRev]
    have h3pow : 3 ^ (d + 1) = 3 ^ d + (3 ^ d + 3 ^ d) := by rw [pow_succ]; omega
    rw [h3pow, Function.iterate_add_apply, Function.iterate_add_apply]
    set midVal := F^[2 ^ d] (getReg regs M src)
    have hmid_len : midVal.length = M := by
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      rw [show midVal = F^[2 ^ d] (getReg regs M src) from rfl,
        show 2 ^ d = (2 ^ d - 1) + 1 by omega, Function.iterate_succ_apply']
      exact hF _
    -- Phase 1: b = 0
    have hphase1 : (bennettCore F M src dst spare)^[3 ^ d] (natToTrits (d + 1) 0, regs) =
        (natToTrits (d + 1) (1 * 3 ^ d), setReg regs M spare midVal) := by
      have h1 := hlift 0 (by decide) src spare hdec0 (3 ^ d) le_rfl regs
      simp only [zero_mul, zero_add, ↓reduceIte] at h1
      rw [h1]
      have hih1 := ih src spare (spare + 1) regs hlen (by omega) (by omega) (by omega) (by omega)
        (fun j hj1 hj2 => hzeros j (by omega) (by omega))
      rw [hih1]
      have hsp0 : getReg regs M spare = List.replicate M false := hzeros spare le_rfl (by omega)
      have hxor0 : xorBits (List.replicate M false) midVal = midVal := by
        simpa [hmid_len] using xorBits_zero_left (u := midVal)
      exact Prod.ext rfl (by simp only [hsp0]; exact congrArg (setReg regs M spare) hxor0)
    rw [hphase1]
    set regs1 := setReg regs M spare midVal
    have hlen1 : regs1.length = m * M := length_setReg hlen (by omega) hmid_len
    have hsp_lt : spare < m := by omega
    have hdst_lt : dst < m := by omega
    have hsrc_lt : src < m := by omega
    -- Phase 2: b = 1
    have hphase2 : (bennettCore F M src dst spare)^[3 ^ d] (natToTrits (d + 1) (1 * 3 ^ d), regs1) =
        (natToTrits (d + 1) (2 * 3 ^ d),
          setReg regs1 M dst
            (xorBits (getReg regs M dst) (F^[2 ^ (d + 1)] (getReg regs M src)))) := by
      have h2 := hlift 1 (by decide) spare dst hdec1 (3 ^ d) le_rfl regs1
      simp only [↓reduceIte] at h2
      rw [h2]
      have hih2 := ih spare dst (spare + 1) regs1 hlen1
        (by omega) (by omega) (by omega) (by omega)
        (fun j hj1 hj2 => by
          rw [getReg_setReg_ne hlen hsp_lt (by omega) (by omega) hmid_len]
          exact hzeros j (by omega) (by omega))
      rw [hih2]
      have hr1_sp : getReg regs1 M spare = midVal := getReg_setReg_eq hlen hsp_lt hmid_len
      have hr1_dst : getReg regs1 M dst = getReg regs M dst :=
        getReg_setReg_ne hlen hsp_lt hdst_lt (by omega) hmid_len
      have hpow2 : F^[2 ^ d] midVal = F^[2 ^ (d + 1)] (getReg regs M src) := by
        dsimp only [midVal]
        rw [← Function.iterate_add_apply, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by
          rw [pow_succ]; omega]
      rw [hr1_sp, hr1_dst, hpow2]
    rw [hphase2]
    set outVal := xorBits (getReg regs M dst) (F^[2 ^ (d + 1)] (getReg regs M src))
    have hout_len : outVal.length = M := by
      have hpos : 0 < 2 ^ (d + 1) := Nat.two_pow_pos (d + 1)
      have hfl : (F^[2 ^ (d + 1)] (getReg regs M src)).length = M := by
        rw [show 2 ^ (d + 1) = (2 ^ (d + 1) - 1) + 1 by omega, Function.iterate_succ_apply']
        exact hF _
      exact (length_xorBits (by rw [length_getReg hlen hdst_lt, hfl])).trans
        (length_getReg hlen hdst_lt)
    set regs2 := setReg regs1 M dst outVal
    have hlen2 : regs2.length = m * M := length_setReg hlen1 hdst_lt hout_len
    -- Phase 3: b = 2
    have h3 := hlift 2 (by decide) src spare hdec2 (3 ^ d) le_rfl regs2
    simp only [↓reduceIte] at h3
    rw [h3]
    have hih3 := ih src spare (spare + 1) regs2 hlen2 (by omega) (by omega) (by omega) (by omega)
      (fun j hj1 hj2 => by
        rw [getReg_setReg_ne hlen1 hdst_lt (by omega) (by omega) hout_len,
          getReg_setReg_ne hlen hsp_lt (by omega) (by omega) hmid_len]
        exact hzeros j (by omega) (by omega))
    rw [hih3]
    have hwrap : natToTrits (d + 1) ((2 + 1) * 3 ^ d) = natToTrits (d + 1) 0 := by
      rw [← natToTrits_mod (d + 1) ((2 + 1) * 3 ^ d),
        show (2 + 1) * 3 ^ d = 3 ^ (d + 1) by rw [pow_succ'], Nat.mod_self]
    have hr2_sp : getReg regs2 M spare = midVal := by
      rw [getReg_setReg_ne hlen1 hdst_lt hsp_lt (by omega) hout_len,
        getReg_setReg_eq hlen hsp_lt hmid_len]
    have hr2_src : getReg regs2 M src = getReg regs M src := by
      rw [getReg_setReg_ne hlen1 hdst_lt hsrc_lt hne hout_len,
        getReg_setReg_ne hlen hsp_lt hsrc_lt (by omega) hmid_len]
    have hfinal_regs : setReg regs2 M spare (xorBits midVal midVal) = setReg regs M dst outVal := by
      have hzero_len : (List.replicate M false).length = M := List.length_replicate
      rw [xorBits_self, hmid_len]
      refine eq_of_getReg_eq (length_setReg hlen2 hsp_lt hzero_len)
        (length_setReg hlen hdst_lt hout_len) fun q hqm => ?_
      by_cases hqs : q = spare
      · subst hqs
        rw [getReg_setReg_eq hlen2 hsp_lt hzero_len,
          getReg_setReg_ne hlen hdst_lt hsp_lt (by omega) hout_len,
          hzeros q le_rfl (by omega)]
      · rw [getReg_setReg_ne hlen2 hsp_lt hqm hqs hzero_len]
        by_cases hqd : q = dst
        · subst hqd
          rw [getReg_setReg_eq hlen1 hdst_lt hout_len, getReg_setReg_eq hlen hdst_lt hout_len]
        · rw [getReg_setReg_ne hlen1 hdst_lt hqm hqd hout_len,
            getReg_setReg_ne hlen hsp_lt hqm hqs hmid_len,
            getReg_setReg_ne hlen hdst_lt hqm hqd hout_len]
    rw [hwrap, hr2_sp, hr2_src]
    exact Prod.ext rfl hfinal_regs

/-! ### Polynomial-time computability certificates for trits, slots, and `3 ^ d` -/

private theorem computableInPolyTime_bitsReverse :
    ComputableInPolyTime (List.reverse : List Bool → List Bool) encBits encBits :=
  ComputableInPolyTime.listToBits.comp
    ((ComputableInPolyTime.listReverse encBool).comp ComputableInPolyTime.bitsToList)

public theorem computableInPolyTime_isValidTrits_of_len :
    ComputableInPolyTime (fun p : ℕ × List Bool => isValidTrits p.2)
      (encPair encUnary encBits) encBool := by
  let step : List Bool × Bool → List Bool × Bool := fun st =>
    if decide (2 ≤ st.1.length) then
      (st.1.drop 2, st.2 && !(st.1.getD 0 false && st.1.getD 1 false))
    else st
  have hstep : ComputableInPolyTime step (encPair encBits encBool) (encPair encBits encBool) := by
    have hu := ComputableInPolyTime.fst encBits encBool
    have hb := ComputableInPolyTime.snd encBits encBool
    have hge2 := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.const (encOut := encUnary) 2).prod
        (ComputableInPolyTime.length_bits.comp hu))
    have hdrop := ComputableInPolyTime.bitsDropWithInput hu
      (ComputableInPolyTime.const (encOut := encUnary) 2)
    have hb0 := ComputableInPolyTime.bitsGetDWithInput hu
      (ComputableInPolyTime.const (encOut := encUnary) 0) false
    have hb1 := ComputableInPolyTime.bitsGetDWithInput hu
      (ComputableInPolyTime.const (encOut := encUnary) 1) false
    have hnb := ComputableInPolyTime.bool_and.comp
      (hb.prod (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and.comp (hb0.prod hb1))))
    exact (ComputableInPolyTime.ite hge2 (hdrop.prod hnb) .id').of_enc_eq fun _ => rfl
  have hstep_len : ∀ st, (encPair encBits encBool (step st)).length ≤
      (encPair encBits encBool st).length + 0 := by
    intro st
    dsimp only [step]
    split_ifs
    · simp only [length_encPair, encBits_apply, encBool_apply, List.length_drop,
        List.length_singleton]
      omega
    · omega
  have hiter : ComputableInPolyTime
      (fun p : ℕ × List Bool => step^[p.2.length] (p.2, true))
      (encPair encUnary encBits) (encPair encBits encBool) :=
    ComputableInPolyTime.iterate_of_bounded_growth
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const true))
      hstep hstep_len
  have hfinal : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let r := step^[p.2.length] (p.2, true)
        r.2 && decide (r.1.length = 0))
      (encPair encUnary encBits) encBool :=
    ComputableInPolyTime.bool_and.comp
      (((ComputableInPolyTime.snd _ _).comp hiter).prod
        (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.length_bits.comp ((ComputableInPolyTime.fst _ _).comp hiter))
          (ComputableInPolyTime.const (encOut := encUnary) 0)))
  refine hfinal.of_enc_eq fun p => ?_
  congr 1
  dsimp only [Function.comp_def]
  have hgen : ∀ (u : List Bool) (acc : Bool) (n : ℕ), u.length ≤ n →
      let r := step^[n] (u, acc)
      (r.2 && decide (r.1.length = 0)) = (acc && isValidTrits u) := by
    intro u
    induction u using List.twoStepInduction with
    | nil =>
      intro acc n _
      have hfix : ∀ k, step^[k] ([], acc) = ([], acc) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [step]
      simp [hfix, isValidTrits]
    | singleton b =>
      intro acc n _
      have hfix : ∀ k, step^[k] ([b], acc) = ([b], acc) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [step]
      simp [hfix, isValidTrits]
    | cons_cons b0 b1 rest ih =>
      intro acc n hn
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
      rw [Function.iterate_succ_apply]
      have hst : step (b0 :: b1 :: rest, acc) = (rest, acc && !(b0 && b1)) := by simp [step]
      rw [hst]
      simpa [isValidTrits, Bool.and_assoc] using
        ih (acc && !(b0 && b1)) n' (by simp at hn; omega)
  simpa using (hgen p.2 true p.2.length le_rfl).symm

/-- Generic 2-bit-per-step LSB trit transducer. -/
private def tritGo (trans : Bool → Bool → Bool → Bool × Bool × Bool) (c : Bool) :
    List Bool → List Bool
  | b0 :: b1 :: rest =>
    let r := trans c b0 b1
    r.1 :: r.2.1 :: tritGo trans r.2.2 rest
  | t => t

private theorem computableInPolyTime_tritStep
    (trans : Bool → Bool → Bool → Bool × Bool × Bool) :
    ComputableInPolyTime (tritGo trans true) encBits encBits := by
  let St := List Bool × Bool × List Bool
  let encSt : St ↪ List Bool := encPair encBits (encPair encBool encBits)
  let step : St → St := fun st =>
    if decide (2 ≤ st.1.length) then
      let b0 := st.1.getD 0 false
      let b1 := st.1.getD 1 false
      let r := trans st.2.1 b0 b1
      (st.1.drop 2, r.2.2, st.2.2 ++ [r.1, r.2.1])
    else st
  have hstep : ComputableInPolyTime step encSt encSt := by
    have hrem : ComputableInPolyTime (fun s : St => s.1) encSt encBits :=
      ComputableInPolyTime.fst _ _
    have h23 := ComputableInPolyTime.snd encBits (encPair encBool encBits)
    have hc : ComputableInPolyTime (fun s : St => s.2.1) encSt encBool :=
      (ComputableInPolyTime.fst _ _).comp h23
    have hacc : ComputableInPolyTime (fun s : St => s.2.2) encSt encBits :=
      (ComputableInPolyTime.snd _ _).comp h23
    have hge2 := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.const (encOut := encUnary) 2).prod
        (ComputableInPolyTime.length_bits.comp hrem))
    have hb0 := ComputableInPolyTime.bitsGetDWithInput hrem
      (ComputableInPolyTime.const (encOut := encUnary) 0) false
    have hb1 := ComputableInPolyTime.bitsGetDWithInput hrem
      (ComputableInPolyTime.const (encOut := encUnary) 1) false
    have htr : ComputableInPolyTime
        (fun t : Bool × Bool × Bool => trans t.1 t.2.1 t.2.2)
        (encPair encBool (encPair encBool encBool))
        (encPair encBool (encPair encBool encBool)) :=
      ComputableInPolyTime.of_finite _
    have hr := htr.comp (hc.prod (hb0.prod hb1))
    have hr1 := (ComputableInPolyTime.fst _ _).comp hr
    have hr23 := (ComputableInPolyTime.snd _ _).comp hr
    have hr2 := (ComputableInPolyTime.fst _ _).comp hr23
    have hr3 := (ComputableInPolyTime.snd _ _).comp hr23
    have hpair2 : ComputableInPolyTime (fun s : St =>
        [(trans s.2.1 (s.1.getD 0 false) (s.1.getD 1 false)).1,
         (trans s.2.1 (s.1.getD 0 false) (s.1.getD 1 false)).2.1]) encSt encBits :=
      ComputableInPolyTime.bitsAppend
        ((ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
          (encOut := encBits) fun _ => rfl).comp hr1)
        ((ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (encIn := encBool)
          (encOut := encBits) fun _ => rfl).comp hr2)
    have hdrop := ComputableInPolyTime.bitsDropWithInput hrem
      (ComputableInPolyTime.const (encOut := encUnary) 2)
    have hacc' := ComputableInPolyTime.bitsAppend hacc hpair2
    exact (ComputableInPolyTime.ite hge2 (hdrop.prod (hr3.prod hacc')) .id').of_enc_eq
      fun _ => rfl
  have hgrowth : ∀ st : St, (encSt (step st)).length ≤ (encSt st).length + 4 := by
    intro st
    dsimp only [St, step, encSt]
    split_ifs
    · simp only [length_encPair, encBits_apply, encBool_apply, List.length_drop,
        List.length_append, List.length_cons, List.length_nil]
      omega
    · omega
  have hiter : ComputableInPolyTime (fun t : List Bool => step^[t.length] (t, true, []))
      encBits encSt :=
    ComputableInPolyTime.iterate_of_bounded_growth ComputableInPolyTime.length_bits
      (ComputableInPolyTime.id'.prod
        ((ComputableInPolyTime.const true).prod (ComputableInPolyTime.const [])))
      hstep hgrowth
  have hout := ComputableInPolyTime.bitsAppend
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hiter))
    ((ComputableInPolyTime.fst _ _).comp hiter)
  refine hout.of_enc_eq fun t => ?_
  congr 1
  dsimp only [Function.comp_def]
  have hgen : ∀ (u : List Bool) (c : Bool) (acc : List Bool) (n : ℕ), u.length ≤ n →
      let r := step^[n] (u, c, acc)
      r.2.2 ++ r.1 = acc ++ tritGo trans c u := by
    intro u
    induction u using List.twoStepInduction with
    | nil =>
      intro c acc n _
      have hfix : ∀ k, step^[k] ([], c, acc) = ([], c, acc) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [step]
      simp [hfix, tritGo]
    | singleton b =>
      intro c acc n _
      have hfix : ∀ k, step^[k] ([b], c, acc) = ([b], c, acc) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [step]
      simp [hfix, tritGo]
    | cons_cons b0 b1 rest ih =>
      intro c acc n hn
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
      rw [Function.iterate_succ_apply]
      have hst : step (b0 :: b1 :: rest, c, acc) =
          (rest, (trans c b0 b1).2.2, acc ++ [(trans c b0 b1).1, (trans c b0 b1).2.1]) := by
        simp [step]
      rw [hst]
      simpa [tritGo, List.append_assoc] using
        ih (trans c b0 b1).2.2 (acc ++ [(trans c b0 b1).1, (trans c b0 b1).2.1]) n'
          (by simp at hn; omega)
  simpa using (hgen t true [] t.length le_rfl).symm

public theorem computableInPolyTime_incTrits :
    ComputableInPolyTime incTrits encBits encBits := by
  let trans : Bool → Bool → Bool → Bool × Bool × Bool := fun c b0 b1 =>
    match c, b0, b1 with
    | true, false, false => (true, false, false)
    | true, true, false => (false, true, false)
    | true, false, true => (false, false, true)
    | _, _, _ => (b0, b1, false)
  have h := computableInPolyTime_tritStep trans
  refine h.of_enc_eq fun t => ?_
  congr 1
  have hfalse : ∀ v : List Bool, tritGo trans false v = v := fun v => by
    induction v using List.twoStepInduction with
    | nil => rfl
    | singleton b => rfl
    | cons_cons a b r ih => simp [tritGo, trans, ih]
  have heq : ∀ (c : Bool) (u : List Bool), incTritsAux c u = tritGo trans c u := by
    intro c u
    induction u using List.twoStepInduction generalizing c with
    | nil => cases c <;> rfl
    | singleton b => cases c <;> cases b <;> rfl
    | cons_cons b0 b1 rest ih =>
      cases c with
      | false => simpa [incTritsAux] using (hfalse (b0 :: b1 :: rest)).symm
      | true =>
        cases b0 <;> cases b1 <;> simp [incTritsAux, tritGo, trans, hfalse, ih true]
  exact heq true t

public theorem computableInPolyTime_decTrits :
    ComputableInPolyTime decTrits encBits encBits := by
  let trans : Bool → Bool → Bool → Bool × Bool × Bool := fun c b0 b1 =>
    match c, b0, b1 with
    | true, false, true => (true, false, false)
    | true, true, false => (false, false, false)
    | true, false, false => (false, true, true)
    | _, _, _ => (b0, b1, false)
  have h := computableInPolyTime_tritStep trans
  refine h.of_enc_eq fun t => ?_
  congr 1
  have hfalse : ∀ v : List Bool, tritGo trans false v = v := fun v => by
    induction v using List.twoStepInduction with
    | nil => rfl
    | singleton b => rfl
    | cons_cons a b r ih => simp [tritGo, trans, ih]
  have heq : ∀ (c : Bool) (u : List Bool), decTritsAux c u = tritGo trans c u := by
    intro c u
    induction u using List.twoStepInduction generalizing c with
    | nil => cases c <;> rfl
    | singleton b => cases c <;> cases b <;> rfl
    | cons_cons b0 b1 rest ih =>
      cases c with
      | false => simpa [decTritsAux] using (hfalse (b0 :: b1 :: rest)).symm
      | true =>
        cases b0 <;> cases b1 <;> simp [decTritsAux, tritGo, trans, hfalse, ih true]
  exact heq true t

public theorem computableInPolyTime_decodeSlot :
    ComputableInPolyTime (fun t : List Bool => decodeSlot t 0 1 2)
      encBits (encPair encUnary encUnary) := by
  -- Track `(u, dsrc, ddst, spare)` with `src = spare - dsrc`, `dst = spare - ddst`.
  let St := List Bool × ℕ × ℕ × ℕ
  let encSt : St ↪ List Bool :=
    encPair encBits (encPair encUnary (encPair encUnary encUnary))
  let step : St → St := fun st =>
    if decide (2 ≤ st.1.length) then
      let b1 := st.1.getD 0 false
      let b0 := st.1.getD 1 false
      if !b1 && b0 then (st.1.drop 2, 1, st.2.2.1 + 1, st.2.2.2 + 1)
      else (st.1.drop 2, st.2.1 + 1, 1, st.2.2.2 + 1)
    else st
  have hstep : ComputableInPolyTime step encSt encSt := by
    have hu : ComputableInPolyTime (fun s : St => s.1) encSt encBits :=
      ComputableInPolyTime.fst _ _
    have h234 := ComputableInPolyTime.snd encBits (encPair encUnary (encPair encUnary encUnary))
    have hdsrc : ComputableInPolyTime (fun s : St => s.2.1) encSt encUnary :=
      (ComputableInPolyTime.fst _ _).comp h234
    have h34 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp h234
    have hddst : ComputableInPolyTime (fun s : St => s.2.2.1) encSt encUnary :=
      (ComputableInPolyTime.fst _ _).comp h34
    have hsp : ComputableInPolyTime (fun s : St => s.2.2.2) encSt encUnary :=
      (ComputableInPolyTime.snd _ _).comp h34
    have hdsrc1 := ComputableInPolyTime.unary_add' hdsrc (.const 1)
    have hddst1 := ComputableInPolyTime.unary_add' hddst (.const 1)
    have hsp1 := ComputableInPolyTime.unary_add' hsp (.const 1)
    have hge2 := ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.const (encOut := encUnary) 2).prod
        (ComputableInPolyTime.length_bits.comp hu))
    have hdrop := ComputableInPolyTime.bitsDropWithInput hu
      (ComputableInPolyTime.const (encOut := encUnary) 2)
    have hb1 := ComputableInPolyTime.bitsGetDWithInput hu
      (ComputableInPolyTime.const (encOut := encUnary) 0) false
    have hb0 := ComputableInPolyTime.bitsGetDWithInput hu
      (ComputableInPolyTime.const (encOut := encUnary) 1) false
    have hcond := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_not.comp hb1).prod hb0)
    have hbr1 := hdrop.prod ((ComputableInPolyTime.const (encOut := encUnary) 1).prod
      (hddst1.prod hsp1))
    have hbr2 := hdrop.prod (hdsrc1.prod
      ((ComputableInPolyTime.const (encOut := encUnary) 1).prod hsp1))
    exact (ComputableInPolyTime.ite hge2 (ComputableInPolyTime.ite hcond hbr1 hbr2) .id').of_enc_eq
      fun _ => rfl
  have hgrowth : ∀ st : St, (encSt (step st)).length ≤ (encSt st).length + 6 := by
    intro st
    dsimp only [St, step, encSt]
    split_ifs
    · simp only [length_encPair, encBits_apply, encUnary_apply, List.length_drop,
        List.length_replicate]
      omega
    · simp only [length_encPair, encBits_apply, encUnary_apply, List.length_drop,
        List.length_replicate]
      omega
    · omega
  have hiter : ComputableInPolyTime
      (fun t : List Bool => step^[t.length] (t.reverse, 2, 1, 2)) encBits encSt :=
    ComputableInPolyTime.iterate_of_bounded_growth ComputableInPolyTime.length_bits
      (computableInPolyTime_bitsReverse.prod ((ComputableInPolyTime.const 2).prod
        ((ComputableInPolyTime.const 1).prod (ComputableInPolyTime.const 2))))
      hstep hgrowth
  have hdsrc_f := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hiter)
  have h34_f := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hiter)
  have hddst_f := (ComputableInPolyTime.fst _ _).comp h34_f
  have hsp_f := (ComputableInPolyTime.snd _ _).comp h34_f
  have hout : ComputableInPolyTime
      (fun t : List Bool =>
        let r := step^[t.length] (t.reverse, 2, 1, 2)
        (r.2.2.2 - r.2.1, r.2.2.2 - r.2.2.1)) encBits (encPair encUnary encUnary) :=
    (ComputableInPolyTime.unary_sub' hsp_f hdsrc_f).prod
      (ComputableInPolyTime.unary_sub' hsp_f hddst_f)
  refine hout.of_enc_eq fun t => ?_
  congr 1
  dsimp only [Function.comp_def]
  have hgen : ∀ (u : List Bool) (dsrc ddst spare n : ℕ), u.length ≤ n →
      let r := step^[n] (u, dsrc, ddst, spare)
      (r.2.2.2 - r.2.1, r.2.2.2 - r.2.2.1) =
        decodeSlotRev u (spare - dsrc) (spare - ddst) spare := by
    intro u
    induction u using List.twoStepInduction with
    | nil =>
      intro dsrc ddst spare n _
      have hfix : ∀ k, step^[k] ([], dsrc, ddst, spare) = ([], dsrc, ddst, spare) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [step]
      simp [hfix, decodeSlotRev]
    | singleton b =>
      intro dsrc ddst spare n _
      have hfix : ∀ k, step^[k] ([b], dsrc, ddst, spare) = ([b], dsrc, ddst, spare) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [step]
      simp [hfix, decodeSlotRev]
    | cons_cons b1 b0 rest ih =>
      intro dsrc ddst spare n hn
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
      rw [Function.iterate_succ_apply]
      have hst : step (b1 :: b0 :: rest, dsrc, ddst, spare) =
          if !b1 && b0 then (rest, 1, ddst + 1, spare + 1)
          else (rest, dsrc + 1, 1, spare + 1) := by
        simp [step]
      rw [hst]
      dsimp only [decodeSlotRev]
      split_ifs
      · simpa [Nat.succ_sub_succ_eq_sub] using ih 1 (ddst + 1) (spare + 1) n' (by simp at hn; omega)
      · simpa [Nat.succ_sub_succ_eq_sub] using ih (dsrc + 1) 1 (spare + 1) n' (by simp at hn; omega)
  exact (hgen t.reverse 2 1 2 t.length (by simp)).symm

public theorem computableInPolyTime_polyUnary (c deg : ℕ) :
    ComputableInPolyTime (fun n : ℕ => c * (n + 1) ^ deg) encUnary encUnary := by
  have hpow : ∀ e : ℕ, ComputableInPolyTime (fun n : ℕ => (n + 1) ^ e) encUnary encUnary := by
    intro e
    induction e with
    | zero => simpa using ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1
    | succ e ih =>
      have hmul := ComputableInPolyTime.unary_mul' ih
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (.const 1))
      exact hmul.of_enc_eq fun n => by simp [pow_succ]
  exact ComputableInPolyTime.unary_mul' (.const c) (hpow deg)

public theorem computableInPolyTime_threePow :
    ComputableInPolyTime (fun d : ℕ => 3 ^ d) encUnary encNat := by
  have hstep : ComputableInPolyTime (fun n : ℕ => 3 * n) encNat encNat :=
    ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const (encOut := encNat) 3).prod .id')
  have hgrowth : ∀ n : ℕ, (encNat (3 * n)).length ≤ (encNat n).length + 2 := by
    intro n
    rw [length_encNat_eq_size, length_encNat_eq_size]
    by_cases hn : n = 0
    · subst hn; simp
    · have h1 : n < 2 ^ n.size := Nat.lt_size_self n
      have h2 : 3 * n < 2 ^ (n.size + 2) := by
        rw [pow_add]; norm_num; omega
      exact Nat.size_le.mpr h2
  have hiter : ComputableInPolyTime (fun d : ℕ => (fun n => 3 * n)^[d] 1) encUnary encNat :=
    ComputableInPolyTime.iterate_of_bounded_growth ComputableInPolyTime.id'
      (ComputableInPolyTime.const 1) hstep hgrowth
  refine hiter.of_enc_eq fun d => ?_
  congr 1
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ← ih, pow_succ']

end Papers.arxiv_2112_11607
