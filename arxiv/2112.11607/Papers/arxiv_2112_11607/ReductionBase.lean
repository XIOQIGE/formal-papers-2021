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

public import CslibFrontier.Computability.Complexity.Reduction.BoundedOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import Papers.arxiv_2112_11607.ReversibleCircuits

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Tape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
# Section 3 (core): Functional Reductions and Turing-to-Many-One Equivalence

This module provides the functional reduction definitions, bitstring arithmetic and sentinel-padding
utilities, a total polynomial-time decoder for `FiniteConfig`, and the core proof of **Lemma 5
(`lem:reduction-equivalence`)** of David Eppstein, *The Complexity of Iterated Reversible
Computation* (`arXiv:2112.11607`): any polynomial-time functional Turing reduction to iterating a
polynomial-time bijection (or invertible bijection) `g` can be converted into a polynomial-time
functional many-one reduction to iterating a polynomial-time bijection (respectively, invertible
bijection) `h`. It also exports shared bit-vector arithmetic lemmas (`ofBits_cons_val`,
`lowBits_two_pow`, `ofBits_replicate_false`) and simulation-step API equations.
-/

public section

namespace Papers.arxiv_2112_11607

open Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeMachine Cslib.Turing

/-! ### Functional reductions and iterated-bijection inputs -/

/-- A polynomial-time functional many-one reduction: `f = r₁ ∘ g ∘ r₂` for polynomial-time `r₁, r₂`.
Matches Section 3 of Eppstein (`arXiv:2112.11607`). -/
@[expose] def PolyTimeManyOneFuncRed (f g : List Bool → List Bool) : Prop :=
  ∃ r₁ r₂ : List Bool → List Bool,
    ComputableInPolyTime r₁ encBits encBits ∧
    ComputableInPolyTime r₂ encBits encBits ∧
    ∀ x : List Bool, f x = r₁ (g (r₂ x))

/-- A polynomial-time functional Turing reduction via `Cslib.Complexity.BoundedOracleProgram`. -/
@[expose] def PolyTimeTuringFuncRed (f g : List Bool → List Bool) : Prop :=
  Nonempty (BoundedOracleProgram encBits encBits g f)

theorem PolyTimeManyOneFuncRed.refl (f : List Bool → List Bool) : PolyTimeManyOneFuncRed f f :=
  ⟨id, id, .id', .id', fun _ => rfl⟩

theorem PolyTimeManyOneFuncRed.trans {f g h : List Bool → List Bool}
    (h1 : PolyTimeManyOneFuncRed f g) (h2 : PolyTimeManyOneFuncRed g h) :
    PolyTimeManyOneFuncRed f h := by
  rcases h1 with ⟨r₁, r₂, hr₁, hr₂, hfg⟩
  rcases h2 with ⟨s₁, s₂, hs₁, hs₂, hgh⟩
  exact ⟨fun x => r₁ (s₁ x), fun x => s₂ (r₂ x), hr₁.comp hs₁, hs₂.comp hr₂,
    fun x => by rw [hfg, hgh]⟩

theorem PolyTimeTuringFuncRed.trans {f g h : List Bool → List Bool}
    (h1 : PolyTimeTuringFuncRed f g) (h2 : PolyTimeTuringFuncRed g h) :
    PolyTimeTuringFuncRed f h := by
  rcases h1 with ⟨R₁⟩
  rcases h2 with ⟨R₂⟩
  exact ⟨R₁.comp R₂⟩

/-- Total canonical decoding of an iteration input word into `(n, s)`, clamping `s` to the input
word length so that `s.length ≤ w.length` and `n < 2 ^ w.length` always hold while preserving the
exact round-trip law on `encPair encNat encBits (n, s)`. -/
@[expose] def decodeIterInput (w : List Bool) : ℕ × List Bool :=
  let p := (Decoder.pair Decoder.nat Decoder.bits).decode w
  (p.1, p.2.take w.length)

theorem decodeIterInput_encPair (n : ℕ) (s : List Bool) :
    decodeIterInput (encPair encNat encBits (n, s)) = (n, s) := by
  have hlen : s.length ≤ (encPair encNat encBits (n, s)).length := by
    simp only [encPair_apply, List.length_append, length_frame, encBits_apply]; omega
  simp only [decodeIterInput, (Decoder.pair Decoder.nat Decoder.bits).decode_enc,
    List.take_of_length_le hlen]

theorem length_snd_decodeIterInput_le (w : List Bool) : (decodeIterInput w).2.length ≤
    w.length := by
  simp [decodeIterInput]

private theorem length_unframe_le (w : List Bool) : (unframe w).length ≤ w.length := by
  match w with
  | [] => simp [unframe]
  | [_] => simp [unframe]
  | false :: _ :: _ => simp [unframe]
  | true :: _ :: v =>
    have ih := length_unframe_le v
    simp only [unframe, List.length_cons]
    omega

theorem ofBits_cons_val (b : Bool) (tl : List Bool) :
    ofBits (b :: tl) = 2 * ofBits tl + b.toNat := by
  simp [ofBits, Nat.bit_val]

theorem ofBits_lt_two_pow (u : List Bool) : ofBits u < 2 ^ u.length := by
  induction u with
  | nil => simp [ofBits]
  | cons b tl ih =>
    rw [ofBits_cons_val, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

theorem ofBits_lowBits_mod (k n : ℕ) :
    ofBits (Cslib.BitString.lowBits k n) = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [Cslib.BitString.lowBits, ofBits, Nat.mod_one]
  | succ k ih =>
    rw [Cslib.BitString.lowBits_eq_ofFn, List.ofFn_succ, ofBits_cons_val]
    have hsub : (List.ofFn fun i : Fin k => n.testBit i.succ.val) =
        Cslib.BitString.lowBits k (n / 2) := by
      rw [Cslib.BitString.lowBits_eq_ofFn]
      congr 1; funext i; exact Nat.testBit_succ n i.val
    rw [hsub, ih (n / 2), Fin.val_zero, Nat.testBit_zero, pow_succ']
    have hdiv2 : n / 2 % 2 ^ k = (n % (2 * 2 ^ k)) / 2 :=
      (Nat.mod_mul_right_div_self n 2 (2 ^ k)).symm
    have hmod_eq : (n % (2 * 2 ^ k)) % 2 = n % 2 :=
      Nat.mod_mod_of_dvd n ⟨2 ^ k, by ring⟩
    rw [hdiv2]
    cases hb : decide (n % 2 = 1)
    · have h0 : n % 2 = 0 := by simp at hb; omega
      have h0' : n % (2 * 2 ^ k) % 2 = 0 := hmod_eq.trans h0
      simp; omega
    · have h1 : n % 2 = 1 := by simpa using hb
      have h1' : n % (2 * 2 ^ k) % 2 = 1 := hmod_eq.trans h1
      simp; omega

theorem eq_of_ofBits_eq_of_length_eq {u v : List Bool}
    (hlen : u.length = v.length) (hval : ofBits u = ofBits v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp at hlen ⊢
  | cons b₁ t₁ ih =>
    cases v with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      rw [ofBits_cons_val, ofBits_cons_val] at hval
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hval ⊢ <;> omega
      subst hb
      congr 1
      exact ih (by simpa using hlen) (by omega)

theorem fst_decodeIterInput_lt (w : List Bool) : (decodeIterInput w).1 < 2 ^ w.length := by
  change ofBits (unframe w) < 2 ^ w.length
  calc ofBits (unframe w) < 2 ^ (unframe w).length := ofBits_lt_two_pow _
    _ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) (length_unframe_le w)

theorem computableInPolyTime_decodeIterInput_fst :
    ComputableInPolyTime (fun w => (decodeIterInput w).1) encBits encNat :=
  ((ComputableInPolyTime.fst encNat encBits).comp
    (Decoder.pair Decoder.nat Decoder.bits).computableInPolyTime).of_enc_eq fun _ => rfl

theorem computableInPolyTime_decodeIterInput_snd :
    ComputableInPolyTime (fun w => (decodeIterInput w).2) encBits encBits :=
  ComputableInPolyTime.bitsTakeWithInput
    ((ComputableInPolyTime.snd encNat encBits).comp
      (Decoder.pair Decoder.nat Decoder.bits).computableInPolyTime)
    ComputableInPolyTime.length_bits

/-- The iterated function associated with a bitstring map `g`: on encoded pair `(n, s)`, returns
`g^[n] s`. -/
@[expose] def iterFunc (g : List Bool → List Bool) (w : List Bool) : List Bool :=
  g^[(decodeIterInput w).1] (decodeIterInput w).2

theorem iterFunc_encPair (g : List Bool → List Bool) (n : ℕ) (s : List Bool) :
    iterFunc g (encPair encNat encBits (n, s)) = g^[n] s := by
  simp only [iterFunc, decodeIterInput_encPair]

theorem length_iterate_of_len_eq {g : List Bool → List Bool}
    (hlen : ∀ x, (g x).length = x.length) (n : ℕ) (x : List Bool) :
    (g^[n] x).length = x.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hlen, ih]

theorem length_iterFunc_le {g : List Bool → List Bool}
    (hlen : ∀ x, (g x).length = x.length) (w : List Bool) :
    (iterFunc g w).length ≤ w.length := by
  rw [iterFunc, length_iterate_of_len_eq hlen]
  exact length_snd_decodeIterInput_le w

theorem PolyTimeTuringFuncRed.of_manyOne_of_len_le {f g : List Bool → List Bool}
    (hg : ∀ w, (g w).length ≤ w.length) (hred : PolyTimeManyOneFuncRed f g) :
    PolyTimeTuringFuncRed f g := by
  rcases hred with ⟨r₁, r₂, hr₁, hr₂, hfg⟩
  have hprog := BoundedOracleProgram.ofSingleQuery (encA := encBits) (encB := encBits)
    (oracle := g) (req := r₂) (alenCap := fun x => (r₂ x).length)
    (decode := fun p => r₁ p.2) hr₂ (ComputableInPolyTime.length_bits.comp hr₂)
    (hr₁.comp (.snd encBits encBits)) (fun x => hg (r₂ x))
  exact ⟨{
    program := hprog.program
    bound := hprog.bound
    alenCap := hprog.alenCap
    isOraclePPTOn := hprog.isOraclePPTOn
    computableInPolyTime_alenCap := hprog.computableInPolyTime_alenCap
    eval_eq := fun x => (hprog.eval_eq x).trans (hfg x).symm
    respects_bound := hprog.respects_bound
    alen_le_alenCap := hprog.alen_le_alenCap
  }⟩

theorem PolyTimeTuringFuncRed.of_manyOne_iterFunc {f g : List Bool → List Bool}
    (hlen : ∀ x, (g x).length = x.length) (hred : PolyTimeManyOneFuncRed f (iterFunc g)) :
    PolyTimeTuringFuncRed f (iterFunc g) :=
  PolyTimeTuringFuncRed.of_manyOne_of_len_le (length_iterFunc_le hlen) hred

/-! ### Fixed-width bitstring arithmetic, XOR, and sentinel padding -/

/-- Increment a little-endian fixed-width bitstring modulo `2 ^ u.length`. -/
@[expose] def incBits : List Bool → List Bool
  | [] => []
  | false :: tl => true :: tl
  | true :: tl => false :: incBits tl

/-- Decrement a little-endian fixed-width bitstring modulo `2 ^ u.length`. -/
@[expose] def decBits : List Bool → List Bool
  | [] => []
  | true :: tl => false :: tl
  | false :: tl => true :: decBits tl

/-- Bitwise XOR of two bitstrings (truncating to the shorter length). -/
@[expose] def xorBits (u v : List Bool) : List Bool :=
  u.zipWith Bool.xor v

theorem xorBits_def (u v : List Bool) : xorBits u v = u.zipWith Bool.xor v := rfl

@[simp] theorem length_incBits (u : List Bool) : (incBits u).length = u.length := by
  induction u with
  | nil => rfl
  | cons b tl ih => cases b <;> simp [incBits, ih]

@[simp] theorem length_decBits (u : List Bool) : (decBits u).length = u.length := by
  induction u with
  | nil => rfl
  | cons b tl ih => cases b <;> simp [decBits, ih]

@[simp] theorem decBits_incBits (u : List Bool) : decBits (incBits u) = u := by
  induction u with
  | nil => rfl
  | cons b tl ih => cases b <;> simp [incBits, decBits, ih]

@[simp] theorem incBits_decBits (u : List Bool) : incBits (decBits u) = u := by
  induction u with
  | nil => rfl
  | cons b tl ih => cases b <;> simp [incBits, decBits, ih]

theorem decBits_eq_map_incBits (u : List Bool) :
    decBits u = (incBits (u.map (!·))).map (!·) := by
  induction u with
  | nil => rfl
  | cons b tl ih =>
    cases b
    · simp [incBits, decBits, ih]
    · simp only [decBits, List.map_cons, Bool.not_true, incBits, List.map_map,
        List.cons.injEq, true_and]
      have hcomp : ((!·) ∘ (!·)) = id := funext fun x => by cases x <;> rfl
      simp [hcomp]

theorem ofBits_incBits (u : List Bool) :
    ofBits (incBits u) = (ofBits u + 1) % 2 ^ u.length := by
  induction u with
  | nil => simp [incBits, ofBits]
  | cons b tl ih =>
    cases b
    · simp only [incBits, ofBits_cons_val, Bool.toNat_false, Bool.toNat_true, add_zero,
        List.length_cons, pow_succ']
      have hlt : ofBits tl < 2 ^ tl.length := ofBits_lt_two_pow tl
      rw [Nat.mod_eq_of_lt (by omega)]
    · simp only [incBits, ofBits_cons_val, Bool.toNat_false, Bool.toNat_true, add_zero,
        List.length_cons, pow_succ', ih]
      have hlt : ofBits tl < 2 ^ tl.length := ofBits_lt_two_pow tl
      by_cases hmax : ofBits tl + 1 = 2 ^ tl.length
      · rw [hmax, Nat.mod_self]
        have : 2 * ofBits tl + 1 + 1 = 2 * 2 ^ tl.length := by omega
        rw [this, Nat.mod_self]
      · have hlt' : ofBits tl + 1 < 2 ^ tl.length := by omega
        rw [Nat.mod_eq_of_lt hlt']
        have : 2 * ofBits tl + 1 + 1 = 2 * (ofBits tl + 1) := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]

theorem incBits_eq_lowBits (u : List Bool) :
    incBits u = Cslib.BitString.lowBits u.length (ofBits u + 1) := by
  have h1 : (incBits u).length = (Cslib.BitString.lowBits u.length (ofBits u + 1)).length := by
    simp [Cslib.BitString.lowBits]
  have h2 : ofBits (incBits u) = ofBits (Cslib.BitString.lowBits u.length (ofBits u + 1)) := by
    rw [ofBits_incBits, ofBits_lowBits_mod]
  exact eq_of_ofBits_eq_of_length_eq h1 h2

theorem incBits_lowBits (k n : ℕ) :
    incBits (Cslib.BitString.lowBits k n) = Cslib.BitString.lowBits k (n + 1) := by
  rw [incBits_eq_lowBits, Cslib.BitString.length_lowBits, ofBits_lowBits_mod]
  refine eq_of_ofBits_eq_of_length_eq (by simp [Cslib.BitString.lowBits]) ?_
  rw [ofBits_lowBits_mod, ofBits_lowBits_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem lowBits_zero_eq_replicate (k : ℕ) :
    Cslib.BitString.lowBits k 0 = List.replicate k false := by
  refine List.ext_getElem (by simp [Cslib.BitString.lowBits]) fun i hi _ => ?_
  simp [Cslib.BitString.lowBits]

theorem lowBits_two_pow (k : ℕ) :
    Cslib.BitString.lowBits k (2 ^ k) = List.replicate k false := by
  rw [Cslib.BitString.lowBits_two_pow, lowBits_zero_eq_replicate]

theorem ofBits_replicate_false_append (m : ℕ) (u : List Bool) :
    ofBits (List.replicate m false ++ u) = 2 ^ m * ofBits u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, ofBits_cons_val, ih]
    simp [pow_succ', mul_assoc]

theorem ofBits_replicate_false (m : ℕ) : ofBits (List.replicate m false) = 0 := by
  simp [ofBits]

theorem computableInPolyTime_incBits : ComputableInPolyTime incBits encBits encBits := by
  have h : ComputableInPolyTime
      (fun u : List Bool => Cslib.BitString.lowBits u.length (ofBits u + 1)) encBits encBits :=
    ComputableInPolyTime.bitsLow ComputableInPolyTime.length_bits
      (ComputableInPolyTime.binary_add' ComputableInPolyTime.bitsToNat (.const 1))
  exact h.of_enc_eq fun u => congrArg encBits (incBits_eq_lowBits u)

theorem computableInPolyTime_decBits : ComputableInPolyTime decBits encBits encBits := by
  have hnot : ComputableInPolyTime (fun u : List Bool => u.map (!·)) encBits encBits :=
    ComputableInPolyTime.bitsMapWithInput .id'
      (ComputableInPolyTime.bool_not.comp (.snd encBits encBool))
  exact (hnot.comp (computableInPolyTime_incBits.comp hnot)).of_enc_eq fun u =>
    congrArg encBits (decBits_eq_map_incBits u)

@[simp] theorem length_xorBits {u v : List Bool} (h : u.length = v.length) :
    (xorBits u v).length = u.length := by
  simp [xorBits, h]

theorem xorBits_xorBits_right {u v : List Bool} (h : u.length = v.length) :
    xorBits (xorBits u v) v = u := by
  refine List.ext_getElem (by simp [xorBits, h]) fun i hi₁ hi₂ => ?_
  simp only [xorBits, List.getElem_zipWith]
  cases u[i] <;> cases v[i] <;> rfl

theorem xorBits_zero_left {u : List Bool} :
    xorBits (List.replicate u.length false) u = u := by
  refine List.ext_getElem (by simp [xorBits]) fun i hi₁ hi₂ => ?_
  simp [xorBits]

theorem xorBits_self (u : List Bool) :
    xorBits u u = List.replicate u.length false := by
  refine List.ext_getElem (by simp [xorBits]) fun i hi₁ hi₂ => ?_
  simp [xorBits]

theorem computableInPolyTime_xorBits :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorBits p.1 p.2)
      (encPair encBits encBits) encBits :=
  ComputableInPolyTime.bitsZipWith Bool.xor

/-- Sentinel padding of `u` (of length `≤ W`) into a fixed-width word of length `W + 1`:
`u ++ [true] ++ 0^(W - u.length)`. If `u.length > W`, returns all zeros of length `W + 1`. -/
@[expose] def padSentinel (W : ℕ) (u : List Bool) : List Bool :=
  if u.length ≤ W then u ++ [true] ++ List.replicate (W - u.length) false
  else List.replicate (W + 1) false

/-- Strip trailing `false` bits and the single sentinel `true` bit from a sentinel-padded word. -/
@[expose] def unpadSentinel (v : List Bool) : List Bool :=
  (v.reverse.dropWhile (!·)).tail.reverse

@[simp] theorem length_padSentinel (W : ℕ) (u : List Bool) :
    (padSentinel W u).length = W + 1 := by
  unfold padSentinel
  split_ifs with h
  · simp; omega
  · simp

theorem unpadSentinel_padSentinel {W : ℕ} {u : List Bool} (h : u.length ≤ W) :
    unpadSentinel (padSentinel W u) = u := by
  simp only [padSentinel, h, ↓reduceIte, unpadSentinel]
  rw [List.append_assoc, List.reverse_append, List.reverse_append, List.reverse_replicate,
    List.reverse_singleton]
  simp only [List.append_assoc, List.singleton_append]
  have hdrop : (List.replicate (W - u.length) false ++ true :: u.reverse).dropWhile (!·) =
      true :: u.reverse := by
    induction (W - u.length) with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]
  rw [hdrop]
  simp

/-- Apply a length-preserving map `g` to the payload inside a sentinel-padded word; leave all-zero
words unchanged. -/
@[expose] def liftPadSentinel (g : List Bool → List Bool) (v : List Bool) : List Bool :=
  if v.any id then padSentinel (v.length - 1) (g (unpadSentinel v)) else v

private theorem dropWhile_not_eq_nil_iff (l : List Bool) :
    l.dropWhile (!·) = [] ↔ l.any id = false := by
  induction l with
  | nil => simp
  | cons b tl ih =>
    cases b <;> simp [ih]

private theorem padSentinel_unpadSentinel_of_any {v : List Bool} (hany : v.any id = true) :
    padSentinel (v.length - 1) (unpadSentinel v) = v := by
  have hne : v.reverse.dropWhile (!·) ≠ [] := by
    intro hnil
    have := (dropWhile_not_eq_nil_iff v.reverse).mp hnil
    have hany_rev : v.reverse.any id = true := by simpa using hany
    rw [hany_rev] at this
    exact Bool.noConfusion this
  obtain ⟨hd, tl, hdrop⟩ := List.exists_cons_of_ne_nil hne
  have hhd : hd = true := by
    have hfalse := List.head_dropWhile_not (p := (!·)) (l := v.reverse) hne
    simp only [hdrop, List.head_cons] at hfalse
    cases hd <;> simp at hfalse ⊢
  subst hhd
  have hsplit := List.takeWhile_append_dropWhile (p := (!·)) (l := v.reverse)
  rw [hdrop] at hsplit
  have htake : v.reverse.takeWhile (!·) =
      List.replicate (v.reverse.takeWhile (!·)).length false := by
    have hall : ∀ (l : List Bool), ∀ b ∈ l.takeWhile (!·), b = false := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        intro b hb
        cases a
        · simp only [List.takeWhile_cons, Bool.not_false, ↓reduceIte, List.mem_cons] at hb
          rcases hb with rfl | hb
          · rfl
          · exact ih b hb
        · simp at hb
    exact List.eq_replicate_iff.mpr ⟨rfl, hall v.reverse⟩
  have hv_eq : v = tl.reverse ++ [true] ++
      List.replicate (v.reverse.takeWhile (!·)).length false := by
    have hrev := congrArg List.reverse hsplit.symm
    rw [List.reverse_reverse, List.reverse_append, List.reverse_cons, htake,
      List.reverse_replicate] at hrev
    simpa [List.append_assoc] using hrev
  have hunpad : unpadSentinel v = tl.reverse := by
    simp [unpadSentinel, hdrop]
  have hlen : v.length = tl.length + 1 + (v.reverse.takeWhile (!·)).length := by
    have := congrArg List.length hv_eq
    simp at this
    omega
  rw [hunpad, padSentinel]
  have hle : tl.reverse.length ≤ v.length - 1 := by simp; omega
  simp only [hle, ↓reduceIte]
  have hsub : v.length - 1 - tl.reverse.length = (v.reverse.takeWhile (!·)).length := by
    simp; omega
  rw [hsub]
  exact hv_eq.symm

theorem length_unpadSentinel_lt_of_any {v : List Bool} (hany : v.any id = true) :
    (unpadSentinel v).length < v.length := by
  have h := padSentinel_unpadSentinel_of_any hany
  have hne : v.length ≠ 0 := by
    intro h0
    have : v = [] := List.eq_nil_of_length_eq_zero h0
    subst this; simp at hany
  have hle : (unpadSentinel v).length ≤ v.length - 1 := by
    by_contra hgt
    simp only [padSentinel, hgt, ↓reduceIte] at h
    rw [← h] at hany
    simp at hany
  omega

theorem length_liftPadSentinel {g : List Bool → List Bool} (v : List Bool) :
    (liftPadSentinel g v).length = v.length := by
  unfold liftPadSentinel
  split_ifs with h
  · rw [length_padSentinel]
    have hlt := length_unpadSentinel_lt_of_any h
    omega
  · rfl

theorem liftPadSentinel_padSentinel {g : List Bool → List Bool}
    (_hg : ∀ x, (g x).length = x.length) {W : ℕ} {u : List Bool} (hu : u.length ≤ W) :
    liftPadSentinel g (padSentinel W u) = padSentinel W (g u) := by
  have hany : (padSentinel W u).any id = true := by
    simp [padSentinel, hu]
  simp only [liftPadSentinel, hany, ↓reduceIte, length_padSentinel, Nat.add_sub_cancel,
    unpadSentinel_padSentinel hu]

theorem liftPadSentinel_comp {g₁ g₂ : List Bool → List Bool}
    (hg₂ : ∀ x, (g₂ x).length = x.length) (v : List Bool) :
    liftPadSentinel g₁ (liftPadSentinel g₂ v) = liftPadSentinel (fun x => g₁ (g₂ x)) v := by
  by_cases hany : v.any id = true
  · have hlt := length_unpadSentinel_lt_of_any hany
    have hle : (g₂ (unpadSentinel v)).length ≤ v.length - 1 := by rw [hg₂]; omega
    have hany2 : (padSentinel (v.length - 1) (g₂ (unpadSentinel v))).any id = true := by
      simp [padSentinel, hle]
    simp only [liftPadSentinel, hany, ↓reduceIte, hany2, length_padSentinel, Nat.add_sub_cancel,
      unpadSentinel_padSentinel hle]
  · have hanyf : v.any id = false := Bool.eq_false_iff.mpr hany
    simp [liftPadSentinel, hanyf]

theorem liftPadSentinel_id (v : List Bool) : liftPadSentinel id v = v := by
  by_cases hany : v.any id = true
  · simp [liftPadSentinel, hany, padSentinel_unpadSentinel_of_any hany]
  · have hanyf : v.any id = false := Bool.eq_false_iff.mpr hany
    simp [liftPadSentinel, hanyf]

theorem computableInPolyTime_padSentinel :
    ComputableInPolyTime (fun p : ℕ × List Bool => padSentinel p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold padSentinel
  have hfst : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encPair encUnary encBits) encUnary := .fst encUnary encBits
  have hsnd : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
      (encPair encUnary encBits) encBits := .snd encUnary encBits
  have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.2.length ≤ p.1))
      (encPair encUnary encBits) encBool :=
    ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.length_bits.comp hsnd).prod hfst)
  have hthen := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend hsnd (.const [true]))
    ((ComputableInPolyTime.bitsReplicate false).comp
      (ComputableInPolyTime.unary_sub.comp
        (hfst.prod (ComputableInPolyTime.length_bits.comp hsnd))))
  have helse := (ComputableInPolyTime.bitsReplicate false).comp
    (ComputableInPolyTime.unary_add.comp (hfst.prod (.const 1)))
  refine (ComputableInPolyTime.ite hcond hthen helse).of_enc_eq fun p => ?_
  by_cases h : p.2.length ≤ p.1 <;> simp [h]

private def stripTrailingFalseStep (st : Bool × List Bool) (b : Bool) : Bool × List Bool :=
  if st.1 then (true, b :: st.2) else if b then (true, []) else (false, [])

private theorem foldl_stripTrailingFalse (l : List Bool) :
    (l.foldl stripTrailingFalseStep (false, [])).2 = (l.dropWhile (!·)).tail.reverse := by
  have hgen : ∀ (l acc : List Bool),
      (l.foldl stripTrailingFalseStep (true, acc)).2 = l.reverse ++ acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b tl ih =>
      intro acc
      simp [stripTrailingFalseStep, ih, List.append_assoc]
  induction l with
  | nil => simp
  | cons b tl ih =>
    cases b
    · simpa [stripTrailingFalseStep] using ih
    · simpa [stripTrailingFalseStep] using hgen tl []

theorem computableInPolyTime_unpadSentinel :
    ComputableInPolyTime unpadSentinel encBits encBits := by
  have hstep : ComputableInPolyTime
      (fun p : (Bool × List Bool) × Bool => stripTrailingFalseStep p.1 p.2)
      (encPair (encPair encBool encBits) encBool) (encPair encBool encBits) := by
    unfold stripTrailingFalseStep
    fun_prop
  have hfold : ComputableInPolyTime
      (fun l : List Bool => l.foldl stripTrailingFalseStep (false, []))
      encBits (encPair encBool encBits) := by
    apply ComputableInPolyTime.foldl_of_bounded_growth (encA := encBool) (encL := encBits)
      (growth := 1) .id' (.const (false, [])) hstep
    rintro ⟨flag, acc⟩ b
    simp only [stripTrailingFalseStep, length_encPair, encBool_apply, encBits_apply]
    split_ifs <;> simp <;> omega
  exact ((ComputableInPolyTime.snd encBool encBits).comp
    (hfold.comp ComputableInPolyTime.bitsReverse)).of_enc_eq fun v => by
      congr 1; exact (foldl_stripTrailingFalse v.reverse).symm

theorem computableInPolyTime_liftPadSentinel {g : List Bool → List Bool}
    (hg : ComputableInPolyTime g encBits encBits) :
    ComputableInPolyTime (liftPadSentinel g) encBits encBits := by
  have hany : ComputableInPolyTime (fun v : List Bool => v.any id) encBits encBool :=
    ComputableInPolyTime.bitsAnyWithInput .id' (.snd encBits encBool)
  have hsub : ComputableInPolyTime (fun v : List Bool => v.length - 1) encBits encUnary :=
    ComputableInPolyTime.unary_sub.comp (ComputableInPolyTime.length_bits.prod (.const 1))
  exact (ComputableInPolyTime.ite hany
    (computableInPolyTime_padSentinel.comp
      (hsub.prod (hg.comp computableInPolyTime_unpadSentinel)))
    .id').of_enc_eq fun v => by simp [liftPadSentinel]

/-! ### Total polynomial-time decoder for `FiniteConfig` -/

section DecodeFiniteConfig

variable {k : ℕ} {Control Oracle : Type} [Finite Control] [Fintype Oracle]

private theorem computableInPolyTime_stackTape_ofList :
    ComputableInPolyTime (StackTape.ofList (Symbol := Bool))
      (encList (encOption encBool)) (encStackTape encBool) := by
  have hstep : ComputableInPolyTime
      (fun p : StackTape Bool × Option Bool => StackTape.cons p.2 p.1)
      (encPair (encStackTape encBool) (encOption encBool)) (encStackTape encBool) :=
    ComputableInPolyTime.stackTape_cons (.snd _ _) (.fst _ _)
  have hfold : ComputableInPolyTime
      (fun l : List (Option Bool) =>
        l.reverse.foldl (fun acc x => StackTape.cons x acc) StackTape.nil)
      (encList (encOption encBool)) (encStackTape encBool) := by
    refine ComputableInPolyTime.foldl_of_bounded_growth (encA := encOption encBool)
      (encL := encList (encOption encBool)) (growth := 5)
      (ComputableInPolyTime.listReverse (encOption encBool))
      (.const StackTape.nil) hstep fun acc x => ?_
    simp only [encStackTape_apply, StackTape.cons_toList]
    split_ifs
    · simp only [encList_cons, List.length_append, length_frame]
      have hx : (encOption encBool x).length ≤ 2 := by cases x <;> simp
      omega
    · simp
  refine hfold.of_enc_eq fun l => ?_
  congr 1
  simp [StackTape.ofList, List.foldl_reverse]

private noncomputable def decodeFiniteOpt (w : List Bool) : Option Control :=
  let _ := Fintype.ofFinite (Option Control)
  if h : w.length < Fintype.card (Option Control) then
    (Fintype.equivFin (Option Control)).symm ⟨w.length, h⟩
  else none

private theorem decodeFiniteOpt_enc (s : Option Control) :
    decodeFiniteOpt (encFinite (Option Control) s) = s := by
  let _ := Fintype.ofFinite (Option Control)
  have hlen : (encFinite (Option Control) s).length =
      (Fintype.equivFin (Option Control) s).val := by
    change (List.replicate (Fintype.equivFin (Option Control) s).val true).length = _
    simp
  change (if h : (encFinite (Option Control) s).length < Fintype.card (Option Control) then
    (Fintype.equivFin (Option Control)).symm ⟨(encFinite (Option Control) s).length, h⟩ else none) =
    s
  have hlt : (encFinite (Option Control) s).length < Fintype.card (Option Control) := by
    rw [hlen]; exact (Fintype.equivFin (Option Control) s).isLt
  simp only [hlt, ↓reduceDIte]
  have hfin : (⟨(encFinite (Option Control) s).length, hlt⟩ :
      Fin (Fintype.card (Option Control))) = Fintype.equivFin (Option Control) s :=
    Fin.ext hlen
  rw [hfin, Equiv.symm_apply_apply]

private theorem computableInPolyTime_decodeFiniteOpt :
    ComputableInPolyTime (decodeFiniteOpt (Control := Control))
      encBits (encFinite (Option Control)) := by
  let _ := Fintype.ofFinite (Option Control)
  let N := Fintype.card (Option Control)
  let tag (w : List Bool) : Fin (N + 1) :=
    ⟨min w.length N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have htag : ComputableInPolyTime tag encBits (encFinEnum (Fin (N + 1))) := by
    have hmin : ComputableInPolyTime (fun w : List Bool => min w.length N) encBits encUnary :=
      ComputableInPolyTime.unary_min.comp (ComputableInPolyTime.length_bits.prod (.const N))
    exact hmin.of_enc_eq fun w => by simp [tag]
  have hcases : ComputableInPolyTime
      (fun w : List Bool =>
        if h : (tag w).val < N then (Fintype.equivFin (Option Control)).symm ⟨(tag w).val, h⟩
        else none)
      encBits (encFinite (Option Control)) :=
    ComputableInPolyTime.finite_cases htag fun i =>
      ComputableInPolyTime.const (if h : i.val < N then
        (Fintype.equivFin (Option Control)).symm ⟨i.val, h⟩ else none)
  refine hcases.of_enc_eq fun w => ?_
  congr 1
  change (if h : w.length < N then (Fintype.equivFin (Option Control)).symm ⟨w.length, h⟩
      else none) =
    if h : min w.length N < N then (Fintype.equivFin (Option Control)).symm ⟨min w.length N, h⟩
    else none
  by_cases h : w.length < N
  · have hmin : min w.length N = w.length := Nat.min_eq_left (Nat.le_of_lt h)
    have hlt2 : min w.length N < N := by omega
    simp only [h, hlt2, ↓reduceDIte]
    congr 1; exact Fin.ext hmin.symm
  · have hmin : min w.length N = N := Nat.min_eq_right (Nat.le_of_not_lt h)
    have hnlt2 : ¬ (min w.length N < N) := by omega
    simp only [h, hnlt2, ↓reduceDIte]

private def decodeStackTapeBool (w : List Bool) : StackTape Bool :=
  StackTape.ofList ((Decoder.list (Decoder.option Decoder.bool)).decode w)

private theorem decodeStackTapeBool_enc (t : StackTape Bool) :
    decodeStackTapeBool (encStackTape encBool t) = t := by
  simp [decodeStackTapeBool, encStackTape_apply,
    (Decoder.list (Decoder.option Decoder.bool)).decode_enc]

private theorem computableInPolyTime_decodeStackTapeBool :
    ComputableInPolyTime decodeStackTapeBool encBits (encStackTape encBool) :=
  computableInPolyTime_stackTape_ofList.comp
    (Decoder.list (Decoder.option Decoder.bool)).computableInPolyTime

private def decodeBiTapeBool (w : List Bool) : BiTape Bool :=
  let p := (Decoder.pair (Decoder.option Decoder.bool)
    (Decoder.pair Decoder.bits Decoder.bits)).decode w
  ⟨p.1, decodeStackTapeBool p.2.1, decodeStackTapeBool p.2.2⟩

private theorem decodeBiTapeBool_enc (t : BiTape Bool) :
    decodeBiTapeBool (encBiTape encBool t) = t := by
  have henc : encBiTape encBool t =
      encPair (encOption encBool) (encPair encBits encBits)
        (t.head, encStackTape encBool t.left, encStackTape encBool t.right) := rfl
  simp only [decodeBiTapeBool, henc,
    (Decoder.pair (Decoder.option Decoder.bool)
      (Decoder.pair Decoder.bits Decoder.bits)).decode_enc,
    decodeStackTapeBool_enc]

private theorem computableInPolyTime_decodeBiTapeBool :
    ComputableInPolyTime decodeBiTapeBool encBits (encBiTape encBool) := by
  have hp := (Decoder.pair (Decoder.option Decoder.bool)
    (Decoder.pair Decoder.bits Decoder.bits)).computableInPolyTime
  exact ComputableInPolyTime.biTape_mk
    ((ComputableInPolyTime.fst _ _).comp hp)
    (computableInPolyTime_decodeStackTapeBool.comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hp)))
    (computableInPolyTime_decodeStackTapeBool.comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp)))

private noncomputable def decodePi {Index Value : Type} [Fintype Index]
    (dec : List Bool → Value) (w : List Bool) : Index → Value :=
  let l := (Decoder.list Decoder.bits).decode w
  fun i => dec (l.getD (Fintype.equivFin Index i).val [])

private theorem decodePi_enc {Index Value : Type} [Fintype Index]
    {enc : Value ↪ List Bool} {dec : List Bool → Value}
    (hdec : ∀ v, dec (enc v) = v) (f : Index → Value) :
    decodePi dec (encPi enc f) = f := by
  have henc : encPi enc f =
      encList encBits ((List.ofFn fun j => f ((Fintype.equivFin Index).symm j)).map enc) := by
    change List.flatMap (frame ∘ enc) (List.ofFn fun j => f ((Fintype.equivFin Index).symm j)) =
      List.flatMap (frame ∘ encBits)
        ((List.ofFn fun j => f ((Fintype.equivFin Index).symm j)).map enc)
    rw [List.flatMap_map]; rfl
  funext i
  simp only [decodePi, henc, (Decoder.list Decoder.bits).decode_enc]
  have hlt : (Fintype.equivFin Index i).val <
      ((List.ofFn fun j => f ((Fintype.equivFin Index).symm j)).map enc).length := by
    simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_map, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, hdec]

private theorem computableInPolyTime_decodePi {Index Value : Type} [Fintype Index]
    {enc : Value ↪ List Bool} {dec : List Bool → Value}
    (hdec : ComputableInPolyTime dec encBits enc) :
    ComputableInPolyTime (decodePi (Index := Index) dec) encBits (encPi enc) :=
  ComputableInPolyTime.pi fun i =>
    hdec.comp ((ComputableInPolyTime.listGetD (encA := encBits) []).comp
      ((Decoder.list Decoder.bits).computableInPolyTime.prod
        (.const (Fintype.equivFin Index i).val)))

/-- Decode a bitstring into a finite multi-tape Turing machine configuration. -/
noncomputable def decodeFiniteCfg (w : List Bool) : FiniteCfg k Bool Control :=
  let p := (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.unary (Decoder.pair Decoder.bits Decoder.bits)))).decode w
  let inp := p.1
  let st := decodeFiniteOpt (Control := Control) p.2.1
  let posVal := min p.2.2.1 (inp.length + 1)
  let work := decodePi (Index := Fin k) decodeBiTapeBool p.2.2.2.1
  let out := p.2.2.2.2
  ⟨inp, st, ⟨posVal, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, work, out⟩

theorem decodeFiniteCfg_enc (cfg : FiniteCfg k Bool Control) :
    decodeFiniteCfg (encFiniteCfg cfg) = cfg := by
  rcases cfg with ⟨inp, st, ⟨pos, hpos⟩, work, out⟩
  have henc : encFiniteCfg ⟨inp, st, ⟨pos, hpos⟩, work, out⟩ =
      encPair encBits (encPair encBits (encPair encUnary (encPair encBits encBits)))
        (inp, encFinite (Option Control) st, pos, encPi (encBiTape encBool) work, out) := rfl
  have hdec := (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.unary (Decoder.pair Decoder.bits Decoder.bits)))).decode_enc
    (inp, encFinite (Option Control) st, pos, encPi (encBiTape encBool) work, out)
  let mk : List Bool × List Bool × ℕ × List Bool × List Bool → FiniteCfg k Bool Control := fun p =>
    ⟨p.1, decodeFiniteOpt (Control := Control) p.2.1,
      ⟨min p.2.2.1 (p.1.length + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
      decodePi (Index := Fin k) decodeBiTapeBool p.2.2.2.1, p.2.2.2.2⟩
  change mk ((Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.unary (Decoder.pair Decoder.bits Decoder.bits)))).decode _) = _
  rw [henc, hdec]
  dsimp only [mk]
  rw [decodeFiniteOpt_enc, decodePi_enc decodeBiTapeBool_enc]
  simp only [FiniteCfg.mk.injEq, true_and, and_true, heq_eq_eq]
  exact Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp hpos))

theorem computableInPolyTime_decodeFiniteCfg :
    ComputableInPolyTime (decodeFiniteCfg (k := k) (Control := Control)) encBits encFiniteCfg := by
  have hp := (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.unary (Decoder.pair Decoder.bits Decoder.bits)))).computableInPolyTime
  have hinp := (ComputableInPolyTime.fst _ _).comp hp
  have hst := (computableInPolyTime_decodeFiniteOpt (Control := Control)).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hp))
  have hposRaw := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp))
  have hpos : ComputableInPolyTime
      (fun w => min ((Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
        (Decoder.pair Decoder.unary (Decoder.pair Decoder.bits Decoder.bits)))).decode w).2.2.1
        (((Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
          (Decoder.pair Decoder.unary (Decoder.pair Decoder.bits Decoder.bits)))).decode w).1.length
          + 1))
      encBits encUnary :=
    ComputableInPolyTime.unary_min.comp
      (hposRaw.prod (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.length_bits.comp hinp).prod (.const 1))))
  have hwork := (computableInPolyTime_decodePi (Index := Fin k)
      computableInPolyTime_decodeBiTapeBool).comp
    ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp))))
  have hout := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp)))
  exact ComputableInPolyTime.finiteCfg_mk hinp hst hpos hwork hout

private def decodeChannel (w : List Bool) : List Bool × BiTape Bool :=
  let p := (Decoder.pair Decoder.bits Decoder.bits).decode w
  (p.1, decodeBiTapeBool p.2)

private theorem decodeChannel_enc (ch : List Bool × BiTape Bool) :
    decodeChannel (encPair encBits (encBiTape encBool) ch) = ch := by
  have henc : encPair encBits (encBiTape encBool) ch =
      encPair encBits encBits (ch.1, encBiTape encBool ch.2) := rfl
  unfold decodeChannel
  rw [henc, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  simp only [decodeBiTapeBool_enc]

private theorem computableInPolyTime_decodeChannel :
    ComputableInPolyTime decodeChannel encBits (encPair encBits (encBiTape encBool)) := by
  have hp := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  exact ((ComputableInPolyTime.fst _ _).comp hp).prod
    (computableInPolyTime_decodeBiTapeBool.comp ((ComputableInPolyTime.snd _ _).comp hp))

/-- Total polynomial-time decoder for `encFiniteConfig`. -/
noncomputable def decodeFiniteConfig (w : List Bool) : FiniteConfig k Bool Control Oracle :=
  let p := (Decoder.pair Decoder.bits Decoder.bits).decode w
  ⟨decodeFiniteCfg p.1, decodePi decodeChannel p.2⟩

theorem decodeFiniteConfig_enc (cfg : FiniteConfig k Bool Control Oracle) :
    decodeFiniteConfig (encFiniteConfig cfg) = cfg := by
  have henc : encFiniteConfig cfg =
      encPair encBits encBits (encFiniteCfg cfg.tapes,
        encPi (encPair encBits (encBiTape encBool)) cfg.channels) := rfl
  unfold decodeFiniteConfig
  rw [henc, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
  dsimp only
  rw [decodeFiniteCfg_enc, decodePi_enc decodeChannel_enc]

theorem computableInPolyTime_decodeFiniteConfig :
    ComputableInPolyTime (decodeFiniteConfig (k := k) (Control := Control) (Oracle := Oracle))
      encBits encFiniteConfig := by
  have hp := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  exact ComputableInPolyTime.finiteConfig_mk
    (computableInPolyTime_decodeFiniteCfg.comp ((ComputableInPolyTime.fst _ _).comp hp))
    ((computableInPolyTime_decodePi (Index := Oracle) computableInPolyTime_decodeChannel).comp
      ((ComputableInPolyTime.snd _ _).comp hp))

end DecodeFiniteConfig

/-! ### Lemma 5 (`lem:reduction-equivalence`): Turing-to-many-one reduction -/

section ReductionEquivalenceCore

/-- Step budget `T = c * (L + 1)^d + 1` for simulating a polynomial-time Turing reduction. -/
@[expose] def simClock (c d L : ℕ) : ℕ := c * (L + 1) ^ d + 1

/-- Slot width sufficient to store an encoded TM configuration and oracle query. -/
@[expose] def simSlotW (cf c d L : ℕ) : ℕ := (cf + 1) * (L + 2 * simClock c d L + 1) + 1

/-- Total fixed bitstring length of the reversible reduction simulation tape for input length `L`.
-/
@[expose] def simTotalLen (cf c d L : ℕ) : ℕ :=
  let T := simClock c d L
  let W := simSlotW cf c d L
  2 * (T + 1) + (T + 1) * (W + 1) + T * (T + 1)

private theorem simTotalLen_strictMono (cf c d : ℕ) :
    StrictMono (simTotalLen cf c d) := by
  intro L₁ L₂ hlt
  have hT : simClock c d L₁ ≤ simClock c d L₂ := by
    unfold simClock
    exact Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)) 1
  have hW : simSlotW cf c d L₁ < simSlotW cf c d L₂ := by
    unfold simSlotW
    have h1 : L₁ + 2 * simClock c d L₁ + 1 < L₂ + 2 * simClock c d L₂ + 1 := by omega
    have hmul : (cf + 1) * (L₁ + 2 * simClock c d L₁ + 1) <
        (cf + 1) * (L₂ + 2 * simClock c d L₂ + 1) :=
      Nat.mul_lt_mul_of_pos_left h1 (by omega)
    omega
  unfold simTotalLen
  dsimp only
  have hA : 2 * (simClock c d L₁ + 1) ≤ 2 * (simClock c d L₂ + 1) := by omega
  have hB : (simClock c d L₁ + 1) * (simSlotW cf c d L₁ + 1) <
      (simClock c d L₂ + 1) * (simSlotW cf c d L₂ + 1) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
      (Nat.mul_le_mul_right _ (by omega))
  have hC : simClock c d L₁ * (simClock c d L₁ + 1) ≤ simClock c d L₂ * (simClock c d L₂ + 1) :=
    Nat.mul_le_mul hT (by omega)
  omega

private theorem le_simTotalLen (cf c d n : ℕ) : n ≤ simTotalLen cf c d n := by
  have h1 : n ≤ simSlotW cf c d n := by
    unfold simSlotW
    have : 1 * (n + 2 * simClock c d n + 1) ≤ (cf + 1) * (n + 2 * simClock c d n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : simSlotW cf c d n + 1 ≤ (simClock c d n + 1) * (simSlotW cf c d n + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold simTotalLen
  dsimp only
  omega

/-- Recover input length `L` from total simulation tape length `simTotalLen cf c d L`. -/
@[expose] def recoverSimLen (cf c d m : ℕ) : Option ℕ :=
  ((List.range (m + 1)).filter fun n => decide (simTotalLen cf c d n = m)).head?

theorem recoverSimLen_spec (cf c d n : ℕ) :
    recoverSimLen cf c d (simTotalLen cf c d n) = some n := by
  set m := simTotalLen cf c d n
  have hfilt : (List.range (m + 1)).filter (fun n' => decide (simTotalLen cf c d n' = m)) =
      [n] := by
    have hnodup : ((List.range (m + 1)).filter
        (fun n' => decide (simTotalLen cf c d n' = m))).Nodup :=
      List.nodup_range.filter _
    have hmem : ∀ n', n' ∈ (List.range (m + 1)).filter
        (fun n' => decide (simTotalLen cf c d n' = m)) ↔ n' = n := by
      intro n'
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨_, heq⟩
        exact (simTotalLen_strictMono cf c d).injective heq
      · rintro rfl
        exact ⟨Nat.lt_succ_of_le (le_simTotalLen cf c d n'), rfl⟩
    cases hf : (List.range (m + 1)).filter (fun n' => decide (simTotalLen cf c d n' = m)) with
    | nil =>
      have hin := (hmem n).mpr rfl
      rw [hf] at hin
      exact False.elim (List.not_mem_nil hin)
    | cons a tl =>
      have ha : a = n := (hmem a).mp (by simp [hf])
      subst ha
      cases tl with
      | nil => rfl
      | cons b tl' =>
        have hb : b = a := (hmem b).mp (by simp [hf])
        subst hb
        rw [hf, List.nodup_cons] at hnodup
        exact False.elim (hnodup.1 List.mem_cons_self)
  simp [recoverSimLen, hfilt]

theorem recoverSimLen_eq_some_iff (cf c d m n : ℕ) :
    recoverSimLen cf c d m = some n ↔ simTotalLen cf c d n = m := by
  constructor
  · intro h
    have hmem := List.mem_of_head? h
    simp only [List.mem_filter, decide_eq_true_eq] at hmem
    exact hmem.2
  · rintro rfl
    exact recoverSimLen_spec cf c d n

theorem computableInPolyTime_simClock (c d : ℕ) :
    ComputableInPolyTime (simClock c d) encUnary encUnary := by
  have h : ComputableInPolyTime (fun L => (Polynomial.C c * (Polynomial.X + 1) ^ d + 1).eval L)
      encUnary encUnary := ComputableInPolyTime.unary_eval _
  exact h.of_enc_eq fun L => by simp [simClock]

theorem computableInPolyTime_simSlotW (cf c d : ℕ) :
    ComputableInPolyTime (simSlotW cf c d) encUnary encUnary := by
  unfold simSlotW
  have hT := computableInPolyTime_simClock c d
  have hid : ComputableInPolyTime (fun L : ℕ => L) encUnary encUnary := .id'
  have hc2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := .const 2
  have hc1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hcf : ComputableInPolyTime (fun _ : ℕ => cf + 1) encUnary encUnary := .const (cf + 1)
  exact ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp
      (hcf.prod
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp
            (hid.prod (ComputableInPolyTime.unary_mul.comp (hc2.prod hT)))).prod
          hc1)))).prod hc1)

private theorem computableInPolyTime_simTotalLen (cf c d : ℕ) :
    ComputableInPolyTime (simTotalLen cf c d) encUnary encUnary := by
  unfold simTotalLen
  have hT := computableInPolyTime_simClock c d
  have hW := computableInPolyTime_simSlotW cf c d
  have hT1 := ComputableInPolyTime.unary_add.comp (hT.prod (.const 1))
  have hW1 := ComputableInPolyTime.unary_add.comp (hW.prod (.const 1))
  have hc2 : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := .const 2
  exact ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (hc2.prod hT1)).prod
        (ComputableInPolyTime.unary_mul.comp (hT1.prod hW1)))).prod
      (ComputableInPolyTime.unary_mul.comp (hT.prod hT1)))

theorem computableInPolyTime_recoverSimLen (cf c d : ℕ) :
    ComputableInPolyTime (recoverSimLen cf c d) encUnary (encOption encUnary) := by
  unfold recoverSimLen
  have ha := (computableInPolyTime_simTotalLen cf c d).comp (.snd encUnary encUnary)
  have hb : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
    .fst encUnary encUnary
  have hle1 := ComputableInPolyTime.unary_le.comp (ha.prod hb)
  have hle2 := ComputableInPolyTime.unary_le.comp (hb.prod ha)
  have hpred : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (simTotalLen cf c d p.2 = p.1))
      (encPair encUnary encUnary) encBool :=
    (ComputableInPolyTime.bool_and.comp (hle1.prod hle2)).of_enc_eq fun p => by
      congr 1; simp only [Function.comp_apply]
      by_cases h : simTotalLen cf c d p.2 = p.1 <;> simp [h]; omega
  have hid : ComputableInPolyTime (fun m : ℕ => m) encUnary encUnary := .id'
  have hrange : ComputableInPolyTime (fun m => List.range (m + 1)) encUnary (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add.comp (hid.prod (.const 1)))
  exact (ComputableInPolyTime.head? (enc := encUnary)).comp
    (ComputableInPolyTime.filterWithInput hrange hpred)

/-- Replace slice `[off, off + seg.length)` of `w` by `seg`. -/
@[expose] def spliceSlice (w : List Bool) (off : ℕ) (seg : List Bool) : List Bool :=
  w.take off ++ seg ++ w.drop (off + seg.length)

theorem length_spliceSlice {w seg : List Bool} {off : ℕ} (h : off + seg.length ≤ w.length) :
    (spliceSlice w off seg).length = w.length := by
  simp [spliceSlice]; omega

theorem slice_spliceSlice_eq {w seg : List Bool} {off : ℕ} (h : off + seg.length ≤ w.length) :
    ((spliceSlice w off seg).drop off).take seg.length = seg := by
  unfold spliceSlice
  have ht : (w.take off).length = off := List.length_take_of_le (by omega)
  rw [List.append_assoc, List.drop_append, ht, List.drop_of_length_le (by omega),
    List.nil_append, Nat.sub_self, List.drop_zero, List.take_left]

theorem slice_spliceSlice_disjoint_left {w seg : List Bool} {off off' len' : ℕ}
    (hdisj : off' + len' ≤ off) (h : off + seg.length ≤ w.length) :
    ((spliceSlice w off seg).drop off').take len' = (w.drop off').take len' := by
  unfold spliceSlice
  have ht : (w.take off).length = off := List.length_take_of_le (by omega)
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
  simp only [List.length_take, List.length_drop, List.length_append, List.length_take,
    Nat.min_eq_left (show off ≤ w.length by omega)] at hi₁ hi₂
  simp only [List.getElem_take, List.getElem_drop, List.append_assoc]
  rw [List.getElem_append_left (by rw [ht]; omega), List.getElem_take]

theorem slice_spliceSlice_disjoint_right {w seg : List Bool} {off off' len' : ℕ}
    (hdisj : off + seg.length ≤ off') (h : off + seg.length ≤ w.length) :
    ((spliceSlice w off seg).drop off').take len' = (w.drop off').take len' := by
  unfold spliceSlice
  have ht : (w.take off).length = off := List.length_take_of_le (by omega)
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ => ?_
  simp only [List.length_take, List.length_drop, List.length_append,
    Nat.min_eq_left (show off ≤ w.length by omega)] at hi₁ hi₂
  simp only [List.getElem_take, List.getElem_drop]
  have hge : (w.take off ++ seg).length ≤ off' + i := by simp [ht]; omega
  rw [List.getElem_append_right hge, List.getElem_drop]
  congr 1
  simp [ht]; omega

theorem spliceSlice_spliceSlice_same {w seg₁ seg₂ : List Bool} {off : ℕ}
    (hlen : seg₁.length = seg₂.length) (h : off + seg₁.length ≤ w.length) :
    spliceSlice (spliceSlice w off seg₁) off seg₂ = spliceSlice w off seg₂ := by
  unfold spliceSlice
  have ht : (w.take off).length = off := List.length_take_of_le (by omega)
  have htake : (w.take off ++ seg₁ ++ w.drop (off + seg₁.length)).take off = w.take off := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have hdrop : (w.take off ++ seg₁ ++ w.drop (off + seg₁.length)).drop (off + seg₂.length) =
      w.drop (off + seg₂.length) := by
    rw [← hlen, List.drop_append]
    have hl : (w.take off ++ seg₁).length = off + seg₁.length := by simp [ht]
    rw [hl, List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero]
  rw [htake, hdrop]

theorem spliceSlice_self {w : List Bool} {off len : ℕ} (h : off + len ≤ w.length) :
    spliceSlice w off ((w.drop off).take len) = w := by
  unfold spliceSlice
  have hl : ((w.drop off).take len).length = len := by simp; omega
  rw [hl, List.append_assoc, show w.drop (off + len) = (w.drop off).drop len by
    rw [List.drop_drop, Nat.add_comm], List.take_append_drop, List.take_append_drop]

theorem computableInPolyTime_spliceSlice {α : Type} {enc : α ↪ List Bool}
    {w seg : α → List Bool} {off : α → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hoff : ComputableInPolyTime off enc encUnary)
    (hseg : ComputableInPolyTime seg enc encBits) :
    ComputableInPolyTime (fun a => spliceSlice (w a) (off a) (seg a)) enc encBits := by
  unfold spliceSlice
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsTakeWithInput hw hoff) hseg)
    (ComputableInPolyTime.bitsDropWithInput hw
      (ComputableInPolyTime.unary_add.comp
        (hoff.prod (ComputableInPolyTime.length_bits.comp hseg))))

/-- Bit offset of the outer clock register `c1` in the simulation tape. -/
@[expose] def simC1Off : ℕ := 0

/-- Bit offset of the inner clock register `c2` in the simulation tape. -/
@[expose] def simC2Off (T : ℕ) : ℕ := T + 1

/-- Bit offset of the `j`-th history slot in the simulation tape. -/
@[expose] def simSlotOff (T W j : ℕ) : ℕ := 2 * (T + 1) + j * (W + 1)

/-- Bit offset of the `j`-th oracle-call counter in the simulation tape. -/
@[expose] def simOrcOff (T W j : ℕ) : ℕ := 2 * (T + 1) + (T + 1) * (W + 1) + j * (T + 1)

/-- One reversible body step of the polynomial-time Turing-reduction simulation. -/
@[expose] noncomputable def simBodyStep {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (g : List Bool → List Bool)
    (cf c d L : ℕ) (w : List Bool) : List Bool :=
  let T := simClock c d L
  let W := simSlotW cf c d L
  let c1 := (w.drop simC1Off).take (T + 1)
  let c2 := (w.drop (simC2Off T)).take (T + 1)
  let j := ofBits c1
  let t := ofBits c2
  if j < T then
    let sOff := simSlotOff T W j
    let nextOff := simSlotOff T W (j + 1)
    let oOff := simOrcOff T W j
    let slotJ := (w.drop sOff).take (W + 1)
    let cfg := decodeFiniteConfig (k := k) (Control := Fin m) (Oracle := Unit) (unpadSentinel slotJ)
    if (machine.pendingQuery cfg).isSome then
      let q := machine.pendingRequest cfg
      let qp := decodeIterInput q
      let nq := min qp.1 (2 ^ T - 1)
      if t = 0 then
        let orcJ := (w.drop oOff).take (T + 1)
        spliceSlice w oOff (xorBits orcJ (padSentinel T qp.2))
      else if t ≤ nq then
        let orcJ := (w.drop oOff).take (T + 1)
        spliceSlice w oOff (liftPadSentinel g orcJ)
      else if t = nq + 1 then
        let orcJ := (w.drop oOff).take (T + 1)
        let ans := unpadSentinel orcJ
        let nextCfg := machine.receiveWord (cfg, ans)
        let nextSlot := (w.drop nextOff).take (W + 1)
        spliceSlice w nextOff (xorBits nextSlot (padSentinel W (encFiniteConfig nextCfg)))
      else w
    else
      if t = 0 then
        let nextCfg := machine.localStep cfg
        let nextSlot := (w.drop nextOff).take (W + 1)
        spliceSlice w nextOff (xorBits nextSlot (padSentinel W (encFiniteConfig nextCfg)))
      else w
  else w

/-- Advance the two-level binary clock `(c1, c2)` in the simulation tape. -/
@[expose] def simClockStep (T : ℕ) (w : List Bool) : List Bool :=
  let c1 := (w.drop simC1Off).take (T + 1)
  let c2 := (w.drop (simC2Off T)).take (T + 1)
  let c2' := incBits c2
  let c1' := if c2'.any id then c1 else incBits c1
  spliceSlice (spliceSlice w simC1Off c1') (simC2Off T) c2'

/-- Reverse the two-level binary clock `(c1, c2)` in the simulation tape. -/
@[expose] def simClockInv (T : ℕ) (w : List Bool) : List Bool :=
  let c1 := (w.drop simC1Off).take (T + 1)
  let c2 := (w.drop (simC2Off T)).take (T + 1)
  let c1' := if c2.any id then c1 else decBits c1
  let c2' := decBits c2
  spliceSlice (spliceSlice w simC1Off c1') (simC2Off T) c2'

/-- Complete forward step (body followed by clock increment) of the Turing-reduction simulation. -/
@[expose] noncomputable def simStep {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (g : List Bool → List Bool)
    (cf c d : ℕ) (w : List Bool) : List Bool :=
  match recoverSimLen cf c d w.length with
  | none => w
  | some L => simClockStep (simClock c d L) (simBodyStep machine g cf c d L w)

/-- Complete inverse step (clock decrement followed by inverse body) of the simulation. -/
@[expose] noncomputable def simStepInv {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (ginv : List Bool → List Bool)
    (cf c d : ℕ) (w : List Bool) : List Bool :=
  match recoverSimLen cf c d w.length with
  | none => w
  | some L => simBodyStep machine ginv cf c d L (simClockInv (simClock c d L) w)

theorem simClock_def (c d L : ℕ) : simClock c d L = c * (L + 1) ^ d + 1 := rfl

theorem simTotalLen_def (cf c d L : ℕ) :
    simTotalLen cf c d L =
      let T := simClock c d L
      let W := simSlotW cf c d L
      2 * (T + 1) + (T + 1) * (W + 1) + T * (T + 1) := rfl

theorem simC1Off_def : simC1Off = 0 := rfl

theorem simC2Off_def (T : ℕ) : simC2Off T = T + 1 := rfl

theorem simSlotOff_def (T W j : ℕ) : simSlotOff T W j = 2 * (T + 1) + j * (W + 1) := rfl

theorem simOrcOff_def (T W j : ℕ) :
    simOrcOff T W j = 2 * (T + 1) + (T + 1) * (W + 1) + j * (T + 1) := rfl

theorem simBodyStep_def {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (g : List Bool → List Bool)
    (cf c d L : ℕ) (w : List Bool) :
    simBodyStep machine g cf c d L w =
      let T := simClock c d L
      let W := simSlotW cf c d L
      let c1 := (w.drop simC1Off).take (T + 1)
      let c2 := (w.drop (simC2Off T)).take (T + 1)
      let j := ofBits c1
      let t := ofBits c2
      if j < T then
        let sOff := simSlotOff T W j
        let nextOff := simSlotOff T W (j + 1)
        let oOff := simOrcOff T W j
        let slotJ := (w.drop sOff).take (W + 1)
        let cfg := decodeFiniteConfig (k := k) (Control := Fin m) (Oracle := Unit)
          (unpadSentinel slotJ)
        if (machine.pendingQuery cfg).isSome then
          let q := machine.pendingRequest cfg
          let qp := decodeIterInput q
          let nq := min qp.1 (2 ^ T - 1)
          if t = 0 then
            let orcJ := (w.drop oOff).take (T + 1)
            spliceSlice w oOff (xorBits orcJ (padSentinel T qp.2))
          else if t ≤ nq then
            let orcJ := (w.drop oOff).take (T + 1)
            spliceSlice w oOff (liftPadSentinel g orcJ)
          else if t = nq + 1 then
            let orcJ := (w.drop oOff).take (T + 1)
            let ans := unpadSentinel orcJ
            let nextCfg := machine.receiveWord (cfg, ans)
            let nextSlot := (w.drop nextOff).take (W + 1)
            spliceSlice w nextOff (xorBits nextSlot (padSentinel W (encFiniteConfig nextCfg)))
          else w
        else
          if t = 0 then
            let nextCfg := machine.localStep cfg
            let nextSlot := (w.drop nextOff).take (W + 1)
            spliceSlice w nextOff (xorBits nextSlot (padSentinel W (encFiniteConfig nextCfg)))
          else w
      else w := rfl

theorem simClockStep_def (T : ℕ) (w : List Bool) :
    simClockStep T w =
      let c1 := (w.drop simC1Off).take (T + 1)
      let c2 := (w.drop (simC2Off T)).take (T + 1)
      let c2' := incBits c2
      let c1' := if c2'.any id then c1 else incBits c1
      spliceSlice (spliceSlice w simC1Off c1') (simC2Off T) c2' := rfl

theorem simClockInv_def (T : ℕ) (w : List Bool) :
    simClockInv T w =
      let c1 := (w.drop simC1Off).take (T + 1)
      let c2 := (w.drop (simC2Off T)).take (T + 1)
      let c1' := if c2.any id then c1 else decBits c1
      let c2' := decBits c2
      spliceSlice (spliceSlice w simC1Off c1') (simC2Off T) c2' := rfl

theorem simStep_def {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (g : List Bool → List Bool)
    (cf c d : ℕ) (w : List Bool) :
    simStep machine g cf c d w =
      match recoverSimLen cf c d w.length with
      | none => w
      | some L => simClockStep (simClock c d L) (simBodyStep machine g cf c d L w) := rfl

theorem simStepInv_def {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (ginv : List Bool → List Bool)
    (cf c d : ℕ) (w : List Bool) :
    simStepInv machine ginv cf c d w =
      match recoverSimLen cf c d w.length with
      | none => w
      | some L => simBodyStep machine ginv cf c d L (simClockInv (simClock c d L) w) := rfl

end ReductionEquivalenceCore

end Papers.arxiv_2112_11607
