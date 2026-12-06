module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijing Zheng, Haibin Kan, Yanjun Li, Jie
   Peng, Deng Tang, "Constructing New APN Functions Through Relative Trace Functions",
   arXiv:2101.11535v1, https://arxiv.org/abs/2101.11535v1, DOI:
   https://doi.org/10.1109/tit.2022.3186899. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Finite.Basic

/-!
# Bitmask Representation of `GF(2^d)` Elements for Concrete Field Verification

Kernel-reducible bitmask polynomial arithmetic over `ZMod 2` and evaluation homomorphisms into
`GaloisField 2 d` (`d ≤ 14`), used to verify concrete field witnesses and counterexamples in
`Examples.lean` and `ErrataWitnesses.lean`.
-/

public section

namespace Papers.arxiv_2101_11535

open Polynomial FiniteField

/-- Polynomial in `(ZMod 2)[X]` corresponding to the binary digits of `m < 2 ^ 32`. -/
noncomputable def polyOfMask (m : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range 32, if m.testBit i then X ^ i else 0

lemma polyOfMask_def (m : ℕ) :
    polyOfMask m = ∑ i ∈ Finset.range 32, if m.testBit i then X ^ i else 0 := by
  rw [polyOfMask]

/-- Single-step multiplication by `X` modulo the bitmask polynomial `p` of degree `d`. -/
@[expose] def gfMulStep (p d a : ℕ) : ℕ :=
  let a' := a <<< 1
  if a' &&& (1 <<< d) ≠ 0 then a' ^^^ p else a'

/-- Fuel-bounded shift-and-add multiplication in `GF(2)[X] / (p)`. -/
@[expose] def gfMulAux (p d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
    let acc' := if b &&& 1 = 1 then acc ^^^ a else acc
    gfMulAux p d k (gfMulStep p d a) (b >>> 1) acc'

/-- Multiplication of bitmask residues modulo `p` of degree `d`. -/
@[expose] def gfMul (p d a b : ℕ) : ℕ := gfMulAux p d d a b 0

/-- Fuel-bounded binary exponentiation modulo `p` of degree `d`. -/
@[expose] def gfPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 1
  | fuel + 1, p, d, a, n =>
    if n = 0 then 1
    else
      let half := gfPowAux fuel p d a (n / 2)
      let sq := gfMul p d half half
      if n % 2 = 0 then sq else gfMul p d sq a

/-- Binary exponentiation `a ^ n` modulo `p` of degree `d` for `n < 2 ^ 15`. -/
@[expose] def gfPow (p d a n : ℕ) : ℕ := gfPowAux 15 p d a n

/-- Fuel-bounded carry-less polynomial multiplication in `(ZMod 2)[X]`. -/
@[expose] def polyMulAux (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, b, acc =>
    let acc' := if b &&& 1 = 1 then acc ^^^ a else acc
    polyMulAux (a <<< 1) k (b >>> 1) acc'

/-- Carry-less polynomial multiplication of bitmasks `< 2 ^ 16` and `< 2 ^ 15`. -/
@[expose] def polyMulNat (a b : ℕ) : ℕ := polyMulAux a 15 b 0

/-- Structural binary-tree universal Boolean check over `lo ≤ i < lo + 2 ^ depth`. -/
@[expose] def allRangePow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allRangePow2 f d lo && allRangePow2 f d (lo + 2 ^ d)

lemma allRangePow2_spec {f : ℕ → Bool} :
    ∀ {d lo : ℕ}, allRangePow2 f d lo = true → ∀ i, lo ≤ i → i < lo + 2 ^ d → f i = true
  | 0, lo, h, i, h1, h2 => by
    have : i = lo := by omega
    subst this; simpa [allRangePow2] using h
  | d + 1, lo, h, i, h1, h2 => by
    rw [allRangePow2, Bool.and_eq_true] at h
    by_cases hi : i < lo + 2 ^ d
    · exact allRangePow2_spec h.1 i h1 hi
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact allRangePow2_spec h.2 i (by omega) (by omega)

/-- One-step unfolding of `allRangePow2` at explicit depth `d + 1`. -/
lemma allRangePow2_succ (f : ℕ → Bool) (d lo : ℕ) :
    allRangePow2 f (d + 1) lo = (allRangePow2 f d lo && allRangePow2 f d (lo + 2 ^ d)) := rfl

/-- Kernel-friendly bounded universal Boolean check over `0 ≤ i < n` (for `n ≤ 1024`). -/
@[expose] def allBelow (f : ℕ → Bool) (n : ℕ) : Bool :=
  allRangePow2 (fun i ↦ if i < n then f i else true) 10 0

/-- Splits `allBelow f n = true` into eight depth-7 (`128`-element) Boolean range checks. -/
lemma allBelow_of_octiles {f : ℕ → Bool} {n : ℕ}
    (ho0 : allRangePow2 (fun i ↦ if i < n then f i else true) 7 0 = true)
    (ho1 : allRangePow2 (fun i ↦ if i < n then f i else true) 7 128 = true)
    (ho2 : allRangePow2 (fun i ↦ if i < n then f i else true) 7 256 = true)
    (ho3 : allRangePow2 (fun i ↦ if i < n then f i else true) 7 384 = true)
    (ho4 : allRangePow2 (fun i ↦ if i < n then f i else true) 7 512 = true)
    (ho5 : allRangePow2 (fun i ↦ if i < n then f i else true) 7 640 = true)
    (ho6 : allRangePow2 (fun i ↦ if i < n then f i else true) 7 768 = true)
    (ho7 : allRangePow2 (fun i ↦ if i < n then f i else true) 7 896 = true) :
    allBelow f n = true := by
  dsimp only [allBelow]
  rw [allRangePow2_succ _ 9, allRangePow2_succ _ 8 0, allRangePow2_succ _ 8 (0 + 2 ^ 9),
    allRangePow2_succ _ 7 0, allRangePow2_succ _ 7 (0 + 2 ^ 8),
    allRangePow2_succ _ 7 (0 + 2 ^ 9), allRangePow2_succ _ 7 (0 + 2 ^ 9 + 2 ^ 8)]
  simp only [Nat.zero_add, show 2 ^ 9 = 512 by rfl, show 2 ^ 8 = 256 by rfl,
    show 2 ^ 7 = 128 by rfl, show 256 + 128 = 384 by rfl, show 512 + 128 = 640 by rfl,
    show 512 + 256 = 768 by rfl, show 768 + 128 = 896 by rfl, Bool.and_eq_true]
  exact ⟨⟨⟨ho0, ho1⟩, ⟨ho2, ho3⟩⟩, ⟨⟨ho4, ho5⟩, ⟨ho6, ho7⟩⟩⟩

lemma allBelow_spec {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) (i : ℕ) (hi : i < n)
    (hn : n ≤ 1024 := by omega) : f i = true := by
  have h1 := allRangePow2_spec h i (Nat.zero_le i) (by omega)
  simpa [hi] using h1

/-- Step-by-step trace verifier for binary exponentiation `a ^ n ≡ val (mod p)` in degree `d`,
avoiding deep kernel recursion stacks when chaining squarings. -/
@[expose] def checkPowTrace (p d a : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | k, v, (k', v') :: rest =>
    if k' = 2 * k then
      (k != 0) && (gfMul p d v v == v') && checkPowTrace p d a k' v' rest
    else if k' = 2 * k + 1 then
      (gfMul p d (gfMul p d v v) a == v') && checkPowTrace p d a k' v' rest
    else false

private lemma checkPowTrace_aux {p d a : ℕ} :
    ∀ (trace : List (ℕ × ℕ)) (fuel k v : ℕ),
      gfPowAux fuel p d a k = v →
      checkPowTrace p d a k v trace = true →
      gfPowAux (fuel + trace.length) p d a (trace.getLastD (k, v)).1 =
        (trace.getLastD (k, v)).2
  | [], fuel, k, v, hv, _ => by simpa using hv
  | (k', v') :: rest, fuel, k, v, hv, hchk => by
    simp only [checkPowTrace] at hchk
    split_ifs at hchk with hk2 hk21
    · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hk0, hmul⟩, hrest⟩
      have hstep : gfPowAux (fuel + 1) p d a k' = v' := by
        subst hk2
        have h2k0 : 2 * k ≠ 0 := by omega
        have hdiv : (2 * k) / 2 = k := by omega
        have hmod : (2 * k) % 2 = 0 := by omega
        simp [gfPowAux, h2k0, hdiv, hmod, hv, hmul]
      have hrec := checkPowTrace_aux rest (fuel + 1) k' v' hstep hrest
      have hlen : fuel + ((k', v') :: rest).length = fuel + 1 + rest.length := by simp; omega
      rw [hlen]
      cases rest <;> exact hrec
    · simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨hmul, hrest⟩
      have hstep : gfPowAux (fuel + 1) p d a k' = v' := by
        subst hk21
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp [gfPowAux, hdiv, hv, hmul]
      have hrec := checkPowTrace_aux rest (fuel + 1) k' v' hstep hrest
      have hlen : fuel + ((k', v') :: rest).length = fuel + 1 + rest.length := by simp; omega
      rw [hlen]
      cases rest <;> exact hrec

lemma gfPow_of_checkPowTrace {p d a n val : ℕ} (trace : List (ℕ × ℕ))
    (hlen : trace.length ≤ 15) (hlast : trace.getLastD (0, 1) = (n, val))
    (hchk : checkPowTrace p d a 0 1 trace = true) :
    gfPow p d a n = val := by
  have h0 : gfPowAux (15 - trace.length) p d a 0 = 1 := by
    cases 15 - trace.length <;> rfl
  have h1 := checkPowTrace_aux trace (15 - trace.length) 0 1 h0 hchk
  have hfuel : 15 - trace.length + trace.length = 15 := by omega
  rw [hfuel, hlast] at h1
  exact h1

/-- Evaluation of the bitmask polynomial `polyOfMask m` at `z`. -/
noncomputable def evalMask {E : Type*} [CommRing E] [Algebra (ZMod 2) E]
    (z : E) (m : ℕ) : E :=
  Polynomial.aeval z (polyOfMask m)

lemma evalMask_def {E : Type*} [CommRing E] [Algebra (ZMod 2) E] (z : E) (m : ℕ) :
    evalMask z m = Polynomial.aeval z (polyOfMask m) := by
  rw [evalMask]

private lemma and_one_shiftLeft_ne_zero_iff (x d : ℕ) :
    (x &&& (1 <<< d) ≠ 0) ↔ x.testBit d = true := by
  rw [Nat.shiftLeft_eq, one_mul]
  constructor
  · intro hne
    by_contra hfalse
    have hbf : x.testBit d = false := Bool.eq_false_iff.mpr hfalse
    apply hne
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hid : d = i
    · subst hid; simp [hbf]
    · simp [hid]
  · intro htrue heq
    have hbit := congrArg (fun n ↦ n.testBit d) heq
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, htrue] at hbit
    simp at hbit

private lemma lt_two_pow_of_testBit_eq_false {a d : ℕ}
    (h : ∀ i, d ≤ i → a.testBit i = false) : a < 2 ^ d := by
  have hand : a &&& (2 ^ d - 1) = a := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and]
    by_cases hid : i < d
    · simp [Nat.testBit_two_pow_sub_one, hid]
    · have hf : a.testBit i = false := h i (Nat.not_lt.mp hid)
      rw [hf, Bool.false_and]
  rw [← hand, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt a (Nat.two_pow_pos d)

lemma polyOfMask_zero : polyOfMask 0 = 0 := by
  simp [polyOfMask]

lemma polyOfMask_one : polyOfMask 1 = 1 := by
  rw [polyOfMask, Finset.sum_eq_single 0]
  · simp [Nat.testBit]
  · intro i _ hi0
    have hbit : (1 : ℕ).testBit i = false := by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
      exact decide_eq_false (Ne.symm hi0)
    simp [hbit]
  · simp

lemma polyOfMask_two : polyOfMask 2 = X := by
  rw [polyOfMask, Finset.sum_eq_single 1]
  · simp [Nat.testBit]
  · intro i _ hi1
    have hbit : (2 : ℕ).testBit i = false := by
      rw [show (2 : ℕ) = 2 ^ 1 from rfl, Nat.testBit_two_pow]
      exact decide_eq_false (Ne.symm hi1)
    simp [hbit]
  · simp

lemma polyOfMask_xor (a b : ℕ) : polyOfMask (a ^^^ b) = polyOfMask a + polyOfMask b := by
  simp only [polyOfMask, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]

lemma polyOfMask_shiftLeft_one {a : ℕ} (ha : a < 2 ^ 31) :
    polyOfMask (a <<< 1) = X * polyOfMask a := by
  simp only [polyOfMask, Finset.mul_sum]
  rw [Finset.sum_range_succ' (fun i ↦ if (a <<< 1).testBit i then (X : (ZMod 2)[X]) ^ i else 0),
    Finset.sum_range_succ (fun i ↦ X * if a.testBit i then (X : (ZMod 2)[X]) ^ i else 0)]
  have h0 : (a <<< 1).testBit 0 = false := by simp
  have h31 : a.testBit 31 = false := Nat.testBit_lt_two_pow ha
  have ht0 : (if (a <<< 1).testBit 0 then (X : (ZMod 2)[X]) ^ 0 else 0) = 0 := by simp [h0]
  have ht31 : (X : (ZMod 2)[X]) * (if a.testBit 31 then X ^ 31 else 0) = 0 := by simp [h31]
  rw [ht0, ht31, add_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbit : (a <<< 1).testBit (i + 1) = a.testBit i := by
    rw [Nat.testBit_shiftLeft]; simp
  rw [hbit]; split_ifs <;> ring

lemma polyOfMask_shiftRight_one {b : ℕ} (hb : b < 2 ^ 32) :
    polyOfMask b = X * polyOfMask (b >>> 1) + (if b &&& 1 = 1 then 1 else 0) := by
  have hhalf : (b >>> 1) < 2 ^ 31 := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  rw [← polyOfMask_shiftLeft_one hhalf]
  have heq : b = ((b >>> 1) <<< 1) ^^^ (if b &&& 1 = 1 then 1 else 0) := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, Nat.shiftLeft_eq]
      have hmod : b &&& 1 = b % 2 := Nat.and_one_is_mod b
      by_cases h1 : b &&& 1 = 1
      · have hm1 : b % 2 = 1 := hmod.symm.trans h1
        simp only [h1, ↓reduceIte, hm1]; simp
      · have hm0 : b % 2 = 0 := by omega
        simp only [h1, ↓reduceIte, hm0]; simp
    | succ k =>
      have hk_one : (if b &&& 1 = 1 then (1 : ℕ) else 0).testBit (k + 1) = false := by
        split_ifs
        · rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp
        · simp
      rw [hk_one, Bool.xor_false, Nat.testBit_shiftLeft]
      simp [Nat.testBit_shiftRight, Nat.add_comm 1 k]
  conv_lhs => rw [heq]
  rw [polyOfMask_xor]
  congr 1
  split_ifs
  · exact polyOfMask_one
  · exact polyOfMask_zero

private lemma polyOfMask_polyMulAux :
    ∀ k ≤ 15, ∀ a b acc, a < 2 ^ (31 - k) → b < 2 ^ k →
      polyOfMask (polyMulAux a k b acc) = polyOfMask acc + polyOfMask a * polyOfMask b
  | 0, _, a, b, acc, _, hb => by
    rw [pow_zero] at hb
    have hb0 : b = 0 := by omega
    subst hb0
    simp [polyMulAux, polyOfMask_zero]
  | k + 1, hk, a, b, acc, ha, hb => by
    rw [polyMulAux]
    have ha31 : a < 2 ^ 31 := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
    have ha_sh : (a <<< 1) < 2 ^ (31 - k) := by
      rw [Nat.shiftLeft_eq]
      have hpow : 2 ^ (31 - k) = 2 ^ (31 - (k + 1)) * 2 := by
        rw [← pow_succ]; congr 1; omega
      omega
    have hb32 : b < 2 ^ 32 := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
    have hb_half : (b >>> 1) < 2 ^ k := by
      rw [Nat.shiftRight_eq_div_pow]
      rw [pow_succ'] at hb
      omega
    rw [polyOfMask_polyMulAux k (by omega) (a <<< 1) (b >>> 1)
      (if b &&& 1 = 1 then acc ^^^ a else acc) ha_sh hb_half,
      polyOfMask_shiftLeft_one ha31, polyOfMask_shiftRight_one hb32]
    by_cases h1 : b &&& 1 = 1
    · simp only [h1, ↓reduceIte, polyOfMask_xor]; ring
    · simp only [h1, ↓reduceIte]; ring

lemma polyOfMask_polyMulNat {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 15) :
    polyOfMask (polyMulNat a b) = polyOfMask a * polyOfMask b := by
  have h1 := polyOfMask_polyMulAux 15 le_rfl a b 0 ha hb
  rw [polyMulNat, h1, polyOfMask_zero, zero_add]

lemma gfMulStep_lt {p d a : ℕ} (hp_lt : p < 2 ^ (d + 1)) (hp_bit : p.testBit d = true)
    (ha : a < 2 ^ d) : gfMulStep p d a < 2 ^ d := by
  dsimp only [gfMulStep]
  have ha' : (a <<< 1) < 2 ^ (d + 1) := by
    rw [Nat.shiftLeft_eq, pow_succ]; omega
  split_ifs with hne
  · have hb : (a <<< 1).testBit d = true := (and_one_shiftLeft_ne_zero_iff (a <<< 1) d).mp hne
    refine lt_two_pow_of_testBit_eq_false fun i hi ↦ ?_
    rw [Nat.testBit_xor]
    rcases eq_or_lt_of_le hi with rfl | hgt
    · rw [hb, hp_bit]; rfl
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by decide) hgt)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hp_lt (Nat.pow_le_pow_right (by decide) hgt))]
      rfl
  · have hb : (a <<< 1).testBit d = false :=
      Bool.eq_false_iff.mpr fun htrue ↦ hne ((and_one_shiftLeft_ne_zero_iff (a <<< 1) d).mpr htrue)
    refine lt_two_pow_of_testBit_eq_false fun i hi ↦ ?_
    rcases eq_or_lt_of_le hi with rfl | hgt
    · exact hb
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by decide) hgt))

lemma polyOfMask_gfMulStep {p d a : ℕ} (hd : d ≤ 14) (ha : a < 2 ^ d) :
    ∃ q : (ZMod 2)[X], polyOfMask (gfMulStep p d a) = X * polyOfMask a + q * polyOfMask p := by
  have ha31 : a < 2 ^ 31 := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
  dsimp only [gfMulStep]
  split_ifs with hb
  · exact ⟨1, by rw [polyOfMask_xor, polyOfMask_shiftLeft_one ha31, one_mul]⟩
  · exact ⟨0, by rw [polyOfMask_shiftLeft_one ha31, zero_mul, add_zero]⟩

private lemma polyOfMask_gfMulAux {p d : ℕ} (hd : d ≤ 14) (hp_lt : p < 2 ^ (d + 1))
    (hp_bit : p.testBit d = true) :
    ∀ k ≤ 15, ∀ a b acc, a < 2 ^ d → b < 2 ^ k → acc < 2 ^ d →
      (∃ q : (ZMod 2)[X],
        polyOfMask (gfMulAux p d k a b acc) =
          polyOfMask acc + polyOfMask a * polyOfMask b + q * polyOfMask p) ∧
      gfMulAux p d k a b acc < 2 ^ d
  | 0, _, a, b, acc, _, hb, hacc => by
    rw [pow_zero] at hb
    have hb0 : b = 0 := by omega
    subst hb0
    exact ⟨⟨0, by simp [gfMulAux, polyOfMask_zero]⟩, hacc⟩
  | k + 1, hk, a, b, acc, ha, hb, hacc => by
    rw [gfMulAux]
    have hb32 : b < 2 ^ 32 := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
    have hb_half : (b >>> 1) < 2 ^ k := by
      rw [Nat.shiftRight_eq_div_pow]
      rw [pow_succ'] at hb
      omega
    have hacc' : (if b &&& 1 = 1 then acc ^^^ a else acc) < 2 ^ d := by
      split_ifs
      · exact Nat.xor_lt_two_pow hacc ha
      · exact hacc
    rcases polyOfMask_gfMulAux hd hp_lt hp_bit k (by omega)
      (gfMulStep p d a) (b >>> 1) (if b &&& 1 = 1 then acc ^^^ a else acc)
      (gfMulStep_lt hp_lt hp_bit ha) hb_half hacc' with ⟨⟨q1, hq1⟩, hlt1⟩
    rcases polyOfMask_gfMulStep hd ha with ⟨q0, hq0⟩
    refine ⟨⟨q0 * polyOfMask (b >>> 1) + q1, ?_⟩, hlt1⟩
    rw [hq1, hq0, polyOfMask_shiftRight_one hb32]
    by_cases h1 : b &&& 1 = 1
    · simp only [h1, ↓reduceIte, polyOfMask_xor]; ring
    · simp only [h1, ↓reduceIte]; ring

lemma gfMul_lt {p d a b : ℕ} (hd : d ≤ 14) (hp_lt : p < 2 ^ (d + 1))
    (hp_bit : p.testBit d = true) (ha : a < 2 ^ d) (hb : b < 2 ^ d) :
    gfMul p d a b < 2 ^ d :=
  (polyOfMask_gfMulAux hd hp_lt hp_bit d (by omega) a b 0 ha hb (Nat.pow_pos (by decide))).2

lemma polyOfMask_gfMul {p d a b : ℕ} (hd : d ≤ 14) (hp_lt : p < 2 ^ (d + 1))
    (hp_bit : p.testBit d = true) (ha : a < 2 ^ d) (hb : b < 2 ^ d) :
    ∃ q : (ZMod 2)[X],
      polyOfMask (gfMul p d a b) = polyOfMask a * polyOfMask b + q * polyOfMask p := by
  rcases (polyOfMask_gfMulAux hd hp_lt hp_bit d (by omega) a b 0 ha hb
    (Nat.pow_pos (by decide))).1 with ⟨q, hq⟩
  rw [gfMul, hq, polyOfMask_zero, zero_add]
  exact ⟨q, rfl⟩

private lemma polyOfMask_gfPowAux {p d a : ℕ} (hd0 : 0 < d) (hd : d ≤ 14) (hp_lt : p < 2 ^ (d + 1))
    (hp_bit : p.testBit d = true) (ha : a < 2 ^ d) (fuel n : ℕ) (hn : n < 2 ^ fuel) :
    (∃ q : (ZMod 2)[X],
      polyOfMask (gfPowAux fuel p d a n) = (polyOfMask a) ^ n + q * polyOfMask p) ∧
    gfPowAux fuel p d a n < 2 ^ d := by
  induction fuel generalizing n with
  | zero =>
    rw [pow_zero] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨⟨0, by simp [gfPowAux, polyOfMask_one]⟩, Nat.one_lt_two_pow hd0.ne'⟩
  | succ fuel ih =>
    rw [gfPowAux]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte]
      exact ⟨⟨0, by simp [polyOfMask_one]⟩, Nat.one_lt_two_pow hd0.ne'⟩
    · simp only [hn0, ↓reduceIte]
      have hhalf_lt : n / 2 < 2 ^ fuel := by
        have hn' : n < 2 ^ fuel * 2 := by rw [← pow_succ]; exact hn
        omega
      rcases ih (n / 2) hhalf_lt with ⟨⟨q1, hq1⟩, hlt1⟩
      rcases polyOfMask_gfMul hd hp_lt hp_bit hlt1 hlt1 with ⟨q2, hq2⟩
      have hsq_lt := gfMul_lt hd hp_lt hp_bit hlt1 hlt1
      split_ifs with hev
      · refine ⟨⟨(polyOfMask a) ^ (n / 2) * q1 + q1 * (polyOfMask a) ^ (n / 2) +
          q1 * q1 * polyOfMask p + q2, ?_⟩, hsq_lt⟩
        rw [hq2, hq1]
        have hpow : (polyOfMask a) ^ n =
            (polyOfMask a) ^ (n / 2) * (polyOfMask a) ^ (n / 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
      · rcases polyOfMask_gfMul hd hp_lt hp_bit hsq_lt ha with ⟨q3, hq3⟩
        refine ⟨⟨((polyOfMask a) ^ (n / 2) * q1 + q1 * (polyOfMask a) ^ (n / 2) +
          q1 * q1 * polyOfMask p + q2) * polyOfMask a + q3, ?_⟩,
          gfMul_lt hd hp_lt hp_bit hsq_lt ha⟩
        rw [hq3, hq2, hq1]
        have hpow : (polyOfMask a) ^ n =
            (polyOfMask a) ^ (n / 2) * (polyOfMask a) ^ (n / 2) * polyOfMask a := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        rw [hpow]; ring

lemma polyOfMask_gfPow {p d a : ℕ} (hd0 : 0 < d) (hd : d ≤ 14) (hp_lt : p < 2 ^ (d + 1))
    (hp_bit : p.testBit d = true) (ha : a < 2 ^ d) {n : ℕ} (hn : n < 2 ^ 15) :
    (∃ q : (ZMod 2)[X], polyOfMask (gfPow p d a n) = (polyOfMask a) ^ n + q * polyOfMask p) ∧
    gfPow p d a n < 2 ^ d :=
  polyOfMask_gfPowAux hd0 hd hp_lt hp_bit ha 15 n hn

lemma polyOfMask_natDegree {p d : ℕ} (hd : d ≤ 14) (hp_lt : p < 2 ^ (d + 1))
    (hp_bit : p.testBit d = true) : (polyOfMask p).natDegree = d := by
  refine le_antisymm ((Polynomial.natDegree_le_iff_coeff_eq_zero).mpr fun n hn ↦ ?_)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  · rw [polyOfMask, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Polynomial.lcoeff_apply]
    split_ifs with hb
    · rw [Polynomial.coeff_X_pow]
      have hid : i ≠ n := by
        intro rfl
        have h1 := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hp_lt (Nat.pow_le_pow_right (by decide) hn))
        rw [hb] at h1; exact Bool.noConfusion h1
      simp [Ne.symm hid]
    · simp
  · rw [polyOfMask, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single d]
    · simp [hp_bit]
    · intro i _ hid
      rw [Polynomial.lcoeff_apply]
      split_ifs with hb
      · simp [Polynomial.coeff_X_pow, Ne.symm hid]
      · simp
    · intro hd_mem; exact absurd (Finset.mem_range.mpr (by omega)) hd_mem

lemma exists_root_polyOfMask {p d : ℕ} (hd : d ≤ 14) (hd2 : 2 ≤ d)
    (hp_lt : p < 2 ^ (d + 1)) (hp_bit : p.testBit d = true)
    (hfermat : gfPow p d 2 (2 ^ d) = 2) :
    ∃ z : GaloisField 2 d, Polynomial.aeval z (polyOfMask p) = 0 := by
  have hd0 : d ≠ 0 := by omega
  have h2_lt : 2 < 2 ^ d := (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hd2)
  have h2d_lt15 : 2 ^ d < 2 ^ 15 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hcard : Nat.card (GaloisField 2 d) = 2 ^ d := GaloisField.card 2 d hd0
  have hsplits_big :
      Splits ((X ^ (2 ^ d) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 d))) := by
    rw [← hcard]; exact FiniteField.splits_X_pow_nat_card_sub_X 2
  rcases (polyOfMask_gfPow (by omega) hd hp_lt hp_bit h2_lt h2d_lt15).1 with ⟨q, hq⟩
  rw [hfermat, polyOfMask_two] at hq
  have hdvd : polyOfMask p ∣ X ^ (2 ^ d) - X := by
    refine ⟨q, ?_⟩
    have hsub : (X ^ (2 ^ d) - X : (ZMod 2)[X]) = X ^ (2 ^ d) + X := by
      rw [sub_eq_add_neg, CharTwo.neg_eq]
    rw [hsub]
    conv_lhs => rhs; rw [hq]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, mul_comm]
  have hne0 : (X ^ (2 ^ d) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 d)) ≠ 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    exact X_pow_sub_X_ne_zero (Nat.one_lt_two_pow hd0)
  have hsplits_p :
      Splits ((polyOfMask p).map (algebraMap (ZMod 2) (GaloisField 2 d))) :=
    Polynomial.Splits.of_dvd hsplits_big hne0 (Polynomial.map_dvd _ hdvd)
  have hmonic : (polyOfMask p).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, polyOfMask_natDegree hd hp_lt hp_bit,
      polyOfMask, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single d]
    · simp [hp_bit]
    · intro i _ hid; split_ifs <;> simp [Polynomial.coeff_X_pow, Ne.symm hid]
    · intro hd_mem; exact absurd (Finset.mem_range.mpr (by omega)) hd_mem
  have hdeg_p : degree ((polyOfMask p).map (algebraMap (ZMod 2) (GaloisField 2 d))) ≠ 0 := by
    rw [hmonic.degree_map, Polynomial.degree_eq_natDegree hmonic.ne_zero,
      polyOfMask_natDegree hd hp_lt hp_bit]
    exact Nat.cast_ne_zero.mpr hd0
  obtain ⟨z, hz⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits_p hdeg_p
  refine ⟨z, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact hz

lemma evalMask_zero {E : Type*} [CommRing E] [Algebra (ZMod 2) E] (z : E) :
    evalMask z 0 = 0 := by
  simp [evalMask, polyOfMask_zero]

lemma evalMask_one {E : Type*} [CommRing E] [Algebra (ZMod 2) E] (z : E) :
    evalMask z 1 = 1 := by
  simp [evalMask, polyOfMask_one]

lemma evalMask_two {E : Type*} [CommRing E] [Algebra (ZMod 2) E] (z : E) :
    evalMask z 2 = z := by
  simp [evalMask, polyOfMask_two]

lemma evalMask_xor {E : Type*} [CommRing E] [Algebra (ZMod 2) E] (z : E) (a b : ℕ) :
    evalMask z (a ^^^ b) = evalMask z a + evalMask z b := by
  simp [evalMask, polyOfMask_xor]

lemma evalMask_zero_eq_one_of_testBit_zero {E : Type*} [CommRing E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : m.testBit 0 = true) : Polynomial.aeval (0 : E) (polyOfMask m) = 1 := by
  dsimp only [polyOfMask]
  rw [map_sum, Finset.sum_eq_single 0]
  · simp [hm]
  · intro i _ hi0; split_ifs <;> simp [zero_pow hi0]
  · simp

lemma evalMask_gfMul {E : Type*} [CommRing E] [Algebra (ZMod 2) E] {p d a b : ℕ}
    (hd : d ≤ 14) (hp_lt : p < 2 ^ (d + 1)) (hp_bit : p.testBit d = true)
    (ha : a < 2 ^ d) (hb : b < 2 ^ d) {z : E} (hz : Polynomial.aeval z (polyOfMask p) = 0) :
    evalMask z (gfMul p d a b) = evalMask z a * evalMask z b := by
  rcases polyOfMask_gfMul hd hp_lt hp_bit ha hb with ⟨q, hq⟩
  dsimp only [evalMask]
  rw [hq, map_add, map_mul, map_mul, hz, mul_zero, add_zero]

lemma evalMask_gfMulStep {E : Type*} [CommRing E] [Algebra (ZMod 2) E] {p d a : ℕ}
    (hd : d ≤ 14) (ha : a < 2 ^ d) {z : E} (hz : Polynomial.aeval z (polyOfMask p) = 0) :
    evalMask z (gfMulStep p d a) = evalMask z a * z := by
  rcases polyOfMask_gfMulStep hd ha with ⟨q, hq⟩
  dsimp only [evalMask]
  rw [hq, map_add, map_mul, map_mul, aeval_X, hz, mul_zero, add_zero, mul_comm]

lemma evalMask_gfPow {E : Type*} [CommRing E] [Algebra (ZMod 2) E] {p d a : ℕ}
    (hd0 : 0 < d) (hd : d ≤ 14) (hp_lt : p < 2 ^ (d + 1)) (hp_bit : p.testBit d = true)
    (ha : a < 2 ^ d) {z : E} (hz : Polynomial.aeval z (polyOfMask p) = 0)
    {n : ℕ} (hn : n < 2 ^ 15) :
    evalMask z (gfPow p d a n) = (evalMask z a) ^ n := by
  rcases (polyOfMask_gfPow hd0 hd hp_lt hp_bit ha hn).1 with ⟨q, hq⟩
  dsimp only [evalMask]
  rw [hq, map_add, map_pow, map_mul, hz, mul_zero, add_zero]

lemma mask_eq_of_evalMask_eq {d : ℕ} {z : GaloisField 2 d}
    (hinj : Function.Injective (fun m : Fin (2 ^ d) ↦ evalMask z m.val))
    {a b : ℕ} (ha : a < 2 ^ d) (hb : b < 2 ^ d) (hab : evalMask z a = evalMask z b) :
    a = b :=
  congrArg Fin.val (@hinj ⟨a, ha⟩ ⟨b, hb⟩ hab)

lemma evalMask_ne_zero_of_bezout {E : Type*} [CommRing E] [Algebra (ZMod 2) E] [Nontrivial E]
    {p m u v : ℕ} (hp_lt : p < 2 ^ 15) (hm_lt : m < 2 ^ 15)
    (hu : u < 2 ^ 16) (hv : v < 2 ^ 16)
    (hbez : polyMulNat u p ^^^ polyMulNat v m = 1)
    {z : E} (hz : Polynomial.aeval z (polyOfMask p) = 0) :
    evalMask z m ≠ 0 := by
  intro hm0
  have h1 := congrArg (evalMask z) hbez
  rw [evalMask_xor, evalMask_one] at h1
  have hu_ev : evalMask z (polyMulNat u p) = 0 := by
    dsimp only [evalMask]
    rw [polyOfMask_polyMulNat hu hp_lt, map_mul, hz, mul_zero]
  have hv_ev : evalMask z (polyMulNat v m) = 0 := by
    dsimp only [evalMask]
    rw [polyOfMask_polyMulNat hv hm_lt, map_mul,
      show Polynomial.aeval z (polyOfMask m) = 0 from hm0, mul_zero]
  rw [hu_ev, hv_ev, add_zero] at h1
  exact zero_ne_one h1

/-- Fast primitivity, bijectivity, and discrete-log surjectivity criterion in `GaloisField 2 10`:
since `1023 = 3 * 11 * 31`, checking `2 ^ 1023 = 1` and Bézout coprimality of `2 ^ (1023 / q) + 1`
with `p` for `q ∈ {3, 11, 31}` establishes `IsPrimitiveRoot z 1023`, bijectivity of `evalMask z`,
and representability of every nonzero mask `m < 1024` as `gfPow p 10 2 k.val`. -/
lemma prim_and_bijective_ten {p u1 v1 u2 v2 u3 v3 : ℕ}
    (hp_lt : p < 2 ^ (10 + 1)) (hp_bit : p.testBit 10 = true)
    (hord_top : gfPow p 10 2 1023 = 1)
    (hu1 : u1 < 2 ^ 16) (hv1 : v1 < 2 ^ 16)
    (hbez1 : polyMulNat u1 p ^^^ polyMulNat v1 (gfPow p 10 2 341 ^^^ 1) = 1)
    (hu2 : u2 < 2 ^ 16) (hv2 : v2 < 2 ^ 16)
    (hbez2 : polyMulNat u2 p ^^^ polyMulNat v2 (gfPow p 10 2 93 ^^^ 1) = 1)
    (hu3 : u3 < 2 ^ 16) (hv3 : v3 < 2 ^ 16)
    (hbez3 : polyMulNat u3 p ^^^ polyMulNat v3 (gfPow p 10 2 33 ^^^ 1) = 1)
    {z : GaloisField 2 10} (hz : Polynomial.aeval z (polyOfMask p) = 0) :
    IsPrimitiveRoot z 1023 ∧
    Function.Bijective (fun m : Fin 1024 ↦ evalMask z m.val) ∧
    (∀ m : Fin 1024, m.val ≠ 0 → ∃ k : Fin 1023, gfPow p 10 2 k.val = m.val) := by
  have hd0 : (0 : ℕ) < 10 := by omega
  have hd10 : (10 : ℕ) ≤ 14 := by omega
  have h2_10 : (2 : ℕ) < 2 ^ 10 := by omega
  have hp15 : p < 2 ^ 15 := lt_trans hp_lt (by decide)
  have hz_top : z ^ 1023 = 1 := by
    have h1 := evalMask_gfPow hd0 hd10 hp_lt hp_bit h2_10 hz (n := 1023) (by omega)
    rw [evalMask_two, hord_top, evalMask_one] at h1; exact h1.symm
  have hz0 : z ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega)] at hz_top; exact zero_ne_one hz_top
  have hpow_ne : ∀ e : ℕ, e < 2 ^ 15 → ∀ u v : ℕ, u < 2 ^ 16 → v < 2 ^ 16 →
      polyMulNat u p ^^^ polyMulNat v (gfPow p 10 2 e ^^^ 1) = 1 → z ^ e ≠ 1 := by
    intro e he u v hu hv hbez hze
    have hlt_e := (polyOfMask_gfPow hd0 hd10 hp_lt hp_bit h2_10 he).2
    have hlt_xor : (gfPow p 10 2 e ^^^ 1) < 2 ^ 15 :=
      lt_trans (Nat.xor_lt_two_pow hlt_e (by omega)) (by decide)
    have hne0 := evalMask_ne_zero_of_bezout hp15 hlt_xor hu hv hbez hz
    apply hne0
    rw [evalMask_xor, evalMask_one, evalMask_gfPow hd0 hd10 hp_lt hp_bit h2_10 hz he,
      evalMask_two, hze]
    exact CharTwo.add_self_eq_zero 1
  have hz341 : z ^ 341 ≠ 1 := hpow_ne 341 (by omega) u1 v1 hu1 hv1 hbez1
  have hz93 : z ^ 93 ≠ 1 := hpow_ne 93 (by omega) u2 v2 hu2 hv2 hbez2
  have hz33 : z ^ 33 ≠ 1 := hpow_ne 33 (by omega) u3 v3 hu3 hv3 hbez3
  have hprim : IsPrimitiveRoot z 1023 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hz_top, fun l hl ↦ ?_⟩
    have hdvd : orderOf z ∣ 1023 := orderOf_dvd_of_pow_eq_one hz_top
    have hdvd_l : orderOf z ∣ l := orderOf_dvd_of_pow_eq_one hl
    suffices hord : orderOf z = 1023 by rwa [hord] at hdvd_l
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hp
      · simp at hq
      · exact hp
    suffices hq1 : q = 1 by subst hq1; omega
    by_contra hq_ne1
    have hq_gt1 : 1 < q := by omega
    have hq_dvd : q ∣ 1023 := ⟨orderOf z, by linarith⟩
    have hprime : ∀ p' : ℕ, Nat.Prime p' → p' ∣ q → False := by
      intro p' hp' hpq
      have hp1023 : p' ∣ 3 * (11 * 31) := dvd_trans hpq hq_dvd
      have hcases : p' = 3 ∨ p' = 11 ∨ p' = 31 := by
        rcases hp'.dvd_mul.mp hp1023 with h3 | h11_31
        · left; exact (Nat.prime_three.eq_one_or_self_of_dvd p' h3).resolve_left hp'.ne_one
        · rcases hp'.dvd_mul.mp h11_31 with h11 | h31
          · right; left
            exact ((by decide : Nat.Prime 11).eq_one_or_self_of_dvd p' h11).resolve_left hp'.ne_one
          · right; right
            exact ((by decide : Nat.Prime 31).eq_one_or_self_of_dvd p' h31).resolve_left hp'.ne_one
      rcases hpq with ⟨r, hr⟩
      rw [hr] at hq
      rcases hcases with rfl | rfl | rfl
      · apply hz341
        have h341 : 341 = orderOf z * r := by linarith
        rw [h341, pow_mul, pow_orderOf_eq_one, one_pow]
      · apply hz93
        have h93 : 93 = orderOf z * r := by linarith
        rw [h93, pow_mul, pow_orderOf_eq_one, one_pow]
      · apply hz33
        have h33 : 33 = orderOf z * r := by linarith
        rw [h33, pow_mul, pow_orderOf_eq_one, one_pow]
    exact hprime (Nat.minFac q) (Nat.minFac_prime hq_ne1) (Nat.minFac_dvd q)
  classical
  let _ : Fintype (GaloisField 2 10) := Fintype.ofFinite (GaloisField 2 10)
  have hfc : Fintype.card (GaloisField 2 10) = 1024 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 10 (by omega)
  let S : Finset (GaloisField 2 10) := Finset.univ.image (fun k : Fin 1023 ↦ z ^ k.val)
  have hS_inj : Set.InjOn (fun k : Fin 1023 ↦ z ^ k.val) (Finset.univ : Finset (Fin 1023)) := by
    intro a _ b _ hab
    exact Fin.ext (hprim.pow_inj a.isLt b.isLt hab)
  have hS_card : S.card = 1023 := by
    rw [Finset.card_image_of_injOn hS_inj, Finset.card_univ, Fintype.card_fin]
  have hS_sub : S ⊆ Finset.univ.erase 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨pow_ne_zero k.val hz0, Finset.mem_univ _⟩
  have herase_card : (Finset.univ.erase (0 : GaloisField 2 10)).card = 1023 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hfc]
  have hS_eq : S = Finset.univ.erase 0 :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hsurj_field : ∀ x : GaloisField 2 10, x ≠ 0 → ∃ k : Fin 1023, z ^ k.val = x := by
    intro x hx0
    have hxS : x ∈ S := hS_eq.symm ▸ Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩
    rcases Finset.mem_image.mp hxS with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  have hbij : Function.Bijective (fun m : Fin 1024 ↦ evalMask z m.val) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun x ↦ ?_, by rw [Fintype.card_fin, hfc]⟩
    by_cases hx0 : x = 0
    · exact ⟨⟨0, by omega⟩, by simp [hx0, evalMask_zero]⟩
    · obtain ⟨k, hk⟩ := hsurj_field x hx0
      have hlt := (polyOfMask_gfPow hd0 hd10 hp_lt hp_bit h2_10
        (n := k.val) (lt_trans k.isLt (by omega))).2
      refine ⟨⟨gfPow p 10 2 k.val, hlt⟩, ?_⟩
      dsimp only
      rw [evalMask_gfPow hd0 hd10 hp_lt hp_bit h2_10 hz (n := k.val) (lt_trans k.isLt (by omega)),
        evalMask_two, hk]
  refine ⟨hprim, hbij, fun m hm0 ↦ ?_⟩
  have hev0 : evalMask z m.val ≠ 0 := by
    intro h0
    have hm_eq := mask_eq_of_evalMask_eq hbij.1 m.isLt (by omega) (h0.trans (evalMask_zero z).symm)
    exact hm0 hm_eq
  obtain ⟨k, hk⟩ := hsurj_field (evalMask z m.val) hev0
  refine ⟨k, ?_⟩
  have hpow := evalMask_gfPow hd0 hd10 hp_lt hp_bit h2_10 hz
    (n := k.val) (lt_trans k.isLt (by omega))
  rw [evalMask_two, hk] at hpow
  exact mask_eq_of_evalMask_eq hbij.1
    (polyOfMask_gfPow hd0 hd10 hp_lt hp_bit h2_10 (n := k.val) (lt_trans k.isLt (by omega))).2
    m.isLt hpow

/-- Given a degree-10 polynomial `P : (ZMod 2)[X]` having a primitive `1023`-rd root `z₀` in
`GaloisField 2 10`, any root `z` of `P` in any finite field `E` of cardinality `2 ^ 10` is mapped
from `z₀` by a `ZMod 2`-algebra isomorphism `GaloisField 2 10 ≃ₐ[ZMod 2] E`. -/
lemma algEquiv_of_primitive_root_ten {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (hE : Nat.card E = 2 ^ (2 * 5)) {P : (ZMod 2)[X]} (hP_deg : P.natDegree = 10)
    {z₀ : GaloisField 2 10} (hz₀ : Polynomial.aeval z₀ P = 0)
    (hprim₀ : IsPrimitiveRoot z₀ 1023) {z : E} (hz : Polynomial.aeval z P = 0) :
    ∃ e : GaloisField 2 10 ≃ₐ[ZMod 2] E, e z₀ = z := by
  have hP_ne0 : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hP_deg; omega
  have hP_monic : P.Monic := by
    rw [Monic, leadingCoeff]
    have hlc : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne0
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hlc
  have hint₀ : IsIntegral (ZMod 2) z₀ := Algebra.IsIntegral.isIntegral z₀
  have hdvd₀ : minpoly (ZMod 2) z₀ ∣ P := minpoly.dvd (ZMod 2) z₀ hz₀
  let K₀ := IntermediateField.adjoin (ZMod 2) ({z₀} : Set (GaloisField 2 10))
  have hfinK₀ : Module.finrank (ZMod 2) K₀ = (minpoly (ZMod 2) z₀).natDegree :=
    IntermediateField.adjoin.finrank hint₀
  have hcardK₀ : Nat.card K₀ = 2 ^ (minpoly (ZMod 2) z₀).natDegree := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hfinK₀]
  have hz₀_mem : z₀ ∈ K₀ := IntermediateField.mem_adjoin_simple_self (ZMod 2) z₀
  have hz₀_ne0 : (⟨z₀, hz₀_mem⟩ : K₀) ≠ 0 := fun h0 ↦ by
    have hp := hprim₀.pow_eq_one
    rw [show z₀ = 0 from congrArg Subtype.val h0, zero_pow (by omega)] at hp
    exact zero_ne_one hp
  have hz₀_pow : z₀ ^ (2 ^ (minpoly (ZMod 2) z₀).natDegree - 1) = 1 := by
    let _ : Fintype K₀ := Fintype.ofFinite K₀
    have h1 : (⟨z₀, hz₀_mem⟩ : K₀) ^ (Nat.card K₀ - 1) = 1 := by
      rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one _ hz₀_ne0
    rw [hcardK₀] at h1
    exact congrArg Subtype.val h1
  have hdvd_card : 1023 ∣ 2 ^ (minpoly (ZMod 2) z₀).natDegree - 1 :=
    hprim₀.dvd_of_pow_eq_one _ hz₀_pow
  have hdeg_pos : 0 < (minpoly (ZMod 2) z₀).natDegree := minpoly.natDegree_pos hint₀
  have hpow_ge : 1 ≤ 2 ^ (minpoly (ZMod 2) z₀).natDegree :=
    Nat.one_le_pow _ 2 (by decide)
  have hpow_ne0 : 2 ^ (minpoly (ZMod 2) z₀).natDegree - 1 ≠ 0 := by
    intro h0; have : 2 ^ (minpoly (ZMod 2) z₀).natDegree ≤ 1 := by omega
    have hlt : 2 ^ 1 ≤ 2 ^ (minpoly (ZMod 2) z₀).natDegree :=
      Nat.pow_le_pow_right (by decide) hdeg_pos
    omega
  have h1023_le : 1023 ≤ 2 ^ (minpoly (ZMod 2) z₀).natDegree - 1 :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hpow_ne0) hdvd_card
  have hdeg_le : (minpoly (ZMod 2) z₀).natDegree ≤ 10 :=
    (Polynomial.natDegree_le_of_dvd hdvd₀ hP_ne0).trans_eq hP_deg
  have hdeg_ge : 10 ≤ (minpoly (ZMod 2) z₀).natDegree := by
    by_contra hlt
    have : 2 ^ (minpoly (ZMod 2) z₀).natDegree ≤ 2 ^ 9 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdeg₀ : (minpoly (ZMod 2) z₀).natDegree = 10 := by omega
  have hmin₀ : minpoly (ZMod 2) z₀ = P := by
    rcases hdvd₀ with ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h ↦ by rw [h, mul_zero] at hq; exact hP_ne0 hq
    have hq_deg : q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hq
      rw [hP_deg, natDegree_mul (minpoly.ne_zero hint₀) hq0, hdeg₀] at this
      omega
    have hq_monic : q.Monic := by
      have hm := hP_monic
      rw [hq, Monic, leadingCoeff_mul, (minpoly.monic hint₀).leadingCoeff, one_mul] at hm
      exact hm
    rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have h1 : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_monic.leadingCoeff
    rw [h1, map_one, mul_one]
  have hP_irr : Irreducible P := hmin₀ ▸ minpoly.irreducible hint₀
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; positivity)
  have hint : IsIntegral (ZMod 2) z := Algebra.IsIntegral.isIntegral z
  have hmin : minpoly (ZMod 2) z = P :=
    (minpoly.eq_of_irreducible_of_monic hP_irr hz hP_monic).symm
  let pb₀ := IntermediateField.adjoin.powerBasis hint₀
  let pb := IntermediateField.adjoin.powerBasis hint
  have hpb₀_min : minpoly (ZMod 2) pb₀.gen = minpoly (ZMod 2) z₀ := by
    rw [← minpoly.algHom_eq K₀.val Subtype.val_injective, IntermediateField.adjoin.powerBasis_gen]
    rfl
  have hpb_min : minpoly (ZMod 2) pb.gen = minpoly (ZMod 2) z := by
    let K := IntermediateField.adjoin (ZMod 2) ({z} : Set E)
    rw [← minpoly.algHom_eq K.val Subtype.val_injective, IntermediateField.adjoin.powerBasis_gen]
    rfl
  have heq_min : minpoly (ZMod 2) pb₀.gen = minpoly (ZMod 2) pb.gen := by
    rw [hpb₀_min, hpb_min, hmin₀, hmin]
  let e_sub := pb₀.equivOfMinpoly pb heq_min
  have hsub₀ : K₀.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    change Module.finrank (ZMod 2) K₀ = Module.finrank (ZMod 2) (GaloisField 2 10)
    have hmc₀ := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 10)
    rw [Nat.card_zmod 2, GaloisField.card 2 10 (by decide)] at hmc₀
    rw [hfinK₀, hdeg₀]
    exact (Nat.pow_right_injective le_rfl hmc₀)
  have htop₀ : K₀ = ⊤ := by
    ext x
    have hx : x ∈ K₀.toSubmodule := hsub₀.symm ▸ Submodule.mem_top
    exact ⟨fun _ ↦ trivial, fun _ ↦ hx⟩
  have hsub : (IntermediateField.adjoin (ZMod 2) ({z} : Set E)).toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      change Module.finrank (ZMod 2) (IntermediateField.adjoin (ZMod 2) ({z} : Set E)) =
        Module.finrank (ZMod 2) E
      rw [IntermediateField.adjoin.finrank hint, hmin, hP_deg]
      have hE' : Nat.card E = 2 ^ 10 := hE
      have hmc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E)
      rw [Nat.card_zmod 2, hE'] at hmc
      exact (Nat.pow_right_injective le_rfl hmc)
  have htop : IntermediateField.adjoin (ZMod 2) ({z} : Set E) = ⊤ := by
    ext x
    have hx : x ∈ (IntermediateField.adjoin (ZMod 2) ({z} : Set E)).toSubmodule :=
      hsub.symm ▸ Submodule.mem_top
    exact ⟨fun _ ↦ trivial, fun _ ↦ hx⟩
  let e : GaloisField 2 10 ≃ₐ[ZMod 2] E :=
    (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq htop₀.symm)).trans
      (e_sub.trans ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv))
  refine ⟨e, ?_⟩
  change ((e_sub ⟨z₀, hz₀_mem⟩ : IntermediateField.adjoin (ZMod 2) ({z} : Set E)) : E) = z
  have h1 : pb₀.gen = ⟨z₀, hz₀_mem⟩ := IntermediateField.adjoin.powerBasis_gen hint₀
  have h2 : (pb.gen : E) = z :=
    congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen hint)
  rw [← h1, pb₀.equivOfMinpoly_gen pb heq_min, h2]

end Papers.arxiv_2101_11535
