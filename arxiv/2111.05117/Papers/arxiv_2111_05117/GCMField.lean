module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongli Li, Yonghui Wang, Yongbiao Ma, Wenyi
   Jia, Liang Bai, "AEAD Modes for ZUC Family Stream Ciphers", arXiv:2111.05117,
   https://arxiv.org/abs/2111.05117. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.MAC.GHASH
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GCM Field `GF(2^{128})`, Bit-String Operations, and GHASH

This module formalizes Section 2.1 (`main.tex`, lines 103–113) and
the `GHASH` universal-hash component (`main.tex`, lines 170–174, 229–238) of
*AEAD Modes for ZUC Family Stream Ciphers* (`arXiv:2111.05117`).

We construct the explicit GCM finite field `GF(2^{128}) = GF(2)[x] / (1 + x + x^2 + x^7 + x^{128})`
by proving irreducibility of `gcmPoly` over `ZMod 2` via Rabin's criterion under standard Lean
axioms, together with the additive bit-string encoding `gcmBitEquiv : GCMField ≃+ BitString 128`
matching Section 2.1 (`a_{127} + a_{126} x + ⋯ + a_0 x^{127}`). We also provide the bit-string
operations `msb`, `conv`, `takeBits`, and `xorList`, and connect `zucGhash` directly to
`Cslib.Crypto.ghashBits` and `Cslib.Crypto.isDeltaUniversalHash_ghashBits_gcmHashInput`.

## Main definitions

* `Papers.arxiv_2111_05117.gcmPoly`: the GCM modulus `1 + X + X^2 + X^7 + X^128` over `ZMod 2`.
* `Papers.arxiv_2111_05117.GCMField`: the finite field `AdjoinRoot gcmPoly` of order `2^128`.
* `Papers.arxiv_2111_05117.gcmBitEquiv`: the additive equivalence `GCMField ≃+ BitString 128`.
* `Papers.arxiv_2111_05117.msb`, `Papers.arxiv_2111_05117.conv`,
  `Papers.arxiv_2111_05117.takeBits`, `Papers.arxiv_2111_05117.xorList`: bit-string operators.
* `Papers.arxiv_2111_05117.zucGhash`: the 128-bit `GHASH` keyed hash function.

## Main results

* `Papers.arxiv_2111_05117.irreducible_gcmPoly`: kernel-verified irreducibility of `gcmPoly`.
* `Papers.arxiv_2111_05117.zucGhash_nil_nil`: `GHASH_H(ε, ε) = 0` for every key `H`.
* `Papers.arxiv_2111_05117.isDeltaUniversalHash_zucGhash`: `GHASH` is `(L / 2^128)`-AXU.
* `Papers.arxiv_2111_05117.zucGhash_nil_zeros_bijective`: for `0 < m ≤ 128`, `H ↦ GHASH_H(ε, 0^m)`
  is bijective on `BitString 128`.
-/

public section

namespace Papers.arxiv_2111_05117

open Cslib Cslib.Crypto Cslib.Probability Polynomial
open scoped ENNReal

/-! ### Section 2.1: The GCM Finite Field `GF(2^{128})` -/

/-- The NIST GCM reduction polynomial `p(x) = 1 + x + x^2 + x^7 + x^{128}` over `GF(2)`
(`main.tex`, Section 2.1, line 111). -/
@[expose] noncomputable def gcmPoly : Polynomial (ZMod 2) :=
  1 + X + X ^ 2 + X ^ 7 + X ^ 128

private theorem gcmPoly_eq_add :
    gcmPoly = X ^ 128 + (1 + X + X ^ 2 + X ^ 7) := by
  unfold gcmPoly; ring

private theorem natDegree_gcmPoly_low :
    (1 + X + X ^ 2 + X ^ 7 : Polynomial (ZMod 2)).natDegree < 128 := by
  have h1 : (1 : Polynomial (ZMod 2)).natDegree ≤ 7 := by simp
  have h2 : (X : Polynomial (ZMod 2)).natDegree ≤ 7 := by simp
  have h3 : (X ^ 2 : Polynomial (ZMod 2)).natDegree ≤ 7 := by simp
  have h4 : (X ^ 7 : Polynomial (ZMod 2)).natDegree ≤ 7 := by simp
  have hle : (1 + X + X ^ 2 + X ^ 7 : Polynomial (ZMod 2)).natDegree ≤ 7 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)) h4)
  omega

/-- `gcmPoly` is monic of degree `128`. -/
theorem monic_gcmPoly : gcmPoly.Monic := by
  rw [gcmPoly_eq_add]
  refine (monic_X_pow 128).add_of_left ?_
  have hdeg : (1 + X + X ^ 2 + X ^ 7 : Polynomial (ZMod 2)).degree ≤ (7 : ℕ) := by
    have h1 : (1 : Polynomial (ZMod 2)).degree ≤ (7 : ℕ) := by simp
    have h2 : (X : Polynomial (ZMod 2)).degree ≤ (7 : ℕ) := by simp
    have h3 : (X ^ 2 : Polynomial (ZMod 2)).degree ≤ (7 : ℕ) := by
      rw [degree_X_pow]; exact_mod_cast (by norm_num : 2 ≤ 7)
    have h4 : (X ^ 7 : Polynomial (ZMod 2)).degree ≤ (7 : ℕ) := by
      rw [degree_X_pow]
    exact (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans
      (max_le ((degree_add_le _ _).trans (max_le h1 h2)) h3)) h4)
  exact lt_of_le_of_lt hdeg (by rw [degree_X_pow]; exact_mod_cast (by norm_num : 7 < 128))

/-- `gcmPoly` has degree `128`. -/
theorem natDegree_gcmPoly : gcmPoly.natDegree = 128 := by
  rw [gcmPoly_eq_add, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simpa only [natDegree_X_pow] using natDegree_gcmPoly_low

/-- `gcmPoly` is nonzero. -/
theorem gcmPoly_ne_zero : gcmPoly ≠ 0 := monic_gcmPoly.ne_zero

/-! #### Fast `BitVec 128` multiplication for Rabin's irreducibility proof -/

private def mulXBV (a : BitVec 128) : BitVec 128 :=
  (a <<< 1) ^^^ (if a.getLsbD 127 then 0x87#128 else 0#128)

private def mulX4 (a : BitVec 128) : BitVec 128 := mulXBV (mulXBV (mulXBV (mulXBV a)))
private def mulX16 (a : BitVec 128) : BitVec 128 := mulX4 (mulX4 (mulX4 (mulX4 a)))
private def mulX64 (a : BitVec 128) : BitVec 128 := mulX16 (mulX16 (mulX16 (mulX16 a)))

private def gfMul4 (lo : ℕ) (a cur : BitVec 128) : BitVec 128 :=
  let c0 := if a.getLsbD lo then cur else 0#128
  let cur1 := mulXBV cur
  let c1 := if a.getLsbD (lo + 1) then cur1 else 0#128
  let cur2 := mulXBV cur1
  let c2 := if a.getLsbD (lo + 2) then cur2 else 0#128
  let cur3 := mulXBV cur2
  let c3 := if a.getLsbD (lo + 3) then cur3 else 0#128
  c0 ^^^ c1 ^^^ c2 ^^^ c3

private def gfMul16 (lo : ℕ) (a cur : BitVec 128) : BitVec 128 :=
  let c0 := gfMul4 lo a cur
  let cur1 := mulX4 cur
  let c1 := gfMul4 (lo + 4) a cur1
  let cur2 := mulX4 cur1
  let c2 := gfMul4 (lo + 8) a cur2
  let cur3 := mulX4 cur2
  let c3 := gfMul4 (lo + 12) a cur3
  c0 ^^^ c1 ^^^ c2 ^^^ c3

private def gfMul64 (lo : ℕ) (a cur : BitVec 128) : BitVec 128 :=
  let c0 := gfMul16 lo a cur
  let cur1 := mulX16 cur
  let c1 := gfMul16 (lo + 16) a cur1
  let cur2 := mulX16 cur1
  let c2 := gfMul16 (lo + 32) a cur2
  let cur3 := mulX16 cur2
  let c3 := gfMul16 (lo + 48) a cur3
  c0 ^^^ c1 ^^^ c2 ^^^ c3

private def gfMulBV (a b : BitVec 128) : BitVec 128 :=
  gfMul64 0 a b ^^^ gfMul64 64 a (mulX64 b)

private def gfSq (a : BitVec 128) : BitVec 128 := gfMulBV a a
private def gfSq2 (a : BitVec 128) : BitVec 128 := gfSq (gfSq a)
private def gfSq4 (a : BitVec 128) : BitVec 128 := gfSq2 (gfSq2 a)

private def r64BV : BitVec 128 := 0x61651fea6b5832b944e598a795a299f6#128
private def uBV : BitVec 128 := 0x9e4af928ddbc838a41a8cafd2c95b018#128

private theorem gfMulBV_u_inv : gfMulBV uBV (r64BV ^^^ 2#128) = 1#128 := by decide

private theorem bv_getLsbD_of_ge {w : ℕ} (a : BitVec w) {i : ℕ} (hi : w ≤ i) :
    a.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by norm_num) hi))

section EvalBV

private abbrev R := AdjoinRoot gcmPoly
private noncomputable abbrev α : R := AdjoinRoot.root gcmPoly

private theorem two_eq_zero_R : (2 : R) = 0 := by
  have h := congrArg (AdjoinRoot.of gcmPoly) (by decide : (1 + 1 : ZMod 2) = 0)
  rw [map_add, map_one, map_zero] at h
  calc (2 : R) = 1 + 1 := by ring
    _ = 0 := h

private theorem charTwo_add_self (x : R) : x + x = 0 := by
  calc x + x = (2 : R) * x := by ring
    _ = 0 := by rw [two_eq_zero_R, zero_mul]

private theorem charTwo_sq_add (x y : R) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + (x * y + x * y) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [charTwo_add_self, add_zero]

private theorem root_pow_128 : α ^ 128 = 1 + α + α ^ 2 + α ^ 7 := by
  have h0 : aeval α gcmPoly = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h1 : 1 + α + α ^ 2 + α ^ 7 + α ^ 128 = 0 := by
    simpa only [gcmPoly, map_add, map_one, aeval_X, map_pow] using h0
  calc α ^ 128 = α ^ 128 + 0 := by rw [add_zero]
    _ = α ^ 128 + (1 + α + α ^ 2 + α ^ 7 + α ^ 128) := by rw [h1]
    _ = (α ^ 128 + α ^ 128) + (1 + α + α ^ 2 + α ^ 7) := by ring
    _ = 1 + α + α ^ 2 + α ^ 7 := by rw [charTwo_add_self, zero_add]

private noncomputable def evalBV (a : BitVec 128) : R :=
  ∑ i : Fin 128, if a.getLsbD i.val then α ^ i.val else 0

private theorem evalBV_zero : evalBV 0#128 = 0 := by
  simp [evalBV]

private theorem evalBV_one : evalBV 1#128 = 1 := by
  rw [evalBV, Finset.sum_eq_single ⟨0, by norm_num⟩]
  · simp
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hbit : (1#128).getLsbD i.val = false := by
      rw [BitVec.getLsbD]
      change (1 : ℕ).testBit i.val = false
      have : (1 : ℕ) = 2 ^ 0 := rfl
      rw [this, Nat.testBit_two_pow]
      simp [Ne.symm hi0]
    rw [hbit]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem evalBV_two : evalBV 2#128 = α := by
  rw [evalBV, Finset.sum_eq_single ⟨1, by norm_num⟩]
  · simp
  · intro i _ hi
    have hi1 : i.val ≠ 1 := fun h => hi (Fin.ext h)
    have hbit : (2#128).getLsbD i.val = false := by
      rw [BitVec.getLsbD]
      change (2 : ℕ).testBit i.val = false
      have : (2 : ℕ) = 2 ^ 1 := rfl
      rw [this, Nat.testBit_two_pow]
      simp [Ne.symm hi1]
    rw [hbit]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem evalBV_0x87 : evalBV 0x87#128 = α ^ 128 := by
  rw [root_pow_128, evalBV]
  have hbits : ∀ i : Fin 128, (0x87#128).getLsbD i.val =
      (i.val == 0 || i.val == 1 || i.val == 2 || i.val == 7) := by
    decide
  simp_rw [hbits]
  let S : Finset (Fin 128) := {⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩,
    ⟨7, by norm_num⟩}
  have hsum : (∑ i : Fin 128, if (i.val == 0 || i.val == 1 || i.val == 2 || i.val == 7) = true
      then α ^ i.val else 0) = ∑ i ∈ S, α ^ i.val := by
    rw [← Finset.sum_filter]
    congr 1
  rw [hsum]
  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    Finset.sum_singleton, pow_zero, pow_one]
  ring

private theorem evalBV_xor (a b : BitVec 128) : evalBV (a ^^^ b) = evalBV a + evalBV b := by
  simp only [evalBV, ← Finset.sum_add_distrib, BitVec.getLsbD_xor]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases a.getLsbD i.val <;> cases b.getLsbD i.val <;> simp [charTwo_add_self]

private theorem evalBV_shiftLeft_one (a : BitVec 128) :
    evalBV (a <<< 1) + (if a.getLsbD 127 then α ^ 128 else 0) = α * evalBV a := by
  simp only [evalBV, Finset.mul_sum]
  have h1 : (∑ i : Fin 128, if (a <<< 1).getLsbD i.val then α ^ i.val else 0) =
      ∑ i : Fin 128, if i.val < 127 then
        (if a.getLsbD i.val then α ^ (1 + i.val) else 0) else 0 := by
    refine Finset.sum_bij'
      (fun i _ => if h : 1 ≤ i.val then ⟨i.val - 1, by omega⟩ else ⟨127, by norm_num⟩)
      (fun j _ => if h : j.val < 127 then ⟨1 + j.val, by omega⟩ else ⟨0, by norm_num⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun i _ => by
        by_cases h : 1 ≤ i.val
        · simp only [h, ↓reduceDIte]
          have hlt : i.val - 1 < 127 := by omega
          simp only [hlt, ↓reduceDIte]
          exact Fin.ext (by dsimp only; omega)
        · simp only [h, ↓reduceDIte, lt_self_iff_false]
          exact Fin.ext (by dsimp only; omega))
      (fun j _ => by
        by_cases h : j.val < 127
        · simp only [h, ↓reduceDIte]
          have hge : 1 ≤ 1 + j.val := by omega
          simp only [hge, ↓reduceDIte]
          exact Fin.ext (by dsimp only; omega)
        · have hnot : ¬ (1 ≤ 0) := by omega
          simp only [h, ↓reduceDIte, hnot]
          exact Fin.ext (by dsimp only; omega))
      (fun i _ => by
        by_cases h : 1 ≤ i.val
        · have hlt : i.val - 1 < 127 := by omega
          have hnot : ¬ (i.val < 1) := by omega
          simp only [h, hlt, ↓reduceDIte, ↓reduceIte, BitVec.getLsbD_shiftLeft, i.isLt,
            decide_true, decide_eq_false hnot, Bool.not_false, Bool.true_and, Nat.add_sub_of_le h]
        · have h0 : i.val = 0 := by omega
          have hnot : ¬ (1 ≤ 0) := by omega
          simp only [h0, hnot, ↓reduceDIte, BitVec.getLsbD_shiftLeft, Nat.zero_lt_one, decide_true,
            Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            lt_self_iff_false])
  rw [h1]
  have h127 : (if a.getLsbD 127 then α ^ 128 else 0) =
      ∑ i : Fin 128, if i.val = 127 then
        (if a.getLsbD i.val then α ^ (1 + i.val) else 0) else 0 := by
    rw [Finset.sum_eq_single ⟨127, by norm_num⟩]
    · simp
    · intro i _ hi
      have hne : i.val ≠ 127 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h127, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < 127
  · have hne : i.val ≠ 127 := by omega
    simp only [hi, hne, ↓reduceIte, add_zero]
    cases a.getLsbD i.val
    · simp
    · simp only [↓reduceIte, Nat.add_comm 1 i.val, pow_succ']
  · have heq : i.val = 127 := by omega
    rw [ite_eq_right_iff.mpr fun h => absurd h hi, ite_eq_left_iff.mpr fun h => absurd heq h,
      zero_add, heq]
    cases a.getLsbD 127
    · simp
    · simp only [↓reduceIte]; rw [pow_add, pow_one]

private theorem evalBV_mulXBV (a : BitVec 128) : evalBV (mulXBV a) = α * evalBV a := by
  rw [mulXBV, evalBV_xor]
  have hs := evalBV_shiftLeft_one a
  cases hbit : a.getLsbD 127
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte, add_zero] at hs ⊢
    rw [evalBV_zero, add_zero, hs]
  · simp only [hbit, ↓reduceIte] at hs ⊢
    rw [evalBV_0x87, hs]

private theorem evalBV_mulX4 (a : BitVec 128) : evalBV (mulX4 a) = α ^ 4 * evalBV a := by
  simp only [mulX4, evalBV_mulXBV]; ring

private theorem evalBV_mulX16 (a : BitVec 128) : evalBV (mulX16 a) = α ^ 16 * evalBV a := by
  simp only [mulX16, evalBV_mulX4]; ring

private theorem evalBV_mulX64 (a : BitVec 128) : evalBV (mulX64 a) = α ^ 64 * evalBV a := by
  simp only [mulX64, evalBV_mulX16]; ring

private theorem evalBV_gfMul4 (lo : ℕ) (a cur : BitVec 128) :
    evalBV (gfMul4 lo a cur) =
      (∑ j : Fin 4, if a.getLsbD (lo + j.val) then α ^ j.val else 0) * evalBV cur := by
  simp only [gfMul4, evalBV_xor, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.add_zero, pow_zero, pow_one]
  have hite (b : Bool) (v : BitVec 128) :
      evalBV (if b then v else 0#128) = if b then evalBV v else 0 := by
    cases b <;> simp [evalBV_zero]
  simp only [hite, evalBV_mulXBV]
  cases a.getLsbD lo <;> cases a.getLsbD (lo + 1) <;>
    cases a.getLsbD (lo + 2) <;> cases a.getLsbD (lo + 3) <;> simp <;> ring

private theorem sum_fin_block4 {m : ℕ} (hm : 0 < m) (f : ℕ → R) :
    (∑ j : Fin (4 * m), f j.val) =
      (∑ r : Fin m, f r.val) + (∑ r : Fin m, f (m + r.val)) +
      (∑ r : Fin m, f (2 * m + r.val)) + (∑ r : Fin m, f (3 * m + r.val)) := by
  let e : Fin 4 × Fin m ≃ Fin (4 * m) :=
    { toFun := fun ⟨q, r⟩ => ⟨m * q.val + r.val, by
        have hq : q.val ≤ 3 := Nat.lt_succ_iff.mp q.isLt
        have hr : r.val < m := r.isLt
        nlinarith⟩
      invFun := fun j =>
        (⟨j.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using j.isLt)⟩,
          ⟨j.val % m, Nat.mod_lt _ hm⟩)
      left_inv := fun ⟨q, r⟩ => by
        ext
        · dsimp only
          rw [Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun j => by
        ext
        dsimp only
        exact Nat.div_add_mod j.val m }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, mul_zero, zero_add, mul_one, mul_comm m 2, mul_comm m 3]

private theorem evalBV_gfMul16 (lo : ℕ) (a cur : BitVec 128) :
    evalBV (gfMul16 lo a cur) =
      (∑ j : Fin 16, if a.getLsbD (lo + j.val) then α ^ j.val else 0) * evalBV cur := by
  simp only [gfMul16, evalBV_xor, evalBV_gfMul4, evalBV_mulX4]
  rw [show (16 : ℕ) = 4 * 4 from rfl,
    sum_fin_block4 (m := 4) (by norm_num) (fun j => if a.getLsbD (lo + j) then α ^ j else 0)]
  have hshift (k : ℕ) :
      (∑ r : Fin 4, if a.getLsbD (lo + (k + r.val)) then α ^ (k + r.val) else 0) =
        α ^ k * ∑ r : Fin 4, if a.getLsbD (lo + k + r.val) then α ^ r.val else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.add_assoc]
    cases a.getLsbD (lo + k + r.val) <;> simp [pow_add]
  rw [hshift 4, show 2 * 4 = 8 from rfl, hshift 8, show 3 * 4 = 12 from rfl, hshift 12]
  ring

private theorem evalBV_gfMul64 (lo : ℕ) (a cur : BitVec 128) :
    evalBV (gfMul64 lo a cur) =
      (∑ j : Fin 64, if a.getLsbD (lo + j.val) then α ^ j.val else 0) * evalBV cur := by
  simp only [gfMul64, evalBV_xor, evalBV_gfMul16, evalBV_mulX16]
  rw [show (64 : ℕ) = 4 * 16 from rfl,
    sum_fin_block4 (m := 16) (by norm_num) (fun j => if a.getLsbD (lo + j) then α ^ j else 0)]
  have hshift (k : ℕ) :
      (∑ r : Fin 16, if a.getLsbD (lo + (k + r.val)) then α ^ (k + r.val) else 0) =
        α ^ k * ∑ r : Fin 16, if a.getLsbD (lo + k + r.val) then α ^ r.val else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.add_assoc]
    cases a.getLsbD (lo + k + r.val) <;> simp [pow_add]
  rw [hshift 16, show 2 * 16 = 32 from rfl, hshift 32, show 3 * 16 = 48 from rfl, hshift 48]
  ring

private theorem evalBV_gfMulBV (a b : BitVec 128) :
    evalBV (gfMulBV a b) = evalBV a * evalBV b := by
  rw [gfMulBV, evalBV_xor, evalBV_gfMul64, evalBV_gfMul64, evalBV_mulX64]
  have hsplit : evalBV a =
      (∑ j : Fin 64, if a.getLsbD j.val then α ^ j.val else 0) +
      (∑ j : Fin 64, if a.getLsbD (64 + j.val) then α ^ (64 + j.val) else 0) := by
    rw [evalBV]
    let e : Fin 64 ⊕ Fin 64 ≃ Fin 128 :=
      { toFun := Sum.elim (fun j => ⟨j.val, by omega⟩) (fun j => ⟨64 + j.val, by omega⟩)
        invFun := fun i => if h : i.val < 64 then Sum.inl ⟨i.val, h⟩
          else Sum.inr ⟨i.val - 64, by omega⟩
        left_inv := fun x => by
          cases x with
          | inl j => simp [j.isLt]
          | inr j =>
            have h : ¬ (64 + j.val < 64) := by omega
            simp only [Sum.elim_inr, h, ↓reduceDIte, Sum.inr.injEq]
            exact Fin.ext (by dsimp only; omega)
        right_inv := fun i => by
          by_cases h : i.val < 64
          · simp [h]
          · simp only [h, ↓reduceDIte, Sum.elim_inr]
            exact Fin.ext (by dsimp only; omega) }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    rfl
  rw [hsplit]
  have hhi : (∑ j : Fin 64, if a.getLsbD (64 + j.val) then α ^ (64 + j.val) else 0) =
      α ^ 64 * ∑ j : Fin 64, if a.getLsbD (64 + j.val) then α ^ j.val else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases a.getLsbD (64 + j.val) <;> simp [pow_add]
  simp only [Nat.zero_add, hhi]
  ring

private theorem evalBV_gfSq (a : BitVec 128) : evalBV (gfSq a) = (evalBV a) ^ 2 := by
  rw [gfSq, evalBV_gfMulBV, sq]

private theorem evalBV_gfSq2 (a : BitVec 128) : evalBV (gfSq2 a) = (evalBV a) ^ (2 ^ 2) := by
  rw [gfSq2, evalBV_gfSq, evalBV_gfSq, ← pow_mul]; rfl

private theorem evalBV_gfSq4 (a : BitVec 128) : evalBV (gfSq4 a) = (evalBV a) ^ (2 ^ 4) := by
  rw [gfSq4, evalBV_gfSq2, evalBV_gfSq2, ← pow_mul]; rfl

private def onesBV : BitVec 128 := 0xffffffffffffffffffffffffffffffff#128

private def gfSqDense (a : BitVec 128) : BitVec 128 :=
  gfSq (a ^^^ onesBV) ^^^ gfSq onesBV

private theorem evalBV_gfSqDense (a : BitVec 128) : evalBV (gfSqDense a) = (evalBV a) ^ 2 := by
  rw [gfSqDense, evalBV_xor, evalBV_gfSq, evalBV_gfSq, evalBV_xor, charTwo_sq_add, add_assoc,
    charTwo_add_self, add_zero]

private theorem step_sq {k : ℕ} {a b : BitVec 128}
    (ha : α ^ (2 ^ k) = evalBV a) (hab : gfSqDense a = b) :
    α ^ (2 ^ (k + 1)) = evalBV b := by
  rw [pow_succ, pow_mul, ha, ← evalBV_gfSqDense, hab]

private theorem step_sq2 {k : ℕ} {a b : BitVec 128}
    (ha : α ^ (2 ^ k) = evalBV a) (hab : gfSq2 a = b) :
    α ^ (2 ^ (k + 2)) = evalBV b := by
  rw [pow_add, pow_mul, ha, ← evalBV_gfSq2, hab]

private theorem step_sq4 {k : ℕ} {a b : BitVec 128}
    (ha : α ^ (2 ^ k) = evalBV a) (hab : gfSq4 a = b) :
    α ^ (2 ^ (k + 4)) = evalBV b := by
  rw [pow_add, pow_mul, ha, ← evalBV_gfSq4, hab]

private theorem root_pow_two_pow_64 : α ^ (2 ^ 64) = evalBV r64BV := by
  have h0 : α ^ (2 ^ 0) = evalBV 2#128 := by simp [evalBV_two]
  have h4 := step_sq4 h0 (b := 0x00000000000000000000000000010000#128) (by decide)
  have h6 := step_sq2 h4 (b := 0x00000000000000010000000000000000#128) (by decide)
  have h7 := step_sq h6 (b := 0x00000000000000000000000000000087#128) (by decide)
  have h8 := step_sq h7 (b := 0x00000000000000000000000000004015#128) (by decide)
  have h10 := step_sq2 h8 (b := 0x00000000000000000100000000010101#128) (by decide)
  have h11 := step_sq h10 (b := 0x00010000000000000000000100010001#128) (by decide)
  have h12 := step_sq h11 (b := 0x00000087000000010000000100000001#128) (by decide)
  have h13 := step_sq h12 (b := 0x000000000021caea0000000000000086#128) (by decide)
  have h14 := step_sq h13 (b := 0x000000000000000000021cae93f7cfc8#128) (by decide)
  have h16 := step_sq2 h14 (b := 0x1001001111110961118fe6196978ef70#128) (by decide)
  have h20 := step_sq4 h16 (b := 0x01afdeffd35e5fde54e1a6f865fe82b9#128) (by decide)
  have h24 := step_sq4 h20 (b := 0xc7f8a41756ad614d1a97936b620f481d#128) (by decide)
  have h28 := step_sq4 h24 (b := 0x150e344316f35f82a5b7efc52c5e9c53#128) (by decide)
  have h32 := step_sq4 h28 (b := 0x782d0a995dd3b01821777af80695052a#128) (by decide)
  have h36 := step_sq4 h32 (b := 0x20b022e1c1d1bc0809bbaa007aff17a4#128) (by decide)
  have h40 := step_sq4 h36 (b := 0x1854548bb6f4de8e1794c9c6116bca12#128) (by decide)
  have h44 := step_sq4 h40 (b := 0xd3807dd9d6a39649d9bf3b428f207eec#128) (by decide)
  have h48 := step_sq4 h44 (b := 0xe316b61772920218fe1d7816d9eb81fd#128) (by decide)
  have h52 := step_sq4 h48 (b := 0x097da6d2e8f7686d939b53119c4b7496#128) (by decide)
  have h56 := step_sq4 h52 (b := 0x740252435434bd93e213b075ac781973#128) (by decide)
  have h60 := step_sq4 h56 (b := 0x783e0e827a3c43a2e68d429870a86444#128) (by decide)
  exact step_sq4 h60 (b := r64BV) (by decide)

private theorem root_pow_two_pow_128 : α ^ (2 ^ 128) = α := by
  have h64 := root_pow_two_pow_64
  have h68 := step_sq4 h64 (b := 0xbf884491f010fcf92b42640baf97546a#128) (by decide)
  have h72 := step_sq4 h68 (b := 0xcafd0f1dee4b13f4f9104edc7cd7c419#128) (by decide)
  have h76 := step_sq4 h72 (b := 0xdeb4814466d6d45600cb1be4b63b5b3d#128) (by decide)
  have h80 := step_sq4 h76 (b := 0x79a3d532b4dca977042a87c2811ee47a#128) (by decide)
  have h84 := step_sq4 h80 (b := 0x59a044e544805b9900ed08440dda5eba#128) (by decide)
  have h88 := step_sq4 h84 (b := 0x92c0cf343ae063ad494fdfab6df42306#128) (by decide)
  have h92 := step_sq4 h88 (b := 0xefdb4540536482251843656b2ea8f397#128) (by decide)
  have h96 := step_sq4 h92 (b := 0x40e2dfc1450698cadca8758ed620dd7b#128) (by decide)
  have h100 := step_sq4 h96 (b := 0x8b621a33b1f55be1b5cf3dbe01503955#128) (by decide)
  have h104 := step_sq4 h100 (b := 0x18fb3bc896b15739aba9209e72802626#128) (by decide)
  have h108 := step_sq4 h104 (b := 0xb377c7044aeb289debaf56677af1691d#128) (by decide)
  have h112 := step_sq4 h108 (b := 0xc77a431b17442dc246bdf85b5f5764d5#128) (by decide)
  have h116 := step_sq4 h112 (b := 0xeba2e73f8e06f46e77a7af910537779d#128) (by decide)
  have h120 := step_sq4 h116 (b := 0x0821656934ab0df98a24abe27faf17b9#128) (by decide)
  have h124 := step_sq4 h120 (b := 0xc71c71c308249e75db490028e7b6cf92#128) (by decide)
  have h128 := step_sq4 h124 (b := 2#128) (by decide)
  exact h128.trans evalBV_two

private theorem root_pow_64_add_isUnit : IsUnit (α ^ (2 ^ 64) + α) := by
  refine isUnit_iff_exists_inv.mpr ⟨evalBV uBV, ?_⟩
  rw [mul_comm, root_pow_two_pow_64, ← evalBV_two, ← evalBV_xor, ← evalBV_gfMulBV,
    gfMulBV_u_inv, evalBV_one]

end EvalBV

private theorem dvd_of_pow_sub_one_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (2 ^ a - 1) ∣ (2 ^ b - 1)) : a ∣ b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hlt : b < a
    · have h1 : 2 ^ b - 1 < 2 ^ a - 1 := by
        have hpow : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) hlt
        have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
        omega
      have hpos : 0 < 2 ^ b - 1 := by
        have : 2 ≤ 2 ^ b := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
        omega
      exact absurd (Nat.le_of_dvd hpos h) (not_le.mpr h1)
    · have hle : a ≤ b := not_lt.mp hlt
      by_cases heq : b = a
      · subst heq; exact dvd_refl _
      · have hgt : 0 < b - a := by omega
        have hsub : 2 ^ b - 1 = 2 ^ (b - a) * (2 ^ a - 1) + (2 ^ (b - a) - 1) := by
          have hba : (b - a) + a = b := Nat.sub_add_cancel hle
          have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
          have h2 : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow (b - a) 2 (by norm_num)
          have hmul : 2 ^ (b - a) * (2 ^ a - 1) + 2 ^ (b - a) = 2 ^ b := by
            rw [Nat.mul_sub_left_distrib, mul_one,
              Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega)), ← pow_add, hba]
          omega
        have hdvd' : (2 ^ a - 1) ∣ (2 ^ (b - a) - 1) := by
          rw [hsub] at h
          exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp h
        have hdvd_sub : a ∣ (b - a) := ih (b - a) (by omega) hgt hdvd'
        have hba : (b - a) + a = b := Nat.sub_add_cancel hle
        rw [← hba]
        exact dvd_add hdvd_sub (dvd_refl a)

private theorem pow_sub_one_dvd_pow_sub_one {a m : ℕ} :
    (2 ^ a - 1) ∣ ((2 ^ a) ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
    have h2 : 1 ≤ (2 ^ a) ^ m := one_le_pow₀ h1
    have hmul : (2 ^ a) ^ m * (2 ^ a - 1) + (2 ^ a) ^ m = (2 ^ a) ^ (m + 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega)), pow_succ]
    have hstep : (2 ^ a) ^ (m + 1) - 1 = (2 ^ a) ^ m * (2 ^ a - 1) + ((2 ^ a) ^ m - 1) := by
      omega
    rw [hstep]
    exact dvd_add (dvd_mul_left _ _) ih

private def frob128RingHom (K : Type*) [CommRing K] [ExpChar K 2] : K →+* K where
  toFun x := x ^ (2 ^ 128)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (by positivity)
  map_add' x y := add_pow_expChar_pow x y 2 128

private theorem frob128RingHom_apply {K : Type*} [CommRing K] [ExpChar K 2] (x : K) :
    frob128RingHom K x = x ^ (2 ^ 128) := rfl

/-- The NIST GCM polynomial `1 + X + X^2 + X^7 + X^{128}` is irreducible over `GF(2)`. -/
theorem irreducible_gcmPoly : Irreducible gcmPoly := by
  have hnu : ¬ IsUnit gcmPoly := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_gcmPoly] at this
    omega
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu gcmPoly_ne_zero
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  let K := AdjoinRoot q
  let β : K := AdjoinRoot.root q
  have hq_pos : 0 < q.natDegree := by
    by_contra h
    have h0 : q.natDegree = 0 := by omega
    have hu : IsUnit q := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc => hq_irr.ne_zero (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero])))
    exact hq_irr.not_isUnit hu
  have hq_le : q.natDegree ≤ 128 := by
    rw [← natDegree_gcmPoly]
    exact Polynomial.natDegree_le_of_dvd hq_dvd gcmPoly_ne_zero
  let pb := AdjoinRoot.powerBasis hq_irr.ne_zero
  let hfinK : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.symm
  have hcard : Fintype.card K = 2 ^ q.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, AdjoinRoot.powerBasis_dim]
  have haeval_p : aeval β gcmPoly = 0 := by
    rcases hq_dvd with ⟨r, hr⟩
    rw [hr, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  let φ : AdjoinRoot gcmPoly →ₐ[ZMod 2] K :=
    AdjoinRoot.liftAlgHom gcmPoly (Algebra.ofId (ZMod 2) K) β haeval_p
  have hφ_root : φ (AdjoinRoot.root gcmPoly) = β :=
    AdjoinRoot.liftAlgHom_root gcmPoly (Algebra.ofId (ZMod 2) K) β haeval_p
  have hβ128 : β ^ (2 ^ 128) = β := by
    have h := congrArg φ root_pow_two_pow_128
    simpa only [map_pow, hφ_root] using h
  have hcharK : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hexpK : ExpChar K 2 := ExpChar.prime Nat.prime_two
  -- Every element of `K` satisfies `x ^ (2 ^ 128) = x` since Frobenius^128 fixes `ZMod 2` and `β`.
  have hall128 : ∀ x : K, x ^ (2 ^ 128) = x := by
    let frob128 : K →ₐ[ZMod 2] K :=
      { toRingHom := frob128RingHom K
        commutes' := fun c => by
          change frob128RingHom K (algebraMap (ZMod 2) K c) = algebraMap (ZMod 2) K c
          rw [frob128RingHom_apply, ← map_pow]
          exact congrArg (algebraMap (ZMod 2) K) (by
            fin_cases c
            · exact zero_pow (by positivity)
            · exact one_pow _) }
    have hfrob_apply : ∀ x : K, frob128 x = x ^ (2 ^ 128) := fun x => frob128RingHom_apply x
    have heq : frob128 = AlgHom.id (ZMod 2) K := by
      apply AlgHom.ext_of_adjoin_eq_top (AdjoinRoot.adjoinRoot_eq_top (f := q))
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      rw [hfrob_apply, hβ128, AlgHom.id_apply]
    intro x
    have := congrArg (fun f => f x) heq
    simpa only [hfrob_apply, AlgHom.id_apply] using this
  -- Hence `q.natDegree ∣ 128`.
  have hd_dvd_128 : q.natDegree ∣ 128 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hord : orderOf g = 2 ^ q.natDegree - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, hcard]
    have hg1 : g ^ (2 ^ 128 - 1) = 1 := by
      apply Units.ext
      have h1 : ((g ^ (2 ^ 128 - 1) : Kˣ) : K) * (g : K) = (1 : K) * (g : K) := by
        rw [Units.val_pow_eq_pow_val, ← pow_succ, Nat.sub_add_cancel (by norm_num), one_mul]
        exact hall128 g
      exact mul_right_cancel₀ g.ne_zero h1
    have hdvd_pow : (2 ^ q.natDegree - 1) ∣ (2 ^ 128 - 1) := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hg1
    exact dvd_of_pow_sub_one_dvd hq_pos (by norm_num) hdvd_pow
  -- Rule out `q.natDegree ∣ 64` using invertibility of `α^(2^64) + α`.
  have hdeg_eq : q.natDegree = 128 := by
    have h128 : (128 : ℕ) = 2 ^ 7 := by norm_num
    rw [h128] at hd_dvd_128
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd_128
    by_cases hk7 : k = 7
    · rw [hk_eq, hk7]; norm_num
    · have hk6 : k ≤ 6 := by omega
      have hd64 : q.natDegree ∣ 64 := by
        rw [hk_eq]
        exact pow_dvd_pow 2 hk6
      have hpow_dvd : (2 ^ q.natDegree - 1) ∣ (2 ^ 64 - 1) := by
        obtain ⟨m, hm⟩ := hd64
        rw [hm, pow_mul]
        exact pow_sub_one_dvd_pow_sub_one
      have hβ64 : β ^ (2 ^ 64) = β := by
        by_cases hβ0 : β = 0
        · simp [hβ0]
        · let u : Kˣ := Units.mk0 β hβ0
          have hu : u ^ (2 ^ q.natDegree - 1) = 1 := by
            have := pow_card_eq_one (x := u)
            rwa [Fintype.card_units, hcard] at this
          have hu64 : u ^ (2 ^ 64 - 1) = 1 := by
            rcases hpow_dvd with ⟨m, hm⟩
            rw [hm, pow_mul, hu, one_pow]
          have hu64' : β ^ (2 ^ 64 - 1) = 1 := congrArg Units.val hu64
          calc β ^ (2 ^ 64) = β ^ (2 ^ 64 - 1) * β := by
                rw [← pow_succ, Nat.sub_add_cancel (by norm_num)]
            _ = β := by rw [hu64', one_mul]
      have hzero : β ^ (2 ^ 64) + β = 0 := by
        rw [hβ64]
        have h2K : (2 : K) = 0 := by
          have h := congrArg (algebraMap (ZMod 2) K) (by decide : (1 + 1 : ZMod 2) = 0)
          rw [map_add, map_one, map_zero] at h
          calc (2 : K) = 1 + 1 := by ring
            _ = 0 := h
        calc β + β = (2 : K) * β := by ring
          _ = 0 := by rw [h2K, zero_mul]
      have hunit : IsUnit (β ^ (2 ^ 64) + β) := by
        have h := root_pow_64_add_isUnit.map φ
        simpa only [map_add, map_pow, hφ_root] using h
      rw [hzero] at hunit
      exact absurd hunit not_isUnit_zero
  -- Since `q ∣ gcmPoly` and both have degree 128 over a field, `gcmPoly` is associated to `q`.
  rcases hq_dvd with ⟨c, hc⟩
  have hc0 : c ≠ 0 := fun h => gcmPoly_ne_zero (by rw [hc, h, mul_zero])
  have hc_deg : c.natDegree = 0 := by
    have := Polynomial.natDegree_mul hq_irr.ne_zero hc0
    rw [← hc, natDegree_gcmPoly, hdeg_eq] at this
    omega
  have hc_unit : IsUnit c := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h => hc0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg, h, map_zero])))
  have hassoc : Associated q gcmPoly := ⟨hc_unit.unit, by rw [hc]; rfl⟩
  exact hassoc.irreducible hq_irr

/-- The concrete NIST GCM finite field `GF(2^{128}) = GF(2)[x] / (1 + x + x^2 + x^7 + x^{128})`. -/
@[expose] def GCMField : Type := AdjoinRoot gcmPoly

/-- `Field` instance on `GCMField`, derived from `irreducible_gcmPoly`. -/
noncomputable instance : Field GCMField :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Irreducible gcmPoly) := ⟨irreducible_gcmPoly⟩
  AdjoinRoot.instField (f := gcmPoly)

/-- Additive equivalence `ZMod 2 ≃+ Bool` (where `Bool` has the Boolean-ring XOR addition). -/
def zmodTwoAddEquivBool : ZMod 2 ≃+ Bool where
  toFun := fun x => x == 1
  invFun := fun b => if b then 1 else 0
  left_inv := fun x => by fin_cases x <;> rfl
  right_inv := fun b => by cases b <;> rfl
  map_add' := fun x y => by fin_cases x <;> fin_cases y <;> rfl

/-- The Section 2.1 additive equivalence `GCMField ≃+ BitString 128` mapping a field element
`a_0 + a_1 x + ⋯ + a_{127} x^{127}` to the 128-bit string `(a_0, a_1, …, a_{127})`
(`main.tex`, line 111: bit position `i` carries the coefficient of `x^i`). -/
noncomputable def gcmBitEquiv : GCMField ≃+ BitString 128 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let pb := AdjoinRoot.powerBasis gcmPoly_ne_zero
  let hdim : pb.dim = 128 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_gcmPoly]
  let e1 : GCMField ≃+ (Fin pb.dim → ZMod 2) :=
    { toFun := fun x => pb.basis.equivFun x
      invFun := fun f => pb.basis.equivFun.symm f
      left_inv := fun x => pb.basis.equivFun.left_inv x
      right_inv := fun f => pb.basis.equivFun.right_inv f
      map_add' := fun x y => pb.basis.equivFun.map_add' x y }
  let e2 : (Fin pb.dim → ZMod 2) ≃+ (Fin 128 → ZMod 2) :=
    { toFun := fun f i => f (finCongr hdim.symm i)
      invFun := fun g i => g (finCongr hdim i)
      left_inv := fun f => by funext i; simp
      right_inv := fun g => by funext i; simp
      map_add' := fun _ _ => rfl }
  let e3 : (Fin 128 → ZMod 2) ≃+ BitString 128 :=
    AddEquiv.piCongrRight (fun _ => zmodTwoAddEquivBool)
  (e1.trans e2).trans e3

/-! ### Bit-string operations (`MSB`, `Conv`, `takeBits`, `xorList`) -/

/-- The `τ` most significant (leftmost) bits of a `128`-bit string (`MSB_τ`, `main.tex:106`). -/
@[expose] def msb (τ : ℕ) (hτ : τ ≤ 128) (x : BitString 128) : BitString τ :=
  fun i => x ⟨i.val, by omega⟩

theorem msb_apply (τ : ℕ) (hτ : τ ≤ 128) (x : BitString 128) (i : Fin τ) :
    msb τ hτ x i = x ⟨i.val, lt_of_lt_of_le i.isLt hτ⟩ := rfl

/-- `msb` as an additive homomorphism (`MSB_τ(x ⊕ y) = MSB_τ(x) ⊕ MSB_τ(y)`). -/
def msbAddHom (τ : ℕ) (hτ : τ ≤ 128) : BitString 128 →+ BitString τ where
  toFun := msb τ hτ
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem msb_add (τ : ℕ) (hτ : τ ≤ 128) (x y : BitString 128) :
    msb τ hτ (x + y) = msb τ hτ x + msb τ hτ y := rfl

@[simp] theorem msb_zero (τ : ℕ) (hτ : τ ≤ 128) : msb τ hτ 0 = 0 := rfl

/-- Fiber cardinality of `msb τ hτ`: for every `t : BitString τ`, exactly `2 ^ (128 - τ)`
`128`-bit strings satisfy `msb τ hτ y = t`. -/
theorem card_fiber_msb (τ : ℕ) (hτ : τ ≤ 128) (t : BitString τ) :
    (Finset.univ.filter fun y : BitString 128 => msb τ hτ y = t).card = 2 ^ (128 - τ) := by
  let e : {y : BitString 128 // msb τ hτ y = t} ≃ BitString (128 - τ) :=
    { toFun := fun y j => y.1 ⟨τ + j.val, by omega⟩
      invFun := fun tail =>
        ⟨fun i => if h : i.val < τ then t ⟨i.val, h⟩ else tail ⟨i.val - τ, by omega⟩, by
          funext i
          simp [msb, i.isLt]⟩
      left_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        funext i
        by_cases h : i.val < τ
        · simp only [h, ↓reduceDIte]
          have := congrFun hy ⟨i.val, h⟩
          simpa [msb] using this.symm
        · simp only [h, ↓reduceDIte]
          congr 1
          exact Fin.ext (show τ + (i.val - τ) = i.val by omega)
      right_inv := fun tail => by
        funext j
        have h : ¬ (τ + j.val < τ) := by omega
        simp only [h, ↓reduceDIte]
        congr 1
        exact Fin.ext (show τ + j.val - τ = j.val by omega) }
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr e).trans BitString.card

/-- The `Conv(Y)` zero-padding function of `main.tex:418-424`: pads an `m`-bit string on the right
with `v - m` zero bits (`0^{v - m}`) to form a `v`-bit string. -/
@[expose] def conv {m v : ℕ} (x : BitString m) : BitString v :=
  BitString.zeroExtend x

@[simp] theorem conv_self {v : ℕ} (x : BitString v) : conv (v := v) x = x :=
  BitString.zeroExtend_self x

@[simp] theorem conv_zero {m v : ℕ} : conv (m := m) (v := v) 0 = 0 := by
  funext i
  simp [conv, BitString.zeroExtend]

@[simp] theorem conv_add {m v : ℕ} (x y : BitString m) :
    conv (v := v) (x + y) = conv x + conv y := by
  funext i
  by_cases h : i.val < m
  · simp [conv, BitString.zeroExtend, h]
  · change (if h' : i.val < m then (x + y) ⟨i.val, h'⟩ else false) =
      xor (if h' : i.val < m then x ⟨i.val, h'⟩ else false)
          (if h' : i.val < m then y ⟨i.val, h'⟩ else false)
    simp [h]

theorem conv_injective {m v : ℕ} (hm : m ≤ v) : Function.Injective (conv (m := m) (v := v)) := by
  intro x y hxy
  funext i
  have h := congrFun hxy ⟨i.val, by omega⟩
  simpa [conv, BitString.zeroExtend, i.isLt] using h

theorem conv_eq_iff {m v : ℕ} (hm : m ≤ v) (x y : BitString m) :
    conv (v := v) x = conv y ↔ x = y :=
  (conv_injective hm).eq_iff

theorem conv_apply_of_lt {m v : ℕ} (x : BitString m) {i : Fin v} (hi : i.val < m) :
    conv x i = x ⟨i.val, hi⟩ := by
  simp [conv, BitString.zeroExtend, hi]

theorem conv_apply_of_ge {m v : ℕ} (x : BitString m) {i : Fin v} (hi : m ≤ i.val) :
    conv x i = false := by
  have h : ¬ i.val < m := by omega
  simp [conv, BitString.zeroExtend, h]

/-- Take the first `l` bits of an `M`-bit keystream as a `List Bool` of length `l` (when `l ≤ M`).
Models `ZUC_l(IV, K)` truncated from a length-`M` keystream. -/
@[expose] def takeBitsList {M : ℕ} (l : ℕ) (z : BitString M) : List Bool :=
  List.ofFn (fun i : Fin l => if h : i.val < M then z ⟨i.val, h⟩ else false)

@[simp] theorem length_takeBitsList {M : ℕ} (l : ℕ) (z : BitString M) :
    (takeBitsList l z).length = l := by
  simp [takeBitsList]

/-- Take the first `l` bits of an `M`-bit keystream as a `BitString l`. -/
@[expose] def takeBits {M : ℕ} (l : ℕ) (z : BitString M) : BitString l :=
  fun i => if h : i.val < M then z ⟨i.val, h⟩ else false

theorem takeBits_apply_of_lt {M l : ℕ} (z : BitString M) {i : Fin l} (hi : i.val < M) :
    takeBits l z i = z ⟨i.val, hi⟩ := by
  simp [takeBits, hi]

theorem takeBits_apply_of_ge {M l : ℕ} (z : BitString M) {i : Fin l} (hi : M ≤ i.val) :
    takeBits l z i = false := by
  have h : ¬ i.val < M := by omega
  simp [takeBits, h]

theorem takeBits_takeBits {M m l : ℕ} (h : l ≤ m) (z : BitString M) :
    takeBits l (takeBits m z) = takeBits l z := by
  funext i
  have him : i.val < m := lt_of_lt_of_le i.isLt h
  simp [takeBits, him]

theorem takeBits_cast_index {M l₁ l₂ : ℕ} (z : BitString M) (i : Fin l₁) (j : Fin l₂)
    (hij : i.val = j.val) : takeBits l₁ z i = takeBits l₂ z j := by
  by_cases hi : i.val < M
  · have hj : j.val < M := hij ▸ hi
    simp only [takeBits, hi, hj, ↓reduceDIte]
    congr 1
    exact Fin.ext hij
  · have hj : ¬ j.val < M := hij ▸ hi
    simp only [takeBits, hi, hj, ↓reduceDIte]

/-- Split the first `128 + l` bits of a keystream `z` into `(Z[0], Z[1])` with `|Z[0]| = 128`
and `|Z[1]| = l` (`main.tex:223`). -/
@[expose] def splitKeystream {M : ℕ} (l : ℕ) (z : BitString M) : BitString 128 × List Bool :=
  (takeBits 128 z,
    List.ofFn (fun i : Fin l => if h : 128 + i.val < M then z ⟨128 + i.val, h⟩ else false))

@[simp] theorem length_splitKeystream_snd {M : ℕ} (l : ℕ) (z : BitString M) :
    (splitKeystream l z).2.length = l := by
  simp [splitKeystream]

/-- Bitwise XOR of two equal-length bit strings (`X ⊕ Y`, `main.tex:113`). -/
@[expose] def xorList (x y : List Bool) : List Bool :=
  List.zipWith xor x y

@[simp] theorem length_xorList (x y : List Bool) :
    (xorList x y).length = min x.length y.length := by
  simp [xorList]

@[simp] theorem xorList_nil_left (y : List Bool) : xorList [] y = [] := rfl

@[simp] theorem xorList_nil_right (x : List Bool) : xorList x [] = [] := by
  cases x <;> rfl

theorem xorList_comm (x y : List Bool) : xorList x y = xorList y x := by
  induction x generalizing y with
  | nil => simp
  | cons a xs ih =>
    cases y with
    | nil => simp
    | cons b ys =>
      simp only [xorList, List.zipWith_cons_cons, Bool.xor_comm]
      exact congrArg (_ :: ·) (ih ys)

theorem xorList_cancel_right {x y : List Bool} (h : x.length = y.length) :
    xorList (xorList x y) y = x := by
  induction x generalizing y with
  | nil => simp
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [xorList, List.zipWith_cons_cons, Bool.xor_assoc, bne_self_eq_false,
        Bool.xor_false]
      exact congrArg (a :: ·) (ih h)

theorem xorList_replicate_false_left {y : List Bool} :
    xorList (List.replicate y.length false) y = y := by
  induction y with
  | nil => rfl
  | cons b ys ih =>
    simp only [List.length_cons, List.replicate_succ, xorList, List.zipWith_cons_cons,
      Bool.false_xor]
    exact congrArg (b :: ·) ih

theorem xorList_ofFn {n : ℕ} (a b : BitString n) :
    xorList (List.ofFn a) (List.ofFn b) = List.ofFn (a + b) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp only [xorList, List.getElem_zipWith, List.getElem_ofFn]
  rfl

/-! ### `GHASH` and its AXU / fixed-point / uniformity properties -/

/-- The 128-bit `GHASH_H(A, C)` keyed hash function of `main.tex:229-238`, reusing
`Cslib.Crypto.ghashBits` and `Cslib.Crypto.gcmHashInput` over any field `F` equipped with an
additive bit encoding `e : F ≃+ BitString 128` (in particular `GCMField` with `gcmBitEquiv`). -/
@[expose] def zucGhash {F : Type*} [Field F] (e : F ≃+ BitString 128)
    (H : BitString 128) (A C : List Bool) : BitString 128 :=
  ghashBits e H (gcmHashInput A C)

/-- Key-independent fixed point of `GHASH`: `GHASH_H(ε, ε) = 0^{128}` for every key `H`.
This identity underpins the single-key `ZUC-MUR` refutations. -/
@[simp] theorem zucGhash_nil_nil {F : Type*} [Field F] (e : F ≃+ BitString 128)
    (H : BitString 128) : zucGhash e H [] [] = 0 := by
  have hlen0 : gcmLengthBlock 0 0 = 0 := by
    funext j
    simp [gcmLengthBlock]
    rfl
  have hinput : gcmHashInput [] [] = [0] := by
    simp [gcmHashInput, gcmBlocks, BitString.padBlocks, hlen0]
  rw [zucGhash, hinput, ghashBits_def, List.map_singleton, map_zero, ghash_cons_zero, ghash_nil,
    map_zero]

/-- `GHASH` is `(L / 2^{128})`-AXU (`IsDeltaUniversalHash`) on any injective family of `(A, C)`
inputs with `|A| < 2^{64}`, `|C| < 2^{64}`, and `(gcmHashInput A C).length ≤ L`
(`main.tex:174, 349-356, 541`). Direct reuse of
`Cslib.Crypto.isDeltaUniversalHash_ghashBits_gcmHashInput`. -/
theorem isDeltaUniversalHash_zucGhash {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {X : Type*} {L : ℕ} (d c : X → List Bool)
    (hinj : ∀ x x', d x = d x' → c x = c x' → x = x')
    (hd : ∀ x, (d x).length < 2 ^ 64) (hc : ∀ x, (c x).length < 2 ^ 64)
    (hlen : ∀ x, (gcmHashInput (d x) (c x)).length ≤ L) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 128))
      (fun H x => zucGhash e H (d x) (c x)) (L / 2 ^ 128) :=
  isDeltaUniversalHash_ghashBits_gcmHashInput e d c hinj hd hc hlen

private theorem bitString_sub_eq_add {n : ℕ} (x y : BitString n) : x - y = x + y := by
  funext i
  change xor (x i) (y i) = xor (x i) (y i)
  rfl

/-- Truncated `GHASH` (`MSB_τ ∘ GHASH`) is `(L / 2^τ)`-AXU (`main.tex:349-356`): for any distinct
`(A₁, C₁) ≠ (A₂, C₂)` with lengths `< 2^64` and block count `≤ L`, and any `t : BitString τ`,
`Pr_H[MSB_τ(GHASH_H(A₁, C₁) ⊕ GHASH_H(A₂, C₂)) = t] ≤ L / 2^τ`. -/
theorem prob_msb_zucGhash_xor_le {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {τ L : ℕ} (hτ : τ ≤ 128)
    {A₁ C₁ A₂ C₂ : List Bool} (hne : (A₁, C₁) ≠ (A₂, C₂))
    (hA₁ : A₁.length < 2 ^ 64) (hC₁ : C₁.length < 2 ^ 64)
    (hA₂ : A₂.length < 2 ^ 64) (hC₂ : C₂.length < 2 ^ 64)
    (hL₁ : (gcmHashInput A₁ C₁).length ≤ L) (hL₂ : (gcmHashInput A₂ C₂).length ≤ L)
    (t : BitString τ) :
    (PMF.uniformOfFintype (BitString 128)).toOuterMeasure
      {H | msb τ hτ (zucGhash e H A₁ C₁ + zucGhash e H A₂ C₂) = t} ≤ L / 2 ^ τ := by
  let d : Bool → List Bool := fun b => if b then A₁ else A₂
  let c : Bool → List Bool := fun b => if b then C₁ else C₂
  have hduf : IsDeltaUniversalHash (PMF.uniformOfFintype (BitString 128))
      (fun H b => zucGhash e H (d b) (c b)) (L / 2 ^ 128) :=
    isDeltaUniversalHash_zucGhash e d c
      (fun b₁ b₂ hd' hc' => by
        cases b₁ <;> cases b₂
        · rfl
        · simp only [d, c, Bool.false_eq_true, ↓reduceIte] at hd' hc'
          exact absurd (Prod.ext hd'.symm hc'.symm) hne
        · simp only [d, c, Bool.false_eq_true, ↓reduceIte] at hd' hc'
          exact absurd (Prod.ext hd' hc') hne
        · rfl)
      (fun b => by cases b <;> simpa [d])
      (fun b => by cases b <;> simpa [c])
      (fun b => by cases b <;> simpa [d, c])
  let fiber : Finset (BitString 128) := Finset.univ.filter fun y => msb τ hτ y = t
  have hset : {H : BitString 128 | msb τ hτ (zucGhash e H A₁ C₁ + zucGhash e H A₂ C₂) = t} =
      ⋃ y ∈ (fiber : Set (BitString 128)),
        {H | zucGhash e H (d true) (c true) - zucGhash e H (d false) (c false) = y} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, fiber, Finset.mem_filter,
      Finset.mem_univ, true_and, d, c, ↓reduceIte, Bool.false_eq_true, bitString_sub_eq_add]
    exact ⟨fun h => ⟨zucGhash e H A₁ C₁ + zucGhash e H A₂ C₂, h, rfl⟩,
      fun ⟨_, hy, heq⟩ => heq ▸ hy⟩
  rw [hset]
  calc (PMF.uniformOfFintype (BitString 128)).toOuterMeasure
        (⋃ y ∈ (fiber : Set (BitString 128)),
          {H | zucGhash e H (d true) (c true) - zucGhash e H (d false) (c false) = y})
      ≤ ∑ y ∈ fiber, (PMF.uniformOfFintype (BitString 128)).toOuterMeasure
          {H | zucGhash e H (d true) (c true) - zucGhash e H (d false) (c false) = y} :=
        MeasureTheory.measure_biUnion_finset_le fiber _
    _ ≤ ∑ _y ∈ fiber, ((L : ℝ≥0∞) / 2 ^ 128) :=
        Finset.sum_le_sum fun y _ => hduf true false (by decide) y
    _ = (fiber.card : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ 128) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 ^ (128 - τ) : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ 128) := by
        rw [card_fiber_msb τ hτ t, Nat.cast_pow, Nat.cast_ofNat]
    _ = (L : ℝ≥0∞) / 2 ^ τ := by
        have hpow : (2 : ℝ≥0∞) ^ 128 = 2 ^ (128 - τ) * 2 ^ τ := by
          rw [← pow_add, Nat.sub_add_cancel hτ]
        have hne1 : (2 : ℝ≥0∞) ^ (128 - τ) ≠ 0 := by positivity
        have hne2 : (2 : ℝ≥0∞) ^ (128 - τ) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
        rw [hpow, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hne1) (Or.inl hne2)]
        calc (2 : ℝ≥0∞) ^ (128 - τ) * ((2 ^ (128 - τ))⁻¹ * (2 ^ τ)⁻¹ * ↑L)
            = ((2 : ℝ≥0∞) ^ (128 - τ) * (2 ^ (128 - τ))⁻¹) * ((2 ^ τ)⁻¹ * ↑L) := by ring
          _ = 1 * ((2 ^ τ)⁻¹ * ↑L) := by rw [ENNReal.mul_inv_cancel hne1 hne2]
          _ = (L : ℝ≥0∞) / 2 ^ τ := by rw [one_mul, ENNReal.div_eq_inv_mul]

/-- For `0 < m ≤ 128`, `H ↦ GHASH_H(ε, 0^m)` is a bijection on `BitString 128` (in fact
multiplication by the nonzero length block `gcmLengthBlock 0 m` in `F`). -/
theorem zucGhash_nil_zeros_bijective {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {m : ℕ} (hm0 : 0 < m) (hm128 : m ≤ 128) :
    Function.Bijective (fun H => zucGhash e H [] (List.replicate m false)) := by
  have hblocks : gcmBlocks (List.replicate m false) = [0] := by
    have hlen : (gcmBlocks (List.replicate m false)).length = 1 := by
      rw [length_gcmBlocks, List.length_replicate]; omega
    have hlen' : (BitString.padBlocks 128 (((List.replicate m false).length + 127) / 128 * 128)
        (List.replicate m false)).length = 1 := hlen
    unfold gcmBlocks
    refine List.ext_getElem (by simpa using hlen') fun i hi₁ hi₂ => ?_
    have hi0 : i = 0 := by simp at hi₂; omega
    subst hi0
    funext j
    rw [BitString.padBlocks_getElem_apply (hi := by simp; omega)]
    simp only [List.getElem_singleton, Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    split_ifs <;> rfl
  have hnil : gcmBlocks [] = [] := by
    have h := length_gcmBlocks []
    rw [List.length_nil] at h
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hinput : gcmHashInput [] (List.replicate m false) = [0, gcmLengthBlock 0 m] := by
    rw [gcmHashInput, hnil, hblocks]
    simp
  have hlb_ne : gcmLengthBlock 0 m ≠ 0 := by
    intro h0
    have h0' : gcmLengthBlock 0 0 = 0 := by
      funext j; simp [gcmLengthBlock]; rfl
    have hm64 : m < 2 ^ 64 := by omega
    have := (gcmLengthBlock_inj (by norm_num) hm64 (by norm_num) (by norm_num)
      (h0.trans h0'.symm)).2
    omega
  have hc_ne : e.symm (gcmLengthBlock 0 m) ≠ 0 := fun h =>
    hlb_ne (by simpa using congrArg e h)
  have hfn : (fun H => zucGhash e H [] (List.replicate m false)) =
      fun H => e (e.symm (gcmLengthBlock 0 m) * e.symm H) := by
    funext H
    rw [zucGhash, hinput, ghashBits_def, List.map_cons, List.map_singleton, map_zero,
      ghash_cons_zero, ghash_cons, ghash_nil, List.length_nil, Nat.zero_add, pow_one, add_zero]
  rw [hfn]
  exact e.bijective.comp ((Equiv.mulLeft₀ _ hc_ne).bijective.comp e.symm.bijective)

/-- Pushing a uniform `128`-bit key `H` through `H ↦ GHASH_H(ε, 0^m)` (`0 < m ≤ 128`) yields
the exact uniform distribution on `BitString 128`. -/
theorem map_uniform_zucGhash_nil_zeros {F : Type*} [Field F] (e : F ≃+ BitString 128)
    {m : ℕ} (hm0 : 0 < m) (hm128 : m ≤ 128) :
    (PMF.uniformOfFintype (BitString 128)).map
        (fun H => zucGhash e H [] (List.replicate m false)) =
      PMF.uniformOfFintype (BitString 128) := by
  let eqv := Equiv.ofBijective _ (zucGhash_nil_zeros_bijective e hm0 hm128)
  exact PMF.uniformOfFintype_map_equiv eqv

end Papers.arxiv_2111_05117
