module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.CountMin.LinearHash
public import CslibFrontier.Probability.PairwiseIndependentHash.Affine
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Probability.PairwiseIndependentHash
import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Turnstile `ℓ₀`-Samplers and Count-Min Sparse Recovery (Section 6 Primitives)

This module constructs the exact linear turnstile sketching primitives used in Section 6 of
McGregor, Tench, and Vu (arXiv:2102.08476), completely from standard Lean axioms and
`CslibFrontier` hash families:

* `finToBits` / `finToBitString`: injective binary encodings of `Fin N` into `Fin B → ZMod 2` and
  `Cslib.BitString B` for `N ≤ 2 ^ B`.
* `prefixAffineHash`: prefix projections of a single `ZMod 2` affine hash seed yielding pairwise
  independent hash families of all dyadic sizes `2 ^ (j + 1)` (`j < B + 2`).
* `SlotState` / `slotTest`: linear 1-sparse turnstile recovery cell `(A, B_sum, C)` with exact
  singleton completeness (`slotTest_singleton`) and polynomial-fingerprint soundness
  (`slotTest_false_positive_card_le` via `Polynomial.card_roots'`).
* `l0SamplerEval` / `l0SamplerRecover`: turnstile `ℓ₀`-sampler with failure probability at most
  `(13 / 16) ^ R_rep + R_rep * (B + 2) * N / q` (using Valiant–Vazirani isolation
  `IsPairwiseIndependentHash.three_sixteenths_le_dens_filter_card_filter_eq_one`).
* `cmSparseEval` / `cmSparseRecover`: `L`-sparse turnstile recovery sketch built directly on
  `Cslib.DataStructure.CountMin.indexedHash` (`isTwoUniversal_indexedHash`) with failure
  probability at most `L * (1 / 4) ^ D + D * 2 ^ w * N / q`.
-/

namespace Papers.arxiv_2102_08476

open Finset
open Cslib.Probability
open Cslib.DataStructure.CountMin

public section

/-! ### Binary Encodings & Prefix Affine Hash Families -/

section BinaryAndHash

/-- Binary encoding of `x : Fin N` as a length-`B` vector over `ZMod 2`. -/
def finToBits {N : ℕ} (B : ℕ) (x : Fin N) : Fin B → ZMod 2 :=
  fun b => if x.val.testBit b.val then 1 else 0

/-- Binary encoding of `x : Fin N` as a `Cslib.BitString B`. -/
def finToBitString {N : ℕ} (B : ℕ) (x : Fin N) : Cslib.BitString B :=
  fun b : Fin B => x.val.testBit b.val

theorem finToBits_injective {N : ℕ} (B : ℕ) (hNB : N ≤ 2 ^ B) :
    Function.Injective (finToBits (N := N) B) := by
  intro x y hxy
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < B
  · have hb_eq := congrFun hxy ⟨b, hb⟩
    simp only [finToBits] at hb_eq
    cases hx : x.val.testBit b <;> cases hy : y.val.testBit b <;> simp_all
  · have hxb : x.val < 2 ^ b :=
      (x.isLt.trans_le hNB).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hyb : y.val < 2 ^ b :=
      (y.isLt.trans_le hNB).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    rw [Nat.testBit_eq_false_of_lt hxb, Nat.testBit_eq_false_of_lt hyb]

theorem finToBitString_injective {N : ℕ} (B : ℕ) (hNB : N ≤ 2 ^ B) :
    Function.Injective (finToBitString (N := N) B) := by
  intro x y hxy
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < B
  · exact congrFun hxy ⟨b, hb⟩
  · have hxb : x.val < 2 ^ b :=
      (x.isLt.trans_le hNB).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hyb : y.val < 2 ^ b :=
      (y.isLt.trans_le hNB).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    rw [Nat.testBit_eq_false_of_lt hxb, Nat.testBit_eq_false_of_lt hyb]

/-- Shared affine hash seed over `ZMod 2` supporting all dyadic levels `0..B + 1`. -/
abbrev PrefixSeed (B : ℕ) : Type :=
  Matrix (Fin (B + 2)) (Fin B) (ZMod 2) × (Fin (B + 2) → ZMod 2)

/-- Prefix index subtype `{i : Fin (B + 2) // i.val < j.val + 1}` of cardinality `j.val + 1`. -/
abbrev PrefixIdx (B : ℕ) (j : Fin (B + 2)) : Type :=
  {i : Fin (B + 2) // i.val < j.val + 1}

theorem card_prefixIdx (B : ℕ) (j : Fin (B + 2)) :
    Fintype.card (PrefixIdx B j) = j.val + 1 := by
  have e : PrefixIdx B j ≃ Fin (j.val + 1) :=
    { toFun := fun i => ⟨i.1.val, i.2⟩
      invFun := fun k => ⟨⟨k.val, by omega⟩, k.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Restriction of the shared affine hash to the first `j.val + 1` output bits. -/
def prefixAffineHash (B : ℕ) (j : Fin (B + 2)) (seed : PrefixSeed B) (v : Fin B → ZMod 2) :
    PrefixIdx B j → ZMod 2 :=
  fun r => affineHash seed v r.1

private theorem isPairwiseIndependentHash_comp_fst {ι₁ ι₂ X Y : Type*}
    [Fintype ι₁] [Fintype ι₂] [Nonempty ι₂] [Fintype Y] [DecidableEq Y]
    {h : ι₁ → X → Y} (hh : IsPairwiseIndependentHash h) :
    IsPairwiseIndependentHash (fun p : ι₁ × ι₂ => h p.1) where
  dens_filter_apply_eq x y := by
    have hfil : (Finset.univ.filter fun p : ι₁ × ι₂ => h p.1 x = y) =
        (Finset.univ.filter fun i : ι₁ => h i x = y) ×ˢ (Finset.univ : Finset ι₂) := by
      ext p; simp
    have h1 := hh.dens_filter_apply_eq x y
    rw [hfil, Finset.dens, Finset.card_product, Finset.card_univ, Fintype.card_prod]
    rw [Finset.dens] at h1
    have h2 : (Fintype.card ι₂ : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast
    rw [mul_div_mul_right _ _ h2]
    exact h1
  dens_filter_apply_eq_and_apply_eq {x₁ x₂} hx y₁ y₂ := by
    have hfil : (Finset.univ.filter fun p : ι₁ × ι₂ => h p.1 x₁ = y₁ ∧ h p.1 x₂ = y₂) =
        (Finset.univ.filter fun i : ι₁ => h i x₁ = y₁ ∧ h i x₂ = y₂) ×ˢ
          (Finset.univ : Finset ι₂) := by
      ext p; simp
    have h1 := hh.dens_filter_apply_eq_and_apply_eq hx y₁ y₂
    rw [hfil, Finset.dens, Finset.card_product, Finset.card_univ, Fintype.card_prod]
    rw [Finset.dens] at h1
    have h2 : (Fintype.card ι₂ : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast
    rw [mul_div_mul_right _ _ h2]
    exact h1

/-- At every level `j : Fin (B + 2)`, `prefixAffineHash B j` is pairwise independent over the
shared seed space `PrefixSeed B`. -/
theorem isPairwiseIndependentHash_prefixAffineHash (B : ℕ) (j : Fin (B + 2)) :
    IsPairwiseIndependentHash (prefixAffineHash B j) := by
  let p : Fin (B + 2) → Prop := fun i => i.val < j.val + 1
  let eM := Equiv.piEquivPiSubtypeProd p (fun _ : Fin (B + 2) => Fin B → ZMod 2)
  let eV := Equiv.piEquivPiSubtypeProd p (fun _ : Fin (B + 2) => ZMod 2)
  let e : PrefixSeed B ≃
      (Matrix (PrefixIdx B j) (Fin B) (ZMod 2) × (PrefixIdx B j → ZMod 2)) ×
      (Matrix {i : Fin (B + 2) // ¬p i} (Fin B) (ZMod 2) × ({i : Fin (B + 2) // ¬p i} → ZMod 2)) :=
    (eM.prodCongr eV).trans (Equiv.prodProdProdComm _ _ _ _)
  have hbase : IsPairwiseIndependentHash
      (fun pair : (Matrix (PrefixIdx B j) (Fin B) (ZMod 2) × (PrefixIdx B j → ZMod 2)) ×
        (Matrix {i : Fin (B + 2) // ¬p i} (Fin B) (ZMod 2) ×
          ({i : Fin (B + 2) // ¬p i} → ZMod 2)) =>
        (affineHash pair.1 : (Fin B → ZMod 2) → PrefixIdx B j → ZMod 2)) :=
    isPairwiseIndependentHash_comp_fst
      (isPairwiseIndependentHash_affineHash (m := PrefixIdx B j) (n := Fin B) (F := ZMod 2))
  have hcomp := hbase.comp_seedEquiv e
  have heq : (fun seed : PrefixSeed B => affineHash (e seed).1) = prefixAffineHash B j := by
    funext seed v r
    have h1 : affineHash (e seed).1 v r = (((e seed).1.1.mulVec v) + (e seed).1.2) r :=
      congrFun (affineHash_apply (e seed).1.1 (e seed).1.2 v) r
    have h2 : prefixAffineHash B j seed v r = ((seed.1.mulVec v) + seed.2) r.1 :=
      congrFun (affineHash_apply seed.1 seed.2 v) r.1
    rw [h1, h2]
    rfl
  rwa [heq] at hcomp

end BinaryAndHash

/-! ### Linear 1-Sparse Turnstile Recovery Cell -/

section OneSparseCell

/-- State of one linear 1-sparse recovery cell: `(sum_weight, weighted_index_sum, poly_fp)`. -/
abbrev SlotState (q : ℕ) : Type :=
  ℤ × ℤ × ZMod q

/-- Zero cell state. -/
def slotZero (q : ℕ) : SlotState q :=
  (0, 0, 0)

/-- Linear update of a 1-sparse cell by signed weight `sgn : ℤ` at coordinate `i : Fin N`. -/
def slotAdd {N q : ℕ} (r : ZMod q) (st : SlotState q) (sgn : ℤ) (i : Fin N) : SlotState q :=
  (st.1 + sgn, st.2.1 + sgn * (i.val : ℤ), st.2.2 + (sgn : ZMod q) * r ^ i.val)

/-- Exact evaluation of a 1-sparse cell on a frequency vector `x : Fin N → ℤ` restricted to
coordinate subset `W : Finset (Fin N)`. -/
def slotEval {N q : ℕ} (r : ZMod q) (x : Fin N → ℤ) (W : Finset (Fin N)) : SlotState q :=
  (∑ i ∈ W, x i, ∑ i ∈ W, x i * (i.val : ℤ), ∑ i ∈ W, (x i : ZMod q) * r ^ i.val)

theorem slotEval_fst {N q : ℕ} (r : ZMod q) (x : Fin N → ℤ) (W : Finset (Fin N)) :
    (slotEval r x W).1 = ∑ i ∈ W, x i := by rfl

theorem slotEval_snd_fst {N q : ℕ} (r : ZMod q) (x : Fin N → ℤ) (W : Finset (Fin N)) :
    (slotEval r x W).2.1 = ∑ i ∈ W, x i * (i.val : ℤ) := by rfl

/-- 1-sparse recovery test on `(A, B_sum, C)`: checks `0 < A`, `A ∣ B_sum`, `0 ≤ B_sum / A < N`,
and the polynomial fingerprint `(A : ZMod q) * r ^ idx = C`. -/
def slotTest (N : ℕ) {q : ℕ} (r : ZMod q) (st : SlotState q) : Option (Fin N) :=
  if _h1 : 0 < st.1 ∧ st.1 ∣ st.2.1 ∧ 0 ≤ st.2.1 / st.1 then
    if h2 : (st.2.1 / st.1).toNat < N then
      if (st.1 : ZMod q) * r ^ (st.2.1 / st.1).toNat = st.2.2 then
        some ⟨(st.2.1 / st.1).toNat, h2⟩
      else none
    else none
  else none

private theorem slotTest_eq_some_iff {N q : ℕ} {r : ZMod q} {st : SlotState q} {j : Fin N} :
    slotTest N r st = some j ↔
      0 < st.1 ∧ st.1 ∣ st.2.1 ∧ 0 ≤ st.2.1 / st.1 ∧
      (st.2.1 / st.1).toNat = j.val ∧ (st.1 : ZMod q) * r ^ j.val = st.2.2 := by
  unfold slotTest
  by_cases h1 : 0 < st.1 ∧ st.1 ∣ st.2.1 ∧ 0 ≤ st.2.1 / st.1
  · rw [dite_eq_left h1]
    by_cases h2 : (st.2.1 / st.1).toNat < N
    · rw [dite_eq_left h2]
      by_cases hfp : (st.1 : ZMod q) * r ^ (st.2.1 / st.1).toNat = st.2.2
      · rw [ite_eq_left hfp]
        constructor
        · intro h
          injection h with hfin
          have hv : (st.2.1 / st.1).toNat = j.val := congrArg Fin.val hfin
          exact ⟨h1.1, h1.2.1, h1.2.2, hv, hv ▸ hfp⟩
        · rintro ⟨_, _, _, hv, _⟩
          congr 1; exact Fin.ext hv
      · rw [ite_eq_right hfp]
        constructor
        · intro h; cases h
        · rintro ⟨_, _, _, hv, heq⟩
          exact absurd (hv.symm ▸ heq) hfp
    · rw [dite_eq_right h2]
      constructor
      · intro h; cases h
      · rintro ⟨_, _, _, hv, _⟩
        exact absurd (hv ▸ j.isLt) h2
  · rw [dite_eq_right h1]
    constructor
    · intro h; cases h
    · rintro ⟨ha, hb, hc, _, _⟩
      exact absurd ⟨ha, hb, hc⟩ h1

/-- Exact completeness: if `W` isolates a unique active index `i₀` (under `0 ≤ x`), then
`slotTest` recovers `some i₀` deterministically for every fingerprint `r`. -/
theorem slotTest_singleton {N q : ℕ} (r : ZMod q) {x : Fin N → ℤ} (hx : ∀ i, 0 ≤ x i)
    {W : Finset (Fin N)} {i₀ : Fin N} (hiso : W.filter (fun i => 0 < x i) = {i₀}) :
    slotTest N r (slotEval r x W) = some i₀ := by
  have hi₀mem : i₀ ∈ W.filter (fun i => 0 < x i) := hiso ▸ mem_singleton_self i₀
  have hi₀W : i₀ ∈ W := (mem_filter.mp hi₀mem).1
  have hi₀pos : 0 < x i₀ := (mem_filter.mp hi₀mem).2
  have hzero_other : ∀ i ∈ W, i ≠ i₀ → x i = 0 := by
    intro i hiW hne
    have hnot : i ∉ W.filter (fun j => 0 < x j) := by rw [hiso, mem_singleton]; exact hne
    have hle : x i ≤ 0 := not_lt.mp fun hpos => hnot (mem_filter.mpr ⟨hiW, hpos⟩)
    linarith [hx i]
  have hA : ∑ i ∈ W, x i = x i₀ :=
    sum_eq_single i₀ (fun i hi hne => hzero_other i hi hne) (fun h => absurd hi₀W h)
  have hB : ∑ i ∈ W, x i * (i.val : ℤ) = x i₀ * (i₀.val : ℤ) :=
    sum_eq_single i₀ (fun i hi hne => by rw [hzero_other i hi hne, zero_mul])
      (fun h => absurd hi₀W h)
  have hC : ∑ i ∈ W, (x i : ZMod q) * r ^ i.val = (x i₀ : ZMod q) * r ^ i₀.val :=
    sum_eq_single i₀ (fun i hi hne => by rw [hzero_other i hi hne, Int.cast_zero, zero_mul])
      (fun h => absurd hi₀W h)
  have hdiv : (x i₀ * (i₀.val : ℤ)) / x i₀ = (i₀.val : ℤ) :=
    Int.mul_ediv_cancel_left (i₀.val : ℤ) hi₀pos.ne'
  have h1 : 0 < (slotEval r x W).1 ∧ (slotEval r x W).1 ∣ (slotEval r x W).2.1 ∧
      0 ≤ (slotEval r x W).2.1 / (slotEval r x W).1 := by
    simp only [slotEval, hA, hB, hdiv]
    exact ⟨hi₀pos, dvd_mul_right _ _, Int.natCast_nonneg _⟩
  have htoNat : ((slotEval r x W).2.1 / (slotEval r x W).1).toNat = i₀.val := by
    simp only [slotEval, hA, hB, hdiv, Int.toNat_natCast]
  have h2 : ((slotEval r x W).2.1 / (slotEval r x W).1).toNat < N := htoNat ▸ i₀.isLt
  unfold slotTest
  rw [dite_eq_left h1, dite_eq_left h2]
  have hfp : ((slotEval r x W).1 : ZMod q) *
      r ^ ((slotEval r x W).2.1 / (slotEval r x W).1).toNat = (slotEval r x W).2.2 := by
    rw [htoNat]; simp only [slotEval, hA, hC]
  rw [ite_eq_left hfp]
  congr 1
  exact Fin.ext htoNat

/-- On an all-zero vector, `slotTest` always returns `none`. -/
theorem slotTest_zero {N q : ℕ} (r : ZMod q) {x : Fin N → ℤ} (hx : ∀ i, x i = 0)
    (W : Finset (Fin N)) :
    slotTest N r (slotEval r x W) = none := by
  have hA : (slotEval r x W).1 = 0 := by simp [slotEval, hx]
  unfold slotTest
  have hnot : ¬(0 < (slotEval r x W).1 ∧ (slotEval r x W).1 ∣ (slotEval r x W).2.1 ∧
      0 ≤ (slotEval r x W).2.1 / (slotEval r x W).1) := fun h => by linarith [h.1]
  rw [dite_eq_right hnot]

/-- Polynomial-fingerprint soundness: for prime `q` exceeding `∑ i ∈ W, x i`, at most `N` values
of `r : ZMod q` can cause `slotTest` to output an inactive coordinate (`x i₀ = 0`). -/
theorem slotTest_false_positive_card_le {N q : ℕ} [Fact (Nat.Prime q)]
    {x : Fin N → ℤ} {W : Finset (Fin N)} (hsum_lt : ∑ i ∈ W, x i < (q : ℤ)) :
    (Finset.univ.filter fun r : ZMod q =>
      ∃ i₀ : Fin N, slotTest N r (slotEval r x W) = some i₀ ∧ x i₀ = 0).card ≤ N := by
  classical
  set A : ℤ := ∑ i ∈ W, x i
  set B_sum : ℤ := ∑ i ∈ W, x i * (i.val : ℤ)
  by_cases hcond : 0 < A ∧ A ∣ B_sum ∧ 0 ≤ B_sum / A ∧ (B_sum / A).toNat < N ∧
      ∃ hlt : (B_sum / A).toNat < N, x ⟨(B_sum / A).toNat, hlt⟩ = 0
  · obtain ⟨hApos, hAdvd, hdiv0, hltN, _, hxi₀⟩ := hcond
    let i₀ : Fin N := ⟨(B_sum / A).toNat, hltN⟩
    let P : Polynomial (ZMod q) :=
      (∑ i ∈ W, Polynomial.C (x i : ZMod q) * Polynomial.X ^ i.val) -
        Polynomial.C (A : ZMod q) * Polynomial.X ^ i₀.val
    have hAq : (A : ZMod q) ≠ 0 := by
      have hAnat : (A : ZMod q) = ((A.toNat : ℕ) : ZMod q) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hApos.le]
      rw [hAnat, Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hle := Nat.le_of_dvd (by omega : 0 < A.toNat) hdvd
      omega
    have hcoeff : P.coeff i₀.val = -(A : ZMod q) := by
      have hsc : (∑ i ∈ W, Polynomial.C (x i : ZMod q) * Polynomial.X ^ i.val).coeff i₀.val =
          ∑ i ∈ W, (Polynomial.C (x i : ZMod q) * Polynomial.X ^ i.val).coeff i₀.val :=
        map_sum (Polynomial.lcoeff (ZMod q) i₀.val) _ W
      simp only [P, Polynomial.coeff_sub, hsc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hsum0 : ∑ i ∈ W, (x i : ZMod q) * (if i₀.val = i.val then 1 else 0) = 0 := by
        refine sum_eq_zero fun i _ => ?_
        by_cases heq : i₀.val = i.val
        · have hi_eq : i = i₀ := Fin.ext heq.symm
          rw [hi_eq, hxi₀, Int.cast_zero, zero_mul]
        · rw [ite_eq_right heq, mul_zero]
      rw [hsum0, ite_true, mul_one, zero_sub]
    have hPne : P ≠ 0 :=
      fun h0 => hAq (neg_eq_zero.mp (by rw [← hcoeff, h0, Polynomial.coeff_zero]))
    have hdeg : P.natDegree ≤ N := by
      have h1 : (∑ i ∈ W, Polynomial.C (x i : ZMod q) * Polynomial.X ^ i.val).natDegree ≤ N := by
        refine Polynomial.natDegree_sum_le_of_forall_le W _ fun i _ => ?_
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow_le i.val).trans i.isLt.le)
      have h2 : (Polynomial.C (A : ZMod q) * Polynomial.X ^ i₀.val).natDegree ≤ N :=
        (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow_le i₀.val).trans i₀.isLt.le)
      exact (Polynomial.natDegree_sub_le_of_le h1 h2).trans (max_le le_rfl le_rfl)
    have hsub : (Finset.univ.filter fun r : ZMod q =>
        ∃ j : Fin N, slotTest N r (slotEval r x W) = some j ∧ x j = 0) ⊆
        P.roots.toFinset := by
      intro r hr
      obtain ⟨_, j, htest, _⟩ := mem_filter.mp hr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      obtain ⟨_, _, _, hv, hfp⟩ := slotTest_eq_some_iff.mp htest
      simp only [slotEval] at hv hfp
      have hji₀ : j.val = i₀.val := hv.symm
      rw [hji₀] at hfp
      have hev : Polynomial.eval r (∑ i ∈ W, Polynomial.C (x i : ZMod q) * Polynomial.X ^ i.val) =
          ∑ i ∈ W, (x i : ZMod q) * r ^ i.val := by
        have h1 : Polynomial.eval r (∑ i ∈ W, Polynomial.C (x i : ZMod q) * Polynomial.X ^ i.val) =
            ∑ i ∈ W, Polynomial.eval r (Polynomial.C (x i : ZMod q) * Polynomial.X ^ i.val) :=
          map_sum (Polynomial.evalRingHom r) _ W
        rw [h1]
        exact sum_congr rfl fun i _ => by
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      simp only [P, Polynomial.eval_sub, hev, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact sub_eq_zero.mpr hfp.symm
    calc (Finset.univ.filter fun r : ZMod q =>
            ∃ j : Fin N, slotTest N r (slotEval r x W) = some j ∧ x j = 0).card
        ≤ P.roots.toFinset.card := card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ N := hdeg
  · have hempty : (Finset.univ.filter fun r : ZMod q =>
        ∃ j : Fin N, slotTest N r (slotEval r x W) = some j ∧ x j = 0) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro r _ ⟨j, htest, hxj⟩
      obtain ⟨ha, hb, hc, hv, _⟩ := slotTest_eq_some_iff.mp htest
      simp only [slotEval] at ha hb hc hv
      have hlt : (B_sum / A).toNat < N := hv ▸ j.isLt
      have hfin : (⟨(B_sum / A).toNat, hlt⟩ : Fin N) = j := Fin.ext hv
      exact hcond ⟨ha, hb, hc, hlt, hlt, hfin ▸ hxj⟩
    rw [hempty, card_empty]; exact Nat.zero_le N

end OneSparseCell

/-! ### Linear Turnstile `ℓ₀`-Sampler -/

section L0Sampler

/-- State of an `ℓ₀`-sampler with `R_rep` independent repetitions and `B + 2` dyadic levels. -/
abbrev L0SamplerState (B R_rep q : ℕ) : Type :=
  Fin R_rep → Fin (B + 2) → SlotState q

/-- Seed of an `ℓ₀`-sampler: `R_rep` independent prefix-affine seeds plus fingerprint `r`. -/
abbrev L0SamplerSeed (B R_rep q : ℕ) : Type :=
  (Fin R_rep → PrefixSeed B) × ZMod q

/-- Zero `ℓ₀`-sampler state. -/
def l0SamplerZero (B R_rep q : ℕ) : L0SamplerState B R_rep q :=
  fun _ _ => slotZero q

/-- Linear turnstile update of an `ℓ₀`-sampler by signed weight `sgn` at coordinate `i : Fin N`. -/
def l0SamplerStep {N B R_rep q : ℕ} (seed : L0SamplerSeed B R_rep q)
    (st : L0SamplerState B R_rep q) (sgn : ℤ) (i : Fin N) : L0SamplerState B R_rep q :=
  fun rep j =>
    if prefixAffineHash B j (seed.1 rep) (finToBits B i) = 0 then
      slotAdd seed.2 (st rep j) sgn i
    else st rep j

/-- Exact `ℓ₀`-sampler state induced by a net frequency vector `x : Fin N → ℤ`. -/
def l0SamplerEval {N B R_rep q : ℕ} (seed : L0SamplerSeed B R_rep q) (x : Fin N → ℤ) :
    L0SamplerState B R_rep q :=
  fun rep j =>
    slotEval seed.2 x (Finset.univ.filter fun i : Fin N =>
      prefixAffineHash B j (seed.1 rep) (finToBits B i) = 0)

theorem l0SamplerEval_apply {N B R_rep q : ℕ} (seed : L0SamplerSeed B R_rep q) (x : Fin N → ℤ)
    (rep : Fin R_rep) (j : Fin (B + 2)) :
    l0SamplerEval seed x rep j =
      slotEval seed.2 x (Finset.univ.filter fun i : Fin N =>
        prefixAffineHash B j (seed.1 rep) (finToBits B i) = 0) := by rfl

/-- Recovery procedure for `L0SamplerState`: returns the first coordinate recovered by `slotTest`
across all `(rep, j)` slots, or `none` if no slot succeeds. -/
noncomputable def l0SamplerRecover (N : ℕ) {B R_rep q : ℕ} (r : ZMod q)
    (st : L0SamplerState B R_rep q) : Option (Fin N) :=
  let good := (Finset.univ : Finset (Fin R_rep × Fin (B + 2))).filter fun p =>
    (slotTest N r (st p.1 p.2)).isSome
  if h : good.Nonempty then
    slotTest N r (st (Classical.choose h).1 (Classical.choose h).2)
  else none

/-- Linear fold invariant: folding `l0SamplerStep` over any turnstile update list equals
`l0SamplerEval` on the list's net coordinate multiplicity vector. -/
theorem foldl_l0SamplerStep_eq_eval {N B R_rep q : ℕ} (seed : L0SamplerSeed B R_rep q)
    (u : List (ℤ × Fin N)) :
    u.foldl (fun st p => l0SamplerStep seed st p.1 p.2) (l0SamplerZero B R_rep q) =
      l0SamplerEval seed (fun i => (u.map fun p => if p.2 = i then p.1 else 0).sum) := by
  induction u using List.reverseRecOn with
  | nil =>
    funext rep j
    simp [l0SamplerZero, l0SamplerEval, slotZero, slotEval]
  | append_singleton xs p ih =>
    rcases p with ⟨sgn, idx⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    funext rep j
    simp only [l0SamplerStep, l0SamplerEval, slotAdd, slotEval, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    set W := Finset.univ.filter fun i : Fin N =>
      prefixAffineHash B j (seed.1 rep) (finToBits B i) = 0
    have hsum1 : ∑ i ∈ W, ((xs.map fun q => if q.2 = i then q.1 else 0).sum +
        if idx = i then sgn else 0) =
        (∑ i ∈ W, (xs.map fun q => if q.2 = i then q.1 else 0).sum) +
          if idx ∈ W then sgn else 0 := by
      rw [sum_add_distrib, sum_ite_eq]
    have hsum2 : ∑ i ∈ W, ((xs.map fun q => if q.2 = i then q.1 else 0).sum +
        if idx = i then sgn else 0) * (i.val : ℤ) =
        (∑ i ∈ W, (xs.map fun q => if q.2 = i then q.1 else 0).sum * (i.val : ℤ)) +
          if idx ∈ W then sgn * (idx.val : ℤ) else 0 := by
      have hrew : ∀ i ∈ W, ((xs.map fun q => if q.2 = i then q.1 else 0).sum +
          if idx = i then sgn else 0) * (i.val : ℤ) =
          (xs.map fun q => if q.2 = i then q.1 else 0).sum * (i.val : ℤ) +
            if idx = i then sgn * (i.val : ℤ) else 0 := fun i _ => by
        split_ifs <;> ring
      rw [sum_congr rfl hrew, sum_add_distrib]
      congr 1
      rw [sum_ite_eq]
    have hsum3 : ∑ i ∈ W, ((((xs.map fun q => if q.2 = i then q.1 else 0).sum +
        if idx = i then sgn else 0) : ℤ) : ZMod q) * seed.2 ^ i.val =
        (∑ i ∈ W, (((xs.map fun q => if q.2 = i then q.1 else 0).sum : ℤ) : ZMod q) *
          seed.2 ^ i.val) +
          if idx ∈ W then (sgn : ZMod q) * seed.2 ^ idx.val else 0 := by
      have hrew : ∀ i ∈ W, ((((xs.map fun q => if q.2 = i then q.1 else 0).sum +
          if idx = i then sgn else 0) : ℤ) : ZMod q) * seed.2 ^ i.val =
          (((xs.map fun q => if q.2 = i then q.1 else 0).sum : ℤ) : ZMod q) * seed.2 ^ i.val +
            if idx = i then (sgn : ZMod q) * seed.2 ^ i.val else 0 := fun i _ => by
        split_ifs <;> simp [add_mul]
      rw [sum_congr rfl hrew, sum_add_distrib]
      congr 1
      rw [sum_ite_eq]
    have hmem : idx ∈ W ↔ prefixAffineHash B j (seed.1 rep) (finToBits B idx) = 0 := by
      simp [W]
    by_cases h0 : prefixAffineHash B j (seed.1 rep) (finToBits B idx) = 0
    · have hW : idx ∈ W := hmem.mpr h0
      rw [ite_eq_left h0, hsum1, hsum2, hsum3, ite_eq_left hW, ite_eq_left hW, ite_eq_left hW]
    · have hW : idx ∉ W := fun h => h0 (hmem.mp h)
      rw [ite_eq_right h0, hsum1, hsum2, hsum3, ite_eq_right hW, ite_eq_right hW, ite_eq_right hW,
        add_zero, add_zero, add_zero]

/-- On an all-zero frequency vector, `l0SamplerRecover` returns `none` deterministically. -/
theorem l0SamplerRecover_zero {N B R_rep q : ℕ} (seed : L0SamplerSeed B R_rep q)
    {x : Fin N → ℤ} (hx : ∀ i, x i = 0) :
    l0SamplerRecover N seed.2 (l0SamplerEval seed x) = none := by
  unfold l0SamplerRecover
  have hemp : ¬((Finset.univ : Finset (Fin R_rep × Fin (B + 2))).filter fun p =>
      (slotTest N seed.2 (l0SamplerEval seed x p.1 p.2)).isSome).Nonempty := by
    rintro ⟨p, hp⟩
    have hsome := (mem_filter.mp hp).2
    rw [l0SamplerEval, slotTest_zero seed.2 hx] at hsome
    simp at hsome
  rw [dite_eq_right hemp]

/-- **Turnstile `ℓ₀`-sampler accuracy**: on any strict turnstile frequency vector `x : Fin N → ℤ`
with nonempty support (`∃ i, 0 < x i`) and total weight `< q` (`q` prime), `l0SamplerRecover`
recovers an active coordinate `i ∈ supp(x)` except for at most a
`(13 / 16) ^ R_rep + R_rep * (B + 2) * N / q` fraction of seeds. -/
theorem l0Sampler_nonempty_error_le {N B R_rep q : ℕ} [Fact (Nat.Prime q)]
    (hNB : N ≤ 2 ^ B) {x : Fin N → ℤ} (hx0 : ∀ i, 0 ≤ x i)
    (hsum_lt : ∑ i : Fin N, x i < (q : ℤ))
    (hne : ∃ i : Fin N, 0 < x i) :
    (dens (Finset.univ.filter fun seed : L0SamplerSeed B R_rep q =>
      ¬∃ i : Fin N, l0SamplerRecover N seed.2 (l0SamplerEval seed x) = some i ∧ 0 < x i) : ℝ) ≤
      (13 / 16 : ℝ) ^ R_rep + ((R_rep * (B + 2) * N : ℕ) : ℝ) / q := by
  classical
  set S : Finset (Fin N) := Finset.univ.filter fun i => 0 < x i
  have hSne : S.Nonempty := let ⟨i, hi⟩ := hne; ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  have hSpos : 1 ≤ S.card := card_pos.mpr hSne
  have hSle : S.card ≤ 2 ^ B := (card_le_univ S).trans (by simpa using hNB)
  have hlog_le : Nat.log 2 S.card ≤ B :=
    (Nat.log_mono_right hSle).trans (by rw [Nat.log_pow (by decide : 1 < 2)])
  let jstar : Fin (B + 2) := ⟨Nat.log 2 S.card + 1, by omega⟩
  have hcardY : Fintype.card (PrefixIdx B jstar → ZMod 2) = 2 ^ (Nat.log 2 S.card + 2) := by
    rw [Fintype.card_fun, ZMod.card, card_prefixIdx]
  have hS1 : Fintype.card (PrefixIdx B jstar → ZMod 2) ≤ 4 * S.card := by
    rw [hcardY, show Nat.log 2 S.card + 2 = Nat.log 2 S.card + 2 from rfl, pow_add]
    have hpow := Nat.pow_log_le_self 2 (by omega : S.card ≠ 0)
    norm_num; omega
  have hS2 : 2 * S.card ≤ Fintype.card (PrefixIdx B jstar → ZMod 2) := by
    rw [hcardY, pow_succ']
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S.card
    omega
  have hh_jstar : IsPairwiseIndependentHash
      (fun s : PrefixSeed B => fun i : Fin N => prefixAffineHash B jstar s (finToBits B i)) :=
    (isPairwiseIndependentHash_prefixAffineHash B jstar).comp (finToBits_injective B hNB)
  have hiso_one : (3 / 16 : ℚ≥0) ≤
      dens (Finset.univ.filter fun s : PrefixSeed B =>
        (S.filter fun i => prefixAffineHash B jstar s (finToBits B i) = 0).card = 1) :=
    hh_jstar.three_sixteenths_le_dens_filter_card_filter_eq_one 0 hS1 hS2
  let missOne : Finset (PrefixSeed B) := Finset.univ.filter fun s : PrefixSeed B =>
    (S.filter fun i => prefixAffineHash B jstar s (finToBits B i) = 0).card ≠ 1
  have hmissOne : (dens missOne : ℝ) ≤ 13 / 16 := by
    have hcompl : (Finset.univ.filter fun s : PrefixSeed B =>
        (S.filter fun i => prefixAffineHash B jstar s (finToBits B i) = 0).card = 1).card +
        missOne.card = Fintype.card (PrefixSeed B) := by
      simpa only [missOne, card_univ] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun s : PrefixSeed B =>
            (S.filter fun i => prefixAffineHash B jstar s (finToBits B i) = 0).card = 1)
    have hpos : (0 : ℝ) < Fintype.card (PrefixSeed B) := Nat.cast_pos.mpr Fintype.card_pos
    have hisoR : (3 / 16 : ℝ) ≤ (Finset.univ.filter fun s : PrefixSeed B =>
        (S.filter fun i => prefixAffineHash B jstar s (finToBits B i) = 0).card = 1).card /
          (Fintype.card (PrefixSeed B) : ℝ) := by
      have h := NNRat.cast_le (K := ℝ).mpr hiso_one
      rw [Finset.nnratCast_dens] at h
      simpa using h
    rw [Finset.nnratCast_dens]
    have hsumR : ((Finset.univ.filter fun s : PrefixSeed B =>
        (S.filter fun i => prefixAffineHash B jstar s (finToBits B i) = 0).card = 1).card : ℝ) +
        (missOne.card : ℝ) = Fintype.card (PrefixSeed B) := by exact_mod_cast hcompl
    rw [div_le_iff₀ hpos]
    have h1 := (le_div_iff₀ hpos).mp hisoR
    linarith
  let badIso : Finset (L0SamplerSeed B R_rep q) :=
    (Fintype.piFinset fun _ : Fin R_rep => missOne) ×ˢ (Finset.univ : Finset (ZMod q))
  have hbadIso : (dens badIso : ℝ) ≤ (13 / 16 : ℝ) ^ R_rep := by
    rw [Finset.nnratCast_dens]
    have hcard_b : badIso.card = missOne.card ^ R_rep * Fintype.card (ZMod q) := by
      simp [badIso, card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    have hcard_s : Fintype.card (L0SamplerSeed B R_rep q) =
        Fintype.card (PrefixSeed B) ^ R_rep * Fintype.card (ZMod q) := by
      change Fintype.card ((Fin R_rep → PrefixSeed B) × ZMod q) = _
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [hcard_b, hcard_s]
    have hqpos : (0 : ℝ) < Fintype.card (ZMod q) := Nat.cast_pos.mpr Fintype.card_pos
    have hrew : ((missOne.card ^ R_rep * Fintype.card (ZMod q) : ℕ) : ℝ) /
        ((Fintype.card (PrefixSeed B) ^ R_rep * Fintype.card (ZMod q) : ℕ) : ℝ) =
        ((missOne.card : ℝ) / Fintype.card (PrefixSeed B)) ^ R_rep := by
      push_cast
      rw [div_pow, mul_div_mul_right _ _ hqpos.ne']
    rw [hrew]
    rw [Finset.nnratCast_dens] at hmissOne
    exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hmissOne R_rep
  let badFP : Finset (L0SamplerSeed B R_rep q) :=
    Finset.univ.filter fun seed =>
      ∃ p : Fin R_rep × Fin (B + 2), ∃ i₀ : Fin N,
        slotTest N seed.2 (l0SamplerEval seed x p.1 p.2) = some i₀ ∧ x i₀ = 0
  have hbadFP : (dens badFP : ℝ) ≤ ((R_rep * (B + 2) * N : ℕ) : ℝ) / q := by
    have hcard_fp : badFP.card ≤
        Fintype.card (Fin R_rep → PrefixSeed B) * (R_rep * (B + 2) * N) := by
      have hsum_eq : badFP.card = ∑ hs : Fin R_rep → PrefixSeed B,
          (Finset.univ.filter fun r : ZMod q =>
            ∃ p : Fin R_rep × Fin (B + 2), ∃ i₀ : Fin N,
              slotTest N r (l0SamplerEval (hs, r) x p.1 p.2) = some i₀ ∧ x i₀ = 0).card := by
        rw [card_filter, Fintype.sum_prod_type]
        simp_rw [card_filter]
      rw [hsum_eq]
      calc ∑ hs : Fin R_rep → PrefixSeed B,
              (Finset.univ.filter fun r : ZMod q =>
                ∃ p : Fin R_rep × Fin (B + 2), ∃ i₀ : Fin N,
                  slotTest N r (l0SamplerEval (hs, r) x p.1 p.2) = some i₀ ∧ x i₀ = 0).card
          ≤ ∑ _hs : Fin R_rep → PrefixSeed B, (R_rep * (B + 2) * N) := by
            refine sum_le_sum fun hs _ => ?_
            have hsub : (Finset.univ.filter fun r : ZMod q =>
                ∃ p : Fin R_rep × Fin (B + 2), ∃ i₀ : Fin N,
                  slotTest N r (l0SamplerEval (hs, r) x p.1 p.2) = some i₀ ∧ x i₀ = 0) ⊆
                (Finset.univ : Finset (Fin R_rep × Fin (B + 2))).biUnion fun p =>
                  Finset.univ.filter fun r : ZMod q =>
                    ∃ i₀ : Fin N, slotTest N r (l0SamplerEval (hs, r) x p.1 p.2) = some i₀ ∧
                      x i₀ = 0 := by
              intro r hr
              obtain ⟨p, i₀, htest, hx0⟩ := (mem_filter.mp hr).2
              exact mem_biUnion.mpr ⟨p, mem_univ p, mem_filter.mpr ⟨mem_univ r, i₀, htest, hx0⟩⟩
            calc _ ≤ ((Finset.univ : Finset (Fin R_rep × Fin (B + 2))).biUnion _).card :=
                  card_le_card hsub
              _ ≤ ∑ p : Fin R_rep × Fin (B + 2),
                    (Finset.univ.filter fun r : ZMod q =>
                      ∃ i₀ : Fin N, slotTest N r (l0SamplerEval (hs, r) x p.1 p.2) = some i₀ ∧
                        x i₀ = 0).card := card_biUnion_le
              _ ≤ ∑ _p : Fin R_rep × Fin (B + 2), N := by
                  refine sum_le_sum fun p _ => ?_
                  set W := Finset.univ.filter fun i : Fin N =>
                    prefixAffineHash B p.2 (hs p.1) (finToBits B i) = 0
                  have hWsum : ∑ i ∈ W, x i < (q : ℤ) :=
                    lt_of_le_of_lt (sum_le_univ_sum_of_nonneg hx0) hsum_lt
                  exact slotTest_false_positive_card_le (W := W) hWsum
              _ = R_rep * (B + 2) * N := by simp [Fintype.card_prod, Fintype.card_fin]
        _ = Fintype.card (Fin R_rep → PrefixSeed B) * (R_rep * (B + 2) * N) := by
            rw [sum_const, smul_eq_mul, card_univ]
    rw [Finset.nnratCast_dens, Fintype.card_prod, ZMod.card]
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
    have hHpos : (0 : ℝ) < Fintype.card (Fin R_rep → PrefixSeed B) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hHpos hqpos) hqpos]
    have hcardR : (badFP.card : ℝ) ≤
        (Fintype.card (Fin R_rep → PrefixSeed B) : ℝ) * ((R_rep * (B + 2) * N : ℕ) : ℝ) := by
      exact_mod_cast hcard_fp
    nlinarith
  have hsub : (Finset.univ.filter fun seed : L0SamplerSeed B R_rep q =>
      ¬∃ i : Fin N, l0SamplerRecover N seed.2 (l0SamplerEval seed x) = some i ∧ 0 < x i) ⊆
      badIso ∪ badFP := by
    intro seed hseed
    by_contra hnot
    rw [mem_union, not_or] at hnot
    obtain ⟨hnotIso, hnotFP⟩ := hnot
    have hex_iso : ∃ rep : Fin R_rep,
        (S.filter fun i => prefixAffineHash B jstar (seed.1 rep) (finToBits B i) = 0).card = 1 := by
      by_contra hall
      push Not at hall
      apply hnotIso
      exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun rep =>
        mem_filter.mpr ⟨mem_univ _, hall rep⟩, mem_univ _⟩
    obtain ⟨rep₀, hiso₀⟩ := hex_iso
    obtain ⟨i_iso, hi_iso⟩ := card_eq_one.mp hiso₀
    set W₀ := Finset.univ.filter fun i : Fin N =>
      prefixAffineHash B jstar (seed.1 rep₀) (finToBits B i) = 0
    have hW₀_fil : W₀.filter (fun i => 0 < x i) = {i_iso} := by
      rw [← hi_iso]
      ext i; simp [W₀, S, and_comm]
    have htest₀ : slotTest N seed.2 (l0SamplerEval seed x rep₀ jstar) = some i_iso :=
      slotTest_singleton seed.2 hx0 hW₀_fil
    let good := (Finset.univ : Finset (Fin R_rep × Fin (B + 2))).filter fun p =>
      (slotTest N seed.2 (l0SamplerEval seed x p.1 p.2)).isSome
    have hgood_ne : good.Nonempty :=
      ⟨(rep₀, jstar), mem_filter.mpr ⟨mem_univ _, by rw [htest₀]; rfl⟩⟩
    have hrec_eq : l0SamplerRecover N seed.2 (l0SamplerEval seed x) =
        slotTest N seed.2 (l0SamplerEval seed x (Classical.choose hgood_ne).1
          (Classical.choose hgood_ne).2) := by
      unfold l0SamplerRecover
      dsimp only
      exact dite_eq_left hgood_ne
    have hch_some : (slotTest N seed.2 (l0SamplerEval seed x (Classical.choose hgood_ne).1
        (Classical.choose hgood_ne).2)).isSome = true :=
      (mem_filter.mp (Classical.choose_spec hgood_ne)).2
    cases hval : slotTest N seed.2 (l0SamplerEval seed x (Classical.choose hgood_ne).1
        (Classical.choose hgood_ne).2) with
    | none => simp [hval] at hch_some
    | some i_out =>
      have hi_pos : 0 < x i_out := by
        by_contra hle
        have hxi0 : x i_out = 0 := le_antisymm (not_lt.mp hle) (hx0 i_out)
        apply hnotFP
        exact mem_filter.mpr ⟨mem_univ _, Classical.choose hgood_ne, i_out, hval, hxi0⟩
      exact (mem_filter.mp hseed).2 ⟨i_out, hrec_eq.trans hval, hi_pos⟩
  have hunion : (dens (badIso ∪ badFP) : ℝ) ≤ (dens badIso : ℝ) + (dens badFP : ℝ) := by
    rw [Finset.nnratCast_dens, Finset.nnratCast_dens, Finset.nnratCast_dens, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le badIso badFP)
      (Nat.cast_nonneg _)
  have hle_u : (dens (Finset.univ.filter fun seed : L0SamplerSeed B R_rep q =>
      ¬∃ i : Fin N, l0SamplerRecover N seed.2 (l0SamplerEval seed x) = some i ∧ 0 < x i) : ℝ) ≤
      (dens (badIso ∪ badFP) : ℝ) := by exact_mod_cast dens_le_dens hsub
  linarith

end L0Sampler

/-! ### Count-Min Backed `L`-Sparse Turnstile Recovery Sketch (Section 6.2) -/

section CountMinSparseRecovery

/-- State of a Count-Min sparse recovery table with `D` rows, `2 ^ w` columns, and linear 1-sparse
cells `SlotState q`. -/
abbrev CMSparseState (D w q : ℕ) : Type :=
  Fin D → Fin (2 ^ w) → SlotState q

/-- Seed of a Count-Min sparse recovery table: `D` independent `Cslib.DataStructure.CountMin`
linear hashes (`Fin w → BitString B`) plus polynomial fingerprint `r : ZMod q`. -/
abbrev CMSparseSeed (B D w q : ℕ) : Type :=
  (Fin D → Fin w → Cslib.BitString B) × ZMod q

/-- Zero Count-Min sparse recovery state. -/
def cmSparseZero (D w q : ℕ) : CMSparseState D w q :=
  fun _ _ => slotZero q

/-- Linear turnstile update of a Count-Min sparse recovery table. -/
def cmSparseStep {N B D w q : ℕ} (seed : CMSparseSeed B D w q)
    (st : CMSparseState D w q) (sgn : ℤ) (i : Fin N) : CMSparseState D w q :=
  fun d col =>
    if indexedHash (seed.1 d) (finToBitString B i) = col then
      slotAdd seed.2 (st d col) sgn i
    else st d col

/-- Exact Count-Min sparse recovery table induced by net frequency vector `x : Fin N → ℤ`. -/
def cmSparseEval {N B D w q : ℕ} (seed : CMSparseSeed B D w q) (x : Fin N → ℤ) :
    CMSparseState D w q :=
  fun d col =>
    slotEval seed.2 x (Finset.univ.filter fun i : Fin N =>
      indexedHash (seed.1 d) (finToBitString B i) = col)

theorem cmSparseEval_apply {N B D w q : ℕ} (seed : CMSparseSeed B D w q) (x : Fin N → ℤ)
    (d : Fin D) (col : Fin (2 ^ w)) :
    cmSparseEval seed x d col =
      slotEval seed.2 x (Finset.univ.filter fun i : Fin N =>
        indexedHash (seed.1 d) (finToBitString B i) = col) := by rfl

/-- Recover all coordinates identified by `slotTest` across all `D * 2 ^ w` cells of a Count-Min
sparse recovery table. -/
def cmSparseRecover (N : ℕ) {D w q : ℕ} (r : ZMod q) (st : CMSparseState D w q) :
    Finset (Fin N) :=
  ((Finset.univ : Finset (Fin D × Fin (2 ^ w))).biUnion fun p =>
    match slotTest N r (st p.1 p.2) with
    | some i => {i}
    | none => ∅)

/-- Linear fold invariant for `cmSparseStep`. -/
theorem foldl_cmSparseStep_eq_eval {N B D w q : ℕ} (seed : CMSparseSeed B D w q)
    (u : List (ℤ × Fin N)) :
    u.foldl (fun st p => cmSparseStep seed st p.1 p.2) (cmSparseZero D w q) =
      cmSparseEval seed (fun i => (u.map fun p => if p.2 = i then p.1 else 0).sum) := by
  induction u using List.reverseRecOn with
  | nil =>
    funext d col
    simp [cmSparseZero, cmSparseEval, slotZero, slotEval]
  | append_singleton xs p ih =>
    rcases p with ⟨sgn, idx⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    funext d col
    simp only [cmSparseStep, cmSparseEval, slotAdd, slotEval, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    set W := Finset.univ.filter fun i : Fin N =>
      indexedHash (seed.1 d) (finToBitString B i) = col
    have hsum1 : ∑ i ∈ W, ((xs.map fun q => if q.2 = i then q.1 else 0).sum +
        if idx = i then sgn else 0) =
        (∑ i ∈ W, (xs.map fun q => if q.2 = i then q.1 else 0).sum) +
          if idx ∈ W then sgn else 0 := by
      rw [sum_add_distrib, sum_ite_eq]
    have hsum2 : ∑ i ∈ W, ((xs.map fun q => if q.2 = i then q.1 else 0).sum +
        if idx = i then sgn else 0) * (i.val : ℤ) =
        (∑ i ∈ W, (xs.map fun q => if q.2 = i then q.1 else 0).sum * (i.val : ℤ)) +
          if idx ∈ W then sgn * (idx.val : ℤ) else 0 := by
      have hrew : ∀ i ∈ W, ((xs.map fun q => if q.2 = i then q.1 else 0).sum +
          if idx = i then sgn else 0) * (i.val : ℤ) =
          (xs.map fun q => if q.2 = i then q.1 else 0).sum * (i.val : ℤ) +
            if idx = i then sgn * (i.val : ℤ) else 0 := fun i _ => by split_ifs <;> ring
      rw [sum_congr rfl hrew, sum_add_distrib, sum_ite_eq]
    have hsum3 : ∑ i ∈ W, ((((xs.map fun q => if q.2 = i then q.1 else 0).sum +
        if idx = i then sgn else 0) : ℤ) : ZMod q) * seed.2 ^ i.val =
        (∑ i ∈ W, (((xs.map fun q => if q.2 = i then q.1 else 0).sum : ℤ) : ZMod q) *
          seed.2 ^ i.val) +
          if idx ∈ W then (sgn : ZMod q) * seed.2 ^ idx.val else 0 := by
      have hrew : ∀ i ∈ W, ((((xs.map fun q => if q.2 = i then q.1 else 0).sum +
          if idx = i then sgn else 0) : ℤ) : ZMod q) * seed.2 ^ i.val =
          (((xs.map fun q => if q.2 = i then q.1 else 0).sum : ℤ) : ZMod q) * seed.2 ^ i.val +
            if idx = i then (sgn : ZMod q) * seed.2 ^ i.val else 0 := fun i _ => by
        split_ifs <;> simp [add_mul]
      rw [sum_congr rfl hrew, sum_add_distrib, sum_ite_eq]
    have hmem : idx ∈ W ↔ indexedHash (seed.1 d) (finToBitString B idx) = col := by simp [W]
    by_cases h0 : indexedHash (seed.1 d) (finToBitString B idx) = col
    · have hW : idx ∈ W := hmem.mpr h0
      rw [ite_eq_left h0, hsum1, hsum2, hsum3, ite_eq_left hW, ite_eq_left hW, ite_eq_left hW]
    · have hW : idx ∉ W := fun h => h0 (hmem.mp h)
      rw [ite_eq_right h0, hsum1, hsum2, hsum3, ite_eq_right hW, ite_eq_right hW, ite_eq_right hW,
        add_zero, add_zero, add_zero]

/-- **Count-Min `L`-sparse exact recovery (`main.tex:680-681`)**: whenever the active support
`S = {i | 0 < x i}` has size at most `L`, `4 * L ≤ 2 ^ w`, `q` is prime with `∑ x < q`, and
`N ≤ 2 ^ B`, `cmSparseRecover` recovers the exact support `S` except for at most an
`L * (1 / 4) ^ D + D * 2 ^ w * N / q` fraction of seeds. -/
theorem cmSparseRecover_exact_error_le {N B D w q L : ℕ} [Fact (Nat.Prime q)]
    (hNB : N ≤ 2 ^ B) (hw : 4 * L ≤ 2 ^ w) {x : Fin N → ℤ} (hx0 : ∀ i, 0 ≤ x i)
    (hsum_lt : ∑ i : Fin N, x i < (q : ℤ))
    (hsparse : (Finset.univ.filter fun i : Fin N => 0 < x i).card ≤ L) :
    (dens (Finset.univ.filter fun seed : CMSparseSeed B D w q =>
      cmSparseRecover N seed.2 (cmSparseEval seed x) ≠
        Finset.univ.filter fun i : Fin N => 0 < x i) : ℝ) ≤
      (L : ℝ) * (1 / 4 : ℝ) ^ D + ((D * 2 ^ w * N : ℕ) : ℝ) / q := by
  classical
  set S : Finset (Fin N) := Finset.univ.filter fun i => 0 < x i
  have h2u := isTwoUniversal_indexedHash B w
  have hcoll_pair : ∀ (u v : Fin N), u ≠ v →
      (dens (Finset.univ.filter fun row : Fin w → Cslib.BitString B =>
        indexedHash row (finToBitString B u) = indexedHash row (finToBitString B v)) : ℝ) ≤
        (1 : ℝ) / (2 ^ w : ℕ) := by
    intro u v huv
    have hne : finToBitString B u ≠ finToBitString B v := fun h =>
      huv (finToBitString_injective B hNB h)
    have h := h2u (finToBitString B u) (finToBitString B v) hne
    rw [Fintype.card_fin] at h
    have hbridge := PMF.toOuterMeasure_uniformOfFintype_toReal
      {row : Fin w → Cslib.BitString B |
        indexedHash row (finToBitString B u) = indexedHash row (finToBitString B v)}
    rw [Finset.nnratCast_dens]
    have hfil_eq : (Finset.univ.filter fun row : Fin w → Cslib.BitString B =>
        indexedHash row (finToBitString B u) = indexedHash row (finToBitString B v)) =
        Finset.univ.filter fun row : Fin w → Cslib.BitString B =>
          row ∈ {row | indexedHash row (finToBitString B u) =
            indexedHash row (finToBitString B v)} := by ext row; simp
    rw [hfil_eq, ← hbridge]
    have hle : ((PMF.uniformOfFintype (Fin w → Cslib.BitString B)).toOuterMeasure
        {row | indexedHash row (finToBitString B u) =
          indexedHash row (finToBitString B v)}).toReal ≤
        ((1 : ENNReal) / (2 ^ w : ℕ)).toReal :=
      ENNReal.toReal_mono (by simp) (by simpa [one_div] using h)
    simpa [ENNReal.toReal_div] using hle
  have hcoll_one (u : Fin N) (hu : u ∈ S) :
      (dens (Finset.univ.filter fun row : Fin w → Cslib.BitString B =>
        ∃ v ∈ S.erase u, indexedHash row (finToBitString B v) =
          indexedHash row (finToBitString B u)) : ℝ) ≤ 1 / 4 := by
    let badV (v : Fin N) : Finset (Fin w → Cslib.BitString B) :=
      Finset.univ.filter fun row =>
        indexedHash row (finToBitString B u) = indexedHash row (finToBitString B v)
    have hsub : (Finset.univ.filter fun row : Fin w → Cslib.BitString B =>
        ∃ v ∈ S.erase u, indexedHash row (finToBitString B v) =
          indexedHash row (finToBitString B u)) ⊆ (S.erase u).biUnion badV := by
      intro row hrow
      obtain ⟨v, hv, hEq⟩ := (mem_filter.mp hrow).2
      exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ _, hEq.symm⟩⟩
    have hden_u : (dens ((S.erase u).biUnion badV) : ℝ) ≤ ∑ v ∈ S.erase u, (dens (badV v) : ℝ) := by
      rw [Finset.nnratCast_dens]
      have h1 : (((S.erase u).biUnion badV).card : ℝ) ≤ ∑ v ∈ S.erase u, ((badV v).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      calc (((S.erase u).biUnion badV).card : ℝ) / Fintype.card (Fin w → Cslib.BitString B)
          ≤ (∑ v ∈ S.erase u, ((badV v).card : ℝ)) / Fintype.card (Fin w → Cslib.BitString B) :=
            div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = ∑ v ∈ S.erase u, (dens (badV v) : ℝ) := by
            rw [sum_div]; exact sum_congr rfl fun _ _ => (Finset.nnratCast_dens _).symm
    have hle_sum : ∑ v ∈ S.erase u, (dens (badV v) : ℝ) ≤
        ((S.erase u).card : ℝ) * ((1 : ℝ) / (2 ^ w : ℕ)) := by
      calc ∑ v ∈ S.erase u, (dens (badV v) : ℝ)
          ≤ ∑ _v ∈ S.erase u, ((1 : ℝ) / (2 ^ w : ℕ)) :=
            sum_le_sum fun v hv => hcoll_pair u v (ne_of_mem_erase hv).symm
        _ = ((S.erase u).card : ℝ) * ((1 : ℝ) / (2 ^ w : ℕ)) := by simp
    have hcard_er : ((S.erase u).card : ℝ) ≤ L := by
      exact_mod_cast (card_erase_le.trans hsparse)
    have h2w_pos : (0 : ℝ) < (2 ^ w : ℕ) := by positivity
    have hhwR : 4 * (L : ℝ) ≤ (2 ^ w : ℕ) := by exact_mod_cast hw
    have hfinal : ((S.erase u).card : ℝ) * ((1 : ℝ) / (2 ^ w : ℕ)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ h2w_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    exact ((NNRat.cast_le.mpr (dens_le_dens hsub)).trans hden_u).trans (hle_sum.trans hfinal)
  let missU (u : Fin N) : Finset (CMSparseSeed B D w q) :=
    (Fintype.piFinset fun _ : Fin D => Finset.univ.filter fun row : Fin w → Cslib.BitString B =>
      ∃ v ∈ S.erase u, indexedHash row (finToBitString B v) =
        indexedHash row (finToBitString B u)) ×ˢ (Finset.univ : Finset (ZMod q))
  have hmissU (u : Fin N) (hu : u ∈ S) : (dens (missU u) : ℝ) ≤ (1 / 4 : ℝ) ^ D := by
    let badRow : Finset (Fin w → Cslib.BitString B) := Finset.univ.filter fun row =>
      ∃ v ∈ S.erase u, indexedHash row (finToBitString B v) =
        indexedHash row (finToBitString B u)
    rw [Finset.nnratCast_dens]
    have hcard_m : (missU u).card = badRow.card ^ D * Fintype.card (ZMod q) := by
      simp [missU, badRow, card_product, Fintype.card_piFinset, prod_const, card_univ,
        Fintype.card_fin]
    have hcard_s : Fintype.card (CMSparseSeed B D w q) =
        Fintype.card (Fin w → Cslib.BitString B) ^ D * Fintype.card (ZMod q) := by
      change Fintype.card ((Fin D → Fin w → Cslib.BitString B) × ZMod q) = _
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [hcard_m, hcard_s]
    have hqpos : (0 : ℝ) < Fintype.card (ZMod q) := Nat.cast_pos.mpr Fintype.card_pos
    have hrew : ((badRow.card ^ D * Fintype.card (ZMod q) : ℕ) : ℝ) /
        ((Fintype.card (Fin w → Cslib.BitString B) ^ D * Fintype.card (ZMod q) : ℕ) : ℝ) =
        ((badRow.card : ℝ) / Fintype.card (Fin w → Cslib.BitString B)) ^ D := by
      push_cast; rw [div_pow, mul_div_mul_right _ _ hqpos.ne']
    rw [hrew]
    have h1 := hcoll_one u hu
    rw [Finset.nnratCast_dens] at h1
    exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h1 D
  let badMiss : Finset (CMSparseSeed B D w q) := S.biUnion missU
  have hbadMiss : (dens badMiss : ℝ) ≤ (L : ℝ) * (1 / 4 : ℝ) ^ D := by
    have hden_u : (dens badMiss : ℝ) ≤ ∑ u ∈ S, (dens (missU u) : ℝ) := by
      rw [Finset.nnratCast_dens]
      have h1 : (badMiss.card : ℝ) ≤ ∑ u ∈ S, ((missU u).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      calc (badMiss.card : ℝ) / Fintype.card (CMSparseSeed B D w q)
          ≤ (∑ u ∈ S, ((missU u).card : ℝ)) / Fintype.card (CMSparseSeed B D w q) :=
            div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = ∑ u ∈ S, (dens (missU u) : ℝ) := by
            rw [sum_div]; exact sum_congr rfl fun _ _ => (Finset.nnratCast_dens _).symm
    calc (dens badMiss : ℝ) ≤ ∑ u ∈ S, (dens (missU u) : ℝ) := hden_u
      _ ≤ ∑ _u ∈ S, (1 / 4 : ℝ) ^ D := sum_le_sum hmissU
      _ = (S.card : ℝ) * (1 / 4 : ℝ) ^ D := by simp
      _ ≤ (L : ℝ) * (1 / 4 : ℝ) ^ D :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hsparse) (by positivity)
  let badFP : Finset (CMSparseSeed B D w q) :=
    Finset.univ.filter fun seed =>
      ∃ p : Fin D × Fin (2 ^ w), ∃ i₀ : Fin N,
        slotTest N seed.2 (cmSparseEval seed x p.1 p.2) = some i₀ ∧ x i₀ = 0
  have hbadFP : (dens badFP : ℝ) ≤ ((D * 2 ^ w * N : ℕ) : ℝ) / q := by
    have hcard_fp : badFP.card ≤
        Fintype.card (Fin D → Fin w → Cslib.BitString B) * (D * 2 ^ w * N) := by
      have hsum_eq : badFP.card = ∑ hs : Fin D → Fin w → Cslib.BitString B,
          (Finset.univ.filter fun r : ZMod q =>
            ∃ p : Fin D × Fin (2 ^ w), ∃ i₀ : Fin N,
              slotTest N r (cmSparseEval (hs, r) x p.1 p.2) = some i₀ ∧ x i₀ = 0).card := by
        rw [card_filter, Fintype.sum_prod_type]
        simp_rw [card_filter]
      rw [hsum_eq]
      calc ∑ hs : Fin D → Fin w → Cslib.BitString B, _
          ≤ ∑ _hs : Fin D → Fin w → Cslib.BitString B, (D * 2 ^ w * N) := by
            refine sum_le_sum fun hs _ => ?_
            have hsub : (Finset.univ.filter fun r : ZMod q =>
                ∃ p : Fin D × Fin (2 ^ w), ∃ i₀ : Fin N,
                  slotTest N r (cmSparseEval (hs, r) x p.1 p.2) = some i₀ ∧ x i₀ = 0) ⊆
                (Finset.univ : Finset (Fin D × Fin (2 ^ w))).biUnion fun p =>
                  Finset.univ.filter fun r : ZMod q =>
                    ∃ i₀ : Fin N, slotTest N r (cmSparseEval (hs, r) x p.1 p.2) = some i₀ ∧
                      x i₀ = 0 := by
              intro r hr
              obtain ⟨p, i₀, htest, hxi0⟩ := (mem_filter.mp hr).2
              exact mem_biUnion.mpr ⟨p, mem_univ p, mem_filter.mpr ⟨mem_univ r, i₀, htest, hxi0⟩⟩
            calc _ ≤ ((Finset.univ : Finset (Fin D × Fin (2 ^ w))).biUnion _).card :=
                  card_le_card hsub
              _ ≤ ∑ p : Fin D × Fin (2 ^ w), _ := card_biUnion_le
              _ ≤ ∑ _p : Fin D × Fin (2 ^ w), N := by
                  refine sum_le_sum fun p _ => ?_
                  set W := Finset.univ.filter fun i : Fin N =>
                    indexedHash (hs p.1) (finToBitString B i) = p.2
                  have hWsum : ∑ i ∈ W, x i < (q : ℤ) :=
                    lt_of_le_of_lt (sum_le_univ_sum_of_nonneg hx0) hsum_lt
                  exact slotTest_false_positive_card_le (W := W) hWsum
              _ = D * 2 ^ w * N := by simp [Fintype.card_prod, Fintype.card_fin]
        _ = Fintype.card (Fin D → Fin w → Cslib.BitString B) * (D * 2 ^ w * N) := by
            rw [sum_const, smul_eq_mul, card_univ]
    rw [Finset.nnratCast_dens, Fintype.card_prod, ZMod.card]
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
    have hHpos : (0 : ℝ) < Fintype.card (Fin D → Fin w → Cslib.BitString B) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hHpos hqpos) hqpos]
    have hcardR : (badFP.card : ℝ) ≤
        (Fintype.card (Fin D → Fin w → Cslib.BitString B) : ℝ) * ((D * 2 ^ w * N : ℕ) : ℝ) := by
      exact_mod_cast hcard_fp
    nlinarith
  have hsub : (Finset.univ.filter fun seed : CMSparseSeed B D w q =>
      cmSparseRecover N seed.2 (cmSparseEval seed x) ≠ S) ⊆ badMiss ∪ badFP := by
    intro seed hseed
    by_contra hnot
    rw [mem_union, not_or] at hnot
    obtain ⟨hnotMiss, hnotFP⟩ := hnot
    apply (mem_filter.mp hseed).2
    ext u
    constructor
    · intro hu
      obtain ⟨p, _, hup⟩ := mem_biUnion.mp hu
      cases htest : slotTest N seed.2 (cmSparseEval seed x p.1 p.2) with
      | none => simp [htest] at hup
      | some i₀ =>
        rw [htest, mem_singleton] at hup
        subst hup
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra hle
        have hxi0 : x u = 0 := le_antisymm (not_lt.mp hle) (hx0 u)
        exact hnotFP (mem_filter.mpr ⟨mem_univ _, p, u, htest, hxi0⟩)
    · intro huS
      have hnot_u : seed ∉ missU u := fun hm => hnotMiss (mem_biUnion.mpr ⟨u, huS, hm⟩)
      have hex_d : ∃ d : Fin D, ¬∃ v ∈ S.erase u,
          indexedHash (seed.1 d) (finToBitString B v) =
            indexedHash (seed.1 d) (finToBitString B u) := by
        by_contra hall
        push Not at hall
        exact hnot_u (mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun d =>
          mem_filter.mpr ⟨mem_univ _, hall d⟩, mem_univ _⟩)
      obtain ⟨d, hd⟩ := hex_d
      let col := indexedHash (seed.1 d) (finToBitString B u)
      set W := Finset.univ.filter fun i : Fin N => indexedHash (seed.1 d) (finToBitString B i) = col
      have hW_fil : W.filter (fun i => 0 < x i) = {u} := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_singleton, W, col]
        constructor
        · rintro ⟨hEq, hvpos⟩
          by_contra hne
          exact hd ⟨v, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hvpos⟩⟩, hEq⟩
        · rintro rfl
          exact ⟨rfl, (mem_filter.mp huS).2⟩
      have htest := slotTest_singleton seed.2 hx0 hW_fil
      refine mem_biUnion.mpr ⟨(d, col), mem_univ _, ?_⟩
      change u ∈ match slotTest N seed.2 (cmSparseEval seed x d col) with
        | some i => ({i} : Finset (Fin N))
        | none => ∅
      rw [show cmSparseEval seed x d col = slotEval seed.2 x W from rfl, htest]
      exact mem_singleton_self u
  have hunion : (dens (badMiss ∪ badFP) : ℝ) ≤ (dens badMiss : ℝ) + (dens badFP : ℝ) := by
    rw [Finset.nnratCast_dens, Finset.nnratCast_dens, Finset.nnratCast_dens, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le badMiss badFP)
      (Nat.cast_nonneg _)
  have hle_u : (dens (Finset.univ.filter fun seed : CMSparseSeed B D w q =>
      cmSparseRecover N seed.2 (cmSparseEval seed x) ≠ S) : ℝ) ≤
      (dens (badMiss ∪ badFP) : ℝ) := by exact_mod_cast dens_le_dens hsub
  linarith

/-- **False-positive freedom of `cmSparseRecover` for arbitrary (possibly dense) nonnegative
vectors**: if `0 ≤ x` and `∑ i, x i < q` with `q` prime, then `cmSparseRecover` outputs a subset
of the true support `{i | 0 < x i}` except for at most a `(D * 2 ^ w * N) / q` fraction of seeds
(no sparsity bound on `x` is required). -/
theorem cmSparseRecover_subset_supp_error_le {N B D w q : ℕ} [Fact (Nat.Prime q)]
    {x : Fin N → ℤ} (hx0 : ∀ i, 0 ≤ x i) (hsum_lt : ∑ i : Fin N, x i < (q : ℤ)) :
    (dens (Finset.univ.filter fun seed : CMSparseSeed B D w q =>
      ¬cmSparseRecover N seed.2 (cmSparseEval seed x) ⊆
        Finset.univ.filter fun i : Fin N => 0 < x i) : ℝ) ≤
      ((D * 2 ^ w * N : ℕ) : ℝ) / q := by
  classical
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  let badFP : Finset (CMSparseSeed B D w q) := Finset.univ.filter fun seed =>
    ∃ d : Fin D, ∃ col : Fin (2 ^ w), ∃ i : Fin N,
      slotTest N seed.2 (cmSparseEval seed x d col) = some i ∧ x i = 0
  have hsub : (Finset.univ.filter fun seed : CMSparseSeed B D w q =>
      ¬cmSparseRecover N seed.2 (cmSparseEval seed x) ⊆
        Finset.univ.filter fun i : Fin N => 0 < x i) ⊆ badFP := by
    intro seed hseed
    have hnot := (mem_filter.mp hseed).2
    rw [Finset.subset_iff] at hnot
    push Not at hnot
    obtain ⟨i, hiRec, hiNot⟩ := hnot
    have hxi0 : x i = 0 := by
      have hle : x i ≤ 0 := not_lt.mp fun hp => hiNot (mem_filter.mpr ⟨mem_univ _, hp⟩)
      linarith [hx0 i]
    obtain ⟨⟨d, col⟩, _, him⟩ := mem_biUnion.mp hiRec
    cases ht : slotTest N seed.2 (cmSparseEval seed x d col) with
    | none => rw [ht] at him; simp at him
    | some j =>
      rw [ht, mem_singleton] at him
      exact mem_filter.mpr ⟨mem_univ _, d, col, i, him ▸ ht, hxi0⟩
  have hper (hs : Fin D → Fin w → Cslib.BitString B) :
      (Finset.univ.filter fun r : ZMod q =>
        ∃ d : Fin D, ∃ col : Fin (2 ^ w), ∃ i : Fin N,
          slotTest N r (cmSparseEval (hs, r) x d col) = some i ∧ x i = 0).card ≤
        D * 2 ^ w * N := by
    have hsubR : (Finset.univ.filter fun r : ZMod q =>
        ∃ d : Fin D, ∃ col : Fin (2 ^ w), ∃ i : Fin N,
          slotTest N r (cmSparseEval (hs, r) x d col) = some i ∧ x i = 0) ⊆
        (Finset.univ : Finset (Fin D × Fin (2 ^ w))).biUnion fun p =>
          Finset.univ.filter fun r : ZMod q =>
            ∃ i : Fin N, slotTest N r (slotEval r x (Finset.univ.filter fun j : Fin N =>
              indexedHash (hs p.1) (finToBitString B j) = p.2)) = some i ∧ x i = 0 := by
      intro r hr
      obtain ⟨d, col, i, htest, hxi⟩ := (mem_filter.mp hr).2
      exact mem_biUnion.mpr ⟨(d, col), mem_univ _, mem_filter.mpr ⟨mem_univ _, i, htest, hxi⟩⟩
    calc _ ≤ _ := card_le_card hsubR
      _ ≤ ∑ p : Fin D × Fin (2 ^ w), (Finset.univ.filter fun r : ZMod q =>
            ∃ i : Fin N, slotTest N r (slotEval r x (Finset.univ.filter fun j : Fin N =>
              indexedHash (hs p.1) (finToBitString B j) = p.2)) = some i ∧ x i = 0).card :=
          card_biUnion_le
      _ ≤ ∑ _p : Fin D × Fin (2 ^ w), N := by
          refine sum_le_sum fun p _ => slotTest_false_positive_card_le ?_
          have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin N =>
              indexedHash (hs p.1) (finToBitString B j) = p.2), x j ≤ ∑ j : Fin N, x j :=
            sum_le_univ_sum_of_nonneg hx0
          linarith
      _ = D * 2 ^ w * N := by simp [Fintype.card_prod, Fintype.card_fin]
  have hfp_card : badFP.card ≤
      Fintype.card (Fin D → Fin w → Cslib.BitString B) * (D * 2 ^ w * N) := by
    have hsum : badFP.card = ∑ hs : Fin D → Fin w → Cslib.BitString B,
        (Finset.univ.filter fun r : ZMod q =>
          ∃ d : Fin D, ∃ col : Fin (2 ^ w), ∃ i : Fin N,
            slotTest N r (cmSparseEval (hs, r) x d col) = some i ∧ x i = 0).card := by
      rw [card_filter, Fintype.sum_prod_type]; simp_rw [card_filter]
    rw [hsum]
    calc _ ≤ ∑ _hs : Fin D → Fin w → Cslib.BitString B, (D * 2 ^ w * N) :=
          sum_le_sum fun hs _ => hper hs
      _ = _ := by simp
  have hcard_tot : Fintype.card (CMSparseSeed B D w q) =
      Fintype.card (Fin D → Fin w → Cslib.BitString B) * q := by
    change Fintype.card ((Fin D → Fin w → Cslib.BitString B) × ZMod q) = _
    rw [Fintype.card_prod, ZMod.card]
  have hHpos : (0 : ℝ) < Fintype.card (Fin D → Fin w → Cslib.BitString B) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hle1 : (dens (Finset.univ.filter fun seed : CMSparseSeed B D w q =>
      ¬cmSparseRecover N seed.2 (cmSparseEval seed x) ⊆
        Finset.univ.filter fun i : Fin N => 0 < x i) : ℝ) ≤ (dens badFP : ℝ) := by
    exact_mod_cast dens_le_dens hsub
  refine hle1.trans ?_
  rw [Finset.nnratCast_dens, hcard_tot, Nat.cast_mul, div_le_div_iff₀ (mul_pos hHpos hqpos) hqpos]
  have hfpR : (badFP.card : ℝ) ≤
      Fintype.card (Fin D → Fin w → Cslib.BitString B) * ((D * 2 ^ w * N : ℕ) : ℝ) := by
    exact_mod_cast hfp_card
  nlinarith

end CountMinSparseRecovery

end

end Papers.arxiv_2102_08476
