module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Gordon, Kevin Shu, "On the
   computational equivalence of co-NP refutations of a matrix being a P-matrix",
   arXiv:2110.05644, https://arxiv.org/abs/2110.05644. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05644.PolyTimeLinearAlgebra
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-time certificates and common-denominator bounds (`arXiv:2110.05644`)

Certifies multi-tape Turing machine polynomial-time computability
(`Turing.MultiTapeTM.ComputableInPolyTime`) for every linear algebra primitive in
`PolyTimeLinearAlgebra.lean`, and proves uniform common-denominator and integer-adjugate
encoding-length bounds for the iterative reductions of `arXiv:2110.05644`.

## Main results

* `ComputableInPolyTime` certificates (`@[fun_prop]`) for `principalSubtable`,
  `complementaryTable`, `clearDenoms`, `ratDetIntSign`, `principalMinorSign`, `ratSolveVec`,
  `ratKernelVec`, `ratSumList`, `ratAbsSumList`, `ratListMulVec`, `ratSignConjugate`,
  `ratMatrixBitSize`, `nondegVecList`, `ratSchurComplementTable`, `ratSchurVecList`.
* `HasCommonDenBound`, `length_encList_encRat_of_commonDen`, `hasCommonDenBound_init`,
  `ratTable_global_integer_lift`, `principalSubmatrix_inv_single_common_den`: uniform
  common-denominator bounds preventing bit-length blowup across iterative reductions.
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime
open scoped IntTable RatTable LinearSystemInput LinearSolveResult

private theorem getD_map_range' {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-! ### Polynomial-time computability certificates (`ComputableInPolyTime`) -/

section PolyTimePrimitives

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  LinearSystemInput.enc LinearSolveResult.enc

/-- Convert a bitstring mask from `encList encBool` to `encBits`. -/
theorem mask_of_encList {α : Type} {encIn : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f encIn (encList encBool)) :
    ComputableInPolyTime f encIn encBits :=
  (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hf

/-- Convert a bitstring mask from `encBits` to `encList encBool`. -/
theorem mask_to_encList {α : Type} {encIn : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime f encIn (encList encBool) :=
  (Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hf

/-- Extracting entry `(i, j)` of a `RatTable` is computable in polynomial time. -/
@[fun_prop]
theorem ratTable_entry_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {i j : α → ℕ}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun a ↦ (M a).entry (i a) (j a)) encIn encRat := by
  have hbase : ComputableInPolyTime (fun p : (RatTable × ℕ) × ℕ ↦ p.1.1.entry p.1.2 p.2)
      (encPair (encPair RatTable.enc encUnary) encUnary) encRat := by
    unfold Cslib.RowTable.entry
    fun_prop
  exact hbase.comp ((hM.prod hi).prod hj)

/-- `selectedIndices` is computable in polynomial time. -/
@[fun_prop]
theorem selectedIndices_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {mask : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime mask encIn encBits) :
    ComputableInPolyTime (fun a ↦ selectedIndices (n a) (mask a)) encIn (encList encUnary) := by
  have hbase : ComputableInPolyTime (fun p : ℕ × List Bool ↦ selectedIndices p.1 p.2)
      (encPair encUnary encBits) (encList encUnary) :=
    filterWithInput (unary_range' (fst _ _)) (by fun_prop)
  exact hbase.comp (hn.prod hm)

/-- `maskNorm` is computable in polynomial time. -/
@[fun_prop]
theorem maskNorm_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {mask : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime mask encIn encBits) :
    ComputableInPolyTime (fun a ↦ maskNorm (n a) (mask a)) encIn encBits :=
  mask_of_encList (mapWithInput (unary_range' hn) (by fun_prop))

/-- `maskErase` is computable in polynomial time. -/
@[fun_prop]
theorem maskErase_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {mask : α → List Bool} {k : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime mask encIn encBits)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a ↦ maskErase (n a) (mask a) (k a)) encIn encBits :=
  mask_of_encList (mapWithInput (unary_range' hn) (by fun_prop))

/-- `maskFlip` is computable in polynomial time. -/
@[fun_prop]
theorem maskFlip_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {mask : α → List Bool} {k : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime mask encIn encBits)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a ↦ maskFlip (n a) (mask a) (k a)) encIn encBits :=
  mask_of_encList (mapWithInput (unary_range' hn) (by fun_prop))

/-- `maskSymmDiff` is computable in polynomial time. -/
@[fun_prop]
theorem maskSymmDiff_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {m₁ m₂ : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (h₁ : ComputableInPolyTime m₁ encIn encBits)
    (h₂ : ComputableInPolyTime m₂ encIn encBits) :
    ComputableInPolyTime (fun a ↦ maskSymmDiff (n a) (m₁ a) (m₂ a)) encIn encBits :=
  mask_of_encList (mapWithInput (unary_range' hn) (by fun_prop))

/-- `maskUnion` is computable in polynomial time. -/
@[fun_prop]
theorem maskUnion_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {m₁ m₂ : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (h₁ : ComputableInPolyTime m₁ encIn encBits)
    (h₂ : ComputableInPolyTime m₂ encIn encBits) :
    ComputableInPolyTime (fun a ↦ maskUnion (n a) (m₁ a) (m₂ a)) encIn encBits :=
  mask_of_encList (mapWithInput (unary_range' hn) (by fun_prop))

/-- `maskInter` is computable in polynomial time. -/
@[fun_prop]
theorem maskInter_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {m₁ m₂ : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (h₁ : ComputableInPolyTime m₁ encIn encBits)
    (h₂ : ComputableInPolyTime m₂ encIn encBits) :
    ComputableInPolyTime (fun a ↦ maskInter (n a) (m₁ a) (m₂ a)) encIn encBits :=
  mask_of_encList (mapWithInput (unary_range' hn) (by fun_prop))

/-- `maskNot` is computable in polynomial time. -/
@[fun_prop]
theorem maskNot_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {mask : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime mask encIn encBits) :
    ComputableInPolyTime (fun a ↦ maskNot (n a) (mask a)) encIn encBits :=
  mask_of_encList (mapWithInput (unary_range' hn) (by fun_prop))

/-- `maskPosSupp` is computable in polynomial time. -/
@[fun_prop]
theorem maskPosSupp_poly {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {x : α → List ℚ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hx : ComputableInPolyTime x encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ maskPosSupp (n a) (x a)) encIn encBits :=
  mask_of_encList (mapWithInput (unary_range' hn) (by fun_prop))

/-- `unitList` is computable in polynomial time. -/
@[fun_prop]
theorem unitList_poly {α : Type} {encIn : α ↪ List Bool}
    {n k : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a ↦ unitList (n a) (k a)) encIn (encList encRat) :=
  mapWithInput (unary_range' hn) (by fun_prop)

/-- `principalSubtable` is computable in polynomial time. -/
@[fun_prop]
theorem principalSubtable_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {mask : α → List Bool}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hm : ComputableInPolyTime mask encIn encBits) :
    ComputableInPolyTime (fun a ↦ principalSubtable (M a) (mask a)) encIn RatTable.enc := by
  have hbase : ComputableInPolyTime (fun p : RatTable × List Bool ↦ principalSubtable p.1 p.2)
      (encPair RatTable.enc encBits) RatTable.enc := by
    have hrows : ComputableInPolyTime
        (fun p : RatTable × List Bool ↦
          let idxs := selectedIndices p.1.numRows p.2
          idxs.map fun r ↦ idxs.map fun c ↦ p.1.entry r c)
        (encPair RatTable.enc encBits) (encList (encList encRat)) :=
      mapWithInput (by fun_prop) (mapWithInput (by fun_prop) (by fun_prop))
    change ComputableInPolyTime
      (fun p : RatTable × List Bool ↦
        let idxs := selectedIndices p.1.numRows p.2
        ⟨idxs.length, idxs.length, idxs.map fun r ↦ idxs.map fun c ↦ p.1.entry r c⟩)
      (encPair RatTable.enc encBits) RatTable.enc
    fun_prop
  exact hbase.comp (hM.prod hm)

/-- `complementaryTable` is computable in polynomial time. -/
@[fun_prop]
theorem complementaryTable_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {mask : α → List Bool}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hm : ComputableInPolyTime mask encIn encBits) :
    ComputableInPolyTime (fun a ↦ complementaryTable (M a) (mask a)) encIn RatTable.enc := by
  have hbase : ComputableInPolyTime (fun p : RatTable × List Bool ↦ complementaryTable p.1 p.2)
      (encPair RatTable.enc encBits) RatTable.enc := by
    let encQ := encPair (encPair (encPair RatTable.enc encBits) encUnary) encUnary
    have hM' : ComputableInPolyTime (fun q : ((RatTable × List Bool) × ℕ) × ℕ ↦ q.1.1.1)
        encQ RatTable.enc :=
      (fst RatTable.enc encBits).comp ((fst (encPair RatTable.enc encBits) encUnary).comp
        (fst (encPair (encPair RatTable.enc encBits) encUnary) encUnary))
    have hm' : ComputableInPolyTime (fun q : ((RatTable × List Bool) × ℕ) × ℕ ↦ q.1.1.2)
        encQ encBits :=
      (snd RatTable.enc encBits).comp ((fst (encPair RatTable.enc encBits) encUnary).comp
        (fst (encPair (encPair RatTable.enc encBits) encUnary) encUnary))
    have hr' : ComputableInPolyTime (fun q : ((RatTable × List Bool) × ℕ) × ℕ ↦ q.1.2)
        encQ encUnary :=
      (snd (encPair RatTable.enc encBits) encUnary).comp
        (fst (encPair (encPair RatTable.enc encBits) encUnary) encUnary)
    have hc' : ComputableInPolyTime (fun q : ((RatTable × List Bool) × ℕ) × ℕ ↦ q.2)
        encQ encUnary :=
      snd (encPair (encPair RatTable.enc encBits) encUnary) encUnary
    have hdiag : ComputableInPolyTime
        (fun q : ((RatTable × List Bool) × ℕ) × ℕ ↦ if q.1.2 = q.2 then (1 : ℚ) else 0)
        encQ encRat := by
      have heq := ComputableInPolyTime.decide_eq' (encB := encUnary) hr' hc'
      simpa only [decide_eq_true_eq] using heq.ite (.const (1 : ℚ)) (.const (0 : ℚ))
    have hentry : ComputableInPolyTime
        (fun q : ((RatTable × List Bool) × ℕ) × ℕ ↦
          if q.1.1.2.getD q.2 false then -(q.1.1.1.entry q.1.2 q.2)
          else if q.1.2 = q.2 then 1 else 0)
        encQ encRat :=
      (bitsGetDWithInput hm' hc' false).ite (rat_neg' (ratTable_entry_poly hM' hr' hc')) hdiag
    let rowsOf : RatTable × List Bool → List (List ℚ) := fun p ↦
      (List.range p.1.numRows).map fun r ↦
        (List.range p.1.numRows).map fun c ↦
          if p.2.getD c false then -(p.1.entry r c) else if r = c then 1 else 0
    have hrows : ComputableInPolyTime rowsOf
        (encPair RatTable.enc encBits) (encList (encList encRat)) :=
      mapWithInput (unary_range' (by fun_prop))
        (mapWithInput (unary_range' (by fun_prop)) hentry)
    have heq : (fun p : RatTable × List Bool ↦ complementaryTable p.1 p.2) =
        fun p ↦ ⟨p.1.numRows, p.1.numRows, rowsOf p⟩ := rfl
    rw [heq]
    fun_prop
  exact hbase.comp (hM.prod hm)

private theorem normalizedRatRow_poly' {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {r : α → ℕ}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun a ↦ normalizedRatRow (M a) (r a)) encIn (encList encRat) := by
  have hbase : ComputableInPolyTime (fun p : RatTable × ℕ ↦ normalizedRatRow p.1 p.2)
      (encPair RatTable.enc encUnary) (encList encRat) := by
    unfold normalizedRatRow
    exact mapWithInput (unary_range' (by fun_prop)) (by fun_prop)
  exact hbase.comp (hM.prod hr)

private theorem rowDenomProd_poly' {α : Type} {encIn : α ↪ List Bool} {r : α → List ℚ}
    (hr : ComputableInPolyTime r encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ rowDenomProd (r a)) encIn encNat := by
  have hbase : ComputableInPolyTime rowDenomProd (encList encRat) encNat := by
    unfold rowDenomProd
    refine (ComputableInPolyTime.foldlWith_spec
      (encP := encBool) (encA := encRat) (encB := encNat)
      (par := fun _ ↦ false) (list := fun row ↦ row) (init := fun _ ↦ 1)
      (step := fun _ acc q ↦ acc * q.den)
      (.const false) (.id') (.const 1) ?_
      (fun _ consumed acc ↦ acc ≤ 2 ^ (encList encRat consumed).length)
      (fun _ ↦ Nat.one_le_two_pow)
      (fun _ consumed state value _ hinv ↦ ?_)
      (size := fun row ↦ (encList encRat row).length + 1)
      (PolyBounded.self.add (.const 1))
      (fun row consumed state hpre hinv ↦ ?_)).1
    · exact binary_mul' ((snd _ _).comp (fst _ _)) (rat_den.comp (snd _ _))
    · have hval : value.den ≤ 2 ^ (encRat value).length :=
        (den_lt_two_pow_length_encRat value).le
      have hlen : (encList encRat (consumed ++ [value])).length =
          (encList encRat consumed).length + (2 * (encRat value).length + 1) := by
        rw [encList_append, List.length_append, encList_cons, encList_nil,
          List.append_nil, length_frame]
      rw [hlen]
      have hpow : 2 ^ ((encList encRat consumed).length + (encRat value).length) ≤
          2 ^ ((encList encRat consumed).length + (2 * (encRat value).length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact (Nat.mul_le_mul hinv hval).trans (by rw [← Nat.pow_add]; exact hpow)
    · have hpre_len : (encList encRat consumed).length ≤ (encList encRat row).length := by
        obtain ⟨rest, rfl⟩ := hpre
        simp only [encList_append, List.length_append, Nat.le_add_right]
      have hlt : state < 2 ^ ((encList encRat row).length + 1) :=
        (hinv.trans (Nat.pow_le_pow_right (by omega) hpre_len)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      have hsize : state.size ≤ (encList encRat row).length + 1 := Nat.size_le.mpr hlt
      simpa only [encNat_apply, Nat.size_eq_bits_len] using hsize
  exact hbase.comp hr

private theorem clearRow_poly' {α : Type} {encIn : α ↪ List Bool} {r : α → List ℚ}
    (hr : ComputableInPolyTime r encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ clearRow (r a)) encIn (encList encIntBin) := by
  have hbase : ComputableInPolyTime clearRow (encList encRat) (encList encIntBin) := by
    unfold clearRow
    have hdiv : ComputableInPolyTime (fun p : List ℚ × ℚ ↦ rowDenomProd p.1 / p.2.den)
        (encPair (encList encRat) encRat) encNat :=
      binary_div' (rowDenomProd_poly' (fst (encList encRat) encRat))
        (rat_den.comp (snd _ _))
    have hmul : ComputableInPolyTime
        (fun p : List ℚ × ℚ ↦ p.2.num * Int.ofNat (rowDenomProd p.1 / p.2.den))
        (encPair (encList encRat) encRat) encIntBin :=
      intBin_mul' (rat_num.comp (snd _ _)) (intBin_natCast.comp hdiv)
    exact mapWithInput (.id') hmul
  exact hbase.comp hr

/-- `clearDenoms` is computable in polynomial time. -/
@[fun_prop]
theorem clearDenoms_computableInPolyTime :
    ComputableInPolyTime clearDenoms RatTable.enc IntTable.enc := by
  unfold clearDenoms
  have hrows : ComputableInPolyTime
      (fun M : RatTable ↦ (List.range M.numRows).map fun r ↦ clearRow (normalizedRatRow M r))
      RatTable.enc (encList (encList encIntBin)) :=
    mapWithInput (unary_range' (by fun_prop))
      (clearRow_poly' (normalizedRatRow_poly' (fst _ _) (snd _ _)))
  fun_prop

/-- `ratDetIntSign` is computable in polynomial time. -/
@[fun_prop]
theorem ratDetIntSign_poly {α : Type} {encIn : α ↪ List Bool} {M : α → RatTable}
    (hM : ComputableInPolyTime M encIn RatTable.enc) :
    ComputableInPolyTime (fun a ↦ ratDetIntSign (M a)) encIn encIntBin := by
  have hbase : ComputableInPolyTime ratDetIntSign RatTable.enc encIntBin := by
    have hrows : ComputableInPolyTime (fun M : RatTable ↦ (clearDenoms M).rows)
        RatTable.enc Cslib.encIntTable := by
      change ComputableInPolyTime (fun M : RatTable ↦ (clearDenoms M).rows)
        RatTable.enc (encList (encList encIntBin))
      fun_prop
    exact Cslib.Circuits.Rational.detRows_polytime.comp hrows
  exact hbase.comp hM

/-- `principalMinorSign` is computable in polynomial time. -/
@[fun_prop]
theorem principalMinorSign_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {mask : α → List Bool}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hm : ComputableInPolyTime mask encIn encBits) :
    ComputableInPolyTime (fun a ↦ principalMinorSign (M a) (mask a)) encIn encIntBin :=
  ratDetIntSign_poly (principalSubtable_poly hM hm)

/-- `ratSolveVec` is computable in polynomial time. -/
@[fun_prop]
theorem ratSolveVec_poly {α : Type} {encIn : α ↪ List Bool}
    {A : α → RatTable} {b : α → List ℚ}
    (hA : ComputableInPolyTime A encIn RatTable.enc)
    (hb : ComputableInPolyTime b encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ ratSolveVec (A a) (b a)) encIn (encList encRat) := by
  have hsol : ComputableInPolyTime (fun a ↦ (ratSolve ⟨A a, b a⟩).solution)
      encIn (encOption (encList encRat)) := by fun_prop
  exact (ComputableInPolyTime.optionGetD (encList encRat)).comp (hsol.prod (.const []))

/-- `ratKernelVec` is computable in polynomial time. -/
@[fun_prop]
theorem ratKernelVec_poly {α : Type} {encIn : α ↪ List Bool} {A : α → RatTable}
    (hA : ComputableInPolyTime A encIn RatTable.enc) :
    ComputableInPolyTime (fun a ↦ ratKernelVec (A a)) encIn (encList encRat) := by
  have hkb : ComputableInPolyTime (fun a ↦ ratKernelBasis (A a))
      encIn (encList (encList encRat)) := by fun_prop
  exact (ComputableInPolyTime.headD (encA := encList encRat) (encL := encList (encList encRat))
    []).comp hkb

/-- `ratSumList` is computable in polynomial time (common-denominator size bound along the fold). -/
@[fun_prop]
theorem ratSumList_poly {α : Type} {encIn : α ↪ List Bool} {xs : α → List ℚ}
    (hxs : ComputableInPolyTime xs encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ ratSumList (xs a)) encIn encRat := by
  have hbase : ComputableInPolyTime ratSumList (encList encRat) encRat := by
    refine (ComputableInPolyTime.foldl_spec
      (encA := encRat) (encL := encList encRat) (encB := encRat)
      (list := fun l ↦ l) (init := fun _ ↦ 0) (step := fun acc q ↦ acc + q)
      (.id') (.const 0) rat_add
      (fun _ consumed acc ↦
        acc.num.natAbs ≤ 2 ^ (2 * (encList encRat consumed).length) ∧
          acc.den ≤ 2 ^ (encList encRat consumed).length)
      (fun _ ↦ ⟨by simp, by simp⟩)
      (fun _ consumed acc q _ hinv ↦ ?_)
      (size := fun l ↦ 5 * (encList encRat l).length + 6)
      (by growth_poly)
      (fun l consumed acc hpre hinv ↦ ?_)).1
    · set Lc := (encList encRat consumed).length
      set Lq := (encRat q).length
      have hlen : (encList encRat (consumed ++ [q])).length = Lc + (2 * Lq + 1) := by
        rw [encList_append, List.length_append, encList_cons, encList_nil,
          List.append_nil, length_frame]
      have hqn : q.num.natAbs ≤ 2 ^ Lq := (natAbs_num_lt_two_pow_length_encRat q).le
      have hqd : q.den ≤ 2 ^ Lq := (den_lt_two_pow_length_encRat q).le
      have hadd_eq : acc + q =
          Rat.divInt (acc.num * (q.den : ℤ) + q.num * (acc.den : ℤ))
            ((acc.den * q.den : ℕ) : ℤ) := by
        rw [Rat.add_def', Rat.mkRat_eq_divInt]
      have hden_nz : ((acc.den * q.den : ℕ) : ℤ) ≠ 0 :=
        Int.ofNat_ne_zero.mpr (Nat.mul_pos acc.pos q.pos).ne'
      rw [hlen]
      constructor
      · rw [hadd_eq]
        refine (Rat.natAbs_num_divInt_le _ _ hden_nz).trans ?_
        have htri : (acc.num * (q.den : ℤ) + q.num * (acc.den : ℤ)).natAbs ≤
            acc.num.natAbs * q.den + q.num.natAbs * acc.den := by
          calc
            _ ≤ (acc.num * (q.den : ℤ)).natAbs + (q.num * (acc.den : ℤ)).natAbs :=
              Int.natAbs_add_le _ _
            _ = acc.num.natAbs * q.den + q.num.natAbs * acc.den := by
              simp [Int.natAbs_mul]
        refine htri.trans ?_
        have h1 : acc.num.natAbs * q.den ≤ 2 ^ (2 * Lc + Lq) := by
          rw [Nat.pow_add]
          exact Nat.mul_le_mul hinv.1 hqd
        have h2 : q.num.natAbs * acc.den ≤ 2 ^ (2 * Lc + Lq) := by
          have hle : Lq + Lc ≤ 2 * Lc + Lq := by omega
          calc
            q.num.natAbs * acc.den ≤ 2 ^ Lq * 2 ^ Lc := Nat.mul_le_mul hqn hinv.2
            _ = 2 ^ (Lq + Lc) := (Nat.pow_add 2 Lq Lc).symm
            _ ≤ 2 ^ (2 * Lc + Lq) := Nat.pow_le_pow_right (by omega) hle
        have hsum : 2 ^ (2 * Lc + Lq) + 2 ^ (2 * Lc + Lq) = 2 ^ (2 * Lc + Lq + 1) := by
          rw [Nat.pow_succ]; omega
        have hexp : 2 * Lc + Lq + 1 ≤ 2 * (Lc + (2 * Lq + 1)) := by omega
        exact (Nat.add_le_add h1 h2).trans
          (hsum ▸ Nat.pow_le_pow_right (by omega) hexp)
      · rw [hadd_eq]
        refine (Rat.den_divInt_le _ _ hden_nz).trans ?_
        simp only [Int.natAbs_natCast]
        calc
          acc.den * q.den ≤ 2 ^ Lc * 2 ^ Lq := Nat.mul_le_mul hinv.2 hqd
          _ = 2 ^ (Lc + Lq) := (Nat.pow_add 2 Lc Lq).symm
          _ ≤ 2 ^ (Lc + (2 * Lq + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    · have hpre_len : (encList encRat consumed).length ≤ (encList encRat l).length := by
        obtain ⟨rest, rfl⟩ := hpre
        simp only [encList_append, List.length_append, Nat.le_add_right]
      have hn : acc.num.natAbs.size ≤ 2 * (encList encRat l).length + 1 := by
        refine Nat.size_le.mpr ?_
        exact (hinv.1.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans_lt
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      have hd : acc.den.size ≤ (encList encRat l).length + 1 := by
        refine Nat.size_le.mpr ?_
        exact (hinv.2.trans (Nat.pow_le_pow_right (by omega) hpre_len)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      rw [length_encRat]
      omega
  exact hbase.comp hxs

/-- `ratAbsSumList` is computable in polynomial time. -/
@[fun_prop]
theorem ratAbsSumList_poly {α : Type} {encIn : α ↪ List Bool} {xs : α → List ℚ}
    (hxs : ComputableInPolyTime xs encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ ratAbsSumList (xs a)) encIn encRat := by
  have hmap : ComputableInPolyTime (fun a ↦ (xs a).map fun q ↦ if q < 0 then -q else q)
      encIn (encList encRat) :=
    mapWithInput hxs (by fun_prop)
  exact ratSumList_poly hmap

/-- `ratListMulVec` is computable in polynomial time. -/
@[fun_prop]
theorem ratListMulVec_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {x : α → List ℚ}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hx : ComputableInPolyTime x encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ ratListMulVec (M a) (x a)) encIn (encList encRat) := by
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  refine ratSumList_poly ?_
  exact mapWithInput (unary_range' (by fun_prop)) (by fun_prop)

/-- `ratSignConjugate` is computable in polynomial time. -/
@[fun_prop]
theorem ratSignConjugate_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {x : α → List ℚ}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hx : ComputableInPolyTime x encIn (encList encRat)) :
    ComputableInPolyTime (fun a ↦ ratSignConjugate (M a) (x a)) encIn RatTable.enc := by
  have hbase : ComputableInPolyTime (fun p : RatTable × List ℚ ↦ ratSignConjugate p.1 p.2)
      (encPair RatTable.enc (encList encRat)) RatTable.enc := by
    have hrows : ComputableInPolyTime
        (fun p : RatTable × List ℚ ↦
          (List.range p.1.numRows).map fun r ↦
            (List.range p.1.numRows).map fun c ↦
              (if p.2.getD r 0 < 0 then (-1 : ℚ) else 1) * p.1.entry r c *
                (if p.2.getD c 0 < 0 then (-1 : ℚ) else 1))
        (encPair RatTable.enc (encList encRat)) (encList (encList encRat)) :=
      mapWithInput (unary_range' (by fun_prop))
        (mapWithInput (unary_range' (by fun_prop)) (by fun_prop))
    change ComputableInPolyTime
      (fun p : RatTable × List ℚ ↦
        ⟨p.1.numRows, p.1.numRows,
          (List.range p.1.numRows).map fun r ↦
            (List.range p.1.numRows).map fun c ↦
              (if p.2.getD r 0 < 0 then (-1 : ℚ) else 1) * p.1.entry r c *
                (if p.2.getD c 0 < 0 then (-1 : ℚ) else 1)⟩)
      (encPair RatTable.enc (encList encRat)) RatTable.enc
    fun_prop
  exact hbase.comp (hM.prod hx)

/-- `ratBitSizeComp` is computable in polynomial time (output in unary). -/
@[fun_prop]
theorem ratBitSizeComp_poly {α : Type} {encIn : α ↪ List Bool} {q : α → ℚ}
    (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun a ↦ ratBitSizeComp (q a)) encIn encUnary := by
  change ComputableInPolyTime (fun a ↦ (q a).num.natAbs.size + (q a).den.size) encIn encUnary
  fun_prop

private theorem unary_list_sum_poly {α : Type} {encIn : α ↪ List Bool} {l : α → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (l a).sum) encIn encUnary := by
  have hbase : ComputableInPolyTime (fun l : List ℕ ↦ l.sum) (encList encUnary) encUnary := by
    have heq : (fun l : List ℕ ↦ l.sum) = fun l ↦ l.foldl (fun acc x ↦ acc + x) 0 := by
      funext l
      rw [List.sum_eq_foldl]
    rw [heq]
    refine (ComputableInPolyTime.foldl_spec
      (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
      (list := fun l ↦ l) (init := fun _ ↦ 0) (step := fun acc x ↦ acc + x)
      (.id') (.const 0) unary_add
      (fun _ consumed acc ↦ acc ≤ (encList encUnary consumed).length)
      (fun _ ↦ Nat.zero_le _)
      (fun _ consumed acc x _ hinv ↦ ?_)
      (size := fun l ↦ (encList encUnary l).length)
      PolyBounded.self
      (fun l consumed acc hpre hinv ↦ ?_)).1
    · have hlen : (encList encUnary (consumed ++ [x])).length =
          (encList encUnary consumed).length + (2 * x + 1) := by
        rw [encList_append, List.length_append, encList_cons, encList_nil,
          List.append_nil, length_frame, encUnary_apply, List.length_replicate]
      omega
    · have hpre_len : (encList encUnary consumed).length ≤ (encList encUnary l).length := by
        obtain ⟨rest, rfl⟩ := hpre
        simp only [encList_append, List.length_append, Nat.le_add_right]
      simpa only [encUnary_apply, List.length_replicate] using hinv.trans hpre_len
  exact hbase.comp hl

/-- `ratMatrixBitSize` is computable in polynomial time (output in unary). -/
@[fun_prop]
theorem ratMatrixBitSize_poly {α : Type} {encIn : α ↪ List Bool} {M : α → RatTable}
    (hM : ComputableInPolyTime M encIn RatTable.enc) :
    ComputableInPolyTime (fun a ↦ ratMatrixBitSize (M a)) encIn encUnary := by
  refine unary_list_sum_poly (mapWithInput (unary_range' (by fun_prop)) ?_)
  exact unary_list_sum_poly (mapWithInput (unary_range' (by fun_prop)) (by fun_prop))

/-- `nondegVecList` is computable in polynomial time (with unary `d` and `σ`). -/
@[fun_prop]
theorem nondegVecList_poly {α : Type} {encIn : α ↪ List Bool} {d σ : α → ℕ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hσ : ComputableInPolyTime σ encIn encUnary) :
    ComputableInPolyTime (fun a ↦ nondegVecList (d a) (σ a)) encIn (encList encRat) := by
  refine mapWithInput (unary_range' hd) ?_
  fun_prop

/-- `ratSchurComplementTable` is computable in polynomial time. -/
@[fun_prop]
theorem ratSchurComplementTable_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {maskS : α → List Bool}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hS : ComputableInPolyTime maskS encIn encBits) :
    ComputableInPolyTime (fun a ↦ ratSchurComplementTable (M a) (maskS a)) encIn RatTable.enc := by
  have hbase : ComputableInPolyTime
      (fun p : RatTable × List Bool ↦ ratSchurComplementTable p.1 p.2)
      (encPair RatTable.enc encBits) RatTable.enc := by
    let uColsOf : RatTable × List Bool → List (List ℚ) := fun p ↦
      let sIdxs := selectedIndices p.1.numRows p.2
      let scIdxs := selectedIndices p.1.numRows (maskNot p.1.numRows p.2)
      let mS := principalSubtable p.1 p.2
      scIdxs.map fun c ↦ ratSolveVec mS (sIdxs.map fun r ↦ p.1.entry r c)
    have huCols : ComputableInPolyTime uColsOf
        (encPair RatTable.enc encBits) (encList (encList encRat)) := by
      refine mapWithInput (by fun_prop) ?_
      refine ratSolveVec_poly (by fun_prop) ?_
      exact mapWithInput (by fun_prop) (by fun_prop)
    have hrows : ComputableInPolyTime
        (fun p : RatTable × List Bool ↦
          let sIdxs := selectedIndices p.1.numRows p.2
          let scIdxs := selectedIndices p.1.numRows (maskNot p.1.numRows p.2)
          let uCols := uColsOf p
          scIdxs.map fun r ↦
            (List.range scIdxs.length).map fun b ↦
              let c := scIdxs.getD b 0
              let u := uCols.getD b []
              p.1.entry r c -
                ratSumList ((List.range sIdxs.length).map fun t ↦
                  p.1.entry r (sIdxs.getD t 0) * u.getD t 0))
        (encPair RatTable.enc encBits) (encList (encList encRat)) := by
      refine mapWithInput (by fun_prop) ?_
      refine mapWithInput (unary_range' (by fun_prop)) ?_
      refine rat_sub' (by fun_prop) ?_
      refine ratSumList_poly ?_
      exact mapWithInput (unary_range' (by fun_prop)) (by fun_prop)
    have heq : (fun p : RatTable × List Bool ↦ ratSchurComplementTable p.1 p.2) =
        fun p ↦
          let scIdxs := selectedIndices p.1.numRows (maskNot p.1.numRows p.2)
          let sIdxs := selectedIndices p.1.numRows p.2
          let uCols := uColsOf p
          ⟨scIdxs.length, scIdxs.length,
            scIdxs.map fun r ↦
              (List.range scIdxs.length).map fun b ↦
                let c := scIdxs.getD b 0
                let u := uCols.getD b []
                p.1.entry r c -
                  ratSumList ((List.range sIdxs.length).map fun t ↦
                    p.1.entry r (sIdxs.getD t 0) * u.getD t 0)⟩ := rfl
    rw [heq]
    fun_prop
  exact hbase.comp (hM.prod hS)

/-- `ratSchurVecList` is computable in polynomial time. -/
@[fun_prop]
theorem ratSchurVecList_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {q : α → List ℚ} {maskS : α → List Bool}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hq : ComputableInPolyTime q encIn (encList encRat))
    (hS : ComputableInPolyTime maskS encIn encBits) :
    ComputableInPolyTime (fun a ↦ ratSchurVecList (M a) (q a) (maskS a))
      encIn (encList encRat) := by
  have hbase : ComputableInPolyTime
      (fun p : (RatTable × List ℚ) × List Bool ↦ ratSchurVecList p.1.1 p.1.2 p.2)
      (encPair (encPair RatTable.enc (encList encRat)) encBits) (encList encRat) := by
    let uqOf : (RatTable × List ℚ) × List Bool → List ℚ := fun p ↦
      let sIdxs := selectedIndices p.1.1.numRows p.2
      ratSolveVec (principalSubtable p.1.1 p.2) (sIdxs.map fun r ↦ p.1.2.getD r 0)
    have huq : ComputableInPolyTime uqOf
        (encPair (encPair RatTable.enc (encList encRat)) encBits) (encList encRat) := by
      refine ratSolveVec_poly (by fun_prop) ?_
      exact mapWithInput (by fun_prop) (by fun_prop)
    have heq : (fun p : (RatTable × List ℚ) × List Bool ↦ ratSchurVecList p.1.1 p.1.2 p.2) =
        fun p ↦
          let sIdxs := selectedIndices p.1.1.numRows p.2
          let scIdxs := selectedIndices p.1.1.numRows (maskNot p.1.1.numRows p.2)
          let uq := uqOf p
          scIdxs.map fun r ↦
            p.1.2.getD r 0 -
              ratSumList ((List.range sIdxs.length).map fun t ↦
                p.1.1.entry r (sIdxs.getD t 0) * uq.getD t 0) := rfl
    rw [heq]
    refine mapWithInput (by fun_prop) ?_
    refine rat_sub' (by fun_prop) ?_
    refine ratSumList_poly ?_
    exact mapWithInput (unary_range' (by fun_prop)) (by fun_prop)
  exact hbase.comp ((hM.prod hq).prod hS)

end PolyTimePrimitives

/-! ### Shared common-denominator and encoding-length bounds for iterative reductions -/

section CommonDenomBounds

/-- Common-denominator representation of a rational vector `xs : List ℚ` of length `n`:
there exists `0 < D ≤ Dmax` such that every entry `xs[j]` equals `P_j / D` for an integer
`P_j` with `|P_j| ≤ Nmax`. -/
@[expose] def HasCommonDenBound (n : ℕ) (xs : List ℚ) (Dmax Nmax : ℕ) : Prop :=
  xs.length = n ∧
    ∃ D : ℕ, 0 < D ∧ D ≤ Dmax ∧
      ∀ j : Fin n, ∃ P : ℤ, P.natAbs ≤ Nmax ∧ xs.getD j.val 0 = (P : ℚ) / (D : ℚ)

/-- Encoding-length bound for a list of rationals satisfying `HasCommonDenBound`. -/
theorem length_encList_encRat_of_commonDen {n : ℕ} {xs : List ℚ} {Dmax Nmax : ℕ}
    (h : HasCommonDenBound n xs Dmax Nmax) :
    (encList encRat xs).length ≤ n * (2 * (2 * Nmax.size + Dmax.size + 3) + 1) := by
  obtain ⟨hlen, D, hDpos, hDle, hP⟩ := h
  refine (length_encList_le encRat xs (b := 2 * Nmax.size + Dmax.size + 3) ?_).trans
    (by rw [hlen])
  intro q hq
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq
  have hidx' : idx < n := hlen ▸ hidx
  obtain ⟨P, hPle, hxeq⟩ := hP ⟨idx, hidx'⟩
  rw [List.getD_eq_getElem _ _ hidx] at hxeq
  have hdiv : xs[idx] = Rat.divInt P (D : ℤ) := by
    rw [hxeq, Rat.divInt_eq_div, Int.cast_natCast]
  have hDnz : (D : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hDpos.ne'
  have hnum : xs[idx].num.natAbs ≤ Nmax := by
    rw [hdiv]
    exact (Rat.natAbs_num_divInt_le P (D : ℤ) hDnz).trans hPle
  have hden : xs[idx].den ≤ Dmax := by
    rw [hdiv]
    exact (Rat.den_divInt_le P (D : ℤ) hDnz).trans (by simpa using hDle)
  exact length_encRat_le xs[idx] hnum hden

/-- Any list `xs : List ℚ` truncated/padded to length `n` has an initial common-denominator
representation with `Dmax = 2^L` and `Nmax = 2^(2*L)` where `L = (encList encRat xs).length`. -/
theorem hasCommonDenBound_init (n : ℕ) (xs : List ℚ) :
    let L := (encList encRat xs).length
    HasCommonDenBound n ((List.range n).map fun j ↦ xs.getD j 0) (2 ^ L) (2 ^ (2 * L)) := by
  intro L
  have hDpos : 0 < rowDenomProd xs := rowDenomProd_pos xs
  have hDle : rowDenomProd xs ≤ 2 ^ L := by
    have haux : ∀ l : List ℚ, rowDenomProd l ≤ 2 ^ (encList encRat l).length := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp [rowDenomProd]
      | append_singleton l q ih =>
        have hstep : rowDenomProd (l ++ [q]) = rowDenomProd l * q.den := by
          simp [rowDenomProd, List.foldl_append]
        rw [hstep, encList_append, List.length_append, encList_cons, encList_nil,
          List.append_nil, length_frame]
        have hqd : q.den ≤ 2 ^ (encRat q).length := (den_lt_two_pow_length_encRat q).le
        exact (Nat.mul_le_mul ih hqd).trans (by
          rw [← Nat.pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega))
    exact haux xs
  refine ⟨by simp, rowDenomProd xs, hDpos, hDle, fun j ↦ ?_⟩
  rw [getD_map_range' _ 0 j.isLt]
  by_cases hj : j.val < xs.length
  · rw [List.getD_eq_getElem _ _ hj]
    set q := xs[j.val]
    have hq_mem : q ∈ xs := List.getElem_mem hj
    have hq_len : (encRat q).length ≤ L := length_le_encList_of_mem encRat hq_mem
    refine ⟨q.num * Int.ofNat (rowDenomProd xs / q.den), ?_, ?_⟩
    · rw [Int.natAbs_mul, Int.ofNat_eq_natCast, Int.natAbs_natCast]
      have hqn : q.num.natAbs ≤ 2 ^ L :=
        (natAbs_num_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by omega) hq_len)
      calc
        q.num.natAbs * (rowDenomProd xs / q.den)
          ≤ 2 ^ L * rowDenomProd xs := Nat.mul_le_mul hqn (Nat.div_le_self _ _)
        _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_left _ hDle
        _ = 2 ^ (2 * L) := by rw [← Nat.pow_add, two_mul]
    · have hcast := cast_clearRow_mem hq_mem
      have hDne : (rowDenomProd xs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
      rw [hcast, mul_div_cancel_left₀ _ hDne]
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
    exact ⟨0, Nat.zero_le _, by simp⟩

/-- Basic encoding bounds for a `RatTable`: `numRows ≤ L`, `numCols ≤ L`, and every entry of
`toSquareMatrix M` has numerator magnitude and denominator `≤ 2^L` for
`L = (RatTable.enc M).length`. -/
theorem ratTable_square_encoding_bounds (M : RatTable) :
    let L := (RatTable.enc M).length
    M.numRows ≤ L ∧ M.numCols ≤ L ∧
      ∀ i j : Fin M.numRows,
        (toSquareMatrix M i j).num.natAbs ≤ 2 ^ L ∧ (toSquareMatrix M i j).den ≤ 2 ^ L := by
  intro L
  have hL : (encPair encUnary (encPair encUnary (encList (encList encRat)))
      (M.numRows, M.numCols, M.rows)).length = L := by
    rw [← RatTable.enc_apply]
  have hp2 : (encPair encUnary (encList (encList encRat)) (M.numCols, M.rows)).length ≤ L :=
    (length_le_encPair_right encUnary _ (M.numRows, M.numCols, M.rows)).trans_eq hL
  have hrows : (encUnary M.numRows).length ≤ L :=
    (length_le_encPair_left encUnary _ (M.numRows, M.numCols, M.rows)).trans_eq hL
  have hcols : (encUnary M.numCols).length ≤ L :=
    (length_le_encPair_left encUnary _ (M.numCols, M.rows)).trans hp2
  have hmat : (encList (encList encRat) M.rows).length ≤ L :=
    (length_le_encPair_right encUnary _ (M.numCols, M.rows)).trans hp2
  refine ⟨by simpa only [encUnary_apply, List.length_replicate] using hrows,
    by simpa only [encUnary_apply, List.length_replicate] using hcols, fun i j ↦ ?_⟩
  simp only [toSquareMatrix_apply, Cslib.RowTable.entry]
  by_cases hi : i.val < M.rows.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hrow_len : (encList encRat (M.rows[i.val])).length ≤ L :=
      (length_le_encList_of_mem _ (List.getElem_mem hi)).trans hmat
    by_cases hj : j.val < M.rows[i.val].length
    · rw [List.getD_eq_getElem _ _ hj]
      have hq : (encRat M.rows[i.val][j.val]).length ≤ L :=
        (length_le_encList_of_mem _ (List.getElem_mem hj)).trans hrow_len
      exact ⟨(natAbs_num_lt_two_pow_length_encRat _).le.trans
          (Nat.pow_le_pow_right (by omega) hq),
        (den_lt_two_pow_length_encRat _).le.trans (Nat.pow_le_pow_right (by omega) hq)⟩
    · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
      exact ⟨Nat.zero_le _, Nat.one_le_two_pow⟩
  · rw [List.getD_eq_default _ _ (not_lt.mp hi), List.getD_nil]
    exact ⟨Nat.zero_le _, Nat.one_le_two_pow⟩

/-- Uniform Leibniz determinant bound on an integer `k × k` matrix with entries bounded by `B`:
`|A.det| ≤ k! * B^k`. -/
theorem int_abs_det_le_factorial_mul_pow {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (B : ℕ)
    (hB : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ k.factorial * B ^ k := by
  rw [Matrix.det_apply]
  have hsum : (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i).natAbs ≤
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i).natAbs := by
    classical
    induction (Finset.univ : Finset (Equiv.Perm (Fin k))) using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  refine hsum.trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i).natAbs ≤ B ^ k := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, Int.natAbs_mul]
    have hsign : (↑(Equiv.Perm.sign σ) : ℤ).natAbs = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    change (↑(Equiv.Perm.sign σ) : ℤ).natAbs * (∏ i : Fin k, A (σ i) i).natAbs ≤ B ^ k
    rw [hsign, one_mul]
    have hprod : (∏ i : Fin k, A (σ i) i).natAbs = ∏ i : Fin k, (A (σ i) i).natAbs := by
      classical
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx, Int.natAbs_mul, ih]
    rw [hprod]
    calc
      ∏ i : Fin k, (A (σ i) i).natAbs ≤ ∏ _i : Fin k, B :=
        Finset.prod_le_prod fun i _ ↦ hB (σ i) i
      _ = B ^ k := by simp
  calc
    ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i).natAbs
      ≤ ∑ _σ : Equiv.Perm (Fin k), B ^ k := Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = k.factorial * B ^ k := by simp [Fintype.card_perm]

/-- Adjugate entry bound for an integer `k × k` matrix with entries bounded by `B`:
`|(A.adjugate i j)| ≤ k! * (B + 1)^k`. -/
theorem int_adjugate_natAbs_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) (B : ℕ)
    (hB : ∀ r c, (A r c).natAbs ≤ B) (i j : Fin k) :
    (A.adjugate i j).natAbs ≤ k.factorial * (B + 1) ^ k := by
  rw [Matrix.adjugate_apply]
  refine int_abs_det_le_factorial_mul_pow _ (B + 1) fun r c ↦ ?_
  by_cases hrc : r = j
  · subst hrc
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split_ifs <;> omega
  · simp only [Matrix.updateRow_ne hrc]
    exact (hB r c).trans (Nat.le_succ B)

/-- Common denominator `D_M` clearing every entry of `toSquareMatrix M`, together with uniform
integer bounds on `D_M • M`, `D_M • 𝒞(γ, M)`, and their determinants and adjugates. -/
theorem ratTable_global_integer_lift (M : RatTable) :
    let n := M.numRows
    let L := (RatTable.enc M).length
    let B₀ := 2 ^ ((n * n + 1) * L)
    let C₀ := n.factorial * (B₀ + 1) ^ n
    ∃ D_M : ℕ, 0 < D_M ∧ D_M ≤ 2 ^ (n * n * L) ∧
      (∀ i j : Fin n, ∃ a : ℤ, a.natAbs ≤ B₀ ∧ (D_M : ℚ) * toSquareMatrix M i j = (a : ℚ)) ∧
      (∀ (γ : Finset (Fin n)),
        ∃ Aγ : Matrix (Fin n) (Fin n) ℤ,
          (∀ i j, (Aγ i j).natAbs ≤ B₀) ∧
          (∀ i j, (D_M : ℚ) * complementaryMatrix γ (toSquareMatrix M) i j = (Aγ i j : ℚ)) ∧
          Aγ.det.natAbs ≤ C₀ ∧
          (∀ i j, (Aγ.adjugate i j).natAbs ≤ C₀) ∧
          ((complementaryMatrix γ (toSquareMatrix M)).det ≠ 0 →
            Aγ.det ≠ 0 ∧
            ∀ i j : Fin n,
              (complementaryMatrix γ (toSquareMatrix M))⁻¹ i j =
                ((D_M : ℤ) * Aγ.adjugate i j : ℚ) / (Aγ.det : ℚ))) := by
  intro n L B₀ C₀
  have hbd := ratTable_square_encoding_bounds M
  let D_M : ℕ := ∏ i : Fin n, ∏ j : Fin n, (toSquareMatrix M i j).den
  have hDM_pos : 0 < D_M :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ (toSquareMatrix M i j).pos
  have hDM_le : D_M ≤ 2 ^ (n * n * L) := by
    calc
      D_M ≤ ∏ _i : Fin n, ∏ _j : Fin n, 2 ^ L :=
        Finset.prod_le_prod fun i _ ↦
          Finset.prod_le_prod fun j _ ↦ (hbd.2.2 i j).2
      _ = (2 ^ L) ^ (n * n) := by simp [pow_mul]
      _ = 2 ^ (n * n * L) := by rw [← pow_mul, mul_comm]
  have hentry : ∀ i j : Fin n,
      ∃ a : ℤ, a.natAbs ≤ B₀ ∧ (D_M : ℚ) * toSquareMatrix M i j = (a : ℚ) := by
    intro i j
    have hdvd : (toSquareMatrix M i j).den ∣ D_M := by
      have h1 : (toSquareMatrix M i j).den ∣ ∏ c : Fin n, (toSquareMatrix M i c).den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have h2 : (∏ c : Fin n, (toSquareMatrix M i c).den) ∣ D_M :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      exact dvd_trans h1 h2
    refine ⟨(toSquareMatrix M i j).num * Int.ofNat (D_M / (toSquareMatrix M i j).den), ?_, ?_⟩
    · rw [Int.natAbs_mul, Int.ofNat_eq_natCast, Int.natAbs_natCast]
      calc
        (toSquareMatrix M i j).num.natAbs * (D_M / (toSquareMatrix M i j).den)
          ≤ 2 ^ L * D_M := Nat.mul_le_mul (hbd.2.2 i j).1 (Nat.div_le_self _ _)
        _ ≤ 2 ^ L * 2 ^ (n * n * L) := Nat.mul_le_mul_left _ hDM_le
        _ = B₀ := by dsimp only [B₀]; rw [← Nat.pow_add]; congr 1; ring
    · obtain ⟨e, he⟩ := hdvd
      rw [he, Nat.mul_div_cancel_left e (toSquareMatrix M i j).pos]
      push_cast [Int.ofNat_eq_natCast]
      have hq := Rat.mul_den_eq_num (toSquareMatrix M i j)
      linear_combination (e : ℚ) * hq
  refine ⟨D_M, hDM_pos, hDM_le, hentry, fun γ ↦ ?_⟩
  classical
  choose M_int hM_int_bd hM_int_eq using hentry
  let Aγ : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦
      if j ∈ γ then -(M_int i j) else if i = j then (D_M : ℤ) else 0
  have hAγ_bd : ∀ i j, (Aγ i j).natAbs ≤ B₀ := by
    intro i j
    simp only [Aγ, Matrix.of_apply]
    by_cases hj : j ∈ γ
    · simp only [hj, ↓reduceIte, Int.natAbs_neg]
      exact hM_int_bd i j
    · simp only [hj, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Int.natAbs_natCast]
        exact hDM_le.trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
      · simp [hij]
  have hAγ_eq : ∀ i j, (D_M : ℚ) * complementaryMatrix γ (toSquareMatrix M) i j = (Aγ i j : ℚ) := by
    intro i j
    simp only [complementaryMatrix_apply, Aγ, Matrix.of_apply]
    by_cases hj : j ∈ γ
    · simp only [hj, ↓reduceIte, mul_neg, Int.cast_neg, hM_int_eq i j]
    · simp only [hj, ↓reduceIte]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
  have hdet_bd : Aγ.det.natAbs ≤ C₀ :=
    (int_abs_det_le_factorial_mul_pow Aγ B₀ hAγ_bd).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ B₀) n))
  have hadj_bd : ∀ i j, (Aγ.adjugate i j).natAbs ≤ C₀ :=
    fun i j ↦ int_adjugate_natAbs_le Aγ B₀ hAγ_bd i j
  refine ⟨Aγ, hAγ_bd, hAγ_eq, hdet_bd, hadj_bd, fun hdet_ne ↦ ?_⟩
  have hmat_cast : (Int.castRingHom ℚ).mapMatrix Aγ =
      (D_M : ℚ) • complementaryMatrix γ (toSquareMatrix M) := by
    ext i j
    simp [hAγ_eq i j]
  have hdet_cast : (Aγ.det : ℚ) =
      (D_M : ℚ) ^ n * (complementaryMatrix γ (toSquareMatrix M)).det := by
    have hd : (Aγ.det : ℚ) = ((Int.castRingHom ℚ).mapMatrix Aγ).det :=
      RingHom.map_det (Int.castRingHom ℚ) Aγ
    rw [hd, hmat_cast, Matrix.det_smul, Fintype.card_fin]
  have hDM_ne : (D_M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDM_pos.ne'
  have hAγ_det_ne : Aγ.det ≠ 0 := by
    intro h0
    have hq : (Aγ.det : ℚ) = 0 := by exact_mod_cast h0
    rw [hdet_cast] at hq
    exact hdet_ne ((mul_eq_zero.mp hq).resolve_left (pow_ne_zero n hDM_ne))
  refine ⟨hAγ_det_ne, fun i j ↦ ?_⟩
  have hmul : ((Int.castRingHom ℚ).mapMatrix Aγ.adjugate) *
      ((Int.castRingHom ℚ).mapMatrix Aγ) = (Aγ.det : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    rw [← map_mul (Int.castRingHom ℚ).mapMatrix, Matrix.adjugate_mul]
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hrc : r = c <;> simp [hrc]
  have hmul2 : ((D_M : ℚ) • ((Int.castRingHom ℚ).mapMatrix Aγ.adjugate)) *
      complementaryMatrix γ (toSquareMatrix M) =
      (Aγ.det : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hmat_cast, hmul]
  have hinv_eq : (complementaryMatrix γ (toSquareMatrix M))⁻¹ =
      (Aγ.det : ℚ)⁻¹ • ((D_M : ℚ) • ((Int.castRingHom ℚ).mapMatrix Aγ.adjugate)) := by
    have h1 : ((Aγ.det : ℚ)⁻¹ • ((D_M : ℚ) • ((Int.castRingHom ℚ).mapMatrix Aγ.adjugate))) *
        complementaryMatrix γ (toSquareMatrix M) = 1 := by
      rw [Matrix.smul_mul, hmul2, smul_smul,
        inv_mul_cancel₀ (Int.cast_ne_zero.mpr hAγ_det_ne), one_smul]
    exact Matrix.inv_eq_left_inv h1
  rw [hinv_eq]
  simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
    smul_eq_mul, Int.cast_natCast]
  ring

/-- Common-denominator representation for `(M|_S)⁻¹ *ᵥ e_p` via integer adjugates. -/
theorem principalSubmatrix_inv_single_common_den (M : RatTable) (mask : List Bool)
    (hdet : (toSquareMatrix M).principalMinor (finsetOfMask M.numRows mask) ≠ 0)
    (p : Fin (selectedIndices M.numRows mask).length) :
    let n := M.numRows
    let L := (RatTable.enc M).length
    let B₀ := 2 ^ ((n * n + 1) * L)
    let C₁ := 2 ^ (n * n * L) * (n.factorial * (B₀ + 1) ^ n)
    ∃ (Δ : ℤ) (Q : Fin (selectedIndices n mask).length → ℤ),
      Δ ≠ 0 ∧ Δ.natAbs ≤ n.factorial * (B₀ + 1) ^ n ∧
      (∀ j, (Q j).natAbs ≤ C₁) ∧
      ∀ j, ((toSquareMatrix (principalSubtable M mask))⁻¹ *ᵥ Pi.single p (1 : ℚ)) j =
        (Q j : ℚ) / (Δ : ℚ) := by
  intro n L B₀ C₁
  obtain ⟨D_M, hDM_pos, hDM_le, hentry, _⟩ := ratTable_global_integer_lift M
  classical
  choose M_int hM_int_bd hM_int_eq using hentry
  let k := (selectedIndices n mask).length
  let eS := selectedIndicesEquiv n mask
  have hk_le : k ≤ n := by
    dsimp only [k]
    rw [selectedIndices_length]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  let A_Z : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun r c ↦ M_int (eS r).1 (eS c).1
  let Pmat : Matrix (Fin k) (Fin k) ℚ := toSquareMatrix (principalSubtable M mask)
  have hAZ_bd : ∀ r c, (A_Z r c).natAbs ≤ B₀ := fun r c ↦ hM_int_bd (eS r).1 (eS c).1
  have hAZ_cast : (Int.castRingHom ℚ).mapMatrix A_Z = (D_M : ℚ) • Pmat := by
    ext r c
    change (M_int (eS r).1 (eS c).1 : ℚ) = (D_M : ℚ) * (principalSubtable M mask).toMatrix r c
    rw [principalSubtable_toMatrix_apply]
    exact (hM_int_eq (eS r).1 (eS c).1).symm
  have hDM_ne : (D_M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDM_pos.ne'
  have hmS_det : Pmat.det ≠ 0 := by
    change (principalSubtable M mask).toMatrix.det ≠ 0
    rw [principalSubtable_det_eq]; exact hdet
  have hdet_cast : (A_Z.det : ℚ) = (D_M : ℚ) ^ k * Pmat.det := by
    have hd : (A_Z.det : ℚ) = ((Int.castRingHom ℚ).mapMatrix A_Z).det :=
      RingHom.map_det (Int.castRingHom ℚ) A_Z
    rw [hd, hAZ_cast, Matrix.det_smul, Fintype.card_fin]
  have hΔ_ne : A_Z.det ≠ 0 := by
    intro h0
    have hq : (A_Z.det : ℚ) = 0 := by exact_mod_cast h0
    rw [hdet_cast] at hq
    exact hmS_det ((mul_eq_zero.mp hq).resolve_left (pow_ne_zero k hDM_ne))
  have hfac_pow : k.factorial * (B₀ + 1) ^ k ≤ n.factorial * (B₀ + 1) ^ n :=
    Nat.mul_le_mul (Nat.factorial_le hk_le) (Nat.pow_le_pow_right (Nat.succ_pos B₀) hk_le)
  have hΔ_bd : A_Z.det.natAbs ≤ n.factorial * (B₀ + 1) ^ n :=
    ((int_abs_det_le_factorial_mul_pow A_Z B₀ hAZ_bd).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ B₀) k))).trans hfac_pow
  refine ⟨A_Z.det, fun j ↦ (D_M : ℤ) * A_Z.adjugate j p, hΔ_ne, hΔ_bd, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul hDM_le ((int_adjugate_natAbs_le A_Z B₀ hAZ_bd j p).trans hfac_pow)
  · have hmul : ((Int.castRingHom ℚ).mapMatrix A_Z.adjugate) *
        ((Int.castRingHom ℚ).mapMatrix A_Z) = (A_Z.det : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ) := by
      rw [← map_mul (Int.castRingHom ℚ).mapMatrix, Matrix.adjugate_mul]
      ext r c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hrc : r = c <;> simp [hrc]
    have hinv_eq : Pmat⁻¹ =
        (A_Z.det : ℚ)⁻¹ • ((D_M : ℚ) • ((Int.castRingHom ℚ).mapMatrix A_Z.adjugate)) := by
      have h1 : ((A_Z.det : ℚ)⁻¹ • ((D_M : ℚ) • ((Int.castRingHom ℚ).mapMatrix A_Z.adjugate))) *
          Pmat = 1 := by
        rw [Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul, ← hAZ_cast, hmul, smul_smul,
          inv_mul_cancel₀ (Int.cast_ne_zero.mpr hΔ_ne), one_smul]
      exact Matrix.inv_eq_left_inv h1
    let j' : Fin k := j
    change (Pmat⁻¹ *ᵥ Pi.single p (1 : ℚ)) j' =
      (((D_M : ℤ) * A_Z.adjugate j' p : ℤ) : ℚ) / (A_Z.det : ℚ)
    rw [hinv_eq, Matrix.mulVec_single]
    simp only [Pi.smul_apply, Matrix.col_apply, Matrix.smul_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom, smul_eq_mul, op_smul_eq_mul, mul_one,
      Int.cast_mul, Int.cast_natCast]
    ring

end CommonDenomBounds

end Papers.arxiv_2110_05644
