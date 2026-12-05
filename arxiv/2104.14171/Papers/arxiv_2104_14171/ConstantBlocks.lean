module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bulteau, Michael R. Fellows,
   Christian Komusiewicz, Frances Rosamond, "Parameterized String Equations", arXiv:2104.14171,
   https://arxiv.org/abs/2104.14171. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14171.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists

/-!
# Section 3 (Part I): Endpoint-Enumeration `XP` Algorithms (`arXiv:2104.14171`, §3)

Formalization of the endpoint-enumeration algorithms of Section 3 (*Constant number of blocks*) of
*Parameterized String Equations* (`arXiv:2104.14171`):

* **Proposition 1 (`prop:XP`)**: `StringEquations` can be solved in $\mathcal{O}^*(t^{2k})$ time
  (`prop_1_StringEquations_time_t_pow_2k`) and belongs to `XP` when parameterized by `k`
  (`prop_1_StringEquations_mem_XP`).
* **Proposition 2 (`prop:del+k-XP`)**: `StringEquationsWithDeletions` belongs to `XP` when
  parameterized by `k + d` (`prop_2_StringEquationsWithDeletions_mem_XP_numBlocks_add_deletions`).

Theorem 3 (`prop:del-hard-k=1`) and Proposition 4 (`prop:del-rc-XP`) are proved in the companion
modules `Papers.arxiv_2104_14171.ConstantBlocksHardness` and
`Papers.arxiv_2104_14171.ConstantBlocksRC`, which also reuse the shared polynomial-time helpers
`computableInPolyTime_listSlice` and `lt_two_pow_size` defined here.
-/

public section

namespace Papers.arxiv_2104_14171

open PaperLib PaperLib.Complexity
open Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Shared radix-tuple, certificate, and substring utilities -/

/-- Decode `h` base-`B` digits from `code : ℕ` (least-significant digit first, capped at `B`). -/
@[expose] def radixDecode (B h code : ℕ) : List ℕ :=
  ((List.range h).foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)])) (code, [])).2

/-- Encode a list of digits `q` in base `B` (least-significant digit first). -/
@[expose] def radixEncode (B : ℕ) (q : List ℕ) : ℕ :=
  q.foldr (fun d acc ↦ d + B * acc) 0

/-- Decoding `h` digits in base `B` produces a list of length `h`. -/
theorem length_radixDecode (B h code : ℕ) :
    (radixDecode B h code).length = h := by
  unfold radixDecode
  suffices ∀ (k c : ℕ) (acc : List ℕ),
      ((List.range k).foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)]))
        (c, acc)).2.length = acc.length + k by
    simpa using this h code []
  intro k
  induction k with
  | zero => intro c acc; simp
  | succ k ih =>
    intro c acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [ih c acc]; omega

/-- Every `q : List ℕ` with digits `< B` is decoded from `radixEncode B q < B ^ q.length`. -/
theorem exists_code_radixDecode {B : ℕ} (hB : 0 < B) {q : List ℕ}
    (hq : ∀ d ∈ q, d < B) :
    ∃ code < B ^ q.length, radixDecode B q.length code = q := by
  refine ⟨radixEncode B q, ?_, ?_⟩
  · induction q with
    | nil => simp [radixEncode]
    | cons d ds ih =>
      simp only [radixEncode, List.foldr_cons, List.length_cons, pow_succ']
      have hd : d < B := hq d List.mem_cons_self
      have hds := ih fun x hx ↦ hq x (List.mem_cons_of_mem d hx)
      calc d + B * radixEncode B ds
          < B + B * radixEncode B ds := by omega
        _ = B * (radixEncode B ds + 1) := by ring
        _ ≤ B * B ^ ds.length := Nat.mul_le_mul_left B hds
  · unfold radixDecode
    suffices ∀ (l : List ℕ) (acc : List ℕ), (∀ d ∈ l, d < B) →
        (List.range l.length).foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)]))
          (radixEncode B l, acc) = (0, acc ++ l) by
      simpa using congrArg Prod.snd (this q [] hq)
    intro l
    induction l with
    | nil => intro acc _; simp [radixEncode]
    | cons d ds ih =>
      intro acc hl
      have hd : d < B := hl d List.mem_cons_self
      have hign : ∀ (xs : List ℕ) (st : ℕ × List ℕ),
          (xs.map (· + 1)).foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)])) st =
            xs.foldl (fun st _ ↦ (st.1 / B, st.2 ++ [min B (st.1 % B)])) st := by
        intro xs
        induction xs with
        | nil => intro st; rfl
        | cons _ xs' ihx => intro st; simp [List.foldl_cons, ihx]
      have henc : radixEncode B (d :: ds) = d + B * radixEncode B ds := rfl
      have hdiv : (d + B * radixEncode B ds) / B = radixEncode B ds := by
        rw [Nat.add_mul_div_left d _ hB, Nat.div_eq_of_lt hd, Nat.zero_add]
      have hmod : min B ((d + B * radixEncode B ds) % B) = d := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.min_eq_right hd.le]
      rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, hign, henc, hdiv, hmod,
        ih (acc ++ [d]) fun x hx ↦ hl x (List.mem_cons_of_mem d hx)]
      simp [List.append_assoc]

/-- Polynomial-time radix-tuple decoding from a binary code `code` and unary `B, h`. -/
theorem computableInPolyTime_radixDecode_bin {γ : Type} {encIn : γ ↪ List Bool}
    {B h code : γ → ℕ}
    (hB : ComputableInPolyTime B encIn encUnary)
    (hh : ComputableInPolyTime h encIn encUnary)
    (hcode : ComputableInPolyTime code encIn encNat) :
    ComputableInPolyTime (fun a ↦ radixDecode (B a) (h a) (code a))
      encIn (encList encUnary) := by
  have hfold : ComputableInPolyTime
      (fun a ↦ (List.range (h a)).foldl
        (fun st _ ↦ (st.1 / B a, st.2 ++ [min (B a) (st.1 % B a)]))
        (code a, ([] : List ℕ)))
      encIn (encPair encNat (encList encUnary)) := by
    let encSt := encPair encNat (encList encUnary)
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encUnary) (encL := encList encUnary) (encB := encSt) (encP := encUnary)
      (par := B) (list := fun a ↦ List.range (h a))
      (init := fun a ↦ (code a, ([] : List ℕ)))
      (step := fun b (st : ℕ × List ℕ) (_ : ℕ) ↦ (st.1 / b, st.2 ++ [min b (st.1 % b)]))
      (growth := fun a ↦ 2 * B a + 6)
      hB (ComputableInPolyTime.range.comp hh)
      (hcode.prod (ComputableInPolyTime.const []))
      ?_
      (by
        obtain ⟨c, d, hle⟩ := hB.polyBounded_length.exists_le
        refine PolyBounded.of_forall_le (2 * c + 6) d fun a ↦ ?_
        have hBa := hle a
        simp only [encUnary_apply, List.length_replicate] at hBa
        have h1 : 1 ≤ ((encIn a).length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
        nlinarith)
      fun a st _ _ ↦ ?_
    · let encStep := encPair (encPair encUnary encSt) encUnary
      have hb_u : ComputableInPolyTime (fun z : (ℕ × (ℕ × List ℕ)) × ℕ ↦ z.1.1)
          encStep encUnary := by fun_prop
      have hb_bin := ComputableInPolyTime.unary_to_binary.comp hb_u
      have hst1 : ComputableInPolyTime (fun z : (ℕ × (ℕ × List ℕ)) × ℕ ↦ z.1.2.1)
          encStep encNat := by fun_prop
      have hst2 : ComputableInPolyTime (fun z : (ℕ × (ℕ × List ℕ)) × ℕ ↦ z.1.2.2)
          encStep (encList encUnary) := by fun_prop
      have hdiv := ComputableInPolyTime.binary_div.comp (hst1.prod hb_bin)
      have hmod := ComputableInPolyTime.binary_mod.comp (hst1.prod hb_bin)
      have hdig := ComputableInPolyTime.binary_min_unary' hb_u hmod
      exact hdiv.prod (ComputableInPolyTime.listAppend' hst2
        (ComputableInPolyTime.cons' hdig (ComputableInPolyTime.const [])))
    · have hdiv_le : (encNat (st.1 / B a)).length ≤ (encNat st.1).length :=
        length_encNat_mono (Nat.div_le_self _ _)
      have hmin_le : min (B a) (st.1 % B a) ≤ B a := Nat.min_le_left _ _
      simp only [encSt, length_encPair, encList_append, List.length_append, encList_cons,
        encList_nil, List.append_nil, length_frame, encUnary_apply, List.length_replicate]
      omega
  exact hfold.snd'

/-- Polynomial-time contiguous slice `((s a).drop (start a)).take (len a)` on framed lists. -/
theorem computableInPolyTime_listSlice {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → List ℕ} {start len : γ → ℕ}
    (hs : ComputableInPolyTime s encIn (encList encNat))
    (hstart : ComputableInPolyTime start encIn encUnary)
    (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun a ↦ ((s a).drop (start a)).take (len a))
      encIn (encList encNat) :=
  ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.listDropWithInput hs hstart) hlen

/-- Every natural `n` is strictly less than `2 ^ n.size`. -/
theorem lt_two_pow_size (n : ℕ) : n < 2 ^ n.size :=
  Nat.lt_size_self n

/-- Association-list lookup on a duplicate-free domain `l` recovers `σ b` for `b ∈ l`. -/
theorem lookupCert_map_of_mem {l : List ℕ} (hnodup : l.Nodup) (σ : ℕ → List ℕ)
    {b : ℕ} (hb : b ∈ l) : lookupCert (l.map fun x ↦ (x, σ x)) b = σ b := by
  induction l with
  | nil => simp at hb
  | cons x xs ih =>
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.1 hnodup
    simp only [lookupCert_eq]
    simp only [List.map_cons, List.filter_cons]
    rcases List.mem_cons.1 hb with rfl | hb_xs
    · simp
    · have hne : (x == b) = false := beq_false_of_ne (fun h ↦ hx_not (h ▸ hb_xs))
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hxs_nd hb_xs

/-- Polynomial-time sum of a framed list of unary naturals, returned in unary. -/
theorem computableInPolyTime_listSumUnary {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List ℕ} (hf : ComputableInPolyTime f encIn (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).sum) encIn encUnary := by
  have heq : (fun a ↦ (f a).sum) =
      fun a ↦ ((f a).flatMap fun n ↦ List.replicate n (0 : ℕ)).length := by
    funext a
    simp [List.length_flatMap]
  rw [heq]
  refine (ComputableInPolyTime.length_list encUnary).comp ?_
  exact ComputableInPolyTime.flatMapWithInput (f := fun _ n ↦ List.replicate n (0 : ℕ)) hf
    (ComputableInPolyTime.replicate (.snd encIn encUnary) (ComputableInPolyTime.const 0))

/-- Polynomial-time lookup in a computed association-list certificate. -/
theorem computableInPolyTime_lookupCert_pair {δ : Type} {encD : δ ↪ List Bool}
    {cf : δ → List (ℕ × List ℕ)} {bf : δ → ℕ}
    (hc : ComputableInPolyTime cf encD (encList (encPair encNat (encList encNat))))
    (hb : ComputableInPolyTime bf encD encNat) :
    ComputableInPolyTime (fun a ↦ lookupCert (cf a) (bf a)) encD (encList encNat) := by
  simp only [lookupCert_eq]
  have hf : ComputableInPolyTime (fun a ↦ (cf a).filter fun q ↦ q.1 == bf a)
      encD (encList (encPair encNat (encList encNat))) := by
    refine ComputableInPolyTime.filterWithInput hc ?_
    exact (ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.fst encNat (encList encNat)).comp (.snd encD _))
      (hb.comp (.fst encD _))).of_enc_eq fun _ ↦ by simp [Bool.beq_eq_decide_eq]
  exact (ComputableInPolyTime.listGetDWithInput (encA := encPair encNat (encList encNat))
    hf (ComputableInPolyTime.const 0) (0, [])).snd'

/-- Polynomial-time block evaluation against a computed association-list certificate. -/
theorem computableInPolyTime_evalBlocks_cert {δ : Type} {encD : δ ↪ List Bool}
    {cf : δ → List (ℕ × List ℕ)} {blks : δ → List ℕ}
    (hc : ComputableInPolyTime cf encD (encList (encPair encNat (encList encNat))))
    (hb : ComputableInPolyTime blks encD (encList encNat)) :
    ComputableInPolyTime (fun a ↦ evalBlocks (lookupCert (cf a)) (blks a))
      encD (encList encNat) :=
  ComputableInPolyTime.flatMapWithInput (f := fun a b ↦ lookupCert (cf a) b) hb
    (computableInPolyTime_lookupCert_pair (hc.comp (.fst encD encNat)) (.snd encD encNat))

private theorem exists_drop_take_of_flatMap {σ : ℕ → List ℕ} {bs : List ℕ} {b : ℕ}
    (hb : b ∈ bs) (hne : σ b ≠ []) :
    ∃ i d, i < (bs.flatMap σ).length ∧ d < (bs.flatMap σ).length ∧
      ((bs.flatMap σ).drop i).take (d + 1) = σ b := by
  induction bs with
  | nil => simp at hb
  | cons x xs ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 hb with rfl | hxs
    · have hpos : 0 < (σ b).length := List.length_pos_iff_ne_nil.2 hne
      refine ⟨0, (σ b).length - 1, ?_, ?_, ?_⟩
      · rw [List.length_append]; omega
      · rw [List.length_append]; omega
      · rw [List.drop_zero, show (σ b).length - 1 + 1 = (σ b).length by omega,
          List.take_append_of_le_length le_rfl, List.take_length]
    · obtain ⟨i, d, hi, hd, hslice⟩ := ih hxs
      refine ⟨(σ x).length + i, d, ?_, ?_, ?_⟩
      · rw [List.length_append]; omega
      · rw [List.length_append]; omega
      · rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
          Nat.add_sub_cancel_left]
        exact hslice

private theorem sum_target_lengths_le_enc (sys : StringEquationsSystem) :
    (sys.equations.map fun eq ↦ eq.target.length).sum ≤ (encStringEquations sys).length := by
  rw [encStringEquations_apply]
  induction sys.equations with
  | nil => simp
  | cons eq rest ih =>
    have htl : ∀ ts : List ℕ, ts.length ≤ (encList encNat ts).length := by
      intro ts
      induction ts with
      | nil => simp
      | cons _ _ iht =>
        simp only [List.length_cons, encList_cons, List.length_append, length_frame]; omega
    have := htl eq.target
    simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame,
      encStringEquation_apply, length_encPair]
    omega

private theorem maxTargetLen_le_enc (sys : StringEquationsSystem) :
    sys.maxTargetLen ≤ (encStringEquations sys).length := by
  simp only [StringEquationsSystem.maxTargetLen_eq]
  have hfold_le : ∀ (l : List ℕ) (init B : ℕ),
    init ≤ B → (∀ x ∈ l, x ≤ B) →
      l.foldl max init ≤ B := by
    intro l init B hi hl
    induction l generalizing init with
    | nil => exact hi
    | cons a ls ihl =>
      exact ihl (max init a) (max_le hi (hl a List.mem_cons_self)) fun y hy ↦
        hl y (List.mem_cons_of_mem a hy)
  refine hfold_le _ 0 _ (Nat.zero_le _) fun x hx ↦ ?_
  obtain ⟨eq, heq, rfl⟩ := List.mem_map.1 hx
  have hmem : eq.target.length ≤ (sys.equations.map fun e ↦ e.target.length).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨eq, heq, rfl⟩)
  exact hmem.trans (sum_target_lengths_le_enc sys)

/-! ### Proposition 1 (`prop:XP`): $\mathcal{O}^*(t^{2k})$ algorithm and `XP` for `k` -/

private def firstEqTarget (sys : StringEquationsSystem) (b : ℕ) : List ℕ :=
  ((sys.equations.filter fun eq ↦ eq.blocks.contains b).getD 0 default).target

private def endpointCert (sys : StringEquationsSystem) (digits : List ℕ) :
    List (ℕ × List ℕ) :=
  (List.range sys.numBlocks).map fun m ↦
    let b := sys.blockVars.getD m 0
    let T := firstEqTarget sys b
    (b, (T.drop (digits.getD (2 * m) 0)).take (digits.getD (2 * m + 1) 0 + 1))

private def checkEndpointCode (sys : StringEquationsSystem) (code : ℕ) : Bool :=
  let B := max 1 sys.maxTargetLen
  let digits := radixDecode B (2 * sys.numBlocks) code
  let cert := endpointCert sys digits
  wellFormedBool sys &&
    (sys.blockVars.all fun b ↦ decide (1 ≤ (lookupCert cert b).length)) &&
    (sys.equations.all fun eq ↦ evalBlocks (lookupCert cert) eq.blocks == eq.target)

private def xp1Rounds (sys : StringEquationsSystem) : ℕ :=
  if wellFormedBool sys then (max 1 sys.maxTargetLen) ^ (2 * sys.numBlocks) else 0

private abbrev XP1State := StringEquationsSystem × (ℕ × Bool)

private abbrev encXP1State : XP1State ↪ List Bool :=
  encPair encStringEquations (encPair encNat encBool)

private def xp1Init (sys : StringEquationsSystem) : XP1State :=
  (sys, (0, false))

private def xp1Step (st : XP1State) : XP1State :=
  (st.1, (st.2.1 + 1, st.2.2 || checkEndpointCode st.1 st.2.1))

/-- Executable $\mathcal{O}^*(t^{2k})$ brute-force decider for `StringEquations`. -/
def solveStringEquationsXP (sys : StringEquationsSystem) : Bool :=
  (xp1Step^[xp1Rounds sys] (xp1Init sys)).2.2

private theorem xp1Step_iterate (sys : StringEquationsSystem) (j : ℕ) :
    xp1Step^[j] (xp1Init sys) =
      (sys, (j, (List.range j).any (checkEndpointCode sys))) := by
  induction j with
  | zero => simp [xp1Init]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, xp1Step, List.range_succ, List.any_append,
      List.any_cons, List.any_nil, Bool.or_false]

private theorem two_digit_flatMap_getD (k : ℕ) (f g : ℕ → ℕ) :
    ∀ m < k,
      ((List.range k).flatMap fun x ↦ [f x, g x]).getD (2 * m) 0 = f m ∧
        ((List.range k).flatMap fun x ↦ [f x, g x]).getD (2 * m + 1) 0 = g m := by
  induction k with
  | zero => intro m hm; simp at hm
  | succ k ih =>
    intro m hm
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen_pre : ((List.range k).flatMap fun x ↦ [f x, g x]).length = 2 * k := by
      clear ih hm
      induction k with
      | zero => simp
      | succ k' ihk => simp [List.range_succ, ihk]; omega
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
    · have h1 : 2 * m < ((List.range k).flatMap fun x ↦ [f x, g x]).length := by omega
      have h2 : 2 * m + 1 < ((List.range k).flatMap fun x ↦ [f x, g x]).length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
        List.getElem?_append_left h2]
      simpa [List.getD_eq_getElem?_getD] using ih m hlt
    · simp [List.getD_eq_getElem?_getD, hlen_pre]

private theorem exists_endpointDigits_of_satisfies {sys : StringEquationsSystem}
    {σ : ℕ → List ℕ} {B : ℕ}
    (hne : ∀ b ∈ sys.blockVars, σ b ≠ [])
    (heqs : ∀ eq ∈ sys.equations, evalBlocks σ eq.blocks = eq.target)
    (hB : ∀ eq ∈ sys.equations, eq.target.length ≤ B) :
    ∃ digits : List ℕ, digits.length = 2 * sys.numBlocks ∧ (∀ d ∈ digits, d < B) ∧
      ∀ b ∈ sys.blockVars, lookupCert (endpointCert sys digits) b = σ b := by
  have hex_pair : ∀ m < sys.numBlocks, ∃ p : ℕ × ℕ,
      p.1 < B ∧ p.2 < B ∧
        ((firstEqTarget sys (sys.blockVars.getD m 0)).drop p.1).take (p.2 + 1) =
          σ (sys.blockVars.getD m 0) := by
    intro m hm
    have hm' : m < sys.blockVars.length := hm
    have hget_b : sys.blockVars.getD m 0 = sys.blockVars[m] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm']
    rw [hget_b]
    set b := sys.blockVars[m]
    have hb_mem : b ∈ sys.blockVars := List.getElem_mem hm'
    obtain ⟨eq0, heq0, hb_eq0⟩ := StringEquationsSystem.mem_blockVars_iff.1 hb_mem
    set filt := sys.equations.filter fun eq ↦ eq.blocks.contains b
    have hfilt_ne : filt ≠ [] := by
      intro hnil
      have : eq0 ∈ filt := List.mem_filter.2 ⟨heq0, List.contains_iff_mem.2 hb_eq0⟩
      rw [hnil] at this; simp at this
    have h0_lt : 0 < filt.length := List.length_pos_iff_ne_nil.2 hfilt_ne
    let eq1 := filt[0]
    obtain ⟨heq1_sys, hb_eq1⟩ := List.mem_filter.1 (List.getElem_mem h0_lt)
    rw [List.contains_iff_mem] at hb_eq1
    have hfirst_eq : firstEqTarget sys b = eq1.target := by
      change (filt.getD 0 default).target = filt[0].target
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0_lt]
    rw [hfirst_eq]
    have heval1 : eq1.blocks.flatMap σ = eq1.target := heqs eq1 heq1_sys
    obtain ⟨i, d, hi, hd, hslice⟩ := exists_drop_take_of_flatMap hb_eq1 (hne b hb_mem)
    rw [heval1] at hi hd hslice
    have ht_le : eq1.target.length ≤ B := hB eq1 heq1_sys
    exact ⟨(i, d), hi.trans_le ht_le, hd.trans_le ht_le, hslice⟩
  classical
  choose! pairFn hpair1 hpair2 hpairSlice using hex_pair
  let digits : List ℕ := (List.range sys.numBlocks).flatMap fun m ↦ [(pairFn m).1, (pairFn m).2]
  have hlen : digits.length = 2 * sys.numBlocks := by
    have h2 : ∀ l : List ℕ, ∀ f g : ℕ → ℕ,
        (l.flatMap fun m ↦ [f m, g m]).length = 2 * l.length := by
      intro l f g
      induction l with
      | nil => simp
      | cons _ ls ih => simp [List.flatMap_cons, ih]; omega
    have h := h2 (List.range sys.numBlocks) (fun m ↦ (pairFn m).1) (fun m ↦ (pairFn m).2)
    rw [List.length_range] at h
    exact h
  refine ⟨digits, hlen, ?_, ?_⟩
  · intro d hd
    simp only [digits, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    obtain ⟨m, hm, rfl | rfl⟩ := hd
    · exact hpair1 m hm
    · exact hpair2 m hm
  · intro b hb
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hb
    have hm_nb : m < sys.numBlocks := hm
    have hidx_fn : endpointCert sys digits =
        sys.blockVars.map fun x ↦
          let idx := sys.blockVars.idxOf x
          (x, ((firstEqTarget sys x).drop (digits.getD (2 * idx) 0)).take
            (digits.getD (2 * idx + 1) 0 + 1)) := by
      refine List.ext_getElem (by simp [endpointCert, StringEquationsSystem.numBlocks_eq])
        fun i h1 h2 ↦ ?_
      simp only [endpointCert, List.length_map, List.length_range,
        StringEquationsSystem.numBlocks_eq] at h1
      have hidx : sys.blockVars.idxOf sys.blockVars[i] = i :=
        List.Nodup.idxOf_getElem sys.nodup_blockVars i h1
      simp [endpointCert, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, hidx]
    rw [hidx_fn, lookupCert_map_of_mem sys.nodup_blockVars _ (List.getElem_mem hm)]
    have hidx_m : List.idxOf sys.blockVars[m] sys.blockVars = m := by
      convert List.Nodup.idxOf_getElem sys.nodup_blockVars m hm
    obtain ⟨hd1, hd2⟩ :=
      two_digit_flatMap_getD sys.numBlocks (fun m ↦ (pairFn m).1) (fun m ↦ (pairFn m).2) m hm_nb
    have hslice_m := hpairSlice m hm_nb
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
      Option.getD_some] at hslice_m
    change ((firstEqTarget sys sys.blockVars[m]).drop
        (digits.getD (2 * List.idxOf sys.blockVars[m] sys.blockVars) 0)).take
      (digits.getD (2 * List.idxOf sys.blockVars[m] sys.blockVars + 1) 0 + 1) = σ sys.blockVars[m]
    rw [hidx_m, hd1, hd2]
    exact hslice_m

/-- Correctness of `solveStringEquationsXP`. -/
theorem solveStringEquationsXP_eq_true_iff (sys : StringEquationsSystem) :
    solveStringEquationsXP sys = true ↔ sys ∈ StringEquations := by
  unfold solveStringEquationsXP
  rw [xp1Step_iterate]
  dsimp only
  rw [List.any_eq_true]
  constructor
  · rintro ⟨code, _, hchk⟩
    simp only [checkEndpointCode, Bool.and_eq_true, wellFormedBool_eq_true_iff,
      List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    exact ⟨hchk.1.1,
      lookupCert (endpointCert sys (radixDecode (max 1 sys.maxTargetLen)
        (2 * sys.numBlocks) code)),
      fun b hb ↦ List.ne_nil_of_length_pos (hchk.1.2 b hb), hchk.2⟩
  · rintro ⟨hwf, σ, hne, heqs⟩
    have hwf_b : wellFormedBool sys = true := wellFormedBool_eq_true_iff.2 hwf
    let B := max 1 sys.maxTargetLen
    have hBp : 0 < B := by simp [B]
    obtain ⟨qDigits, hq_len, hq_lt, hlookup_all⟩ :=
      exists_endpointDigits_of_satisfies hne heqs fun eq heq ↦
        (sys.target_length_le_maxTargetLen heq).trans (le_max_right 1 _)
    obtain ⟨code, hcode_lt, hdec⟩ := exists_code_radixDecode hBp hq_lt
    rw [hq_len] at hcode_lt hdec
    have hrounds : xp1Rounds sys = B ^ (2 * sys.numBlocks) := by simp [xp1Rounds, hwf_b, B]
    refine ⟨code, List.mem_range.2 (hrounds ▸ hcode_lt), ?_⟩
    simp only [checkEndpointCode, B, hdec, Bool.and_eq_true, hwf_b, true_and,
      List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨fun b hb ↦ ?_, fun eq heq ↦ ?_⟩
    · rw [hlookup_all b hb]; exact List.length_pos_iff_ne_nil.2 (hne b hb)
    · have heval_eq : evalBlocks (lookupCert (endpointCert sys qDigits)) eq.blocks =
          evalBlocks σ eq.blocks :=
        List.flatMap_congr fun b hb ↦
          hlookup_all b (StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq, hb⟩)
      exact heval_eq.trans (heqs eq heq)

private theorem computableInPolyTime_firstEqTarget :
    ComputableInPolyTime (fun q : StringEquationsSystem × ℕ ↦ firstEqTarget q.1 q.2)
      (encPair encStringEquations encNat) (encList encNat) := by
  unfold firstEqTarget
  have hfilt : ComputableInPolyTime
      (fun q : StringEquationsSystem × ℕ ↦
        q.1.equations.filter fun eq ↦ eq.blocks.contains q.2)
      (encPair encStringEquations encNat) (encList encStringEquation) := by
    refine ComputableInPolyTime.filterWithInput
      (computableInPolyTime_sys_equations (.fst _ _)) ?_
    exact ComputableInPolyTime.contains
      (computableInPolyTime_eq_blocks (.snd _ _))
      ((ComputableInPolyTime.snd encStringEquations encNat).comp (.fst _ _))
  exact computableInPolyTime_eq_target
    (ComputableInPolyTime.listGetDWithInput (encA := encStringEquation)
      hfilt (ComputableInPolyTime.const 0) default)

private theorem computableInPolyTime_endpointCert {γ : Type} {encIn : γ ↪ List Bool}
    {sys : γ → StringEquationsSystem} {digits : γ → List ℕ}
    (hsys : ComputableInPolyTime sys encIn encStringEquations)
    (hdig : ComputableInPolyTime digits encIn (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ endpointCert (sys a) (digits a))
      encIn (encList (encPair encNat (encList encNat))) := by
  unfold endpointCert
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (computableInPolyTime_numBlocks hsys)) ?_
  let encQ := encPair encIn encUnary
  have hm : ComputableInPolyTime (fun z : γ × ℕ ↦ z.2) encQ encUnary := .snd _ _
  have hsysQ := hsys.comp (.fst encIn encUnary)
  have hdigQ := hdig.comp (.fst encIn encUnary)
  have hb := ComputableInPolyTime.listGetDWithInput (encA := encNat)
    (computableInPolyTime_blockVars hsysQ) hm 0
  have hT := computableInPolyTime_firstEqTarget.comp (hsysQ.prod hb)
  have h2m := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hm)
  have h2m1 := ComputableInPolyTime.unary_add' h2m (ComputableInPolyTime.const 1)
  have hst := ComputableInPolyTime.listGetDWithInput (encA := encUnary) hdigQ h2m 0
  have hln := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.listGetDWithInput (encA := encUnary) hdigQ h2m1 0)
    (ComputableInPolyTime.const 1)
  exact hb.prod (computableInPolyTime_listSlice hT hst hln)

private theorem computableInPolyTime_checkEndpointCode :
    ComputableInPolyTime (fun p : StringEquationsSystem × ℕ ↦ checkEndpointCode p.1 p.2)
      (encPair encStringEquations encNat) encBool := by
  let encP := encPair encStringEquations encNat
  have hsys : ComputableInPolyTime Prod.fst encP encStringEquations := .fst _ _
  have hcode : ComputableInPolyTime Prod.snd encP encNat := .snd _ _
  have hB : ComputableInPolyTime (fun p : StringEquationsSystem × ℕ ↦ max 1 p.1.maxTargetLen)
      encP encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.const 1).prod (computableInPolyTime_maxTargetLen hsys))
  have h2k : ComputableInPolyTime (fun p : StringEquationsSystem × ℕ ↦ 2 * p.1.numBlocks)
      encP encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 2).prod (computableInPolyTime_numBlocks hsys))
  have hcert := computableInPolyTime_endpointCert hsys
    (computableInPolyTime_radixDecode_bin hB h2k hcode)
  have hwf := computableInPolyTime_wellFormedBool hsys
  have hne : ComputableInPolyTime
      (fun p : StringEquationsSystem × ℕ ↦
        let cert := endpointCert p.1
          (radixDecode (max 1 p.1.maxTargetLen) (2 * p.1.numBlocks) p.2)
        p.1.blockVars.all fun b ↦ decide (1 ≤ (lookupCert cert b).length))
      encP encBool := by
    refine ComputableInPolyTime.allWithInput (computableInPolyTime_blockVars hsys) ?_
    exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1)
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_lookupCert_pair (hcert.comp (.fst encP encNat)) (.snd encP encNat)))
  have heqs : ComputableInPolyTime
      (fun p : StringEquationsSystem × ℕ ↦
        let cert := endpointCert p.1
          (radixDecode (max 1 p.1.maxTargetLen) (2 * p.1.numBlocks) p.2)
        p.1.equations.all fun eq ↦ evalBlocks (lookupCert cert) eq.blocks == eq.target)
      encP encBool := by
    refine ComputableInPolyTime.allWithInput (computableInPolyTime_sys_equations hsys) ?_
    have hev := computableInPolyTime_evalBlocks_cert
      (hcert.comp (.fst encP encStringEquation))
      (computableInPolyTime_eq_blocks (.snd encP encStringEquation))
    exact (ComputableInPolyTime.decide_eq' hev
      (computableInPolyTime_eq_target (.snd encP encStringEquation))).of_enc_eq fun _ ↦ by
        simp [Bool.beq_eq_decide_eq]
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hwf hne) heqs

/-- **Proposition 1 (`prop:XP`, $\mathcal{O}^*(t^{2k})$ bound, `arXiv:2104.14171`, §3)**:
`StringEquations` is decidable in time $\mathcal{O}((\max(1, t))^{2k} \cdot (|\mathcal{E}| + 1)^e)$
on a multi-tape Turing machine (with $\max(1, t)^{2k} = t^{2k}$ on every well-formed system). -/
theorem prop_1_StringEquations_time_t_pow_2k :
    ∃ e : ℕ,
      DecidableInTimeO StringEquations encStringEquations
        (fun sys ↦ ((max 1 sys.maxTargetLen : ℝ) ^ (2 * sys.numBlocks)) *
          ((encStringEquations sys).length + 1 : ℝ) ^ e) ∧
      ∀ sys : StringEquationsSystem, sys.WellFormed →
        (max 1 sys.maxTargetLen) ^ (2 * sys.numBlocks) =
          sys.maxTargetLen ^ (2 * sys.numBlocks) := by
  have hN_poly : ComputableInPolyTime xp1Rounds encStringEquations encNat := by
    unfold xp1Rounds
    have hwf := computableInPolyTime_wellFormedBool ComputableInPolyTime.id'
    have hB_bin := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_max.comp
        ((ComputableInPolyTime.const 1).prod
          (computableInPolyTime_maxTargetLen ComputableInPolyTime.id')))
    have h2k := ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 2).prod
        (computableInPolyTime_numBlocks ComputableInPolyTime.id'))
    exact ComputableInPolyTime.ite' hwf
      (ComputableInPolyTime.binary_pow' hB_bin h2k)
      (ComputableInPolyTime.const 0)
  have hinit_poly : ComputableInPolyTime xp1Init encStringEquations encXP1State :=
    ComputableInPolyTime.id'.prod
      ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const false))
  have hstep_poly : ComputableInPolyTime xp1Step encXP1State encXP1State := by
    unfold xp1Step
    have hs1 : ComputableInPolyTime Prod.fst encXP1State encStringEquations := .fst _ _
    have hs2 : ComputableInPolyTime Prod.snd encXP1State (encPair encNat encBool) := .snd _ _
    have hc := hs2.fst'
    have hf := hs2.snd'
    have hc1 := ComputableInPolyTime.binary_add' hc (ComputableInPolyTime.const 1)
    have hchk := computableInPolyTime_checkEndpointCode.comp (hs1.prod hc)
    exact hs1.prod (hc1.prod (ComputableInPolyTime.bool_or' hf hchk))
  have hsnd_poly : ComputableInPolyTime (fun st : XP1State ↦ st.2.2) encXP1State encBool :=
    (ComputableInPolyTime.snd encStringEquations (encPair encNat encBool)).snd'
  obtain ⟨dN, _, hN_deg⟩ := hN_poly.exists_degree
  obtain ⟨dI, _, hI_deg⟩ := hinit_poly.exists_degree
  obtain ⟨dS, _, hS_deg⟩ := hstep_poly.exists_degree
  obtain ⟨dP, _, hP_deg⟩ := hsnd_poly.exists_degree
  have hk_le_L : ∀ sys : StringEquationsSystem,
      sys.numBlocks ≤ (encStringEquations sys).length := by
    intro sys
    simp only [StringEquationsSystem.numBlocks_eq, StringEquationsSystem.blockVars_eq]
    refine (length_distinctBlocks_le _).trans ?_
    rw [encStringEquations_apply]
    induction sys.equations with
    | nil => simp
    | cons eq rest ih =>
      have hbl : ∀ bs : List ℕ, bs.length ≤ (encList encNat bs).length := by
        intro bs
        induction bs with
        | nil => simp
        | cons _ _ ihb =>
          simp only [List.length_cons, encList_cons, List.length_append, length_frame]; omega
      have := hbl eq.blocks
      simp only [List.flatMap_cons, List.length_append, encList_cons, length_frame,
        encStringEquation_apply, length_encPair]
      omega
  have hencNat_le_size : ∀ n : ℕ, (encNat n).length ≤ n.size + 1 := by
    intro n
    have h1 : (encNat n).length = n.bits.length := rfl
    rw [h1, ← Nat.size_eq_bits_len]; omega
  have hN_len_le : ∀ sys : StringEquationsSystem,
      (encNat (xp1Rounds sys)).length ≤ 6 * ((encStringEquations sys).length + 2) ^ 2 := by
    intro sys
    set L := (encStringEquations sys).length
    have htL := maxTargetLen_le_enc sys
    have hkL := hk_le_L sys
    have hrounds_le : xp1Rounds sys ≤ (L + 1) ^ (2 * L) := by
      unfold xp1Rounds
      split_ifs
      · have hB_le : max 1 sys.maxTargetLen ≤ L + 1 := max_le (by omega) (by omega)
        exact (Nat.pow_le_pow_left hB_le _).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      · exact Nat.zero_le _
    calc (encNat (xp1Rounds sys)).length
        ≤ (encNat ((L + 1) ^ (2 * L))).length := length_encNat_mono hrounds_le
      _ ≤ ((L + 1) ^ (2 * L)).size + 1 := hencNat_le_size _
      _ ≤ 2 * L * (L + 1).size + 2 := by have := Nat.size_pow_le (L + 1) (2 * L); omega
      _ ≤ 2 * L * (L + 1) + 2 := by have := Nat.size_le_self (L + 1); nlinarith
      _ ≤ 6 * (L + 2) ^ 2 := by nlinarith
  let stateLenBound (sys : StringEquationsSystem) : ℕ :=
    20 * ((encStringEquations sys).length + 2) ^ 2
  have hstate : ∀ sys : StringEquationsSystem, ∀ j ≤ xp1Rounds sys,
      (encXP1State (xp1Step^[j] (xp1Init sys))).length ≤ stateLenBound sys := by
    intro sys j hj
    rw [xp1Step_iterate]
    have hj_len : (encNat j).length ≤ 6 * ((encStringEquations sys).length + 2) ^ 2 :=
      (length_encNat_mono hj).trans (hN_len_le sys)
    simp only [encXP1State, length_encPair, encBool_apply, List.length_singleton, stateLenBound]
    nlinarith
  let roundBound (sys : StringEquationsSystem) : ℕ := (stateLenBound sys + 1) ^ dS
  have hiter_inO := ComputableInO.iterate
    (Tn := fun sys ↦ ((encStringEquations sys).length + 1) ^ dN)
    (Sn := fun sys ↦ ((encStringEquations sys).length + 1) ^ dN)
    (Ti := fun sys ↦ ((encStringEquations sys).length + 1) ^ dI)
    (Si := fun sys ↦ ((encStringEquations sys).length + 1) ^ dI)
    (Ts := fun st ↦ ((encXP1State st).length + 1) ^ dS)
    (Ss := fun st ↦ ((encXP1State st).length + 1) ^ dS)
    (R := roundBound) (Q := roundBound) (B := stateLenBound)
    hN_deg.inO hI_deg.inO hS_deg.inO
    (fun sys j hj ↦ Nat.pow_le_pow_left (Nat.add_le_add_right (hstate sys j hj) 1) dS)
    (fun sys j hj ↦ Nat.pow_le_pow_left (Nat.add_le_add_right (hstate sys j hj) 1) dS)
    hstate
  have hsolve_inO : ComputableInO solveStringEquationsXP encStringEquations encBool _ _ :=
    hP_deg.inO.comp hiter_inO
  let e : ℕ := dN + dI + 2 * dS + 2 * dP + 8
  let C_tot : ℕ := 2 + 2 * (81 ^ dS + 981) + 81 ^ dP
  refine ⟨e, ?_, ?_⟩
  · refine DecidableInTimeO.mono
      (DecidableInTimeO.of_computableInO hsolve_inO
        (fun sys ↦ (solveStringEquationsXP_eq_true_iff sys).symm) fun _ ↦ le_rfl)
      C_tot
      (fun sys ↦ ?_)
      (fun sys ↦ by positivity)
    set L := (encStringEquations sys).length
    set P_exp : ℕ := (max 1 sys.maxTargetLen) ^ (2 * sys.numBlocks)
    have hP_pos : 1 ≤ P_exp := Nat.one_le_pow _ _ (by simp)
    have hrounds_le : xp1Rounds sys ≤ P_exp := by
      unfold xp1Rounds; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
    have hSL_le : stateLenBound sys + 1 ≤ 81 * (L + 1) ^ 2 := by
      dsimp only [stateLenBound, L]; ring_nf; omega
    have hN_sq : ((encNat (xp1Rounds sys)).length + 1) ^ 2 ≤ 900 * (L + 1) ^ 4 := by
      have h1 := hN_len_le sys
      have hsq : 6 * (L + 2) ^ 2 + 1 ≤ 30 * (L + 1) ^ 2 := by ring_nf; omega
      have h2 : (encNat (xp1Rounds sys)).length + 1 ≤ 30 * (L + 1) ^ 2 := by
        dsimp only [L] at h1 hsq ⊢; omega
      calc ((encNat (xp1Rounds sys)).length + 1) ^ 2
          ≤ (30 * (L + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = 900 * (L + 1) ^ 4 := by ring
    have hround_le : roundBound sys ≤ (81 ^ dS) * (L + 1) ^ (2 * dS) := by
      dsimp only [roundBound]
      calc (stateLenBound sys + 1) ^ dS
          ≤ (81 * (L + 1) ^ 2) ^ dS := Nat.pow_le_pow_left hSL_le dS
        _ = 81 ^ dS * (L + 1) ^ (2 * dS) := by rw [mul_pow, ← pow_mul]
    have hiter_len : (encXP1State (xp1Step^[xp1Rounds sys] (xp1Init sys))).length + 1 ≤
        81 * (L + 1) ^ 2 := (Nat.add_le_add_right (hstate sys _ le_rfl) 1).trans hSL_le
    have hproj_le : ((encXP1State (xp1Step^[xp1Rounds sys] (xp1Init sys))).length + 1) ^ dP ≤
        81 ^ dP * (L + 1) ^ (2 * dP) := by
      calc ((encXP1State (xp1Step^[xp1Rounds sys] (xp1Init sys))).length + 1) ^ dP
          ≤ (81 * (L + 1) ^ 2) ^ dP := Nat.pow_le_pow_left hiter_len dP
        _ = 81 ^ dP * (L + 1) ^ (2 * dP) := by rw [mul_pow, ← pow_mul]
    have hpow_dN : (L + 1) ^ dN ≤ P_exp * (L + 1) ^ e :=
      (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)).trans
        (Nat.le_mul_of_pos_left _ hP_pos)
    have hpow_dI : (L + 1) ^ dI ≤ P_exp * (L + 1) ^ e :=
      (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)).trans
        (Nat.le_mul_of_pos_left _ hP_pos)
    have hpow_dP : 81 ^ dP * (L + 1) ^ (2 * dP) ≤ 81 ^ dP * (P_exp * (L + 1) ^ e) := by
      refine Nat.mul_le_mul_left _ ?_
      exact (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)).trans
        (Nat.le_mul_of_pos_left _ hP_pos)
    have hmid_le : roundBound sys + stateLenBound sys +
        ((encNat (xp1Rounds sys)).length + 1) ^ 2 ≤
        (81 ^ dS + 981) * (L + 1) ^ (2 * dS + 4) := by
      have h1 : (L + 1) ^ (2 * dS) ≤ (L + 1) ^ (2 * dS + 4) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : (L + 1) ^ 2 ≤ (L + 1) ^ (2 * dS + 4) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (L + 1) ^ 4 ≤ (L + 1) ^ (2 * dS + 4) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hB_le : stateLenBound sys ≤ 81 * (L + 1) ^ 2 := by omega
      have hr' := hround_le.trans (Nat.mul_le_mul_left (81 ^ dS) h1)
      nlinarith
    have hloop_le : (xp1Rounds sys + 1) *
        (roundBound sys + stateLenBound sys + ((encNat (xp1Rounds sys)).length + 1) ^ 2) ≤
        2 * (81 ^ dS + 981) * (P_exp * (L + 1) ^ e) := by
      have hr1 : xp1Rounds sys + 1 ≤ 2 * P_exp := by omega
      have hexp_le : (L + 1) ^ (2 * dS + 4) ≤ (L + 1) ^ e :=
        Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)
      calc (xp1Rounds sys + 1) *
            (roundBound sys + stateLenBound sys + ((encNat (xp1Rounds sys)).length + 1) ^ 2)
          ≤ (2 * P_exp) * ((81 ^ dS + 981) * (L + 1) ^ (2 * dS + 4)) :=
            Nat.mul_le_mul hr1 hmid_le
        _ ≤ (2 * P_exp) * ((81 ^ dS + 981) * (L + 1) ^ e) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hexp_le)
        _ = 2 * (81 ^ dS + 981) * (P_exp * (L + 1) ^ e) := by ring
    have hnat_tot :
        (L + 1) ^ dN + (L + 1) ^ dI +
          (xp1Rounds sys + 1) *
            (roundBound sys + stateLenBound sys + ((encNat (xp1Rounds sys)).length + 1) ^ 2) +
          ((encXP1State (xp1Step^[xp1Rounds sys] (xp1Init sys))).length + 1) ^ dP ≤
        C_tot * (P_exp * (L + 1) ^ e) := by
      have hproj_tot := hproj_le.trans hpow_dP
      dsimp only [C_tot]
      nlinarith
    have hcast :
        (((L + 1) ^ dN + (L + 1) ^ dI +
          (xp1Rounds sys + 1) *
            (roundBound sys + stateLenBound sys + ((encNat (xp1Rounds sys)).length + 1) ^ 2) +
          ((encXP1State (xp1Step^[xp1Rounds sys] (xp1Init sys))).length + 1) ^ dP : ℕ) : ℝ) ≤
        ((C_tot * (P_exp * (L + 1) ^ e) : ℕ) : ℝ) := by
      exact_mod_cast hnat_tot
    have hC_nn : (0 : ℝ) ≤ (C_tot : ℝ) := Nat.cast_nonneg C_tot
    dsimp only [P_exp, L] at hcast ⊢
    push_cast at hcast ⊢
    linarith
  · intro sys hwf
    rcases Nat.eq_zero_or_pos sys.numBlocks with hk0 | hkpos
    · simp [hk0]
    · have hb0 : 0 < sys.blockVars.length := hkpos
      obtain ⟨eq, heq, -⟩ :=
        StringEquationsSystem.mem_blockVars_iff.1 (List.getElem_mem hb0)
      have ht_pos : 1 ≤ eq.target.length :=
        List.length_pos_iff_ne_nil.2 (hwf eq heq).1
      have hmax : 1 ≤ sys.maxTargetLen :=
        ht_pos.trans (sys.target_length_le_maxTargetLen heq)
      rw [max_eq_right hmax]

/-- **Proposition 1 (`prop:XP`, `XP` membership for parameter `k`, `arXiv:2104.14171`, §3)**:
`StringEquations` belongs to `XP` when parameterized by the number of block variables `k`. -/
theorem prop_1_StringEquations_mem_XP :
    StringEquations ∈ XP encStringEquations StringEquationsSystem.numBlocks := by
  obtain ⟨e, hO_dec, -⟩ := prop_1_StringEquations_time_t_pow_2k
  obtain ⟨g, t, c, hg, hg_iff, ht_le⟩ := hO_dec.exists_computableInO
  refine mem_XP_iff_exists_computableInO.2
    ⟨g, fun _ ↦ 2 * c, fun k ↦ 2 * k + e, ?_, hg_iff⟩
  refine hg.mono_le (fun sys ↦ ?_) (fun sys ↦ ?_)
  all_goals
    set L := (encStringEquations sys).length
    have ht_L : max 1 sys.maxTargetLen ≤ L + 1 := by
      have := maxTargetLen_le_enc sys; omega
    have hpow_le : (max 1 sys.maxTargetLen) ^ (2 * sys.numBlocks) * (L + 1) ^ e ≤
        (L + 1) ^ (2 * sys.numBlocks + e) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht_L _)
    have hreal := ht_le sys
    have hnat : t sys ≤ c * ((max 1 sys.maxTargetLen) ^ (2 * sys.numBlocks) * (L + 1) ^ e) + c := by
      exact_mod_cast hreal
    have h1 : 1 ≤ (L + 1) ^ (2 * sys.numBlocks + e) := Nat.one_le_pow _ _ (by omega)
    have hmul := Nat.mul_le_mul_left c hpow_le
    have hc_le : c ≤ c * (L + 1) ^ (2 * sys.numBlocks + e) := Nat.le_mul_of_pos_right c h1
    dsimp only
    nlinarith

/-! ### Proposition 2 (`prop:del+k-XP`): `StringEquationsWithDeletions ∈ XP` for `k + d` -/

private def eqTargetOffset (sys : StringEquationsSystem) (i : ℕ) : ℕ :=
  ((sys.equations.take i).map fun eq ↦ eq.target.length).sum

private def reducedTargets (sys : StringEquationsSystem) (delSet : List ℕ) : List (List ℕ) :=
  (List.range sys.numEquations).map fun i ↦
    let T := (sys.equations.getD i default).target
    let off := eqTargetOffset sys i
    ((List.range T.length).filter fun p ↦ !delSet.contains (off + p)).map fun p ↦ T.getD p 0

private def delKTPrimes (inst : StringEquationsWithDeletionsInstance) (code : ℕ) : List (List ℕ) :=
  let sys := inst.system
  let M := (sys.equations.map fun eq ↦ eq.target.length).sum
  let d' := min M inst.maxDeletions
  reducedTargets sys ((radixDecode (M + 1) (d' + 2 * sys.numBlocks) code).take d')

private def delKCert (inst : StringEquationsWithDeletionsInstance) (code : ℕ) :
    List (ℕ × List ℕ) :=
  let sys := inst.system
  let M := (sys.equations.map fun eq ↦ eq.target.length).sum
  let d' := min M inst.maxDeletions
  let tPrimes := delKTPrimes inst code
  let redSys : StringEquationsSystem :=
    ⟨(List.range sys.numEquations).map fun i ↦
      ⟨tPrimes.getD i [], (sys.equations.getD i default).blocks⟩⟩
  endpointCert redSys ((radixDecode (M + 1) (d' + 2 * sys.numBlocks) code).drop d')

private def checkDelKBranch (inst : StringEquationsWithDeletionsInstance) (code : ℕ) : Bool :=
  let sys := inst.system
  let tPrimes := delKTPrimes inst code
  let cert := delKCert inst code
  wellFormedBool sys &&
    (sys.blockVars.all fun b ↦ decide (1 ≤ (lookupCert cert b).length)) &&
    ((List.range sys.numEquations).all fun i ↦
      evalBlocks (lookupCert cert) (sys.equations.getD i default).blocks == tPrimes.getD i [])

private def searchDelKPadded (inst : StringEquationsWithDeletionsInstance) (pad : ℕ) : Bool :=
  (List.range pad).any (checkDelKBranch inst)

private def delKBits (inst : StringEquationsWithDeletionsInstance) : ℕ :=
  let M := (inst.system.equations.map fun eq ↦ eq.target.length).sum
  (min M inst.maxDeletions + 2 * inst.system.numBlocks) * (M + 1).size

private theorem filter_idx_sublist (T : List ℕ) (pred : ℕ → Bool) :
    ((List.range T.length).filter pred).map (fun p ↦ T.getD p 0) <+ T := by
  suffices ∀ (n : ℕ) (h : n ≤ T.length),
      ((List.range n).filter pred).map (fun p ↦ T.getD p 0) <+ T.take n by
    simpa using this T.length le_rfl
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hn_lt : n < T.length := hn
    rw [List.range_succ, List.filter_append, List.map_append,
      List.take_succ_eq_append_getElem hn_lt]
    refine (ih (Nat.le_of_lt hn)).append ?_
    simp only [List.filter_cons, List.filter_nil]
    split_ifs
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn_lt]
    · simp

private theorem exists_del_indices_of_sublist :
    ∀ (T S : List ℕ), S <+ T →
      ∃ D : List ℕ, D.Nodup ∧ (∀ p ∈ D, p < T.length) ∧ D.length = T.length - S.length ∧
        ((List.range T.length).filter fun p ↦ !D.contains p).map (fun p ↦ T.getD p 0) = S
  | [], _, h => by
    rw [List.sublist_nil.1 h]
    exact ⟨[], List.nodup_nil, by simp, rfl, rfl⟩
  | c :: ts, S, h => by
    cases h with
    | cons _ hsub =>
      obtain ⟨D, hnd, hlt, hlen, hrec⟩ := exists_del_indices_of_sublist ts S hsub
      let D' := 0 :: D.map (· + 1)
      have hnd' : D'.Nodup := List.nodup_cons.2 ⟨by simp, hnd.map fun _ _ h ↦ by omega⟩
      have hlt' : ∀ p ∈ D', p < (c :: ts).length := by
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · simp
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
          have := hlt q hq; simp; omega
      have hlen' : D'.length = (c :: ts).length - S.length := by
        have hs_le : S.length ≤ ts.length := hsub.length_le
        simp only [D', List.length_cons, List.length_map, hlen]; omega
      refine ⟨D', hnd', hlt', hlen', ?_⟩
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
      have hc0 : D'.contains 0 = true := by simp [D']
      simp only [hc0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hfilt_shift : ((List.range ts.length).map (· + 1)).filter (fun p ↦ !D'.contains p) =
          ((List.range ts.length).filter fun q ↦ !D.contains q).map (· + 1) := by
        rw [List.filter_map]; congr 1
        exact List.filter_congr fun q _ ↦ by simp [D']
      rw [hfilt_shift, List.map_map]
      have hfn : ((fun p ↦ (c :: ts).getD p 0) ∘ (· + 1)) = fun q ↦ ts.getD q 0 := by
        funext q; simp
      rwa [hfn]
    | @cons_cons S' _ _ hsub =>
      obtain ⟨D, hnd, hlt, hlen, hrec⟩ := exists_del_indices_of_sublist ts S' hsub
      let D' := D.map (· + 1)
      have hnd' : D'.Nodup := hnd.map fun _ _ h ↦ by omega
      have hlt' : ∀ p ∈ D', p < (c :: ts).length := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        have := hlt q hq; simp; omega
      have hlen' : D'.length = (c :: ts).length - (c :: S').length := by simpa [D'] using hlen
      refine ⟨D', hnd', hlt', hlen', ?_⟩
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
      have hc0 : D'.contains 0 = false := by simp [D']
      simp only [hc0, Bool.not_false, ↓reduceIte, List.map_cons, List.getD_cons_zero]
      congr 1
      have hfilt_shift : ((List.range ts.length).map (· + 1)).filter (fun p ↦ !D'.contains p) =
          ((List.range ts.length).filter fun q ↦ !D.contains q).map (· + 1) := by
        rw [List.filter_map]; congr 1
        exact List.filter_congr fun q _ ↦ by simp [D']
      rw [hfilt_shift, List.map_map]
      have hfn : ((fun p ↦ (c :: ts).getD p 0) ∘ (· + 1)) = fun q ↦ ts.getD q 0 := by
        funext q; simp
      rwa [hfn]

private theorem eqTargetOffset_bounds (sys : StringEquationsSystem) :
    (∀ i < sys.numEquations,
      eqTargetOffset sys i + (sys.equations.getD i default).target.length ≤
        (sys.equations.map fun eq ↦ eq.target.length).sum) ∧
    (∀ i j, i < j → j < sys.numEquations →
      eqTargetOffset sys i + (sys.equations.getD i default).target.length ≤
        eqTargetOffset sys j) := by
  refine ⟨fun i hi ↦ ?_, fun i j hij hj ↦ ?_⟩
  · have hi_len : i < sys.equations.length := hi
    have hsplit := (List.take_append_drop (i + 1) sys.equations).symm
    have hsum_eq : (sys.equations.map fun eq ↦ eq.target.length).sum =
        ((sys.equations.take (i + 1)).map (·.target.length)).sum +
          ((sys.equations.drop (i + 1)).map (·.target.length)).sum := by
      conv_lhs => rw [hsplit, List.map_append, List.sum_append]
    rw [List.take_succ_eq_append_getElem hi_len, List.map_append, List.sum_append] at hsum_eq
    simp only [eqTargetOffset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len,
      Option.getD_some, List.map_singleton, List.sum_singleton] at hsum_eq ⊢
    omega
  · have hj_len : j < sys.equations.length := hj
    have hi_len : i < sys.equations.length := hij.trans hj_len
    have htake : sys.equations.take j =
        sys.equations.take (i + 1) ++ (sys.equations.drop (i + 1)).take (j - (i + 1)) := by
      rw [← List.take_add, show i + 1 + (j - (i + 1)) = j by omega]
    have hsum_j : eqTargetOffset sys j =
        ((sys.equations.take (i + 1)).map (·.target.length)).sum +
          (((sys.equations.drop (i + 1)).take (j - (i + 1))).map (·.target.length)).sum := by
      unfold eqTargetOffset
      rw [htake, List.map_append, List.sum_append]
    rw [List.take_succ_eq_append_getElem hi_len, List.map_append, List.sum_append] at hsum_j
    simp only [eqTargetOffset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len,
      Option.getD_some, List.map_singleton, List.sum_singleton] at hsum_j ⊢
    omega

private theorem reducedTargets_getD (sys : StringEquationsSystem) (delSet : List ℕ)
    {i : ℕ} (hi : i < sys.numEquations) :
    (reducedTargets sys delSet).getD i [] =
      ((List.range (sys.equations.getD i default).target.length).filter
        fun p ↦ !delSet.contains (eqTargetOffset sys i + p)).map
        fun p ↦ (sys.equations.getD i default).target.getD p 0 := by
  unfold reducedTargets
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem sum_deleted_reducedTargets_le (sys : StringEquationsSystem) (delSet : List ℕ) :
    ((List.range sys.numEquations).map fun i ↦
      (sys.equations.getD i default).target.length -
        ((reducedTargets sys delSet).getD i []).length).sum ≤ delSet.length := by
  classical
  let M := (sys.equations.map fun eq ↦ eq.target.length).sum
  let hitSet : Finset ℕ := (delSet.toFinset).filter (· < M)
  have hcard_le : hitSet.card ≤ delSet.length :=
    (Finset.card_filter_le _ _).trans (List.toFinset_card_le delSet)
  suffices ((List.range sys.numEquations).map fun i ↦
      (sys.equations.getD i default).target.length -
        ((reducedTargets sys delSet).getD i []).length).sum ≤ hitSet.card from
    this.trans hcard_le
  obtain ⟨hoff_lt_M, hoff_order⟩ := eqTargetOffset_bounds sys
  let emb (i : ℕ) : ℕ ↪ ℕ :=
    ⟨fun p ↦ eqTargetOffset sys i + p, fun _ _ h ↦ Nat.add_left_cancel h⟩
  have hemb : ∀ i p, emb i p = eqTargetOffset sys i + p := fun _ _ ↦ rfl
  let segSet (i : ℕ) : Finset ℕ :=
    ((Finset.range (sys.equations.getD i default).target.length).map (emb i)).filter
      (· ∈ delSet.toFinset)
  have hterm_eq : ∀ i < sys.numEquations,
      (sys.equations.getD i default).target.length -
        ((reducedTargets sys delSet).getD i []).length = (segSet i).card := by
    intro i hi
    rw [reducedTargets_getD sys delSet hi, List.length_map]
    set L_i := (sys.equations.getD i default).target.length
    have hcomp := List.length_eq_length_filter_add
      (fun p ↦ !delSet.contains (eqTargetOffset sys i + p)) (l := List.range L_i)
    simp only [Bool.not_not, List.length_range] at hcomp
    have hsub : L_i - ((List.range L_i).filter
        fun p ↦ !delSet.contains (eqTargetOffset sys i + p)).length =
        ((List.range L_i).filter fun p ↦ delSet.contains (eqTargetOffset sys i + p)).length := by
      omega
    rw [hsub]
    have hnd : ((List.range L_i).filter
        fun p ↦ delSet.contains (eqTargetOffset sys i + p)).Nodup :=
      List.nodup_range.sublist List.filter_sublist
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_map (emb i)]
    congr 1
    ext g
    simp only [Finset.mem_map, List.mem_toFinset, List.mem_filter, List.mem_range,
      List.contains_iff_mem, segSet, Finset.mem_filter, Finset.mem_range, hemb]
    exact ⟨fun ⟨p, ⟨hp, hmem⟩, hpg⟩ ↦ ⟨⟨p, hp, hpg⟩, hpg ▸ hmem⟩,
      fun ⟨⟨p, hp, hpg⟩, hmem⟩ ↦ ⟨p, ⟨hp, hpg.symm ▸ hmem⟩, hpg⟩⟩
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range sys.numEquations) segSet := by
    intro i hi j hj hne
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    change Disjoint (segSet i) (segSet j)
    rw [Finset.disjoint_left]
    intro g hgi hgj
    simp only [segSet, Finset.mem_filter, Finset.mem_map, Finset.mem_range, hemb] at hgi hgj
    obtain ⟨⟨pi, hpi, hpi_eq⟩, -⟩ := hgi
    obtain ⟨⟨pj, hpj, hpj_eq⟩, -⟩ := hgj
    rcases lt_or_gt_of_ne hne with hij | hji
    · have := hoff_order i j hij hj; omega
    · have := hoff_order j i hji hi; omega
  have hsum_card : ∀ n ≤ sys.numEquations,
      ((List.range n).map fun i ↦
        (sys.equations.getD i default).target.length -
          ((reducedTargets sys delSet).getD i []).length).sum =
        ((Finset.range n).biUnion segSet).card := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih (Nat.le_of_lt hn), hterm_eq n hn, Finset.range_add_one,
        Finset.biUnion_insert, Finset.card_union_of_disjoint, add_comm]
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj (Finset.mem_range.2 hn) (Finset.mem_range.2 ((Finset.mem_range.1 hj).trans hn))
        (ne_of_gt (Finset.mem_range.1 hj))
  rw [hsum_card sys.numEquations le_rfl]
  refine Finset.card_le_card fun g hg ↦ ?_
  simp only [Finset.mem_biUnion, Finset.mem_range, segSet, Finset.mem_filter,
    Finset.mem_map, hemb] at hg
  obtain ⟨i, hi, ⟨p, hp, hpg⟩, hmem⟩ := hg
  subst hpg
  exact Finset.mem_filter.2 ⟨hmem, (Nat.add_lt_add_left hp _).trans_le (hoff_lt_M i hi)⟩

private theorem searchDelKPadded_eq_true_iff (inst : StringEquationsWithDeletionsInstance) :
    searchDelKPadded inst (2 ^ delKBits inst) = true ↔ inst ∈ StringEquationsWithDeletions := by
  unfold searchDelKPadded
  rw [List.any_eq_true]
  set sys := inst.system
  set M := (sys.equations.map fun eq ↦ eq.target.length).sum
  set B := M + 1
  set d' := min M inst.maxDeletions
  set k := sys.numBlocks
  constructor
  · rintro ⟨code, _, hchk⟩
    simp only [checkDelKBranch, delKTPrimes, delKCert, Bool.and_eq_true, wellFormedBool_eq_true_iff,
      List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
    obtain ⟨⟨hwf, hne⟩, heqs⟩ := hchk
    let coords := radixDecode B (d' + 2 * k) code
    let delSet := coords.take d'
    let endDigits := coords.drop d'
    let tPrimes := reducedTargets sys delSet
    let redSys : StringEquationsSystem :=
      ⟨(List.range sys.numEquations).map fun i ↦
        ⟨tPrimes.getD i [], (sys.equations.getD i default).blocks⟩⟩
    let σ := lookupCert (endpointCert redSys endDigits)
    have heq_list : sys.equations = (List.range sys.numEquations).map
        (fun i ↦ sys.equations.getD i default) :=
      List.ext_getElem (by simp [StringEquationsSystem.numEquations_eq]) fun i h1 _ ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    refine ⟨hwf, σ, fun b hb ↦ List.ne_nil_of_length_pos (of_decide_eq_true (hne b hb)), ?_, ?_⟩
    · intro eq heq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heq
      have hi_ne : i < sys.numEquations := hi
      have hget : sys.equations.getD i default = sys.equations[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ne]
      have hev : evalBlocks σ sys.equations[i].blocks = tPrimes.getD i [] := by
        rw [← hget]; exact heqs i hi_ne
      change evalBlocks σ sys.equations[i].blocks <+ sys.equations[i].target
      rw [hev]
      have hrt := reducedTargets_getD sys delSet hi_ne
      rw [hget] at hrt
      change tPrimes.getD i [] <+ sys.equations[i].target
      rw [show tPrimes = reducedTargets sys delSet from rfl, hrt]
      exact filter_idx_sublist _ _
    · have hmap_eq : (sys.equations.map fun eq ↦ eq.target.length -
        (evalBlocks σ eq.blocks).length) =
          (List.range sys.numEquations).map fun i ↦
            (sys.equations.getD i default).target.length - (tPrimes.getD i []).length := by
        conv_lhs => rw [heq_list]
        rw [List.map_map]
        refine List.map_congr_left fun i hi ↦ ?_
        dsimp only [Function.comp_apply]
        rw [heqs i (List.mem_range.1 hi)]
      rw [hmap_eq]
      have hdel_len : delSet.length ≤ inst.maxDeletions := by
        simp only [delSet, List.length_take]
        exact (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)
      exact (sum_deleted_reducedTargets_le sys delSet).trans hdel_len
  · rintro ⟨hwf, σ, hne, hsub, hdel⟩
    have hwf_b : wellFormedBool sys = true := wellFormedBool_eq_true_iff.2 hwf
    obtain ⟨hoff_lt_M, hoff_order⟩ := eqTargetOffset_bounds sys
    have hex_D : ∀ i < sys.numEquations, ∃ D : List ℕ,
        (∀ p ∈ D, p < (sys.equations.getD i default).target.length) ∧
          D.length = (sys.equations.getD i default).target.length -
            (evalBlocks σ (sys.equations.getD i default).blocks).length ∧
          ((List.range (sys.equations.getD i default).target.length).filter
            fun p ↦ !D.contains p).map
            (fun p ↦ (sys.equations.getD i default).target.getD p 0) =
            evalBlocks σ (sys.equations.getD i default).blocks := by
      intro i hi
      have hi_len : i < sys.equations.length := hi
      have hget : sys.equations.getD i default = sys.equations[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len]
      rw [hget]
      obtain ⟨D, _, hlt, hlen, hrec⟩ :=
        exists_del_indices_of_sublist _ _ (hsub _ (List.getElem_mem hi_len))
      exact ⟨D, hlt, hlen, hrec⟩
    classical
    choose! Dfn hDlt hDlen hDrec using hex_D
    let rawDel : List ℕ := (List.range sys.numEquations).flatMap fun i ↦
      (Dfn i).map (eqTargetOffset sys i + ·)
    have heq_list : sys.equations = (List.range sys.numEquations).map
        (fun i ↦ sys.equations.getD i default) :=
      List.ext_getElem (by simp [StringEquationsSystem.numEquations_eq]) fun i h1 _ ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    have hraw_len : rawDel.length =
        (sys.equations.map fun eq ↦ eq.target.length - (evalBlocks σ eq.blocks).length).sum := by
      have h1 : rawDel.length = ((List.range sys.numEquations).map fun i ↦ (Dfn i).length).sum := by
        simp [rawDel, List.length_flatMap]
      rw [h1]
      conv_rhs => rw [heq_list]
      rw [List.map_map]
      congr 1
      exact List.map_congr_left fun i hi ↦ hDlen i (List.mem_range.1 hi)
    have hsum_le_M :
        (sys.equations.map fun eq ↦ eq.target.length - (evalBlocks σ eq.blocks).length).sum ≤
          M := by
      dsimp only [M]
      clear *-
      induction sys.equations with
      | nil => simp
      | cons eq rest ih => simp only [List.map_cons, List.sum_cons]; omega
    have hraw_le_d' : rawDel.length ≤ d' := le_min (hraw_len ▸ hsum_le_M) (hraw_len ▸ hdel)
    let delCoords : List ℕ := rawDel ++ List.replicate (d' - rawDel.length) M
    have hdelC_len : delCoords.length = d' := by
      simp only [delCoords, List.length_append, List.length_replicate]; omega
    have hdelC_lt : ∀ x ∈ delCoords, x < B := by
      intro x hx
      simp only [delCoords, List.mem_append, List.mem_replicate] at hx
      rcases hx with hraw | ⟨_, rfl⟩
      · simp only [rawDel, List.mem_flatMap, List.mem_range, List.mem_map] at hraw
        obtain ⟨i, hi, p, hp, rfl⟩ := hraw
        have := (Nat.add_lt_add_left (hDlt i hi p hp) _).trans_le (hoff_lt_M i hi)
        dsimp only [B]; omega
      · dsimp only [B]; omega
    have hrt_eq : ∀ i < sys.numEquations,
        (reducedTargets sys delCoords).getD i [] =
          evalBlocks σ (sys.equations.getD i default).blocks := by
      intro i hi
      rw [reducedTargets_getD sys delCoords hi, ← hDrec i hi]
      congr 1
      refine List.filter_congr fun p hp ↦ ?_
      have hp_lt : p < (sys.equations.getD i default).target.length := List.mem_range.1 hp
      suffices delCoords.contains (eqTargetOffset sys i + p) = (Dfn i).contains p by rw [this]
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
      constructor
      · intro hmem
        simp only [delCoords, List.mem_append, List.mem_replicate] at hmem
        rcases hmem with hraw | ⟨_, heqM⟩
        · simp only [rawDel, List.mem_flatMap, List.mem_range, List.mem_map] at hraw
          obtain ⟨j, hj, q, hq, heq_off⟩ := hraw
          rcases lt_trichotomy i j with hij | rfl | hji
          · exfalso; have := hoff_order i j hij hj; omega
          · have hqp : q = p := by omega
            exact hqp ▸ hq
          · exfalso; have := hoff_order j i hji hi
            have := hDlt j hj q hq; omega
        · exfalso; have := hoff_lt_M i hi; omega
      · intro hp_in
        exact List.mem_append_left _ (List.mem_flatMap.2
          ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨p, hp_in, rfl⟩⟩)
    let redSys : StringEquationsSystem :=
      ⟨(List.range sys.numEquations).map fun i ↦
        ⟨(reducedTargets sys delCoords).getD i [], (sys.equations.getD i default).blocks⟩⟩
    have hred_bv : redSys.blockVars = sys.blockVars := by
      simp only [StringEquationsSystem.blockVars_eq]
      congr 1
      conv_rhs => rw [heq_list]
      simp [redSys, List.flatMap_map]
    have hred_nb : redSys.numBlocks = k := by
      simp [StringEquationsSystem.numBlocks_eq, hred_bv, k]
    have hred_eqs : ∀ eq ∈ redSys.equations, evalBlocks σ eq.blocks = eq.target := by
      intro eq heq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 heq
      exact (hrt_eq i (List.mem_range.1 hi)).symm
    have hred_B : ∀ eq ∈ redSys.equations, eq.target.length ≤ B := by
      intro eq heq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 heq
      have hi_len : i < sys.equations.length := List.mem_range.1 hi
      have hget : sys.equations.getD i default = sys.equations[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len]
      rw [hrt_eq i hi_len, hget]
      exact ((hsub _ (List.getElem_mem hi_len)).length_le.trans
        (List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem hi_len, rfl⟩))).trans
        (Nat.le_succ M)
    obtain ⟨endDigits, hend_len, hend_lt, hlookup_red⟩ :=
      exists_endpointDigits_of_satisfies (hred_bv.symm ▸ hne) hred_eqs hred_B
    rw [hred_nb] at hend_len
    let allCoords := delCoords ++ endDigits
    have hall_len : allCoords.length = d' + 2 * k := by
      simp [allCoords, hdelC_len, hend_len]
    have hall_lt : ∀ x ∈ allCoords, x < B := by
      intro x hx
      rcases List.mem_append.1 hx with hd | he
      · exact hdelC_lt x hd
      · exact hend_lt x he
    obtain ⟨code, hcode_lt, hdec⟩ := exists_code_radixDecode (Nat.succ_pos M) hall_lt
    rw [hall_len] at hcode_lt hdec
    have hpow_pad : B ^ (d' + 2 * k) ≤ 2 ^ delKBits inst := by
      have hB_le : B ≤ 2 ^ B.size := (lt_two_pow_size B).le
      calc B ^ (d' + 2 * k)
          ≤ (2 ^ B.size) ^ (d' + 2 * k) := Nat.pow_le_pow_left hB_le _
        _ = 2 ^ delKBits inst := by
            rw [← pow_mul, mul_comm]; rfl
    refine ⟨code, List.mem_range.2 (hcode_lt.trans_le hpow_pad), ?_⟩
    have htake : allCoords.take d' = delCoords := by
      simp [allCoords, List.take_append_of_le_length hdelC_len.ge, hdelC_len]
    have hdrop : allCoords.drop d' = endDigits := by
      simp [allCoords, hdelC_len]
    have hlookup_all : ∀ b ∈ sys.blockVars,
        lookupCert (endpointCert redSys endDigits) b = σ b :=
      fun b hb ↦ hlookup_red b (hred_bv.symm ▸ hb)
    simp only [checkDelKBranch, delKTPrimes, delKCert, sys, M, d', k, hdec, htake, hdrop,
      Bool.and_eq_true, hwf_b, true_and, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      beq_iff_eq]
    refine ⟨fun b hb ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hlookup_all b hb]; exact List.length_pos_iff_ne_nil.2 (hne b hb)
    · have hi_len : i < sys.equations.length := hi
      have hget : sys.equations.getD i default = sys.equations[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len]
      have heval_eq : evalBlocks (lookupCert (endpointCert redSys endDigits))
          (sys.equations.getD i default).blocks =
          evalBlocks σ (sys.equations.getD i default).blocks := by
        rw [hget]
        exact List.flatMap_congr fun b hb ↦
          hlookup_all b (StringEquationsSystem.mem_blockVars_iff.2
            ⟨sys.equations[i], List.getElem_mem hi_len, hb⟩)
      exact heval_eq.trans (hrt_eq i hi).symm

private theorem computableInPolyTime_checkDelKBranch :
    ComputableInPolyTime (fun p : StringEquationsWithDeletionsInstance × ℕ ↦
      checkDelKBranch p.1 p.2) (encPair encStringEquationsDel encNat) encBool := by
  let encP := encPair encStringEquationsDel encNat
  have hinst : ComputableInPolyTime Prod.fst encP encStringEquationsDel := .fst _ _
  have hcode : ComputableInPolyTime Prod.snd encP encNat := .snd _ _
  have hsys := computableInPolyTime_del_system hinst
  have hd_bin := computableInPolyTime_del_maxDeletions hinst
  have hM : ComputableInPolyTime
      (fun p : StringEquationsWithDeletionsInstance × ℕ ↦
        (p.1.system.equations.map fun eq ↦ eq.target.length).sum)
      encP encUnary := by
    refine computableInPolyTime_listSumUnary ?_
    exact ComputableInPolyTime.mapWithInput (computableInPolyTime_sys_equations hsys)
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_eq_target (.snd encP encStringEquation)))
  have hB := ComputableInPolyTime.unary_add' hM (ComputableInPolyTime.const 1)
  have hd' := ComputableInPolyTime.binary_min_unary' hM hd_bin
  have hk := computableInPolyTime_numBlocks hsys
  have hh := ComputableInPolyTime.unary_add' hd'
    (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hk))
  have hcoords := computableInPolyTime_radixDecode_bin hB hh hcode
  have hdelSet := ComputableInPolyTime.listTakeWithInput hcoords hd'
  have hendDigits := ComputableInPolyTime.listDropWithInput hcoords hd'
  have hoff : ComputableInPolyTime
      (fun z : StringEquationsSystem × ℕ ↦ eqTargetOffset z.1 z.2)
      (encPair encStringEquations encUnary) encUnary := by
    unfold eqTargetOffset
    refine computableInPolyTime_listSumUnary ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.listTakeWithInput
        (computableInPolyTime_sys_equations (.fst _ _)) (.snd _ _)) ?_
    exact (ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_eq_target (.snd _ _))
  have htPrimes : ComputableInPolyTime
      (fun p : StringEquationsWithDeletionsInstance × ℕ ↦ delKTPrimes p.1 p.2)
      encP (encList (encList encNat)) := by
    unfold delKTPrimes reducedTargets
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (computableInPolyTime_numEquations hsys)) ?_
    let encQ := encPair encP encUnary
    have hi : ComputableInPolyTime (fun z : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦ z.2)
        encQ encUnary := .snd _ _
    have hsysQ := hsys.comp (.fst encP encUnary)
    have hdelQ := hdelSet.comp (.fst encP encUnary)
    have hT := computableInPolyTime_eq_target
      (ComputableInPolyTime.listGetDWithInput (encA := encStringEquation)
        (computableInPolyTime_sys_equations hsysQ) hi default)
    have hoffQ := hoff.comp (hsysQ.prod hi)
    have hfilt : ComputableInPolyTime
        (fun z : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦
          let sys := z.1.1.system
          let M := (sys.equations.map fun eq ↦ eq.target.length).sum
          let d' := min M z.1.1.maxDeletions
          let delSet := (radixDecode (M + 1) (d' + 2 * sys.numBlocks) z.1.2).take d'
          let T := (sys.equations.getD z.2 default).target
          (List.range T.length).filter fun q ↦ !delSet.contains (eqTargetOffset sys z.2 + q))
        encQ (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hT)) ?_
      exact ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.contains (hdelQ.comp (.fst encQ encUnary))
          (ComputableInPolyTime.unary_add' (hoffQ.comp (.fst encQ encUnary)) (.snd encQ encUnary)))
    exact ComputableInPolyTime.mapWithInput hfilt
      (ComputableInPolyTime.listGetDWithInput (encA := encNat)
        (hT.comp (.fst encQ encUnary)) (.snd encQ encUnary) 0)
  have hcert : ComputableInPolyTime
      (fun p : StringEquationsWithDeletionsInstance × ℕ ↦ delKCert p.1 p.2)
      encP (encList (encPair encNat (encList encNat))) := by
    unfold delKCert
    refine computableInPolyTime_endpointCert ?_ hendDigits
    refine computableInPolyTime_sys_mk ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (computableInPolyTime_numEquations hsys)) ?_
    let encQ := encPair encP encUnary
    have hi : ComputableInPolyTime (fun z : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦ z.2)
        encQ encUnary := .snd _ _
    exact computableInPolyTime_eq_mk
      (ComputableInPolyTime.listGetDWithInput (encA := encList encNat)
        (htPrimes.comp (.fst encP encUnary)) hi [])
      (computableInPolyTime_eq_blocks
        (ComputableInPolyTime.listGetDWithInput (encA := encStringEquation)
          (computableInPolyTime_sys_equations (hsys.comp (.fst encP encUnary))) hi default))
  have hwf := computableInPolyTime_wellFormedBool hsys
  have hne : ComputableInPolyTime
      (fun p : StringEquationsWithDeletionsInstance × ℕ ↦
        p.1.system.blockVars.all fun b ↦ decide (1 ≤ (lookupCert (delKCert p.1 p.2) b).length))
      encP encBool := by
    refine ComputableInPolyTime.allWithInput (computableInPolyTime_blockVars hsys) ?_
    exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1)
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_lookupCert_pair (hcert.comp (.fst encP encNat)) (.snd encP encNat)))
  have heqs : ComputableInPolyTime
      (fun p : StringEquationsWithDeletionsInstance × ℕ ↦
        (List.range p.1.system.numEquations).all fun i ↦
          evalBlocks (lookupCert (delKCert p.1 p.2))
            (p.1.system.equations.getD i default).blocks == (delKTPrimes p.1 p.2).getD i [])
      encP encBool := by
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp (computableInPolyTime_numEquations hsys)) ?_
    let encQ := encPair encP encUnary
    have hi : ComputableInPolyTime (fun z : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦ z.2)
        encQ encUnary := .snd _ _
    have hblks_i := computableInPolyTime_eq_blocks
      (ComputableInPolyTime.listGetDWithInput (encA := encStringEquation)
        (computableInPolyTime_sys_equations (hsys.comp (.fst encP encUnary))) hi default)
    have hev := computableInPolyTime_evalBlocks_cert (hcert.comp (.fst encP encUnary)) hblks_i
    have ht_i := ComputableInPolyTime.listGetDWithInput (encA := encList encNat)
      (htPrimes.comp (.fst encP encUnary)) hi []
    exact (ComputableInPolyTime.decide_eq' hev ht_i).of_enc_eq fun _ ↦ by
      simp [Bool.beq_eq_decide_eq]
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hwf hne) heqs

/-- **Proposition 2 (`prop:del+k-XP`, `arXiv:2104.14171`, §3)**:
`StringEquationsWithDeletions` belongs to `XP` when parameterized by `k + d`
(`numBlocks + maxDeletions`). -/
theorem prop_2_StringEquationsWithDeletions_mem_XP_numBlocks_add_deletions :
    StringEquationsWithDeletions ∈ XP encStringEquationsDel
      (fun inst ↦ inst.system.numBlocks + inst.maxDeletions) := by
  have hf : ComputableInPolyTime
      (fun p : StringEquationsWithDeletionsInstance × ℕ ↦ searchDelKPadded p.1 p.2)
      (encPair encStringEquationsDel encUnary) encBool := by
    unfold searchDelKPadded
    let encP := encPair encStringEquationsDel encUnary
    refine ComputableInPolyTime.anyWithInput
      (ComputableInPolyTime.range.comp (.snd encStringEquationsDel encUnary)) ?_
    have hinst : ComputableInPolyTime
        (fun z : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦ z.1.1)
        (encPair encP encUnary) encStringEquationsDel :=
      (ComputableInPolyTime.fst encStringEquationsDel encUnary).comp (.fst encP encUnary)
    have hcode : ComputableInPolyTime
        (fun z : (StringEquationsWithDeletionsInstance × ℕ) × ℕ ↦ z.2)
        (encPair encP encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (.snd encP encUnary)
    exact (computableInPolyTime_checkDelKBranch.comp (hinst.prod hcode)).of_enc_eq fun _ ↦ rfl
  have hν : ComputableInPolyTime delKBits encStringEquationsDel encUnary := by
    unfold delKBits
    have hsys := computableInPolyTime_del_system ComputableInPolyTime.id'
    have hd_bin := computableInPolyTime_del_maxDeletions ComputableInPolyTime.id'
    have hM : ComputableInPolyTime
        (fun inst : StringEquationsWithDeletionsInstance ↦
          (inst.system.equations.map fun eq ↦ eq.target.length).sum)
        encStringEquationsDel encUnary := by
      refine computableInPolyTime_listSumUnary ?_
      exact ComputableInPolyTime.mapWithInput (computableInPolyTime_sys_equations hsys)
        ((ComputableInPolyTime.length_list encNat).comp
          (computableInPolyTime_eq_target (.snd encStringEquationsDel encStringEquation)))
    have hd' := ComputableInPolyTime.binary_min_unary' hM hd_bin
    have h2k := ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 2).prod (computableInPolyTime_numBlocks hsys))
    have hM1_sz := ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hM (ComputableInPolyTime.const 1)))
    exact ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_add' hd' h2k).prod hM1_sz)
  obtain ⟨C, D, hO⟩ := hf.exists_computableInO_pad hν
  have hbound (inst : StringEquationsWithDeletionsInstance) :
      C * 2 ^ (D * delKBits inst) * ((encStringEquationsDel inst).length + 1) ^ D ≤
        (C * 3 ^ (2 * D * (inst.system.numBlocks + inst.maxDeletions))) *
          ((encStringEquationsDel inst).length + 1) ^
            (2 * D * (inst.system.numBlocks + inst.maxDeletions) + D) := by
    set L := (encStringEquationsDel inst).length
    set M := (inst.system.equations.map fun eq ↦ eq.target.length).sum
    set κ := inst.system.numBlocks + inst.maxDeletions
    have hM_le_sys : M ≤ (encStringEquations inst.system).length :=
      sum_target_lengths_le_enc inst.system
    have hsys_le_L : (encStringEquations inst.system).length ≤ L := by
      simp only [L, encStringEquationsDel_apply, length_encPair]; omega
    have hM_le_L : M ≤ L := hM_le_sys.trans hsys_le_L
    have h2s : 2 ^ (M + 1).size ≤ 3 * (L + 1) :=
      (Nat.two_pow_size_le (M + 1)).trans (by omega)
    have hslots : min M inst.maxDeletions + 2 * inst.system.numBlocks ≤ 2 * κ := by
      have := Nat.min_le_right M inst.maxDeletions
      dsimp only [κ]; omega
    have hexp : 2 ^ (D * delKBits inst) ≤ (3 * (L + 1)) ^ (2 * D * κ) := by
      calc 2 ^ (D * ((min M inst.maxDeletions + 2 * inst.system.numBlocks) * (M + 1).size))
          = (2 ^ (M + 1).size) ^ (D * (min M inst.maxDeletions + 2 * inst.system.numBlocks)) := by
            rw [← pow_mul]; congr 1; ring
        _ ≤ (3 * (L + 1)) ^ (D * (min M inst.maxDeletions + 2 * inst.system.numBlocks)) :=
            Nat.pow_le_pow_left h2s _
        _ ≤ (3 * (L + 1)) ^ (2 * D * κ) :=
            Nat.pow_le_pow_right (by omega) (by nlinarith)
    calc C * 2 ^ (D * delKBits inst) * (L + 1) ^ D
        ≤ C * (3 * (L + 1)) ^ (2 * D * κ) * (L + 1) ^ D := by gcongr
      _ = (C * 3 ^ (2 * D * κ)) * (L + 1) ^ (2 * D * κ + D) := by rw [mul_pow, pow_add]; ring
  exact mem_XP_iff_exists_computableInO.2
    ⟨_, fun κ ↦ C * 3 ^ (2 * D * κ), fun κ ↦ 2 * D * κ + D,
      hO.mono_le hbound hbound, fun inst ↦ (searchDelKPadded_eq_true_iff inst).symm⟩

/-! ### Non-vacuity witnesses for Propositions 1 and 2 -/

/-- Non-vacuity witness for Propositions 1 and 2: the executable decider `solveStringEquationsXP`
accepts the Figure 1 system (`k = 3`, `t = 8`), and a concrete multi-equation deletion instance
with `k = 2`, `r = 2`, `d = 2` belongs to `StringEquationsWithDeletions`. -/
theorem prop_1_prop_2_nonvacuous :
    solveStringEquationsXP fig1System = true ∧
      ∃ inst : StringEquationsWithDeletionsInstance,
        inst.system.numBlocks = 2 ∧
        inst.system.numEquations = 2 ∧
        inst.maxDeletions = 2 ∧
        inst ∈ StringEquationsWithDeletions := by
  refine ⟨(solveStringEquationsXP_eq_true_iff fig1System).2
    fig1System_mem_StringEquations.2.2.2.2.2, ?_⟩
  let inst : StringEquationsWithDeletionsInstance :=
    ⟨⟨[⟨[0, 9, 1], [0, 1]⟩, ⟨[0, 1, 8], [0, 1]⟩]⟩, 2⟩
  let σ : ℕ → List ℕ := fun b ↦ if b = 0 then [0] else [1]
  refine ⟨inst, by decide, by decide, rfl, ?_⟩
  refine ⟨by simp [inst, StringEquationsSystem.wellFormed_iff, StringEquation.wellFormed_iff],
    σ, ?_, ?_, ?_⟩
  · intro b hb
    have hbv : inst.system.blockVars = [0, 1] := by decide
    rw [hbv] at hb
    rcases List.mem_cons.1 hb with rfl | hb
    · simp [σ]
    rcases List.mem_cons.1 hb with rfl | hb
    · simp [σ]
    · simp at hb
  · intro eq heq
    simp only [inst, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl
    · change [0, 1] <+ [0, 9, 1]
      exact List.Sublist.cons_cons 0 (List.Sublist.cons 9 (List.Sublist.refl [1]))
    · change [0, 1] <+ [0, 1, 8]
      exact List.Sublist.cons_cons 0 (List.Sublist.cons_cons 1 (List.nil_sublist [8]))
  · decide

end Papers.arxiv_2104_14171
