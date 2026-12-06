module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2110_02555.ConstrainedGS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Papers.arxiv_2110_02555.PolyTimeOps

/-!
# Polynomial-Time Certificates for Bipartite Lattice and Constrained Gale–Shapley

Multi-tape Turing machine polynomial-time computability certificates for the doubled-bipartite
lattice operations (`bipInv`, `bipTranspose`, `bipMeet`, `bipJoin`, `clampInstance`) and
constrained Gale–Shapley (`prefFiltered`, `gsFrom`).

## Main results

* `computableInPolyTime_bipTranspose`, `computableInPolyTime_bipMeet`,
  `computableInPolyTime_bipJoin`.
* `computableInPolyTime_clampInstance`: `clampInstance` runs in polynomial time.
* `computableInPolyTime_gsFrom`: constrained Gale–Shapley `gsFrom` runs in polynomial time.
-/

public section

namespace Papers.arxiv_2110_02555

open Turing.MultiTapeTM SRIInstance

private theorem poly_congr_bp {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

private theorem list_set_eq_map_zipIdx {α : Type*} (l : List α) (i : ℕ) (v : α) :
    l.set i v = (l.zipIdx).map fun p => if p.2 == i then v else p.1 := by
  have hgen : ∀ (l : List α) (k i : ℕ),
      (l.zipIdx k).map (fun p => if p.2 == i then v else p.1) =
        if k ≤ i then l.set (i - k) v else l := by
    intro l; induction l with
    | nil => intro k i; split_ifs <;> simp
    | cons a as ih =>
      intro k i
      simp only [List.zipIdx_cons, List.map_cons, ih]
      by_cases hki : k = i
      · subst hki; simp [show ¬ k + 1 ≤ k by omega]
      · by_cases hle : k ≤ i
        · have hle' : k + 1 ≤ i := by omega
          have hsub : i - k = (i - (k + 1)) + 1 := by omega
          simp [hle, hle', hki, hsub]
        · have hle' : ¬ k + 1 ≤ i := by omega
          simp [hle, hle', hki]
  simpa using (hgen l 0 i).symm

theorem computableInPolyTime_listSet {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} {idx : γ → ℕ} {val : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => (l x).set (idx x) (val x)) encIn (encList encA) := by
  have hzip : ComputableInPolyTime (fun x => (l x).zipIdx) encIn
      (encList (encPair encA encUnary)) :=
    (ComputableInPolyTime.zipIdx encA).comp hl
  have hbody : ComputableInPolyTime
      (fun q : γ × (α × ℕ) => if q.2.2 == idx q.1 then val q.1 else q.2.1)
      (encPair encIn (encPair encA encUnary)) encA :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd encA encUnary).comp (ComputableInPolyTime.snd _ _)))
        (hidx.comp (ComputableInPolyTime.fst _ _)))
      (hval.comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.fst encA encUnary).comp (ComputableInPolyTime.snd _ _))
  exact poly_congr_bp (ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hzip) fun x => by
    rw [list_set_eq_map_zipIdx]

theorem computableInPolyTime_listGetD_bin {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} {idx : γ → ℕ} (d : α)
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encNat) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) d) encIn encA := by
  have hlen : ComputableInPolyTime (fun x => (l x).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encA).comp hl
  have hlt : ComputableInPolyTime (fun x => decide (idx x < (l x).length)) encIn encBool :=
    ComputableInPolyTime.binary_lt.comp (hidx.prod (ComputableInPolyTime.unary_to_binary.comp hlen))
  have hidx_u : ComputableInPolyTime (fun x => min (l x).length (idx x)) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hlen hidx
  have hget := ComputableInPolyTime.listGetDWithInput hl hidx_u d
  exact poly_congr_bp
    (ComputableInPolyTime.ite' hlt hget (ComputableInPolyTime.const d)) fun x => by
      by_cases h : idx x < (l x).length
      · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_right h.le]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.getD_eq_default _ _ (Nat.le_of_not_lt h)

theorem computableInPolyTime_optionIsNone {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {f : γ → Option α} (hf : ComputableInPolyTime f encIn (encOption encA)) :
    ComputableInPolyTime (fun x => (f x).isNone) encIn encBool :=
  poly_congr_bp (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome hf))
    fun x => by dsimp only [Function.comp_def]; cases f x <;> rfl

theorem computableInPolyTime_option_u2b :
    ComputableInPolyTime (fun o : Option ℕ => o) (encOption encUnary) (encOption encNat) := by
  have hbody : ComputableInPolyTime (fun p : Option ℕ × ℕ => some p.2)
      (encPair (encOption encUnary) encUnary) (encOption encNat) :=
    (ComputableInPolyTime.optionSome encNat).comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encOption encUnary) encUnary))
  exact poly_congr_bp (ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : Option ℕ) (n : ℕ) => some n)
      ComputableInPolyTime.id' (ComputableInPolyTime.const none) hbody)
    fun o => by cases o <;> rfl

theorem length_encNat_le_add_one (n : ℕ) : (encNat n).length ≤ n + 1 := by
  have hlog : Nat.log2 n ≤ n := by
    cases n with
    | zero => simp
    | succ m =>
      have hlt : Nat.log2 (m + 1) < m + 1 :=
        (Nat.log2_lt (Nat.succ_ne_zero m)).mpr Nat.lt_two_pow_self
      omega
  exact (length_encNat_le_log2 le_rfl).trans (Nat.add_le_add_right hlog 1)

theorem length_encOption_le {α : Type*} (enc : α ↪ List Bool) (o : Option α) (B : ℕ)
    (hB : ∀ a, o = some a → (enc a).length ≤ B) :
    (encOption enc o).length ≤ B + 1 := by
  cases o with
  | none => simp [encOption_none]
  | some a => simp only [encOption_some, List.length_cons]; have := hB a rfl; omega

private theorem length_encPair_eq {α β : Type*} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (p : α × β) :
    (encPair e₁ e₂ p).length = 2 * (e₁ p.1).length + 1 + (e₂ p.2).length := by
  rw [encPair_apply, List.length_append, length_frame]

/-! ### Bipartite lattice operations (`bipInv`, `bipTranspose`, `bipMeet`, `bipJoin`, `clamp`) -/

@[fun_prop]
theorem computableInPolyTime_bipInv :
    ComputableInPolyTime (fun p : (ℕ × List (Option ℕ)) × ℕ => bipInv p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encOption encNat))) encNat) (encOption encNat) := by
  let E := encPair (encPair encUnary (encList (encOption encNat))) encNat
  have hn : ComputableInPolyTime (fun p : (ℕ × List (Option ℕ)) × ℕ => p.1.1) E encUnary :=
    (ComputableInPolyTime.fst encUnary (encList (encOption encNat))).comp
      (ComputableInPolyTime.fst _ _)
  have hμ : ComputableInPolyTime (fun p : (ℕ × List (Option ℕ)) × ℕ => p.1.2)
      E (encList (encOption encNat)) :=
    (ComputableInPolyTime.snd encUnary (encList (encOption encNat))).comp
      (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime (fun p : (ℕ × List (Option ℕ)) × ℕ => p.2) E encNat :=
    ComputableInPolyTime.snd _ _
  have hr := ComputableInPolyTime.range.comp hn
  have htest : ComputableInPolyTime
      (fun q : ((ℕ × List (Option ℕ)) × ℕ) × ℕ => q.1.1.2.getD q.2 none == some q.1.2)
      (encPair E encUnary) encBool :=
    poly_congr_bp (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.listGetDWithInput (hμ.comp (ComputableInPolyTime.fst E encUnary))
        (ComputableInPolyTime.snd E encUnary) none)
      ((ComputableInPolyTime.optionSome encNat).comp
        (hj.comp (ComputableInPolyTime.fst E encUnary))))
      fun q => by
        dsimp only [Function.comp_def]
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact poly_congr_bp (computableInPolyTime_option_u2b.comp
    (ComputableInPolyTime.findWithInput
      (test := fun (p : (ℕ × List (Option ℕ)) × ℕ) (i : ℕ) => p.1.2.getD i none == some p.2)
      hr htest)) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_bipTranspose :
    ComputableInPolyTime (fun p : ℕ × List (Option ℕ) => bipTranspose p.1 p.2)
      (encPair encUnary (encList (encOption encNat))) (encList (encOption encNat)) := by
  let E := encPair encUnary (encList (encOption encNat))
  have hr := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.fst encUnary (encList (encOption encNat)))
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List (Option ℕ)) × ℕ => bipInv q.1.1 q.1.2 q.2)
      (encPair E encUnary) (encOption encNat) :=
    computableInPolyTime_bipInv.comp
      ((ComputableInPolyTime.fst _ _).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  exact poly_congr_bp (ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hr)
    fun _ => rfl

private theorem computableInPolyTime_bipOptPick (isJoin : Bool) :
    ComputableInPolyTime
      (fun q : (SRIInstance × ℕ) × (Option ℕ × Option ℕ) =>
        match q.2.1, q.2.2 with
        | some a, some b =>
          some (if q.1.1.rank q.1.2 a ≤ q.1.1.rank q.1.2 b then
            (if isJoin then b else a) else (if isJoin then a else b))
        | _, _ => none)
      (encPair (encPair encSRIInstance encNat)
        (encPair (encOption encNat) (encOption encNat)))
      (encOption encNat) := by
  let E0 := encPair encSRIInstance encNat
  let E1 := encPair (encOption encNat) (encOption encNat)
  let E := encPair E0 E1
  have hpick : ComputableInPolyTime
      (fun z : (SRIInstance × ℕ) × (ℕ × ℕ) =>
        some (if z.1.1.rank z.1.2 z.2.1 ≤ z.1.1.rank z.1.2 z.2.2 then
          (if isJoin then z.2.2 else z.2.1) else (if isJoin then z.2.1 else z.2.2)))
      (encPair E0 (encPair encNat encNat)) (encOption encNat) := by
    let F := encPair E0 (encPair encNat encNat)
    have hJi : ComputableInPolyTime (fun z : (SRIInstance × ℕ) × (ℕ × ℕ) => z.1) F E0 :=
      ComputableInPolyTime.fst _ _
    have ha : ComputableInPolyTime (fun z : (SRIInstance × ℕ) × (ℕ × ℕ) => z.2.1) F encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)
    have hb : ComputableInPolyTime (fun z : (SRIInstance × ℕ) × (ℕ × ℕ) => z.2.2) F encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)
    have hra := computableInPolyTime_rank_unary.comp (hJi.prod ha)
    have hrb := computableInPolyTime_rank_unary.comp (hJi.prod hb)
    have hcmp := ComputableInPolyTime.unary_le.comp (hra.prod hrb)
    have hval : ComputableInPolyTime
        (fun z : (SRIInstance × ℕ) × (ℕ × ℕ) =>
          if z.1.1.rank z.1.2 z.2.1 ≤ z.1.1.rank z.1.2 z.2.2 then
            (if isJoin then z.2.2 else z.2.1) else (if isJoin then z.2.1 else z.2.2))
        F encNat := by
      cases isJoin
      · exact poly_congr_bp (ComputableInPolyTime.ite' hcmp ha hb) fun z => by
          dsimp only [Function.comp_def]
          simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      · exact poly_congr_bp (ComputableInPolyTime.ite' hcmp hb ha) fun z => by
          dsimp only [Function.comp_def]
          simp only [↓reduceIte, decide_eq_true_eq]
    exact (ComputableInPolyTime.optionSome encNat).comp hval
  have hinner : ComputableInPolyTime
      (fun w : ((SRIInstance × ℕ) × (Option ℕ × Option ℕ)) × ℕ =>
        w.1.2.2.elim none fun b =>
          some (if w.1.1.1.rank w.1.1.2 w.2 ≤ w.1.1.1.rank w.1.1.2 b then
            (if isJoin then b else w.2) else (if isJoin then w.2 else b)))
      (encPair E encNat) (encOption encNat) := by
    let E2 := encPair E encNat
    have hbody2 := hpick.comp
      ((((ComputableInPolyTime.fst E0 E1).comp (ComputableInPolyTime.fst E encNat)).comp
          (ComputableInPolyTime.fst E2 encNat)).prod
        (((ComputableInPolyTime.snd E encNat).comp (ComputableInPolyTime.fst E2 encNat)).prod
          (ComputableInPolyTime.snd E2 encNat)))
    exact ComputableInPolyTime.optionElimWithInput
      (body := fun (w : ((SRIInstance × ℕ) × (Option ℕ × Option ℕ)) × ℕ) (b : ℕ) =>
        some (if w.1.1.1.rank w.1.1.2 w.2 ≤ w.1.1.1.rank w.1.1.2 b then
          (if isJoin then b else w.2) else (if isJoin then w.2 else b)))
      (((ComputableInPolyTime.snd (encOption encNat) (encOption encNat)).comp
          (ComputableInPolyTime.snd E0 E1)).comp (ComputableInPolyTime.fst E encNat))
      (ComputableInPolyTime.const none) hbody2
  exact poly_congr_bp (ComputableInPolyTime.optionElimWithInput
      (body := fun (q : (SRIInstance × ℕ) × (Option ℕ × Option ℕ)) (a : ℕ) =>
        q.2.2.elim none fun b =>
          some (if q.1.1.rank q.1.2 a ≤ q.1.1.rank q.1.2 b then
            (if isJoin then b else a) else (if isJoin then a else b)))
      ((ComputableInPolyTime.fst (encOption encNat) (encOption encNat)).comp
        (ComputableInPolyTime.snd E0 E1))
      (ComputableInPolyTime.const none) hinner) fun q => by
    dsimp only [Function.comp_def]
    cases q.2.1 <;> cases q.2.2 <;> rfl

private theorem computableInPolyTime_bipMeetJoin_entry (isJoin : Bool) :
    ComputableInPolyTime
      (fun q : ((SRIInstance × List (Option ℕ)) × List (Option ℕ)) × ℕ =>
        match q.1.1.2.getD q.2 none, q.1.2.getD q.2 none with
        | some a, some b =>
          some (if q.1.1.1.rank q.2 a ≤ q.1.1.1.rank q.2 b then
            (if isJoin then b else a) else (if isJoin then a else b))
        | _, _ => none)
      (encPair (encPair (encPair encSRIInstance (encList (encOption encNat)))
        (encList (encOption encNat))) encUnary)
      (encOption encNat) := by
  let E0 := encPair encSRIInstance (encList (encOption encNat))
  let E1 := encPair E0 (encList (encOption encNat))
  let E := encPair E1 encUnary
  have hJ : ComputableInPolyTime
      (fun q : ((SRIInstance × List (Option ℕ)) × List (Option ℕ)) × ℕ => q.1.1.1)
      E encSRIInstance :=
    (ComputableInPolyTime.fst encSRIInstance (encList (encOption encNat))).comp
      ((ComputableInPolyTime.fst E0 (encList (encOption encNat))).comp
        (ComputableInPolyTime.fst E1 encUnary))
  have hi : ComputableInPolyTime
      (fun q : ((SRIInstance × List (Option ℕ)) × List (Option ℕ)) × ℕ => q.2) E encUnary :=
    ComputableInPolyTime.snd E1 encUnary
  have hi_b := ComputableInPolyTime.unary_to_binary.comp hi
  have h1 := ComputableInPolyTime.listGetDWithInput
    ((ComputableInPolyTime.snd encSRIInstance (encList (encOption encNat))).comp
      ((ComputableInPolyTime.fst E0 (encList (encOption encNat))).comp
        (ComputableInPolyTime.fst E1 encUnary))) hi none
  have h2 := ComputableInPolyTime.listGetDWithInput
    ((ComputableInPolyTime.snd E0 (encList (encOption encNat))).comp
      (ComputableInPolyTime.fst E1 encUnary)) hi none
  exact (computableInPolyTime_bipOptPick isJoin).comp ((hJ.prod hi_b).prod (h1.prod h2))

@[fun_prop]
theorem computableInPolyTime_bipMeet :
    ComputableInPolyTime (fun p : (SRIInstance × List (Option ℕ)) × List (Option ℕ) =>
        bipMeet p.1.1 p.1.2 p.2)
      (encPair (encPair encSRIInstance (encList (encOption encNat))) (encList (encOption encNat)))
      (encList (encOption encNat)) := by
  let E0 := encPair encSRIInstance (encList (encOption encNat))
  have hr := ComputableInPolyTime.range.comp
    (computableInPolyTime_numAgents.comp
      ((ComputableInPolyTime.fst encSRIInstance (encList (encOption encNat))).comp
        (ComputableInPolyTime.fst E0 (encList (encOption encNat)))))
  exact poly_congr_bp (ComputableInPolyTime.mapWith (computableInPolyTime_bipMeetJoin_entry false)
    ComputableInPolyTime.id' hr) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_bipJoin :
    ComputableInPolyTime (fun p : (SRIInstance × List (Option ℕ)) × List (Option ℕ) =>
        bipJoin p.1.1 p.1.2 p.2)
      (encPair (encPair encSRIInstance (encList (encOption encNat))) (encList (encOption encNat)))
      (encList (encOption encNat)) := by
  let E0 := encPair encSRIInstance (encList (encOption encNat))
  have hr := ComputableInPolyTime.range.comp
    (computableInPolyTime_numAgents.comp
      ((ComputableInPolyTime.fst encSRIInstance (encList (encOption encNat))).comp
        (ComputableInPolyTime.fst E0 (encList (encOption encNat)))))
  exact poly_congr_bp (ComputableInPolyTime.mapWith (computableInPolyTime_bipMeetJoin_entry true)
    ComputableInPolyTime.id' hr) fun _ => rfl

private theorem computableInPolyTime_clampPred :
    ComputableInPolyTime
      (fun p : ((SRIInstance × List (Option ℕ)) × List (Option ℕ)) × (ℕ × ℕ) =>
        match p.1.1.2.getD p.2.1 none, p.1.2.getD p.2.1 none with
        | some lo, some hi =>
          decide (p.1.1.1.rank p.2.1 lo ≤ p.1.1.1.rank p.2.1 p.2.2) &&
            decide (p.1.1.1.rank p.2.1 p.2.2 ≤ p.1.1.1.rank p.2.1 hi)
        | _, _ => false)
      (encPair (encPair (encPair encSRIInstance (encList (encOption encNat)))
        (encList (encOption encNat))) (encPair encNat encNat)) encBool := by
  let E := encPair (encPair (encPair encSRIInstance (encList (encOption encNat)))
    (encList (encOption encNat))) (encPair encNat encNat)
  have hJ : ComputableInPolyTime (fun p : _ × (ℕ × ℕ) => p.1.1.1) E encSRIInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have ha : ComputableInPolyTime (fun p : _ × (ℕ × ℕ) => p.2.1) E encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)
  have hb : ComputableInPolyTime (fun p : _ × (ℕ × ℕ) => p.2.2) E encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)
  have hlo := computableInPolyTime_listGetD_bin none
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ha
  have hhi := computableInPolyTime_listGetD_bin none
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) ha
  have hinner : ComputableInPolyTime
      (fun w : (((SRIInstance × List (Option ℕ)) × List (Option ℕ)) × (ℕ × ℕ)) × ℕ =>
        (w.1.1.2.getD w.1.2.1 none).elim false fun hi =>
          decide (w.1.1.1.1.rank w.1.2.1 w.2 ≤ w.1.1.1.1.rank w.1.2.1 w.1.2.2) &&
            decide (w.1.1.1.1.rank w.1.2.1 w.1.2.2 ≤ w.1.1.1.1.rank w.1.2.1 hi))
      (encPair E encNat) encBool := by
    let E2 := encPair E encNat
    have hbody2 : ComputableInPolyTime
        (fun z : ((((SRIInstance × List (Option ℕ)) × List (Option ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ =>
          decide (z.1.1.1.1.1.rank z.1.1.2.1 z.1.2 ≤ z.1.1.1.1.1.rank z.1.1.2.1 z.1.1.2.2) &&
            decide (z.1.1.1.1.1.rank z.1.1.2.1 z.1.1.2.2 ≤ z.1.1.1.1.1.rank z.1.1.2.1 z.2))
        (encPair E2 encNat) encBool := by
      have hJ3 := (hJ.comp (ComputableInPolyTime.fst E encNat)).comp
        (ComputableInPolyTime.fst E2 encNat)
      have ha3 := (ha.comp (ComputableInPolyTime.fst E encNat)).comp
        (ComputableInPolyTime.fst E2 encNat)
      have hb3 := (hb.comp (ComputableInPolyTime.fst E encNat)).comp
        (ComputableInPolyTime.fst E2 encNat)
      have hlo3 := (ComputableInPolyTime.snd E encNat).comp (ComputableInPolyTime.fst E2 encNat)
      have hhi3 : ComputableInPolyTime (fun z : _ × ℕ => z.2) (encPair E2 encNat) encNat :=
        ComputableInPolyTime.snd _ _
      have hrlo := computableInPolyTime_rank_binary.comp ((hJ3.prod ha3).prod hlo3)
      have hrb := computableInPolyTime_rank_binary.comp ((hJ3.prod ha3).prod hb3)
      have hrhi := computableInPolyTime_rank_binary.comp ((hJ3.prod ha3).prod hhi3)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.binary_le.comp (hrlo.prod hrb))
        (ComputableInPolyTime.binary_le.comp (hrb.prod hrhi))
    exact ComputableInPolyTime.optionElimWithInput
      (body := fun (w : (((SRIInstance × List (Option ℕ)) × List (Option ℕ)) × (ℕ × ℕ)) × ℕ)
          (hi : ℕ) =>
        decide (w.1.1.1.1.rank w.1.2.1 w.2 ≤ w.1.1.1.1.rank w.1.2.1 w.1.2.2) &&
          decide (w.1.1.1.1.rank w.1.2.1 w.1.2.2 ≤ w.1.1.1.1.rank w.1.2.1 hi))
      (hhi.comp (ComputableInPolyTime.fst E encNat))
      (ComputableInPolyTime.const false) hbody2
  exact poly_congr_bp (ComputableInPolyTime.optionElimWithInput
      (body := fun (p : ((SRIInstance × List (Option ℕ)) × List (Option ℕ)) × (ℕ × ℕ))
          (lo : ℕ) =>
        (p.1.2.getD p.2.1 none).elim false fun hi =>
          decide (p.1.1.1.rank p.2.1 lo ≤ p.1.1.1.rank p.2.1 p.2.2) &&
            decide (p.1.1.1.rank p.2.1 p.2.2 ≤ p.1.1.1.rank p.2.1 hi))
      hlo (ComputableInPolyTime.const false) hinner) fun p => by
    dsimp only [Function.comp_def]
    cases p.1.1.2.getD p.2.1 none <;> cases p.1.2.getD p.2.1 none <;> rfl

@[fun_prop]
theorem computableInPolyTime_clampInstance :
    ComputableInPolyTime (fun p : SRIInstance × List (Option ℕ) => clampInstance p.1 p.2)
      (encPair encSRIInstance (encList (encOption encNat))) encSRIInstance := by
  let E := encPair encSRIInstance (encList (encOption encNat))
  have hJ : ComputableInPolyTime (fun p : SRIInstance × List (Option ℕ) => p.1) E encSRIInstance :=
    ComputableInPolyTime.fst _ _
  have hμ : ComputableInPolyTime (fun p : SRIInstance × List (Option ℕ) => p.2)
      E (encList (encOption encNat)) :=
    ComputableInPolyTime.snd _ _
  have hμT : ComputableInPolyTime (fun p : SRIInstance × List (Option ℕ) =>
      bipTranspose p.1.numAgents p.2) E (encList (encOption encNat)) :=
    computableInPolyTime_bipTranspose.comp ((computableInPolyTime_numAgents.comp hJ).prod hμ)
  have hbot : ComputableInPolyTime (fun p : SRIInstance × List (Option ℕ) =>
      bipMeet p.1 p.2 (bipTranspose p.1.numAgents p.2)) E (encList (encOption encNat)) :=
    computableInPolyTime_bipMeet.comp ((hJ.prod hμ).prod hμT)
  have htop : ComputableInPolyTime (fun p : SRIInstance × List (Option ℕ) =>
      bipJoin p.1 p.2 (bipTranspose p.1.numAgents p.2)) E (encList (encOption encNat)) :=
    computableInPolyTime_bipJoin.comp ((hJ.prod hμ).prod hμT)
  have hpar : ComputableInPolyTime (fun p : SRIInstance × List (Option ℕ) =>
      ((p.1, bipMeet p.1 p.2 (bipTranspose p.1.numAgents p.2)),
        bipJoin p.1 p.2 (bipTranspose p.1.numAgents p.2)))
      E (encPair (encPair encSRIInstance (encList (encOption encNat)))
        (encList (encOption encNat))) :=
    (hJ.prod hbot).prod htop
  have hr := ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp hJ)
  have hrow : ComputableInPolyTime
      (fun q : ((SRIInstance × List (Option ℕ)) × List (Option ℕ)) × ℕ =>
        (q.1.1.1.prefList q.2).filter fun j =>
          (match q.1.1.2.getD q.2 none, q.1.2.getD q.2 none with
            | some lo, some hi =>
              decide (q.1.1.1.rank q.2 lo ≤ q.1.1.1.rank q.2 j) &&
                decide (q.1.1.1.rank q.2 j ≤ q.1.1.1.rank q.2 hi)
            | _, _ => false) &&
          (match q.1.1.2.getD j none, q.1.2.getD j none with
            | some lo, some hi =>
              decide (q.1.1.1.rank j lo ≤ q.1.1.1.rank j q.2) &&
                decide (q.1.1.1.rank j q.2 ≤ q.1.1.1.rank j hi)
            | _, _ => false))
      (encPair (encPair (encPair encSRIInstance (encList (encOption encNat)))
        (encList (encOption encNat))) encUnary) (encList encNat) := by
    let P := encPair (encPair encSRIInstance (encList (encOption encNat)))
      (encList (encOption encNat))
    let Q := encPair P encUnary
    have hlist : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1.prefList q.2) Q (encList encNat) :=
      computableInPolyTime_prefList_unary.comp
        (((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
          (ComputableInPolyTime.snd _ _))
    have htest : ComputableInPolyTime
        (fun w : (((SRIInstance × List (Option ℕ)) × List (Option ℕ)) × ℕ) × ℕ =>
          (match w.1.1.1.2.getD w.1.2 none, w.1.1.2.getD w.1.2 none with
            | some lo, some hi =>
              decide (w.1.1.1.1.rank w.1.2 lo ≤ w.1.1.1.1.rank w.1.2 w.2) &&
                decide (w.1.1.1.1.rank w.1.2 w.2 ≤ w.1.1.1.1.rank w.1.2 hi)
            | _, _ => false) &&
          (match w.1.1.1.2.getD w.2 none, w.1.1.2.getD w.2 none with
            | some lo, some hi =>
              decide (w.1.1.1.1.rank w.2 lo ≤ w.1.1.1.1.rank w.2 w.1.2) &&
                decide (w.1.1.1.1.rank w.2 w.1.2 ≤ w.1.1.1.1.rank w.2 hi)
            | _, _ => false))
        (encPair Q encNat) encBool := by
      have hp := (ComputableInPolyTime.fst P encUnary).comp (ComputableInPolyTime.fst Q encNat)
      have hi_b := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd P encUnary).comp (ComputableInPolyTime.fst Q encNat))
      have hj_b : ComputableInPolyTime (fun w : _ × ℕ => w.2) (encPair Q encNat) encNat :=
        ComputableInPolyTime.snd _ _
      exact ComputableInPolyTime.bool_and'
        (computableInPolyTime_clampPred.comp (hp.prod (hi_b.prod hj_b)))
        (computableInPolyTime_clampPred.comp (hp.prod (hj_b.prod hi_b)))
    exact ComputableInPolyTime.filterWithInput hlist htest
  exact poly_congr_bp
    (computableInPolyTime_mkSRIInstance.comp (ComputableInPolyTime.mapWith hrow hpar hr))
    fun _ => rfl

/-! ### Constrained Gale–Shapley `gsFrom` -/

private abbrev GSState := (List ℕ × List (Option ℕ)) × List (Option ℕ)
private abbrev encGSState :=
  encPair (encPair (encList encNat) (encList (encOption encNat))) (encList (encOption encNat))

@[fun_prop]
theorem computableInPolyTime_prefFiltered :
    ComputableInPolyTime
      (fun p : ((SRIInstance × ℕ) × ℕ) × ℕ => prefFiltered p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encSRIInstance encNat) encNat) encNat) (encList encNat) := by
  let E := encPair (encPair (encPair encSRIInstance encNat) encNat) encNat
  have hJ : ComputableInPolyTime (fun p : ((SRIInstance × ℕ) × ℕ) × ℕ => p.1.1.1)
      E encSRIInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hp : ComputableInPolyTime (fun p : ((SRIInstance × ℕ) × ℕ) × ℕ => p.1.1.2) E encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have ht : ComputableInPolyTime (fun p : ((SRIInstance × ℕ) × ℕ) × ℕ => p.1.2) E encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hq : ComputableInPolyTime (fun p : ((SRIInstance × ℕ) × ℕ) × ℕ => p.2) E encNat :=
    ComputableInPolyTime.snd _ _
  have hlist := computableInPolyTime_prefList_binary.comp (hJ.prod hq)
  have htest : ComputableInPolyTime
      (fun w : (((SRIInstance × ℕ) × ℕ) × ℕ) × ℕ =>
        if w.1.2 = w.1.1.1.2 then decide (w.1.1.2 + 1 ≤ w.1.1.1.1.rank w.1.1.1.2 w.2)
        else !(decide (0 < w.1.1.1.1.rank w.1.1.1.2 w.2) &&
          decide (w.1.1.1.1.rank w.1.1.1.2 w.2 ≤ w.1.1.2) &&
          w.1.1.1.1.prefersBool w.2 w.1.1.1.2 w.1.2))
      (encPair E encNat) encBool := by
    have hJ2 := hJ.comp (ComputableInPolyTime.fst E encNat)
    have hp2 := hp.comp (ComputableInPolyTime.fst E encNat)
    have ht2 := ht.comp (ComputableInPolyTime.fst E encNat)
    have hq2 := hq.comp (ComputableInPolyTime.fst E encNat)
    have hr2 : ComputableInPolyTime (fun w : _ × ℕ => w.2) (encPair E encNat) encNat :=
      ComputableInPolyTime.snd _ _
    have hrk := computableInPolyTime_rank_binary.comp ((hJ2.prod hp2).prod hr2)
    have ht1 := ComputableInPolyTime.binary_add.comp (ht2.prod (ComputableInPolyTime.const 1))
    have hc1 := ComputableInPolyTime.binary_le.comp (ht1.prod hrk)
    have hc2 := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.binary_lt.comp ((ComputableInPolyTime.const 0).prod hrk))
          (ComputableInPolyTime.binary_le.comp (hrk.prod ht2)))
        (computableInPolyTime_prefersBool.comp (((hJ2.prod hr2).prod hp2).prod hq2)))
    exact poly_congr_bp
      (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hq2 hp2) hc1 hc2)
      fun w => by
        dsimp only [Function.comp_def]; simp only [decide_eq_true_eq]
  exact ComputableInPolyTime.filterWithInput hlist htest

private def gsApply (J : SRIInstance) (st : GSState) (q r idx : ℕ) : GSState :=
  let next' := st.1.1.set q (idx + 1)
  match st.2.getD r none with
  | none => ((next', st.1.2.set q (some r)), st.2.set r (some q))
  | some q' =>
    if J.prefersBool r q q' then
      ((next', (st.1.2.set q' none).set q (some r)), st.2.set r (some q))
    else
      ((next', st.1.2), st.2)

private theorem computableInPolyTime_gsApplySome :
    ComputableInPolyTime
      (fun z : ((SRIInstance × GSState) × ((ℕ × ℕ) × ℕ)) × ℕ =>
        let next' := z.1.1.2.1.1.set z.1.2.1.1 (z.1.2.2 + 1)
        if z.1.1.1.prefersBool z.1.2.1.2 z.1.2.1.1 z.2 then
          ((next', (z.1.1.2.1.2.set z.2 none).set z.1.2.1.1 (some z.1.2.1.2)),
            z.1.1.2.2.set z.1.2.1.2 (some z.1.2.1.1))
        else
          ((next', z.1.1.2.1.2), z.1.1.2.2))
      (encPair (encPair (encPair encSRIInstance encGSState)
        (encPair (encPair encNat encNat) encNat)) encNat) encGSState := by
  let E0 := encPair encSRIInstance encGSState
  let E1 := encPair (encPair encNat encNat) encNat
  let E2 := encPair E0 E1
  let F := encPair E2 encNat
  have hE0 := (ComputableInPolyTime.fst E0 E1).comp (ComputableInPolyTime.fst E2 encNat)
  have hE1 := (ComputableInPolyTime.snd E0 E1).comp (ComputableInPolyTime.fst E2 encNat)
  have hJ := (ComputableInPolyTime.fst encSRIInstance encGSState).comp hE0
  have hst := (ComputableInPolyTime.snd encSRIInstance encGSState).comp hE0
  have hnext := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hst)
  have hpm := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hst)
  have hrm := (ComputableInPolyTime.snd _ _).comp hst
  have hq := (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp hE1)
  have hr := (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp hE1)
  have hidx := (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp hE1
  have hq' : ComputableInPolyTime (fun z : _ × ℕ => z.2) F encNat :=
    ComputableInPolyTime.snd E2 encNat
  have hnext' := computableInPolyTime_listSet hnext hq
    (ComputableInPolyTime.binary_add.comp (hidx.prod (ComputableInPolyTime.const 1)))
  have hcond := computableInPolyTime_prefersBool.comp (((hJ.prod hr).prod hq).prod hq')
  have hthen := (hnext'.prod (computableInPolyTime_listSet
    (computableInPolyTime_listSet hpm hq' (ComputableInPolyTime.const none))
    hq ((ComputableInPolyTime.optionSome encNat).comp hr))).prod
    (computableInPolyTime_listSet hrm hr ((ComputableInPolyTime.optionSome encNat).comp hq))
  have helse := (hnext'.prod hpm).prod hrm
  exact ComputableInPolyTime.ite' hcond hthen helse

private theorem computableInPolyTime_gsApply :
    ComputableInPolyTime
      (fun x : (SRIInstance × GSState) × ((ℕ × ℕ) × ℕ) =>
        gsApply x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2)
      (encPair (encPair encSRIInstance encGSState)
        (encPair (encPair encNat encNat) encNat)) encGSState := by
  let E0 := encPair encSRIInstance encGSState
  let E1 := encPair (encPair encNat encNat) encNat
  let E := encPair E0 E1
  have hst := (ComputableInPolyTime.snd encSRIInstance encGSState).comp
    (ComputableInPolyTime.fst E0 E1)
  have hnext := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hst)
  have hpm := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hst)
  have hrm := (ComputableInPolyTime.snd _ _).comp hst
  have hq := (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp
      (ComputableInPolyTime.snd E0 E1))
  have hr := (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp
      (ComputableInPolyTime.snd E0 E1))
  have hidx := (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp
    (ComputableInPolyTime.snd E0 E1)
  have hnext' := computableInPolyTime_listSet hnext hq
    (ComputableInPolyTime.binary_add.comp (hidx.prod (ComputableInPolyTime.const 1)))
  have hrm_r := computableInPolyTime_listGetD_bin none hrm hr
  have hnone := (hnext'.prod (computableInPolyTime_listSet hpm hq
    ((ComputableInPolyTime.optionSome encNat).comp hr))).prod
    (computableInPolyTime_listSet hrm hr ((ComputableInPolyTime.optionSome encNat).comp hq))
  exact poly_congr_bp (ComputableInPolyTime.optionElimWithInput
      (body := fun (x : (SRIInstance × GSState) × ((ℕ × ℕ) × ℕ)) (q' : ℕ) =>
        let next' := x.1.2.1.1.set x.2.1.1 (x.2.2 + 1)
        if x.1.1.prefersBool x.2.1.2 x.2.1.1 q' then
          ((next', (x.1.2.1.2.set q' none).set x.2.1.1 (some x.2.1.2)),
            x.1.2.2.set x.2.1.2 (some x.2.1.1))
        else
          ((next', x.1.2.1.2), x.1.2.2))
      hrm_r hnone computableInPolyTime_gsApplySome) fun x => by
    unfold gsApply; dsimp only [Function.comp_def]
    cases x.1.2.2.getD x.2.1.2 none <;> rfl

private theorem computableInPolyTime_gsStep :
    ComputableInPolyTime
      (fun x : ((SRIInstance × ℕ) × ℕ) × GSState => gsStep x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encSRIInstance encNat) encNat) encGSState) encGSState := by
  let P := encPair (encPair encSRIInstance encNat) encNat
  let E := encPair P encGSState
  have hP : ComputableInPolyTime (fun x : ((SRIInstance × ℕ) × ℕ) × GSState => x.1) E P :=
    ComputableInPolyTime.fst _ _
  have hJ : ComputableInPolyTime (fun x : ((SRIInstance × ℕ) × ℕ) × GSState => x.1.1.1)
      E encSRIInstance :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hP)
  have hst : ComputableInPolyTime (fun x : ((SRIInstance × ℕ) × ℕ) × GSState => x.2)
      E encGSState := ComputableInPolyTime.snd _ _
  have hnext := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hst)
  have hpm := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hst)
  have hr := ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp hJ)
  have hfind_test : ComputableInPolyTime
      (fun w : (((SRIInstance × ℕ) × ℕ) × GSState) × ℕ =>
        (w.1.2.1.2.getD w.2 none).isNone &&
          decide (w.1.2.1.1.getD w.2 0 < (prefFiltered w.1.1.1.1 w.1.1.1.2 w.1.1.2 w.2).length))
      (encPair E encUnary) encBool := by
    have hP2 := hP.comp (ComputableInPolyTime.fst E encUnary)
    have hnext2 := hnext.comp (ComputableInPolyTime.fst E encUnary)
    have hpm2 := hpm.comp (ComputableInPolyTime.fst E encUnary)
    have hq_u : ComputableInPolyTime (fun w : _ × ℕ => w.2) (encPair E encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hq_b := ComputableInPolyTime.unary_to_binary.comp hq_u
    have hlen_f := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp
        (computableInPolyTime_prefFiltered.comp (hP2.prod hq_b)))
    exact ComputableInPolyTime.bool_and'
      (computableInPolyTime_optionIsNone (ComputableInPolyTime.listGetDWithInput hpm2 hq_u none))
      (ComputableInPolyTime.binary_lt.comp
        ((ComputableInPolyTime.listGetDWithInput hnext2 hq_u 0).prod hlen_f))
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (x : ((SRIInstance × ℕ) × ℕ) × GSState) (q : ℕ) =>
      (x.2.1.2.getD q none).isNone &&
        decide (x.2.1.1.getD q 0 < (prefFiltered x.1.1.1 x.1.1.2 x.1.2 q).length))
    hr hfind_test
  have hbody : ComputableInPolyTime
      (fun w : (((SRIInstance × ℕ) × ℕ) × GSState) × ℕ =>
        let idx := w.1.2.1.1.getD w.2 0
        let r := (prefFiltered w.1.1.1.1 w.1.1.1.2 w.1.1.2 w.2).getD idx 0
        gsApply w.1.1.1.1 w.1.2 w.2 r idx)
      (encPair E encUnary) encGSState := by
    have hP2 := hP.comp (ComputableInPolyTime.fst E encUnary)
    have hJ2 := hJ.comp (ComputableInPolyTime.fst E encUnary)
    have hst2 := hst.comp (ComputableInPolyTime.fst E encUnary)
    have hnext2 := hnext.comp (ComputableInPolyTime.fst E encUnary)
    have hq_u : ComputableInPolyTime (fun w : _ × ℕ => w.2) (encPair E encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hq_b := ComputableInPolyTime.unary_to_binary.comp hq_u
    have hidx := ComputableInPolyTime.listGetDWithInput hnext2 hq_u 0
    have hr_b := computableInPolyTime_listGetD_bin 0
      (computableInPolyTime_prefFiltered.comp (hP2.prod hq_b)) hidx
    exact poly_congr_bp (computableInPolyTime_gsApply.comp
      ((hJ2.prod hst2).prod ((hq_b.prod hr_b).prod hidx))) fun w => rfl
  exact poly_congr_bp (ComputableInPolyTime.optionElimWithInput
      (body := fun (x : ((SRIInstance × ℕ) × ℕ) × GSState) (q : ℕ) =>
        let idx := x.2.1.1.getD q 0
        let r := (prefFiltered x.1.1.1 x.1.1.2 x.1.2 q).getD idx 0
        gsApply x.1.1.1 x.2 q r idx)
      hfind hst hbody) fun x => by
    change (match (List.range x.1.1.1.numAgents).find? (fun q =>
        (x.2.1.2.getD q none).isNone &&
          decide (x.2.1.1.getD q 0 < (prefFiltered x.1.1.1 x.1.1.2 x.1.2 q).length)) with
      | none => x.2
      | some q =>
        let idx := x.2.1.1.getD q 0
        let r := (prefFiltered x.1.1.1 x.1.1.2 x.1.2 q).getD idx 0
        gsApply x.1.1.1 x.2 q r idx) = _
    dsimp only [Function.comp_def]
    cases (List.range x.1.1.1.numAgents).find? (fun q =>
        (x.2.1.2.getD q none).isNone &&
          decide (x.2.1.1.getD q 0 < (prefFiltered x.1.1.1 x.1.1.2 x.1.2 q).length)) with
    | none => rfl
    | some q => rfl

private theorem length_encGSState_step_le (J : SRIInstance) (p t : ℕ) (st : GSState) :
    (encGSState (gsStep J p t st)).length ≤
      (encGSState st).length + (32 * (encSRIInstance J).length + 40) := by
  have hlen_J : J.numAgents ≤ (encSRIInstance J).length :=
    SizedListEncoding.length_le (encA := encList encNat) (encL := encList (encList encNat)) J.prefs
  have hlen_elem : ∀ q < J.numAgents, ∀ r ∈ J.prefList q,
      (encNat r).length ≤ (encSRIInstance J).length := by
    intro q hq r hr
    rw [prefList_eq_getElem hq] at hr
    exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) _ r hr).trans
      (SizedListEncoding.length_elem_le (encA := encList encNat)
        (encL := encList (encList encNat)) J.prefs _ (List.getElem_mem hq))
  change (encGSState (match (List.range J.numAgents).find? (fun q =>
      (st.1.2.getD q none).isNone &&
        decide (st.1.1.getD q 0 < (prefFiltered J p t q).length)) with
    | none => st
    | some q =>
      let idx := st.1.1.getD q 0
      let r := (prefFiltered J p t q).getD idx 0
      let next' := st.1.1.set q (idx + 1)
      match st.2.getD r none with
      | none => ((next', st.1.2.set q (some r)), st.2.set r (some q))
      | some q' =>
        if J.prefersBool r q q' then
          ((next', (st.1.2.set q' none).set q (some r)), st.2.set r (some q))
        else ((next', st.1.2), st.2))).length ≤ _
  cases hfind : (List.range J.numAgents).find? (fun q =>
      (st.1.2.getD q none).isNone &&
        decide (st.1.1.getD q 0 < (prefFiltered J p t q).length)) with
  | none => dsimp only; omega
  | some q =>
    dsimp only
    have hq_lt : q < J.numAgents := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hqp := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqp
    have hidx_lt : st.1.1.getD q 0 < (prefFiltered J p t q).length := hqp.2
    have hfl_le : (prefFiltered J p t q).length ≤ (encSRIInstance J).length := by
      have h1 := List.length_filter_le (l := J.prefList q)
        (p := fun r => if q = p then decide (t + 1 ≤ J.rank p r) else
          !(decide (0 < J.rank p r) && decide (J.rank p r ≤ t) && J.prefersBool r p q))
      have h2 : (J.prefList q).length ≤ (encList encNat (J.prefList q)).length :=
        SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _
      have h3 : (encList encNat (J.prefList q)).length ≤ (encSRIInstance J).length := by
        rw [prefList_eq_getElem hq_lt]
        exact SizedListEncoding.length_elem_le (encA := encList encNat)
          (encL := encList (encList encNat)) J.prefs _ (List.getElem_mem hq_lt)
      exact h1.trans (h2.trans h3)
    have hidx1_len : (encNat (st.1.1.getD q 0 + 1)).length ≤ (encSRIInstance J).length + 1 :=
      (length_encNat_le_add_one _).trans (by omega)
    have hq_len : (encNat q).length ≤ (encSRIInstance J).length + 1 :=
      (length_encNat_le_add_one q).trans (by omega)
    have hr_len : (encNat ((prefFiltered J p t q).getD (st.1.1.getD q 0) 0)).length ≤
        (encSRIInstance J).length := by
      rw [List.getD_eq_getElem _ _ hidx_lt]
      exact hlen_elem q hq_lt _ (List.mem_filter.mp (List.getElem_mem hidx_lt)).1
    set r := (prefFiltered J p t q).getD (st.1.1.getD q 0) 0
    have hset_n := length_encList_set_le (enc := encNat) st.1.1 q (st.1.1.getD q 0 + 1)
    have hset_pm1 := length_encList_set_le (enc := encOption encNat) st.1.2 q (some r)
    have hset_rm := length_encList_set_le (enc := encOption encNat) st.2 r (some q)
    cases st.2.getD r none with
    | none =>
      simp only [encGSState, length_encPair_eq, encOption_some, List.length_cons]
        at hset_pm1 hset_rm ⊢
      omega
    | some q' =>
      dsimp only
      split_ifs
      · have hset_pm0 := length_encList_set_le (enc := encOption encNat) st.1.2 q' none
        have hset_pm2 := length_encList_set_le (enc := encOption encNat)
          (st.1.2.set q' none) q (some r)
        simp only [encGSState, length_encPair_eq, encOption_some, encOption_none, List.length_cons,
          List.length_nil] at hset_pm0 hset_pm2 hset_rm ⊢
        omega
      · simp only [encGSState, length_encPair_eq]
        omega

private def gsFinish (J : SRIInstance) (pm : List (Option ℕ)) : Option (List (Option ℕ)) :=
  if (List.range J.numAgents).all fun q => (J.prefList q).isEmpty || (pm.getD q none).isSome then
    some pm
  else none

private theorem computableInPolyTime_gsFinish :
    ComputableInPolyTime (fun p : SRIInstance × List (Option ℕ) => gsFinish p.1 p.2)
      (encPair encSRIInstance (encList (encOption encNat)))
      (encOption (encList (encOption encNat))) := by
  let P := encPair encSRIInstance (encList (encOption encNat))
  have hJ : ComputableInPolyTime (fun p : SRIInstance × List (Option ℕ) => p.1) P encSRIInstance :=
    ComputableInPolyTime.fst _ _
  have hpm : ComputableInPolyTime (fun p : SRIInstance × List (Option ℕ) => p.2)
      P (encList (encOption encNat)) := ComputableInPolyTime.snd _ _
  have hr := ComputableInPolyTime.range.comp (computableInPolyTime_numAgents.comp hJ)
  have hall_test : ComputableInPolyTime
      (fun w : (SRIInstance × List (Option ℕ)) × ℕ =>
        (w.1.1.prefList w.2).isEmpty || (w.1.2.getD w.2 none).isSome)
      (encPair P encUnary) encBool :=
    ComputableInPolyTime.bool_or'
      ((ComputableInPolyTime.listIsEmpty' encNat).comp
        (computableInPolyTime_prefList_unary.comp
          ((hJ.comp (ComputableInPolyTime.fst P encUnary)).prod
            (ComputableInPolyTime.snd P encUnary))))
      (ComputableInPolyTime.optionIsSome
        (ComputableInPolyTime.listGetDWithInput
          (hpm.comp (ComputableInPolyTime.fst P encUnary))
          (ComputableInPolyTime.snd P encUnary) none))
  have hall := ComputableInPolyTime.allWith hall_test ComputableInPolyTime.id' hr
  exact poly_congr_bp (ComputableInPolyTime.ite' hall
      ((ComputableInPolyTime.optionSome (encList (encOption encNat))).comp hpm)
      (ComputableInPolyTime.const none))
    fun _ => rfl

private theorem computableInPolyTime_gsIter :
    ComputableInPolyTime
      (fun x : (SRIInstance × ℕ) × ℕ =>
        (gsStep x.1.1 x.1.2 x.2)^[x.1.1.numAgents * x.1.1.numAgents]
          ((List.replicate x.1.1.numAgents 0, List.replicate x.1.1.numAgents none),
            List.replicate x.1.1.numAgents none))
      (encPair (encPair encSRIInstance encNat) encNat) encGSState := by
  have hJ : ComputableInPolyTime (fun x : (SRIInstance × ℕ) × ℕ => x.1.1)
      (encPair (encPair encSRIInstance encNat) encNat) encSRIInstance :=
    (ComputableInPolyTime.fst encSRIInstance encNat).comp
      (ComputableInPolyTime.fst (encPair encSRIInstance encNat) encNat)
  have hn : ComputableInPolyTime (fun x : (SRIInstance × ℕ) × ℕ => x.1.1.numAgents)
      (encPair (encPair encSRIInstance encNat) encNat) encUnary :=
    computableInPolyTime_numAgents.comp hJ
  have hcnt : ComputableInPolyTime
      (fun x : (SRIInstance × ℕ) × ℕ => x.1.1.numAgents * x.1.1.numAgents)
      (encPair (encPair encSRIInstance encNat) encNat) encUnary :=
    ComputableInPolyTime.unary_mul' hn hn
  have hinit : ComputableInPolyTime
      (fun x : (SRIInstance × ℕ) × ℕ =>
        ((List.replicate x.1.1.numAgents 0, List.replicate x.1.1.numAgents none),
          List.replicate x.1.1.numAgents none) : (SRIInstance × ℕ) × ℕ → GSState)
      (encPair (encPair encSRIInstance encNat) encNat) encGSState :=
    ((ComputableInPolyTime.replicate hn (ComputableInPolyTime.const 0)).prod
      (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const none))).prod
      (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const none))
  have hgrowth_pb : PolyBounded
      (fun x : (SRIInstance × ℕ) × ℕ =>
        (encPair (encPair encSRIInstance encNat) encNat x).length)
      (fun x => 32 * (encSRIInstance x.1.1).length + 40) :=
    ((PolyBounded.const 32).mul hJ.polyBounded_length).add (PolyBounded.const 40)
  exact ComputableInPolyTime.iterateWith_of_bounded_growth
    (par := id) (step := fun (p : (SRIInstance × ℕ) × ℕ) (st : GSState) =>
      gsStep p.1.1 p.1.2 p.2 st)
    ComputableInPolyTime.id' hcnt hinit computableInPolyTime_gsStep hgrowth_pb
    fun x st => length_encGSState_step_le x.1.1 x.1.2 x.2 st

/-- **Polynomial-time certificate for constrained Gale–Shapley `gsFrom`**. -/
@[fun_prop]
theorem computableInPolyTime_gsFrom :
    ComputableInPolyTime (fun x : (SRIInstance × ℕ) × ℕ => gsFrom x.1.1 x.1.2 x.2)
      (encPair (encPair encSRIInstance encNat) encNat)
      (encOption (encList (encOption encNat))) := by
  have hJ : ComputableInPolyTime (fun x : (SRIInstance × ℕ) × ℕ => x.1.1)
      (encPair (encPair encSRIInstance encNat) encNat) encSRIInstance :=
    (ComputableInPolyTime.fst encSRIInstance encNat).comp
      (ComputableInPolyTime.fst (encPair encSRIInstance encNat) encNat)
  have hpm := (ComputableInPolyTime.snd (encList encNat) (encList (encOption encNat))).comp
    ((ComputableInPolyTime.fst (encPair (encList encNat) (encList (encOption encNat)))
      (encList (encOption encNat))).comp computableInPolyTime_gsIter)
  exact poly_congr_bp (computableInPolyTime_gsFinish.comp (hJ.prod hpm)) fun _ => rfl

end Papers.arxiv_2110_02555
