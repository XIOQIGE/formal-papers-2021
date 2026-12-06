module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, Valia Mitsou, "Fine-grained
   Meta-Theorems for Vertex Integrity", arXiv:2109.10333, https://arxiv.org/abs/2109.10333, DOI:
   https://doi.org/10.46298/lmcs-20(4:18)2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10333.PrenexClique
public import Papers.arxiv_2109_10333.ReductionEncodeTime
public import Papers.arxiv_2109_10333.CliqueReduction
public import Papers.arxiv_2109_10333.Algorithms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Reduction from `Clique` to `FOModelChecking`

This module defines the concrete reduction `cliqueToFOMC` from `Clique` to `FOModelChecking` and
proves that both `phiCliquePrenex` and `cliqueToFOMC` run in polynomial time on multi-tape Turing
machines, supporting Theorem `thm:hard1` of Lampis and Mitsou, *Fine-grained Meta-Theorems for
Vertex Integrity* (`arXiv:2109.10333`, LMCS 2024).

## Main definitions

* `trivialYesFOMC`, `trivialNoFOMC`: constant YES and NO instances of `FOModelChecking`.
* `cliqueToFOMC`: polynomial-time reduction from `Clique` to `FOModelChecking`.

## Main results

* `trivialYesFOMC_mem`, `trivialNoFOMC_not_mem`: correctness of the trivial base instances.
* `computableInPolyTime_phiCliquePrenex`: `phiCliquePrenex` is computable in polynomial time from
  unary `q`.
* `computableInPolyTime_cliqueToFOMC`: `cliqueToFOMC` is computable in polynomial time.
-/

public section

namespace Papers.arxiv_2109_10333

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Triplet MSOFormula PrenexMSO

/-! ### Trivial Base Instances and Concrete Reduction `cliqueToFOMC` -/

/-- Trivial constant YES instance for FO model checking (`⟨[0], []⟩`, `∃ x_0, x_0 = x_0`). -/
@[expose] def trivialYesFOMC : ModelCheckInstance :=
  ⟨⟨[0], []⟩, [], ⟨[⟨false, false, 0⟩], [⟨1, 0, 0⟩]⟩⟩

/-- Trivial constant NO instance for FO model checking (`⟨[0], []⟩`, `⊥`). -/
@[expose] def trivialNoFOMC : ModelCheckInstance :=
  ⟨⟨[0], []⟩, [], ⟨[], [⟨5, 0, 0⟩]⟩⟩

theorem trivialYesFOMC_mem : trivialYesFOMC ∈ FOModelChecking := by
  refine ⟨by decide, ?_⟩
  simp only [trivialYesFOMC, ModelsGraph, toMSO_eq_foldr, tokensToMSO_eq_headD,
    tokensToMSOAux_cons, tokensToMSOAux_nil,
    List.foldr_cons, List.foldr_nil, List.headD_cons,
    applyQuant_fo_ex, models_existsV, substV_eq,
    show (AtomTerm.const 0 = .var 0) ↔ False by simp, ite_false,
    Models, Triplet.updateLabel_label, Function.update_self, Option.some.injEq]
  exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, rfl, rfl, rfl⟩

theorem trivialNoFOMC_not_mem : trivialNoFOMC ∉ FOModelChecking := by
  rintro ⟨_, h⟩
  simp [trivialNoFOMC, ModelsGraph, toMSO_eq_foldr, tokensToMSO_eq_headD] at h

/-- Polynomial-time reduction from `Clique` to `FOModelChecking`. -/
@[expose] def cliqueToFOMC (x : CliqueInstance) : ModelCheckInstance :=
  if x.m == 0 then trivialYesFOMC
  else if x.m == 1 then
    if x.graph.vertices.isEmpty then trivialNoFOMC else trivialYesFOMC
  else if x.graph.distinctVertices.length < x.m then trivialNoFOMC
  else
    let H := redGraphOfGraph x.graph
    ⟨H.1, H.2, phiCliquePrenex (min x.m x.graph.distinctVertices.length)⟩

theorem cliqueToFOMC_eq (x : CliqueInstance) :
    cliqueToFOMC x =
      if x.m == 0 then trivialYesFOMC
      else if x.m == 1 then
        if x.graph.vertices.isEmpty then trivialNoFOMC else trivialYesFOMC
      else if x.graph.distinctVertices.length < x.m then trivialNoFOMC
      else
        let H := redGraphOfGraph x.graph
        ⟨H.1, H.2, phiCliquePrenex (min x.m x.graph.distinctVertices.length)⟩ := rfl

/-! ### Polynomial-Time Certificates for `phiCliquePrenex` and `cliqueToFOMC` -/

private theorem renamePrenexFO_quantifiers (f : ℕ → ℕ) (φ : PrenexMSO) :
    (renamePrenexFO f φ).quantifiers =
      φ.quantifiers.map fun q => ⟨q.isSet, q.isUniversal, f q.idx⟩ := rfl

private theorem renamePrenexFO_matrix (f : ℕ → ℕ) (φ : PrenexMSO) :
    (renamePrenexFO f φ).matrix =
      φ.matrix.map fun t => if t.tag ≤ 2 then ⟨t.tag, f t.arg1, f t.arg2⟩ else t := rfl

private theorem computableInPolyTime_renamePrenexFO_of_shift {P : Type} {encP : P ↪ List Bool}
    {shift : P → ℕ → ℕ} (φ : PrenexMSO)
    (hshift : ComputableInPolyTime (fun q : P × ℕ => shift q.1 q.2) (encPair encP encNat) encNat) :
    ComputableInPolyTime (fun p : P => (renamePrenexFO (shift p) φ).quantifiers)
      encP (encList encPrenexQuant) ∧
    ComputableInPolyTime (fun p : P => (renamePrenexFO (shift p) φ).matrix)
      encP (encList encQFreeToken) := by
  have hQuantMk : ComputableInPolyTime
      (fun p : (Bool × Bool) × ℕ => PrenexQuant.mk p.1.1 p.1.2 p.2)
      (encPair (encPair encBool encBool) encNat) encPrenexQuant :=
    of_eq fun _ => rfl
  have hTokenMk : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) => QFreeToken.mk p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encQFreeToken :=
    of_eq fun _ => rfl
  refine ⟨?_, ?_⟩
  · simp only [renamePrenexFO_quantifiers]
    refine mapWith (encIn := encP) (encP := encP)
      (encA := encPrenexQuant) (encB := encPrenexQuant)
      (f := fun r : P × PrenexQuant => ⟨r.2.isSet, r.2.isUniversal, shift r.1 r.2.idx⟩)
      (par := id) (list := fun _ => φ.quantifiers) ?_ id' (const φ.quantifiers)
    have hr := snd encP encPrenexQuant
    have h1 : ComputableInPolyTime (fun r : P × PrenexQuant => r.2.isSet)
        (encPair encP encPrenexQuant) encBool :=
      computableInPolyTime_prenexQuant_isSet.comp' hr
    have h2 : ComputableInPolyTime (fun r : P × PrenexQuant => r.2.isUniversal)
        (encPair encP encPrenexQuant) encBool :=
      computableInPolyTime_prenexQuant_isUniversal.comp' hr
    have h3 : ComputableInPolyTime (fun r : P × PrenexQuant => shift r.1 r.2.idx)
        (encPair encP encPrenexQuant) encNat :=
      hshift.comp' ((fst encP encPrenexQuant).prod (computableInPolyTime_prenexQuant_idx.comp' hr))
    have h12 : ComputableInPolyTime (fun r : P × PrenexQuant => (r.2.isSet, r.2.isUniversal))
        (encPair encP encPrenexQuant) (encPair encBool encBool) :=
      h1.prod h2
    have h123 : ComputableInPolyTime
        (fun r : P × PrenexQuant => ((r.2.isSet, r.2.isUniversal), shift r.1 r.2.idx))
        (encPair encP encPrenexQuant) (encPair (encPair encBool encBool) encNat) :=
      h12.prod h3
    simpa only [Function.comp_def] using hQuantMk.comp h123
  · simp only [renamePrenexFO_matrix]
    refine mapWith (encIn := encP) (encP := encP)
      (encA := encQFreeToken) (encB := encQFreeToken)
      (f := fun r : P × QFreeToken =>
        if r.2.tag ≤ 2 then ⟨r.2.tag, shift r.1 r.2.arg1, shift r.1 r.2.arg2⟩ else r.2)
      (par := id) (list := fun _ => φ.matrix) ?_ id' (const φ.matrix)
    have hr := snd encP encQFreeToken
    have htag := computableInPolyTime_qfreeToken_tag.comp' hr
    have ha1 : ComputableInPolyTime (fun r : P × QFreeToken => shift r.1 r.2.arg1)
        (encPair encP encQFreeToken) encNat :=
      hshift.comp' ((fst encP encQFreeToken).prod (computableInPolyTime_qfreeToken_arg1.comp' hr))
    have ha2 : ComputableInPolyTime (fun r : P × QFreeToken => shift r.1 r.2.arg2)
        (encPair encP encQFreeToken) encNat :=
      hshift.comp' ((fst encP encQFreeToken).prod (computableInPolyTime_qfreeToken_arg2.comp' hr))
    have hcond : ComputableInPolyTime (fun r : P × QFreeToken => decide (r.2.tag ≤ 2))
        (encPair encP encQFreeToken) encBool :=
      binary_le.comp' (htag.prod (const 2))
    have hyes : ComputableInPolyTime
        (fun r : P × QFreeToken =>
          (⟨r.2.tag, shift r.1 r.2.arg1, shift r.1 r.2.arg2⟩ : QFreeToken))
        (encPair encP encQFreeToken) encQFreeToken := by
      have ha12 := ha1.prod ha2
      simpa only [Function.comp_def] using hTokenMk.comp (htag.prod ha12)
    exact ite_decide hcond hyes hr

private theorem length_encOption_some_local {α : Type*} (enc : α ↪ List Bool) (a : α) :
    (encOption enc (some a)).length = (enc a).length + 1 :=
  List.length_cons

private theorem length_encList_mono_sublist_lb {α : Type*} {enc : α ↪ List Bool}
    {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (encList enc l₁).length ≤ (encList enc l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [length_encList] at ih ⊢; simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih =>
    simp only [length_encList] at ih ⊢; simp only [List.map_cons, List.sum_cons]; omega

/-- Polynomial-time computability of `phiCliquePrenex` from unary `q`. -/
theorem computableInPolyTime_phiCliquePrenex :
    ComputableInPolyTime phiCliquePrenex encUnary encPrenexMSO := by
  have hQuantMk : ComputableInPolyTime
      (fun p : (Bool × Bool) × ℕ => PrenexQuant.mk p.1.1 p.1.2 p.2)
      (encPair (encPair encBool encBool) encNat) encPrenexQuant :=
    of_eq fun _ => rfl
  have hTokenMk : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) => QFreeToken.mk p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encQFreeToken :=
    of_eq fun _ => rfl
  have hrpnConj : ComputableInPolyTime rpnConj
      (encList (encList encQFreeToken)) (encList encQFreeToken) := by
    let encToks := encList encQFreeToken
    let encLL := encList encToks
    let encOpt := encOption encToks
    let step : List (List QFreeToken) → Option (List QFreeToken) → List QFreeToken →
        Option (List QFreeToken) :=
      fun _ acc t =>
        match acc with
        | none => some t
        | some a => some (t ++ [⟨4, 0, 0⟩] ++ a ++ [⟨4, 0, 0⟩, ⟨3, 0, 0⟩, ⟨4, 0, 0⟩])
    have hstep : ComputableInPolyTime
        (fun p : (List (List QFreeToken) × Option (List QFreeToken)) × List QFreeToken =>
          step p.1.1 p.1.2 p.2)
        (encPair (encPair encLL encOpt) encToks) encOpt := by
      let encQ := encPair (encPair encLL encOpt) encToks
      have hacc : ComputableInPolyTime (fun p => p.1.2) encQ encOpt := (snd _ _).comp (fst _ _)
      have ht : ComputableInPolyTime (fun p => p.2) encQ encToks := snd _ _
      have hnone : ComputableInPolyTime (fun p => p.1.2.isNone) encQ encBool :=
        (bool_not.comp (optionIsSome hacc)).of_enc_eq fun p => by
          cases h : p.1.2 <;> simp [Function.comp_apply, h]
      have ha : ComputableInPolyTime (fun p => p.1.2.getD []) encQ encToks :=
        (optionGetD encToks).comp' (hacc.prod (const ([] : List QFreeToken)))
      have hcomb : ComputableInPolyTime
          (fun p : (List (List QFreeToken) × Option (List QFreeToken)) × List QFreeToken =>
            p.2 ++ [⟨4, 0, 0⟩] ++ p.1.2.getD [] ++ [⟨4, 0, 0⟩, ⟨3, 0, 0⟩, ⟨4, 0, 0⟩])
          encQ encToks :=
        (listAppend encQFreeToken).comp'
          (((listAppend encQFreeToken).comp'
            (((listAppend encQFreeToken).comp' (ht.prod (const [⟨4, 0, 0⟩]))).prod ha)).prod
            (const [⟨4, 0, 0⟩, ⟨3, 0, 0⟩, ⟨4, 0, 0⟩]))
      have hres := hnone.ite' ((optionSome encToks).comp' ht) ((optionSome encToks).comp' hcomb)
      convert hres using 1
      funext p; cases p.1.2 <;> simp [step]
    have hfold := foldlWith (encIn := encLL) (encP := encLL) (encA := encToks)
      (encL := encLL) (encB := encOpt)
      (par := id) (list := List.reverse) (init := fun _ => (none : Option (List QFreeToken)))
      (step := step) id' (listReverse encToks) (const none) hstep
      (B := fun l => 500 * (encLL l).length + 100) (by growth_poly)
      (by
        intro l i _
        have hlen_step : ∀ (xs : List (List QFreeToken)) (acc : Option (List QFreeToken)),
            (encOpt (xs.foldl (fun a t => step l a t) acc)).length ≤
              (encOpt acc).length + (encLL xs).length +
                xs.length * (4 * (encToks [⟨4, 0, 0⟩, ⟨3, 0, 0⟩, ⟨4, 0, 0⟩]).length + 24) := by
          intro xs; induction xs with
          | nil => intro acc; simp
          | cons t ts ih =>
            intro acc; simp only [List.foldl_cons]
            refine (ih _).trans ?_
            have ht_le : (encOpt (step l acc t)).length ≤
                (encOpt acc).length + (encToks t).length +
                (4 * (encToks [⟨4, 0, 0⟩, ⟨3, 0, 0⟩, ⟨4, 0, 0⟩]).length + 24) := by
              cases acc with
              | none =>
                simp only [step, encOpt, length_encOption_some_local]; omega
              | some a =>
                simp only [step, encOpt, encToks, length_encOption_some_local, length_encList,
                  List.map_append, List.sum_append]
                have h1 : ([⟨4, 0, 0⟩] : List QFreeToken).map
                    (fun x => 2 * (encQFreeToken x).length + 1) =
                    [2 * (encQFreeToken ⟨4, 0, 0⟩).length + 1] := rfl
                have h3 : ([⟨4, 0, 0⟩, ⟨3, 0, 0⟩, ⟨4, 0, 0⟩] : List QFreeToken).map
                    (fun x => 2 * (encQFreeToken x).length + 1) =
                    [2 * (encQFreeToken ⟨4, 0, 0⟩).length + 1,
                     2 * (encQFreeToken ⟨3, 0, 0⟩).length + 1,
                     2 * (encQFreeToken ⟨4, 0, 0⟩).length + 1] := rfl
                simp only [h1, h3, List.sum_cons, List.sum_nil]; omega
            have hcons : (encLL (t :: ts)).length =
                2 * (encToks t).length + 1 + (encLL ts).length := by
              simp [encLL, length_encList]
            rw [hcons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        have hsub : (l.reverse.take i).Sublist l.reverse := List.take_sublist _ _
        have h1 := hlen_step (l.reverse.take i) none
        have h2 := length_encList_mono_sublist_lb (enc := encToks) hsub
        have h3 : (encLL l.reverse).length = (encLL l).length := length_encList_reverse _ _
        have h4 : (l.reverse.take i).length ≤ (encLL l).length :=
          hsub.length_le.trans (by rw [List.length_reverse]; exact length_le_length_encList _ _)
        have h5 : (encToks [⟨4, 0, 0⟩, ⟨3, 0, 0⟩, ⟨4, 0, 0⟩]).length ≤ 100 := by decide
        have h6 : (encOpt none).length ≤ 2 := by decide
        change (encOpt ((l.reverse.take i).foldl (fun a t => step l a t) none)).length ≤ _
        nlinarith)
    have hres := (optionGetD encToks).comp'
      (hfold.prod (const ([⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨4, 0, 0⟩, ⟨3, 0, 0⟩] : List QFreeToken)))
    convert hres using 1
    funext l
    have hfold_eq : ∀ (xs : List (List QFreeToken)),
        xs.reverse.foldl (fun a t => step l a t) none =
          match xs with | [] => none | _ => some (rpnConj xs) := by
      intro xs; induction xs with
      | nil => rfl
      | cons t ts ih =>
        cases ts with
        | nil => rfl
        | cons t₂ ts' =>
          rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl
    rw [hfold_eq]
    cases l <;> rfl
  have hshiftW : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => shiftW p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encNat) encNat := by
    simp only [shiftW_eq]
    let encQ := encPair (encPair encUnary encUnary) encNat
    have hq : ComputableInPolyTime (fun p => p.1.1) encQ encUnary := (fst _ _).comp (fst _ _)
    have hi : ComputableInPolyTime (fun p => p.1.2) encQ encUnary := (snd _ _).comp (fst _ _)
    have hidx : ComputableInPolyTime (fun p => p.2) encQ encNat := snd _ _
    have h0 := beq hidx (const 0)
    have hsum := binary_add.comp
      ((binary_add.comp ((binary_add.comp ((unary_to_binary.comp hq).prod (const 2))).prod
        (binary_mul.comp ((const phiWTemplateBound).prod (unary_to_binary.comp hi))))).prod hidx)
    exact h0.ite' (unary_to_binary.comp hi) hsum
  have hshiftAdj : ComputableInPolyTime (fun p : ℕ × ℕ => shiftAdj p.1 p.2)
      (encPair encUnary encNat) encNat := by
    simp only [shiftAdj_eq]
    let encQ := encPair encUnary encNat
    have hq : ComputableInPolyTime (fun p => p.1) encQ encUnary := fst _ _
    have hidx : ComputableInPolyTime (fun p => p.2) encQ encNat := snd _ _
    have h0 := beq hidx (const 0)
    have h1 := beq hidx (const 1)
    have hq1 := unary_add.comp (hq.prod (const 1))
    have hsum := binary_add.comp
      ((binary_add.comp ((binary_add.comp ((unary_to_binary.comp hq).prod (const 2))).prod
        (binary_mul.comp ((const phiWTemplateBound).prod (unary_to_binary.comp hq1))))).prod hidx)
    exact h0.ite' (unary_to_binary.comp hq) (h1.ite' (unary_to_binary.comp hq1) hsum)
  have hrenQ_W : ComputableInPolyTime
      (fun p : ℕ × ℕ => (renamePrenexFO (shiftW p.1 p.2) phiWTemplate).quantifiers)
      (encPair encUnary encUnary) (encList encPrenexQuant) :=
    (computableInPolyTime_renamePrenexFO_of_shift phiWTemplate hshiftW).1
  have hrenM_W : ComputableInPolyTime
      (fun p : ℕ × ℕ => (renamePrenexFO (shiftW p.1 p.2) phiWTemplate).matrix)
      (encPair encUnary encUnary) (encList encQFreeToken) :=
    (computableInPolyTime_renamePrenexFO_of_shift phiWTemplate hshiftW).2
  have hrenQ_Adj : ComputableInPolyTime
      (fun q : ℕ => (renamePrenexFO (shiftAdj q) phiAdjTemplate).quantifiers)
      encUnary (encList encPrenexQuant) :=
    (computableInPolyTime_renamePrenexFO_of_shift phiAdjTemplate hshiftAdj).1
  have hrenM_Adj : ComputableInPolyTime
      (fun q : ℕ => (renamePrenexFO (shiftAdj q) phiAdjTemplate).matrix)
      encUnary (encList encQFreeToken) :=
    (computableInPolyTime_renamePrenexFO_of_shift phiAdjTemplate hshiftAdj).2
  have hrng : ComputableInPolyTime List.range encUnary (encList encUnary) := range
  have hq0 : ComputableInPolyTime
      (fun q : ℕ => (List.range q).map fun i => (⟨false, false, i⟩ : PrenexQuant))
      encUnary (encList encPrenexQuant) := by
    have hff : ComputableInPolyTime (fun _ : ℕ => (false, false))
        encUnary (encPair encBool encBool) :=
      (const (encIn := encUnary) false).prod (const (encIn := encUnary) false)
    have hmk : ComputableInPolyTime (fun i : ℕ => (⟨false, false, i⟩ : PrenexQuant))
        encUnary encPrenexQuant := by
      simpa only [Function.comp_def] using hQuantMk.comp (hff.prod unary_to_binary)
    simpa only [Function.comp_def] using (map (encA := encUnary) (encB :=
      encPrenexQuant) hmk).comp hrng
  have hqsW : ComputableInPolyTime
      (fun q : ℕ => (List.range q).flatMap fun i =>
        (renamePrenexFO (shiftW q i) phiWTemplate).quantifiers)
      encUnary (encList encPrenexQuant) :=
    flatMapWith (encIn := encUnary) (encP := encUnary) (encA := encUnary) (encB := encPrenexQuant)
      hrenQ_W id' hrng
  have hqMid : ComputableInPolyTime
      (fun q : ℕ => ([⟨false, true, q⟩, ⟨false, true, q + 1⟩] : List PrenexQuant))
      encUnary (encList encPrenexQuant) := by
    have hft : ComputableInPolyTime (fun _ : ℕ => (false, true))
        encUnary (encPair encBool encBool) :=
      (const (encIn := encUnary) false).prod (const (encIn := encUnary) true)
    have h0 : ComputableInPolyTime (fun q : ℕ => (⟨false, true, q⟩ : PrenexQuant))
        encUnary encPrenexQuant := by
      simpa only [Function.comp_def] using hQuantMk.comp (hft.prod unary_to_binary)
    have hq1 : ComputableInPolyTime (fun q : ℕ => q + 1) encUnary encNat :=
      unary_to_binary.comp (unary_add.comp (id'.prod (const (encIn := encUnary) 1)))
    have h1 : ComputableInPolyTime (fun q : ℕ => (⟨false, true, q + 1⟩ : PrenexQuant))
        encUnary encPrenexQuant := by
      simpa only [Function.comp_def] using hQuantMk.comp (hft.prod hq1)
    have htail : ComputableInPolyTime (fun q : ℕ => ([⟨false, true, q + 1⟩] : List PrenexQuant))
        encUnary (encList encPrenexQuant) := by
      simpa only [Function.comp_def] using
        (cons encPrenexQuant).comp (h1.prod (const (encIn := encUnary) ([] : List PrenexQuant)))
    simpa only [Function.comp_def] using (cons encPrenexQuant).comp (h0.prod htail)
  have hquants : ComputableInPolyTime (fun q => (phiCliquePrenex q).quantifiers)
      encUnary (encList encPrenexQuant) := by
    have h := (listAppend encPrenexQuant).comp'
      (((listAppend encPrenexQuant).comp'
        (((listAppend encPrenexQuant).comp' (hq0.prod hqsW)).prod hqMid)).prod hrenQ_Adj)
    exact h
  have hmatW : ComputableInPolyTime
      (fun q : ℕ => rpnConj ((List.range q).map fun i =>
        (renamePrenexFO (shiftW q i) phiWTemplate).matrix))
      encUnary (encList encQFreeToken) :=
    hrpnConj.comp' (mapWith (encIn := encUnary) (encP := encUnary) (encA := encUnary)
      (encB := encList encQFreeToken) hrenM_W id' hrng)
  have hmatNe : ComputableInPolyTime
      (fun q : ℕ => rpnConj ((List.range q).flatMap fun i =>
        ((List.range q).filter fun j => i < j).map fun j => [⟨1, i, j⟩, ⟨4, 0, 0⟩]))
      encUnary (encList encQFreeToken) := by
    have hinner : ComputableInPolyTime
        (fun p : ℕ × ℕ => ((List.range p.1).filter fun j => p.2 < j).map fun j =>
          ([⟨1, p.2, j⟩, ⟨4, 0, 0⟩] : List QFreeToken))
        (encPair encUnary encUnary) (encList (encList encQFreeToken)) := by
      have hfilt := filterWith (encIn := encPair encUnary encUnary) (encP := encUnary)
        (encA := encUnary)
        (test := fun r : ℕ × ℕ => decide (r.1 < r.2)) (par := fun p : ℕ × ℕ => p.2)
        (list := fun p : ℕ × ℕ => List.range p.1)
        unary_lt (snd _ _) (hrng.comp' (fst _ _))
      refine mapWith (encIn := encPair encUnary encUnary) (encP := encUnary) (encA := encUnary)
        (encB := encList encQFreeToken)
        (f := fun r : ℕ × ℕ => [⟨1, r.1, r.2⟩, ⟨4, 0, 0⟩]) (par := fun p : ℕ × ℕ => p.2)
        (list := fun p => (List.range p.1).filter fun j => p.2 < j) ?_ (snd _ _) hfilt
      have ht1 : ComputableInPolyTime (fun r : ℕ × ℕ => (⟨1, r.1, r.2⟩ : QFreeToken))
          (encPair encUnary encUnary) encQFreeToken := by
        have hpair := (unary_to_binary.comp (fst encUnary encUnary)).prod
          (unary_to_binary.comp (snd encUnary encUnary))
        simpa only [Function.comp_def] using
          hTokenMk.comp ((const (encIn := encPair encUnary encUnary) 1).prod hpair)
      simpa only [Function.comp_def] using
        (cons encQFreeToken).comp (ht1.prod (const (encIn :=
          encPair encUnary encUnary) ([⟨4, 0, 0⟩] : List QFreeToken)))
    exact hrpnConj.comp' (flatMapWith (encIn := encUnary) (encP := encUnary) (encA := encUnary)
      (encB := encList encQFreeToken) hinner id' hrng)
  have hmatNeQ : ComputableInPolyTime
      (fun q : ℕ => rpnConj ((List.range q).map fun i => [⟨1, q, i⟩, ⟨4, 0, 0⟩]))
      encUnary (encList encQFreeToken) := by
    refine hrpnConj.comp' (mapWith (encIn := encUnary) (encP := encUnary) (encA := encUnary)
      (encB := encList encQFreeToken)
      (f := fun r : ℕ × ℕ => [⟨1, r.1, r.2⟩, ⟨4, 0, 0⟩]) (par := id) (list := List.range)
      ?_ id' hrng)
    have ht1 : ComputableInPolyTime (fun r : ℕ × ℕ => (⟨1, r.1, r.2⟩ : QFreeToken))
        (encPair encUnary encUnary) encQFreeToken := by
      have hpair := (unary_to_binary.comp (fst encUnary encUnary)).prod
        (unary_to_binary.comp (snd encUnary encUnary))
      simpa only [Function.comp_def] using
        hTokenMk.comp ((const (encIn := encPair encUnary encUnary) 1).prod hpair)
    simpa only [Function.comp_def] using
      (cons encQFreeToken).comp (ht1.prod (const (encIn :=
        encPair encUnary encUnary) ([⟨4, 0, 0⟩] : List QFreeToken)))
  have hmatNeQ1 : ComputableInPolyTime
      (fun q : ℕ => rpnConj ((List.range q).map fun i => [⟨1, q + 1, i⟩, ⟨4, 0, 0⟩]))
      encUnary (encList encQFreeToken) := by
    refine hrpnConj.comp' (mapWith (encIn := encUnary) (encP := encUnary) (encA := encUnary)
      (encB := encList encQFreeToken)
      (f := fun r : ℕ × ℕ => [⟨1, r.1, r.2⟩, ⟨4, 0, 0⟩])
      (par := fun q => q + 1) (list := List.range) ?_ (unary_add.comp' (id'.prod (const 1))) hrng)
    have ht1 : ComputableInPolyTime (fun r : ℕ × ℕ => (⟨1, r.1, r.2⟩ : QFreeToken))
        (encPair encUnary encUnary) encQFreeToken := by
      have hpair := (unary_to_binary.comp (fst encUnary encUnary)).prod
        (unary_to_binary.comp (snd encUnary encUnary))
      simpa only [Function.comp_def] using
        hTokenMk.comp ((const (encIn := encPair encUnary encUnary) 1).prod hpair)
    simpa only [Function.comp_def] using
      (cons encQFreeToken).comp (ht1.prod (const (encIn :=
        encPair encUnary encUnary) ([⟨4, 0, 0⟩] : List QFreeToken)))
  have hrpnOr : ∀ {f g : ℕ → List QFreeToken},
      ComputableInPolyTime f encUnary (encList encQFreeToken) →
      ComputableInPolyTime g encUnary (encList encQFreeToken) →
      ComputableInPolyTime (fun q => rpnOr (f q) (g q)) encUnary (encList encQFreeToken) :=
    fun hf hg => (listAppend encQFreeToken).comp'
      (((listAppend encQFreeToken).comp' (hf.prod hg)).prod
        (const ([⟨3, 0, 0⟩] : List QFreeToken)))
  have hrpnAnd : ∀ {f g : ℕ → List QFreeToken},
      ComputableInPolyTime f encUnary (encList encQFreeToken) →
      ComputableInPolyTime g encUnary (encList encQFreeToken) →
      ComputableInPolyTime (fun q => rpnAnd (f q) (g q)) encUnary (encList encQFreeToken) :=
    fun hf hg => (listAppend encQFreeToken).comp'
      (((listAppend encQFreeToken).comp'
        (((listAppend encQFreeToken).comp'
          (hf.prod (const ([⟨4, 0, 0⟩] : List QFreeToken)))).prod hg)).prod
        (const ([⟨4, 0, 0⟩, ⟨3, 0, 0⟩, ⟨4, 0, 0⟩] : List QFreeToken)))
  have heqQQ1 : ComputableInPolyTime (fun q : ℕ => ([⟨1, q, q + 1⟩] : List QFreeToken))
      encUnary (encList encQFreeToken) := by
    have hq1 : ComputableInPolyTime (fun q : ℕ => q + 1) encUnary encNat :=
      unary_to_binary.comp (unary_add.comp (id'.prod (const (encIn := encUnary) 1)))
    have ht1 : ComputableInPolyTime (fun q : ℕ => (⟨1, q, q + 1⟩ : QFreeToken))
        encUnary encQFreeToken := by
      simpa only [Function.comp_def] using
        hTokenMk.comp ((const (encIn := encUnary) 1).prod (unary_to_binary.prod hq1))
    simpa only [Function.comp_def] using
      (cons encQFreeToken).comp (ht1.prod (const (encIn := encUnary) ([] : List QFreeToken)))
  have hmatClause := hrpnOr hmatNeQ (hrpnOr hmatNeQ1 (hrpnOr heqQQ1 hrenM_Adj))
  have hmatrix : ComputableInPolyTime (fun q => (phiCliquePrenex q).matrix)
      encUnary (encList encQFreeToken) := hrpnAnd hmatW (hrpnAnd hmatNe hmatClause)
  have hres := computableInPolyTime_prenexMSO_mk.comp (hquants.prod hmatrix)
  simpa only [Function.comp_def] using hres

/-- Polynomial-time computability of `cliqueToFOMC`. -/
theorem computableInPolyTime_cliqueToFOMC :
    ComputableInPolyTime cliqueToFOMC encCliqueInstance encModelCheckInstance := by
  unfold cliqueToFOMC
  have hG : ComputableInPolyTime (fun x : CliqueInstance => x.graph) encCliqueInstance encGraph :=
    encCliqueInstance_graph_polyTime id'
  have hm : ComputableInPolyTime (fun x : CliqueInstance => x.m) encCliqueInstance encNat :=
    encCliqueInstance_m_polyTime id'
  have hVlen : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (length_list encNat).comp' (Graph.computableInPolyTime_distinctVertices.comp' hG)
  have hmin : ComputableInPolyTime
      (fun x : CliqueInstance => min x.m x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (binary_min_unary.comp' (hVlen.prod hm)).of_enc_eq fun x =>
      congrArg encUnary (min_comm _ _)
  have hm0 : ComputableInPolyTime (fun x : CliqueInstance => x.m == 0)
      encCliqueInstance encBool := beq hm (const 0)
  have hm1 : ComputableInPolyTime (fun x : CliqueInstance => x.m == 1)
      encCliqueInstance encBool := beq hm (const 1)
  have hVerts : ComputableInPolyTime (fun x : CliqueInstance => x.graph.vertices)
      encCliqueInstance (encList encNat) :=
    encGraph_vertices_polyTime hG
  have hemp : ComputableInPolyTime (fun x : CliqueInstance => x.graph.vertices.isEmpty)
      encCliqueInstance encBool :=
    (listIsEmpty' encNat).comp' hVerts
  have hlt : ComputableInPolyTime
      (fun x : CliqueInstance => decide (x.graph.distinctVertices.length < x.m))
      encCliqueInstance encBool :=
    binary_lt.comp' ((unary_to_binary.comp' hVlen).prod hm)
  have hH := computableInPolyTime_redGraphOfGraph.comp' hG
  have hphi := computableInPolyTime_phiCliquePrenex.comp' hmin
  have hMCmk : ComputableInPolyTime
      (fun p : Graph × (List ℕ × PrenexMSO) => ModelCheckInstance.mk p.1 p.2.1 p.2.2)
      (encPair encGraph (encPair (encList encNat) encPrenexMSO)) encModelCheckInstance :=
    of_eq fun _ => rfl
  have hmk : ComputableInPolyTime
      (fun x : CliqueInstance =>
        let H := redGraphOfGraph x.graph
        (⟨H.1, H.2, phiCliquePrenex (min x.m x.graph.distinctVertices.length)⟩
          : ModelCheckInstance))
      encCliqueInstance encModelCheckInstance := by
    have hpair := ((fst encGraph (encList encNat)).comp hH).prod
      (((snd encGraph (encList encNat)).comp hH).prod hphi)
    simpa only [Function.comp_def] using hMCmk.comp hpair
  have hres := hm0.ite' (const trivialYesFOMC)
    (hm1.ite' (hemp.ite' (const trivialNoFOMC) (const trivialYesFOMC))
      (ite_decide hlt (const trivialNoFOMC) hmk))
  simpa only [] using hres

end Papers.arxiv_2109_10333
