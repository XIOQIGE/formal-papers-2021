module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.PlanarDecompBuild
public import Papers.arxiv_2111_06267.PlanarDecompEqs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Section 7 (Tree Decomposition Poly-Time): Polynomial-Time `buildTD`

This module proves polynomial-time computability of the balanced-separator subroutines and the
bounded-width tree decomposition constructor (`computableInPolyTime_buildTD`) over unary
`n, w, budget` and adjacency matrix `adj`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

section PolyTimeDecomp

private lemma length_encList_le_of_bound {α : Type} (encA : α ↪ List Bool) (l : List α) (B : ℕ)
    (hB : ∀ a ∈ l, (encA a).length ≤ B) :
    (encList encA l).length ≤ (2 * B + 1) * l.length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hB a List.mem_cons_self
    have ht := ih fun x hx ↦ hB x (List.mem_cons_of_mem _ hx)
    nlinarith

private lemma length_encList_bool_le (l : List Bool) :
    (encList encBool l).length ≤ 3 * l.length :=
  length_encList_le_of_bound encBool l 1 fun a _ ↦ by cases a <;> simp

private lemma length_encList_append' {α : Type} (encA : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList encA (l₁ ++ l₂)).length = (encList encA l₁).length + (encList encA l₂).length := by
  rw [length_encList, List.map_append, List.sum_append, length_encList, length_encList]

private lemma length_encList_take_le {α : Type} (encA : α ↪ List Bool) (l : List α) (k : ℕ) :
    (encList encA (l.take k)).length ≤ (encList encA l).length := by
  conv_rhs => rw [← List.take_append_drop k l]
  rw [length_encList_append']
  omega

private lemma length_encPair_val {α β : Type} (enc₁ : α ↪ List Bool) (enc₂ : β ↪ List Bool)
    (p : α × β) :
    (encPair enc₁ enc₂ p).length = 2 * (enc₁ p.1).length + 1 + (enc₂ p.2).length := by
  rw [length_encPair (enc₁ := enc₁) (enc₂ := enc₂)]

private lemma length_encOption_le {α : Type} (encA : α ↪ List Bool) (o : Option α) :
    (encOption encA o).length ≤ 1 + o.elim 0 fun a ↦ (encA a).length := by
  cases o with
  | none => simp
  | some a => simp

private lemma unary_eq_bool' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x ↦ decide (f x = g x)) encIn encBool :=
  (decide_eq' hf hg).of_enc_eq fun x ↦ by simp only [encBool_apply]

private lemma unary_decide_lt {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x ↦ decide (f x < g x)) encIn encBool :=
  unary_lt' hf hg

private lemma unary_decide_le {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x ↦ decide (f x ≤ g x)) encIn encBool :=
  unary_le' hf hg

private lemma list_all_not_eq_not_any (l : List ℕ) (f : ℕ → Bool) :
    l.all (fun i ↦ !(f i)) = !(l.any f) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

private lemma list_all_imp_eq_not_any (l : List ℕ) (f g : ℕ → Bool) :
    l.all (fun i ↦ !(f i) || g i) = !(l.any fun i ↦ f i && !(g i)) := by
  induction l with
  | nil => rfl
  | cons a t ih => cases f a <;> cases g a <;> simp [ih]

@[fun_prop]
theorem computableInPolyTime_maskOr :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool ↦ maskOr p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBool)) (encList encBool))
      (encList encBool) := by
  simp only [maskOr_def]
  let encIn := encPair (encPair encUnary (encList encBool)) (encList encBool)
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.1)
      encIn encUnary := by fun_prop
  refine mapWithInput (range.comp hn) ?_
  have hp1 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.1.1.2)
      (encPair encIn encUnary) (encList encBool) := by fun_prop
  have hp2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.1.2)
      (encPair encIn encUnary) (encList encBool) := by fun_prop
  have hi : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  exact (bool_or' (listGetDWithInput hp1 hi false)
    (listGetDWithInput hp2 hi false)).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_maskDiff :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool ↦ maskDiff p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBool)) (encList encBool))
      (encList encBool) := by
  simp only [maskDiff_def]
  let encIn := encPair (encPair encUnary (encList encBool)) (encList encBool)
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.1)
      encIn encUnary := by fun_prop
  refine mapWithInput (range.comp hn) ?_
  have hp1 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.1.1.2)
      (encPair encIn encUnary) (encList encBool) := by fun_prop
  have hp2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.1.2)
      (encPair encIn encUnary) (encList encBool) := by fun_prop
  have hi : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  exact (bool_and' (listGetDWithInput hp1 hi false)
    (bool_not.comp (listGetDWithInput hp2 hi false))).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_maskCount :
    ComputableInPolyTime
      (fun p : ℕ × List Bool ↦ maskCount p.1 p.2)
      (encPair encUnary (encList encBool)) encUnary := by
  simp only [maskCount_def]
  let encIn := encPair encUnary (encList encBool)
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1) encIn encUnary := by fun_prop
  refine (length_list encUnary).comp (filterWithInput (range.comp hn) ?_)
  have hm : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ ↦ q.1.2)
      (encPair encIn encUnary) (encList encBool) := by fun_prop
  have hi : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ ↦ q.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  exact listGetDWithInput hm hi false

@[fun_prop]
theorem computableInPolyTime_firstTrue :
    ComputableInPolyTime
      (fun p : ℕ × List Bool ↦ firstTrue p.1 p.2)
      (encPair encUnary (encList encBool)) encUnary := by
  simp only [firstTrue_def]
  let encIn := encPair encUnary (encList encBool)
  let stepF : (ℕ × List Bool) → ℕ → ℕ → ℕ := fun p acc i ↦
    if acc < p.1 then acc else if p.2.getD i false then i else acc
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1) encIn encUnary := by fun_prop
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ stepF q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary := by
    let encQ := encPair (encPair encIn encUnary) encUnary
    have hq1 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.1.1)
        encQ encUnary := by fun_prop
    have hm : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.1.2)
        encQ (encList encBool) := by fun_prop
    have hacc : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.2)
        encQ encUnary := by fun_prop
    have hi : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.2)
        encQ encUnary := by fun_prop
    exact ((unary_decide_lt hacc hq1).ite' hacc
      ((listGetDWithInput hm hi false).ite' hi hacc)).of_enc_eq fun x ↦ by
        dsimp only [stepF]
        simp only [decide_eq_true_eq]
  exact (foldlWith_spec (step := stepF) id' (range.comp hn) hn hstep
    (fun p _ acc ↦ acc ≤ p.1)
    (fun _ ↦ le_rfl)
    (fun p _ acc v hv hacc ↦ by
      dsimp only [stepF]
      have hv_lt : v < p.1 := List.mem_range.mp (hv.subset (by simp))
      split_ifs <;> omega)
    PolyBounded.self
    (fun p _ acc _ hacc ↦ by
      simp only [encUnary_apply, List.length_replicate]
      have hlen : p.1 ≤ (encIn p).length := by enc_len [encIn]
      omega)).1

@[fun_prop]
theorem computableInPolyTime_maskSetBit :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ ↦ maskSetBit p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBool)) encUnary)
      (encList encBool) := by
  simp only [maskSetBit_def]
  let encIn := encPair (encPair encUnary (encList encBool)) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ ↦ p.1.1)
      encIn encUnary := by fun_prop
  refine mapWithInput (range.comp hn) ?_
  have hm : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.1.2)
      (encPair encIn encUnary) (encList encBool) := by fun_prop
  have hidx : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  have hi : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  exact (bool_or' (listGetDWithInput hm hi false) (unary_eq_bool' hi hidx)).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_maskClearBit :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ ↦ maskClearBit p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encBool)) encUnary)
      (encList encBool) := by
  simp only [maskClearBit_def]
  let encIn := encPair (encPair encUnary (encList encBool)) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ ↦ p.1.1)
      encIn encUnary := by fun_prop
  refine mapWithInput (range.comp hn) ?_
  have hm : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.1.2)
      (encPair encIn encUnary) (encList encBool) := by fun_prop
  have hidx : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.1.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  have hi : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ ↦ q.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  exact (bool_and' (listGetDWithInput hm hi false)
    (bool_not.comp (unary_eq_bool' hi hidx))).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_touchesMask :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × List Bool ↦
        touchesMask p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool))
        (encList encBool))
      encBool := by
  simp only [touchesMask_def]
  let encIn :=
    encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool))
      (encList encBool)
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × List Bool ↦ p.1.1.1)
      encIn encUnary := by fun_prop
  refine anyWithInput (range.comp hn) ?_
  let encU := encPair encIn encUnary
  have hnu : ComputableInPolyTime
      (fun qu : (((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ ↦ qu.1.1.1.1)
      encU encUnary := by fun_prop
  have hcu : ComputableInPolyTime
      (fun qu : (((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ ↦ qu.1.1.2)
      encU (encList encBool) := by fun_prop
  have hu : ComputableInPolyTime
      (fun qu : (((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ ↦ qu.2)
      encU encUnary := by fun_prop
  have hinner : ComputableInPolyTime
      (fun qu : (((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ ↦
        (List.range qu.1.1.1.1).any fun v ↦
          qu.1.2.getD v false && adjAt qu.1.1.1.2 qu.2 v)
      encU encBool := by
    refine anyWithInput (range.comp hnu) ?_
    let encV := encPair encU encUnary
    have hadj : ComputableInPolyTime
        (fun qv : ((((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ) × ℕ ↦
          qv.1.1.1.1.2) encV (encList (encList encBool)) := by fun_prop
    have ha : ComputableInPolyTime
        (fun qv : ((((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ) × ℕ ↦
          qv.1.1.2) encV (encList encBool) := by fun_prop
    have hu' : ComputableInPolyTime
        (fun qv : ((((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ) × ℕ ↦
          qv.1.2) encV encUnary := by fun_prop
    have hv' : ComputableInPolyTime
        (fun qv : ((((ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ) × ℕ ↦
          qv.2) encV encUnary := by fun_prop
    exact (bool_and' (listGetDWithInput ha hv' false)
      (computableInPolyTime_adjAt.comp ((hadj.prod hu').prod hv'))).of_enc_eq fun _ ↦ rfl
  exact (bool_and' (listGetDWithInput hcu hu false) hinner).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_tripleExtendStep :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × List (List Bool × List Bool)) × ℕ ↦
        tripleExtendStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) (encList encBool))
        (encList (encPair (encList encBool) (encList encBool)))) encUnary)
      (encList (encPair (encList encBool) (encList encBool))) := by
  simp only [tripleExtendStep_def]
  let encPairB := encPair (encList encBool) (encList encBool)
  let encIn := encPair (encPair encUnary encUnary) (encList encBool)
  let encQ := encPair (encPair encIn (encList encPairB)) encUnary
  have hsMask : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × List (List Bool × List Bool)) × ℕ ↦ q.1.1.2)
      encQ (encList encBool) := by fun_prop
  have hi : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × List (List Bool × List Bool)) × ℕ ↦ q.2)
      encQ encUnary := by fun_prop
  have hacc : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × List (List Bool × List Bool)) × ℕ ↦ q.1.2)
      encQ (encList encPairB) := by fun_prop
  have hbudget : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × List (List Bool × List Bool)) × ℕ ↦ q.1.1.1.2)
      encQ encUnary := by fun_prop
  have hflat : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × List (List Bool × List Bool)) × ℕ ↦
        q.1.2.flatMap fun p ↦
          [(maskSetBit q.1.1.1.1 p.1 q.2, p.2), (p.1, maskSetBit q.1.1.1.1 p.2 q.2), p])
      encQ (encList encPairB) := by
    refine flatMapWithInput hacc ?_
    let encQP := encPair encQ encPairB
    have hq : ComputableInPolyTime
        (fun qp : ((((ℕ × ℕ) × List Bool) × List (List Bool × List Bool)) × ℕ) ×
          (List Bool × List Bool) ↦ qp.1) encQP encQ := by fun_prop
    have hp : ComputableInPolyTime
        (fun qp : ((((ℕ × ℕ) × List Bool) × List (List Bool × List Bool)) × ℕ) ×
          (List Bool × List Bool) ↦ qp.2) encQP encPairB := by fun_prop
    have hn : ComputableInPolyTime
        (fun qp : ((((ℕ × ℕ) × List Bool) × List (List Bool × List Bool)) × ℕ) ×
          (List Bool × List Bool) ↦ qp.1.1.1.1.1) encQP encUnary := by fun_prop
    have hp1 : ComputableInPolyTime
        (fun qp : ((((ℕ × ℕ) × List Bool) × List (List Bool × List Bool)) × ℕ) ×
          (List Bool × List Bool) ↦ qp.2.1) encQP (encList encBool) := by fun_prop
    have hp2 : ComputableInPolyTime
        (fun qp : ((((ℕ × ℕ) × List Bool) × List (List Bool × List Bool)) × ℕ) ×
          (List Bool × List Bool) ↦ qp.2.2) encQP (encList encBool) := by fun_prop
    have hidx := hi.comp hq
    have hs1 := computableInPolyTime_maskSetBit.comp ((hn.prod hp1).prod hidx)
    have hs2 := computableInPolyTime_maskSetBit.comp ((hn.prod hp2).prod hidx)
    exact ((cons encPairB).comp ((hs1.prod hp2).prod
      ((cons encPairB).comp ((hp1.prod hs2).prod
      ((cons encPairB).comp (hp.prod (const (encOut := encList encPairB) []))))))).of_enc_eq
      fun _ ↦ rfl
  exact ((listGetDWithInput hsMask hi false).ite'
    (listTakeWithInput hflat hbudget) hacc).of_enc_eq fun _ ↦ rfl

private lemma allTriples_eq (n budget : ℕ) (sMask : List Bool) :
    allTriples n budget sMask =
      (List.range n).foldl (tripleExtendStep n budget sMask)
        [(List.replicate n false, List.replicate n false)] :=
  rfl

theorem computableInPolyTime_allTriples :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦ allTriples p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encBool))
      (encList (encPair (encList encBool) (encList encBool))) := by
  let encPairB := encPair (encList encBool) (encList encBool)
  let encIn := encPair (encPair encUnary encUnary) (encList encBool)
  have hpar : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool ↦ p) encIn encIn := id'
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool ↦ p.1.1) encIn encUnary := by
    fun_prop
  have hlist : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool ↦ List.range p.1.1)
      encIn (encList encUnary) :=
    (range.comp hn).of_enc_eq fun _ ↦ rfl
  have hz : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool ↦ List.replicate p.1.1 false)
      encIn (encList encBool) := replicate hn (const (encOut := encBool) false)
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦
        [(List.replicate p.1.1 false, List.replicate p.1.1 false)])
      encIn (encList encPairB) :=
    ((cons encPairB).comp ((hz.prod hz).prod (const (encOut := encList encPairB) []))).of_enc_eq
      fun _ ↦ rfl
  have hS : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ (encIn p).length) := PolyBounded.self
  have hbound : PolyBounded (fun p ↦ (encIn p).length)
      (fun p ↦ (18 * (encIn p).length + 3) * ((encIn p).length + 1)) :=
    ((PolyBounded.const 18).mul hS |>.add (PolyBounded.const 3)).mul
      (hS.add (PolyBounded.const 1))
  have hfold := (foldlWith_spec (step := fun p ↦ tripleExtendStep p.1.1 p.1.2 p.2)
    hpar hlist hinit computableInPolyTime_tripleExtendStep
    (fun p _ acc ↦ acc.length ≤ max p.1.2 1 ∧ ∀ q ∈ acc, q.1.length = p.1.1 ∧ q.2.length = p.1.1)
    (fun _ ↦ ⟨by simp, fun q hq ↦ by
      rw [List.mem_singleton] at hq; subst hq; exact ⟨List.length_replicate,
        List.length_replicate⟩⟩)
    (fun p _ acc i _ hinv ↦ by
      rw [tripleExtendStep_def]
      split_ifs
      · refine ⟨(List.length_take_le _ _).trans (by omega), fun q hq ↦ ?_⟩
        have hmem := List.mem_of_mem_take hq
        rw [List.mem_flatMap] at hmem
        obtain ⟨a, ha, hqa⟩ := hmem
        have ha_len := hinv.2 a ha
        simp only [List.mem_cons] at hqa
        rcases hqa with rfl | rfl | rfl | hqa
        · exact ⟨maskSetBit_length _ _ _, ha_len.2⟩
        · exact ⟨ha_len.1, maskSetBit_length _ _ _⟩
        · exact ha_len
        · simp only [List.not_mem_nil] at hqa
      · exact hinv)
    hbound
    (fun p _ acc _ hinv ↦ by
      have hlen_each : ∀ q ∈ acc, (encPairB q).length ≤ 9 * p.1.1 + 1 := fun q hq ↦ by
        have hq_len := hinv.2 q hq
        have h1 := (length_encList_bool_le q.1).trans (by rw [hq_len.1])
        have h2 := (length_encList_bool_le q.2).trans (by rw [hq_len.2])
        rw [length_encPair_val]
        omega
      have hlist' := length_encList_le_of_bound encPairB acc (9 * p.1.1 + 1) hlen_each
      have hn_le : p.1.1 ≤ (encIn p).length := by enc_len [encIn]
      have hb_le : p.1.2 ≤ (encIn p).length := by enc_len [encIn]
      have hacc_le : acc.length ≤ (encIn p).length + 1 := hinv.1.trans (by omega)
      have hmul := Nat.mul_le_mul (show 2 * (9 * p.1.1 + 1) + 1 ≤
        18 * (encIn p).length + 3 by omega)
        hacc_le
      exact hlist'.trans hmul)).1
  simpa only [allTriples_eq] using hfold

private theorem computableInPolyTime_findBalancedSepStep :
    ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦
        findBalancedSepStep q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2
          q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary)
        (encList (encList encBool))) (encList encBool)) (encList encBool))
        (encOption (encPair (encPair (encList encBool) (encList encBool))
          (encPair (encList encBool) (encList encBool)))))
        (encPair (encList encBool) (encList encBool)))
      (encOption (encPair (encPair (encList encBool) (encList encBool))
        (encPair (encList encBool) (encList encBool)))) := by
  let encPairB := encPair (encList encBool) (encList encBool)
  let encRes := encOption (encPair encPairB encPairB)
  let encIn :=
    encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encBool)))
      (encList encBool)) (encList encBool)
  let encQ := encPair (encPair encIn encRes) encPairB
  have hacc : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦ q.1.2)
      encQ encRes := by fun_prop
  have hn : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦ q.1.1.1.1.1.1)
      encQ encUnary := by fun_prop
  have hw : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦ q.1.1.1.1.1.2)
      encQ encUnary := by fun_prop
  have hadj : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦ q.1.1.1.1.2)
      encQ (encList (encList encBool)) := by fun_prop
  have hwMask : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦ q.1.1.1.2)
      encQ (encList encBool) := by fun_prop
  have hsMask : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦ q.1.1.2)
      encQ (encList encBool) := by fun_prop
  have hs1 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦ q.2.1)
      encQ (encList encBool) := by fun_prop
  have hs2 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦ q.2.2)
      encQ (encList encBool) := by fun_prop
  have hp2 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦ q.2)
      encQ encPairB := by fun_prop
  have hsrem := computableInPolyTime_maskDiff.comp
    ((hn.prod hsMask).prod (computableInPolyTime_maskOr.comp ((hn.prod hs1).prod hs2)))
  have hc1 := computableInPolyTime_maskCount.comp (hn.prod hs1)
  have hc2 := computableInPolyTime_maskCount.comp (hn.prod hs2)
  have hcr := computableInPolyTime_maskCount.comp (hn.prod hsrem)
  have hdisj_any : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦
        (List.range q.1.1.1.1.1.1).any fun i ↦ q.2.1.getD i false && q.2.2.getD i false)
      encQ encBool := by
    refine anyWithInput (range.comp hn) ?_
    have hs1' : ComputableInPolyTime
        (fun qi : ((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
            Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
            (List Bool × List Bool)) × ℕ ↦ qi.1.2.1)
        (encPair encQ encUnary) (encList encBool) := by fun_prop
    have hs2' : ComputableInPolyTime
        (fun qi : ((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
            Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
            (List Bool × List Bool)) × ℕ ↦ qi.1.2.2)
        (encPair encQ encUnary) (encList encBool) := by fun_prop
    have hi : ComputableInPolyTime
        (fun qi : ((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
            Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
            (List Bool × List Bool)) × ℕ ↦ qi.2)
        (encPair encQ encUnary) encUnary := by fun_prop
    exact (bool_and' (listGetDWithInput hs1' hi false)
      (listGetDWithInput hs2' hi false)).of_enc_eq fun _ ↦ rfl
  have hdisj : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦
        (List.range q.1.1.1.1.1.1).all fun i ↦ !(q.2.1.getD i false && q.2.2.getD i false))
      encQ encBool := (bool_not.comp hdisj_any).of_enc_eq fun _ ↦
    congrArg encBool (list_all_not_eq_not_any _ _)
  have hsub_any : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦
        (List.range q.1.1.1.1.1.1).any fun i ↦
          (q.2.1.getD i false || q.2.2.getD i false) && !q.1.1.2.getD i false)
      encQ encBool := by
    refine anyWithInput (range.comp hn) ?_
    have hs1' : ComputableInPolyTime
        (fun qi : ((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
            Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
            (List Bool × List Bool)) × ℕ ↦ qi.1.2.1)
        (encPair encQ encUnary) (encList encBool) := by fun_prop
    have hs2' : ComputableInPolyTime
        (fun qi : ((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
            Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
            (List Bool × List Bool)) × ℕ ↦ qi.1.2.2)
        (encPair encQ encUnary) (encList encBool) := by fun_prop
    have hsm' : ComputableInPolyTime
        (fun qi : ((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
            Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
            (List Bool × List Bool)) × ℕ ↦ qi.1.1.1.2)
        (encPair encQ encUnary) (encList encBool) := by fun_prop
    have hi : ComputableInPolyTime
        (fun qi : ((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
            Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
            (List Bool × List Bool)) × ℕ ↦ qi.2)
        (encPair encQ encUnary) encUnary := by fun_prop
    exact (bool_and' (bool_or' (listGetDWithInput hs1' hi false) (listGetDWithInput hs2' hi false))
      (bool_not.comp (listGetDWithInput hsm' hi false))).of_enc_eq fun _ ↦ rfl
  have hsub : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦
        (List.range q.1.1.1.1.1.1).all fun i ↦
          !(q.2.1.getD i false || q.2.2.getD i false) || q.1.1.2.getD i false)
      encQ encBool := (bool_not.comp hsub_any).of_enc_eq fun _ ↦
    congrArg encBool (list_all_imp_eq_not_any _ _ _)
  have hw2 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦ 2 * q.1.1.1.1.1.2 + 2)
      encQ encUnary :=
    unary_add' (unary_mul.comp ((const 2).prod hw)) (const 2)
  have hw1 := unary_add' hw (const 1)
  have hcond := bool_and'
    (bool_and'
      (bool_and'
        (bool_and'
          (bool_and'
            (bool_and' hdisj hsub)
            (unary_decide_lt (const 0) hc1))
          (unary_decide_le hc1 hw2))
        (unary_decide_lt (const 0) hc2))
      (unary_decide_le hc2 hw2))
    (unary_decide_le hcr hw1)
  have hwSep := computableInPolyTime_maskDiff.comp
    ((hn.prod (computableInPolyTime_maskOr.comp ((hn.prod hwMask).prod hsMask))).prod hsrem)
  have hmv := computableInPolyTime_minVertexSep.comp
    ((((((hn.prod hadj).prod hwSep).prod hsMask).prod hs1).prod hs2).prod
      (unary_sub' hw1 hcr))
  have hmv1 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦
        (minVertexSep q.1.1.1.1.1.1 q.1.1.1.1.2
          (maskDiff q.1.1.1.1.1.1 (maskOr q.1.1.1.1.1.1 q.1.1.1.2 q.1.1.2)
            (maskDiff q.1.1.1.1.1.1 q.1.1.2 (maskOr q.1.1.1.1.1.1 q.2.1 q.2.2)))
          q.1.1.2 q.2.1 q.2.2 (q.1.1.1.1.1.2 + 1 - maskCount q.1.1.1.1.1.1
            (maskDiff q.1.1.1.1.1.1 q.1.1.2 (maskOr q.1.1.1.1.1.1 q.2.1 q.2.2)))).1)
      encQ encBool := (fst _ _).comp hmv
  have hmv2 : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦
        (minVertexSep q.1.1.1.1.1.1 q.1.1.1.1.2
          (maskDiff q.1.1.1.1.1.1 (maskOr q.1.1.1.1.1.1 q.1.1.1.2 q.1.1.2)
            (maskDiff q.1.1.1.1.1.1 q.1.1.2 (maskOr q.1.1.1.1.1.1 q.2.1 q.2.2)))
          q.1.1.2 q.2.1 q.2.2 (q.1.1.1.1.1.2 + 1 - maskCount q.1.1.1.1.1.1
            (maskDiff q.1.1.1.1.1.1 q.1.1.2 (maskOr q.1.1.1.1.1.1 q.2.1 q.2.2)))).2)
      encQ (encList encBool) := (snd _ _).comp hmv
  have hsome_res := (optionSome (encPair encPairB encPairB)).comp (hp2.prod (hsrem.prod hmv2))
  have hnone_body := (hcond.ite' (hmv1.ite' hsome_res (const none)) (const none))
  have hbranch : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦
        (q.1.2).elim
          (findBalancedSepStep q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 none q.2)
          fun _ ↦ q.1.2)
      encQ encRes :=
    optionElimWithInput hacc hnone_body (fst _ _ |>.comp (fst _ _)).snd'
  exact hbranch.of_enc_eq fun x ↦ by
    cases x.1.2 <;> rfl

private lemma findBalancedSepStep_some (n w : ℕ) (adj : List (List Bool))
    (wMask sMask : List Bool) (r : (List Bool × List Bool) × (List Bool × List Bool))
    (p : List Bool × List Bool) :
    findBalancedSepStep n w adj wMask sMask (some r) p = some r :=
  rfl

private lemma findBalancedSep_eq (n w : ℕ) (adj : List (List Bool)) (wMask sMask : List Bool)
    (budget : ℕ) :
    findBalancedSep n w adj wMask sMask budget =
      (allTriples n budget sMask).foldl (findBalancedSepStep n w adj wMask sMask) none :=
  rfl

private theorem computableInPolyTime_findBalancedSep_triples :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) × ℕ ↦
        allTriples p.1.1.1.1.1 p.2 p.1.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encBool)))
        (encList encBool)) (encList encBool)) encUnary)
      (encList (encPair (encList encBool) (encList encBool))) := by
  let encPairB := encPair (encList encBool) (encList encBool)
  let encSub :=
    encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encBool)))
      (encList encBool)) (encList encBool)
  let encIn := encPair encSub encUnary
  have hn : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) × ℕ ↦
        p.1.1.1.1.1) encIn encUnary := by fun_prop
  have hb : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) × ℕ ↦ p.2)
      encIn encUnary := by fun_prop
  have hs : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) × ℕ ↦ p.1.2)
      encIn (encList encBool) := by fun_prop
  exact (computableInPolyTime_allTriples.comp ((hn.prod hb).prod hs)).of_enc_eq fun _ ↦ rfl

private lemma findBalancedSep_step_inv (n w : ℕ) (adj : List (List Bool))
    (wMask sMask : List Bool) (triples : List (List Bool × List Bool))
    (acc : Option ((List Bool × List Bool) × (List Bool × List Bool)))
    (a : List Bool × List Bool)
    (ha : a ∈ triples)
    (hinv : acc = none ∨ ∃ q ∈ triples, ∃ r, acc = some r ∧
      findBalancedSepStep n w adj wMask sMask none q = some r) :
    findBalancedSepStep n w adj wMask sMask acc a = none ∨
      ∃ q ∈ triples, ∃ r, findBalancedSepStep n w adj wMask sMask acc a = some r ∧
        findBalancedSepStep n w adj wMask sMask none q = some r := by
  rcases hinv with rfl | ⟨q, hq, r, rfl, hqeq⟩
  · rcases Option.eq_none_or_eq_some
        (findBalancedSepStep n w adj wMask sMask none a) with hres | ⟨r, hres⟩
    · rw [hres]; exact Or.inl rfl
    · rw [hres]; exact Or.inr ⟨a, ha, r, rfl, hres⟩
  · rw [findBalancedSepStep_some]
    exact Or.inr ⟨q, hq, r, rfl, hqeq⟩

private def fbStepFn
    (s : (((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool)
    (acc : Option ((List Bool × List Bool) × (List Bool × List Bool)))
    (a : List Bool × List Bool) :
    Option ((List Bool × List Bool) × (List Bool × List Bool)) :=
  findBalancedSepStep s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2 s.2 acc a

private theorem computableInPolyTime_fbStepFn :
    ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) ×
          Option ((List Bool × List Bool) × (List Bool × List Bool))) ×
          (List Bool × List Bool) ↦
        fbStepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary)
        (encList (encList encBool))) (encList encBool)) (encList encBool))
        (encOption (encPair (encPair (encList encBool) (encList encBool))
          (encPair (encList encBool) (encList encBool)))))
        (encPair (encList encBool) (encList encBool)))
      (encOption (encPair (encPair (encList encBool) (encList encBool))
        (encPair (encList encBool) (encList encBool)))) :=
  computableInPolyTime_findBalancedSepStep

private lemma findBalancedSep_eq_fbStepFn (n w : ℕ) (adj : List (List Bool))
    (wMask sMask : List Bool) (budget : ℕ) :
    findBalancedSep n w adj wMask sMask budget =
      (allTriples n budget sMask).foldl
        (fbStepFn ((((n, w), adj), wMask), sMask)) none :=
  rfl

theorem computableInPolyTime_findBalancedSep :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) × ℕ ↦
        findBalancedSep p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encBool)))
        (encList encBool)) (encList encBool)) encUnary)
      (encOption (encPair (encPair (encList encBool) (encList encBool))
        (encPair (encList encBool) (encList encBool)))) := by
  let encPairB := encPair (encList encBool) (encList encBool)
  let encRes := encOption (encPair encPairB encPairB)
  let encSub :=
    encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encBool)))
      (encList encBool)) (encList encBool)
  let encIn := encPair encSub encUnary
  have hlist := computableInPolyTime_findBalancedSep_triples
  have hpar := fst encSub encUnary
  have hinit : ComputableInPolyTime
      (fun _ : ((((ℕ × ℕ) × List (List Bool)) × List Bool) × List Bool) × ℕ ↦
        (none : Option ((List Bool × List Bool) × (List Bool × List Bool))))
      encIn encRes := const (encOut := encRes) none
  have hstep := computableInPolyTime_fbStepFn
  obtain ⟨cP, dP, hP_bd⟩ := hstep.polyBounded_length.exists_le
  obtain ⟨cL, dL, hL_bd⟩ := hlist.polyBounded_length.exists_le
  have hS : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ (encIn p).length) := PolyBounded.self
  have hbound := (PolyBounded.const cP).mul
    ((((PolyBounded.const 4).mul hS |>.add (PolyBounded.const 4)).add
      ((PolyBounded.const cL).mul ((hS.add (PolyBounded.const 1)).pow dL))).pow dP)
  have hsub_len_fn : ∀ p, (encSub p.1).length ≤ (encIn p).length := fun p ↦ by enc_len [encIn]
  have hnone_len : (encRes none).length = 0 := rfl
  have hfold := (foldlWith_spec
    (par := Prod.fst)
    (step := fbStepFn)
    hpar hlist hinit hstep
    (fun p _ acc ↦ acc = none ∨
      ∃ q ∈ allTriples p.1.1.1.1.1 p.2 p.1.2, ∃ r, acc = some r ∧
        fbStepFn p.1 none q = some r)
    (fun _ ↦ Or.inl rfl)
    (fun p _ acc a ha hinv ↦ findBalancedSep_step_inv p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2
      p.1.1.2 p.1.2 (allTriples p.1.1.1.1.1 p.2 p.1.2) acc a
      (by obtain ⟨t, ht⟩ := ha; rw [← ht]; simp) hinv)
    hbound
    (fun p _ acc _ hinv ↦ by
      rcases hinv with rfl | ⟨q, hq, r, rfl, hqeq⟩
      · rw [hnone_len]; exact Nat.zero_le _
      · rw [← hqeq]
        have hq_len := (SizedListEncoding.length_elem_le (encA := encPairB)
          (encL := encList encPairB) _ q hq).trans (hL_bd p)
        have hsub_len := hsub_len_fn p
        have hp_le := hP_bd ((p.1, none), q)
        rw [length_encPair_val, length_encPair_val, hnone_len] at hp_le
        dsimp only [encIn, encSub, encPairB] at hsub_len hq_len hp_le ⊢
        have hbase_le : 2 * (2 * (encSub p.1).length + 1 + 0) + 1 + (encPairB q).length + 1 ≤
            4 * (encIn p).length + 4 + cL * ((encIn p).length + 1) ^ dL := by
          dsimp only [encIn, encSub, encPairB]
          omega
        exact hp_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase_le dP)))).1
  simpa only [findBalancedSep_eq_fbStepFn] using hfold

/-! ### Part 2: `tdExpandTask`, `tdExpandRound`, and `buildTD` -/

private lemma splitComps_mem_length (n : ℕ) (adj : List (List Bool)) (mask : List Bool) :
    ∀ c ∈ splitComps n adj mask, c.length = n := by
  let f : List Bool × List (List Bool) → ℕ → List Bool × List (List Bool) := fun acc v ↦
    if mask.getD v false && !acc.1.getD v false then
      let c := compReachMask n adj mask v
      let seen' := (List.range n).map fun i ↦ acc.1.getD i false || c.getD i false
      (seen', c :: acc.2)
    else acc
  have hfold : ∀ (l : List ℕ) (acc : List Bool × List (List Bool)),
      (∀ c ∈ acc.2, c.length = n) → ∀ c ∈ (l.foldl f acc).2, c.length = n := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a t ih =>
      intro acc h
      rw [List.foldl_cons]
      refine ih _ fun c hc ↦ ?_
      dsimp only [f] at hc
      split_ifs at hc
      · rcases List.mem_cons.mp hc with rfl | hmem
        · exact compReachMask_length _ _ _ _
        · exact h c hmem
      · exact h c hc
  intro c hc
  exact hfold (List.range n) (List.replicate n false, []) (fun _ h ↦ by simp at h) c
    (List.mem_reverse.mp hc)

private abbrev tdEncNode := encPair (encList encBool) encUnary
private abbrev tdEncTask := encPair (encPair (encList encBool) (encList encBool)) encUnary
private abbrev tdEncState := encPair (encList tdEncNode) (encList tdEncTask)
private abbrev tdEncPar :=
  encPair (encPair (encPair encUnary encUnary) (encList (encList encBool))) encUnary
private abbrev tdEncQ := encPair (encPair tdEncPar tdEncState) tdEncTask

private lemma computableInPolyTime_tdQ_n :
    ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.1.1.1.1.1) tdEncQ encUnary := by
  fun_prop

private lemma computableInPolyTime_tdQ_w :
    ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.1.1.1.1.2) tdEncQ encUnary := by
  fun_prop

private theorem computableInPolyTime_tdExpandTask_branch1 :
    ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
          (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
          ((List Bool × List Bool) × ℕ) ↦
        let n := q.1.1.1.1.1; let w := q.1.1.1.1.2; let adj := q.1.1.1.2
        let nodes := q.1.2.1; let next := q.1.2.2; let wMask := q.2.1.1
        let sMask := q.2.1.2; let par := q.2.2; let myIdx := nodes.length
        let un := maskOr n wMask sMask
        if maskCount n un ≤ 4 * w + 4 then (nodes ++ [(un, par)], next)
        else
          let v₀ := firstTrue n wMask
          let bag := maskSetBit n sMask v₀
          let w' := maskClearBit n wMask v₀
          let comps := splitComps n adj w'
          let kids := comps.map fun c ↦ ((c, bag), myIdx)
          (nodes ++ [(bag, par)], (next ++ kids).take n))
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encBool)))
        encUnary) (encPair (encList (encPair (encList encBool) encUnary))
        (encList (encPair (encPair (encList encBool) (encList encBool)) encUnary))))
        (encPair (encPair (encList encBool) (encList encBool)) encUnary))
      (encPair (encList (encPair (encList encBool) encUnary))
        (encList (encPair (encPair (encList encBool) (encList encBool)) encUnary))) := by
  let encNode := tdEncNode
  let encTask := tdEncTask
  let encState := tdEncState
  let encPar := tdEncPar
  let encQ := tdEncQ
  have hn := computableInPolyTime_tdQ_n
  have hw := computableInPolyTime_tdQ_w
  have hadj : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.1.1.1.2) encQ (encList (encList encBool)) := by fun_prop
  have hnodes : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.1.2.1) encQ (encList encNode) := by fun_prop
  have hnext : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.1.2.2) encQ (encList encTask) := by fun_prop
  have hwMask : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.2.1.1) encQ (encList encBool) := by fun_prop
  have hsMask : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.2.1.2) encQ (encList encBool) := by fun_prop
  have hpar : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.2.2) encQ encUnary := by fun_prop
  have hun := computableInPolyTime_maskOr.comp ((hn.prod hwMask).prod hsMask)
  have hcond := unary_decide_le (computableInPolyTime_maskCount.comp (hn.prod hun))
    (unary_add' (unary_mul.comp ((const 4).prod hw)) (const 4))
  have hleaf := ((listAppend encNode).comp
    (hnodes.prod ((cons encNode).comp ((hun.prod hpar).prod (const []))))).prod hnext
  have hv0 := computableInPolyTime_firstTrue.comp (hn.prod hwMask)
  have hbag := computableInPolyTime_maskSetBit.comp ((hn.prod hsMask).prod hv0)
  have hw' := computableInPolyTime_maskClearBit.comp ((hn.prod hwMask).prod hv0)
  have hcomps := computableInPolyTime_splitComps.comp ((hn.prod hadj).prod hw')
  have hmyIdx := (length_list encNode).comp hnodes
  have hkids : ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
          (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
          ((List Bool × List Bool) × ℕ) ↦
        (splitComps q.1.1.1.1.1 q.1.1.1.2
          (maskClearBit q.1.1.1.1.1 q.2.1.1 (firstTrue q.1.1.1.1.1 q.2.1.1))).map fun c ↦
          ((c, maskSetBit q.1.1.1.1.1 q.2.1.2 (firstTrue q.1.1.1.1.1 q.2.1.1)),
            q.1.2.1.length))
      encQ (encList encTask) :=
    mapWithInput
      (f := fun q c ↦
        ((c, maskSetBit q.1.1.1.1.1 q.2.1.2 (firstTrue q.1.1.1.1.1 q.2.1.1)), q.1.2.1.length))
      hcomps
      (((snd encQ (encList encBool)).prod (hbag.comp (fst encQ (encList encBool)))).prod
        (hmyIdx.comp (fst encQ (encList encBool))) |>.of_enc_eq fun _ ↦ rfl)
  have hnodes2 := (listAppend encNode).comp
    (hnodes.prod ((cons encNode).comp ((hbag.prod hpar).prod (const []))))
  have hnext2 := listTakeWithInput ((listAppend encTask).comp (hnext.prod hkids)) hn
  exact (hcond.ite' hleaf (hnodes2.prod hnext2)).of_enc_eq fun x ↦ by
    dsimp only
    simp only [decide_eq_true_eq, Function.comp_apply]
    split_ifs <;> rfl

private theorem computableInPolyTime_tdExpandTask_branch2 :
    ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
          (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
          ((List Bool × List Bool) × ℕ) ↦
        let n := q.1.1.1.1.1; let w := q.1.1.1.1.2; let adj := q.1.1.1.2; let budget := q.1.1.2
        let nodes := q.1.2.1; let next := q.1.2.2; let wMask := q.2.1.1
        let sMask := q.2.1.2; let par := q.2.2; let myIdx := nodes.length
        match findBalancedSep n w adj wMask sMask budget with
        | none => (nodes ++ [(sMask, par)], next)
        | some ((s1, s2), (srem, yMask)) =>
          let bag := maskOr n sMask yMask
          let w' := maskDiff n wMask yMask
          let comps := splitComps n adj w'
          let kids := comps.map fun c ↦
            let sChild := if touchesMask n adj c s1 then
              maskOr n (maskOr n s1 srem) yMask
            else
              maskOr n (maskOr n s2 srem) yMask
            ((c, sChild), myIdx)
          (nodes ++ [(bag, par)], (next ++ kids).take n))
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encBool)))
        encUnary) (encPair (encList (encPair (encList encBool) encUnary))
        (encList (encPair (encPair (encList encBool) (encList encBool)) encUnary))))
        (encPair (encPair (encList encBool) (encList encBool)) encUnary))
      (encPair (encList (encPair (encList encBool) encUnary))
        (encList (encPair (encPair (encList encBool) (encList encBool)) encUnary))) := by
  let encNode := tdEncNode
  let encTask := tdEncTask
  let encState := tdEncState
  let encPar := tdEncPar
  let encQ := tdEncQ
  let encPairB := encPair (encList encBool) (encList encBool)
  let encSep := encPair encPairB encPairB
  have hn := computableInPolyTime_tdQ_n
  have hw := computableInPolyTime_tdQ_w
  have hadj : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.1.1.1.2) encQ (encList (encList encBool)) := by fun_prop
  have hbudget : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.1.1.2) encQ encUnary := by fun_prop
  have hnodes : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.1.2.1) encQ (encList encNode) := by fun_prop
  have hnext : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.1.2.2) encQ (encList encTask) := by fun_prop
  have hwMask : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.2.1.1) encQ (encList encBool) := by fun_prop
  have hsMask : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.2.1.2) encQ (encList encBool) := by fun_prop
  have hpar : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.2.2) encQ encUnary := by fun_prop
  have hsep := computableInPolyTime_findBalancedSep.comp
    (((((hn.prod hw).prod hadj).prod hwMask).prod hsMask).prod hbudget)
  have hnone := ((listAppend encNode).comp
    (hnodes.prod ((cons encNode).comp ((hsMask.prod hpar).prod (const []))))).prod hnext
  have hsome : ComputableInPolyTime
      (fun qr : (((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
          (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
          ((List Bool × List Bool) × ℕ)) ×
          ((List Bool × List Bool) × (List Bool × List Bool)) ↦
        let q := qr.1; let sep := qr.2
        let n := q.1.1.1.1.1; let adj := q.1.1.1.2
        let nodes := q.1.2.1; let next := q.1.2.2; let wMask := q.2.1.1
        let sMask := q.2.1.2; let par := q.2.2; let myIdx := nodes.length
        let s1 := sep.1.1; let s2 := sep.1.2; let srem := sep.2.1; let yMask := sep.2.2
        let bag := maskOr n sMask yMask
        let w' := maskDiff n wMask yMask
        let comps := splitComps n adj w'
        let kids := comps.map fun c ↦
          let sChild := if touchesMask n adj c s1 then
            maskOr n (maskOr n s1 srem) yMask
          else
            maskOr n (maskOr n s2 srem) yMask
          ((c, sChild), myIdx)
        (nodes ++ [(bag, par)], (next ++ kids).take n))
      (encPair encQ encSep) encState := by
    let encQR := encPair encQ encSep
    have hq := fst encQ encSep
    have hn' := hn.comp hq
    have hadj' := hadj.comp hq
    have hnodes' := hnodes.comp hq
    have hnext' := hnext.comp hq
    have hwMask' := hwMask.comp hq
    have hsMask' := hsMask.comp hq
    have hpar' := hpar.comp hq
    have hs1 : ComputableInPolyTime (fun qr : (((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
        (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
        ((List Bool × List Bool) × ℕ)) ×
        ((List Bool × List Bool) × (List Bool × List Bool)) ↦ qr.2.1.1)
        encQR (encList encBool) := by fun_prop
    have hs2 : ComputableInPolyTime (fun qr : (((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
        (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
        ((List Bool × List Bool) × ℕ)) ×
        ((List Bool × List Bool) × (List Bool × List Bool)) ↦ qr.2.1.2)
        encQR (encList encBool) := by fun_prop
    have hsrem : ComputableInPolyTime (fun qr : (((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
        (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
        ((List Bool × List Bool) × ℕ)) ×
        ((List Bool × List Bool) × (List Bool × List Bool)) ↦ qr.2.2.1)
        encQR (encList encBool) := by fun_prop
    have hyMask : ComputableInPolyTime (fun qr : (((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
        (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
        ((List Bool × List Bool) × ℕ)) ×
        ((List Bool × List Bool) × (List Bool × List Bool)) ↦ qr.2.2.2)
        encQR (encList encBool) := by fun_prop
    have hbag := computableInPolyTime_maskOr.comp ((hn'.prod hsMask').prod hyMask)
    have hw' := computableInPolyTime_maskDiff.comp ((hn'.prod hwMask').prod hyMask)
    have hcomps := computableInPolyTime_splitComps.comp ((hn'.prod hadj').prod hw')
    have hmyIdx := (length_list encNode).comp hnodes'
    have hsc1 := computableInPolyTime_maskOr.comp
      ((hn'.prod (computableInPolyTime_maskOr.comp ((hn'.prod hs1).prod hsrem))).prod hyMask)
    have hsc2 := computableInPolyTime_maskOr.comp
      ((hn'.prod (computableInPolyTime_maskOr.comp ((hn'.prod hs2).prod hsrem))).prod hyMask)
    have hkids : ComputableInPolyTime
        (fun qr : (((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
            (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
            ((List Bool × List Bool) × ℕ)) ×
            ((List Bool × List Bool) × (List Bool × List Bool)) ↦
          (splitComps qr.1.1.1.1.1.1 qr.1.1.1.1.2
            (maskDiff qr.1.1.1.1.1.1 qr.1.2.1.1 qr.2.2.2)).map fun c ↦
            ((c, if touchesMask qr.1.1.1.1.1.1 qr.1.1.1.1.2 c qr.2.1.1 then
                maskOr qr.1.1.1.1.1.1 (maskOr qr.1.1.1.1.1.1 qr.2.1.1 qr.2.2.1) qr.2.2.2
              else
                maskOr qr.1.1.1.1.1.1 (maskOr qr.1.1.1.1.1.1 qr.2.1.2 qr.2.2.1) qr.2.2.2),
              qr.1.1.2.1.length))
        encQR (encList encTask) :=
      mapWithInput
        (f := fun qr c ↦
          ((c, if touchesMask qr.1.1.1.1.1.1 qr.1.1.1.1.2 c qr.2.1.1 then
              maskOr qr.1.1.1.1.1.1 (maskOr qr.1.1.1.1.1.1 qr.2.1.1 qr.2.2.1) qr.2.2.2
            else
              maskOr qr.1.1.1.1.1.1 (maskOr qr.1.1.1.1.1.1 qr.2.1.2 qr.2.2.1) qr.2.2.2),
            qr.1.1.2.1.length))
        hcomps (by
          let fq := fst encQR (encList encBool)
          let fc := snd encQR (encList encBool)
          have htouch := computableInPolyTime_touchesMask.comp
            ((((hn'.comp fq).prod (hadj'.comp fq)).prod fc).prod (hs1.comp fq))
          have hsChild := htouch.ite' (hsc1.comp fq) (hsc2.comp fq)
          exact ((fc.prod hsChild).prod (hmyIdx.comp fq)).of_enc_eq fun _ ↦ rfl)
    have hnodes2 := (listAppend encNode).comp
      (hnodes'.prod ((cons encNode).comp ((hbag.prod hpar').prod (const []))))
    have hnext2 := listTakeWithInput ((listAppend encTask).comp (hnext'.prod hkids)) hn'
    exact (hnodes2.prod hnext2).of_enc_eq fun _ ↦ rfl
  exact (optionElimWithInput
    (body := fun q sep ↦
      let n := q.1.1.1.1.1; let adj := q.1.1.1.2
      let nodes := q.1.2.1; let next := q.1.2.2; let wMask := q.2.1.1
      let sMask := q.2.1.2; let par := q.2.2; let myIdx := nodes.length
      let s1 := sep.1.1; let s2 := sep.1.2; let srem := sep.2.1; let yMask := sep.2.2
      let bag := maskOr n sMask yMask
      let w' := maskDiff n wMask yMask
      let comps := splitComps n adj w'
      let kids := comps.map fun c ↦
        let sChild := if touchesMask n adj c s1 then
          maskOr n (maskOr n s1 srem) yMask
        else
          maskOr n (maskOr n s2 srem) yMask
        ((c, sChild), myIdx)
      (nodes ++ [(bag, par)], (next ++ kids).take n))
    hsep hnone hsome).of_enc_eq fun x ↦ by
    dsimp only [encState, encNode, encTask, encPairB, encSep]
    cases hres : findBalancedSep x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.2.1.1 x.2.1.2 x.1.1.2 <;>
      simp [hres]

theorem computableInPolyTime_tdExpandTask :
    ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
          (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
          ((List Bool × List Bool) × ℕ) ↦
        tdExpandTask q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encBool)))
        encUnary) (encPair (encList (encPair (encList encBool) encUnary))
        (encList (encPair (encPair (encList encBool) (encList encBool)) encUnary))))
        (encPair (encPair (encList encBool) (encList encBool)) encUnary))
      (encPair (encList (encPair (encList encBool) encUnary))
        (encList (encPair (encPair (encList encBool) (encList encBool)) encUnary))) := by
  let encQ := tdEncQ
  have hn := computableInPolyTime_tdQ_n
  have hw := computableInPolyTime_tdQ_w
  have hsMask : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
      ((List Bool × List Bool) × ℕ) ↦ q.2.1.2) encQ (encList encBool) := by fun_prop
  have hcond := unary_decide_lt (computableInPolyTime_maskCount.comp (hn.prod hsMask))
    (unary_add' (unary_mul.comp ((const 3).prod hw)) (const 3))
  exact (hcond.ite' computableInPolyTime_tdExpandTask_branch1
    computableInPolyTime_tdExpandTask_branch2).of_enc_eq fun x ↦ by
      rw [tdExpandTask_def]
      simp only [decide_eq_true_eq, Function.comp_apply]
      split_ifs <;> rfl

private lemma tdExpandTask_step_inv (n w : ℕ) (adj : List (List Bool)) (budget : ℕ)
    (nodes0 : List (List Bool × ℕ)) (rem0 : List ((List Bool × List Bool) × ℕ))
    (consumed : List ((List Bool × List Bool) × ℕ))
    (st : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))
    (t : (List Bool × List Bool) × ℕ)
    (ht : t ∈ rem0) (hcons : consumed.length + 1 ≤ rem0.length)
    (hinv : st.2.length ≤ n ∧
      st.1.length = nodes0.length + consumed.length ∧
      (∀ nd ∈ st.1, nd ∈ nodes0 ∨
        ∃ t₀ ∈ rem0, (nd.1.length = n ∨ nd.1 = t₀.1.2) ∧ nd.2 = t₀.2) ∧
      (∀ k ∈ st.2, k.1.1.length = n ∧ k.1.2.length = n ∧
        k.2 ≤ nodes0.length + rem0.length)) :
    let st' := tdExpandTask n w adj budget st t
    st'.2.length ≤ n ∧
      st'.1.length = nodes0.length + (consumed ++ [t]).length ∧
      (∀ nd ∈ st'.1, nd ∈ nodes0 ∨
        ∃ t₀ ∈ rem0, (nd.1.length = n ∨ nd.1 = t₀.1.2) ∧ nd.2 = t₀.2) ∧
      (∀ k ∈ st'.2, k.1.1.length = n ∧ k.1.2.length = n ∧
        k.2 ≤ nodes0.length + rem0.length) := by
  obtain ⟨hn_len, hnodes_len, hnds, hks⟩ := hinv
  have hst_le : st.1.length ≤ nodes0.length + rem0.length := by omega
  have hlen_app : ∀ bag : List Bool,
      (st.1 ++ [(bag, t.2)]).length = nodes0.length + (consumed ++ [t]).length := fun bag ↦ by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hnd_app : ∀ bag : List Bool, bag.length = n ∨ bag = t.1.2 →
      ∀ nd ∈ st.1 ++ [(bag, t.2)], nd ∈ nodes0 ∨
        ∃ t₀ ∈ rem0, (nd.1.length = n ∨ nd.1 = t₀.1.2) ∧ nd.2 = t₀.2 := by
    intro bag hbag nd hnd
    rcases List.mem_append.mp hnd with h1 | h2
    · exact hnds nd h1
    · rw [List.mem_singleton] at h2
      subst h2
      exact Or.inr ⟨t, ht, hbag, rfl⟩
  have hnext_take : ∀ (x : List ((List Bool × List Bool) × ℕ)),
      (∀ a ∈ x, a.1.1.length = n ∧ a.1.2.length = n ∧ a.2 = st.1.length) →
      (List.take n (st.2 ++ x)).length ≤ n ∧
      ∀ k ∈ (st.2 ++ x).take n, k.1.1.length = n ∧ k.1.2.length = n ∧
        k.2 ≤ nodes0.length + rem0.length := by
    intro x hx
    refine ⟨by rw [List.length_take]; exact min_le_left _ _, fun k hk ↦ ?_⟩
    have hm := List.mem_of_mem_take hk
    rcases List.mem_append.mp hm with h1 | h2
    · exact hks k h1
    · obtain ⟨h1, h2, h3⟩ := hx k h2
      exact ⟨h1, h2, h3 ▸ hst_le⟩
  dsimp only
  rw [tdExpandTask_def]
  dsimp only
  split_ifs with h1 h2
  · exact ⟨hn_len, hlen_app _, hnd_app _ (Or.inl (maskOr_length _ _ _)), hks⟩
  · refine ⟨(hnext_take _ ?_).1, hlen_app _, hnd_app _ (Or.inl (maskSetBit_length _ _ _)),
      (hnext_take _ ?_).2⟩ <;>
    · intro a ha
      rw [List.mem_map] at ha
      obtain ⟨c, hc, rfl⟩ := ha
      exact ⟨splitComps_mem_length _ _ _ c hc, maskSetBit_length _ _ _, rfl⟩
  · cases hsep : findBalancedSep n w adj t.1.1 t.1.2 budget with
    | none =>
      exact ⟨hn_len, hlen_app _, hnd_app _ (Or.inr rfl), hks⟩
    | some res =>
      rcases res with ⟨⟨s1, s2⟩, ⟨srem, yMask⟩⟩
      refine ⟨(hnext_take _ ?_).1, hlen_app _, hnd_app _ (Or.inl (maskOr_length _ _ _)),
        (hnext_take _ ?_).2⟩ <;>
      · intro a ha
        rw [List.mem_map] at ha
        obtain ⟨c, hc, rfl⟩ := ha
        refine ⟨splitComps_mem_length _ _ _ c hc, ?_, rfl⟩
        dsimp only
        split_ifs <;> exact maskOr_length _ _ _

private def tdTaskStepFn
    (par : ((ℕ × ℕ) × List (List Bool)) × ℕ)
    (st : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))
    (t : (List Bool × List Bool) × ℕ) :
    List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ) :=
  tdExpandTask par.1.1.1 par.1.1.2 par.1.2 par.2 st t

private theorem computableInPolyTime_tdTaskStepFn :
    ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
          (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ×
          ((List Bool × List Bool) × ℕ) ↦
        tdTaskStepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encBool)))
        encUnary) (encPair (encList (encPair (encList encBool) encUnary))
        (encList (encPair (encPair (encList encBool) (encList encBool)) encUnary))))
        (encPair (encPair (encList encBool) (encList encBool)) encUnary))
      (encPair (encList (encPair (encList encBool) encUnary))
        (encList (encPair (encPair (encList encBool) (encList encBool)) encUnary))) :=
  computableInPolyTime_tdExpandTask

private lemma tdExpandRound_eq_tdTaskStepFn (n w : ℕ) (adj : List (List Bool)) (budget : ℕ)
    (st : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ)) :
    tdExpandRound n w adj budget st =
      st.2.foldl (tdTaskStepFn (((n, w), adj), budget)) (st.1, []) :=
  rfl

theorem computableInPolyTime_tdExpandRound :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
          (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ↦
        tdExpandRound p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encBool))) encUnary)
        (encPair (encList (encPair (encList encBool) encUnary))
          (encList (encPair (encPair (encList encBool) (encList encBool)) encUnary))))
      (encPair (encList (encPair (encList encBool) encUnary))
        (encList (encPair (encPair (encList encBool) (encList encBool)) encUnary))) := by
  let encNode := encPair (encList encBool) encUnary
  let encTask := encPair (encPair (encList encBool) (encList encBool)) encUnary
  let encState := encPair (encList encNode) (encList encTask)
  let encPar := encPair (encPair (encPair encUnary encUnary) (encList (encList encBool))) encUnary
  let encIn := encPair encPar encState
  have hpar := fst encPar encState
  have hlist : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
          (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ↦ p.2.2)
      encIn (encList encTask) := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
          (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ↦
        (p.2.1, ([] : List ((List Bool × List Bool) × ℕ))))
      encIn encState := by
    have hnodes : ComputableInPolyTime
        (fun p : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
            (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) ↦ p.2.1)
        encIn (encList encNode) := by fun_prop
    exact hnodes.prod (const (encOut := encList encTask) [])
  have hstep := computableInPolyTime_tdTaskStepFn
  have hS : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ (encIn p).length) := PolyBounded.self
  have hbound := (PolyBounded.const 125).mul ((hS.add (PolyBounded.const 1)).pow 2)
  have hlen_nodes0 : ∀ p, (encList encNode p.2.1).length ≤ (encIn p).length := fun p ↦ by
    enc_len [encIn, encState]
  have hlen_rem0 : ∀ p, (encList encTask p.2.2).length ≤ (encIn p).length := fun p ↦ by
    enc_len [encIn, encState]
  have hn_le : ∀ p : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
      (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))),
      p.1.1.1.1 ≤ (encIn p).length := fun p ↦ by enc_len [encIn, encPar]
  have hfold := (foldlWith_spec
    (par := Prod.fst)
    (step := tdTaskStepFn)
    hpar hlist hinit hstep
    (fun p consumed acc ↦ acc.2.length ≤ p.1.1.1.1 ∧
      acc.1.length = p.2.1.length + consumed.length ∧
      (∀ nd ∈ acc.1, nd ∈ p.2.1 ∨
        ∃ t₀ ∈ p.2.2, (nd.1.length = p.1.1.1.1 ∨ nd.1 = t₀.1.2) ∧ nd.2 = t₀.2) ∧
      (∀ k ∈ acc.2, k.1.1.length = p.1.1.1.1 ∧ k.1.2.length = p.1.1.1.1 ∧
        k.2 ≤ p.2.1.length + p.2.2.length))
    (fun p ↦ ⟨Nat.zero_le _, rfl, fun nd hnd ↦ Or.inl hnd, fun _ hk ↦ by simp at hk⟩)
    (fun p consumed acc t ha hinv ↦ by
      obtain ⟨remTail, hremEq⟩ := ha
      have ht_mem : t ∈ p.2.2 := by rw [← hremEq]; simp
      have hcons_le : consumed.length + 1 ≤ p.2.2.length := by
        have h1 := congrArg List.length hremEq
        simp only [List.length_append, List.length_cons, List.length_nil] at h1
        omega
      exact tdExpandTask_step_inv p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2
        consumed acc t ht_mem hcons_le hinv)
    hbound
    (fun p consumed acc hpref hinv ↦ by
      obtain ⟨hn_len, hnodes_len, hnds, hks⟩ := hinv
      have hrem_bd := hlen_rem0 p
      have hnodes0_bd := hlen_nodes0 p
      have hn_bd := hn_le p
      have hnodes0_len_le : p.2.1.length ≤ (encIn p).length :=
        (SizedListEncoding.length_le (encA := encNode) (encL := encList encNode)
          p.2.1).trans hnodes0_bd
      have hrem0_len_le : p.2.2.length ≤ (encIn p).length :=
        (SizedListEncoding.length_le (encA := encTask) (encL := encList encTask)
          p.2.2).trans hrem_bd
      have hcons_len_le : consumed.length ≤ p.2.2.length := hpref.length_le
      have hnodes_each : ∀ nd ∈ acc.1, (encNode nd).length ≤ 8 * (encIn p).length + 1 := by
        intro nd hnd
        rcases hnds nd hnd with h0 | ⟨t₀, ht₀, h1len, h2eq⟩
        · have h := (SizedListEncoding.length_elem_le (encA := encNode)
            (encL := encList encNode) p.2.1 nd h0).trans hnodes0_bd
          omega
        · have ht₀_le := (SizedListEncoding.length_elem_le (encA := encTask)
            (encL := encList encTask) p.2.2 t₀ ht₀).trans hrem_bd
          dsimp only [encTask] at ht₀_le
          rw [length_encPair_val, length_encPair_val, encUnary_apply, List.length_replicate]
            at ht₀_le
          have hnd1_le : (encList encBool nd.1).length ≤ 3 * (encIn p).length := by
            rcases h1len with hlen | heq
            · exact (length_encList_bool_le nd.1).trans (by rw [hlen]; omega)
            · rw [heq]; omega
          dsimp only [encNode]
          rw [length_encPair_val, h2eq, encUnary_apply, List.length_replicate]
          omega
      have hks_each : ∀ k ∈ acc.2, (encTask k).length ≤ 20 * (encIn p).length + 3 := by
        intro k hk
        obtain ⟨hk1, hk2, hk3⟩ := hks k hk
        have hl1 := (length_encList_bool_le k.1.1).trans (by rw [hk1])
        have hl2 := (length_encList_bool_le k.1.2).trans (by rw [hk2])
        have hl3 : (encUnary k.2).length = k.2 := by simp
        dsimp only [encTask]
        rw [length_encPair_val, length_encPair_val, hl3]
        omega
      have hL1 := length_encList_le_of_bound encNode acc.1 (8 * (encIn p).length + 1) hnodes_each
      have hL2 := length_encList_le_of_bound encTask acc.2 (20 * (encIn p).length + 3) hks_each
      dsimp only [encState]
      rw [length_encPair_val]
      have h1 : acc.1.length ≤ 2 * (encIn p).length := by omega
      have h2 : acc.2.length ≤ (encIn p).length := by omega
      have hd1 : (encIn p).length ≤ (encIn p).length + 1 := Nat.le_succ _
      nlinarith)).1
  simpa only [tdExpandRound_eq_tdTaskStepFn] using hfold

private lemma tdExpandRound_build_inv (n w : ℕ) (adj : List (List Bool)) (budget : ℕ)
    (k : ℕ) (hk : k + 1 ≤ 2 * n + 2)
    (st : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))
    (hinv : st.2.length ≤ max n 1 ∧ st.1.length ≤ k * max n 1 ∧
      (∀ nd ∈ st.1, nd.1.length = n ∧ nd.2 ≤ (2 * n + 2) * max n 1) ∧
      (∀ t ∈ st.2, t.1.1.length = n ∧ t.1.2.length = n ∧ t.2 ≤ (2 * n + 2) * max n 1)) :
    let st' := tdExpandRound n w adj budget st
    st'.2.length ≤ max n 1 ∧ st'.1.length ≤ (k + 1) * max n 1 ∧
      (∀ nd ∈ st'.1, nd.1.length = n ∧ nd.2 ≤ (2 * n + 2) * max n 1) ∧
      (∀ t ∈ st'.2, t.1.1.length = n ∧ t.1.2.length = n ∧ t.2 ≤ (2 * n + 2) * max n 1) := by
  have hfold : ∀ (rem consumed : List ((List Bool × List Bool) × ℕ))
      (acc : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ)),
      consumed ++ rem = st.2 →
      acc.2.length ≤ n ∧
      acc.1.length = st.1.length + consumed.length ∧
      (∀ nd ∈ acc.1, nd ∈ st.1 ∨
        ∃ t₀ ∈ st.2, (nd.1.length = n ∨ nd.1 = t₀.1.2) ∧ nd.2 = t₀.2) ∧
      (∀ t ∈ acc.2, t.1.1.length = n ∧ t.1.2.length = n ∧
        t.2 ≤ st.1.length + st.2.length) →
      let res := rem.foldl (tdExpandTask n w adj budget) acc
      res.2.length ≤ n ∧
      res.1.length = st.1.length + st.2.length ∧
      (∀ nd ∈ res.1, nd ∈ st.1 ∨
        ∃ t₀ ∈ st.2, (nd.1.length = n ∨ nd.1 = t₀.1.2) ∧ nd.2 = t₀.2) ∧
      (∀ t ∈ res.2, t.1.1.length = n ∧ t.1.2.length = n ∧
        t.2 ≤ st.1.length + st.2.length) := by
    intro rem
    induction rem with
    | nil =>
      intro consumed acc hsplit hi
      rw [List.append_nil] at hsplit
      simpa [hsplit] using hi
    | cons a remTail ih =>
      intro consumed acc hsplit hi
      rw [List.foldl_cons]
      have ha_mem : a ∈ st.2 := by rw [← hsplit]; simp
      have hcons_le : consumed.length + 1 ≤ st.2.length := by
        have := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons] at this
        omega
      refine ih (consumed ++ [a]) (tdExpandTask n w adj budget acc a)
        (by simpa [List.append_assoc] using hsplit)
        (tdExpandTask_step_inv n w adj budget st.1 st.2 consumed acc a ha_mem hcons_le hi)
  have hfin := hfold st.2 [] (st.1, []) rfl
    ⟨Nat.zero_le _, rfl, fun nd hnd ↦ Or.inl hnd, fun _ hk ↦ by simp at hk⟩
  obtain ⟨h2_le, h1_eq, hnds, hts⟩ := hfin
  obtain ⟨hinv2, hinv1, hinv_nd, hinv_t⟩ := hinv
  have hst_sum_le : st.1.length + st.2.length ≤ (k + 1) * max n 1 := by
    have : st.1.length + st.2.length ≤ k * max n 1 + max n 1 := Nat.add_le_add hinv1 hinv2
    linarith
  have hmax_le : (k + 1) * max n 1 ≤ (2 * n + 2) * max n 1 := Nat.mul_le_mul_right _ hk
  change (st.2.foldl (tdExpandTask n w adj budget) (st.1, [])).2.length ≤ n at h2_le
  change (st.2.foldl (tdExpandTask n w adj budget) (st.1, [])).1.length =
    st.1.length + st.2.length at h1_eq
  refine ⟨h2_le.trans (le_max_left _ _), h1_eq ▸ hst_sum_le, fun nd hnd ↦ ?_, fun t ht ↦ ?_⟩
  · rcases hnds nd hnd with h0 | ⟨t₀, ht₀, h1, h2⟩
    · exact hinv_nd nd h0
    · obtain ⟨_, ht₀_len, ht₀_par⟩ := hinv_t t₀ ht₀
      refine ⟨?_, h2 ▸ ht₀_par⟩
      rcases h1 with hlen | heq
      · exact hlen
      · rw [heq, ht₀_len]
  · obtain ⟨h1, h2, h3⟩ := hts t ht
    exact ⟨h1, h2, h3.trans (hst_sum_le.trans hmax_le)⟩

private def tdRoundStepFn
    (par : ((ℕ × ℕ) × List (List Bool)) × ℕ)
    (st : List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ)) (_ : ℕ) :
    List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ) :=
  tdExpandRound par.1.1.1 par.1.1.2 par.1.2 par.2 st

private theorem computableInPolyTime_tdRoundStepFn :
    ComputableInPolyTime
      (fun q : ((((ℕ × ℕ) × List (List Bool)) × ℕ) ×
          (List (List Bool × ℕ) × List ((List Bool × List Bool) × ℕ))) × ℕ ↦
        tdRoundStepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encBool)))
        encUnary) (encPair (encList (encPair (encList encBool) encUnary))
        (encList (encPair (encPair (encList encBool) (encList encBool)) encUnary)))) encUnary)
      (encPair (encList (encPair (encList encBool) encUnary))
        (encList (encPair (encPair (encList encBool) (encList encBool)) encUnary))) :=
  (computableInPolyTime_tdExpandRound.comp (fst _ encUnary)).of_enc_eq fun _ ↦ rfl

private lemma buildTD_eq_tdRoundStepFn (n w : ℕ) (adj : List (List Bool)) (budget : ℕ) :
    buildTD n w adj budget =
      if n = 0 then []
      else ((List.range (2 * n + 2)).foldl (tdRoundStepFn (((n, w), adj), budget))
        ([], [((List.replicate n true, List.replicate n false), 0)])).1 :=
  rfl

theorem computableInPolyTime_buildTD :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List Bool)) × ℕ ↦
        buildTD p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encList encBool))) encUnary)
      (encList (encPair (encList encBool) encUnary)) := by
  let encNode := encPair (encList encBool) encUnary
  let encTask := encPair (encPair (encList encBool) (encList encBool)) encUnary
  let encState := encPair (encList encNode) (encList encTask)
  let encPar := encPair (encPair (encPair encUnary encUnary) (encList (encList encBool))) encUnary
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List Bool)) × ℕ ↦ p.1.1.1)
      encPar encUnary := by fun_prop
  have hlist : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List Bool)) × ℕ ↦ List.range (2 * p.1.1.1 + 2))
      encPar (encList encUnary) :=
    (range.comp (unary_add' (unary_mul.comp ((const 2).prod hn)) (const 2))).of_enc_eq
      fun _ ↦ rfl
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List Bool)) × ℕ ↦
        (([] : List (List Bool × ℕ)),
          [((List.replicate p.1.1.1 true, List.replicate p.1.1.1 false), 0)]))
      encPar encState := by
    have htask : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List (List Bool)) × ℕ ↦
          ((List.replicate p.1.1.1 true, List.replicate p.1.1.1 false), 0))
        encPar encTask :=
      (((replicate hn (const (encOut := encBool) true)).prod
        (replicate hn (const (encOut := encBool) false))).prod
        (const (encOut := encUnary) 0)).of_enc_eq fun _ ↦ rfl
    exact ((const (encOut := encList encNode) []).prod
      ((cons encTask).comp (htask.prod (const (encOut := encList encTask) [])))).of_enc_eq
      fun _ ↦ rfl
  have hstep := computableInPolyTime_tdRoundStepFn
  have hS : PolyBounded (fun p ↦ (encPar p).length) (fun p ↦ (encPar p).length) := PolyBounded.self
  have hbound := (PolyBounded.const 200).mul ((hS.add (PolyBounded.const 1)).pow 4)
  have hn_le : ∀ p : ((ℕ × ℕ) × List (List Bool)) × ℕ,
      p.1.1.1 ≤ (encPar p).length := fun p ↦ by enc_len [encPar]
  have hfold := (foldlWith_spec
    (par := id)
    (step := tdRoundStepFn)
    id' hlist hinit hstep
    (fun p consumed st ↦ st.2.length ≤ max p.1.1.1 1 ∧
      st.1.length ≤ consumed.length * max p.1.1.1 1 ∧
      (∀ nd ∈ st.1, nd.1.length = p.1.1.1 ∧
        nd.2 ≤ (2 * p.1.1.1 + 2) * max p.1.1.1 1) ∧
      (∀ t ∈ st.2, t.1.1.length = p.1.1.1 ∧ t.1.2.length = p.1.1.1 ∧
        t.2 ≤ (2 * p.1.1.1 + 2) * max p.1.1.1 1))
    (fun p ↦ ⟨by simp, by simp, fun _ h ↦ by simp at h, fun t ht ↦ by
      rw [List.mem_singleton] at ht; subst ht
      exact ⟨List.length_replicate, List.length_replicate, Nat.zero_le _⟩⟩)
    (fun p consumed st a ha hinv ↦ by
      obtain ⟨tail, hsplit⟩ := ha
      have hlen_le : (consumed ++ [a]).length ≤ 2 * p.1.1.1 + 2 := by
        have h1 := congrArg List.length hsplit
        have h2 : (consumed ++ [a]).length ≤ (consumed ++ [a] ++ tail).length := by
          simp
        rw [h1, List.length_range] at h2
        exact h2
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_le ⊢
      exact tdExpandRound_build_inv p.1.1.1 p.1.1.2 p.1.2 p.2 consumed.length hlen_le st hinv)
    hbound
    (fun p consumed st hpref hinv ↦ by
      obtain ⟨h2_len, h1_len, hnds, hts⟩ := hinv
      have hn_bd := hn_le p
      set L := (encPar p).length
      have hcons_le : consumed.length ≤ 2 * L + 2 := by
        have := hpref.length_le.trans (by simp : (List.range (2 * p.1.1.1 + 2)).length ≤
          2 * p.1.1.1 + 2)
        omega
      have hmax : max p.1.1.1 1 ≤ L + 1 := by omega
      have hpar_bd : (2 * p.1.1.1 + 2) * max p.1.1.1 1 ≤ 2 * (L + 1) ^ 2 := by
        have := Nat.mul_le_mul (show 2 * p.1.1.1 + 2 ≤ 2 * (L + 1) by omega) hmax
        nlinarith
      have hnodes_each : ∀ nd ∈ st.1, (encNode nd).length ≤ 8 * (L + 1) ^ 2 := by
        intro nd hnd
        obtain ⟨h1, h2⟩ := hnds nd hnd
        have hl1 := (length_encList_bool_le nd.1).trans (by rw [h1])
        have hl2 : (encUnary nd.2).length = nd.2 := by simp
        dsimp only [encNode]
        rw [length_encPair_val, hl2]
        nlinarith [h2.trans hpar_bd]
      have hts_each : ∀ t ∈ st.2, (encTask t).length ≤ 25 * (L + 1) ^ 2 := by
        intro t ht
        obtain ⟨h1, h2, h3⟩ := hts t ht
        have hl1 := (length_encList_bool_le t.1.1).trans (by rw [h1])
        have hl2 := (length_encList_bool_le t.1.2).trans (by rw [h2])
        have hl3 : (encUnary t.2).length = t.2 := by simp
        dsimp only [encTask]
        rw [length_encPair_val, length_encPair_val, hl3]
        nlinarith [h3.trans hpar_bd]
      have hL1 := length_encList_le_of_bound encNode st.1 (8 * (L + 1) ^ 2) hnodes_each
      have hL2 := length_encList_le_of_bound encTask st.2 (25 * (L + 1) ^ 2) hts_each
      have hst1_bd : st.1.length ≤ 2 * (L + 1) ^ 2 := by
        calc st.1.length ≤ consumed.length * max p.1.1.1 1 := h1_len
        _ ≤ (2 * L + 2) * (L + 1) := Nat.mul_le_mul hcons_le hmax
        _ = 2 * (L + 1) ^ 2 := by ring
      have hst2_bd : st.2.length ≤ L + 1 := h2_len.trans hmax
      have hpow2 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 :=
        Nat.pow_le_pow_right (by omega) (by norm_num)
      have hpow3 : (L + 1) ^ 3 ≤ (L + 1) ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by norm_num)
      have hpow0 : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      dsimp only [encState]
      rw [length_encPair_val]
      nlinarith [hL1, hL2, hst1_bd, hst2_bd, hpow2, hpow3, hpow0])).1
  have hcond := unary_eq_bool' hn (const 0)
  exact ((hcond.ite' (const (encOut := encList encNode) [])
    ((fst (encList encNode) (encList encTask)).comp hfold)).of_enc_eq fun x ↦
      congrArg (encList encNode) (by
        rw [buildTD_eq_tdRoundStepFn]
        simp only [decide_eq_true_eq, Function.comp_apply, id_eq]))

end PolyTimeDecomp

end Papers.arxiv_2111_06267
