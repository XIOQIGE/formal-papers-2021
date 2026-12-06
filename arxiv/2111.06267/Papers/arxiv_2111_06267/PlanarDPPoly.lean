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

public import Papers.arxiv_2111_06267.PlanarDPBounds

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Section 7 (Tree-Decomposition DP Poly-Time): Polynomial-Time `solveTDHarmless`

This module proves polynomial-time computability of the bottom-up tree-decomposition DP
(`computableInPolyTime_solveTDHarmless`) over unary `m, k, caps, nodes, dpBudget` and
adjacency matrix `adj`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

section PolyTimePlanarDP

/-- Unary/binary product encoding for DP table entries `((fCnt, sel), cnts)`. -/
@[expose] def encDPState : DPState ↪ List Bool :=
  encPair (encPair encUnary (encList encBool)) (encList encUnary)

private lemma length_encList_le_of_bd {α : Type} (encA : α ↪ List Bool) (l : List α) (B : ℕ)
    (hB : ∀ a ∈ l, (encA a).length ≤ B) :
    (encList encA l).length ≤ (2 * B + 2) * l.length + 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hB a List.mem_cons_self
    have ht := ih fun x hx ↦ hB x (List.mem_cons_of_mem _ hx)
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

private lemma length_encList_bool_bd (l : List Bool) :
    (encList encBool l).length ≤ 4 * l.length + 2 :=
  length_encList_le_of_bd encBool l 1 fun a _ ↦ by cases a <;> simp

private lemma length_encList_unary_bd (l : List ℕ) (B : ℕ) (hB : ∀ a ∈ l, a ≤ B) :
    (encList encUnary l).length ≤ (2 * B + 2) * l.length + 2 :=
  length_encList_le_of_bd encUnary l B fun a ha ↦ by
    simpa [encUnary_apply, List.length_replicate] using hB a ha

private lemma length_encDPState_bd (st : DPState) {K B C : ℕ}
    (hk : st.1.1 ≤ K) (hs : st.1.2.length ≤ B) (hc : st.2.length ≤ B)
    (hce : ∀ c ∈ st.2, c ≤ C) :
    (encDPState st).length ≤ 2 * (2 * K + 4 * B + 4) + 2 + ((2 * C + 2) * B + 2) := by
  dsimp only [encDPState]
  rw [length_encPair, length_encPair]
  simp only [encUnary_apply, List.length_replicate]
  have hs1 : (encList encBool st.1.2).length ≤ 4 * B + 2 :=
    (length_encList_bool_bd st.1.2).trans (by omega)
  have hc1 : (encList encUnary st.2).length ≤ (2 * C + 2) * B + 2 :=
    (length_encList_unary_bd st.2 C hce).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _)
  nlinarith

private lemma length_elem_le_encList' {α : Type} (encA : α ↪ List Bool) :
    ∀ {l : List α} {a : α}, a ∈ l → (encA a).length ≤ (encList encA l).length
  | _ :: t, a, h => by
    rw [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · exact (length_elem_le_encList' encA ht).trans (by omega)

private lemma unary_eq_bool {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x ↦ decide (f x = g x)) encIn encBool :=
  (decide_eq' hf hg).of_enc_eq fun x ↦ by simp only [encBool_apply]

@[fun_prop]
theorem computableInPolyTime_bagVerts :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ bagVerts p.1 p.2)
      (encPair encUnary (encList encBool)) (encList encUnary) := by
  simp only [bagVerts_def]
  let encIn := encPair encUnary (encList encBool)
  have hm : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1) encIn encUnary := by fun_prop
  refine filterWithInput (range.comp hm) ?_
  have hmask : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ ↦ q.1.2)
      (encPair encIn encUnary) (encList encBool) := by fun_prop
  have hu : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ ↦ q.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  exact listGetDWithInput hmask hu false

private def dpMaskStepFn (par : List Bool × ℕ) (acc : List (List Bool)) (u : ℕ) :
    List (List Bool) :=
  if par.1.getD u false then
    (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take par.2
  else
    (acc.map fun s ↦ s ++ [false]).take par.2

private theorem computableInPolyTime_dpMaskStepFn :
    ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × List (List Bool)) × ℕ ↦ dpMaskStepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encList encBool) encUnary) (encList (encList encBool))) encUnary)
      (encList (encList encBool)) := by
  let encPar := encPair (encList encBool) encUnary
  let encIn := encPair (encPair encPar (encList (encList encBool))) encUnary
  have hal : ComputableInPolyTime (fun q : ((List Bool × ℕ) × List (List Bool)) × ℕ ↦ q.1.1.1)
      encIn (encList encBool) := by fun_prop
  have hbud : ComputableInPolyTime (fun q : ((List Bool × ℕ) × List (List Bool)) × ℕ ↦ q.1.1.2)
      encIn encUnary := by fun_prop
  have hacc : ComputableInPolyTime (fun q : ((List Bool × ℕ) × List (List Bool)) × ℕ ↦ q.1.2)
      encIn (encList (encList encBool)) := by fun_prop
  have hu : ComputableInPolyTime (fun q : ((List Bool × ℕ) × List (List Bool)) × ℕ ↦ q.2)
      encIn encUnary := by fun_prop
  have hcond := listGetDWithInput hal hu false
  have hbranch1 : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × List (List Bool)) × ℕ ↦
        (q.1.2.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take q.1.1.2)
      encIn (encList (encList encBool)) := by
    have hflat : ComputableInPolyTime
        (fun q : ((List Bool × ℕ) × List (List Bool)) × ℕ ↦
          q.1.2.flatMap fun s ↦ [s ++ [false], s ++ [true]])
        encIn (encList (encList encBool)) := by
      refine flatMapWithInput hacc ?_
      have hs : ComputableInPolyTime
          (fun y : (((List Bool × ℕ) × List (List Bool)) × ℕ) × List Bool ↦ y.2)
          (encPair encIn (encList encBool)) (encList encBool) := by fun_prop
      have hs0 := (listAppend encBool).comp
        (hs.prod (const (encOut := encList encBool) [false]))
      have hs1 := (listAppend encBool).comp
        (hs.prod (const (encOut := encList encBool) [true]))
      exact ((cons (encList encBool)).comp (hs0.prod
        ((cons (encList encBool)).comp
          (hs1.prod (const (encOut := encList (encList encBool)) []))))).of_enc_eq fun _ ↦ rfl
    exact listTakeWithInput hflat hbud
  have hbranch2 : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × List (List Bool)) × ℕ ↦
        (q.1.2.map fun s ↦ s ++ [false]).take q.1.1.2)
      encIn (encList (encList encBool)) := by
    have hmap : ComputableInPolyTime
        (fun q : ((List Bool × ℕ) × List (List Bool)) × ℕ ↦
          q.1.2.map fun s ↦ s ++ [false])
        encIn (encList (encList encBool)) := by
      refine mapWithInput hacc ?_
      have hs : ComputableInPolyTime
          (fun y : (((List Bool × ℕ) × List (List Bool)) × ℕ) × List Bool ↦ y.2)
          (encPair encIn (encList encBool)) (encList encBool) := by fun_prop
      exact ((listAppend encBool).comp
        (hs.prod (const (encOut := encList encBool) [false]))).of_enc_eq fun _ ↦ rfl
    exact listTakeWithInput hmap hbud
  exact (hcond.ite' hbranch1 hbranch2).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_allAllowedMasks :
    ComputableInPolyTime
      (fun p : (List Bool × List ℕ) × ℕ ↦ allAllowedMasks p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBool) (encList encUnary)) encUnary)
      (encList (encList encBool)) := by
  let encIn := encPair (encPair (encList encBool) (encList encUnary)) encUnary
  let encPar := encPair (encList encBool) encUnary
  have hpar : ComputableInPolyTime
      (fun p : (List Bool × List ℕ) × ℕ ↦ (p.1.1, p.2)) encIn encPar := by fun_prop
  have hbag : ComputableInPolyTime
      (fun p : (List Bool × List ℕ) × ℕ ↦ p.1.2) encIn (encList encUnary) := by fun_prop
  have hinit : ComputableInPolyTime
      (fun _ : (List Bool × List ℕ) × ℕ ↦ ([[]] : List (List Bool)))
      encIn (encList (encList encBool)) := const [[]]
  have hS : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ (encIn p).length) := PolyBounded.self
  have hbound : PolyBounded (fun p ↦ (encIn p).length)
      (fun p ↦ (8 * (encIn p).length + 6) * ((encIn p).length + 1) + 2) :=
    ((((PolyBounded.const 8).mul hS).add (PolyBounded.const 6)).mul
      (hS.add (PolyBounded.const 1))).add (PolyBounded.const 2)
  have hfold := (foldlWith_spec
    (par := fun p : (List Bool × List ℕ) × ℕ ↦ (p.1.1, p.2))
    (step := dpMaskStepFn)
    hpar hbag hinit computableInPolyTime_dpMaskStepFn
    (fun p consumed acc ↦ acc.length ≤ max p.2 1 ∧ ∀ s ∈ acc, s.length = consumed.length)
    (fun _ ↦ ⟨by simp, fun s hs ↦ by simp only [List.mem_singleton] at hs; subst hs; rfl⟩)
    (fun p consumed acc u _ ⟨_, hlen_s⟩ ↦ by
      dsimp only [dpMaskStepFn]
      split_ifs
      · refine ⟨(List.length_take_le ..).trans (le_max_left _ _), fun s hs ↦ ?_⟩
        have hs' := List.mem_of_mem_take hs
        rw [List.mem_flatMap] at hs'
        obtain ⟨s₀, hs₀, hs_mem⟩ := hs'
        have h0 := hlen_s s₀ hs₀
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
        rcases hs_mem with rfl | rfl <;> simp [h0]
      · refine ⟨(List.length_take_le ..).trans (le_max_left _ _), fun s hs ↦ ?_⟩
        have hs' := List.mem_of_mem_take hs
        rw [List.mem_map] at hs'
        obtain ⟨s₀, hs₀, rfl⟩ := hs'
        simp [hlen_s s₀ hs₀])
    hbound
    (fun p consumed acc hpref ⟨hlen, hlen_s⟩ ↦ by
      set L := (encIn p).length
      have hbud_le : p.2 ≤ L := by
        dsimp only [L, encIn]
        rw [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hbag_len_le : p.1.2.length ≤ L := by
        have h1 := SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) p.1.2
        have h2 : (encList encUnary p.1.2).length ≤ L := by
          dsimp only [L, encIn]
          rw [length_encPair, length_encPair]
          omega
        omega
      have hcons_le : consumed.length ≤ L := hpref.length_le.trans hbag_len_le
      have heach : ∀ s ∈ acc, (encList encBool s).length ≤ 4 * L + 2 := fun s hs ↦
        (length_encList_bool_bd s).trans (by rw [hlen_s s hs]; omega)
      have hacc_le : acc.length ≤ L + 1 := hlen.trans (by omega)
      have hfin := length_encList_le_of_bd (encList encBool) acc (4 * L + 2) heach
      nlinarith)).1
  exact hfold.of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_tdDPInit :
    ComputableInPolyTime
      (fun p : (List Bool × List ℕ) × ℕ ↦ tdDPInit p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBool) (encList encUnary)) encUnary)
      (encList encDPState) := by
  simp only [tdDPInit_def]
  let encIn := encPair (encPair (encList encBool) (encList encUnary)) encUnary
  refine mapWithInput computableInPolyTime_allAllowedMasks ?_
  have hsel : ComputableInPolyTime
      (fun q : ((List Bool × List ℕ) × ℕ) × List Bool ↦ q.2)
      (encPair encIn (encList encBool)) (encList encBool) := by fun_prop
  have hbag : ComputableInPolyTime
      (fun q : ((List Bool × List ℕ) × ℕ) × List Bool ↦ q.1.1.2)
      (encPair encIn (encList encBool)) (encList encUnary) := by fun_prop
  have hlen : ComputableInPolyTime
      (fun q : ((List Bool × List ℕ) × ℕ) × List Bool ↦ q.1.1.2.length)
      (encPair encIn (encList encBool)) encUnary :=
    (length_list encUnary).comp hbag
  have hcnts := replicate hlen (const (encOut := encUnary) 0)
  exact (((const (encOut := encUnary) 0).prod hsel).prod hcnts).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_selInBag :
    ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × ℕ ↦ selInBag p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) (encList encBool)) encUnary) encBool := by
  simp only [selInBag_def]
  let encIn := encPair (encPair (encList encUnary) (encList encBool)) encUnary
  have hbag : ComputableInPolyTime (fun p : (List ℕ × List Bool) × ℕ ↦ p.1.1)
      encIn (encList encUnary) := by fun_prop
  refine anyWithInput (range.comp ((length_list encUnary).comp hbag)) ?_
  have hbag' : ComputableInPolyTime (fun q : ((List ℕ × List Bool) × ℕ) × ℕ ↦ q.1.1.1)
      (encPair encIn encUnary) (encList encUnary) := by fun_prop
  have hsel : ComputableInPolyTime (fun q : ((List ℕ × List Bool) × ℕ) × ℕ ↦ q.1.1.2)
      (encPair encIn encUnary) (encList encBool) := by fun_prop
  have hu : ComputableInPolyTime (fun q : ((List ℕ × List Bool) × ℕ) × ℕ ↦ q.1.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun q : ((List ℕ × List Bool) × ℕ) × ℕ ↦ q.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  exact (bool_and' (unary_eq_bool (listGetDWithInput hbag' hr 0) hu)
    (listGetDWithInput hsel hr false)).of_enc_eq fun _ ↦ rfl

private def cntInBagStepFn (par : List ℕ × List ℕ × ℕ) (a r : ℕ) : ℕ :=
  if par.1.getD r 0 = par.2.2 then par.2.1.getD r 0 else a

private theorem computableInPolyTime_cntInBagStepFn :
    ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ × ℕ) × ℕ) × ℕ ↦ cntInBagStepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encList encUnary) (encPair (encList encUnary) encUnary)) encUnary)
        encUnary)
      encUnary := by
  let encPar := encPair (encList encUnary) (encPair (encList encUnary) encUnary)
  let encIn := encPair (encPair encPar encUnary) encUnary
  have hbag : ComputableInPolyTime (fun q : ((List ℕ × List ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1)
      encIn (encList encUnary) := by fun_prop
  have hcnts : ComputableInPolyTime (fun q : ((List ℕ × List ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2.1)
      encIn (encList encUnary) := by fun_prop
  have hu : ComputableInPolyTime (fun q : ((List ℕ × List ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2.2)
      encIn encUnary := by fun_prop
  have ha : ComputableInPolyTime (fun q : ((List ℕ × List ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2)
      encIn encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun q : ((List ℕ × List ℕ × ℕ) × ℕ) × ℕ ↦ q.2)
      encIn encUnary := by fun_prop
  have hcond := unary_eq_bool (listGetDWithInput hbag hr 0) hu
  have hget := listGetDWithInput hcnts hr 0
  exact (hcond.ite' hget ha).of_enc_eq fun _ ↦ by
    dsimp only [cntInBagStepFn]
    simp only [decide_eq_true_eq]

@[fun_prop]
theorem computableInPolyTime_cntInBag :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ℕ ↦ cntInBag p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) encUnary := by
  let encIn := encPair (encPair (encList encUnary) (encList encUnary)) encUnary
  let encPar := encPair (encList encUnary) (encPair (encList encUnary) encUnary)
  have hpar : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ℕ ↦ (p.1.1, (p.1.2, p.2))) encIn encPar := by fun_prop
  have hbag : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ℕ ↦ p.1.1) encIn (encList encUnary) := by fun_prop
  have hfold := (foldlWith_spec
    (par := fun p : (List ℕ × List ℕ) × ℕ ↦ (p.1.1, (p.1.2, p.2)))
    (step := cntInBagStepFn)
    hpar (range.comp ((length_list encUnary).comp hbag)) (const 0)
    computableInPolyTime_cntInBagStepFn
    (fun p _ a ↦ a = 0 ∨ a ∈ p.1.2)
    (fun _ ↦ Or.inl rfl)
    (fun p _ a r _ ha ↦ by
      dsimp only [cntInBagStepFn]
      split_ifs
      · by_cases hr : r < p.1.2.length
        · right
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
          exact List.getElem_mem hr
        · left; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hr)]
      · exact ha)
    PolyBounded.self
    (fun p _ a _ ha ↦ by
      simp only [encUnary_apply, List.length_replicate]
      rcases ha with rfl | hamem
      · simp
      · have h1 := length_elem_le_encList' encUnary hamem
        simp only [encUnary_apply, List.length_replicate] at h1
        have h2 : (encList encUnary p.1.2).length ≤ (encIn p).length := by enc_len [encIn]
        omega)).1
  exact hfold.of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_adjAt_dp {γ : Type} {encIn : γ ↪ List Bool}
    {adj : γ → List (List Bool)} {i j : γ → ℕ}
    (hadj : ComputableInPolyTime adj encIn (encList (encList encBool)))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x ↦ adjAt (adj x) (i x) (j x)) encIn encBool :=
  (listGetDWithInput (listGetDWithInput hadj hi []) hj false).of_enc_eq fun _ ↦ rfl

private lemma bool_if_not_eq (a b : Bool) : (a == b) = if a = true then b else !b := by
  cases a <;> cases b <;> rfl

private lemma computableInPolyTime_optionToList {α γ : Type} {encA : α ↪ List Bool}
    {encG : γ ↪ List Bool} {f : γ → Option α}
    (hf : ComputableInPolyTime f encG (encOption encA)) :
    ComputableInPolyTime (fun x ↦ match f x with | none => [] | some a => [a])
      encG (encList encA) := by
  have hcons : ComputableInPolyTime (fun q : γ × α ↦ [q.2]) (encPair encG encA) (encList encA) :=
    (cons encA).comp ((snd encG encA).prod (const []))
  exact (hf.optionElimWithInput (body := fun _ a ↦ [a]) (const []) hcons).of_enc_eq fun x ↦ by
    cases f x <;> rfl

private lemma computableInPolyTime_tdMergePair_cond :
    ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × DPState) × DPState ↦
        let k := p.1.1.1.1.1.1
        let adj := p.1.1.1.1.1.2
        let caps := p.1.1.1.1.2
        let bagP := p.1.1.1.2
        let bagC := p.1.1.2
        let stP := p.1.2
        let stC := p.2
        ((List.range bagP.length).all fun rp ↦
          let u := bagP.getD rp 0
          !(bagC.any fun v ↦ decide (v = u)) ||
            (stP.1.2.getD rp false == selInBag bagC stC.1.2 u)) &&
        ((List.range bagC.length).all fun rc ↦
          let w := bagC.getD rc 0
          (bagP.any fun u ↦ decide (u = w)) ||
            decide (stC.2.getD rc 0 +
              ((List.range bagC.length).filter fun r2 ↦
                stC.1.2.getD r2 false && adjAt adj w (bagC.getD r2 0)).length < caps.getD w 0)) &&
        decide (stP.1.1 + stC.1.1 +
          ((List.range bagC.length).filter fun rc ↦
            !(bagP.any fun u ↦ decide (u = bagC.getD rc 0)) && stC.1.2.getD rc false).length ≤ k))
      (encPair (encPair (encPair (encPair (encPair (encPair encUnary
        (encList (encList encBool))) (encList encUnary)) (encList encUnary)) (encList encUnary))
        encDPState) encDPState)
      encBool := by
  let enc0 := encPair encUnary (encList (encList encBool))
  let enc1 := encPair enc0 (encList encUnary)
  let enc2 := encPair enc1 (encList encUnary)
  let enc3 := encPair enc2 (encList encUnary)
  let enc4 := encPair enc3 encDPState
  let encIn := encPair enc4 encDPState
  have h1 := fst enc4 encDPState
  have hstC : ComputableInPolyTime (fun p : (((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × List ℕ) × DPState) × DPState ↦ p.2) encIn encDPState := snd enc4 encDPState
  have hstP : ComputableInPolyTime (fun p : (((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × List ℕ) × DPState) × DPState ↦ p.1.2) encIn encDPState :=
    (snd enc3 encDPState).comp h1
  have hp3 := (fst enc3 encDPState).comp h1
  have hbagC : ComputableInPolyTime (fun p : (((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × List ℕ) × DPState) × DPState ↦ p.1.1.2) encIn (encList encUnary) :=
    (snd enc2 (encList encUnary)).comp hp3
  have hp2 := (fst enc2 (encList encUnary)).comp hp3
  have hbagP : ComputableInPolyTime (fun p : (((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × List ℕ) × DPState) × DPState ↦ p.1.1.1.2) encIn (encList encUnary) :=
    (snd enc1 (encList encUnary)).comp hp2
  have hp1 := (fst enc1 (encList encUnary)).comp hp2
  have hcaps : ComputableInPolyTime (fun p : (((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × List ℕ) × DPState) × DPState ↦ p.1.1.1.1.2) encIn (encList encUnary) :=
    (snd enc0 (encList encUnary)).comp hp1
  have hp0 := (fst enc0 (encList encUnary)).comp hp1
  have hk : ComputableInPolyTime (fun p : (((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × List ℕ) × DPState) × DPState ↦ p.1.1.1.1.1.1) encIn encUnary :=
    (fst encUnary (encList (encList encBool))).comp hp0
  have hadj : ComputableInPolyTime (fun p : (((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × List ℕ) × DPState) × DPState ↦ p.1.1.1.1.1.2)
      encIn (encList (encList encBool)) :=
    (snd encUnary (encList (encList encBool))).comp hp0
  have hagree : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × DPState) × DPState ↦
        (List.range p.1.1.1.2.length).all fun rp ↦
          let u := p.1.1.1.2.getD rp 0
          !(p.1.1.2.any fun v ↦ decide (v = u)) ||
            (p.1.2.1.2.getD rp false == selInBag p.1.1.2 p.2.1.2 u))
      encIn encBool := by
    refine allWithInput (range.comp ((length_list encUnary).comp hbagP)) ?_
    have hq := fst encIn encUnary
    have hrp := snd encIn encUnary
    have hu := listGetDWithInput (hbagP.comp hq) hrp 0
    have hany : ComputableInPolyTime
        (fun q ↦ (q.1.1.1.2.any fun v ↦ decide (v = q.1.1.1.1.2.getD q.2 0)))
        (encPair encIn encUnary) encBool := by
      refine anyWithInput (hbagC.comp hq) ?_
      exact (unary_eq_bool (snd _ _) (hu.comp (fst _ _))).of_enc_eq fun _ ↦ rfl
    have hselP := listGetDWithInput
      ((snd encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp (hstP.comp hq)))
      hrp false
    have hselC := computableInPolyTime_selInBag.comp (((hbagC.comp hq).prod
      ((snd encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp (hstC.comp hq)))).prod
      hu)
    have hbeq := hselP.ite' hselC (bool_not.comp hselC)
    exact (bool_or' (bool_not.comp hany) hbeq).of_enc_eq fun q ↦ by
      simp only [Function.comp_apply]
      exact congrArg encBool
        (congrArg (fun x ↦ (!(q.1.1.1.2.any fun v ↦ decide (v = q.1.1.1.1.2.getD q.2 0))) || x)
          (bool_if_not_eq _ _))
  have hthresh : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × DPState) × DPState ↦
        (List.range p.1.1.2.length).all fun rc ↦
          let w := p.1.1.2.getD rc 0
          (p.1.1.1.2.any fun u ↦ decide (u = w)) ||
            decide (p.2.2.getD rc 0 +
              ((List.range p.1.1.2.length).filter fun r2 ↦
                p.2.1.2.getD r2 false && adjAt p.1.1.1.1.1.2 w (p.1.1.2.getD r2 0)).length <
              p.1.1.1.1.2.getD w 0))
      encIn encBool := by
    refine allWithInput (range.comp ((length_list encUnary).comp hbagC)) ?_
    have hq := fst encIn encUnary
    have hrc := snd encIn encUnary
    have hw := listGetDWithInput (hbagC.comp hq) hrc 0
    have hany : ComputableInPolyTime
        (fun q ↦ (q.1.1.1.1.2.any fun u ↦ decide (u = q.1.1.1.2.getD q.2 0)))
        (encPair encIn encUnary) encBool := by
      refine anyWithInput (hbagP.comp hq) ?_
      exact (unary_eq_bool (snd _ _) (hw.comp (fst _ _))).of_enc_eq fun _ ↦ rfl
    have hcntC := listGetDWithInput ((snd _ (encList encUnary)).comp (hstC.comp hq)) hrc 0
    have hdeg_b : ComputableInPolyTime
        (fun q : ((((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × DPState) ×
            DPState) × ℕ ↦
          ((List.range q.1.1.1.2.length).filter fun r2 ↦
            q.1.2.1.2.getD r2 false &&
              adjAt q.1.1.1.1.1.1.2 (q.1.1.1.2.getD q.2 0) (q.1.1.1.2.getD r2 0)).length)
        (encPair encIn encUnary) encUnary := by
      refine (length_list encUnary).comp (filterWithInput
        (range.comp ((length_list encUnary).comp (hbagC.comp hq))) ?_)
      have hy := fst (encPair encIn encUnary) encUnary
      have hr2 := snd (encPair encIn encUnary) encUnary
      have hsel2 := listGetDWithInput
        ((snd encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp
          (hstC.comp (hq.comp hy))))
        hr2 false
      have hu2 := listGetDWithInput (hbagC.comp (hq.comp hy)) hr2 0
      have hadj2 := computableInPolyTime_adjAt_dp (hadj.comp (hq.comp hy)) (hw.comp hy) hu2
      exact (bool_and' hsel2 hadj2).of_enc_eq fun _ ↦ rfl
    have hsum := unary_add' hcntC hdeg_b
    have hcapw := listGetDWithInput (hcaps.comp hq) hw 0
    exact (bool_or' hany (unary_lt' hsum hcapw)).of_enc_eq fun _ ↦ rfl
  have hforg : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × DPState) × DPState ↦
        ((List.range p.1.1.2.length).filter fun rc ↦
          !(p.1.1.1.2.any fun u ↦ decide (u = p.1.1.2.getD rc 0)) &&
            p.2.1.2.getD rc false).length)
      encIn encUnary := by
    refine (length_list encUnary).comp (filterWithInput
      (range.comp ((length_list encUnary).comp hbagC)) ?_)
    have hq := fst encIn encUnary
    have hrc := snd encIn encUnary
    have hany : ComputableInPolyTime
        (fun q ↦ (q.1.1.1.1.2.any fun u ↦ decide (u = q.1.1.1.2.getD q.2 0)))
        (encPair encIn encUnary) encBool := by
      refine anyWithInput (hbagP.comp hq) ?_
      have hqq := fst (encPair encIn encUnary) encUnary
      have huc := listGetDWithInput (hbagC.comp (hq.comp hqq)) (hrc.comp hqq) 0
      exact (unary_eq_bool (snd _ _) huc).of_enc_eq fun _ ↦ rfl
    have hselC := listGetDWithInput
      ((snd encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp (hstC.comp hq)))
      hrc false
    exact (bool_and' (bool_not.comp hany) hselC).of_enc_eq fun _ ↦ rfl
  have hf1 := (fst encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp hstP)
  have hf2 := (fst encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp hstC)
  have hle := unary_le' (unary_add' (unary_add' hf1 hf2) hforg) hk
  exact (bool_and' (bool_and' hagree hthresh) hle).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_tdMergePair :
    ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × DPState) × DPState ↦
        tdMergePair p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encUnary
        (encList (encList encBool))) (encList encUnary)) (encList encUnary)) (encList encUnary))
        encDPState) encDPState)
      (encOption encDPState) := by
  let encIn := encPair (encPair (encPair (encPair (encPair (encPair encUnary
    (encList (encList encBool))) (encList encUnary)) (encList encUnary)) (encList encUnary))
    encDPState) encDPState
  have hadj : ComputableInPolyTime (fun p : (((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × List ℕ) × DPState) × DPState ↦ p.1.1.1.1.1.2)
      encIn (encList (encList encBool)) := by fun_prop
  have hbagP : ComputableInPolyTime (fun p : (((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × List ℕ) × DPState) × DPState ↦ p.1.1.1.2)
      encIn (encList encUnary) := by fun_prop
  have hbagC : ComputableInPolyTime (fun p : (((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × List ℕ) × DPState) × DPState ↦ p.1.1.2)
      encIn (encList encUnary) := by fun_prop
  have hstP : ComputableInPolyTime (fun p : (((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × List ℕ) × DPState) × DPState ↦ p.1.2) encIn encDPState := by fun_prop
  have hstC : ComputableInPolyTime (fun p : (((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × List ℕ) × DPState) × DPState ↦ p.2) encIn encDPState := by fun_prop
  have hforg : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × DPState) × DPState ↦
        ((List.range p.1.1.2.length).filter fun rc ↦
          !(p.1.1.1.2.any fun u ↦ decide (u = p.1.1.2.getD rc 0)) &&
            p.2.1.2.getD rc false).length)
      encIn encUnary := by
    refine (length_list encUnary).comp (filterWithInput
      (range.comp ((length_list encUnary).comp hbagC)) ?_)
    have hq := fst encIn encUnary
    have hrc := snd encIn encUnary
    have hany : ComputableInPolyTime
        (fun q ↦ (q.1.1.1.1.2.any fun u ↦ decide (u = q.1.1.1.2.getD q.2 0)))
        (encPair encIn encUnary) encBool := by
      refine anyWithInput (hbagP.comp hq) ?_
      have hqq := fst (encPair encIn encUnary) encUnary
      have huc := listGetDWithInput (hbagC.comp (hq.comp hqq)) (hrc.comp hqq) 0
      exact (unary_eq_bool (snd _ _) huc).of_enc_eq fun _ ↦ rfl
    have hselC := listGetDWithInput
      ((snd encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp (hstC.comp hq)))
      hrc false
    exact (bool_and' (bool_not.comp hany) hselC).of_enc_eq fun _ ↦ rfl
  have hf1 := (fst encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp hstP)
  have hf2 := (fst encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp hstC)
  have hnewFCnt := unary_add' (unary_add' hf1 hf2) hforg
  have hselP_vec := (snd encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp hstP)
  have hnewCnts : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × DPState) × DPState ↦
        (List.range p.1.1.1.2.length).map fun rp ↦
          let u := p.1.1.1.2.getD rp 0
          let fromC := if p.1.1.2.any fun v ↦ decide (v = u) then
            cntInBag p.1.1.2 p.2.2 u +
              ((List.range p.1.1.2.length).filter fun rc ↦
                !(p.1.1.1.2.any fun v ↦ decide (v = p.1.1.2.getD rc 0)) &&
                  p.2.1.2.getD rc false && adjAt p.1.1.1.1.1.2 u (p.1.1.2.getD rc 0)).length
          else 0
          p.1.2.2.getD rp 0 + fromC)
      encIn (encList encUnary) := by
    refine mapWithInput (range.comp ((length_list encUnary).comp hbagP)) ?_
    have hq := fst encIn encUnary
    have hrp := snd encIn encUnary
    have hu := listGetDWithInput (hbagP.comp hq) hrp 0
    have hpc := listGetDWithInput ((snd _ (encList encUnary)).comp (hstP.comp hq)) hrp 0
    have hany : ComputableInPolyTime
        (fun q ↦ (q.1.1.1.2.any fun v ↦ decide (v = q.1.1.1.1.2.getD q.2 0)))
        (encPair encIn encUnary) encBool := by
      refine anyWithInput (hbagC.comp hq) ?_
      exact (unary_eq_bool (snd _ _) (hu.comp (fst _ _))).of_enc_eq fun _ ↦ rfl
    have hcntC := computableInPolyTime_cntInBag.comp
      (((hbagC.comp hq).prod ((snd _ (encList encUnary)).comp (hstC.comp hq))).prod hu)
    have haddForg : ComputableInPolyTime
        (fun q : ((((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × DPState) ×
            DPState) × ℕ ↦
          ((List.range q.1.1.1.2.length).filter fun rc ↦
            !(q.1.1.1.1.2.any fun v ↦ decide (v = q.1.1.1.2.getD rc 0)) &&
              q.1.2.1.2.getD rc false &&
              adjAt q.1.1.1.1.1.1.2 (q.1.1.1.1.2.getD q.2 0) (q.1.1.1.2.getD rc 0)).length)
        (encPair encIn encUnary) encUnary := by
      refine (length_list encUnary).comp (filterWithInput
        (range.comp ((length_list encUnary).comp (hbagC.comp hq))) ?_)
      have hy := fst (encPair encIn encUnary) encUnary
      have hrc := snd (encPair encIn encUnary) encUnary
      have hvc := listGetDWithInput (hbagC.comp (hq.comp hy)) hrc 0
      have hany2 : ComputableInPolyTime
          (fun y ↦ (y.1.1.1.1.1.2.any fun v ↦ decide (v = y.1.1.1.1.2.getD y.2 0)))
          (encPair (encPair encIn encUnary) encUnary) encBool := by
        refine anyWithInput (hbagP.comp (hq.comp hy)) ?_
        exact (unary_eq_bool (snd _ _) (hvc.comp (fst _ _))).of_enc_eq fun _ ↦ rfl
      have hsel2 := listGetDWithInput
        ((snd encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp
          (hstC.comp (hq.comp hy))))
        hrc false
      have hadj2 := computableInPolyTime_adjAt_dp (hadj.comp (hq.comp hy)) (hu.comp hy) hvc
      exact (bool_and' (bool_and' (bool_not.comp hany2) hsel2) hadj2).of_enc_eq fun _ ↦ rfl
    have hfromC := hany.ite' (unary_add' hcntC haddForg) (const 0)
    exact (unary_add' hpc hfromC).of_enc_eq fun _ ↦ rfl
  have hsome : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × DPState) × DPState ↦
        some ((p.1.2.1.1 + p.2.1.1 +
          ((List.range p.1.1.2.length).filter fun rc ↦
            !(p.1.1.1.2.any fun u ↦ decide (u = p.1.1.2.getD rc 0)) &&
              p.2.1.2.getD rc false).length,
          p.1.2.1.2),
          (List.range p.1.1.1.2.length).map fun rp ↦
            let u := p.1.1.1.2.getD rp 0
            let fromC := if p.1.1.2.any fun v ↦ decide (v = u) then
              cntInBag p.1.1.2 p.2.2 u +
                ((List.range p.1.1.2.length).filter fun rc ↦
                  !(p.1.1.1.2.any fun v ↦ decide (v = p.1.1.2.getD rc 0)) &&
                    p.2.1.2.getD rc false && adjAt p.1.1.1.1.1.2 u (p.1.1.2.getD rc 0)).length
            else 0
            p.1.2.2.getD rp 0 + fromC))
      encIn (encOption encDPState) :=
    (optionSome encDPState).comp ((hnewFCnt.prod hselP_vec).prod hnewCnts)
  exact ((computableInPolyTime_tdMergePair_cond).ite' hsome (const none)).of_enc_eq fun _ ↦ by
    rw [tdMergePair_def]

private theorem computableInPolyTime_dpEraseDups :
    ComputableInPolyTime
      (fun l : List DPState ↦ l.eraseDupsBy (fun a b ↦ decide (a = b)))
      (encList encDPState) (encList encDPState) := by
  have hstep : ComputableInPolyTime
      (fun p : List DPState × DPState ↦ dpDedupRevStep p.1 p.2)
      (encPair (encList encDPState) encDPState) (encList encDPState) := by
    have hbs := fst (encList encDPState) encDPState
    have ha := snd (encList encDPState) encDPState
    have hany : ComputableInPolyTime
        (fun p : List DPState × DPState ↦ p.1.any fun b ↦ decide (b = p.2))
        (encPair (encList encDPState) encDPState) encBool := by
      refine anyWithInput hbs ?_
      exact (decide_eq' (snd (encPair (encList encDPState) encDPState) encDPState)
        (ha.comp (fst (encPair (encList encDPState) encDPState) encDPState))).of_enc_eq fun _ ↦
          by simp only [encBool_apply, Function.comp_apply]
    have hcons := (cons encDPState).comp (ha.prod hbs)
    exact (hany.ite' hbs hcons).of_enc_eq fun _ ↦ rfl
  have hfold := (foldl_spec
    (id' (encIn := encList encDPState))
    (const (encOut := encList encDPState) [])
    hstep
    (fun _ consumed acc ↦ List.Sublist acc consumed.reverse)
    (fun _ ↦ by simp)
    (fun _ consumed acc a _ hsub ↦ by
      rw [dpDedupRevStep_def]
      rw [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      split_ifs
      · exact hsub.trans (List.sublist_cons_self _ _)
      · exact List.Sublist.cons_cons _ hsub)
    PolyBounded.self
    (fun _ consumed acc hpref hsub ↦ by
      have h1 := length_encList_sublist encDPState hsub
      have h2 := length_encList_sublist encDPState hpref.sublist
      have h3 : (encList encDPState consumed.reverse).length =
        (encList encDPState consumed).length := by
        simp only [length_encList, List.map_reverse, List.sum_reverse]
      omega)).1
  have hrev := (listReverse encDPState).comp hfold
  exact hrev.of_enc_eq fun l ↦ congrArg (encList encDPState) (dpEraseDups_eq_foldl l)

@[fun_prop]
theorem computableInPolyTime_tdMergeChild :
    ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × ℕ) ×
          (List DPState × List DPState) ↦
        tdMergeChild p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2
          p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encUnary
        (encList (encList encBool))) (encList encUnary)) (encList encUnary)) (encList encUnary))
        encUnary) (encPair (encList encDPState) (encList encDPState)))
      (encList encDPState) := by
  simp only [tdMergeChild_def]
  let encPar4 := encPair (encPair (encPair (encPair encUnary (encList (encList encBool)))
    (encList encUnary)) (encList encUnary)) (encList encUnary)
  let encPar := encPair encPar4 encUnary
  let encTbls := encPair (encList encDPState) (encList encDPState)
  let encIn := encPair encPar encTbls
  have hbud : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × ℕ) ×
          (List DPState × List DPState) ↦ p.1.2)
      encIn encUnary := (snd encPar4 encUnary).comp (fst encPar encTbls)
  have htblP : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × ℕ) ×
          (List DPState × List DPState) ↦ p.2.1)
      encIn (encList encDPState) := (fst (encList encDPState) (encList encDPState)).comp
        (snd encPar encTbls)
  have hraw : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × ℕ) ×
          (List DPState × List DPState) ↦
        p.2.1.flatMap fun stP ↦
          p.2.2.flatMap fun stC ↦
            match tdMergePair p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 stP stC with
            | none => []
            | some st => [st])
      encIn (encList encDPState) := by
    refine flatMapWithInput htblP ?_
    let encQ := encPair encIn encDPState
    have htblC : ComputableInPolyTime
        (fun q : ((((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × ℕ) ×
            (List DPState × List DPState)) × DPState ↦ q.1.2.2)
        encQ (encList encDPState) :=
      (snd (encList encDPState) (encList encDPState)).comp
        ((snd encPar encTbls).comp (fst encIn encDPState))
    refine flatMapWithInput htblC ?_
    let encY := encPair encQ encDPState
    have hq_in : ComputableInPolyTime _ encY encIn :=
      (fst encIn encDPState).comp (fst encQ encDPState)
    have hp1 : ComputableInPolyTime
        (fun y : (((((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × ℕ) ×
            (List DPState × List DPState)) × DPState) × DPState ↦ y.1.1.1.1)
        encY encPar4 := (fst encPar4 encUnary).comp ((fst encPar encTbls).comp hq_in)
    have hstP : ComputableInPolyTime
        (fun y : (((((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × ℕ) ×
            (List DPState × List DPState)) × DPState) × DPState ↦ y.1.2)
        encY encDPState := (snd encIn encDPState).comp (fst encQ encDPState)
    have hstC : ComputableInPolyTime
        (fun y : (((((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × List ℕ) × ℕ) ×
            (List DPState × List DPState)) × DPState) × DPState ↦ y.2)
        encY encDPState := snd encQ encDPState
    exact (computableInPolyTime_optionToList
      (computableInPolyTime_tdMergePair.comp ((hp1.prod hstP).prod hstC))).of_enc_eq fun x ↦ by
        simp only [Function.comp_apply]
        cases tdMergePair x.1.1.1.1.1.1.1.1 x.1.1.1.1.1.1.1.2 x.1.1.1.1.1.1.2
          x.1.1.1.1.1.2 x.1.1.1.1.2 x.1.2 x.2 <;> rfl
  exact (listTakeWithInput (computableInPolyTime_dpEraseDups.comp hraw) hbud).of_enc_eq fun _ ↦ rfl

private def tdChildMergeStepFn
    (par : (((((ℕ × List (List Bool)) × List ℕ) × List ℕ) × (ℕ × List (List Bool × ℕ))) × ℕ) ×
      List (List DPState))
    (cur : List DPState) (c : ℕ) : List DPState :=
  tdMergeChild par.1.1.1.1.1.1 par.1.1.1.1.1.2 par.1.1.1.1.2 par.1.1.1.2
    (bagVerts par.1.1.2.1 (par.1.1.2.2.getD c ([], 0)).1)
    par.1.2 cur (par.2.getD c [])

private theorem computableInPolyTime_tdChildMergeStepFn :
    ComputableInPolyTime
      (fun q : (((((((ℕ × List (List Bool)) × List ℕ) × List ℕ) ×
          (ℕ × List (List Bool × ℕ))) × ℕ) × List (List DPState)) × List DPState) × ℕ ↦
        tdChildMergeStepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair encUnary
        (encList (encList encBool))) (encList encUnary)) (encList encUnary))
        (encPair encUnary (encList (encPair (encList encBool) encUnary)))) encUnary)
        (encList (encList encDPState))) (encList encDPState)) encUnary)
      (encList encDPState) := by
  let encNode := encPair (encList encBool) encUnary
  let encPar := encPair (encPair (encPair (encPair (encPair (encPair encUnary
    (encList (encList encBool))) (encList encUnary)) (encList encUnary))
    (encPair encUnary (encList encNode))) encUnary) (encList (encList encDPState))
  let encIn := encPair (encPair encPar (encList encDPState)) encUnary
  have hk : ComputableInPolyTime (fun q : (((((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × (ℕ × List (List Bool × ℕ))) × ℕ) × List (List DPState)) × List DPState) × ℕ ↦
      q.1.1.1.1.1.1.1.1) encIn encUnary := by fun_prop
  have hadj : ComputableInPolyTime (fun q : (((((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × (ℕ × List (List Bool × ℕ))) × ℕ) × List (List DPState)) × List DPState) × ℕ ↦
      q.1.1.1.1.1.1.1.2) encIn (encList (encList encBool)) := by fun_prop
  have hcaps : ComputableInPolyTime (fun q : (((((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × (ℕ × List (List Bool × ℕ))) × ℕ) × List (List DPState)) × List DPState) × ℕ ↦
      q.1.1.1.1.1.1.2) encIn (encList encUnary) := by fun_prop
  have hbagP : ComputableInPolyTime (fun q : (((((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × (ℕ × List (List Bool × ℕ))) × ℕ) × List (List DPState)) × List DPState) × ℕ ↦
      q.1.1.1.1.1.2) encIn (encList encUnary) := by fun_prop
  have hm : ComputableInPolyTime (fun q : (((((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × (ℕ × List (List Bool × ℕ))) × ℕ) × List (List DPState)) × List DPState) × ℕ ↦
      q.1.1.1.1.2.1) encIn encUnary := by fun_prop
  have hnodes : ComputableInPolyTime (fun q : (((((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × (ℕ × List (List Bool × ℕ))) × ℕ) × List (List DPState)) × List DPState) × ℕ ↦
      q.1.1.1.1.2.2) encIn (encList encNode) := by fun_prop
  have hbud : ComputableInPolyTime (fun q : (((((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × (ℕ × List (List Bool × ℕ))) × ℕ) × List (List DPState)) × List DPState) × ℕ ↦
      q.1.1.1.2) encIn encUnary := by fun_prop
  have htbls : ComputableInPolyTime (fun q : (((((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × (ℕ × List (List Bool × ℕ))) × ℕ) × List (List DPState)) × List DPState) × ℕ ↦
      q.1.1.2) encIn (encList (encList encDPState)) := by fun_prop
  have hcur : ComputableInPolyTime (fun q : (((((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × (ℕ × List (List Bool × ℕ))) × ℕ) × List (List DPState)) × List DPState) × ℕ ↦
      q.1.2) encIn (encList encDPState) := by fun_prop
  have hc : ComputableInPolyTime (fun q : (((((((ℕ × List (List Bool)) × List ℕ) ×
      List ℕ) × (ℕ × List (List Bool × ℕ))) × ℕ) × List (List DPState)) × List DPState) × ℕ ↦
      q.2) encIn encUnary := by fun_prop
  have hndc := listGetDWithInput hnodes hc ([], 0)
  have hbagC := computableInPolyTime_bagVerts.comp
    (hm.prod ((fst (encList encBool) encUnary).comp hndc))
  have htblC := listGetDWithInput htbls hc []
  exact (computableInPolyTime_tdMergeChild.comp
    ((((((hk.prod hadj).prod hcaps).prod hbagP).prod hbagC).prod hbud).prod
      (hcur.prod htblC))).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_tdProcessNode :
    ComputableInPolyTime
      (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List ℕ) ×
          List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
        tdProcessNode p.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2
          p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary)
        (encList (encList encBool))) (encList encBool)) (encList encUnary))
        (encList (encPair (encList encBool) encUnary))) encUnary)
        (encList (encList encDPState))) encUnary)
      (encList (encList encDPState)) := by
  let encNode := encPair (encList encBool) encUnary
  let encIn := encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair encUnary
    encUnary) (encList (encList encBool))) (encList encBool)) (encList encUnary))
    (encList encNode)) encUnary) (encList (encList encDPState))) encUnary
  have hm : ComputableInPolyTime (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) ×
      List ℕ) × List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
      p.1.1.1.1.1.1.1.1) encIn encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) ×
      List ℕ) × List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
      p.1.1.1.1.1.1.1.2) encIn encUnary := by fun_prop
  have hadj : ComputableInPolyTime (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) ×
      List ℕ) × List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
      p.1.1.1.1.1.1.2) encIn (encList (encList encBool)) := by fun_prop
  have hall : ComputableInPolyTime (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) ×
      List ℕ) × List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
      p.1.1.1.1.1.2) encIn (encList encBool) := by fun_prop
  have hcaps : ComputableInPolyTime (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) ×
      List ℕ) × List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
      p.1.1.1.1.2) encIn (encList encUnary) := by fun_prop
  have hnodes : ComputableInPolyTime (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) ×
      List ℕ) × List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
      p.1.1.1.2) encIn (encList encNode) := by fun_prop
  have hbud : ComputableInPolyTime (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) ×
      List ℕ) × List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
      p.1.1.2) encIn encUnary := by fun_prop
  have htbls : ComputableInPolyTime (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) ×
      List ℕ) × List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
      p.1.2) encIn (encList (encList encDPState)) := by fun_prop
  have hi : ComputableInPolyTime (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) ×
      List ℕ) × List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
      p.2) encIn encUnary := by fun_prop
  have hbagP := computableInPolyTime_bagVerts.comp
    (hm.prod ((fst (encList encBool) encUnary).comp (listGetDWithInput hnodes hi ([], 0))))
  have hinit := computableInPolyTime_tdDPInit.comp ((hall.prod hbagP).prod hbud)
  have hkids : ComputableInPolyTime
      (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List ℕ) ×
          List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
        (List.range p.1.1.1.2.length).filter fun c ↦
          0 < c && decide ((p.1.1.1.2.getD c ([], 0)).2 = p.2))
      encIn (encList encUnary) := by
    refine filterWithInput (range.comp ((length_list encNode).comp hnodes)) ?_
    have hq := fst encIn encUnary
    have hc := snd encIn encUnary
    have hpos := unary_lt' (const 0) hc
    have hpar := (snd (encList encBool) encUnary).comp (listGetDWithInput (hnodes.comp hq) hc ([],
      0))
    exact (bool_and' hpos (unary_eq_bool hpar (hi.comp hq))).of_enc_eq fun _ ↦ rfl
  let encPar := encPair (encPair (encPair (encPair (encPair (encPair encUnary
    (encList (encList encBool))) (encList encUnary)) (encList encUnary))
    (encPair encUnary (encList encNode))) encUnary) (encList (encList encDPState))
  have hpar : ComputableInPolyTime
      (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List ℕ) ×
          List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
        ((((((p.1.1.1.1.1.1.1.2, p.1.1.1.1.1.1.2), p.1.1.1.1.2),
          bagVerts p.1.1.1.1.1.1.1.1 (p.1.1.1.2.getD p.2 ([], 0)).1),
          (p.1.1.1.1.1.1.1.1, p.1.1.1.2)), p.1.1.2), p.1.2))
      encIn encPar :=
    ((((((hk.prod hadj).prod hcaps).prod hbagP).prod (hm.prod hnodes)).prod hbud).prod htbls)
  have hS : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ (encIn p).length) := PolyBounded.self
  have hbound : PolyBounded (fun p ↦ (encIn p).length)
      (fun p ↦ 200 * ((encIn p).length + 1) ^ 4) :=
    (PolyBounded.const 200).mul ((hS.add (PolyBounded.const 1)).pow 4)
  have hfold := (foldlWith_spec
    (par := fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List ℕ) ×
        List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
      ((((((p.1.1.1.1.1.1.1.2, p.1.1.1.1.1.1.2), p.1.1.1.1.2),
        bagVerts p.1.1.1.1.1.1.1.1 (p.1.1.1.2.getD p.2 ([], 0)).1),
        (p.1.1.1.1.1.1.1.1, p.1.1.1.2)), p.1.1.2), p.1.2))
    (step := tdChildMergeStepFn)
    hpar hkids hinit computableInPolyTime_tdChildMergeStepFn
    (fun p consumed cur ↦
      let m := p.1.1.1.1.1.1.1.1
      let k := p.1.1.1.1.1.1.1.2
      let dpBudget := p.1.1.2
      cur.length ≤ max dpBudget 1 ∧
      ∀ st ∈ cur, st.1.1 ≤ k ∧ st.1.2.length ≤ m ∧ st.2.length ≤ m ∧
        ∀ x ∈ st.2, x ≤ consumed.length * ((encIn p).length + m))
    (fun p ↦ by
      dsimp only [Function.comp_apply]
      rw [tdDPInit_def]
      refine ⟨by simp only [List.length_map]; exact allAllowedMasks_length_le _ _ _,
        fun st hst ↦ ?_⟩
      simp only [List.mem_map] at hst
      obtain ⟨sel, hsel, rfl⟩ := hst
      refine ⟨Nat.zero_le _, ?_, by simp [bagVerts_length_le], fun x hx ↦ ?_⟩
      · exact (validDPState_allAllowedMasks sel hsel).trans_le (bagVerts_length_le _ _)
      · rw [List.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; exact Nat.zero_le _)
    (fun p consumed cur c _ ⟨_, hcur⟩ ↦ by
      dsimp only [tdChildMergeStepFn]
      have hC_bd : ∀ st ∈ p.1.2.getD c [], ∀ x ∈ st.2, x ≤ (encIn p).length := by
        intro st hst x hx
        have hst_mem : ∃ tbl ∈ p.1.2, st ∈ tbl := by
          by_cases hc : c < p.1.2.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at hst
            exact ⟨_, List.getElem_mem hc, hst⟩
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hc)] at hst
        obtain ⟨tbl, htbl, hst_tbl⟩ := hst_mem
        have h1 : x = (encUnary x).length := by simp
        have h2 := length_elem_le_encList' encUnary hx
        have h3 : (encList encUnary st.2).length ≤ (encDPState st).length := by
          dsimp only [encDPState]; rw [length_encPair]; omega
        have h4 := length_elem_le_encList' encDPState hst_tbl
        have h5 := length_elem_le_encList' (encList encDPState) htbl
        have h6 : (encList (encList encDPState) p.1.2).length ≤ (encIn p).length := by
          dsimp only [encIn]
          simp only [length_encPair]
          omega
        omega
      have hres := tdMergeChild_bounds
        (bagVerts_length_le p.1.1.1.1.1.1.1.1 (p.1.1.1.2.getD p.2 ([], 0)).1)
        (bagVerts_length_le p.1.1.1.1.1.1.1.1 (p.1.1.1.2.getD c ([], 0)).1)
        hcur hC_bd (k := p.1.1.1.1.1.1.1.2) (adj := p.1.1.1.1.1.1.2) (caps := p.1.1.1.1.2)
        (dpBudget := p.1.1.2)
      refine ⟨hres.1, fun st hst ↦ ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hres.2.2 st hst
      refine ⟨h1, h2, h3, fun x hx ↦ ?_⟩
      have hadd := h4 x hx
      rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega)
    hbound
    (fun p consumed cur hpref ⟨hlen, hcur⟩ ↦ by
      set L := (encIn p).length
      have hm_le : p.1.1.1.1.1.1.1.1 ≤ L := by
        dsimp only [L, encIn]
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hk_le : p.1.1.1.1.1.1.1.2 ≤ L := by
        dsimp only [L, encIn]
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hbud_le : p.1.1.2 ≤ L := by
        dsimp only [L, encIn]
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hnodes_len : p.1.1.1.2.length ≤ L := by
        have h1 := SizedListEncoding.length_le (encA := encNode) (encL := encList encNode)
          p.1.1.1.2
        have h2 : (encList encNode p.1.1.1.2).length ≤ L := by
          dsimp only [L, encIn]
          simp only [length_encPair]
          omega
        omega
      have hkids_len : ((List.range p.1.1.1.2.length).filter fun c ↦
          0 < c && decide ((p.1.1.1.2.getD c ([], 0)).2 = p.2)).length ≤ L :=
        ((List.length_filter_le _ _).trans_eq List.length_range).trans hnodes_len
      have hcons_le : consumed.length ≤ L := hpref.length_le.trans hkids_len
      have hC_bd : consumed.length * (L + p.1.1.1.1.1.1.1.1) ≤ 2 * L ^ 2 := by
        have h1 : consumed.length * (L + p.1.1.1.1.1.1.1.1) ≤ L * (L + L) :=
          Nat.mul_le_mul hcons_le (by omega)
        nlinarith
      have heach : ∀ st ∈ cur, (encDPState st).length ≤
          2 * (2 * L + 4 * L + 4) + 2 + ((2 * (2 * L ^ 2) + 2) * L + 2) := by
        intro st hst
        obtain ⟨h1, h2, h3, h4⟩ := hcur st hst
        exact length_encDPState_bd st (h1.trans hk_le) (h2.trans hm_le) (h3.trans hm_le)
          fun x hx ↦ (h4 x hx).trans hC_bd
      have hcur_le : cur.length ≤ L + 1 := hlen.trans (by omega)
      have heach_le : ∀ st ∈ cur, (encDPState st).length ≤ 20 * (L + 1) ^ 3 :=
        fun st hst ↦ (heach st hst).trans (by nlinarith)
      have hfin := length_encList_le_of_bd encDPState cur _ heach_le
      have hfin2 : (2 * (20 * (L + 1) ^ 3) + 2) * cur.length + 2 ≤
          (2 * (20 * (L + 1) ^ 3) + 2) * (L + 1) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hcur_le) 2
      have hpow3 : (L + 1) ^ 3 ≥ 1 := Nat.one_le_pow 3 (L + 1) (Nat.succ_pos L)
      nlinarith)).1
  have hmap : ComputableInPolyTime
      (fun p : ((((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List ℕ) ×
          List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ) ↦
        (List.range p.1.2.length).map fun j ↦
          if j = p.2 then
            ((List.range p.1.1.1.2.length).filter fun c ↦
              0 < c && decide ((p.1.1.1.2.getD c ([], 0)).2 = p.2)).foldl
              (tdChildMergeStepFn ((((((p.1.1.1.1.1.1.1.2, p.1.1.1.1.1.1.2), p.1.1.1.1.2),
                bagVerts p.1.1.1.1.1.1.1.1 (p.1.1.1.2.getD p.2 ([], 0)).1),
                (p.1.1.1.1.1.1.1.1, p.1.1.1.2)), p.1.1.2), p.1.2))
              (tdDPInit p.1.1.1.1.1.2
                (bagVerts p.1.1.1.1.1.1.1.1 (p.1.1.1.2.getD p.2 ([], 0)).1) p.1.1.2)
          else p.1.2.getD j [])
      encIn (encList (encList encDPState)) := by
    refine mapWithInput (range.comp ((length_list (encList encDPState)).comp htbls)) ?_
    have hq := fst encIn encUnary
    have hj := snd encIn encUnary
    have heq := unary_eq_bool hj (hi.comp hq)
    have hget := listGetDWithInput (htbls.comp hq) hj []
    exact (heq.ite' (hfold.comp hq) hget).of_enc_eq fun _ ↦ by
      simp only [Function.comp_apply, decide_eq_true_eq]
  exact hmap.of_enc_eq fun _ ↦ rfl

private def tdProcessStepFn
    (par : ((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List ℕ) ×
      List (List Bool × ℕ)) × ℕ))
    (tables : List (List DPState)) (i : ℕ) : List (List DPState) :=
  tdProcessNode par.1.1.1.1.1.1 par.1.1.1.1.1.2 par.1.1.1.1.2 par.1.1.1.2
    par.1.1.2 par.1.2 par.2 tables i

private theorem computableInPolyTime_tdProcessStepFn :
    ComputableInPolyTime
      (fun q : (((((((ℕ × ℕ) × List (List Bool)) × List Bool) × List ℕ) ×
          List (List Bool × ℕ)) × ℕ) × List (List DPState)) × ℕ ↦
        tdProcessStepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary)
        (encList (encList encBool))) (encList encBool)) (encList encUnary))
        (encList (encPair (encList encBool) encUnary))) encUnary)
        (encList (encList encDPState))) encUnary)
      (encList (encList encDPState)) :=
  computableInPolyTime_tdProcessNode.of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem computableInPolyTime_solveTDHarmless :
    ComputableInPolyTime
      (fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) × ℕ) ×
          List (List Bool × ℕ)) × ℕ) ↦
        solveTDHarmless p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair encUnary (encList (encList encBool)))
        (encList encBool)) (encList encUnary)) encUnary)
        (encList (encPair (encList encBool) encUnary))) encUnary)
      encBool := by
  let encNode := encPair (encList encBool) encUnary
  let encIn := encPair (encPair (encPair (encPair (encPair (encPair encUnary
    (encList (encList encBool))) (encList encBool)) (encList encUnary)) encUnary)
    (encList encNode)) encUnary
  let encPar := encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary)
    (encList (encList encBool))) (encList encBool)) (encList encUnary))
    (encList encNode)) encUnary
  have hm : ComputableInPolyTime (fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) ×
      ℕ) × List (List Bool × ℕ)) × ℕ) ↦ p.1.1.1.1.1.1) encIn encUnary := by fun_prop
  have hadj : ComputableInPolyTime (fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) ×
      ℕ) × List (List Bool × ℕ)) × ℕ) ↦ p.1.1.1.1.1.2)
      encIn (encList (encList encBool)) := by fun_prop
  have hall : ComputableInPolyTime (fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) ×
      ℕ) × List (List Bool × ℕ)) × ℕ) ↦ p.1.1.1.1.2) encIn (encList encBool) := by fun_prop
  have hcaps : ComputableInPolyTime (fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) ×
      ℕ) × List (List Bool × ℕ)) × ℕ) ↦ p.1.1.1.2) encIn (encList encUnary) := by fun_prop
  have hk : ComputableInPolyTime (fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) ×
      ℕ) × List (List Bool × ℕ)) × ℕ) ↦ p.1.1.2) encIn encUnary := by fun_prop
  have hnodes : ComputableInPolyTime (fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) ×
      ℕ) × List (List Bool × ℕ)) × ℕ) ↦ p.1.2) encIn (encList encNode) := by fun_prop
  have hbud : ComputableInPolyTime (fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) ×
      ℕ) × List (List Bool × ℕ)) × ℕ) ↦ p.2) encIn encUnary := by fun_prop
  have hpar : ComputableInPolyTime
      (fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) × ℕ) ×
          List (List Bool × ℕ)) × ℕ) ↦
        ((((((p.1.1.1.1.1.1, p.1.1.2), p.1.1.1.1.1.2), p.1.1.1.1.2), p.1.1.1.2), p.1.2), p.2))
      encIn encPar :=
    ((((((hm.prod hk).prod hadj).prod hall).prod hcaps).prod hnodes).prod hbud)
  have horder : ComputableInPolyTime
      (fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) × ℕ) ×
          List (List Bool × ℕ)) × ℕ) ↦ (List.range p.1.2.length).reverse)
      encIn (encList encUnary) :=
    (listReverse encUnary).comp (range.comp ((length_list encNode).comp hnodes))
  have hinit : ComputableInPolyTime
      (fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) × ℕ) ×
          List (List Bool × ℕ)) × ℕ) ↦ List.replicate p.1.2.length ([] : List DPState))
      encIn (encList (encList encDPState)) :=
    replicate ((length_list encNode).comp hnodes) (const [])
  have hS : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ (encIn p).length) := PolyBounded.self
  have hbound : PolyBounded (fun p ↦ (encIn p).length)
      (fun p ↦ 200 * ((encIn p).length + 1) ^ 5) :=
    (PolyBounded.const 200).mul ((hS.add (PolyBounded.const 1)).pow 5)
  let Inv := fun (p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) × ℕ) ×
      List (List Bool × ℕ)) × ℕ)) (consumed : List ℕ) (tables : List (List DPState)) ↦
    let m := p.1.1.1.1.1.1
    let k := p.1.1.2
    let nodes := p.1.2
    let dpBudget := p.2
    tables.length = nodes.length ∧
    ∀ j : ℕ,
      (j < nodes.length - consumed.length → tables.getD j [] = []) ∧
      (tables.getD j []).length ≤ max dpBudget 1 ∧
      ∀ st ∈ tables.getD j [],
        st.1.1 ≤ k ∧ st.1.2.length ≤ m ∧ st.2.length ≤ m ∧
        ∀ x ∈ st.2, x ≤ (nodeSubWeight nodes j - 1) * m
  have hfold := (foldlWith_spec
    (par := fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) × ℕ) ×
        List (List Bool × ℕ)) × ℕ) ↦
      ((((((p.1.1.1.1.1.1, p.1.1.2), p.1.1.1.1.1.2), p.1.1.1.1.2), p.1.1.1.2), p.1.2), p.2))
    (step := tdProcessStepFn)
    hpar horder hinit computableInPolyTime_tdProcessStepFn
    Inv
    (fun p ↦ by
      have hnil_j : ∀ j : ℕ, (List.replicate p.1.2.length ([] : List DPState)).getD j [] = [] := by
        intro j
        by_cases hj_lt : j < p.1.2.length <;> simp [List.getD_eq_getElem?_getD, hj_lt]
      refine ⟨List.length_replicate, fun j ↦ ⟨fun _ ↦ hnil_j j, ?_, fun st hst ↦ ?_⟩⟩
      · rw [hnil_j j]; simp
      · rw [hnil_j j] at hst; simp at hst)
    (fun p consumed tables i ha ⟨htlen, hinv⟩ ↦ by
      obtain ⟨tail, hsplit⟩ := ha
      have hi_val : i = p.1.2.length - 1 - consumed.length ∧ i < p.1.2.length ∧
          consumed.length < p.1.2.length := by
        have hlen_sum : (consumed ++ [i] ++ tail).length =
          (List.range p.1.2.length).reverse.length :=
          congrArg List.length hsplit
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse,
          List.length_range] at hlen_sum
        have hlt_c : consumed.length < p.1.2.length := by omega
        have hget : ((List.range p.1.2.length).reverse)[consumed.length]'(by simp [hlt_c]) = i := by
          simp_rw [← hsplit]
          simp [List.append_assoc]
        rw [List.getElem_reverse] at hget
        simp only [List.length_range, List.getElem_range] at hget
        exact ⟨by omega, by omega, hlt_c⟩
      obtain ⟨hi_eq, hi_lt, hlt_c⟩ := hi_val
      let m := p.1.1.1.1.1.1
      let adj := p.1.1.1.1.1.2
      let allowed := p.1.1.1.1.2
      let caps := p.1.1.1.2
      let k := p.1.1.2
      let nodes := p.1.2
      let dpBudget := p.2
      let bagP := bagVerts m (nodes.getD i ([], 0)).1
      let kids := (List.range nodes.length).filter fun c ↦
        0 < c && decide ((nodes.getD c ([], 0)).2 = i)
      let step := fun cur c ↦ tdMergeChild k adj caps bagP
        (bagVerts m (nodes.getD c ([], 0)).1) dpBudget cur (tables.getD c [])
      let initTbl := tdDPInit allowed bagP dpBudget
      have hfold_kids : ∀ (pref suf : List ℕ), pref ++ suf = kids →
          (pref.foldl step initTbl).length ≤ max dpBudget 1 ∧
          ∀ st ∈ pref.foldl step initTbl,
            st.1.1 ≤ k ∧ st.1.2.length ≤ m ∧ st.2.length ≤ m ∧
            ∀ x ∈ st.2, x ≤ ((pref.filter fun c ↦ decide (i < c)).map
              (nodeSubWeight nodes)).sum * m := by
        intro pref
        induction pref using List.reverseRecOn with
        | nil =>
          intro _ _
          refine ⟨by
              simp only [List.foldl_nil, initTbl, tdDPInit_def, List.length_map]
              exact allAllowedMasks_length_le _ _ _,
            fun st hst ↦ ?_⟩
          simp only [List.foldl_nil, initTbl, tdDPInit_def, List.mem_map] at hst
          obtain ⟨sel, hsel, rfl⟩ := hst
          refine ⟨Nat.zero_le _, (validDPState_allAllowedMasks sel hsel).trans_le
            (bagVerts_length_le _ _), by
              simp only [List.length_replicate]
              exact bagVerts_length_le _ _,
            fun x hx ↦ ?_⟩
          rw [List.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; exact Nat.zero_le _
        | append_singleton pref c ih =>
          intro suf hps
          have hc_mem : c ∈ kids := by
            rw [← hps]; simp
          have ih' := ih (c :: suf) (by simpa [List.append_assoc] using hps)
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [step]
          have htblC := hinv c
          by_cases hic : i < c
          · have hC_bd : ∀ st ∈ tables.getD c [], ∀ x ∈ st.2,
                x ≤ (nodeSubWeight nodes c - 1) * m := fun st hst x hx ↦
              (htblC.2.2 st hst).2.2.2 x hx
            have hres := tdMergeChild_bounds (bagVerts_length_le m (nodes.getD i ([], 0)).1)
              (bagVerts_length_le m (nodes.getD c ([], 0)).1)
              ih'.2 hC_bd (k := k) (adj := adj) (caps := caps) (dpBudget := dpBudget)
            refine ⟨hres.1, fun st hst ↦ ?_⟩
            obtain ⟨h1, h2, h3, h4⟩ := hres.2.2 st hst
            refine ⟨h1, h2, h3, fun x hx ↦ ?_⟩
            have hsub := h4 x hx
            simp only [List.filter_append, List.filter_cons, decide_eq_true hic, ↓reduceIte,
              List.filter_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append,
              List.sum_cons, List.sum_nil, Nat.add_zero]
            have hpos_w : 1 ≤ nodeSubWeight nodes c := by
              dsimp only [kids] at hc_mem
              rw [List.mem_filter, List.mem_range] at hc_mem
              rw [nodeSubWeight_unfold_gt hc_mem.1]
              omega
            rw [Nat.add_mul]
            have hsub_add : (nodeSubWeight nodes c - 1) * m + m = nodeSubWeight nodes c * m := by
              rw [← Nat.succ_mul, show (nodeSubWeight nodes c - 1).succ = nodeSubWeight nodes c by
                omega]
            linarith
          · have hcle : c < p.1.2.length - consumed.length := by omega
            have hnil := htblC.1 hcle
            have hC0 : ∀ st ∈ tables.getD c [], ∀ x ∈ st.2, x ≤ 0 := fun st hst ↦ by
              rw [hnil] at hst; simp at hst
            have hres := tdMergeChild_bounds (CC := 0)
              (bagVerts_length_le m (nodes.getD i ([], 0)).1)
              (bagVerts_length_le m (nodes.getD c ([], 0)).1) ih'.2 hC0
              (k := k) (adj := adj) (caps := caps) (dpBudget := dpBudget)
            refine ⟨hres.1, fun st hst ↦ ?_⟩
            rw [hres.2.1 hnil] at hst; simp at hst
      have htbl_res := hfold_kids kids [] (List.append_nil _)
      have hfilter_eq : (kids.filter fun c ↦ decide (i < c)) =
          (List.range nodes.length).filter fun c ↦
            i < c && decide ((nodes.getD c ([], 0)).2 = i) := by
        dsimp only [kids]
        rw [List.filter_filter]
        refine List.filter_congr fun c _ ↦ ?_
        by_cases hic : i < c
        · simp [hic]; omega
        · simp [hic]
      have hsum_w : ((kids.filter fun c ↦ decide (i < c)).map (nodeSubWeight nodes)).sum =
          nodeSubWeight nodes i - 1 := by
        dsimp only [nodes] at hfilter_eq ⊢
        rw [hfilter_eq, nodeSubWeight_unfold_gt hi_lt]
        omega
      change Inv p (consumed ++ [i]) (tdProcessNode m k adj allowed caps nodes dpBudget tables i)
      refine ⟨by simp [tdProcessNode_def, htlen], fun j ↦ ?_⟩
      by_cases hj_lt : j < tables.length
      · have hj_eq : (tdProcessNode m k adj allowed caps nodes dpBudget tables i).getD j [] =
            if j = i then kids.foldl step initTbl else tables.getD j [] := by
          simp [tdProcessNode_def, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hj_lt, step, initTbl, bagP, kids]
        rw [hj_eq]
        split_ifs with hji
        · subst hji
          refine ⟨fun hlt ↦ by rw [List.length_append, List.length_singleton] at hlt; omega,
            htbl_res.1, fun st hst ↦ ?_⟩
          obtain ⟨h1, h2, h3, h4⟩ := htbl_res.2 st hst
          exact ⟨h1, h2, h3, fun x hx ↦ (h4 x hx).trans_eq (by rw [hsum_w])⟩
        · refine ⟨fun hlt ↦ (hinv j).1 (by
              rw [List.length_append, List.length_singleton] at hlt; omega),
            (hinv j).2.1, (hinv j).2.2⟩
      · have hnil : (tdProcessNode m k adj allowed caps nodes dpBudget tables i).getD j [] =
        [] := by
          simp [tdProcessNode_def, List.getD_eq_getElem?_getD, hj_lt]
        rw [hnil]
        exact ⟨fun _ ↦ rfl, by simp, fun _ h ↦ by simp at h⟩)
    hbound
    (fun p consumed tables hpref ⟨htlen, hinv⟩ ↦ by
      set L := (encIn p).length
      have hm_le : p.1.1.1.1.1.1 ≤ L := by
        dsimp only [L, encIn]
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hk_le : p.1.1.2 ≤ L := by
        dsimp only [L, encIn]
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hbud_le : p.2 ≤ L := by
        dsimp only [L, encIn]
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hnodes_len : p.1.2.length ≤ L := by
        have h1 := SizedListEncoding.length_le (encA := encNode) (encL := encList encNode) p.1.2
        have h2 : (encList encNode p.1.2).length ≤ L := by
          dsimp only [L, encIn]
          simp only [length_encPair]
          omega
        omega
      have heach_tbl : ∀ tbl ∈ tables, (encList encDPState tbl).length ≤ 50 * (L + 1) ^ 4 := by
        intro tbl htbl
        obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp htbl
        have hj_getD : tables[j] = tables.getD j [] := by
          simp [List.getD_eq_getElem?_getD, hj_lt]
        rw [hj_getD]
        have hjt := hinv j
        have hw : (nodeSubWeight p.1.2 j - 1) * p.1.1.1.1.1.1 ≤ L ^ 2 := by
          have h1 := (Nat.sub_le _ 1).trans (nodeSubWeight_le_length p.1.2 j)
          have h2 : (nodeSubWeight p.1.2 j - 1) * p.1.1.1.1.1.1 ≤ L * L :=
            Nat.mul_le_mul (h1.trans hnodes_len) hm_le
          nlinarith
        have heach_st : ∀ st ∈ tables.getD j [], (encDPState st).length ≤ 20 * (L + 1) ^ 3 :=
          fun st hst ↦ by
            obtain ⟨h1, h2, h3, h4⟩ := hjt.2.2 st hst
            have hbd := length_encDPState_bd st (h1.trans hk_le) (h2.trans hm_le) (h3.trans hm_le)
              fun x hx ↦ (h4 x hx).trans hw
            nlinarith
        have hlen_tbl : (tables.getD j []).length ≤ L + 1 := hjt.2.1.trans (by omega)
        have hstep1 := length_encList_le_of_bd encDPState _ _ heach_st
        have hstep2 : (2 * (20 * (L + 1) ^ 3) + 2) * (tables.getD j []).length + 2 ≤
            (2 * (20 * (L + 1) ^ 3) + 2) * (L + 1) + 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen_tbl) 2
        have hpow3 : (L + 1) ^ 3 ≥ 1 := Nat.one_le_pow 3 (L + 1) (Nat.succ_pos L)
        nlinarith
      have hfin := length_encList_le_of_bd (encList encDPState) tables _ heach_tbl
      have hlen_tbls : tables.length ≤ L + 1 := htlen.le.trans (hnodes_len.trans (by omega))
      have hstep3 : (2 * (50 * (L + 1) ^ 4) + 2) * tables.length + 2 ≤
          (2 * (50 * (L + 1) ^ 4) + 2) * (L + 1) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen_tbls) 2
      have hpow4 : (L + 1) ^ 4 ≥ 1 := Nat.one_le_pow 4 (L + 1) (Nat.succ_pos L)
      nlinarith)).1
  have hrootTbl := listGetDWithInput hfold (const 0) []
  have hbag0 := computableInPolyTime_bagVerts.comp
    (hm.prod ((fst (encList encBool) encUnary).comp (listGetDWithInput hnodes (const 0) ([], 0))))
  have hany : ComputableInPolyTime
      (fun p : ((((((ℕ × List (List Bool)) × List Bool) × List ℕ) × ℕ) ×
          List (List Bool × ℕ)) × ℕ) ↦
        let finalTables := (List.range p.1.2.length).reverse.foldl
          (tdProcessStepFn ((((((p.1.1.1.1.1.1, p.1.1.2), p.1.1.1.1.1.2), p.1.1.1.1.2),
            p.1.1.1.2), p.1.2), p.2))
          (List.replicate p.1.2.length [])
        let rootTbl := finalTables.getD 0 []
        let bag0 := bagVerts p.1.1.1.1.1.1 (p.1.2.getD 0 ([], 0)).1
        rootTbl.any fun st ↦
          decide (st.1.1 +
            ((List.range bag0.length).filter fun r ↦ st.1.2.getD r false).length = p.1.1.2) &&
          (List.range bag0.length).all fun r ↦
            decide (st.2.getD r 0 +
              ((List.range bag0.length).filter fun r2 ↦
                st.1.2.getD r2 false && adjAt p.1.1.1.1.1.2 (bag0.getD r 0)
                  (bag0.getD r2 0)).length <
              p.1.1.1.2.getD (bag0.getD r 0) 0))
      encIn encBool := by
    refine anyWithInput hrootTbl ?_
    have hp := fst encIn encDPState
    have hst := snd encIn encDPState
    have hbag0_p := hbag0.comp hp
    have hsel_cnt : ComputableInPolyTime
        (fun q : (((((((ℕ × List (List Bool)) × List Bool) × List ℕ) × ℕ) ×
            List (List Bool × ℕ)) × ℕ) × DPState) ↦
          ((List.range (bagVerts q.1.1.1.1.1.1.1 (q.1.1.2.getD 0 ([], 0)).1).length).filter fun r ↦
            q.2.1.2.getD r false).length)
        (encPair encIn encDPState) encUnary := by
      refine (length_list encUnary).comp (filterWithInput
        (range.comp ((length_list encUnary).comp hbag0_p)) ?_)
      have hsel := (snd encUnary (encList encBool)).comp
        ((fst _ (encList encUnary)).comp (hst.comp (fst (encPair encIn encDPState) encUnary)))
      exact listGetDWithInput hsel (snd (encPair encIn encDPState) encUnary) false
    have hf1 := (fst encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp hst)
    have hcard_ok := unary_eq_bool (unary_add' hf1 hsel_cnt) (hk.comp hp)
    have hdeg_ok : ComputableInPolyTime
        (fun q : (((((((ℕ × List (List Bool)) × List Bool) × List ℕ) × ℕ) ×
            List (List Bool × ℕ)) × ℕ) × DPState) ↦
          (List.range (bagVerts q.1.1.1.1.1.1.1 (q.1.1.2.getD 0 ([], 0)).1).length).all fun r ↦
            decide (q.2.2.getD r 0 +
              ((List.range (bagVerts q.1.1.1.1.1.1.1 (q.1.1.2.getD 0 ([], 0)).1).length).filter
                fun r2 ↦ q.2.1.2.getD r2 false &&
                  adjAt q.1.1.1.1.1.1.2
                    ((bagVerts q.1.1.1.1.1.1.1 (q.1.1.2.getD 0 ([], 0)).1).getD r 0)
                    ((bagVerts q.1.1.1.1.1.1.1 (q.1.1.2.getD 0 ([], 0)).1).getD r2 0)).length <
              q.1.1.1.1.2.getD
                ((bagVerts q.1.1.1.1.1.1.1 (q.1.1.2.getD 0 ([], 0)).1).getD r 0) 0))
        (encPair encIn encDPState) encBool := by
      refine allWithInput (range.comp ((length_list encUnary).comp hbag0_p)) ?_
      have hy := fst (encPair encIn encDPState) encUnary
      have hr := snd (encPair encIn encDPState) encUnary
      have hbag0_y := hbag0_p.comp hy
      have hcnt_r := listGetDWithInput ((snd _ (encList encUnary)).comp (hst.comp hy)) hr 0
      have hur := listGetDWithInput hbag0_y hr 0
      have hdeg_r : ComputableInPolyTime
          (fun y : ((((((((ℕ × List (List Bool)) × List Bool) × List ℕ) × ℕ) ×
              List (List Bool × ℕ)) × ℕ) × DPState) × ℕ) ↦
            ((List.range (bagVerts y.1.1.1.1.1.1.1.1 (y.1.1.1.2.getD 0 ([], 0)).1).length).filter
              fun r2 ↦ y.1.2.1.2.getD r2 false &&
                adjAt y.1.1.1.1.1.1.1.2
                  ((bagVerts y.1.1.1.1.1.1.1.1 (y.1.1.1.2.getD 0 ([], 0)).1).getD y.2 0)
                  ((bagVerts y.1.1.1.1.1.1.1.1 (y.1.1.1.2.getD 0 ([], 0)).1).getD r2 0)).length)
          (encPair (encPair encIn encDPState) encUnary) encUnary := by
        refine (length_list encUnary).comp (filterWithInput
          (range.comp ((length_list encUnary).comp hbag0_y)) ?_)
        have hz := fst (encPair (encPair encIn encDPState) encUnary) encUnary
        have hr2 := snd (encPair (encPair encIn encDPState) encUnary) encUnary
        have hsel2 := listGetDWithInput
          ((snd encUnary (encList encBool)).comp ((fst _ (encList encUnary)).comp
            (hst.comp (hy.comp hz))))
          hr2 false
        have hur2 := listGetDWithInput (hbag0_y.comp hz) hr2 0
        have hadj_r := computableInPolyTime_adjAt_dp (hadj.comp (hp.comp (hy.comp hz)))
          (hur.comp hz) hur2
        exact (bool_and' hsel2 hadj_r).of_enc_eq fun _ ↦ rfl
      have hcap_r := listGetDWithInput (hcaps.comp (hp.comp hy)) hur 0
      exact (unary_lt' (unary_add' hcnt_r hdeg_r) hcap_r).of_enc_eq fun _ ↦ rfl
    exact (bool_and' hcard_ok hdeg_ok).of_enc_eq fun _ ↦ rfl
  have hnonempty := listIsEmpty' encNode |>.comp hnodes
  exact (hnonempty.ite' (const false) hany).of_enc_eq fun _ ↦ rfl

end PolyTimePlanarDP

end Papers.arxiv_2111_06267
