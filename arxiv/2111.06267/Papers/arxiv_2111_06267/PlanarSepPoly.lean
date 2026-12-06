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

public import Papers.arxiv_2111_06267.PlanarSepFlow

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Section 7 (Separators Poly-Time): Polynomial-Time `splitComps` and `minVertexSep`

This module proves polynomial-time computability of the graph connectivity and vertex
separator subroutines (`computableInPolyTime_compReachMask`, `computableInPolyTime_splitComps`,
and `computableInPolyTime_minVertexSep`).
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Part 4: Polynomial-Time Computability of `splitComps` and `minVertexSep` -/

section PolyTimeSep

private lemma length_elem_le_encList {α : Type} (encA : α ↪ List Bool) :
    ∀ {l : List α} {i : ℕ} (hi : i < l.length), (encA l[i]).length ≤ (encList encA l).length
  | _ :: _, 0, _ => by
    rw [List.getElem_cons_zero, encList_cons, List.length_append, length_frame]; omega
  | _ :: t, i + 1, hi => by
    have ih := length_elem_le_encList encA (l := t) (i := i) (Nat.lt_of_succ_lt_succ hi)
    rw [List.getElem_cons_succ, encList_cons, List.length_append]; omega

private lemma polyTime_listGetD_unary {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {idx fallback : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary))
    (hi : ComputableInPolyTime idx encIn encUnary)
    (hf : ComputableInPolyTime fallback encIn encUnary) :
    ComputableInPolyTime (fun x ↦ (l x).getD (idx x) (fallback x)) encIn encUnary := by
  have hlt := unary_lt' hi ((length_list encUnary).comp hl)
  refine (hlt.ite' (listGetDWithInput hl hi 0) hf).of_enc_eq fun x ↦ ?_
  simp only [Function.comp_def, List.getD_eq_getElem?_getD, decide_eq_true_eq]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

private lemma elem_le_length_encList_unary (l : List ℕ) (i d : ℕ) :
    l.getD i d ≤ (encList encUnary l).length + d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some v =>
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp h
    have hel := length_elem_le_encList encUnary hi
    simp only [encUnary_apply, List.length_replicate] at hel
    simp only [Option.getD_some]; omega

private lemma matAt_le_length_encList (m : List (List ℕ)) (r c : ℕ) :
    matAt m r c ≤ (encList (encList encUnary) m).length := by
  by_cases hr : r < m.length
  · have hel := length_elem_le_encList (encList encUnary) hr
    have h1 := elem_le_length_encList_unary m[r] c 0
    have hm : matAt m r c = m[r].getD c 0 := by
      simp [matAt_def, List.getD_eq_getElem?_getD, hr]
    omega
  · have hm : matAt m r c = 0 := by
      simp [matAt_def, List.getD_eq_getElem?_getD, show m.length ≤ r by omega]
    omega

private lemma matAt_eq_zero_of_out' {m : ℕ} {mat : List (List ℕ)}
    (hlen : mat.length = m) (hrows : ∀ r ∈ mat, r.length = m) {a b : ℕ}
    (hout : ¬ (a < m ∧ b < m)) : matAt mat a b = 0 := by
  by_cases ha : a < mat.length
  · have hmem : mat[a] ∈ mat := List.getElem_mem ha
    have hrow : mat[a].length = m := hrows _ hmem
    have hb : mat[a].length ≤ b := by omega
    simp [matAt_def, List.getD_eq_getElem?_getD, ha, hb]
  · have ha' : mat.length ≤ a := by omega
    simp [matAt_def, List.getD_eq_getElem?_getD, ha']

theorem computableInPolyTime_compReachMask :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List Bool)) × List Bool) × ℕ ↦
        compReachMask p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool)) encUnary)
      (encList encBool) := by
  simp only [compReachMask_def]
  let encIn :=
    encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool)) encUnary
  have hn : ComputableInPolyTime (fun p : ((ℕ × List (List Bool)) × List Bool) × ℕ ↦ p.1.1.1)
      encIn encUnary := by fun_prop
  have hds := computableInPolyTime_bfsDistFrom
  refine mapWithInput (range.comp hn) ?_
  have hp : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × ℕ) × ℕ ↦ q.1)
      (encPair encIn encUnary) encIn := by fun_prop
  have ht : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × ℕ) × ℕ ↦ q.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  have hmaskP : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × ℕ) × ℕ ↦ q.1.1.2)
      (encPair encIn encUnary) (encList encBool) := by fun_prop
  have hmask := listGetDWithInput hmaskP ht false
  have hn1 := unary_add' (hn.comp hp) (const 1)
  have hdist := polyTime_listGetD_unary (hds.comp hp) ht hn1
  have hle := unary_le' hdist (hn.comp hp)
  exact (bool_and' hmask hle).of_enc_eq fun _ ↦ rfl

private lemma length_encList_bool_le' (l : List Bool) :
    (encList encBool l).length ≤ 4 * l.length + 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : (encBool a).length ≤ 1 := by cases a <;> simp
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

private lemma length_encList_listBool_le (l : List (List Bool)) (m : ℕ)
    (hm : ∀ r ∈ l, r.length = m) :
    (encList (encList encBool) l).length ≤ (8 * m + 6) * l.length + 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hta := ih fun r hr ↦ hm r (List.mem_cons_of_mem _ hr)
    have ha := length_encList_bool_le' a
    rw [hm a List.mem_cons_self] at ha
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

private theorem computableInPolyTime_splitCompsStep :
    ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × (List Bool × List (List Bool))) × ℕ ↦
        if q.1.1.2.getD q.2 false && !q.1.2.1.getD q.2 false then
          let c := compReachMask q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2
          let seen' := (List.range q.1.1.1.1).map fun i ↦
            q.1.2.1.getD i false || c.getD i false
          (seen', c :: q.1.2.2)
        else q.1.2)
      (encPair (encPair (encPair (encPair encUnary (encList (encList encBool))) (encList encBool))
        (encPair (encList encBool) (encList (encList encBool)))) encUnary)
      (encPair (encList encBool) (encList (encList encBool))) := by
  let encIn := encPair (encPair encUnary (encList (encList encBool))) (encList encBool)
  let encQ :=
    encPair (encPair encIn (encPair (encList encBool) (encList (encList encBool)))) encUnary
  have hn : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × (List Bool × List (List Bool))) × ℕ ↦
        q.1.1.1.1) encQ encUnary := by fun_prop
  have hp : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × (List Bool × List (List Bool))) × ℕ ↦
        q.1.1) encQ encIn := by fun_prop
  have hacc : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × (List Bool × List (List Bool))) × ℕ ↦
        q.1.2) encQ (encPair (encList encBool) (encList (encList encBool))) := by fun_prop
  have hacc1 : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × (List Bool × List (List Bool))) × ℕ ↦
        q.1.2.1) encQ (encList encBool) := by fun_prop
  have hacc2 : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × (List Bool × List (List Bool))) × ℕ ↦
        q.1.2.2) encQ (encList (encList encBool)) := by fun_prop
  have hm1 : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × (List Bool × List (List Bool))) × ℕ ↦
        q.1.1.2) encQ (encList encBool) := by fun_prop
  have hv : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × (List Bool × List (List Bool))) × ℕ ↦
        q.2) encQ encUnary := by fun_prop
  have hcond := bool_and' (listGetDWithInput hm1 hv false)
    (bool_not.comp (listGetDWithInput hacc1 hv false))
  have hc := computableInPolyTime_compReachMask.comp (hp.prod hv)
  have hseen' : ComputableInPolyTime
      (fun q : (((ℕ × List (List Bool)) × List Bool) × (List Bool × List (List Bool))) × ℕ ↦
        (List.range q.1.1.1.1).map fun i ↦
          q.1.2.1.getD i false ||
            (compReachMask q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2).getD i false)
      encQ (encList encBool) := by
    refine mapWithInput (range.comp hn) ?_
    have hi : ComputableInPolyTime
        (fun qi : ((((ℕ × List (List Bool)) × List Bool) ×
          (List Bool × List (List Bool))) × ℕ) × ℕ ↦ qi.2)
        (encPair encQ encUnary) encUnary := by fun_prop
    have hq : ComputableInPolyTime
        (fun qi : ((((ℕ × List (List Bool)) × List Bool) ×
          (List Bool × List (List Bool))) × ℕ) × ℕ ↦ qi.1)
        (encPair encQ encUnary) encQ := by fun_prop
    exact (bool_or' (listGetDWithInput (hacc1.comp hq) hi false)
      (listGetDWithInput (hc.comp hq) hi false)).of_enc_eq fun _ ↦ rfl
  have hres_t := hseen'.prod ((cons (encList encBool)).comp (hc.prod hacc2))
  exact (hcond.ite' hres_t hacc).of_enc_eq fun _ ↦ rfl

private lemma length_encList_append {α : Type} (encA : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList encA (l₁ ++ l₂)).length = (encList encA l₁).length + (encList encA l₂).length := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    rw [List.cons_append, encList_cons, encList_cons, List.length_append, List.length_append,
      length_frame]; omega

private lemma length_encList_reverse {α : Type} (encA : α ↪ List Bool) (l : List α) :
    (encList encA l.reverse).length = (encList encA l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := length_encList_append encA t.reverse [a]
    rw [List.reverse_cons, encList_cons, List.length_append, length_frame]
    have h1 : (encList encA [a]).length = (frame (encA a)).length + (encList encA []).length := by
      rw [encList_cons, List.length_append]
    simp only [encList_nil, List.length_nil, length_frame] at h1
    omega

private lemma foldl_cons_eq_reverse_append {α : Type} (l acc : List α) :
    l.foldl (fun s x ↦ x :: s) acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem computableInPolyTime_listReverse {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun l : List α ↦ l.reverse) (encList encA) (encList encA) := by
  let encS := encPair (encPair (encList encA) (encList encA)) encA
  have hp2 : ComputableInPolyTime (fun p : (List α × List α) × α ↦ p.2) encS encA := by fun_prop
  have hp12 : ComputableInPolyTime (fun p : (List α × List α) × α ↦ p.1.2)
      encS (encList encA) := by fun_prop
  have hstep : ComputableInPolyTime (fun p : (List α × List α) × α ↦ p.2 :: p.1.2)
      encS (encList encA) := ((cons encA).comp (hp2.prod hp12)).of_enc_eq fun _ ↦ rfl
  have hfold := (foldlWith_spec (step := fun (_ : List α) s x ↦ x :: s) id' id'
    (const (encOut := encList encA) []) hstep
    (fun _ consumed st ↦ st = consumed.reverse)
    (fun _ ↦ rfl)
    (fun _ _ _ _ _ hst ↦ by subst hst; simp)
    PolyBounded.self
    (fun l consumed st hk hst ↦ by
      subst hst
      rw [length_encList_reverse]
      obtain ⟨r, hr⟩ := hk
      have ha := length_encList_append encA consumed r
      rw [hr] at ha
      omega)).1
  exact hfold.of_enc_eq fun l ↦ by
    simp only [foldl_cons_eq_reverse_append, List.append_nil]

theorem computableInPolyTime_splitComps :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool ↦ splitComps p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encBool))) (encList encBool))
      (encList (encList encBool)) := by
  simp only [splitComps_def]
  let encIn := encPair (encPair encUnary (encList (encList encBool))) (encList encBool)
  have hn : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × List Bool ↦ p.1.1)
      encIn encUnary := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × List Bool ↦
        (List.replicate p.1.1 false, ([] : List (List Bool))))
      encIn (encPair (encList encBool) (encList (encList encBool))) :=
    (replicate hn (const (encOut := encBool) false)).prod
      (const (encOut := encList (encList encBool)) [])
  have hS : PolyBounded (fun x ↦ (encIn x).length) (fun x ↦ (encIn x).length) := PolyBounded.self
  have hbound : PolyBounded (fun x ↦ (encIn x).length)
      (fun x ↦ (8 * (encIn x).length + 5) +
        ((8 * (encIn x).length + 6) * (encIn x).length + 2)) :=
    (PolyBounded.const 8 |>.mul hS |>.add (PolyBounded.const 5)).add
      ((PolyBounded.const 8 |>.mul hS |>.add (PolyBounded.const 6)).mul hS |>.add
        (PolyBounded.const 2))
  let stepS : ((ℕ × List (List Bool)) × List Bool) → List Bool × List (List Bool) → ℕ →
      List Bool × List (List Bool) := fun x acc v ↦
    if x.2.getD v false && !acc.1.getD v false then
      let c := compReachMask x.1.1 x.1.2 x.2 v
      let seen' := (List.range x.1.1).map fun i ↦ acc.1.getD i false || c.getD i false
      (seen', c :: acc.2)
    else acc
  have hfold := (foldlWith_spec (step := stepS) id' (range.comp hn) hinit
    computableInPolyTime_splitCompsStep
    (fun x consumed st ↦
      st.1.length = x.1.1 ∧ st.2.length ≤ consumed.length ∧ ∀ c ∈ st.2, c.length = x.1.1)
    (fun _ ↦ ⟨by simp, le_rfl, fun _ h ↦ by simp at h⟩)
    (fun x consumed st v _ hinv ↦ by
      dsimp only [stepS]
      split_ifs
      · refine ⟨by simp, by simp; omega, fun c hc ↦ ?_⟩
        rw [List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact compReachMask_length _ _ _ _
        · exact hinv.2.2 c hc'
      · exact ⟨hinv.1, by
          simp only [List.length_append, List.length_cons, List.length_nil]
          exact hinv.2.1.trans (Nat.le_succ _), hinv.2.2⟩)
    hbound
    (fun x consumed st hk hinv ↦ by
      rw [length_encPair (enc₁ := encList encBool) (enc₂ := encList (encList encBool))]
      have hkl := hk.length_le
      simp only [Function.comp_def, List.length_range] at hkl
      have h1 := (length_encList_bool_le' st.1).trans (by rw [hinv.1])
      have h2 := (length_encList_listBool_le st.2 x.1.1 hinv.2.2).trans (by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hinv.2.1.trans hkl)) 2)
      have hn_le : x.1.1 ≤ (encIn x).length := by enc_len [encIn]
      nlinarith)).1
  exact ((computableInPolyTime_listReverse (encList encBool)).comp
    ((snd (encList encBool) (encList (encList encBool))).comp hfold)).of_enc_eq fun _ ↦ rfl

private lemma computableInPolyTime_natMod2 :
    ComputableInPolyTime natMod2 encUnary encUnary := by
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ 1 - p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
  have hbound : PolyBounded (fun x : ℕ ↦ (encUnary x).length) (fun _ ↦ 1) :=
    PolyBounded.const 1
  exact (foldlWith_spec (step := fun (_ : ℕ) (a _ : ℕ) ↦ 1 - a) id' range
    (const (encOut := encUnary) 0) hstep
    (fun _ _ a ↦ a ≤ 1) (fun _ ↦ Nat.zero_le _) (fun _ _ a _ _ _ ↦ by omega) hbound
    (fun _ _ a _ ha ↦ by simp only [encUnary_apply, List.length_replicate]; exact ha)).1.of_enc_eq
    fun _ ↦ rfl

private lemma computableInPolyTime_natDiv2 :
    ComputableInPolyTime natDiv2 encUnary encUnary := by
  have hstep : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ)) × ℕ ↦ (1 - p.1.2.1, p.1.2.2 + p.1.2.1))
      (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary) (encPair encUnary encUnary)
        := by
    fun_prop
  have hS : PolyBounded (fun x : ℕ ↦ (encUnary x).length) (fun x ↦ (encUnary x).length) :=
    PolyBounded.self
  have hbound : PolyBounded (fun x : ℕ ↦ (encUnary x).length) (fun x ↦ (encUnary x).length + 3) :=
    hS.add (PolyBounded.const 3)
  let stepD : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ := fun _ p _ ↦ (1 - p.1, p.2 + p.1)
  have hfold := (foldlWith_spec (step := stepD) id' range
    (const (encOut := encPair encUnary encUnary) (0, 0)) hstep
    (fun _ consumed p ↦ p.1 ≤ 1 ∧ p.2 ≤ consumed.length)
    (fun _ ↦ ⟨Nat.zero_le _, le_rfl⟩)
    (fun _ consumed p _ _ hinv ↦ by
      dsimp only [stepD]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega)
    hbound
    (fun x consumed p hk hinv ↦ by
      rw [length_encPair (enc₁ := encUnary) (enc₂ := encUnary)]
      simp only [encUnary_apply, List.length_replicate] at hinv ⊢
      have hkx := hk.length_le
      simp only [List.length_range] at hkx
      omega)).1
  exact ((snd encUnary encUnary).comp hfold).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_matAt :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ ↦ matAt p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encUnary)) encUnary) encUnary) encUnary := by
  simp only [matAt_def]
  let encP := encPair (encList (encList encUnary)) encUnary
  have hm : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ ↦ p.1.1)
      (encPair encP encUnary) (encList (encList encUnary)) := by fun_prop
  have hr : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ ↦ p.1.2)
      (encPair encP encUnary) encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ ↦ p.2)
      (encPair encP encUnary) encUnary := by fun_prop
  exact (listGetDWithInput (listGetDWithInput hm hr []) hc 0).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_setNatMat :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ ↦
        setNatMat p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary (encList (encList encUnary))) encUnary) encUnary)
        encUnary)
      (encList (encList encUnary)) := by
  simp only [setNatMat_def]
  let encIn :=
    encPair (encPair (encPair (encPair encUnary (encList (encList encUnary))) encUnary) encUnary)
      encUnary
  have hm : ComputableInPolyTime
      (fun p : (((ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.1) encIn encUnary := by fun_prop
  refine mapWithInput (range.comp hm) ?_
  have houter := fst encIn encUnary
  refine mapWithInput (range.comp (hm.comp houter)) ?_
  let encXY := encPair (encPair encIn encUnary) encUnary
  have hmat : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.1.2)
      encXY (encList (encList encUnary)) := by fun_prop
  have hr : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.2)
      encXY encUnary := by fun_prop
  have hc : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.2)
      encXY encUnary := by fun_prop
  have hval : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.2)
      encXY encUnary := by fun_prop
  have hx : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.2)
      encXY encUnary := by fun_prop
  have hy : ComputableInPolyTime
      (fun q : (((((ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.2)
      encXY encUnary := by fun_prop
  have hcond := bool_and' (unary_beq hx hr) (unary_beq hy hc)
  have hold := computableInPolyTime_matAt.comp ((hmat.prod hx).prod hy)
  exact (hcond.ite' hval hold).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_resAdjBool :
    ComputableInPolyTime
      (fun p : (((((List (List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
          List (List ℕ)) × ℕ × ℕ ↦
        resAdjBool p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair (encPair (encPair
        (encList (encList encBool)) (encList encBool)) (encList encBool)) (encList encBool))
        (encList encBool)) (encList (encList encUnary))) (encPair encUnary encUnary))
      encBool := by
  simp only [resAdjBool_def]
  let encP :=
    encPair (encPair (encPair (encPair (encPair (encPair
      (encList (encList encBool)) (encList encBool)) (encList encBool)) (encList encBool))
      (encList encBool)) (encList (encList encUnary))) (encPair encUnary encUnary)
  have hx : ComputableInPolyTime
      (fun p : (((((List (List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
        List (List ℕ)) × ℕ × ℕ ↦ p.2.1) encP encUnary := by fun_prop
  have hy : ComputableInPolyTime
      (fun p : (((((List (List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
        List (List ℕ)) × ℕ × ℕ ↦ p.2.2) encP encUnary := by fun_prop
  have hmx := computableInPolyTime_natMod2.comp hx
  have hdx := computableInPolyTime_natDiv2.comp hx
  have hmy := computableInPolyTime_natMod2.comp hy
  have hdy := computableInPolyTime_natDiv2.comp hy
  have hflow : ComputableInPolyTime
      (fun p : (((((List (List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
        List (List ℕ)) × ℕ × ℕ ↦ p.1.2) encP (encList (encList encUnary)) := by fun_prop
  have hs2 : ComputableInPolyTime
      (fun p : (((((List (List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
        List (List ℕ)) × ℕ × ℕ ↦ p.1.1.2) encP (encList encBool) := by fun_prop
  have hs1 : ComputableInPolyTime
      (fun p : (((((List (List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
        List (List ℕ)) × ℕ × ℕ ↦ p.1.1.1.2) encP (encList encBool) := by fun_prop
  have hsm : ComputableInPolyTime
      (fun p : (((((List (List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
        List (List ℕ)) × ℕ × ℕ ↦ p.1.1.1.1.2) encP (encList encBool) := by fun_prop
  have hwm : ComputableInPolyTime
      (fun p : (((((List (List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
        List (List ℕ)) × ℕ × ℕ ↦ p.1.1.1.1.1.2) encP (encList encBool) := by fun_prop
  have hadj : ComputableInPolyTime
      (fun p : (((((List (List Bool) × List Bool) × List Bool) × List Bool) × List Bool) ×
        List (List ℕ)) × ℕ × ℕ ↦ p.1.1.1.1.1.1) encP (encList (encList encBool)) := by fun_prop
  have hfyx := computableInPolyTime_matAt.comp ((hflow.prod hy).prod hx)
  have hfxy := computableInPolyTime_matAt.comp ((hflow.prod hx).prod hy)
  have c1 := unary_lt' (const 0) hfyx
  have hw_dx := listGetDWithInput hwm hdx false
  have hs1_dx := listGetDWithInput hs1 hdx false
  have hs2_dx := listGetDWithInput hs2 hdx false
  have hsm_dx := listGetDWithInput hsm hdx false
  have c2a := bool_and'
    (bool_and' (unary_beq hmx (const 0)) (unary_beq hmy (const 1)))
    (unary_beq hdx hdy)
  have c2b := bool_and' hw_dx (bool_and' (bool_not.comp hs1_dx) (bool_not.comp hs2_dx))
  have c2c := bool_or' hsm_dx (unary_beq hfxy (const 0))
  have c2 := bool_and' (bool_and' c2a c2b) c2c
  have hw_dy := listGetDWithInput hwm hdy false
  have hs1_dy := listGetDWithInput hs1 hdy false
  have hadj_dx_dy := computableInPolyTime_adjAt.comp ((hadj.prod hdx).prod hdy)
  have c3a := bool_and'
    (bool_and' (unary_beq hmx (const 1)) (unary_beq hmy (const 0)))
    (bool_not.comp (unary_beq hdx hdy))
  have c3b := bool_and' (bool_and' hw_dx hw_dy)
    (bool_and' (bool_not.comp hs2_dx) (bool_not.comp hs1_dy))
  have c3 := bool_and' (bool_and' c3a c3b) hadj_dx_dy
  refine (bool_or' (bool_or' c1 c2) c3).of_enc_eq fun _ ↦ congrArg encBool ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  tauto

private lemma length_encList_unary_le' (l : List ℕ) (B : ℕ) (hB : ∀ a ∈ l, a ≤ B) :
    (encList encUnary l).length ≤ (2 * B + 2) * l.length + 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hat := ih fun x hx ↦ hB x (List.mem_cons_of_mem _ hx)
    have ha := hB a List.mem_cons_self
    rw [encList_cons, List.length_append, length_frame, encUnary_apply, List.length_replicate,
      List.length_cons]
    nlinarith

private lemma length_encList_mat_le (m : List (List ℕ)) (cols B : ℕ)
    (hcols : ∀ r ∈ m, r.length = cols) (hB : ∀ r ∈ m, ∀ x ∈ r, x ≤ B) :
    (encList (encList encUnary) m).length ≤ ((4 * B + 4) * cols + 6) * m.length + 2 := by
  induction m with
  | nil => simp
  | cons r t ih =>
    have ht := ih (fun x hx ↦ hcols x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy ↦ hB x (List.mem_cons_of_mem _ hx) y hy)
    have hr := length_encList_unary_le' r B (hB r List.mem_cons_self)
    rw [hcols r List.mem_cons_self] at hr
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

private theorem computableInPolyTime_resBFS_init :
    ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List Bool) × List Bool) × List Bool) × List Bool) ×
          List (List ℕ) ↦
        ((List.range (2 * p.1.1.1.1.1.1)).map (fun y ↦
            if (natMod2 y == 1) && p.1.1.2.getD (natDiv2 y) false then 0 else 2 * p.1.1.1.1.1.1),
          (List.range (2 * p.1.1.1.1.1.1)).map (fun y ↦
            if (natMod2 y == 1) && p.1.1.2.getD (natDiv2 y) false then 2 * p.1.1.1.1.1.1 + 1
            else 2 * p.1.1.1.1.1.1)))
      (encPair (encPair (encPair (encPair (encPair (encPair
        encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
        (encList encBool)) (encList encBool)) (encList (encList encUnary)))
      (encPair (encList encUnary) (encList encUnary)) := by
  let encG :=
    encPair (encPair (encPair (encPair (encPair (encPair
      encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
      (encList encBool)) (encList encBool)) (encList (encList encUnary))
  have hn : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List Bool) × List Bool) × List Bool) × List Bool) ×
        List (List ℕ) ↦ p.1.1.1.1.1.1) encG encUnary := by fun_prop
  have hn2 := unary_mul.comp ((const 2).prod hn)
  have hs1 : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List Bool) × List Bool) × List Bool) × List Bool) ×
        List (List ℕ) ↦ p.1.1.2) encG (encList encBool) := by fun_prop
  have hd0 : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List Bool) × List Bool) × List Bool) × List Bool) ×
          List (List ℕ) ↦
        (List.range (2 * p.1.1.1.1.1.1)).map fun y ↦
          if (natMod2 y == 1) && p.1.1.2.getD (natDiv2 y) false then 0 else 2 * p.1.1.1.1.1.1)
      encG (encList encUnary) := by
    refine mapWithInput (range.comp hn2) ?_
    have hp := fst encG encUnary; have hy := snd encG encUnary
    have hcond := bool_and' (unary_beq (computableInPolyTime_natMod2.comp hy) (const 1))
      (listGetDWithInput (hs1.comp hp) (computableInPolyTime_natDiv2.comp hy) false)
    exact (hcond.ite' (const 0) (hn2.comp hp)).of_enc_eq fun _ ↦ rfl
  have hp0 : ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List Bool) × List Bool) × List Bool) × List Bool) ×
          List (List ℕ) ↦
        (List.range (2 * p.1.1.1.1.1.1)).map fun y ↦
          if (natMod2 y == 1) && p.1.1.2.getD (natDiv2 y) false then 2 * p.1.1.1.1.1.1 + 1
          else 2 * p.1.1.1.1.1.1)
      encG (encList encUnary) := by
    refine mapWithInput (range.comp hn2) ?_
    have hp := fst encG encUnary; have hy := snd encG encUnary
    have hcond := bool_and' (unary_beq (computableInPolyTime_natMod2.comp hy) (const 1))
      (listGetDWithInput (hs1.comp hp) (computableInPolyTime_natDiv2.comp hy) false)
    exact (hcond.ite' (unary_add' (hn2.comp hp) (const 1)) (hn2.comp hp)).of_enc_eq fun _ ↦ rfl
  exact hd0.prod hp0

private abbrev BFSG :=
  (((((ℕ × List (List Bool)) × List Bool) × List Bool) × List Bool) × List Bool) × List (List ℕ)

private abbrev BFSQ := (BFSG × (List ℕ × List ℕ)) × ℕ

private theorem computableInPolyTime_resBFSFindParent :
    ComputableInPolyTime
      (fun qy : BFSQ × ℕ ↦
        (List.range (2 * qy.1.1.1.1.1.1.1.1.1)).foldl (fun best x ↦
          if best < 2 * qy.1.1.1.1.1.1.1.1.1 then best
          else if (qy.1.1.2.1.getD x (2 * qy.1.1.1.1.1.1.1.1.1) < 2 * qy.1.1.1.1.1.1.1.1.1) &&
              resAdjBool qy.1.1.1.1.1.1.1.1.2 qy.1.1.1.1.1.1.1.2 qy.1.1.1.1.1.1.2
                qy.1.1.1.1.1.2 qy.1.1.1.1.2 qy.1.1.1.2 x qy.2
            then x else best) (2 * qy.1.1.1.1.1.1.1.1.1))
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
        encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
        (encList encBool)) (encList encBool)) (encList (encList encUnary)))
        (encPair (encList encUnary) (encList encUnary))) encUnary) encUnary)
      encUnary := by
  let encG :=
    encPair (encPair (encPair (encPair (encPair (encPair
      encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
      (encList encBool)) (encList encBool)) (encList (encList encUnary))
  let encQ := encPair (encPair encG (encPair (encList encUnary) (encList encUnary))) encUnary
  let encQY := encPair encQ encUnary
  have hn2qy : ComputableInPolyTime (fun qy : BFSQ × ℕ ↦ 2 * qy.1.1.1.1.1.1.1.1.1)
      encQY encUnary := by
    have hn : ComputableInPolyTime (fun qy : BFSQ × ℕ ↦ qy.1.1.1.1.1.1.1.1.1)
        encQY encUnary := by fun_prop
    exact unary_mul.comp ((const 2).prod hn)
  have hfstep : ComputableInPolyTime
      (fun z : ((BFSQ × ℕ) × ℕ) × ℕ ↦
        if z.1.2 < 2 * z.1.1.1.1.1.1.1.1.1.1.1 then z.1.2
        else if (z.1.1.1.1.2.1.getD z.2 (2 * z.1.1.1.1.1.1.1.1.1.1.1) <
            2 * z.1.1.1.1.1.1.1.1.1.1.1) &&
            resAdjBool z.1.1.1.1.1.1.1.1.1.1.2 z.1.1.1.1.1.1.1.1.1.2 z.1.1.1.1.1.1.1.1.2
              z.1.1.1.1.1.1.1.2 z.1.1.1.1.1.1.2 z.1.1.1.1.1.2 z.2 z.1.1.2
          then z.2 else z.1.2)
      (encPair (encPair encQY encUnary) encUnary) encUnary := by
    let encZ := encPair (encPair encQY encUnary) encUnary
    have hqy : ComputableInPolyTime (fun z : ((BFSQ × ℕ) × ℕ) × ℕ ↦ z.1.1)
        encZ encQY := by fun_prop
    have hbest : ComputableInPolyTime (fun z : ((BFSQ × ℕ) × ℕ) × ℕ ↦ z.1.2)
        encZ encUnary := by fun_prop
    have hx : ComputableInPolyTime (fun z : ((BFSQ × ℕ) × ℕ) × ℕ ↦ z.2)
        encZ encUnary := by fun_prop
    have hy : ComputableInPolyTime (fun z : ((BFSQ × ℕ) × ℕ) × ℕ ↦ z.1.1.2)
        encZ encUnary := by fun_prop
    have hdist : ComputableInPolyTime (fun z : ((BFSQ × ℕ) × ℕ) × ℕ ↦ z.1.1.1.1.2.1)
        encZ (encList encUnary) := by fun_prop
    have hadj : ComputableInPolyTime (fun z : ((BFSQ × ℕ) × ℕ) × ℕ ↦ z.1.1.1.1.1.1.1.1.1.1.2)
        encZ (encList (encList encBool)) := by fun_prop
    have hwm : ComputableInPolyTime (fun z : ((BFSQ × ℕ) × ℕ) × ℕ ↦ z.1.1.1.1.1.1.1.1.1.2)
        encZ (encList encBool) := by fun_prop
    have hsm : ComputableInPolyTime (fun z : ((BFSQ × ℕ) × ℕ) × ℕ ↦ z.1.1.1.1.1.1.1.1.2)
        encZ (encList encBool) := by fun_prop
    have hs1 : ComputableInPolyTime (fun z : ((BFSQ × ℕ) × ℕ) × ℕ ↦ z.1.1.1.1.1.1.1.2)
        encZ (encList encBool) := by fun_prop
    have hs2 : ComputableInPolyTime (fun z : ((BFSQ × ℕ) × ℕ) × ℕ ↦ z.1.1.1.1.1.1.2)
        encZ (encList encBool) := by fun_prop
    have hfl : ComputableInPolyTime (fun z : ((BFSQ × ℕ) × ℕ) × ℕ ↦ z.1.1.1.1.1.2)
        encZ (encList (encList encUnary)) := by fun_prop
    have hm2' := hn2qy.comp hqy
    have hdx := polyTime_listGetD_unary hdist hx hm2'
    have c1 := unary_lt' hbest hm2'
    have hdx_lt := unary_lt' hdx hm2'
    have harg := (((((hadj.prod hwm).prod hsm).prod hs1).prod hs2).prod hfl).prod (hx.prod hy)
    have hres := computableInPolyTime_resAdjBool.comp harg
    refine (c1.ite' hbest ((bool_and' hdx_lt hres).ite' hx hbest)).of_enc_eq fun z ↦
      congrArg encUnary ?_
    simp only [Function.comp_def, decide_eq_true_eq]
  have hS : PolyBounded (fun qy ↦ (encQY qy).length) (fun qy ↦ (encQY qy).length) :=
    PolyBounded.self
  let stepFP : BFSQ × ℕ → ℕ → ℕ → ℕ := fun qy best x ↦
    if best < 2 * qy.1.1.1.1.1.1.1.1.1 then best
    else if (qy.1.1.2.1.getD x (2 * qy.1.1.1.1.1.1.1.1.1) < 2 * qy.1.1.1.1.1.1.1.1.1) &&
        resAdjBool qy.1.1.1.1.1.1.1.1.2 qy.1.1.1.1.1.1.1.2 qy.1.1.1.1.1.1.2
          qy.1.1.1.1.1.2 qy.1.1.1.1.2 qy.1.1.1.2 x qy.2
      then x else best
  exact (foldlWith_spec (step := stepFP) id' (range.comp hn2qy) hn2qy hfstep
    (fun qy _ best ↦ best ≤ 2 * qy.1.1.1.1.1.1.1.1.1) (fun _ ↦ le_rfl)
    (fun qy _ best x hp hle ↦ by
      dsimp only [stepFP]; split_ifs
      · exact hle
      · have hmem : x ∈ List.range (2 * qy.1.1.1.1.1.1.1.1.1) := hp.subset (by simp)
        simp only [List.mem_range] at hmem; omega
      · exact hle)
    hS (fun qy _ best _ hle ↦ by
      simp only [encUnary_apply, List.length_replicate]
      have : 2 * qy.1.1.1.1.1.1.1.1.1 ≤ (encQY qy).length := by enc_len [encQY, encQ, encG]
      omega)).1

private theorem computableInPolyTime_resBFSStep :
    ComputableInPolyTime
      (fun q : BFSQ ↦
        resBFSStep q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2
          q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
        encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
        (encList encBool)) (encList encBool)) (encList (encList encUnary)))
        (encPair (encList encUnary) (encList encUnary))) encUnary)
      (encPair (encList encUnary) (encList encUnary)) := by
  simp only [resBFSStep_def]
  let encG :=
    encPair (encPair (encPair (encPair (encPair (encPair
      encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
      (encList encBool)) (encList encBool)) (encList (encList encUnary))
  let encQ := encPair (encPair encG (encPair (encList encUnary) (encList encUnary))) encUnary
  have hm2 : ComputableInPolyTime (fun q : BFSQ ↦ 2 * q.1.1.1.1.1.1.1.1) encQ encUnary := by
    have hn : ComputableInPolyTime (fun q : BFSQ ↦ q.1.1.1.1.1.1.1.1) encQ encUnary := by
      fun_prop
    exact unary_mul.comp ((const 2).prod hn)
  have hd' : ComputableInPolyTime
      (fun q : BFSQ ↦
        (List.range (2 * q.1.1.1.1.1.1.1.1)).map fun y ↦
          if q.1.2.1.getD y (2 * q.1.1.1.1.1.1.1.1) < 2 * q.1.1.1.1.1.1.1.1 then
            q.1.2.1.getD y (2 * q.1.1.1.1.1.1.1.1)
          else if ((List.range (2 * q.1.1.1.1.1.1.1.1)).foldl (fun best x ↦
              if best < 2 * q.1.1.1.1.1.1.1.1 then best
              else if (q.1.2.1.getD x (2 * q.1.1.1.1.1.1.1.1) < 2 * q.1.1.1.1.1.1.1.1) &&
                  resAdjBool q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2
                    q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 x y
                then x else best) (2 * q.1.1.1.1.1.1.1.1)) < 2 * q.1.1.1.1.1.1.1.1 then q.2 + 1
          else 2 * q.1.1.1.1.1.1.1.1)
      encQ (encList encUnary) := by
    refine mapWithInput (range.comp hm2) ?_
    have hq := fst encQ encUnary; have hy := snd encQ encUnary
    have hdist : ComputableInPolyTime (fun qy : BFSQ × ℕ ↦ qy.1.1.2.1)
        (encPair encQ encUnary) (encList encUnary) := by fun_prop
    have hrnd : ComputableInPolyTime (fun qy : BFSQ × ℕ ↦ qy.1.2)
        (encPair encQ encUnary) encUnary := by fun_prop
    have hdy := polyTime_listGetD_unary hdist hy (hm2.comp hq)
    have c1 := unary_lt' hdy (hm2.comp hq)
    have c2 := unary_lt' computableInPolyTime_resBFSFindParent (hm2.comp hq)
    refine (c1.ite' hdy (c2.ite' (unary_add' hrnd (const 1)) (hm2.comp hq))).of_enc_eq fun qy ↦
      congrArg encUnary ?_
    simp only [Function.comp_def, decide_eq_true_eq]
  have hp' : ComputableInPolyTime
      (fun q : BFSQ ↦
        (List.range (2 * q.1.1.1.1.1.1.1.1)).map fun y ↦
          if q.1.2.1.getD y (2 * q.1.1.1.1.1.1.1.1) < 2 * q.1.1.1.1.1.1.1.1 then
            q.1.2.2.getD y (2 * q.1.1.1.1.1.1.1.1)
          else (List.range (2 * q.1.1.1.1.1.1.1.1)).foldl (fun best x ↦
            if best < 2 * q.1.1.1.1.1.1.1.1 then best
            else if (q.1.2.1.getD x (2 * q.1.1.1.1.1.1.1.1) < 2 * q.1.1.1.1.1.1.1.1) &&
                resAdjBool q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2
                  q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 x y
              then x else best) (2 * q.1.1.1.1.1.1.1.1))
      encQ (encList encUnary) := by
    refine mapWithInput (range.comp hm2) ?_
    have hq := fst encQ encUnary; have hy := snd encQ encUnary
    have hdist : ComputableInPolyTime (fun qy : BFSQ × ℕ ↦ qy.1.1.2.1)
        (encPair encQ encUnary) (encList encUnary) := by fun_prop
    have hpar : ComputableInPolyTime (fun qy : BFSQ × ℕ ↦ qy.1.1.2.2)
        (encPair encQ encUnary) (encList encUnary) := by fun_prop
    have hdy := polyTime_listGetD_unary hdist hy (hm2.comp hq)
    have hpy := polyTime_listGetD_unary hpar hy (hm2.comp hq)
    have c1 := unary_lt' hdy (hm2.comp hq)
    refine (c1.ite' hpy computableInPolyTime_resBFSFindParent).of_enc_eq fun qy ↦
      congrArg encUnary ?_
    simp only [Function.comp_def, decide_eq_true_eq]
  exact hd'.prod hp'

private theorem computableInPolyTime_resBFS :
    ComputableInPolyTime
      (fun p : BFSG ↦
        resBFS p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair
        encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
        (encList encBool)) (encList encBool)) (encList (encList encUnary)))
      (encPair (encList encUnary) (encList encUnary)) := by
  let encG :=
    encPair (encPair (encPair (encPair (encPair (encPair
      encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
      (encList encBool)) (encList encBool)) (encList (encList encUnary))
  have hn : ComputableInPolyTime (fun p : BFSG ↦ p.1.1.1.1.1.1) encG encUnary := by fun_prop
  have hn2 := unary_mul.comp ((const 2).prod hn)
  have hS : PolyBounded (fun x ↦ (encG x).length) (fun x ↦ (encG x).length) := PolyBounded.self
  have hbound : PolyBounded (fun x ↦ (encG x).length)
      (fun x ↦ 2 * ((4 * (encG x).length + 2) * (2 * (encG x).length) + 2) + 1 +
        ((4 * (encG x).length + 4) * (2 * (encG x).length) + 2)) :=
    (PolyBounded.const 2 |>.mul (((PolyBounded.const 4 |>.mul hS |>.add
      (PolyBounded.const 2)).mul (PolyBounded.const 2 |>.mul hS)).add
      (PolyBounded.const 2))).add (PolyBounded.const 1) |>.add
      (((PolyBounded.const 4 |>.mul hS |>.add (PolyBounded.const 4)).mul
        (PolyBounded.const 2 |>.mul hS)).add (PolyBounded.const 2))
  let stepB : BFSG → List ℕ × List ℕ → ℕ → List ℕ × List ℕ := fun g st rnd ↦
    resBFSStep g.1.1.1.1.1.1 g.1.1.1.1.1.2 g.1.1.1.1.2 g.1.1.1.2 g.1.1.2 g.1.2 g.2 st rnd
  have hfold := (foldlWith_spec (step := stepB) id' (range.comp hn2)
    computableInPolyTime_resBFS_init computableInPolyTime_resBFSStep
    (fun g _ st ↦ (∀ x ∈ st.1, x ≤ 2 * g.1.1.1.1.1.1) ∧ (∀ x ∈ st.2, x ≤ 2 * g.1.1.1.1.1.1 + 1) ∧
      st.1.length = 2 * g.1.1.1.1.1.1 ∧ st.2.length = 2 * g.1.1.1.1.1.1)
    (fun g ↦ ⟨fun x hx ↦ by
        simp only [List.mem_map, List.mem_range] at hx
        rcases hx with ⟨y, _, rfl⟩; split_ifs <;> omega,
      fun x hx ↦ by
        simp only [List.mem_map, List.mem_range] at hx
        rcases hx with ⟨y, _, rfl⟩; split_ifs <;> omega,
      by simp, by simp⟩)
    (fun g _ st r hp hinv ↦ by
      dsimp only [stepB]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_,
        by simp [resBFSStep_def], by simp [resBFSStep_def]⟩
      · simp only [resBFSStep_def, List.mem_map, List.mem_range] at hx
        obtain ⟨y, _, rfl⟩ := hx
        have hfp := (foldl_findParent_spec (2 * g.1.1.1.1.1.1) fun x ↦
          decide (st.1.getD x (2 * g.1.1.1.1.1.1) < 2 * g.1.1.1.1.1.1) &&
            resAdjBool g.1.1.1.1.1.2 g.1.1.1.1.2 g.1.1.1.2 g.1.1.2 g.1.2 g.2 x y).1
        have hr : r ∈ List.range (2 * g.1.1.1.1.1.1) := hp.subset (by simp)
        have hrl : r < 2 * g.1.1.1.1.1.1 := List.mem_range.mp hr
        split_ifs <;> omega
      · simp only [resBFSStep_def, List.mem_map, List.mem_range] at hx
        obtain ⟨y, _, rfl⟩ := hx
        have hfp := (foldl_findParent_spec (2 * g.1.1.1.1.1.1) fun x ↦
          decide (st.1.getD x (2 * g.1.1.1.1.1.1) < 2 * g.1.1.1.1.1.1) &&
            resAdjBool g.1.1.1.1.1.2 g.1.1.1.1.2 g.1.1.1.2 g.1.1.2 g.1.2 g.2 x y).1
        split_ifs
        · have hy2 : y < 2 * g.1.1.1.1.1.1 := by omega
          by_cases hlt : y < st.2.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact hinv.2.1 _ (List.getElem_mem hlt)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            omega
        · omega)
    hbound
    (fun g _ st _ hinv ↦ by
      rw [length_encPair (enc₁ := encList encUnary) (enc₂ := encList encUnary)]
      have h1 := (length_encList_unary_le' st.1 (2 * g.1.1.1.1.1.1) hinv.1).trans (by
        rw [hinv.2.2.1])
      have h2 := (length_encList_unary_le' st.2 (2 * g.1.1.1.1.1.1 + 1) hinv.2.1).trans (by
        rw [hinv.2.2.2])
      have hn_le : g.1.1.1.1.1.1 ≤ (encG g).length := by enc_len [encG]
      nlinarith)).1
  exact hfold.of_enc_eq fun _ ↦ rfl

private lemma augmentAlongParent_bound {n : ℕ} (par : List ℕ) (startY : ℕ)
    {flow : List (List ℕ)} {M : ℕ}
    (hlen : flow.length = 2 * n) (hrows : ∀ r ∈ flow, r.length = 2 * n)
    (hM : ∀ u v, matAt flow u v ≤ M) :
    let fl' := augmentAlongParent n par startY flow
    fl'.length = 2 * n ∧ (∀ r ∈ fl', r.length = 2 * n) ∧
      (∀ u v, matAt fl' u v ≤ M + 2 * n) := by
  dsimp only
  rw [augmentAlongParent_def]
  dsimp only
  let stepA : ℕ × List (List ℕ) → ℕ → ℕ × List (List ℕ) := fun acc _ ↦
    let y := acc.1; let fl := acc.2
    if y < 2 * n then
      let x := par.getD y (2 * n)
      if x < 2 * n then
        let fl' := if 0 < matAt fl y x then setNatMat (2 * n) fl y x (matAt fl y x - 1)
          else setNatMat (2 * n) fl x y (matAt fl x y + 1)
        (x, fl')
      else (2 * n, fl)
    else acc
  let P : ℕ → ℕ × List (List ℕ) → Prop := fun k acc ↦
    acc.2.length = 2 * n ∧ (∀ r ∈ acc.2, r.length = 2 * n) ∧ ∀ u v, matAt acc.2 u v ≤ M + k
  have hfold : ∀ (l : List ℕ) (k : ℕ) (acc : ℕ × List (List ℕ)),
      P k acc → P (k + l.length) (l.foldl stepA acc) := by
    intro l
    induction l with
    | nil => intro k acc h; simpa using h
    | cons a t ih =>
      intro k acc h
      have h1 : P (k + 1) (stepA acc a) := by
        dsimp only [stepA]
        split_ifs with hy hx hpos
        · refine ⟨(setNatMat_length (m := 2 * n) _ _ _ _).1,
            (setNatMat_length (m := 2 * n) _ _ _ _).2, fun u v ↦ ?_⟩
          by_cases huv : u < 2 * n ∧ v < 2 * n
          · rw [matAt_setNatMat _ huv.1 huv.2]
            split_ifs
            · have := h.2.2 acc.1 (par.getD acc.1 (2 * n)); omega
            · have := h.2.2 u v; omega
          · rw [matAt_eq_zero_of_out' (setNatMat_length (m := 2 * n) _ _ _ _).1
              (setNatMat_length (m := 2 * n) _ _ _ _).2 huv]; omega
        · refine ⟨(setNatMat_length (m := 2 * n) _ _ _ _).1,
            (setNatMat_length (m := 2 * n) _ _ _ _).2, fun u v ↦ ?_⟩
          by_cases huv : u < 2 * n ∧ v < 2 * n
          · rw [matAt_setNatMat _ huv.1 huv.2]
            split_ifs
            · have := h.2.2 (par.getD acc.1 (2 * n)) acc.1; omega
            · have := h.2.2 u v; omega
          · rw [matAt_eq_zero_of_out' (setNatMat_length (m := 2 * n) _ _ _ _).1
              (setNatMat_length (m := 2 * n) _ _ _ _).2 huv]; omega
        · exact ⟨h.1, h.2.1, fun u v ↦ (h.2.2 u v).trans (Nat.le_succ _)⟩
        · exact ⟨h.1, h.2.1, fun u v ↦ (h.2.2 u v).trans (Nat.le_succ _)⟩
      simpa [List.foldl_cons, Nat.add_assoc, Nat.add_comm 1 t.length] using ih (k + 1) _ h1
  simpa [stepA] using hfold (List.range (2 * n)) 0 (startY, flow) ⟨hlen, hrows, hM⟩

private theorem computableInPolyTime_augmentStep :
    ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ ↦
        if q.1.2.1 < 2 * q.1.1.1.1 then
          let x := q.1.1.1.2.getD q.1.2.1 (2 * q.1.1.1.1)
          if x < 2 * q.1.1.1.1 then
            (x, if 0 < matAt q.1.2.2 q.1.2.1 x then
              setNatMat (2 * q.1.1.1.1) q.1.2.2 q.1.2.1 x (matAt q.1.2.2 q.1.2.1 x - 1)
            else setNatMat (2 * q.1.1.1.1) q.1.2.2 x q.1.2.1 (matAt q.1.2.2 x q.1.2.1 + 1))
          else (2 * q.1.1.1.1, q.1.2.2)
        else q.1.2)
      (encPair (encPair
        (encPair (encPair encUnary (encList encUnary))
          (encPair encUnary (encList (encList encUnary))))
        (encPair encUnary (encList (encList encUnary)))) encUnary)
      (encPair encUnary (encList (encList encUnary))) := by
  let encA :=
    encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encList (encList encUnary)))
  let encQ := encPair (encPair encA (encPair encUnary (encList (encList encUnary)))) encUnary
  have hm2 : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ ↦ 2 * q.1.1.1.1)
      encQ encUnary := by
    have hn : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ ↦ q.1.1.1.1)
        encQ encUnary := by fun_prop
    exact unary_mul.comp ((const 2).prod hn)
  have hacc : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ ↦ q.1.2)
      encQ (encPair encUnary (encList (encList encUnary))) := by fun_prop
  have hy : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ ↦ q.1.2.1)
      encQ encUnary := by fun_prop
  have hfl : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ ↦ q.1.2.2)
      encQ (encList (encList encUnary)) := by fun_prop
  have hpar : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ × List (List ℕ)) × (ℕ × List (List ℕ))) × ℕ ↦ q.1.1.1.2)
      encQ (encList encUnary) := by fun_prop
  have hx := polyTime_listGetD_unary hpar hy hm2
  have hfyx := computableInPolyTime_matAt.comp ((hfl.prod hy).prod hx)
  have hfxy := computableInPolyTime_matAt.comp ((hfl.prod hx).prod hy)
  have hdec := computableInPolyTime_setNatMat.comp
    ((((hm2.prod hfl).prod hy).prod hx).prod (unary_sub.comp (hfyx.prod (const 1))))
  have hinc := computableInPolyTime_setNatMat.comp
    ((((hm2.prod hfl).prod hx).prod hy).prod (unary_add' hfxy (const 1)))
  have hfl' := (unary_lt' (const 0) hfyx).ite' hdec hinc
  refine ((unary_lt' hy hm2).ite' ((unary_lt' hx hm2).ite' (hx.prod hfl') (hm2.prod hfl))
    hacc).of_enc_eq fun q ↦ congrArg (encPair encUnary (encList (encList encUnary))) ?_
  dsimp only [Function.comp_def]
  simp only [decide_eq_true_eq]

private theorem computableInPolyTime_augmentAlongParent :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ × List (List ℕ) ↦
        augmentAlongParent p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encList encUnary))
        (encPair encUnary (encList (encList encUnary))))
      (encList (encList encUnary)) := by
  simp only [augmentAlongParent_def]
  let encA :=
    encPair (encPair encUnary (encList encUnary)) (encPair encUnary (encList (encList encUnary)))
  have hnA : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ × List (List ℕ) ↦ p.1.1)
      encA encUnary := by fun_prop
  have hm2A := unary_mul.comp ((const 2).prod hnA)
  have hinitA : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ × List (List ℕ) ↦ (p.2.1, p.2.2))
      encA (encPair encUnary (encList (encList encUnary))) := by fun_prop
  have hS : PolyBounded (fun a ↦ (encA a).length) (fun a ↦ (encA a).length) := PolyBounded.self
  have hbound : PolyBounded (fun a ↦ (encA a).length)
      (fun a ↦ 4 * (encA a).length + 1 + (encA a).length +
        (((12 * (encA a).length + 4) * (2 * (encA a).length) + 6) *
          (2 * (encA a).length) + 2)) :=
    (((PolyBounded.const 4 |>.mul hS).add (PolyBounded.const 1)).add hS).add
      ((((PolyBounded.const 12 |>.mul hS |>.add (PolyBounded.const 4)).mul
        (PolyBounded.const 2 |>.mul hS) |>.add (PolyBounded.const 6)).mul
        (PolyBounded.const 2 |>.mul hS)).add (PolyBounded.const 2))
  let InvA : (ℕ × List ℕ) × ℕ × List (List ℕ) → List ℕ → ℕ × List (List ℕ) → Prop :=
    fun a consumed st ↦
      st.1 ≤ max a.2.1 (2 * a.1.1) ∧
      (st.2 = a.2.2 ∨ (st.2.length = 2 * a.1.1 ∧ ∀ r ∈ st.2, r.length = 2 * a.1.1)) ∧
      ∀ u v, matAt st.2 u v ≤ (encList (encList encUnary) a.2.2).length + consumed.length
  let stepA : ((ℕ × List ℕ) × ℕ × List (List ℕ)) → ℕ × List (List ℕ) → ℕ →
      ℕ × List (List ℕ) := fun a acc _ ↦
    if acc.1 < 2 * a.1.1 then
      let x := a.1.2.getD acc.1 (2 * a.1.1)
      if x < 2 * a.1.1 then
        (x, if 0 < matAt acc.2 acc.1 x then
          setNatMat (2 * a.1.1) acc.2 acc.1 x (matAt acc.2 acc.1 x - 1)
        else setNatMat (2 * a.1.1) acc.2 x acc.1 (matAt acc.2 x acc.1 + 1))
      else (2 * a.1.1, acc.2)
    else acc
  have hfold := (foldlWith_spec (step := stepA) id' (range.comp hm2A) hinitA
    computableInPolyTime_augmentStep InvA
    (fun a ↦ ⟨le_max_left _ _, Or.inl rfl,
      fun u v ↦ by simpa using matAt_le_length_encList a.2.2 u v⟩)
    (fun a consumed st _ _ hinv ↦ by
      dsimp only [stepA]
      simp only [InvA, List.length_append, List.length_cons, List.length_nil] at hinv ⊢
      split_ifs with hy hx hpos
      · refine ⟨by omega, Or.inr ⟨(setNatMat_length (m := 2 * a.1.1) _ _ _ _).1,
            (setNatMat_length (m := 2 * a.1.1) _ _ _ _).2⟩, fun u v ↦ ?_⟩
        by_cases huv : u < 2 * a.1.1 ∧ v < 2 * a.1.1
        · rw [matAt_setNatMat _ huv.1 huv.2]
          split_ifs
          · have := hinv.2.2 st.1 (a.1.2.getD st.1 (2 * a.1.1)); omega
          · have := hinv.2.2 u v; omega
        · rw [matAt_eq_zero_of_out' (setNatMat_length (m := 2 * a.1.1) _ _ _ _).1
            (setNatMat_length (m := 2 * a.1.1) _ _ _ _).2 huv]; omega
      · refine ⟨by omega, Or.inr ⟨(setNatMat_length (m := 2 * a.1.1) _ _ _ _).1,
            (setNatMat_length (m := 2 * a.1.1) _ _ _ _).2⟩, fun u v ↦ ?_⟩
        by_cases huv : u < 2 * a.1.1 ∧ v < 2 * a.1.1
        · rw [matAt_setNatMat _ huv.1 huv.2]
          split_ifs
          · have := hinv.2.2 (a.1.2.getD st.1 (2 * a.1.1)) st.1; omega
          · have := hinv.2.2 u v; omega
        · rw [matAt_eq_zero_of_out' (setNatMat_length (m := 2 * a.1.1) _ _ _ _).1
            (setNatMat_length (m := 2 * a.1.1) _ _ _ _).2 huv]; omega
      · exact ⟨le_max_right _ _, hinv.2.1, fun u v ↦ by
          dsimp only; have := hinv.2.2 u v; omega⟩
      · exact ⟨hinv.1, hinv.2.1, fun u v ↦ by have := hinv.2.2 u v; omega⟩)
    hbound
    (fun a consumed st hk hinv ↦ by
      rw [length_encPair (enc₁ := encUnary) (enc₂ := encList (encList encUnary))]
      have hn_le : a.1.1 ≤ (encA a).length := by enc_len [encA]
      have hs_le : a.2.1 ≤ (encA a).length := by enc_len [encA]
      have hm_le : (encList (encList encUnary) a.2.2).length ≤ (encA a).length := by enc_len [encA]
      have hk_le := hk.length_le
      simp only [Function.comp_def, List.length_range] at hk_le
      have h1 : (encUnary st.1).length ≤ 2 * (encA a).length := by
        simp only [encUnary_apply, List.length_replicate]; omega
      have h2 : (encList (encList encUnary) st.2).length ≤ (encA a).length +
          (((12 * (encA a).length + 4) * (2 * (encA a).length) + 6) *
            (2 * (encA a).length) + 2) := by
        rcases hinv.2.1 with heq | ⟨hlen, hrows⟩
        · rw [heq]; omega
        · have hB : ∀ r ∈ st.2, ∀ x ∈ r, x ≤ 3 * (encA a).length := by
            intro r hr x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
            have hmat : matAt st.2 i j = st.2[i][j] := by
              simp [matAt_def, List.getD_eq_getElem?_getD, hi, hj]
            have := hinv.2.2 i j
            omega
          have hl := length_encList_mat_le st.2 (2 * a.1.1) (3 * (encA a).length) hrows hB
          rw [hlen] at hl
          have h2a : 2 * a.1.1 ≤ 2 * (encA a).length := by omega
          have hm1 : ((4 * (3 * (encA a).length) + 4) * (2 * a.1.1) + 6) * (2 * a.1.1) + 2 ≤
              ((12 * (encA a).length + 4) * (2 * (encA a).length) + 6) *
                (2 * (encA a).length) + 2 := by
            rw [show 4 * (3 * (encA a).length) + 4 = 12 * (encA a).length + 4 by ring]
            have ha1 : (12 * (encA a).length + 4) * (2 * a.1.1) + 6 ≤
                (12 * (encA a).length + 4) * (2 * (encA a).length) + 6 := by
              have := Nat.mul_le_mul_left (12 * (encA a).length + 4) h2a
              omega
            have ha2 := Nat.mul_le_mul ha1 h2a
            omega
          omega
      omega)).1
  exact ((snd encUnary (encList (encList encUnary))).comp hfold).of_enc_eq fun _ ↦ rfl

private abbrev SepIn :=
  (((((ℕ × List (List Bool)) × List Bool) × List Bool) × List Bool) × List Bool) × ℕ

private abbrev SepSt := (Bool × List Bool) × List (List ℕ)

private abbrev SepQ := (SepIn × SepSt) × ℕ

private theorem computableInPolyTime_hasEdgeBetween :
    ComputableInPolyTime
      (fun p : SepIn ↦ hasEdgeBetween p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.2 p.1.2)
      (encPair (encPair (encPair (encPair (encPair (encPair
        encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
        (encList encBool)) (encList encBool)) encUnary)
      encBool := by
  simp only [hasEdgeBetween_def]
  let encIn :=
    encPair (encPair (encPair (encPair (encPair (encPair
      encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
      (encList encBool)) (encList encBool)) encUnary
  have hn : ComputableInPolyTime (fun p : SepIn ↦ p.1.1.1.1.1.1) encIn encUnary := by fun_prop
  refine anyWithInput (range.comp hn) ?_
  have hq : ComputableInPolyTime (fun q : SepIn × ℕ ↦ q.1) (encPair encIn encUnary) encIn := by
    fun_prop
  have hu : ComputableInPolyTime (fun q : SepIn × ℕ ↦ q.2) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hwm : ComputableInPolyTime (fun q : SepIn × ℕ ↦ q.1.1.1.1.1.2)
      (encPair encIn encUnary) (encList encBool) := by fun_prop
  have hs1 : ComputableInPolyTime (fun q : SepIn × ℕ ↦ q.1.1.1.2)
      (encPair encIn encUnary) (encList encBool) := by fun_prop
  have h1 := bool_and' (listGetDWithInput hwm hu false) (listGetDWithInput hs1 hu false)
  have h2 : ComputableInPolyTime
      (fun q : SepIn × ℕ ↦
        (List.range q.1.1.1.1.1.1.1).any fun v ↦
          q.1.1.1.1.1.2.getD v false && q.1.1.2.getD v false &&
            adjAt q.1.1.1.1.1.1.2 q.2 v)
      (encPair encIn encUnary) encBool := by
    refine anyWithInput (range.comp (hn.comp hq)) ?_
    have hv : ComputableInPolyTime (fun r : (SepIn × ℕ) × ℕ ↦ r.2)
        (encPair (encPair encIn encUnary) encUnary) encUnary := by fun_prop
    have hadj : ComputableInPolyTime (fun r : (SepIn × ℕ) × ℕ ↦ r.1.1.1.1.1.1.1.2)
        (encPair (encPair encIn encUnary) encUnary) (encList (encList encBool)) := by fun_prop
    have hwm2 : ComputableInPolyTime (fun r : (SepIn × ℕ) × ℕ ↦ r.1.1.1.1.1.1.2)
        (encPair (encPair encIn encUnary) encUnary) (encList encBool) := by fun_prop
    have hs2v : ComputableInPolyTime (fun r : (SepIn × ℕ) × ℕ ↦ r.1.1.1.2)
        (encPair (encPair encIn encUnary) encUnary) (encList encBool) := by fun_prop
    have hu2 : ComputableInPolyTime (fun r : (SepIn × ℕ) × ℕ ↦ r.1.2)
        (encPair (encPair encIn encUnary) encUnary) encUnary := by fun_prop
    have hadjv := computableInPolyTime_adjAt.comp ((hadj.prod hu2).prod hv)
    exact (bool_and' (bool_and' (listGetDWithInput hwm2 hv false) (listGetDWithInput hs2v hv false))
      hadjv).of_enc_eq fun _ ↦ rfl
  exact (bool_and' h1 h2).of_enc_eq fun _ ↦ rfl

private abbrev sepEncIn :=
  encPair (encPair (encPair (encPair (encPair (encPair
    encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
    (encList encBool)) (encList encBool)) encUnary

private abbrev sepEncSt :=
  encPair (encPair encBool (encList encBool)) (encList (encList encUnary))

private abbrev sepEncQ := encPair (encPair sepEncIn sepEncSt) encUnary

private theorem computableInPolyTime_sepAugSink :
    ComputableInPolyTime
      (fun q : SepQ ↦
        (List.range q.1.1.1.1.1.1.1.1).foldl (fun acc t ↦
          if acc < q.1.1.1.1.1.1.1.1 then acc
          else if q.1.1.1.2.getD t false &&
              decide ((resBFS q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2
                q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.2.2).1.getD (2 * t)
                (2 * q.1.1.1.1.1.1.1.1) < 2 * q.1.1.1.1.1.1.1.1)
            then t else acc) q.1.1.1.1.1.1.1.1)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
        encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
        (encList encBool)) (encList encBool)) encUnary)
        (encPair (encPair encBool (encList encBool)) (encList (encList encUnary)))) encUnary)
      encUnary := by
  let encIn := sepEncIn
  let encSt := sepEncSt
  let encQ := sepEncQ
  have hn' : ComputableInPolyTime (fun q : SepQ ↦ q.1.1.1.1.1.1.1.1) encQ encUnary := by
    fun_prop
  have hm2 := unary_mul.comp ((const 2).prod hn')
  have hfl : ComputableInPolyTime (fun q : SepQ ↦ q.1.2.2) encQ (encList (encList encUnary)) := by
    fun_prop
  have hg : ComputableInPolyTime (fun q : SepQ ↦ q.1.1.1) encQ
      (encPair (encPair (encPair (encPair (encPair
        encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
        (encList encBool)) (encList encBool)) := by fun_prop
  have hdist := (fst (encList encUnary) (encList encUnary)).comp
    (computableInPolyTime_resBFS.comp (hg.prod hfl))
  have hfstep : ComputableInPolyTime
      (fun z : (SepQ × ℕ) × ℕ ↦
        if z.1.2 < z.1.1.1.1.1.1.1.1.1.1 then z.1.2
        else if z.1.1.1.1.1.2.getD z.2 false &&
            decide ((resBFS z.1.1.1.1.1.1.1.1.1.1 z.1.1.1.1.1.1.1.1.1.2 z.1.1.1.1.1.1.1.1.2
              z.1.1.1.1.1.1.1.2 z.1.1.1.1.1.1.2 z.1.1.1.1.1.2 z.1.1.1.2.2).1.getD (2 * z.2)
              (2 * z.1.1.1.1.1.1.1.1.1.1) < 2 * z.1.1.1.1.1.1.1.1.1.1)
          then z.2 else z.1.2)
      (encPair (encPair encQ encUnary) encUnary) encUnary := by
    let encZ := encPair (encPair encQ encUnary) encUnary
    have hq : ComputableInPolyTime (fun z : (SepQ × ℕ) × ℕ ↦ z.1.1) encZ encQ := by fun_prop
    have hbest : ComputableInPolyTime (fun z : (SepQ × ℕ) × ℕ ↦ z.1.2) encZ encUnary := by
      fun_prop
    have ht : ComputableInPolyTime (fun z : (SepQ × ℕ) × ℕ ↦ z.2) encZ encUnary := by fun_prop
    have hs2 : ComputableInPolyTime (fun z : (SepQ × ℕ) × ℕ ↦ z.1.1.1.1.1.2)
        encZ (encList encBool) := by fun_prop
    have c1 := unary_lt' hbest (hn'.comp hq)
    have cs2 := listGetDWithInput hs2 ht false
    have cdt := unary_lt' (polyTime_listGetD_unary (hdist.comp hq)
      (unary_mul.comp ((const 2).prod ht)) (hm2.comp hq)) (hm2.comp hq)
    refine (c1.ite' hbest ((bool_and' cs2 cdt).ite' ht hbest)).of_enc_eq fun z ↦
      congrArg encUnary ?_
    simp only [Function.comp_def, decide_eq_true_eq]
  have hS : PolyBounded (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) := PolyBounded.self
  let stepS : SepQ → ℕ → ℕ → ℕ := fun q acc t ↦
    if acc < q.1.1.1.1.1.1.1.1 then acc
    else if q.1.1.1.2.getD t false &&
        decide ((resBFS q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2
          q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.2.2).1.getD (2 * t)
          (2 * q.1.1.1.1.1.1.1.1) < 2 * q.1.1.1.1.1.1.1.1)
      then t else acc
  exact (foldlWith_spec (step := stepS) id' (range.comp hn') hn' hfstep
    (fun q _ acc ↦ acc ≤ q.1.1.1.1.1.1.1.1) (fun _ ↦ le_rfl)
    (fun q _ acc t hp hle ↦ by
      dsimp only [stepS]; split_ifs
      · exact hle
      · have ht : t ∈ List.range q.1.1.1.1.1.1.1.1 := hp.subset (by simp)
        simp only [List.mem_range] at ht; omega
      · exact hle)
    hS (fun q _ acc _ hle ↦ by
      simp only [encUnary_apply, List.length_replicate]
      have : q.1.1.1.1.1.1.1.1 ≤ (encQ q).length := by enc_len [encQ, encIn]
      omega)).1

private theorem computableInPolyTime_sepAugStep :
    ComputableInPolyTime
      (fun q : SepQ ↦
        sepAugStep q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2
          q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
        encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
        (encList encBool)) (encList encBool)) encUnary)
        (encPair (encPair encBool (encList encBool)) (encList (encList encUnary)))) encUnary)
      (encPair (encPair encBool (encList encBool)) (encList (encList encUnary))) := by
  simp only [sepAugStep_def]
  let encIn := sepEncIn
  let encSt := sepEncSt
  let encQ := sepEncQ
  have hacc : ComputableInPolyTime (fun q : SepQ ↦ q.1.2) encQ encSt := by fun_prop
  have hflag : ComputableInPolyTime (fun q : SepQ ↦ q.1.2.1.1) encQ encBool := by fun_prop
  have hsep : ComputableInPolyTime (fun q : SepQ ↦ q.1.2.1.2) encQ (encList encBool) := by
    fun_prop
  have hfl : ComputableInPolyTime (fun q : SepQ ↦ q.1.2.2) encQ (encList (encList encUnary)) := by
    fun_prop
  have hn' : ComputableInPolyTime (fun q : SepQ ↦ q.1.1.1.1.1.1.1.1) encQ encUnary := by
    fun_prop
  have hm2 := unary_mul.comp ((const 2).prod hn')
  have hg : ComputableInPolyTime (fun q : SepQ ↦ q.1.1.1) encQ
      (encPair (encPair (encPair (encPair (encPair
        encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
        (encList encBool)) (encList encBool)) := by fun_prop
  have hbfs := computableInPolyTime_resBFS.comp (hg.prod hfl)
  have hdist := (fst (encList encUnary) (encList encUnary)).comp hbfs
  have hpar := (snd (encList encUnary) (encList encUnary)).comp hbfs
  have hsink := computableInPolyTime_sepAugSink
  have hsink_lt := unary_lt' hsink hn'
  have hflow' := computableInPolyTime_augmentAlongParent.comp
    ((hn'.prod hpar).prod ((unary_mul.comp ((const 2).prod hsink)).prod hfl))
  have hres1 := ((const (encOut := encBool) false).prod hsep).prod hflow'
  have hsepMask : ComputableInPolyTime
      (fun q : SepQ ↦
        (List.range q.1.1.1.1.1.1.1.1).map fun i ↦
          q.1.1.1.1.1.1.2.getD i false && !q.1.1.1.1.1.2.getD i false &&
            ((resBFS q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2
              q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.2.2).1.getD (2 * i)
              (2 * q.1.1.1.1.1.1.1.1) < 2 * q.1.1.1.1.1.1.1.1) &&
            ((resBFS q.1.1.1.1.1.1.1.1 q.1.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2
              q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.2.2).1.getD (2 * i + 1)
              (2 * q.1.1.1.1.1.1.1.1) == 2 * q.1.1.1.1.1.1.1.1))
      encQ (encList encBool) := by
    refine mapWithInput (range.comp hn') ?_
    have hq : ComputableInPolyTime (fun qi : SepQ × ℕ ↦ qi.1) (encPair encQ encUnary) encQ := by
      fun_prop
    have hi : ComputableInPolyTime (fun qi : SepQ × ℕ ↦ qi.2) (encPair encQ encUnary) encUnary := by
      fun_prop
    have hwm : ComputableInPolyTime (fun qi : SepQ × ℕ ↦ qi.1.1.1.1.1.1.1.2)
        (encPair encQ encUnary) (encList encBool) := by fun_prop
    have hsm : ComputableInPolyTime (fun qi : SepQ × ℕ ↦ qi.1.1.1.1.1.1.2)
        (encPair encQ encUnary) (encList encBool) := by fun_prop
    have hwi := listGetDWithInput hwm hi false
    have hsmi := bool_not.comp (listGetDWithInput hsm hi false)
    have hd2i := unary_lt' (polyTime_listGetD_unary (hdist.comp hq)
      (unary_mul.comp ((const 2).prod hi)) (hm2.comp hq)) (hm2.comp hq)
    have hd2i1 := unary_beq (polyTime_listGetD_unary (hdist.comp hq)
      (unary_add' (unary_mul.comp ((const 2).prod hi)) (const 1)) (hm2.comp hq))
      (hm2.comp hq)
    refine (bool_and' (bool_and' (bool_and' hwi hsmi) hd2i) hd2i1).of_enc_eq fun _ ↦
      congrArg encBool ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_def, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
  have hres2 := ((const (encOut := encBool) true).prod hsepMask).prod hfl
  refine (hflag.ite' hacc (hsink_lt.ite' hres1 hres2)).of_enc_eq fun _ ↦ congrArg encSt ?_
  have hbeq : ∀ a b : ℕ, (a == b) = decide (a = b) :=
    fun _ _ ↦ Bool.eq_iff_iff.mpr (by simp)
  simp only [Function.comp_def, hbeq, decide_eq_true_eq]

theorem computableInPolyTime_minVertexSep :
    ComputableInPolyTime
      (fun p : (((((ℕ × List (List Bool)) × List Bool) × List Bool) × List Bool) × List Bool) ×
          ℕ ↦
        minVertexSep p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encPair
        encUnary (encList (encList encBool))) (encList encBool)) (encList encBool))
        (encList encBool)) (encList encBool)) encUnary)
      (encPair encBool (encList encBool)) := by
  simp only [minVertexSep_def]
  let encIn := sepEncIn
  let encSt := sepEncSt
  have hb : ComputableInPolyTime (fun p : SepIn ↦ p.2) encIn encUnary := by fun_prop
  have hn : ComputableInPolyTime (fun p : SepIn ↦ p.1.1.1.1.1.1) encIn encUnary := by fun_prop
  have hn2 := unary_mul.comp ((const 2).prod hn)
  have hinit : ComputableInPolyTime
      (fun p : SepIn ↦
        ((false, List.replicate p.1.1.1.1.1.1 false),
          List.replicate (2 * p.1.1.1.1.1.1) (List.replicate (2 * p.1.1.1.1.1.1) 0)))
      encIn encSt :=
    ((const (encOut := encBool) false).prod
      (replicate hn (const (encOut := encBool) false))).prod
      (replicate hn2 (replicate hn2 (const (encOut := encUnary) 0)))
  have hS : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ (encIn p).length) := PolyBounded.self
  have hbound : PolyBounded (fun p ↦ (encIn p).length)
      (fun p ↦ (8 * (encIn p).length + 11) +
        (((4 * (((encIn p).length + 1) * (2 * (encIn p).length)) + 4) *
          (2 * (encIn p).length) + 6) * (2 * (encIn p).length) + 2)) :=
    (PolyBounded.const 8 |>.mul hS |>.add (PolyBounded.const 11)).add
      (((((PolyBounded.const 4 |>.mul ((hS.add (PolyBounded.const 1)).mul
        (PolyBounded.const 2 |>.mul hS))).add (PolyBounded.const 4)).mul
        (PolyBounded.const 2 |>.mul hS) |>.add (PolyBounded.const 6)).mul
        (PolyBounded.const 2 |>.mul hS)).add (PolyBounded.const 2))
  let InvM : SepIn → List ℕ → SepSt → Prop := fun p consumed st ↦
    st.1.2.length = p.1.1.1.1.1.1 ∧ st.2.length = 2 * p.1.1.1.1.1.1 ∧
    (∀ r ∈ st.2, r.length = 2 * p.1.1.1.1.1.1) ∧
    ∀ u v, matAt st.2 u v ≤ consumed.length * (2 * p.1.1.1.1.1.1)
  let stepM : SepIn → SepSt → ℕ → SepSt := fun p st r ↦
    sepAugStep p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 st r
  have hfold := (foldlWith_spec (step := stepM) id' (range.comp (unary_add' hb (const 1))) hinit
    computableInPolyTime_sepAugStep InvM
    (fun p ↦ ⟨by simp, by simp,
      fun r hr ↦ by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hr; simp,
      fun u v ↦ by
        simp only [matAt_def, List.getD_eq_getElem?_getD, List.getElem?_replicate,
          List.length_nil, zero_mul]
        by_cases hu : u < 2 * p.1.1.1.1.1.1 <;> by_cases hv : v < 2 * p.1.1.1.1.1.1 <;>
          simp [hu, hv]⟩)
    (fun p consumed st _ _ hinv ↦ by
      dsimp only [InvM, stepM] at hinv ⊢
      rw [sepAugStep_def]
      dsimp only
      split_ifs
      · refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun u v ↦ ?_⟩
        have := hinv.2.2.2 u v; simp only [List.length_append, List.length_cons, List.length_nil]
        exact this.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      · have haug := augmentAlongParent_bound
          (resBFS p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 st.2).2
          (2 * (List.foldl (fun acc t ↦ if acc < p.1.1.1.1.1.1 then acc
            else if p.1.2.getD t false &&
                decide ((resBFS p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2
                  st.2).1.getD (2 * t) (2 * p.1.1.1.1.1.1) < 2 * p.1.1.1.1.1.1)
              then t else acc) p.1.1.1.1.1.1 (List.range p.1.1.1.1.1.1)))
          hinv.2.1 hinv.2.2.1 hinv.2.2.2
        refine ⟨hinv.1, haug.1, haug.2.1, fun u v ↦ ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil]
        calc matAt _ u v ≤ consumed.length * (2 * p.1.1.1.1.1.1) + 2 * p.1.1.1.1.1.1 :=
              haug.2.2 u v
          _ = (consumed.length + 1) * (2 * p.1.1.1.1.1.1) := by ring
      · refine ⟨by simp, hinv.2.1, hinv.2.2.1, fun u v ↦ ?_⟩
        have := hinv.2.2.2 u v; simp only [List.length_append, List.length_cons, List.length_nil]
        exact this.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    hbound
    (fun p consumed st hk hinv ↦ by
      rw [length_encPair (enc₁ := encPair encBool (encList encBool))
          (enc₂ := encList (encList encUnary)),
        length_encPair (enc₁ := encBool) (enc₂ := encList encBool)]
      have hn_le : p.1.1.1.1.1.1 ≤ (encIn p).length := by enc_len [encIn]
      have hb_le : p.2 ≤ (encIn p).length := by enc_len [encIn]
      have hk_le := hk.length_le
      simp only [Function.comp_def, List.length_range] at hk_le
      have h1 : (encBool st.1.1).length ≤ 1 := by cases st.1.1 <;> simp
      have h2 := (length_encList_bool_le' st.1.2).trans (by rw [hinv.1])
      have hB : ∀ r ∈ st.2, ∀ x ∈ r, x ≤ (p.2 + 1) * (2 * p.1.1.1.1.1.1) := by
        intro r hr x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hmat : matAt st.2 i j = st.2[i][j] := by
          simp [matAt_def, List.getD_eq_getElem?_getD, hi, hj]
        have := (hinv.2.2.2 i j).trans (Nat.mul_le_mul_right _ hk_le)
        omega
      have h3 := (length_encList_mat_le st.2 (2 * p.1.1.1.1.1.1)
        ((p.2 + 1) * (2 * p.1.1.1.1.1.1)) hinv.2.2.1 hB).trans (by
          rw [hinv.2.1])
      have h2n : 2 * p.1.1.1.1.1.1 ≤ 2 * (encIn p).length := by omega
      have hp1 : p.2 + 1 ≤ (encIn p).length + 1 := by omega
      have hprod : (p.2 + 1) * (2 * p.1.1.1.1.1.1) ≤
          ((encIn p).length + 1) * (2 * (encIn p).length) := Nat.mul_le_mul hp1 h2n
      have ha1 : 4 * ((p.2 + 1) * (2 * p.1.1.1.1.1.1)) + 4 ≤
          4 * (((encIn p).length + 1) * (2 * (encIn p).length)) + 4 := by omega
      have ha2 : (4 * ((p.2 + 1) * (2 * p.1.1.1.1.1.1)) + 4) * (2 * p.1.1.1.1.1.1) + 6 ≤
          (4 * (((encIn p).length + 1) * (2 * (encIn p).length)) + 4) *
            (2 * (encIn p).length) + 6 :=
        Nat.add_le_add_right (Nat.mul_le_mul ha1 h2n) 6
      have hm1 : ((4 * ((p.2 + 1) * (2 * p.1.1.1.1.1.1)) + 4) * (2 * p.1.1.1.1.1.1) + 6) *
            (2 * p.1.1.1.1.1.1) + 2 ≤
          ((4 * (((encIn p).length + 1) * (2 * (encIn p).length)) + 4) *
            (2 * (encIn p).length) + 6) * (2 * (encIn p).length) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul ha2 h2n) 2
      omega)).1
  have hres0 := (const (encOut := encBool) false).prod
    (replicate hn (const (encOut := encBool) false))
  exact (computableInPolyTime_hasEdgeBetween.ite' hres0
    ((fst (encPair encBool (encList encBool)) (encList (encList encUnary))).comp hfold)).of_enc_eq
    fun _ ↦ rfl

end PolyTimeSep

end Papers.arxiv_2111_06267


