module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.IntervalExchangeTerm

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic


/-!
# Section 6.4 (continued): Polynomial-Time Single-Step Rauzy–Veech Certificates

This module establishes polynomial-time computability of the list primitives, `WeightedIIET`
evaluators, `UndoRec` constructors, and the single accelerated Rauzy–Veech reduction step
`rvStep` (`Papers.arxiv_2112_11607.computableInPolyTime_rvStep`).
-/

namespace Papers.arxiv_2112_11607

open Turing.MultiTapeTM

/-! ### Part 2: Polynomial-time primitives for `Nat` and `List ℕ` -/

public theorem computableInPolyTime_unaryToBinary :
    ComputableInPolyTime (fun n : ℕ => n) encUnary encNat := by
  have h : ComputableInPolyTime (fun n : ℕ => (List.replicate n (1 : ℕ)).sum) encUnary encNat :=
    ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.replicate .id' (ComputableInPolyTime.const (encOut := encNat) 1))
  exact h.of_enc_eq fun n => by simp

public theorem computableInPolyTime_natGetD (d : ℕ) :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD p.2 d)
      (encPair (encList encNat) encNat) encNat := by
  have hl : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1)
      (encPair (encList encNat) encNat) (encList encNat) := by fun_prop
  have hi : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
      (encPair (encList encNat) encNat) encNat := by fun_prop
  have hmin : ComputableInPolyTime (fun p : List ℕ × ℕ => min p.1.length p.2)
      (encPair (encList encNat) encNat) encUnary :=
    ComputableInPolyTime.binary_min_unary' (by fun_prop) hi
  have hget : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD (min p.1.length p.2) d)
      (encPair (encList encNat) encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput hl hmin d
  refine hget.of_enc_eq fun p => congrArg encNat ?_
  by_cases h : p.2 < p.1.length
  · rw [Nat.min_eq_right (le_of_lt h)]
  · rw [Nat.min_eq_left (Nat.le_of_not_lt h)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

private theorem computableInPolyTime_natSet :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1.set p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) encNat) (encList encNat) := by
  let encIn := encPair (encPair (encList encNat) encNat) encNat
  have hl : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1)
      encIn (encList encNat) := by fun_prop
  have hi : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2) encIn encNat := by fun_prop
  have hv : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2) encIn encNat := by fun_prop
  have hlen : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1.length) encIn encUnary := by
    fun_prop
  have hu : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => min (p.1.1.length + 1) p.1.2)
      encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' (by fun_prop) hi
  have hlt : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => decide (min (p.1.1.length + 1) p.1.2 < p.1.1.length))
      encIn encBool :=
    ComputableInPolyTime.unary_lt.comp (hu.prod hlen)
  have htake : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => p.1.1.take (min (p.1.1.length + 1) p.1.2))
      encIn (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput hl hu
  have hdrop : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => p.1.1.drop (min (p.1.1.length + 1) p.1.2 + 1))
      encIn (encList encNat) :=
    ComputableInPolyTime.listDropWithInput hl (by fun_prop)
  have hcons : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => p.2 :: p.1.1.drop (min (p.1.1.length + 1) p.1.2 + 1))
      encIn (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (hv.prod hdrop)
  have hrep : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ =>
        p.1.1.take (min (p.1.1.length + 1) p.1.2) ++
          p.2 :: p.1.1.drop (min (p.1.1.length + 1) p.1.2 + 1))
      encIn (encList encNat) :=
    ComputableInPolyTime.listAppend' htake hcons
  refine (ComputableInPolyTime.ite hlt hrep hl).of_enc_eq fun p => congrArg (encList encNat) ?_
  rcases p with ⟨⟨l, i⟩, v⟩
  dsimp only
  by_cases h : i < l.length
  · have hm : min (l.length + 1) i = i := Nat.min_eq_right (by omega)
    rw [hm, decide_eq_true h]
    simp only [↓reduceIte]
    refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
    rw [List.getElem_set]
    by_cases hj : j < i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      have : i ≠ j := by omega
      simp [this]
    · by_cases hje : j = i
      · subst hje
        rw [List.getElem_append_right (by simp)]
        simp [Nat.min_eq_left (le_of_lt h)]
      · rw [List.getElem_append_right (by simp; omega)]
        have h1 : j - (l.take i).length = (j - i - 1) + 1 := by simp; omega
        have hi_ne : i ≠ j := by omega
        simp only [h1, List.getElem_cons_succ, List.getElem_drop, hi_ne, ↓reduceIte]
        congr 1; omega
  · have hm : ¬ (min (l.length + 1) i < l.length) := by omega
    rw [decide_eq_false hm]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact List.set_eq_of_length_le (Nat.le_of_not_lt h)

private theorem firstIdx_zipIdx_spec (l : List ℕ) (id : ℕ) :
    ∀ off : ℕ,
      let m := (l.zipIdx off).filter (fun p => decide (p.1 = id))
      (m = [] → id ∉ l) ∧
      (∀ v j rest, m = (v, j) :: rest →
        v = id ∧ off ≤ j ∧ ∃ hlt : j - off < l.length, l[j - off]'hlt = id ∧
        ∀ t (ht : t < j - off), l[t]'(Nat.lt_trans ht hlt) ≠ id) := by
  induction l with
  | nil =>
    intro off; simp
  | cons hd tl ih =>
    intro off
    simp only [List.zipIdx_cons, List.filter_cons]
    by_cases h : hd = id
    · subst h
      simp only [decide_true, ↓reduceIte]
      refine ⟨(fun hm => by cases hm), fun v j rest hcons => ?_⟩
      injection hcons with hp _
      injection hp with hv hj
      subst hv hj
      refine ⟨rfl, le_rfl, ⟨by simp, by simp, fun t ht => by omega⟩⟩
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hnil, hcons⟩ := ih (off + 1)
      refine ⟨fun hm => ?_, fun v j rest hm => ?_⟩
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact h rfl
        · exact hnil hm htl
      · obtain ⟨hv, hjge, hjlt, hget, hpre⟩ := hcons v j rest hm
        refine ⟨hv, by omega, ⟨by simp; omega, ?_, fun t ht => ?_⟩⟩
        · have hsub : j - off = (j - (off + 1)) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ]
          exact hget
        · cases t with
          | zero => simpa using h
          | succ t' =>
            simp only [List.getElem_cons_succ]
            exact hpre t' (by omega)

private theorem suffixAfter_eq_drop (l : List ℕ) (id : ℕ) :
    suffixAfter l id =
      l.drop ((((l.zipIdx).filter (fun p => decide (p.1 = id))).headD (0, l.length)).2 + 1) := by
  obtain ⟨hnil, hcons⟩ := firstIdx_zipIdx_spec l id 0
  cases hm : (l.zipIdx).filter (fun p => decide (p.1 = id)) with
  | nil =>
    have hnot : id ∉ l := hnil hm
    simp only [List.headD_nil]
    rw [List.drop_eq_nil_of_le (by omega)]
    clear hnil hcons hm
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      have hne : hd ≠ id := fun h => hnot (h ▸ List.mem_cons_self)
      simp only [suffixAfter_cons, hne, ↓reduceIte]
      exact ih (fun h => hnot (List.mem_cons_of_mem _ h))
  | cons p rest =>
    rcases p with ⟨v, j⟩
    obtain ⟨rfl, _, hjlt, hget, hpre⟩ := hcons v j rest hm
    simp only [Nat.sub_zero] at hjlt hget hpre
    simp only [List.headD_cons]
    clear hnil hcons hm
    induction l generalizing j with
    | nil => simp at hjlt
    | cons hd tl ih =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hget
        subst hget
        simp [suffixAfter_cons]
      | succ j' =>
        have hne : hd ≠ v := by simpa using hpre 0 (Nat.zero_lt_succ j')
        simp only [suffixAfter_cons, hne, ↓reduceIte, List.drop_succ_cons]
        exact ih j' (Nat.zero_le j') (by simp only [List.length_cons] at hjlt; omega) hget
          (fun t ht => hpre (t + 1) (Nat.succ_lt_succ ht))

private theorem firstIdx_zipIdx_cons_spec (l : List ℕ) (target : ℕ) (p : ℕ × ℕ)
    (rest : List (ℕ × ℕ)) (hm : (l.zipIdx).filter (fun q => decide (q.1 = target)) = p :: rest) :
    p.1 = target ∧ p.2 < l.length ∧ l[p.2]? = some target ∧
      ∀ t < p.2, l[t]? ≠ some target := by
  rcases p with ⟨v, j⟩
  obtain ⟨rfl, _, hjlt, hget, hpre⟩ := (firstIdx_zipIdx_spec l target 0).2 v j rest hm
  simp only [Nat.sub_zero] at hjlt hget hpre
  exact ⟨rfl, hjlt, by rw [List.getElem?_eq_getElem hjlt, hget], fun t ht => by
    rw [List.getElem?_eq_getElem (by omega)]; exact fun h => hpre t ht (Option.some.inj h)⟩

private theorem insertAfter_eq_take_drop (l : List ℕ) (target x : ℕ) :
    insertAfter l target x =
      let m := (l.zipIdx).filter (fun p => decide (p.1 = target))
      if m.isEmpty then l
      else
        let j := (m.headD (0, 0)).2
        l.take (j + 1) ++ x :: l.drop (j + 1) := by
  cases hm : (l.zipIdx).filter (fun p => decide (p.1 = target)) with
  | nil =>
    have hnot : target ∉ l := (firstIdx_zipIdx_spec l target 0).1 hm
    simp only [List.isEmpty_nil, ↓reduceIte]
    clear hm
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      have hne : hd ≠ target := fun h => hnot (h ▸ List.mem_cons_self)
      simp only [insertAfter_cons, hne, ↓reduceIte]
      exact congrArg (hd :: ·) (ih (fun h => hnot (List.mem_cons_of_mem _ h)))
  | cons p rest =>
    obtain ⟨_, hjlt, hget, hpre⟩ := firstIdx_zipIdx_cons_spec l target p rest hm
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
    generalize p.2 = j at hjlt hget hpre ⊢
    clear hm
    induction l generalizing j with
    | nil => simp at hjlt
    | cons hd tl ih =>
      cases j with
      | zero =>
        have hhd : hd = target := Option.some.inj hget
        subst hhd; simp [insertAfter_cons]
      | succ j' =>
        have hne : hd ≠ target := fun h => hpre 0 (Nat.zero_lt_succ j') (by simp [h])
        simp only [insertAfter_cons, hne, ↓reduceIte, List.take_succ_cons, List.drop_succ_cons,
          List.cons_append]
        exact congrArg (hd :: ·)
          (ih j' (by simp only [List.length_cons] at hjlt; omega) hget
            (fun t ht => hpre (t + 1) (Nat.succ_lt_succ ht)))

private theorem replaceElem_eq_take_drop (l : List ℕ) (old new : ℕ) :
    replaceElem l old new =
      let m := (l.zipIdx).filter (fun p => decide (p.1 = old))
      if m.isEmpty then l
      else
        let j := (m.headD (0, 0)).2
        l.take j ++ new :: l.drop (j + 1) := by
  cases hm : (l.zipIdx).filter (fun p => decide (p.1 = old)) with
  | nil =>
    have hnot : old ∉ l := (firstIdx_zipIdx_spec l old 0).1 hm
    simp only [List.isEmpty_nil, ↓reduceIte]
    clear hm
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      have hne : hd ≠ old := fun h => hnot (h ▸ List.mem_cons_self)
      simp only [replaceElem_cons, hne, ↓reduceIte]
      exact congrArg (hd :: ·) (ih (fun h => hnot (List.mem_cons_of_mem _ h)))
  | cons p rest =>
    obtain ⟨_, hjlt, hget, hpre⟩ := firstIdx_zipIdx_cons_spec l old p rest hm
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
    generalize p.2 = j at hjlt hget hpre ⊢
    clear hm
    induction l generalizing j with
    | nil => simp at hjlt
    | cons hd tl ih =>
      cases j with
      | zero =>
        have hhd : hd = old := Option.some.inj hget
        subst hhd; simp [replaceElem_cons]
      | succ j' =>
        have hne : hd ≠ old := fun h => hpre 0 (Nat.zero_lt_succ j') (by simp [h])
        simp only [replaceElem_cons, hne, ↓reduceIte, List.take_succ_cons, List.drop_succ_cons,
          List.cons_append]
        exact congrArg (hd :: ·)
          (ih j' (by simp only [List.length_cons] at hjlt; omega) hget
            (fun t ht => hpre (t + 1) (Nat.succ_lt_succ ht)))

private theorem posInOrder_eq_sum_take (lens ord : List ℕ) (id : ℕ) :
    posInOrder lens ord id =
      let m := (ord.zipIdx).filter (fun p => decide (p.1 = id))
      let j := if m.isEmpty then ord.length else (m.headD (0, 0)).2
      ((ord.take j).map fun h => lens.getD h 0).sum := by
  cases hm : (ord.zipIdx).filter (fun p => decide (p.1 = id)) with
  | nil =>
    have hnot : id ∉ ord := (firstIdx_zipIdx_spec ord id 0).1 hm
    simp only [List.isEmpty_nil, ↓reduceIte, List.take_length]
    clear hm
    induction ord with
    | nil => simp [posInOrder_nil]
    | cons hd tl ih =>
      have hne : hd ≠ id := fun h => hnot (h ▸ List.mem_cons_self)
      simp only [posInOrder_cons, hne, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih (fun h => hnot (List.mem_cons_of_mem _ h))]
  | cons p rest =>
    obtain ⟨_, hjlt, hget, hpre⟩ := firstIdx_zipIdx_cons_spec ord id p rest hm
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
    generalize p.2 = j at hjlt hget hpre ⊢
    clear hm
    induction ord generalizing j with
    | nil => simp at hjlt
    | cons hd tl ih =>
      cases j with
      | zero =>
        have hhd : hd = id := Option.some.inj hget
        subst hhd; simp [posInOrder_cons]
      | succ j' =>
        have hne : hd ≠ id := fun h => hpre 0 (Nat.zero_lt_succ j') (by simp [h])
        simp only [posInOrder_cons, hne, ↓reduceIte, List.take_succ_cons, List.map_cons,
          List.sum_cons]
        rw [ih j' (by simp only [List.length_cons] at hjlt; omega) hget
          (fun t ht => hpre (t + 1) (Nat.succ_lt_succ ht))]

private theorem findIntervalAux_eq_flat (lens ord : List ℕ) (x : ℕ) :
    findIntervalAux lens ord x 0 =
      let m := (ord.zipIdx).filter (fun p =>
        decide (x < ((ord.take (p.2 + 1)).map fun i => lens.getD i 0).sum))
      if m.isEmpty then (0, (ord.map fun i => lens.getD i 0).sum)
      else
        let p := m.headD (0, 0)
        (p.1, ((ord.take p.2).map fun i => lens.getD i 0).sum) := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      findIntervalAux lens l x acc =
        let m := (l.zipIdx).filter (fun p =>
          decide (x < acc + ((l.take (p.2 + 1)).map fun i => lens.getD i 0).sum))
        if m.isEmpty then (0, acc + (l.map fun i => lens.getD i 0).sum)
        else
          let p := m.headD (0, 0)
          (p.1, acc + ((l.take p.2).map fun i => lens.getD i 0).sum) := by
    intro l
    induction l with
    | nil => intro acc; simp [findIntervalAux_nil]
    | cons hd tl ih =>
      intro acc
      dsimp only
      simp only [findIntervalAux_cons, List.zipIdx_cons, List.filter_cons,
        List.take_succ_cons,
        List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases hx : x < acc + lens.getD hd 0
      · simp only [hx, ↓reduceIte, decide_true, List.isEmpty_cons, Bool.false_eq_true,
          List.headD_cons, List.take_zero, List.map_nil, List.sum_nil, add_zero]
      · simp only [hx, ↓reduceIte, decide_false, Bool.false_eq_true]
        have hmap : (tl.zipIdx 1).filter (fun p =>
              decide (x < acc + (((hd :: tl).take (p.2 + 1)).map fun i => lens.getD i 0).sum)) =
            ((tl.zipIdx 0).filter (fun p =>
              decide (x < (acc + lens.getD hd 0) +
                ((tl.take (p.2 + 1)).map fun i => lens.getD i 0).sum))).map
              (fun p => (p.1, p.2 + 1)) := by
          have hzi : tl.zipIdx 1 = (tl.zipIdx 0).map (fun p => (p.1, p.2 + 1)) := by
            refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
            simp [List.getElem_zipIdx, Nat.add_comm]
          rw [hzi, List.filter_map]
          congr 1
          refine List.filter_congr fun p _ => ?_
          simp only [Function.comp_def, List.take_succ_cons, List.map_cons, List.sum_cons,
            Nat.add_assoc]
        change findIntervalAux lens tl x (acc + lens.getD hd 0) = _
        rw [ih (acc + lens.getD hd 0)]
        dsimp only
        have hmap' : (tl.zipIdx 1).filter (fun p =>
              decide (x < acc + (lens.getD hd 0 +
                ((tl.take p.2).map fun i => lens.getD i 0).sum))) =
            ((tl.zipIdx 0).filter (fun p =>
              decide (x < (acc + lens.getD hd 0) +
                ((tl.take (p.2 + 1)).map fun i => lens.getD i 0).sum))).map
              (fun p => (p.1, p.2 + 1)) := by
          simpa only [List.take_succ_cons, List.map_cons, List.sum_cons] using hmap
        rw [hmap']
        cases (tl.zipIdx 0).filter (fun p =>
            decide (x < acc + lens.getD hd 0 +
              ((tl.take (p.2 + 1)).map fun i => lens.getD i 0).sum)) with
        | nil => simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte, Nat.add_assoc]
        | cons q rest =>
          simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]
  simpa only [Nat.zero_add] using hgen ord 0

private theorem addWeights_eq_map (wts ids : List ℕ) (delta : ℕ) :
    addWeights wts ids delta =
      (wts.zipIdx).map (fun p => p.1 + (ids.count p.2) * delta) := by
  induction ids generalizing wts with
  | nil =>
    simp only [addWeights_def, List.foldl_nil, List.count_nil, Nat.zero_mul, Nat.add_zero]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp
  | cons hd tl ih =>
    simp only [addWeights_def, List.foldl_cons]
    change addWeights (wts.set hd (wts.getD hd 0 + delta)) tl delta = _
    rw [ih]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.length_map, List.length_zipIdx] at hi2
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_set,
      List.count_cons]
    by_cases h : hd = i
    · subst h
      simp [List.getD_eq_getElem?_getD, hi2]
      ring
    · simp [h]

/-! ### Part 3: Polynomial-time certificates for IIET primitives -/

private theorem computableInPolyTime_dropLast :
    ComputableInPolyTime dropLast (encList encNat) (encList encNat) := by
  rw [show dropLast = fun l : List ℕ => l.take (l.length - 1) from funext dropLast_def]
  exact ComputableInPolyTime.listTakeWithInput .id' (by fun_prop)

public theorem computableInPolyTime_suffixAfter :
    ComputableInPolyTime (fun p : List ℕ × ℕ => suffixAfter p.1 p.2)
      (encPair (encList encNat) encNat) (encList encNat) := by
  let encIn := encPair (encList encNat) encNat
  have hl : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1) encIn (encList encNat) := by fun_prop
  have hzi : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.zipIdx)
      encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hl
  have htest : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (ℕ × ℕ) => decide (q.2.1 = q.1.2))
      (encPair encIn (encPair encNat encUnary)) encBool :=
    ComputableInPolyTime.decide_eq'
      (by fun_prop : ComputableInPolyTime (fun q : (List ℕ × ℕ) × (ℕ × ℕ) => q.2.1)
        (encPair encIn (encPair encNat encUnary)) encNat)
      (by fun_prop : ComputableInPolyTime (fun q : (List ℕ × ℕ) × (ℕ × ℕ) => q.1.2)
        (encPair encIn (encPair encNat encUnary)) encNat)
  have hm := ComputableInPolyTime.filterWith htest .id' hzi
  have hemp := (ComputableInPolyTime.listIsEmpty' (encPair encNat encUnary)).comp hm
  have hlen : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.length) encIn encUnary := by fun_prop
  have hhd : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        ((p.1.zipIdx.filter fun q => decide (q.1 = p.2)).headD (0, 0)).2)
      encIn encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp
      ((ComputableInPolyTime.headD (encA := encPair encNat encUnary) (0, 0)).comp hm)
  have hidx := ComputableInPolyTime.ite hemp hlen hhd
  have hdrop := ComputableInPolyTime.listDropWithInput hl
    (ComputableInPolyTime.unary_add.comp
      (hidx.prod (ComputableInPolyTime.const (encOut := encUnary) 1)))
  refine hdrop.of_enc_eq fun p => congrArg (encList encNat) ?_
  dsimp only [Function.comp_def]
  rw [suffixAfter_eq_drop]
  have hms : ∀ ms : List (ℕ × ℕ),
      (ms.headD (0, p.1.length)).2 = if ms.isEmpty then p.1.length else (ms.headD (0, 0)).2 :=
    fun ms => by cases ms <;> rfl
  exact congrArg (fun k => p.1.drop (k + 1)) (hms _)

private theorem computableInPolyTime_insertAfter :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => insertAfter p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) encNat) (encList encNat) := by
  let encIn := encPair (encPair (encList encNat) encNat) encNat
  have hl : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1)
      encIn (encList encNat) := by fun_prop
  have hx : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2) encIn encNat := by fun_prop
  have hzi : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1.zipIdx)
      encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hl
  have htest : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => decide (q.2.1 = q.1.1.2))
      (encPair encIn (encPair encNat encUnary)) encBool :=
    ComputableInPolyTime.decide_eq'
      (by fun_prop : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.2.1)
        (encPair encIn (encPair encNat encUnary)) encNat)
      (by fun_prop : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2)
        (encPair encIn (encPair encNat encUnary)) encNat)
  have hm := ComputableInPolyTime.filterWith htest .id' hzi
  have hemp := (ComputableInPolyTime.listIsEmpty' (encPair encNat encUnary)).comp hm
  have hj : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ =>
        ((p.1.1.zipIdx.filter fun q => decide (q.1 = p.1.2)).headD (0, 0)).2 + 1)
      encIn encUnary :=
    ComputableInPolyTime.unary_add.comp
      (((ComputableInPolyTime.snd encNat encUnary).comp
        ((ComputableInPolyTime.headD (encA := encPair encNat encUnary) (0, 0)).comp hm)).prod
        (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hbranch := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listTakeWithInput hl hj)
    ((ComputableInPolyTime.cons encNat).comp
      (hx.prod (ComputableInPolyTime.listDropWithInput hl hj)))
  refine (ComputableInPolyTime.ite hemp hl hbranch).of_enc_eq fun p =>
    congrArg (encList encNat) ?_
  exact insertAfter_eq_take_drop p.1.1 p.1.2 p.2

private theorem computableInPolyTime_replaceElem :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => replaceElem p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) encNat) (encList encNat) := by
  let encIn := encPair (encPair (encList encNat) encNat) encNat
  have hl : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1)
      encIn (encList encNat) := by fun_prop
  have hnew : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2) encIn encNat := by fun_prop
  have hzi : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1.zipIdx)
      encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hl
  have htest : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => decide (q.2.1 = q.1.1.2))
      (encPair encIn (encPair encNat encUnary)) encBool :=
    ComputableInPolyTime.decide_eq'
      (by fun_prop : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.2.1)
        (encPair encIn (encPair encNat encUnary)) encNat)
      (by fun_prop : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2)
        (encPair encIn (encPair encNat encUnary)) encNat)
  have hm := ComputableInPolyTime.filterWith htest .id' hzi
  have hemp := (ComputableInPolyTime.listIsEmpty' (encPair encNat encUnary)).comp hm
  have hj : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ =>
        ((p.1.1.zipIdx.filter fun q => decide (q.1 = p.1.2)).headD (0, 0)).2)
      encIn encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp
      ((ComputableInPolyTime.headD (encA := encPair encNat encUnary) (0, 0)).comp hm)
  have hj1 : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ =>
        ((p.1.1.zipIdx.filter fun q => decide (q.1 = p.1.2)).headD (0, 0)).2 + 1)
      encIn encUnary :=
    ComputableInPolyTime.unary_add.comp (hj.prod (ComputableInPolyTime.const (encOut :=
      encUnary) 1))
  have hbranch := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listTakeWithInput hl hj)
    ((ComputableInPolyTime.cons encNat).comp
      (hnew.prod (ComputableInPolyTime.listDropWithInput hl hj1)))
  refine (ComputableInPolyTime.ite hemp hl hbranch).of_enc_eq fun p =>
    congrArg (encList encNat) ?_
  exact replaceElem_eq_take_drop p.1.1 p.1.2 p.2

public theorem computableInPolyTime_sumLens :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => (p.2.map fun i => p.1.getD i 0).sum)
      (encPair (encList encNat) (encList encNat)) encNat := by
  let encIn := encPair (encList encNat) (encList encNat)
  have hmap : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => p.2.map fun i => p.1.getD i 0) encIn (encList encNat) :=
    ComputableInPolyTime.mapWith (computableInPolyTime_natGetD 0)
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.binary_sum.comp hmap

private theorem computableInPolyTime_posInOrder :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => posInOrder p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) encNat := by
  let encIn := encPair (encPair (encList encNat) (encList encNat)) encNat
  have hlens : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.1)
      encIn (encList encNat) := by fun_prop
  have hord : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2)
      encIn (encList encNat) := by fun_prop
  have hzi : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2.zipIdx)
      encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hord
  have htest : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => decide (q.2.1 = q.1.2))
      (encPair encIn (encPair encNat encUnary)) encBool :=
    ComputableInPolyTime.decide_eq'
      (by fun_prop : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.1)
        (encPair encIn (encPair encNat encUnary)) encNat)
      (by fun_prop : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.2)
        (encPair encIn (encPair encNat encUnary)) encNat)
  have hm := ComputableInPolyTime.filterWith htest .id' hzi
  have hemp := (ComputableInPolyTime.listIsEmpty' (encPair encNat encUnary)).comp hm
  have hlen : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2.length)
      encIn encUnary := by fun_prop
  have hhd : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ℕ =>
        ((p.1.2.zipIdx.filter fun q => decide (q.1 = p.2)).headD (0, 0)).2)
      encIn encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp
      ((ComputableInPolyTime.headD (encA := encPair encNat encUnary) (0, 0)).comp hm)
  have hj := ComputableInPolyTime.ite hemp hlen hhd
  have htake := ComputableInPolyTime.listTakeWithInput hord hj
  have hsum := computableInPolyTime_sumLens.comp (hlens.prod htake)
  refine hsum.of_enc_eq fun p => congrArg encNat ?_
  exact posInOrder_eq_sum_take p.1.1 p.1.2 p.2

private theorem computableInPolyTime_findInterval :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => findIntervalAux p.1.1 p.1.2 p.2 0)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) (encPair encNat encNat) := by
  let encIn := encPair (encPair (encList encNat) (encList encNat)) encNat
  have hlens : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.1)
      encIn (encList encNat) := by fun_prop
  have hord : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2)
      encIn (encList encNat) := by fun_prop
  have hzi : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2.zipIdx)
      encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hord
  let encQ := encPair encIn (encPair encNat encUnary)
  have hqLens : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1)
      encQ (encList encNat) := by fun_prop
  have hqOrd : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2)
      encQ (encList encNat) := by fun_prop
  have hqX : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.2)
      encQ encNat := by fun_prop
  have hqIdx : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.2 + 1)
      encQ encUnary := by fun_prop
  have hqSum := computableInPolyTime_sumLens.comp
    (hqLens.prod (ComputableInPolyTime.listTakeWithInput hqOrd hqIdx))
  have htest : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) =>
        decide (q.1.2 < ((q.1.1.2.take (q.2.2 + 1)).map fun i => q.1.1.1.getD i 0).sum))
      encQ encBool :=
    ComputableInPolyTime.binary_lt.comp (hqX.prod hqSum)
  have hm := ComputableInPolyTime.filterWith htest .id' hzi
  have hemp := (ComputableInPolyTime.listIsEmpty' (encPair encNat encUnary)).comp hm
  have hnone := (ComputableInPolyTime.const (encOut := encNat) 0).prod
    (computableInPolyTime_sumLens.comp (hlens.prod hord))
  have hhd := (ComputableInPolyTime.headD (encA := encPair encNat encUnary) (0, 0)).comp hm
  have hhd1 := (ComputableInPolyTime.fst encNat encUnary).comp hhd
  have hhd2 := (ComputableInPolyTime.snd encNat encUnary).comp hhd
  have hsome := hhd1.prod (computableInPolyTime_sumLens.comp
    (hlens.prod (ComputableInPolyTime.listTakeWithInput hord hhd2)))
  refine (ComputableInPolyTime.ite hemp hnone hsome).of_enc_eq fun p =>
    congrArg (encPair encNat encNat) ?_
  exact findIntervalAux_eq_flat p.1.1 p.1.2 p.2

private theorem computableInPolyTime_addWeights :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => addWeights p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) (encList encNat) := by
  let encIn := encPair (encPair (encList encNat) (encList encNat)) encNat
  have hwts : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.1)
      encIn (encList encNat) := by fun_prop
  have hzi : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.1.zipIdx)
      encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hwts
  let encQ := encPair encIn (encPair encNat encUnary)
  have hqVal : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.1)
      encQ encNat := by fun_prop
  have hqIds : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2)
      encQ (encList encNat) := by fun_prop
  have hqDelta : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.2)
      encQ encNat := by fun_prop
  have hqIdxBin : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.2)
      encQ encNat :=
    computableInPolyTime_unaryToBinary.comp
      (by fun_prop : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.2)
        encQ encUnary)
  have hcntU : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) =>
        q.1.1.2.count q.2.2)
      encQ encUnary :=
    ComputableInPolyTime.countWithInput hqIds hqIdxBin
  have hcntB : ComputableInPolyTime (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) =>
        q.1.1.2.count q.2.2)
      encQ encNat :=
    computableInPolyTime_unaryToBinary.comp hcntU
  have hstep : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.1 + q.1.1.2.count q.2.2 * q.1.2)
      encQ encNat :=
    ComputableInPolyTime.binary_add' hqVal (ComputableInPolyTime.binary_mul' hcntB hqDelta)
  have hmap := ComputableInPolyTime.mapWith hstep .id' hzi
  refine hmap.of_enc_eq fun p => congrArg (encList encNat) ?_
  exact addWeights_eq_map p.1.1 p.1.2 p.2

private theorem computableInPolyTime_totalLen :
    ComputableInPolyTime WeightedIIET.totalLen encWeightedIIET encNat :=
  computableInPolyTime_sumLens.comp
    ((by fun_prop : ComputableInPolyTime WeightedIIET.lens encWeightedIIET (encList encNat)).prod
      (by fun_prop : ComputableInPolyTime WeightedIIET.top encWeightedIIET (encList encNat)))

private theorem computableInPolyTime_topPos :
    ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.topPos p.2)
      (encPair encWeightedIIET encNat) encNat :=
  computableInPolyTime_posInOrder.comp
    (((by fun_prop : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.lens)
        (encPair encWeightedIIET encNat) (encList encNat)).prod
      (by fun_prop : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.top)
        (encPair encWeightedIIET encNat) (encList encNat))).prod
      (by fun_prop : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.2)
        (encPair encWeightedIIET encNat) encNat))

private theorem computableInPolyTime_botPos :
    ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.botPos p.2)
      (encPair encWeightedIIET encNat) encNat :=
  computableInPolyTime_posInOrder.comp
    (((by fun_prop : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.lens)
        (encPair encWeightedIIET encNat) (encList encNat)).prod
      (by fun_prop : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.bot)
        (encPair encWeightedIIET encNat) (encList encNat))).prod
      (by fun_prop : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.2)
        (encPair encWeightedIIET encNat) encNat))

private theorem computableInPolyTime_eval :
    ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.eval p.2)
      (encPair encWeightedIIET encNat) encNat := by
  let encIn := encPair encWeightedIIET encNat
  have hT : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1) encIn encWeightedIIET := by
    fun_prop
  have hx : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.2) encIn encNat := by fun_prop
  have hfind := computableInPolyTime_findInterval.comp
    (((by fun_prop : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.lens)
        encIn (encList encNat)).prod
      (by fun_prop : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.top)
        encIn (encList encNat))).prod hx)
  have hid := (ComputableInPolyTime.fst encNat encNat).comp hfind
  have hs := (ComputableInPolyTime.snd encNat encNat).comp hfind
  have hbp := computableInPolyTime_botPos.comp (hT.prod hid)
  exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_sub' hx hs) hbp

private theorem computableInPolyTime_weightAt :
    ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.weightAt p.2)
      (encPair encWeightedIIET encNat) encNat := by
  let encIn := encPair encWeightedIIET encNat
  have hx : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.2) encIn encNat := by fun_prop
  have hwts : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.wts)
      encIn (encList encNat) := by fun_prop
  have hfind := computableInPolyTime_findInterval.comp
    (((by fun_prop : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.lens)
        encIn (encList encNat)).prod
      (by fun_prop : ComputableInPolyTime (fun p : WeightedIIET × ℕ => p.1.top)
        encIn (encList encNat))).prod hx)
  have hid := (ComputableInPolyTime.fst encNat encNat).comp hfind
  exact (computableInPolyTime_natGetD 1).comp (hwts.prod hid)

/-! ### Part 4: Polynomial-time certificates for `UndoRec`, `rvStep`, `applyUndo`, `unwindStack` -/

/-- Flat tuple representation of a Rauzy-Veech `UndoRec` for polynomial-time encoding. -/
public abbrev UndoTuple :=
  Fin 3 × List (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Bitstring encoding of `UndoTuple`. -/
@[expose] public def encUndoTuple : UndoTuple ↪ List Bool :=
  encPair (encFinEnum (Fin 3))
    (encPair (encList (encPair encNat (encPair encNat (encPair encNat encNat))))
      (encPair (encList (encPair encNat encNat))
        (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))))

public theorem computableInPolyTime_undoRecTuple :
    ComputableInPolyTime undoRecTuple encUndoRec encUndoTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_mkTopAcc :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => UndoRec.topAcc p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat (encPair encNat (encPair encNat encNat)))) encNat)
        encNat) encUndoRec := by
  let encIn :=
    encPair (encPair (encList (encPair encNat (encPair encNat (encPair encNat encNat)))) encNat)
      encNat
  have h : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ =>
        ((0 : Fin 3), p.1.1, ([] : List (ℕ × ℕ)), p.1.2, p.2, (0 : ℕ), (0 : ℕ), (0 : ℕ)))
      encIn encUndoTuple := by
    refine (ComputableInPolyTime.const (encOut := encFinEnum (Fin 3)) (0 : Fin 3)).prod ?_
    refine (by fun_prop : ComputableInPolyTime (fun p : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => p.1.1)
      encIn (encList (encPair encNat (encPair encNat (encPair encNat encNat))))).prod ?_
    refine (ComputableInPolyTime.const (encOut := encList (encPair encNat encNat)) []).prod ?_
    refine (by fun_prop : ComputableInPolyTime (fun p : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => p.1.2)
      encIn encNat).prod ?_
    refine (by fun_prop : ComputableInPolyTime (fun p : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => p.2)
      encIn encNat).prod ?_
    exact (ComputableInPolyTime.const (encOut := encNat) 0).prod
      ((ComputableInPolyTime.const (encOut := encNat) 0).prod
        (ComputableInPolyTime.const (encOut := encNat) 0))
  exact h.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_mkBotAcc :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ => UndoRec.botAcc p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encPair encNat encNat)) encNat) encNat) encNat)
      encUndoRec := by
  let encIn := encPair (encPair (encPair (encList (encPair encNat encNat)) encNat) encNat) encNat
  have h : ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        ((1 : Fin 3), ([] : List (ℕ × ℕ × ℕ × ℕ)), p.1.1.1, p.1.1.2, p.1.2, p.2, (0 : ℕ), (0 : ℕ)))
      encIn encUndoTuple := by
    refine (ComputableInPolyTime.const (encOut := encFinEnum (Fin 3)) (1 : Fin 3)).prod ?_
    refine (ComputableInPolyTime.const
      (encOut := encList (encPair encNat (encPair encNat (encPair encNat encNat)))) []).prod ?_
    refine (by fun_prop : ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1)
      encIn (encList (encPair encNat encNat))).prod ?_
    refine (by fun_prop : ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2) encIn encNat).prod ?_
    refine (by fun_prop : ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2) encIn encNat).prod ?_
    refine (by fun_prop : ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.2) encIn encNat).prod ?_
    exact (ComputableInPolyTime.const (encOut := encNat) 0).prod
      (ComputableInPolyTime.const (encOut := encNat) 0)
  exact h.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_mkSingle :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => UndoRec.single p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encNat encNat) encNat) encNat) encNat) encUndoRec := by
  let encIn := encPair (encPair (encPair (encPair encNat encNat) encNat) encNat) encNat
  have h : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        ((2 : Fin 3), ([] : List (ℕ × ℕ × ℕ × ℕ)), ([] : List (ℕ × ℕ)),
          p.1.1.1.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2))
      encIn encUndoTuple := by
    refine (ComputableInPolyTime.const (encOut := encFinEnum (Fin 3)) (2 : Fin 3)).prod ?_
    refine (ComputableInPolyTime.const
      (encOut := encList (encPair encNat (encPair encNat (encPair encNat encNat)))) []).prod ?_
    refine (ComputableInPolyTime.const (encOut := encList (encPair encNat encNat)) []).prod ?_
    refine (by fun_prop : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1) encIn encNat).prod ?_
    refine (by fun_prop : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2) encIn encNat).prod ?_
    refine (by fun_prop : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2) encIn encNat).prod ?_
    refine (by fun_prop : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2) encIn encNat).prod ?_
    fun_prop
  exact h.of_enc_eq fun _ => rfl

public theorem computableInPolyTime_mkWeightedIIET
    {γ : Type} {encIn : γ ↪ List Bool}
    {top bot lens wts : γ → List ℕ}
    (ht : ComputableInPolyTime top encIn (encList encNat))
    (hb : ComputableInPolyTime bot encIn (encList encNat))
    (hl : ComputableInPolyTime lens encIn (encList encNat))
    (hw : ComputableInPolyTime wts encIn (encList encNat)) :
    ComputableInPolyTime (fun x => WeightedIIET.mk (top x) (bot x) (lens x) (wts x))
      encIn encWeightedIIET := by
  fun_prop

public theorem computableInPolyTime_mkRVState
    {γ : Type} {encIn : γ ↪ List Bool}
    {iet : γ → WeightedIIET} {x rem : γ → ℕ} {done : γ → Bool} {stack : γ → List UndoRec}
    (hi : ComputableInPolyTime iet encIn encWeightedIIET)
    (hx : ComputableInPolyTime x encIn encNat)
    (hr : ComputableInPolyTime rem encIn encNat)
    (hd : ComputableInPolyTime done encIn encBool)
    (hs : ComputableInPolyTime stack encIn (encList encUndoRec)) :
    ComputableInPolyTime (fun a => RVState.mk (iet a) (x a) (rem a) (done a) (stack a))
      encIn encRVState := by
  fun_prop

private abbrev RVP := RVState × ℕ
private abbrev RVP2 := (RVState × ℕ) × ℕ

/-- Rauzy-Veech induction step when top and bottom rightmost intervals have the same ID. -/
@[expose] public def rvSameFn (st : RVState) (aId : ℕ) : RVState :=
  let T := st.iet
  let M := T.totalLen
  let a := T.lens.getD aId 0
  let wA := T.wts.getD aId 1
  if st.x ≥ M - a then { st with rem := st.rem % wA, done := true }
  else { st with iet := { T with top := dropLast T.top, bot := dropLast T.bot }, done := false }

public theorem rvSameFn_def (st : RVState) (aId : ℕ) :
    rvSameFn st aId =
      let T := st.iet
      let M := T.totalLen
      let a := T.lens.getD aId 0
      let wA := T.wts.getD aId 1
      if st.x ≥ M - a then { st with rem := st.rem % wA, done := true }
      else
        let T' := { T with top := dropLast T.top, bot := dropLast T.bot }
        { st with iet := T', done := false } := rfl

/-- Accelerated top-win Rauzy-Veech step when the top rightmost interval is strictly longer. -/
@[expose] public def rvTopAccFn (st : RVState) (aId : ℕ) : RVState :=
  let T := st.iet
  let M := T.totalLen
  let a := T.lens.getD aId 0
  let wA := T.wts.getD aId 1
  let B := suffixAfter T.bot aId
  let S := (B.map fun i => T.lens.getD i 0).sum
  let q := (a - 1) / S
  let Mnew := M - q * S
  let (x', rem', stopNow) :=
    if st.x ≥ Mnew then
      let need := (st.x - Mnew) / S + 1
      if st.rem ≥ need * wA then (st.x - need * S, st.rem - need * wA, false)
      else (st.x - (st.rem / wA) * S, st.rem % wA, true)
    else (st.x, st.rem, false)
  if stopNow then { st with x := x', rem := rem', done := true }
  else
    let entries := B.map fun j => (T.topPos j, T.lens.getD j 0, T.botPos j, T.wts.getD j 1)
    let rec_ := UndoRec.topAcc entries S wA
    let T' : WeightedIIET :=
      { T with lens := T.lens.set aId (a - q * S), wts := addWeights T.wts B (q * wA) }
    { iet := T', x := x', rem := rem', done := false, stack := rec_ :: st.stack }

/-- Accelerated bottom-win Rauzy-Veech step when the bottom rightmost interval is longer. -/
@[expose] public def rvBotAccFn (st : RVState) (bId : ℕ) : RVState :=
  let T := st.iet
  let M := T.totalLen
  let b := T.lens.getD bId 0
  let wB := T.wts.getD bId 1
  let A := suffixAfter T.top bId
  let TT := (A.map fun i => T.lens.getD i 0).sum
  let q := (b - 1) / TT
  let Mnew := M - q * TT
  let (x1, rem1, stop1) :=
    if st.x ≥ Mnew ∧ st.x < M - TT then
      let need := (M - TT - 1 - st.x) / TT + 1
      if st.rem ≥ need * wB then (st.x + need * TT, st.rem - need * wB, false)
      else (st.x + (st.rem / wB) * TT, st.rem % wB, true)
    else (st.x, st.rem, false)
  if stop1 then { st with x := x1, rem := rem1, done := true }
  else
    let (x2, rem2, stop2) :=
      if x1 ≥ M - TT then
        let w1 := T.weightAt x1
        if rem1 ≥ w1 then (T.eval x1, rem1 - w1, false)
        else (x1, rem1, true)
      else (x1, rem1, false)
    if stop2 then { st with x := x2, rem := rem2, done := true }
    else
      let entries := A.map fun j => (T.topPos j - q * TT, T.lens.getD j 0)
      let rec_ := UndoRec.botAcc entries TT wB q
      let T' : WeightedIIET :=
        { T with lens := T.lens.set bId (b - q * TT), wts := addWeights T.wts A (q * wB) }
      { iet := T', x := x2, rem := rem2, done := false, stack := rec_ :: st.stack }

/-- Rauzy-Veech induction step when top and bottom rightmost intervals have equal lengths. -/
@[expose] public def rvEqFn (st : RVState) (aId bId : ℕ) : RVState :=
  let T := st.iet
  let M := T.totalLen
  let a := T.lens.getD aId 0
  let b := T.lens.getD bId 0
  let wA := T.wts.getD aId 1
  let wB := T.wts.getD bId 1
  let Mnew := M - a
  if st.x ≥ Mnew then
    if st.rem ≥ wA then
      let x' := st.x - T.topPos aId + T.botPos aId
      let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
      let T' : WeightedIIET :=
        { T with
          top := dropLast T.top
          bot := replaceElem (dropLast T.bot) aId bId
          wts := T.wts.set bId (wB + wA) }
      { iet := T', x := x', rem := st.rem - wA, done := false, stack := rec_ :: st.stack }
    else { st with done := true }
  else
    let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
    let T' : WeightedIIET :=
      { T with
        top := dropLast T.top
        bot := replaceElem (dropLast T.bot) aId bId
        wts := T.wts.set bId (wB + wA) }
    { iet := T', x := st.x, rem := st.rem, done := false, stack := rec_ :: st.stack }

public theorem rvEqFn_def (st : RVState) (aId bId : ℕ) :
    rvEqFn st aId bId =
      let T := st.iet
      let M := T.totalLen
      let a := T.lens.getD aId 0
      let b := T.lens.getD bId 0
      let wA := T.wts.getD aId 1
      let wB := T.wts.getD bId 1
      let Mnew := M - a
      if st.x ≥ Mnew then
        if st.rem ≥ wA then
          let x' := st.x - T.topPos aId + T.botPos aId
          let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
          let T' : WeightedIIET :=
            { T with
              top := dropLast T.top
              bot := replaceElem (dropLast T.bot) aId bId
              wts := T.wts.set bId (wB + wA) }
          { iet := T', x := x', rem := st.rem - wA, done := false, stack := rec_ :: st.stack }
        else { st with done := true }
      else
        let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
        let T' : WeightedIIET :=
          { T with
            top := dropLast T.top
            bot := replaceElem (dropLast T.bot) aId bId
            wts := T.wts.set bId (wB + wA) }
        { iet := T', x := st.x, rem := st.rem, done := false,
          stack := rec_ :: st.stack } := rfl

/-- Standard top-win Rauzy-Veech step when `b < a`. -/
@[expose] public def rvBltFn (st : RVState) (aId bId : ℕ) : RVState :=
  let T := st.iet
  let M := T.totalLen
  let a := T.lens.getD aId 0
  let b := T.lens.getD bId 0
  let wA := T.wts.getD aId 1
  let wB := T.wts.getD bId 1
  let Mnew := M - b
  let (x', rem', stopNow) :=
    if st.x ≥ Mnew then
      if st.rem ≥ wA then (st.x - T.topPos aId + T.botPos aId, st.rem - wA, false)
      else (st.x, st.rem, true)
    else (st.x, st.rem, false)
  if stopNow then { st with x := x', rem := rem', done := true }
  else
    let rec_ := UndoRec.single (T.topPos bId) b (T.topPos bId) (T.botPos bId) wB
    let T' : WeightedIIET :=
      { T with
        bot := insertAfter (dropLast T.bot) aId bId
        lens := T.lens.set aId (a - b)
        wts := T.wts.set bId (wB + wA) }
    { iet := T', x := x', rem := rem', done := false, stack := rec_ :: st.stack }

/-- Standard bottom-win Rauzy-Veech step when `a < b`. -/
@[expose] public def rvAltFn (st : RVState) (aId bId : ℕ) : RVState :=
  let T := st.iet
  let M := T.totalLen
  let a := T.lens.getD aId 0
  let b := T.lens.getD bId 0
  let wA := T.wts.getD aId 1
  let wB := T.wts.getD bId 1
  let Mnew := M - a
  let (x', rem', stopNow) :=
    if st.x ≥ Mnew then
      if st.rem ≥ wA then (st.x - T.topPos aId + T.botPos aId, st.rem - wA, false)
      else (st.x, st.rem, true)
    else (st.x, st.rem, false)
  if stopNow then { st with x := x', rem := rem', done := true }
  else
    let newStart := T.topPos bId + b - a
    let rec_ := UndoRec.single newStart a (T.topPos bId) (T.botPos bId) wB
    let T' : WeightedIIET :=
      { T with
        top := insertAfter (dropLast T.top) bId aId
        lens := T.lens.set bId (b - a)
        wts := T.wts.set aId (wA + wB) }
    { iet := T', x := x', rem := rem', done := false, stack := rec_ :: st.stack }

private theorem rvp_proj_poly :
    let encIn := encPair encRVState encNat
    ComputableInPolyTime (fun p : RVP => p.1.iet) encIn encWeightedIIET ∧
    ComputableInPolyTime (fun p : RVState × ℕ => p.1.iet.top) encIn (encList encNat) ∧
    ComputableInPolyTime (fun p : RVState × ℕ => p.1.iet.bot) encIn (encList encNat) ∧
    ComputableInPolyTime (fun p : RVState × ℕ => p.1.iet.lens) encIn (encList encNat) ∧
    ComputableInPolyTime (fun p : RVState × ℕ => p.1.iet.wts) encIn (encList encNat) ∧
    ComputableInPolyTime (fun p : RVState × ℕ => p.1.x) encIn encNat ∧
    ComputableInPolyTime (fun p : RVState × ℕ => p.1.rem) encIn encNat ∧
    ComputableInPolyTime (fun p : RVState × ℕ => p.1.stack) encIn (encList encUndoRec) ∧
    ComputableInPolyTime (fun p : RVState × ℕ => p.2) encIn encNat :=
  ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop,
   by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

public theorem computableInPolyTime_rvSameFn :
    ComputableInPolyTime (fun p : RVState × ℕ => rvSameFn p.1 p.2)
      (encPair encRVState encNat) encRVState := by
  obtain ⟨hT, htop, hbot, hlens, hwts, hx, hrem, hstk, haId⟩ := rvp_proj_poly
  have hM := computableInPolyTime_totalLen.comp hT
  have ha := (computableInPolyTime_natGetD 0).comp (hlens.prod haId)
  have hwA := (computableInPolyTime_natGetD 1).comp (hwts.prod haId)
  have h := ComputableInPolyTime.ite
    (ComputableInPolyTime.binary_le' (ComputableInPolyTime.binary_sub' hM ha) hx)
    (computableInPolyTime_mkRVState hT hx (ComputableInPolyTime.binary_mod' hrem hwA)
      (ComputableInPolyTime.const (encOut := encBool) true) hstk)
    (computableInPolyTime_mkRVState
      (computableInPolyTime_mkWeightedIIET
        (computableInPolyTime_dropLast.comp htop) (computableInPolyTime_dropLast.comp hbot)
        hlens hwts)
      hx hrem (ComputableInPolyTime.const (encOut := encBool) false) hstk)
  refine h.of_enc_eq fun p => congrArg encRVState ?_
  unfold rvSameFn; dsimp only [Function.comp_def]
  by_cases hge : p.1.iet.totalLen - p.1.iet.lens.getD p.2 0 ≤ p.1.x
  · simp only [ge_iff_le, hge, ↓reduceIte, decide_true]
  · simp only [ge_iff_le, hge, ↓reduceIte, decide_false, Bool.false_eq_true]

public theorem computableInPolyTime_rvTopAccFn :
    ComputableInPolyTime (fun p : RVState × ℕ => rvTopAccFn p.1 p.2)
      (encPair encRVState encNat) encRVState := by
  obtain ⟨hT, htop, hbot, hlens, hwts, hx, hrem, hstk, haId⟩ := rvp_proj_poly
  have hM := computableInPolyTime_totalLen.comp hT
  have ha := (computableInPolyTime_natGetD 0).comp (hlens.prod haId)
  have hwA := (computableInPolyTime_natGetD 1).comp (hwts.prod haId)
  have hB := computableInPolyTime_suffixAfter.comp (hbot.prod haId)
  have hS := computableInPolyTime_sumLens.comp (hlens.prod hB)
  have hq := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub' ha (ComputableInPolyTime.const (encOut := encNat) 1)) hS
  have hMnew := ComputableInPolyTime.binary_sub' hM (ComputableInPolyTime.binary_mul' hq hS)
  have hneed := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_sub' hx hMnew) hS)
    (ComputableInPolyTime.const (encOut := encNat) 1)
  have hgeM := ComputableInPolyTime.binary_le' hMnew hx
  have hgeR := ComputableInPolyTime.binary_le' (ComputableInPolyTime.binary_mul' hneed hwA) hrem
  have hx' := ComputableInPolyTime.ite hgeM
    (ComputableInPolyTime.ite hgeR
      (ComputableInPolyTime.binary_sub' hx (ComputableInPolyTime.binary_mul' hneed hS))
      (ComputableInPolyTime.binary_sub' hx
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_div' hrem hwA) hS)))
    hx
  have hrem' := ComputableInPolyTime.ite hgeM
    (ComputableInPolyTime.ite hgeR
      (ComputableInPolyTime.binary_sub' hrem (ComputableInPolyTime.binary_mul' hneed hwA))
      (ComputableInPolyTime.binary_mod' hrem hwA))
    hrem
  have hstop := ComputableInPolyTime.bool_and.comp
    (hgeM.prod (ComputableInPolyTime.bool_not.comp hgeR))
  let encIn := encPair encRVState encNat
  let encQ := encPair encIn encNat
  have hqT : ComputableInPolyTime (fun q : (RVState × ℕ) × ℕ => q.1.1.iet) encQ encWeightedIIET :=
    by fun_prop
  have hqL : ComputableInPolyTime (fun q : (RVState × ℕ) × ℕ => q.1.1.iet.lens)
      encQ (encList encNat) := by fun_prop
  have hqW : ComputableInPolyTime (fun q : (RVState × ℕ) × ℕ => q.1.1.iet.wts)
      encQ (encList encNat) := by fun_prop
  have hqJ : ComputableInPolyTime (fun q : (RVState × ℕ) × ℕ => q.2) encQ encNat := by fun_prop
  have hEnt := ComputableInPolyTime.mapWith
    ((computableInPolyTime_topPos.comp (hqT.prod hqJ)).prod
      (((computableInPolyTime_natGetD 0).comp (hqL.prod hqJ)).prod
        ((computableInPolyTime_botPos.comp (hqT.prod hqJ)).prod
          ((computableInPolyTime_natGetD 1).comp (hqW.prod hqJ)))))
    .id' hB
  have hrec := computableInPolyTime_mkTopAcc.comp ((hEnt.prod hS).prod hwA)
  have h := ComputableInPolyTime.ite hstop
    (computableInPolyTime_mkRVState hT hx' hrem'
      (ComputableInPolyTime.const (encOut := encBool) true) hstk)
    (computableInPolyTime_mkRVState
      (computableInPolyTime_mkWeightedIIET htop hbot
        (computableInPolyTime_natSet.comp
          ((hlens.prod haId).prod
            (ComputableInPolyTime.binary_sub' ha (ComputableInPolyTime.binary_mul' hq hS))))
        (computableInPolyTime_addWeights.comp
          ((hwts.prod hB).prod (ComputableInPolyTime.binary_mul' hq hwA))))
      hx' hrem' (ComputableInPolyTime.const (encOut := encBool) false)
      ((ComputableInPolyTime.cons encUndoRec).comp (hrec.prod hstk)))
  refine h.of_enc_eq fun p => congrArg encRVState ?_
  unfold rvTopAccFn; dsimp only [Function.comp_def]
  set T := p.1.iet; set M := T.totalLen; set a := T.lens.getD p.2 0
  set wA := T.wts.getD p.2 1; set B := suffixAfter T.bot p.2
  set S := (B.map fun i => T.lens.getD i 0).sum
  set q := (a - 1) / S; set Mnew := M - q * S
  by_cases h1 : Mnew ≤ p.1.x
  · by_cases h2 : ((p.1.x - Mnew) / S + 1) * wA ≤ p.1.rem
    · dsimp only [Mnew, q, S, B, wA, a, M, T] at h1 h2
      simp only [ge_iff_le, h1, h2, decide_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    · dsimp only [Mnew, q, S, B, wA, a, M, T] at h1 h2
      simp only [ge_iff_le, h1, h2, decide_true, decide_false, Bool.not_false, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
  · dsimp only [Mnew, q, S, B, wA, a, M, T] at h1
    simp only [ge_iff_le, h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

public theorem computableInPolyTime_rvBotAccFn :
    ComputableInPolyTime (fun p : RVState × ℕ => rvBotAccFn p.1 p.2)
      (encPair encRVState encNat) encRVState := by
  obtain ⟨hT, htop, hbot, hlens, hwts, hx, hrem, hstk, hbId⟩ := rvp_proj_poly
  have hM := computableInPolyTime_totalLen.comp hT
  have hb := (computableInPolyTime_natGetD 0).comp (hlens.prod hbId)
  have hwB := (computableInPolyTime_natGetD 1).comp (hwts.prod hbId)
  have hA := computableInPolyTime_suffixAfter.comp (htop.prod hbId)
  have hTT := computableInPolyTime_sumLens.comp (hlens.prod hA)
  have hq := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub' hb (ComputableInPolyTime.const (encOut := encNat) 1)) hTT
  have hMnew := ComputableInPolyTime.binary_sub' hM (ComputableInPolyTime.binary_mul' hq hTT)
  have hMsub := ComputableInPolyTime.binary_sub' hM hTT
  have hband := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.binary_le' hMnew hx).prod
      (ComputableInPolyTime.binary_lt.comp (hx.prod hMsub)))
  have hneed := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_sub' hMsub (ComputableInPolyTime.const (encOut :=
          encNat) 1)) hx)
      hTT)
    (ComputableInPolyTime.const (encOut := encNat) 1)
  have hgeR := ComputableInPolyTime.binary_le' (ComputableInPolyTime.binary_mul' hneed hwB) hrem
  have hx1 := ComputableInPolyTime.ite hband
    (ComputableInPolyTime.ite hgeR
      (ComputableInPolyTime.binary_add' hx (ComputableInPolyTime.binary_mul' hneed hTT))
      (ComputableInPolyTime.binary_add' hx
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_div' hrem hwB) hTT)))
    hx
  have hrem1 := ComputableInPolyTime.ite hband
    (ComputableInPolyTime.ite hgeR
      (ComputableInPolyTime.binary_sub' hrem (ComputableInPolyTime.binary_mul' hneed hwB))
      (ComputableInPolyTime.binary_mod' hrem hwB))
    hrem
  have hstop1 := ComputableInPolyTime.bool_and.comp
    (hband.prod (ComputableInPolyTime.bool_not.comp hgeR))
  have hge1 := ComputableInPolyTime.binary_le' hMsub hx1
  have hw1 := computableInPolyTime_weightAt.comp (hT.prod hx1)
  have hgeW1 := ComputableInPolyTime.binary_le' hw1 hrem1
  have hx2 := ComputableInPolyTime.ite hge1
    (ComputableInPolyTime.ite hgeW1 (computableInPolyTime_eval.comp (hT.prod hx1)) hx1) hx1
  have hrem2 := ComputableInPolyTime.ite hge1
    (ComputableInPolyTime.ite hgeW1 (ComputableInPolyTime.binary_sub' hrem1 hw1) hrem1) hrem1
  have hstop2 := ComputableInPolyTime.bool_and.comp
    (hge1.prod (ComputableInPolyTime.bool_not.comp hgeW1))
  let encIn := encPair encRVState encNat
  let encQ := encPair encIn encNat
  have hqT : ComputableInPolyTime (fun q : (RVState × ℕ) × ℕ => q.1.1.iet) encQ encWeightedIIET :=
    by fun_prop
  have hqL : ComputableInPolyTime (fun q : (RVState × ℕ) × ℕ => q.1.1.iet.lens)
      encQ (encList encNat) := by fun_prop
  have hqJ : ComputableInPolyTime (fun q : (RVState × ℕ) × ℕ => q.2) encQ encNat := by fun_prop
  have hqShift := (ComputableInPolyTime.binary_mul' hq hTT).comp
    (ComputableInPolyTime.fst encIn encNat)
  have hEnt := ComputableInPolyTime.mapWith
    ((ComputableInPolyTime.binary_sub'
        (computableInPolyTime_topPos.comp (hqT.prod hqJ)) hqShift).prod
      ((computableInPolyTime_natGetD 0).comp (hqL.prod hqJ)))
    .id' hA
  have hrec := computableInPolyTime_mkBotAcc.comp (((hEnt.prod hTT).prod hwB).prod hq)
  have h := ComputableInPolyTime.ite hstop1
    (computableInPolyTime_mkRVState hT hx1 hrem1
      (ComputableInPolyTime.const (encOut := encBool) true) hstk)
    (ComputableInPolyTime.ite hstop2
      (computableInPolyTime_mkRVState hT hx2 hrem2
        (ComputableInPolyTime.const (encOut := encBool) true) hstk)
      (computableInPolyTime_mkRVState
        (computableInPolyTime_mkWeightedIIET htop hbot
          (computableInPolyTime_natSet.comp
            ((hlens.prod hbId).prod
              (ComputableInPolyTime.binary_sub' hb (ComputableInPolyTime.binary_mul' hq hTT))))
          (computableInPolyTime_addWeights.comp
            ((hwts.prod hA).prod (ComputableInPolyTime.binary_mul' hq hwB))))
        hx2 hrem2 (ComputableInPolyTime.const (encOut := encBool) false)
        ((ComputableInPolyTime.cons encUndoRec).comp (hrec.prod hstk))))
  refine h.of_enc_eq fun p => congrArg encRVState ?_
  unfold rvBotAccFn; dsimp only [Function.comp_def]
  set T := p.1.iet; set M := T.totalLen; set b := T.lens.getD p.2 0
  set wB := T.wts.getD p.2 1; set A := suffixAfter T.top p.2
  set TT := (A.map fun i => T.lens.getD i 0).sum
  set q := (b - 1) / TT; set Mnew := M - q * TT
  by_cases hband : Mnew ≤ p.1.x ∧ p.1.x < M - TT
  · by_cases h1 : ((M - TT - 1 - p.1.x) / TT + 1) * wB ≤ p.1.rem
    · set x1 := p.1.x + ((M - TT - 1 - p.1.x) / TT + 1) * TT
      set rem1 := p.1.rem - ((M - TT - 1 - p.1.x) / TT + 1) * wB
      by_cases h2 : M - TT ≤ x1
      · by_cases h3 : T.weightAt x1 ≤ rem1
        · dsimp only [x1, rem1, Mnew, q, TT, A, wB, b, M, T] at hband h1 h2 h3
          simp only [ge_iff_le, hband.1, hband.2, and_self, h1, h2, h3, decide_true, Bool.and_self,
            Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · dsimp only [x1, rem1, Mnew, q, TT, A, wB, b, M, T] at hband h1 h2 h3
          simp only [ge_iff_le, hband.1, hband.2, and_self, h1, h2, h3, decide_true, decide_false,
            Bool.and_self, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte]
      · dsimp only [x1, rem1, Mnew, q, TT, A, wB, b, M, T] at hband h1 h2
        simp only [ge_iff_le, hband.1, hband.2, and_self, h1, h2, decide_true, decide_false,
          Bool.and_self, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
    · dsimp only [Mnew, q, TT, A, wB, b, M, T] at hband h1
      simp only [ge_iff_le, hband.1, hband.2, and_self, h1, decide_true, decide_false,
        Bool.and_self,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have hbf : (decide (Mnew ≤ p.1.x) && decide (p.1.x < M - TT)) = false := by
      rw [Bool.and_eq_false_iff]; by_cases ha : Mnew ≤ p.1.x
      · right; rw [decide_eq_false_iff_not]; intro hb; exact hband ⟨ha, hb⟩
      · left; rw [decide_eq_false_iff_not]; exact ha
    by_cases h2 : M - TT ≤ p.1.x
    · by_cases h3 : T.weightAt p.1.x ≤ p.1.rem
      · dsimp only [Mnew, q, TT, A, wB, b, M, T] at hband hbf h2 h3
        simp only [ge_iff_le, hband, hbf, h2, h3, decide_true, Bool.not_true, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · dsimp only [Mnew, q, TT, A, wB, b, M, T] at hband hbf h2 h3
        simp only [ge_iff_le, hband, hbf, h2, h3, decide_true, decide_false, Bool.not_false,
          Bool.and_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [Mnew, q, TT, A, wB, b, M, T] at hband hbf h2
      simp only [ge_iff_le, hband, hbf, h2, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]

private theorem rvp2_proj_poly :
    let encIn := encPair (encPair encRVState encNat) encNat
    ComputableInPolyTime (fun p : RVP2 => p.1.1.iet) encIn encWeightedIIET ∧
    ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.1.1.iet.top) encIn (encList encNat) ∧
    ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.1.1.iet.bot) encIn (encList encNat) ∧
    ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.1.1.iet.lens) encIn (encList encNat) ∧
    ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.1.1.iet.wts) encIn (encList encNat) ∧
    ComputableInPolyTime (fun p : RVP2 => p.1.1.x) encIn encNat ∧
    ComputableInPolyTime (fun p : RVP2 => p.1.1.rem) encIn encNat ∧
    ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.1.1.stack) encIn (encList encUndoRec) ∧
    ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.1.2) encIn encNat ∧
    ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.2) encIn encNat ∧
    ComputableInPolyTime (fun p : RVP2 => p.1.1.iet.totalLen) encIn encNat ∧
    ComputableInPolyTime (fun p : RVP2 => p.1.1.iet.lens.getD p.1.2 0) encIn encNat ∧
    ComputableInPolyTime (fun p : RVP2 => p.1.1.iet.lens.getD p.2 0) encIn encNat ∧
    ComputableInPolyTime (fun p : RVP2 => p.1.1.iet.wts.getD p.1.2 1) encIn encNat ∧
    ComputableInPolyTime (fun p : RVP2 => p.1.1.iet.wts.getD p.2 1) encIn encNat ∧
    ComputableInPolyTime (fun p : RVP2 => p.1.1.iet.topPos p.1.2) encIn encNat ∧
    ComputableInPolyTime (fun p : RVP2 => p.1.1.iet.botPos p.1.2) encIn encNat ∧
    ComputableInPolyTime (fun p : RVP2 => p.1.1.iet.topPos p.2) encIn encNat ∧
    ComputableInPolyTime (fun p : RVP2 => p.1.1.iet.botPos p.2) encIn encNat := by
  let encIn := encPair (encPair encRVState encNat) encNat
  have hT : ComputableInPolyTime (fun p : RVP2 => p.1.1.iet) encIn encWeightedIIET := by fun_prop
  have htop : ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.1.1.iet.top)
      encIn (encList encNat) := by fun_prop
  have hbot : ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.1.1.iet.bot)
      encIn (encList encNat) := by fun_prop
  have hlens : ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.1.1.iet.lens)
      encIn (encList encNat) := by fun_prop
  have hwts : ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.1.1.iet.wts)
      encIn (encList encNat) := by fun_prop
  have hx : ComputableInPolyTime (fun p : RVP2 => p.1.1.x) encIn encNat := by fun_prop
  have hrem : ComputableInPolyTime (fun p : RVP2 => p.1.1.rem) encIn encNat := by fun_prop
  have hstk : ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.1.1.stack)
      encIn (encList encUndoRec) := by fun_prop
  have haId : ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.1.2) encIn encNat := by fun_prop
  have hbId : ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => p.2) encIn encNat := by fun_prop
  exact ⟨hT, htop, hbot, hlens, hwts, hx, hrem, hstk, haId, hbId,
    computableInPolyTime_totalLen.comp hT,
    (computableInPolyTime_natGetD 0).comp (hlens.prod haId),
    (computableInPolyTime_natGetD 0).comp (hlens.prod hbId),
    (computableInPolyTime_natGetD 1).comp (hwts.prod haId),
    (computableInPolyTime_natGetD 1).comp (hwts.prod hbId),
    computableInPolyTime_topPos.comp (hT.prod haId),
    computableInPolyTime_botPos.comp (hT.prod haId),
    computableInPolyTime_topPos.comp (hT.prod hbId),
    computableInPolyTime_botPos.comp (hT.prod hbId)⟩

public theorem computableInPolyTime_rvEqFn :
    ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => rvEqFn p.1.1 p.1.2 p.2)
      (encPair (encPair encRVState encNat) encNat) encRVState := by
  obtain ⟨hT, htop, hbot, hlens, hwts, hx, hrem, hstk, haId, hbId,
    hM, ha, hb, hwA, hwB, htpA, hbpA, htpB, hbpB⟩ := rvp2_proj_poly
  have hrec := computableInPolyTime_mkSingle.comp ((((htpB.prod hb).prod htpB).prod hbpB).prod hwB)
  have hT' := computableInPolyTime_mkWeightedIIET
    (computableInPolyTime_dropLast.comp htop)
    (computableInPolyTime_replaceElem.comp
      (((computableInPolyTime_dropLast.comp hbot).prod haId).prod hbId))
    hlens
    (computableInPolyTime_natSet.comp
      ((hwts.prod hbId).prod (ComputableInPolyTime.binary_add' hwB hwA)))
  have h := ComputableInPolyTime.ite
    (ComputableInPolyTime.binary_le' (ComputableInPolyTime.binary_sub' hM ha) hx)
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_le' hwA hrem)
      (computableInPolyTime_mkRVState hT'
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_sub' hx htpA) hbpA)
        (ComputableInPolyTime.binary_sub' hrem hwA)
        (ComputableInPolyTime.const (encOut := encBool) false)
        ((ComputableInPolyTime.cons encUndoRec).comp (hrec.prod hstk)))
      (computableInPolyTime_mkRVState hT hx hrem
        (ComputableInPolyTime.const (encOut := encBool) true) hstk))
    (computableInPolyTime_mkRVState hT' hx hrem
      (ComputableInPolyTime.const (encOut := encBool) false)
      ((ComputableInPolyTime.cons encUndoRec).comp (hrec.prod hstk)))
  refine h.of_enc_eq fun p => congrArg encRVState ?_
  simp only [rvEqFn_def]; dsimp only [Function.comp_def]
  by_cases h1 : p.1.1.iet.totalLen - p.1.1.iet.lens.getD p.1.2 0 ≤ p.1.1.x
  · by_cases h2 : p.1.1.iet.wts.getD p.1.2 1 ≤ p.1.1.rem
    · simp only [ge_iff_le, h1, h2, decide_true, ↓reduceIte]
    · simp only [ge_iff_le, h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [ge_iff_le, h1, decide_false, Bool.false_eq_true, ↓reduceIte]

public theorem computableInPolyTime_rvBltFn :
    ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => rvBltFn p.1.1 p.1.2 p.2)
      (encPair (encPair encRVState encNat) encNat) encRVState := by
  obtain ⟨hT, htop, hbot, hlens, hwts, hx, hrem, hstk, haId, hbId,
    hM, ha, hb, hwA, hwB, htpA, hbpA, htpB, hbpB⟩ := rvp2_proj_poly
  have hgeM := ComputableInPolyTime.binary_le' (ComputableInPolyTime.binary_sub' hM hb) hx
  have hgeR := ComputableInPolyTime.binary_le' hwA hrem
  have hx' := ComputableInPolyTime.ite hgeM
    (ComputableInPolyTime.ite hgeR
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_sub' hx htpA) hbpA) hx) hx
  have hrem' := ComputableInPolyTime.ite hgeM
    (ComputableInPolyTime.ite hgeR (ComputableInPolyTime.binary_sub' hrem hwA) hrem) hrem
  have hstop := ComputableInPolyTime.bool_and.comp
    (hgeM.prod (ComputableInPolyTime.bool_not.comp hgeR))
  have hrec := computableInPolyTime_mkSingle.comp ((((htpB.prod hb).prod htpB).prod hbpB).prod hwB)
  have hT' := computableInPolyTime_mkWeightedIIET htop
    (computableInPolyTime_insertAfter.comp
      (((computableInPolyTime_dropLast.comp hbot).prod haId).prod hbId))
    (computableInPolyTime_natSet.comp
      ((hlens.prod haId).prod (ComputableInPolyTime.binary_sub' ha hb)))
    (computableInPolyTime_natSet.comp
      ((hwts.prod hbId).prod (ComputableInPolyTime.binary_add' hwB hwA)))
  have h := ComputableInPolyTime.ite hstop
    (computableInPolyTime_mkRVState hT hx' hrem'
      (ComputableInPolyTime.const (encOut := encBool) true) hstk)
    (computableInPolyTime_mkRVState hT' hx' hrem'
      (ComputableInPolyTime.const (encOut := encBool) false)
      ((ComputableInPolyTime.cons encUndoRec).comp (hrec.prod hstk)))
  refine h.of_enc_eq fun p => congrArg encRVState ?_
  unfold rvBltFn; dsimp only [Function.comp_def]
  by_cases h1 : p.1.1.iet.totalLen - p.1.1.iet.lens.getD p.2 0 ≤ p.1.1.x
  · by_cases h2 : p.1.1.iet.wts.getD p.1.2 1 ≤ p.1.1.rem
    · simp only [ge_iff_le, h1, h2, decide_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [ge_iff_le, h1, h2, decide_true, decide_false, Bool.not_false, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
  · simp only [ge_iff_le, h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

public theorem computableInPolyTime_rvAltFn :
    ComputableInPolyTime (fun p : (RVState × ℕ) × ℕ => rvAltFn p.1.1 p.1.2 p.2)
      (encPair (encPair encRVState encNat) encNat) encRVState := by
  obtain ⟨hT, htop, hbot, hlens, hwts, hx, hrem, hstk, haId, hbId,
    hM, ha, hb, hwA, hwB, htpA, hbpA, htpB, hbpB⟩ := rvp2_proj_poly
  have hgeM := ComputableInPolyTime.binary_le' (ComputableInPolyTime.binary_sub' hM ha) hx
  have hgeR := ComputableInPolyTime.binary_le' hwA hrem
  have hx' := ComputableInPolyTime.ite hgeM
    (ComputableInPolyTime.ite hgeR
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_sub' hx htpA) hbpA) hx) hx
  have hrem' := ComputableInPolyTime.ite hgeM
    (ComputableInPolyTime.ite hgeR (ComputableInPolyTime.binary_sub' hrem hwA) hrem) hrem
  have hstop := ComputableInPolyTime.bool_and.comp
    (hgeM.prod (ComputableInPolyTime.bool_not.comp hgeR))
  have hns := ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_add' htpB hb) ha
  have hrec := computableInPolyTime_mkSingle.comp ((((hns.prod ha).prod htpB).prod hbpB).prod hwB)
  have hT' := computableInPolyTime_mkWeightedIIET
    (computableInPolyTime_insertAfter.comp
      (((computableInPolyTime_dropLast.comp htop).prod hbId).prod haId))
    hbot
    (computableInPolyTime_natSet.comp
      ((hlens.prod hbId).prod (ComputableInPolyTime.binary_sub' hb ha)))
    (computableInPolyTime_natSet.comp
      ((hwts.prod haId).prod (ComputableInPolyTime.binary_add' hwA hwB)))
  have h := ComputableInPolyTime.ite hstop
    (computableInPolyTime_mkRVState hT hx' hrem'
      (ComputableInPolyTime.const (encOut := encBool) true) hstk)
    (computableInPolyTime_mkRVState hT' hx' hrem'
      (ComputableInPolyTime.const (encOut := encBool) false)
      ((ComputableInPolyTime.cons encUndoRec).comp (hrec.prod hstk)))
  refine h.of_enc_eq fun p => congrArg encRVState ?_
  unfold rvAltFn; dsimp only [Function.comp_def]
  by_cases h1 : p.1.1.iet.totalLen - p.1.1.iet.lens.getD p.1.2 0 ≤ p.1.1.x
  · by_cases h2 : p.1.1.iet.wts.getD p.1.2 1 ≤ p.1.1.rem
    · simp only [ge_iff_le, h1, h2, decide_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [ge_iff_le, h1, h2, decide_true, decide_false, Bool.not_false, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
  · simp only [ge_iff_le, h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

end Papers.arxiv_2112_11607
