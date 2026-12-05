module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Marta Piecyk, Paweł
   Rzążewski, "Faster 3-coloring of small-diameter graphs", arXiv:2104.13860,
   https://arxiv.org/abs/2104.13860. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2104_13860.Defs
public import Papers.arxiv_2104_13860.Diam2Recurrence
public import Papers.arxiv_2104_13860.Diam3Primitives
public import Papers.arxiv_2104_13860.Edwards
public import Papers.arxiv_2104_13860.LayerStructure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Executable branching primitives and contraction for Section 4

This module provides the constant pruned-branch instance `rawFailInst`, the non-edge vertex
contraction primitive `rawContractPair` with its diameter/homomorphism/`V_{≥3}` specification,
and the executable B0–B4 selectors and list-fixing operations with `ComputableInPolyTime`
certificates.
-/

public section

namespace Papers.arxiv_2104_13860

open Cslib.Complexity Turing.MultiTapeTM FinListGraph

section Diam2Branching

/-- Constant empty-list `RawInstance` (1 vertex, empty list) used for pruned branches. -/
@[expose] def rawFailInst (q : ℕ) : RawInstance :=
  (1, [false], List.replicate q false)

/-- Vertex count of `rawFailInst q`. -/
theorem rawFailInst_fst (q : ℕ) : (rawFailInst q).1 = 1 := rfl

/-- Every color `c < q` is absent from vertex `0`'s list in `rawFailInst q`. -/
theorem rawHasColor_failInst {q c : ℕ} (hc : c < q) :
    rawHasColor q (rawFailInst q) 0 c = false := by
  rw [rawHasColor_eq_getD]
  simp [rawFailInst, List.getD_eq_getElem?_getD, hc]

theorem rawFailInst_valid (q : ℕ) : RawValid q (rawFailInst q) := by
  refine ⟨by simp [rawFailInst], by simp [rawFailInst], ?_, ?_⟩
  · intro u v
    have hu : u.val = 0 := by have := u.isLt; simp [rawFailInst] at this; omega
    have hv : v.val = 0 := by have := v.isLt; simp [rawFailInst] at this; omega
    simp [rawFailInst, rawAdj_eq_getD, hu, hv]
  · intro u
    have hu : u.val = 0 := by have := u.isLt; simp [rawFailInst] at this; omega
    simp [rawFailInst, rawAdj_eq_getD, hu]

theorem rawHasEmptyList_failInst (q : ℕ) : rawHasEmptyList q (rawFailInst q) = true := by
  rw [rawHasEmptyList_eq_any]
  simp only [rawFailInst_fst, List.any_eq_true, List.mem_range, beq_iff_eq, rawListSize_eq_countP,
    List.countP_eq_zero]
  refine ⟨0, Nat.zero_lt_one, fun a ha => ?_⟩
  rw [rawHasColor_failInst ha]
  decide

/-- Index skip map `Fin (n - 1) → Fin n \ {v}`. -/
@[expose] def skipIdx (v i : ℕ) : ℕ :=
  if i < v then i else i + 1

/-- Contract two distinct vertices `u, v` of `r` into `u` (deleting `v`, uniting neighborhoods into
`u`, and intersecting `L(u) ∩ L(v)`). -/
@[expose] def rawContractPair (q : ℕ) (r : RawInstance) (u v : ℕ) : RawInstance :=
  let n' := r.1 - 1
  (n',
    (List.range n').flatMap fun i =>
      (List.range n').map fun j =>
        let xi := skipIdx v i
        let xj := skipIdx v j
        !(i == j) &&
          (rawAdj r xi xj || ((xi == u) && rawAdj r v xj) || ((xj == u) && rawAdj r v xi)),
    (List.range n').flatMap fun i =>
      (List.range q).map fun c =>
        let xi := skipIdx v i
        if xi == u then rawHasColor q r u c && rawHasColor q r v c
        else rawHasColor q r xi c)

theorem computableInPolyTime_rawContractPair (q : ℕ) :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => rawContractPair q p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) encRaw := by
  unfold rawContractPair
  let e3 := encPair (encPair encRaw encUnary) encUnary
  let e4 := encPair e3 encUnary
  have hr3 : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.1.1) e3 encRaw :=
    (ComputableInPolyTime.fst encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  have hn3 :
      ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.1.1.1 - 1) e3 encUnary :=
    ComputableInPolyTime.unary_sub'
      ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hr3)
      (ComputableInPolyTime.const 1)
  have hskip : ComputableInPolyTime (fun p : ℕ × ℕ => skipIdx p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    unfold skipIdx
    convert ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.snd encUnary encUnary)
        (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.snd encUnary encUnary)
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encUnary encUnary)
        (ComputableInPolyTime.const 1)) using 1
    funext p; simp
  have hadj : ComputableInPolyTime
      (fun p : (RawInstance × ℕ) × ℕ =>
        (List.range (p.1.1.1 - 1)).flatMap fun i =>
          (List.range (p.1.1.1 - 1)).map fun j =>
            let xi := skipIdx p.2 i
            let xj := skipIdx p.2 j
            !(i == j) &&
              (rawAdj p.1.1 xi xj ||
                ((xi == p.1.2) && rawAdj p.1.1 p.2 xj) ||
                ((xj == p.1.2) && rawAdj p.1.1 p.2 xi))) e3 encBits := by
    refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.range.comp hn3) ?_
    refine ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.range.comp (hn3.comp (ComputableInPolyTime.fst e3 encUnary))) ?_
    have hp3 := (ComputableInPolyTime.fst e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary)
    have hr5 := hr3.comp hp3
    have hu5 := ((ComputableInPolyTime.snd encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)).comp hp3
    have hv5 := (ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary).comp hp3
    have hi5 := (ComputableInPolyTime.snd e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary)
    have hj5 := ComputableInPolyTime.snd e4 encUnary
    have hxi := hskip.comp (hv5.prod hi5)
    have hxj := hskip.comp (hv5.prod hj5)
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hi5 hj5)).prod
        (ComputableInPolyTime.bool_or.comp
          ((ComputableInPolyTime.bool_or.comp
            ((computableInPolyTime_rawAdj' hr5 hxi hxj).prod
              (ComputableInPolyTime.bool_and.comp
                ((ComputableInPolyTime.unary_beq hxi hu5).prod
                  (computableInPolyTime_rawAdj' hr5 hv5 hxj))))).prod
            (ComputableInPolyTime.bool_and.comp
              ((ComputableInPolyTime.unary_beq hxj hu5).prod
                (computableInPolyTime_rawAdj' hr5 hv5 hxi))))))
  have hlist : ComputableInPolyTime
      (fun p : (RawInstance × ℕ) × ℕ =>
        (List.range (p.1.1.1 - 1)).flatMap fun i =>
          (List.range q).map fun c =>
            let xi := skipIdx p.2 i
            if xi == p.1.2 then rawHasColor q p.1.1 p.1.2 c && rawHasColor q p.1.1 p.2 c
            else rawHasColor q p.1.1 xi c) e3 encBits := by
    refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.range.comp hn3) ?_
    refine ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.const (List.range q)) ?_
    have hp3 := (ComputableInPolyTime.fst e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary)
    have hr5 := hr3.comp hp3
    have hu5 := ((ComputableInPolyTime.snd encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)).comp hp3
    have hv5 := (ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary).comp hp3
    have hi5 := (ComputableInPolyTime.snd e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary)
    have hc5 := ComputableInPolyTime.snd e4 encUnary
    have hxi := hskip.comp (hv5.prod hi5)
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hxi hu5)
      (ComputableInPolyTime.bool_and.comp
        ((computableInPolyTime_rawHasColor' q hr5 hu5 hc5).prod
          (computableInPolyTime_rawHasColor' q hr5 hv5 hc5)))
      (computableInPolyTime_rawHasColor' q hr5 hxi hc5)
  exact hn3.prod (hadj.prod hlist)

/-- Number of vertices with list size at least `3`. -/
@[expose] def rawVge3Count (q : ℕ) (r : RawInstance) : ℕ :=
  (List.range r.1).countP fun u => decide (3 ≤ rawListSize q r u)

/-- Counting characterization of `rawVge3Count`. -/
theorem rawVge3Count_eq_countP (q : ℕ) (r : RawInstance) :
    rawVge3Count q r = (List.range r.1).countP (fun u => decide (3 ≤ rawListSize q r u)) := rfl

/-- `rawHasVge3 q r = false` iff `rawVge3Count q r = 0`. -/
theorem rawHasVge3_eq_false_iff_count {q : ℕ} (r : RawInstance) :
    rawHasVge3 q r = false ↔ rawVge3Count q r = 0 := by
  rw [rawHasVge3_eq_any, rawVge3Count_eq_countP, List.any_eq_false, List.countP_eq_zero]

theorem rawVge3Count_le (q : ℕ) (r : RawInstance) : rawVge3Count q r ≤ r.1 := by
  unfold rawVge3Count
  exact (List.countP_le_length).trans (by simp)

theorem rawVge3Count_drop_le {q : ℕ} (r r' : RawInstance) (h1 : r'.1 = r.1)
    (hsub : ∀ u < r.1, ∀ c < q, rawHasColor q r' u c = true → rawHasColor q r u c = true)
    (S : Finset (Fin r.1))
    (hdrop : ∀ u ∈ S, 3 ≤ rawListSize q r u.val ∧ rawListSize q r' u.val ≤ 2) :
    rawVge3Count q r' + S.card ≤ rawVge3Count q r := by
  have hle_u : ∀ u : Fin r.1, rawListSize q r' u.val ≤ rawListSize q r u.val := fun u => by
    rw [rawListSize_eq_countP, rawListSize_eq_countP]
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    have hnd1 : ((List.range q).filter fun c => rawHasColor q r' u.val c).Nodup :=
      List.nodup_range.filter _
    have hnd2 : ((List.range q).filter fun c => rawHasColor q r u.val c).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
    refine Finset.card_le_card fun c hc => ?_
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hc ⊢
    exact ⟨hc.1, hsub u.val u.isLt c hc.1 hc.2⟩
  unfold rawVge3Count
  rw [h1, List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hnd1 : ((List.range r.1).filter fun u => decide (3 ≤ rawListSize q r' u)).Nodup :=
    List.nodup_range.filter _
  have hnd2 : ((List.range r.1).filter fun u => decide (3 ≤ rawListSize q r u)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
  set A := ((List.range r.1).filter fun u => decide (3 ≤ rawListSize q r' u)).toFinset
  set B := ((List.range r.1).filter fun u => decide (3 ≤ rawListSize q r u)).toFinset
  let Sval : Finset ℕ := S.image Fin.val
  have hSval_card : Sval.card = S.card := Finset.card_image_of_injective S Fin.val_injective
  have hdisj : Disjoint A Sval := by
    rw [Finset.disjoint_left]
    intro x hxA hxS
    simp only [A, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hxA
    obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hxS
    have := (hdrop u huS).2
    omega
  have hsubAB : A ∪ Sval ⊆ B := by
    intro x hx
    simp only [B, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    rcases Finset.mem_union.mp hx with hxA | hxS
    · simp only [A, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hxA
      exact ⟨hxA.1, hxA.2.trans (hle_u ⟨x, hxA.1⟩)⟩
    · obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hxS
      exact ⟨u.isLt, (hdrop u huS).1⟩
  have hcard := Finset.card_le_card hsubAB
  rw [Finset.card_union_of_disjoint hdisj, hSval_card] at hcard
  exact hcard

theorem rawContractPair_spec {q : ℕ} (H : LoopGraph (Fin q))
    (r : RawInstance) (hr : RawValid q r)
    {u v : Fin (rawToFinListGraph r hr).n} (huv : u ≠ v)
    (hnadj : ¬ (rawToFinListGraph r hr).toSimpleGraph.Adj u v) :
    ∃ hr' : RawValid q (rawContractPair q r u.val v.val),
      (rawToFinListGraph (rawContractPair q r u.val v.val) hr').toSimpleGraph.ediam ≤
        (rawToFinListGraph r hr).toSimpleGraph.ediam ∧
      (HasListHomomorphism
        (rawToFinListGraph (rawContractPair q r u.val v.val) hr').toSimpleGraph H
        (rawToFinListGraph (rawContractPair q r u.val v.val) hr').listFinset ↔
       ∃ φ : Fin (rawToFinListGraph r hr).n → Fin q,
         IsListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
           (rawToFinListGraph r hr).listFinset φ ∧ φ u = φ v) ∧
      (3 ≤ rawListSize q r v.val →
        rawVge3Count q (rawContractPair q r u.val v.val) + 1 ≤ rawVge3Count q r) := by
  classical
  let rc := rawContractPair q r u.val v.val
  have hrc1 : rc.1 = r.1 - 1 := rfl
  have hu_lt : u.val < r.1 := u.isLt
  have hv_lt : v.val < r.1 := v.isLt
  have hr_pos : 1 ≤ r.1 := Nat.pos_of_ne_zero (by omega)
  have hskip_lt : ∀ i < r.1 - 1, skipIdx v.val i < r.1 := fun i hi => by
    unfold skipIdx; split_ifs <;> omega
  have hskip_ne : ∀ i < r.1 - 1, skipIdx v.val i ≠ v.val := fun i hi => by
    unfold skipIdx; split_ifs <;> omega
  have hskip_inj : ∀ i j, skipIdx v.val i = skipIdx v.val j → i = j := fun i j h => by
    unfold skipIdx at h; split_ifs at h <;> omega
  have hadj_getD : ∀ i < r.1 - 1, ∀ j < r.1 - 1,
      rawAdj rc i j =
        (!(i == j) &&
          (rawAdj r (skipIdx v.val i) (skipIdx v.val j) ||
            ((skipIdx v.val i == u.val) && rawAdj r v.val (skipIdx v.val j)) ||
            ((skipIdx v.val j == u.val) && rawAdj r v.val (skipIdx v.val i)))) := fun i hi j hj =>
    flatMap_range_map_range_getD (r.1 - 1) (r.1 - 1) _ hi hj
  have hlist_getD : ∀ i < r.1 - 1, ∀ c < q,
      rawHasColor q rc i c =
        (if skipIdx v.val i == u.val then rawHasColor q r u.val c && rawHasColor q r v.val c
         else rawHasColor q r (skipIdx v.val i) c) := fun i hi c hc =>
    flatMap_range_map_range_getD (r.1 - 1) q _ hi hc
  have hrc_val : RawValid q rc := by
    refine ⟨flatMap_range_map_range_length _ _ _, flatMap_range_map_range_length _ _ _, ?_, ?_⟩
    · intro i j
      rw [hadj_getD i.val i.isLt j.val j.isLt, hadj_getD j.val j.isLt i.val i.isLt]
      have hsym := hr.adj_symm ⟨skipIdx v.val i.val, hskip_lt i.val i.isLt⟩
        ⟨skipIdx v.val j.val, hskip_lt j.val j.isLt⟩
      change rawAdj r (skipIdx v.val i.val) (skipIdx v.val j.val) =
        rawAdj r (skipIdx v.val j.val) (skipIdx v.val i.val) at hsym
      have hbeq : (i.val == j.val) = (j.val == i.val) := by
        by_cases h : i.val = j.val
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hsym, hbeq]
      cases (j.val == i.val) <;>
        cases rawAdj r (skipIdx v.val j.val) (skipIdx v.val i.val) <;>
        cases (skipIdx v.val i.val == u.val) <;>
        cases (skipIdx v.val j.val == u.val) <;>
        cases rawAdj r v.val (skipIdx v.val j.val) <;>
        cases rawAdj r v.val (skipIdx v.val i.val) <;> rfl
    · intro i
      rw [hadj_getD i.val i.isLt i.val i.isLt]
      simp
  let G := (rawToFinListGraph r hr).toSimpleGraph
  let L := (rawToFinListGraph r hr).listFinset
  let Gc := (rawToFinListGraph rc hrc_val).toSimpleGraph
  let Lc := (rawToFinListGraph rc hrc_val).listFinset
  let toF : Fin (rawToFinListGraph rc hrc_val).n →
      {x : Fin (rawToFinListGraph r hr).n // x ≠ v} :=
    fun i => ⟨⟨skipIdx v.val i.val, hskip_lt i.val i.isLt⟩, fun h =>
      hskip_ne i.val i.isLt (congrArg Fin.val h)⟩
  let invF : {x : Fin (rawToFinListGraph r hr).n // x ≠ v} →
      Fin (rawToFinListGraph rc hrc_val).n :=
    fun x => ⟨if x.1.val < v.val then x.1.val else x.1.val - 1, by
      have hxlt : x.1.val < r.1 := x.1.isLt
      have hxne : x.1.val ≠ v.val := fun h => x.2 (Fin.ext h)
      change (if x.1.val < v.val then x.1.val else x.1.val - 1) < r.1 - 1
      split_ifs <;> omega⟩
  have hinv_to : ∀ i, invF (toF i) = i := fun i => Fin.ext (by
    dsimp [toF, invF, skipIdx]; split_ifs <;> omega)
  have hto_inv : ∀ x, toF (invF x) = x := fun x => Subtype.ext (Fin.ext (by
    have hxne : x.1.val ≠ v.val := fun h => x.2 (Fin.ext h)
    dsimp [toF, invF, skipIdx]; split_ifs <;> omega))
  have hadj_iff : ∀ i j, Gc.Adj i j ↔ (contractPair G u v).Adj (toF i) (toF j) := fun i j => by
    change rawAdj rc i.val j.val = true ↔
      (toF i ≠ toF j ∧
        (rawAdj r (skipIdx v.val i.val) (skipIdx v.val j.val) = true ∨
          ((toF i).1 = u ∧ rawAdj r v.val (skipIdx v.val j.val) = true) ∨
          ((toF j).1 = u ∧ rawAdj r v.val (skipIdx v.val i.val) = true)))
    rw [hadj_getD i.val i.isLt j.val j.isLt]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq,
      beq_eq_false_iff_ne]
    have hne_iff : i.val ≠ j.val ↔ toF i ≠ toF j := by
      constructor
      · intro h hij; exact h (hskip_inj i.val j.val (congrArg (fun z => z.1.val) hij))
      · intro h hij; exact h (congrArg toF (Fin.ext hij))
    rw [hne_iff]
    constructor
    · rintro ⟨hne, (h1 | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩⟩
      · exact ⟨hne, Or.inl h1⟩
      · exact ⟨hne, Or.inr (Or.inl ⟨Fin.ext h2a, h2b⟩)⟩
      · exact ⟨hne, Or.inr (Or.inr ⟨Fin.ext h3a, h3b⟩)⟩
    · rintro ⟨hne, h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩⟩
      · exact ⟨hne, Or.inl (Or.inl h1)⟩
      · exact ⟨hne, Or.inl (Or.inr ⟨congrArg Fin.val h2a, h2b⟩)⟩
      · exact ⟨hne, Or.inr ⟨congrArg Fin.val h3a, h3b⟩⟩
  refine ⟨hrc_val, ?_, ?_, ?_⟩
  · let iso : Gc ≃g contractPair G u v :=
      { toEquiv := ⟨toF, invF, hinv_to, hto_inv⟩
        map_rel_iff' := fun {i j} => (hadj_iff i j).symm }
    have hediam_eq : Gc.ediam = (contractPair G u v).ediam := by
      simp only [SimpleGraph.ediam]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun i => iSup_le fun j => ?_
        rw [← iso.edist_eq i j]; exact le_iSup₂_of_le (iso i) (iso j) le_rfl
      · refine iSup_le fun x => iSup_le fun y => ?_
        rw [← iso.symm.edist_eq x y]; exact le_iSup₂_of_le (iso.symm x) (iso.symm y) le_rfl
    rw [hediam_eq]
    exact ediam_contractPair_le G huv hnadj
  · have hlist_eq : ∀ i, Lc i = if (toF i).1 = u then L u ∩ L v else L (toF i).1 := fun i => by
      ext c
      simp only [Lc, L, FinListGraph.mem_listFinset]
      change rawHasColor q rc i.val c.val = true ↔ _
      rw [hlist_getD i.val i.isLt c.val c.isLt]
      by_cases hiu : (toF i).1 = u
      · have hval : skipIdx v.val i.val = u.val := congrArg Fin.val hiu
        simp only [hiu, ite_true, hval, beq_self_eq_true, Finset.mem_inter,
          FinListGraph.mem_listFinset, Bool.and_eq_true]
        rfl
      · have hval : skipIdx v.val i.val ≠ u.val := fun h => hiu (Fin.ext h)
        simp only [hiu, ite_false, beq_eq_false_iff_ne.mpr hval, Bool.false_eq_true,
          FinListGraph.mem_listFinset]
        rfl
    rw [← hasListHomomorphism_contractPair_iff G H L huv hnadj]
    simp only [hasListHomomorphism_iff, isListHomomorphism_iff]
    constructor
    · rintro ⟨ψ, hψ1, hψ2⟩
      refine ⟨fun x => ψ (invF x), fun x y hxy => ?_, fun x => ?_⟩
      · exact hψ1 (invF x) (invF y) ((hadj_iff _ _).mpr (by rwa [hto_inv, hto_inv]))
      · have h : ψ (invF x) ∈ Lc (invF x) := hψ2 (invF x)
        rw [hlist_eq, hto_inv] at h
        exact h
    · rintro ⟨ψ, hψ1, hψ2⟩
      refine ⟨fun i => ψ (toF i), fun i j hij => ?_, fun i => ?_⟩
      · exact hψ1 (toF i) (toF j) ((hadj_iff i j).mp hij)
      · change ψ (toF i) ∈ Lc i
        rw [hlist_eq]; exact hψ2 (toF i)
  · intro hv3
    unfold rawVge3Count
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    have hnd1 : ((List.range rc.1).filter fun i => decide (3 ≤ rawListSize q rc i)).Nodup :=
      List.nodup_range.filter _
    have hnd2 : ((List.range r.1).filter fun i => decide (3 ≤ rawListSize q r i)).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
    set S1 := ((List.range rc.1).filter fun i => decide (3 ≤ rawListSize q rc i)).toFinset
    set S2 := ((List.range r.1).filter fun i => decide (3 ≤ rawListSize q r i)).toFinset
    have hv_mem : v.val ∈ S2 := by
      simp only [S2, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨v.isLt, hv3⟩
    have hle_erase : S1.card ≤ (S2.erase v.val).card := by
      refine Finset.card_le_card_of_injOn (skipIdx v.val) (fun i hi => ?_)
        (fun i _ j _ h => hskip_inj i j h)
      rw [Finset.mem_coe] at hi ⊢
      simp only [S1, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
      have hilt : i < r.1 - 1 := hi.1
      have hsz_le : rawListSize q rc i ≤ rawListSize q r (skipIdx v.val i) := by
        rw [rawListSize_eq_countP, rawListSize_eq_countP]
        rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
        have hndA : ((List.range q).filter fun c => rawHasColor q rc i c).Nodup :=
          List.nodup_range.filter _
        have hndB : ((List.range q).filter fun c =>
            rawHasColor q r (skipIdx v.val i) c).Nodup := List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hndA, ← List.toFinset_card_of_nodup hndB]
        refine Finset.card_le_card fun c hc => ?_
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hc ⊢
        refine ⟨hc.1, ?_⟩
        have h2 := hc.2
        rw [hlist_getD i hilt c hc.1] at h2
        split_ifs at h2 with heq
        · rw [beq_iff_eq.mp heq]
          exact (Bool.and_eq_true _ _).mp h2 |>.1
        · exact h2
      rw [Finset.mem_erase]
      refine ⟨hskip_ne i hilt, ?_⟩
      simp only [S2, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hskip_lt i hilt, hi.2.trans hsz_le⟩
    rw [Finset.card_erase_of_mem hv_mem] at hle_erase
    have hpos : 1 ≤ S2.card := Finset.card_pos.mpr ⟨v.val, hv_mem⟩
    omega

/-- Degree of `v` into `V_{≥3}` in a `RawInstance`. -/
@[expose] def rawVge3Deg (q : ℕ) (r : RawInstance) (v : ℕ) : ℕ :=
  (List.range r.1).countP fun u => rawAdj r v u && decide (3 ≤ rawListSize q r u)

/-- Counting characterization of `rawVge3Deg`. -/
theorem rawVge3Deg_eq_countP (q : ℕ) (r : RawInstance) (v : ℕ) :
    rawVge3Deg q r v =
      (List.range r.1).countP (fun u => rawAdj r v u && decide (3 ≤ rawListSize q r u)) := rfl

/-- `rawVge3Deg q r v ≤ rawVge3Count q r`. -/
theorem rawVge3Deg_le_rawVge3Count {q : ℕ} (r : RawInstance) (v : ℕ) :
    rawVge3Deg q r v ≤ rawVge3Count q r := by
  unfold rawVge3Deg rawVge3Count
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hnd1 : ((List.range r.1).filter fun u =>
      rawAdj r v u && decide (3 ≤ rawListSize q r u)).Nodup := List.nodup_range.filter _
  have hnd2 : ((List.range r.1).filter fun u =>
      decide (3 ≤ rawListSize q r u)).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
  refine Finset.card_le_card fun u hu => ?_
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true] at hu ⊢
  exact ⟨hu.1, hu.2.2⟩

/-- B1 selector: a vertex `v ∈ V₂ ∪ V_{≥3}` with `(deg_{V_{≥3}}(v))^3 > μ^2`. -/
@[expose] def rawB1Vertex (q : ℕ) (r : RawInstance) (mu : ℕ) : Option ℕ :=
  (List.range r.1).find? fun v =>
    decide (2 ≤ rawListSize q r v) && decide (mu * mu < (rawVge3Deg q r v) ^ 3)

/-- Number of vertices `u ∈ V_{≥3}` outside the closed 2-ball of `v` in `G[V_{≥3}]`. -/
@[expose] def rawVge3Ball2Missing (q : ℕ) (r : RawInstance) (v : ℕ) : ℕ :=
  (List.range r.1).countP fun u =>
    decide (3 ≤ rawListSize q r u) &&
      !((u == v) || rawAdj r v u ||
        (List.range r.1).any fun w =>
          decide (3 ≤ rawListSize q r w) && rawAdj r v w && rawAdj r w u)

/-- Counting characterization of `rawVge3Ball2Missing`. -/
theorem rawVge3Ball2Missing_eq_countP (q : ℕ) (r : RawInstance) (v : ℕ) :
    rawVge3Ball2Missing q r v =
      (List.range r.1).countP (fun u =>
        decide (3 ≤ rawListSize q r u) &&
          !((u == v) || rawAdj r v u ||
            (List.range r.1).any fun w =>
              decide (3 ≤ rawListSize q r w) && rawAdj r v w && rawAdj r w u)) := rfl

/-- B2 selector: a vertex `v ∈ V_{≥3}` with `(4 * q^2 * missing(v))^3 > μ^2`. -/
@[expose] def rawB2Vertex (q : ℕ) (r : RawInstance) (mu : ℕ) : Option ℕ :=
  (List.range r.1).find? fun v =>
    decide (3 ≤ rawListSize q r v) &&
      decide (mu * mu < (4 * q * q * rawVge3Ball2Missing q r v) ^ 3)

/-- Number of `w ∈ V_{≥3}` sharing a common neighbor `z ∈ V_{≥3}` with both `u` and `v`. -/
@[expose] def rawCommon3Count (q : ℕ) (r : RawInstance) (u v : ℕ) : ℕ :=
  (List.range r.1).countP fun w =>
    decide (3 ≤ rawListSize q r w) &&
      (List.range r.1).any fun z =>
        decide (3 ≤ rawListSize q r z) && rawAdj r u z && rawAdj r v z && rawAdj r w z

/-- Counting characterization of `rawCommon3Count`. -/
theorem rawCommon3Count_eq_countP (q : ℕ) (r : RawInstance) (u v : ℕ) :
    rawCommon3Count q r u v =
      (List.range r.1).countP (fun w =>
        decide (3 ≤ rawListSize q r w) &&
          (List.range r.1).any fun z =>
            decide (3 ≤ rawListSize q r z) && rawAdj r u z && rawAdj r v z && rawAdj r w z) := rfl

/-- `rawCommon3Count q r u v ≤ rawVge3Count q r`. -/
theorem rawCommon3Count_le_rawVge3Count {q : ℕ} (r : RawInstance) (u v : ℕ) :
    rawCommon3Count q r u v ≤ rawVge3Count q r := by
  unfold rawCommon3Count rawVge3Count
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hnd1 : ((List.range r.1).filter fun w =>
      decide (3 ≤ rawListSize q r w) &&
        (List.range r.1).any fun z =>
          decide (3 ≤ rawListSize q r z) && rawAdj r u z && rawAdj r v z &&
            rawAdj r w z).Nodup := List.nodup_range.filter _
  have hnd2 : ((List.range r.1).filter fun w =>
      decide (3 ≤ rawListSize q r w)).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
  refine Finset.card_le_card fun w hw => ?_
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true] at hw ⊢
  exact ⟨hw.1, hw.2.1⟩

/-- B3 second-vertex selector given `u`. -/
@[expose] def rawB3Second (q : ℕ) (r : RawInstance) (mu u : ℕ) : Option ℕ :=
  (List.range r.1).find? fun v =>
    decide (3 ≤ rawListSize q r v) && !(u == v) &&
      decide (mu * mu < (rawCommon3Count q r u v) ^ 3)

/-- B3 first-vertex selector. -/
@[expose] def rawB3First (q : ℕ) (r : RawInstance) (mu : ℕ) : Option ℕ :=
  (List.range r.1).find? fun u =>
    decide (3 ≤ rawListSize q r u) && (rawB3Second q r mu u).isSome

/-- List of vertices with `|L(u)| ≥ 3`. -/
@[expose] def rawVge3List (q : ℕ) (r : RawInstance) : List ℕ :=
  (List.range r.1).filter fun u => decide (3 ≤ rawListSize q r u)

/-- Length of `rawVge3List q r` equals `rawVge3Count q r`. -/
theorem rawVge3List_length (q : ℕ) (r : RawInstance) :
    (rawVge3List q r).length = rawVge3Count q r := by
  unfold rawVge3List rawVge3Count
  rw [List.countP_eq_length_filter]

/-- Membership characterization of `rawVge3List`. -/
theorem mem_rawVge3List_iff (q : ℕ) (r : RawInstance) (u : ℕ) :
    u ∈ rawVge3List q r ↔ u < r.1 ∧ 3 ≤ rawListSize q r u := by
  simp [rawVge3List]

/-- Decode the `k` base-`B` digits for `S` from binary index `idx` (`B = q * mu + 2`). -/
@[expose] def rawB4DecodeS (q mu k idx : ℕ) : List ℕ :=
  let B := q * mu + 2
  (List.range k).map fun j => min (mu + 1) ((idx / B ^ (j + 1)) % B)

/-- Explicit `List.map` formula for `rawB4DecodeS`. -/
theorem rawB4DecodeS_eq_map (q mu k idx : ℕ) :
    rawB4DecodeS q mu k idx =
      (List.range k).map (fun j => min (mu + 1) ((idx / (q * mu + 2) ^ (j + 1)) % (q * mu + 2))) :=
  rfl

/-- Decode the `k` base-`B` digits for `S̃` from binary index `idx` (`B = q * mu + 2`). -/
@[expose] def rawB4DecodeStilde (q mu k idx : ℕ) : List ℕ :=
  let B := q * mu + 2
  (List.range k).map fun j => min (q * mu + 1) ((idx / B ^ (k + 1 + j)) % B)

/-- Explicit `List.map` formula for `rawB4DecodeStilde`. -/
theorem rawB4DecodeStilde_eq_map (q mu k idx : ℕ) :
    rawB4DecodeStilde q mu k idx =
      (List.range k).map
        (fun j => min (q * mu + 1) ((idx / (q * mu + 2) ^ (k + 1 + j)) % (q * mu + 2))) :=
  rfl

/-- Forced color (`< q`) for vertex `u` in B4, or `q` if unconstrained. -/
@[expose] def rawB4FixedColor (q a : ℕ) (vge3 sList stList : List ℕ) (u : ℕ) : ℕ :=
  let pos := vge3.idxOf u
  if decide (pos < vge3.length) then
    if sList.any (fun d => d == pos) then a
    else
      (stList.find? fun e =>
        decide (e < q * vge3.length) && (e / q == pos) && (e % q != a)).elim q (fun e => e % q)
  else q

/-- Explicit case-split formula for `rawB4FixedColor`. -/
theorem rawB4FixedColor_eq (q a : ℕ) (vge3 sList stList : List ℕ) (u : ℕ) :
    rawB4FixedColor q a vge3 sList stList u =
      let pos := vge3.idxOf u
      if decide (pos < vge3.length) then
        if sList.any (fun d => d == pos) then a
        else
          (stList.find? fun e =>
            decide (e < q * vge3.length) && (e / q == pos) && (e % q != a)).elim q (fun e => e % q)
      else q := rfl

/-- Apply the decoded B4 color restrictions `(a, sList, stList)` to `r`. -/
@[expose] def rawFixB4Lists (q a : ℕ) (r : RawInstance) (vge3 sList stList : List ℕ) :
    RawInstance :=
  (r.1, r.2.1,
    (List.range r.1).flatMap fun u =>
      (List.range q).map fun c =>
        let fc := rawB4FixedColor q a vge3 sList stList u
        if decide (fc < q) then rawHasColor q r u c && (c == fc) else rawHasColor q r u c)

/-! #### Polynomial-time certificates for B0–B4 primitives -/

theorem computableInPolyTime_rawVge3Count (q : ℕ) :
    ComputableInPolyTime (rawVge3Count q) encRaw encUnary := by
  unfold rawVge3Count
  refine ComputableInPolyTime.countPWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.fst encUnary (encPair encBits encBits))) ?_
  exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
    (computableInPolyTime_rawListSize' q (ComputableInPolyTime.fst encRaw encUnary)
      (ComputableInPolyTime.snd encRaw encUnary))

theorem computableInPolyTime_rawVge3Deg (q : ℕ) :
    ComputableInPolyTime (fun p : RawInstance × ℕ => rawVge3Deg q p.1 p.2)
      (encPair encRaw encUnary) encUnary := by
  unfold rawVge3Deg
  let e2 := encPair encRaw encUnary
  refine ComputableInPolyTime.countPWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp
        (ComputableInPolyTime.fst encRaw encUnary))) ?_
  have hr := (ComputableInPolyTime.fst encRaw encUnary).comp (ComputableInPolyTime.fst e2 encUnary)
  have hv := (ComputableInPolyTime.snd encRaw encUnary).comp (ComputableInPolyTime.fst e2 encUnary)
  have hu := ComputableInPolyTime.snd e2 encUnary
  exact ComputableInPolyTime.bool_and.comp
    ((computableInPolyTime_rawAdj' hr hv hu).prod
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
        (computableInPolyTime_rawListSize' q hr hu)))

private lemma computableInPolyTime_findRangeRawNat
    {pred : RawInstance × ℕ → ℕ → Bool}
    (hpred : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => pred x.1 x.2)
      (encPair (encPair encRaw encUnary) encUnary) encBool) :
    ComputableInPolyTime
      (fun p : RawInstance × ℕ => (List.range p.1.1).find? fun v => pred p v)
      (encPair encRaw encUnary) (encOption encUnary) :=
  ComputableInPolyTime.findWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp
        (ComputableInPolyTime.fst encRaw encUnary)))
    hpred

theorem computableInPolyTime_rawB1Vertex (q : ℕ) :
    ComputableInPolyTime (fun p : RawInstance × ℕ => rawB1Vertex q p.1 p.2)
      (encPair encRaw encUnary) (encOption encUnary) := by
  unfold rawB1Vertex
  let e2 := encPair encRaw encUnary
  refine computableInPolyTime_findRangeRawNat ?_
  have hr := (ComputableInPolyTime.fst encRaw encUnary).comp (ComputableInPolyTime.fst e2 encUnary)
  have hmu := (ComputableInPolyTime.snd encRaw encUnary).comp (ComputableInPolyTime.fst e2 encUnary)
  have hv := ComputableInPolyTime.snd e2 encUnary
  have hmub := ComputableInPolyTime.unary_to_binary.comp hmu
  have hdegb := ComputableInPolyTime.unary_to_binary.comp
    ((computableInPolyTime_rawVge3Deg q).comp (hr.prod hv))
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2)
      (computableInPolyTime_rawListSize' q hr hv)).prod
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.binary_mul' hmub hmub)
        (ComputableInPolyTime.binary_pow' hdegb (ComputableInPolyTime.const 3))))

theorem computableInPolyTime_rawVge3Ball2Missing (q : ℕ) :
    ComputableInPolyTime (fun p : RawInstance × ℕ => rawVge3Ball2Missing q p.1 p.2)
      (encPair encRaw encUnary) encUnary := by
  unfold rawVge3Ball2Missing
  let e2 := encPair encRaw encUnary
  let e3 := encPair e2 encUnary
  refine ComputableInPolyTime.countPWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp
        (ComputableInPolyTime.fst encRaw encUnary))) ?_
  have hr3 := (ComputableInPolyTime.fst encRaw encUnary).comp (ComputableInPolyTime.fst e2 encUnary)
  have hv3 := (ComputableInPolyTime.snd encRaw encUnary).comp (ComputableInPolyTime.fst e2 encUnary)
  have hu3 := ComputableInPolyTime.snd e2 encUnary
  have hany : ComputableInPolyTime
      (fun x : (RawInstance × ℕ) × ℕ =>
        (List.range x.1.1.1).any fun w =>
          decide (3 ≤ rawListSize q x.1.1 w) && rawAdj x.1.1 x.1.2 w && rawAdj x.1.1 w x.2)
      e3 encBool := by
    refine ComputableInPolyTime.anyWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hr3)) ?_
    have hr4 := hr3.comp (ComputableInPolyTime.fst e3 encUnary)
    have hv4 := hv3.comp (ComputableInPolyTime.fst e3 encUnary)
    have hu4 := hu3.comp (ComputableInPolyTime.fst e3 encUnary)
    have hw4 := ComputableInPolyTime.snd e3 encUnary
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
          (computableInPolyTime_rawListSize' q hr4 hw4)).prod
          (computableInPolyTime_rawAdj' hr4 hv4 hw4))).prod
        (computableInPolyTime_rawAdj' hr4 hw4 hu4))
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
      (computableInPolyTime_rawListSize' q hr3 hu3)).prod
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_or.comp
          ((ComputableInPolyTime.bool_or.comp
            ((ComputableInPolyTime.unary_beq hu3 hv3).prod
              (computableInPolyTime_rawAdj' hr3 hv3 hu3))).prod hany))))

theorem computableInPolyTime_rawB2Vertex (q : ℕ) :
    ComputableInPolyTime (fun p : RawInstance × ℕ => rawB2Vertex q p.1 p.2)
      (encPair encRaw encUnary) (encOption encUnary) := by
  unfold rawB2Vertex
  let e2 := encPair encRaw encUnary
  refine computableInPolyTime_findRangeRawNat ?_
  have hr := (ComputableInPolyTime.fst encRaw encUnary).comp (ComputableInPolyTime.fst e2 encUnary)
  have hmu := (ComputableInPolyTime.snd encRaw encUnary).comp (ComputableInPolyTime.fst e2 encUnary)
  have hv := ComputableInPolyTime.snd e2 encUnary
  have hmub := ComputableInPolyTime.unary_to_binary.comp hmu
  have hmissb := ComputableInPolyTime.unary_to_binary.comp
    ((computableInPolyTime_rawVge3Ball2Missing q).comp (hr.prod hv))
  have hscaled : ComputableInPolyTime
      (fun x : (RawInstance × ℕ) × ℕ => 4 * q * q * rawVge3Ball2Missing q x.1.1 x.2)
      (encPair e2 encUnary) encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (4 * q * q)) hmissb
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
      (computableInPolyTime_rawListSize' q hr hv)).prod
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.binary_mul' hmub hmub)
        (ComputableInPolyTime.binary_pow' hscaled (ComputableInPolyTime.const 3))))

theorem computableInPolyTime_rawCommon3Count (q : ℕ) :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => rawCommon3Count q p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) encUnary := by
  unfold rawCommon3Count
  let e3 := encPair (encPair encRaw encUnary) encUnary
  let e4 := encPair e3 encUnary
  have hr3 := (ComputableInPolyTime.fst encRaw encUnary).comp
    (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  refine ComputableInPolyTime.countPWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hr3)) ?_
  have hr4 := hr3.comp (ComputableInPolyTime.fst e3 encUnary)
  have hu4 := ((ComputableInPolyTime.snd encRaw encUnary).comp
    (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)).comp
    (ComputableInPolyTime.fst e3 encUnary)
  have hv4 := (ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary).comp
    (ComputableInPolyTime.fst e3 encUnary)
  have hw4 := ComputableInPolyTime.snd e3 encUnary
  have hany : ComputableInPolyTime
      (fun x : ((RawInstance × ℕ) × ℕ) × ℕ =>
        (List.range x.1.1.1.1).any fun z =>
          decide (3 ≤ rawListSize q x.1.1.1 z) &&
            rawAdj x.1.1.1 x.1.1.2 z && rawAdj x.1.1.1 x.1.2 z && rawAdj x.1.1.1 x.2 z)
      e4 encBool := by
    refine ComputableInPolyTime.anyWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hr4)) ?_
    have hr5 := hr4.comp (ComputableInPolyTime.fst e4 encUnary)
    have hu5 := hu4.comp (ComputableInPolyTime.fst e4 encUnary)
    have hv5 := hv4.comp (ComputableInPolyTime.fst e4 encUnary)
    have hw5 := hw4.comp (ComputableInPolyTime.fst e4 encUnary)
    have hz5 := ComputableInPolyTime.snd e4 encUnary
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
            (computableInPolyTime_rawListSize' q hr5 hz5)).prod
            (computableInPolyTime_rawAdj' hr5 hu5 hz5))).prod
          (computableInPolyTime_rawAdj' hr5 hv5 hz5))).prod
        (computableInPolyTime_rawAdj' hr5 hw5 hz5))
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
      (computableInPolyTime_rawListSize' q hr4 hw4)).prod hany)

theorem computableInPolyTime_rawB3Second (q : ℕ) :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => rawB3Second q p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) (encOption encUnary) := by
  unfold rawB3Second
  let e3 := encPair (encPair encRaw encUnary) encUnary
  have hr3 := (ComputableInPolyTime.fst encRaw encUnary).comp
    (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  refine ComputableInPolyTime.findWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hr3)) ?_
  have hr4 := hr3.comp (ComputableInPolyTime.fst e3 encUnary)
  have hmu4 := ((ComputableInPolyTime.snd encRaw encUnary).comp
    (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)).comp
    (ComputableInPolyTime.fst e3 encUnary)
  have hu4 := (ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary).comp
    (ComputableInPolyTime.fst e3 encUnary)
  have hv4 := ComputableInPolyTime.snd e3 encUnary
  have hmub := ComputableInPolyTime.unary_to_binary.comp hmu4
  have hcb := ComputableInPolyTime.unary_to_binary.comp
    ((computableInPolyTime_rawCommon3Count q).comp ((hr4.prod hu4).prod hv4))
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
        (computableInPolyTime_rawListSize' q hr4 hv4)).prod
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hu4 hv4)))).prod
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.binary_mul' hmub hmub)
        (ComputableInPolyTime.binary_pow' hcb (ComputableInPolyTime.const 3))))

theorem computableInPolyTime_rawB3First (q : ℕ) :
    ComputableInPolyTime (fun p : RawInstance × ℕ => rawB3First q p.1 p.2)
      (encPair encRaw encUnary) (encOption encUnary) := by
  unfold rawB3First
  let e2 := encPair encRaw encUnary
  refine computableInPolyTime_findRangeRawNat ?_
  have hr := (ComputableInPolyTime.fst encRaw encUnary).comp (ComputableInPolyTime.fst e2 encUnary)
  have hmu := (ComputableInPolyTime.snd encRaw encUnary).comp (ComputableInPolyTime.fst e2 encUnary)
  have hu := ComputableInPolyTime.snd e2 encUnary
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
      (computableInPolyTime_rawListSize' q hr hu)).prod
      (ComputableInPolyTime.optionIsSome
        ((computableInPolyTime_rawB3Second q).comp ((hr.prod hmu).prod hu))))

theorem computableInPolyTime_rawVge3List (q : ℕ) :
    ComputableInPolyTime (rawVge3List q) encRaw (encList encUnary) := by
  unfold rawVge3List
  refine ComputableInPolyTime.filterWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp
      (ComputableInPolyTime.fst encUnary (encPair encBits encBits))) ?_
  exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
    (computableInPolyTime_rawListSize' q (ComputableInPolyTime.fst encRaw encUnary)
      (ComputableInPolyTime.snd encRaw encUnary))

theorem computableInPolyTime_rawB4DecodeS (q : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rawB4DecodeS q p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encNat) (encList encUnary) := by
  unfold rawB4DecodeS
  let e3 := encPair (encPair encUnary encUnary) encNat
  have hk3 := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encNat)
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encUnary)
    (ComputableInPolyTime.range.comp hk3) ?_
  have hmu := ((ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encNat)).comp
    (ComputableInPolyTime.fst e3 encUnary)
  have hidx := (ComputableInPolyTime.snd (encPair encUnary encUnary) encNat).comp
    (ComputableInPolyTime.fst e3 encUnary)
  have hj := ComputableInPolyTime.snd e3 encUnary
  have hB : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ => q * x.1.1.1 + 2) (encPair e3 encUnary) encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const q)
        (ComputableInPolyTime.unary_to_binary.comp hmu))
      (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.unary_add' hmu (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_div' hidx
        (ComputableInPolyTime.binary_pow' hB
          (ComputableInPolyTime.unary_add' hj (ComputableInPolyTime.const 1))))
      hB)

theorem computableInPolyTime_rawB4DecodeStilde (q : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rawB4DecodeStilde q p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encNat) (encList encUnary) := by
  unfold rawB4DecodeStilde
  let e3 := encPair (encPair encUnary encUnary) encNat
  have hk3 := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encNat)
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encUnary)
    (ComputableInPolyTime.range.comp hk3) ?_
  have hmu := ((ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encNat)).comp
    (ComputableInPolyTime.fst e3 encUnary)
  have hk := hk3.comp (ComputableInPolyTime.fst e3 encUnary)
  have hidx := (ComputableInPolyTime.snd (encPair encUnary encUnary) encNat).comp
    (ComputableInPolyTime.fst e3 encUnary)
  have hj := ComputableInPolyTime.snd e3 encUnary
  have hB : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × ℕ) × ℕ => q * x.1.1.1 + 2) (encPair e3 encUnary) encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const q)
        (ComputableInPolyTime.unary_to_binary.comp hmu))
      (ComputableInPolyTime.const 2)
  have hexp := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1)) hj
  exact ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const q) hmu)
      (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_div' hidx (ComputableInPolyTime.binary_pow' hB hexp))
      hB)

theorem computableInPolyTime_rawB4FixedColor (q : ℕ) :
    ComputableInPolyTime
      (fun p : (((ℕ × List ℕ) × List ℕ) × List ℕ) × ℕ =>
        rawB4FixedColor q p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary (encList encUnary))
        (encList encUnary)) (encList encUnary)) encUnary)
      encUnary := by
  unfold rawB4FixedColor
  let e1 := encPair encUnary (encList encUnary)
  let e2 := encPair e1 (encList encUnary)
  let e3 := encPair e2 (encList encUnary)
  let e4 := encPair e3 encUnary
  have hp3 := ComputableInPolyTime.fst e3 encUnary
  have hp2 := (ComputableInPolyTime.fst e2 (encList encUnary)).comp hp3
  have hp1 := (ComputableInPolyTime.fst e1 (encList encUnary)).comp hp2
  have ha := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp hp1
  have hvge3 := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hp1
  have hsL := (ComputableInPolyTime.snd e1 (encList encUnary)).comp hp2
  have hstL := (ComputableInPolyTime.snd e2 (encList encUnary)).comp hp3
  have hu := ComputableInPolyTime.snd e3 encUnary
  have hpos := ComputableInPolyTime.idxOfWithInput hvge3 hu
  have hlen := (ComputableInPolyTime.length_list encUnary).comp hvge3
  have hmemS : ComputableInPolyTime
      (fun p : (((ℕ × List ℕ) × List ℕ) × List ℕ) × ℕ =>
        p.1.1.2.any fun d => d == p.1.1.1.2.idxOf p.2) e4 encBool := by
    refine ComputableInPolyTime.anyWithInput (encA := encUnary) hsL ?_
    exact ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd e4 encUnary)
      (hpos.comp (ComputableInPolyTime.fst e4 encUnary))
  have hfindSt : ComputableInPolyTime
      (fun p : (((ℕ × List ℕ) × List ℕ) × List ℕ) × ℕ =>
        p.1.2.find? fun e =>
          decide (e < q * p.1.1.1.2.length) &&
            (e / q == p.1.1.1.2.idxOf p.2) && (e % q != p.1.1.1.1))
      e4 (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput (encA := encUnary) hstL ?_
    have hp := ComputableInPolyTime.fst e4 encUnary
    have he := ComputableInPolyTime.snd e4 encUnary
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.unary_lt' he
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const q) (hlen.comp hp))).prod
          (ComputableInPolyTime.unary_beq
            (ComputableInPolyTime.unary_div' he (ComputableInPolyTime.const q))
            (hpos.comp hp)))).prod
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.unary_beq
            (ComputableInPolyTime.unary_mod' he (ComputableInPolyTime.const q))
            (ha.comp hp))))
  have helim : ComputableInPolyTime
      (fun p : (((ℕ × List ℕ) × List ℕ) × List ℕ) × ℕ =>
        (p.1.2.find? fun e =>
          decide (e < q * p.1.1.1.2.length) &&
            (e / q == p.1.1.1.2.idxOf p.2) && (e % q != p.1.1.1.1)).elim q (fun e => e % q))
      e4 encUnary :=
    ComputableInPolyTime.optionElimWithInput hfindSt (ComputableInPolyTime.const q)
      (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.snd e4 encUnary)
        (ComputableInPolyTime.const q))
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_lt' hpos hlen)
    (ComputableInPolyTime.ite' hmemS ha helim)
    (ComputableInPolyTime.const q)

theorem computableInPolyTime_rawFixB4Lists (q : ℕ) :
    ComputableInPolyTime
      (fun p : ((((ℕ × RawInstance) × List ℕ) × List ℕ) × List ℕ) =>
        rawFixB4Lists q p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encRaw)
        (encList encUnary)) (encList encUnary)) (encList encUnary))
      encRaw := by
  unfold rawFixB4Lists
  let e1 := encPair encUnary encRaw
  let e2 := encPair e1 (encList encUnary)
  let e3 := encPair e2 (encList encUnary)
  let e4 := encPair e3 (encList encUnary)
  let e5 := encPair e4 encUnary
  have hp3 := ComputableInPolyTime.fst e3 (encList encUnary)
  have hp2 := (ComputableInPolyTime.fst e2 (encList encUnary)).comp hp3
  have hp1 := (ComputableInPolyTime.fst e1 (encList encUnary)).comp hp2
  have ha4 := (ComputableInPolyTime.fst encUnary encRaw).comp hp1
  have hr4 := (ComputableInPolyTime.snd encUnary encRaw).comp hp1
  have hvge4 := (ComputableInPolyTime.snd e1 (encList encUnary)).comp hp2
  have hsL4 := (ComputableInPolyTime.snd e2 (encList encUnary)).comp hp3
  have hstL4 := ComputableInPolyTime.snd e3 (encList encUnary)
  have hbits : ComputableInPolyTime
      (fun p : ((((ℕ × RawInstance) × List ℕ) × List ℕ) × List ℕ) =>
        (List.range p.1.1.1.2.1).flatMap fun u =>
          (List.range q).map fun c =>
            let fc := rawB4FixedColor q p.1.1.1.1 p.1.1.2 p.1.2 p.2 u
            if decide (fc < q) then rawHasColor q p.1.1.1.2 u c && (c == fc)
            else rawHasColor q p.1.1.1.2 u c) e4 encBits := by
    refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hr4)) ?_
    refine ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.const (List.range q)) ?_
    have hq4 := (ComputableInPolyTime.fst e4 encUnary).comp (ComputableInPolyTime.fst e5 encUnary)
    have ha6 := ha4.comp hq4
    have hr6 := hr4.comp hq4
    have hvge6 := hvge4.comp hq4
    have hsL6 := hsL4.comp hq4
    have hstL6 := hstL4.comp hq4
    have hu6 := (ComputableInPolyTime.snd e4 encUnary).comp (ComputableInPolyTime.fst e5 encUnary)
    have hc6 := ComputableInPolyTime.snd e5 encUnary
    have hfc := (computableInPolyTime_rawB4FixedColor q).comp
      ((((ha6.prod hvge6).prod hsL6).prod hstL6).prod hu6)
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_lt' hfc (ComputableInPolyTime.const q))
      (ComputableInPolyTime.bool_and.comp
        ((computableInPolyTime_rawHasColor' q hr6 hu6 hc6).prod
          (ComputableInPolyTime.unary_beq hc6 hfc)))
      (computableInPolyTime_rawHasColor' q hr6 hu6 hc6)
  exact ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hr4).prod
    (((ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd encUnary (encPair encBits encBits)).comp hr4)).prod hbits)

theorem rawFixB4Lists_valid {q : ℕ} (a : ℕ) (r : RawInstance) (hr : RawValid q r)
    (vge3 sList stList : List ℕ) :
    RawValid q (rawFixB4Lists q a r vge3 sList stList) :=
  ⟨hr.adj_len, flatMap_range_map_range_length _ _ _, hr.adj_symm, hr.adj_irrefl⟩

theorem rawFixB4Lists_getD {q : ℕ} (a : ℕ) (r : RawInstance)
    (vge3 sList stList : List ℕ) {u c : ℕ} (hu : u < r.1) (hc : c < q) :
    rawHasColor q (rawFixB4Lists q a r vge3 sList stList) u c =
      (let fc := rawB4FixedColor q a vge3 sList stList u
       if decide (fc < q) then rawHasColor q r u c && (c == fc) else rawHasColor q r u c) :=
  flatMap_range_map_range_getD r.1 q _ hu hc

end Diam2Branching

end Papers.arxiv_2104_13860
