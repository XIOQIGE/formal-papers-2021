module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Devillers, Ronny Tredup, "Some
   Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues",
   arXiv:2112.03605, https://arxiv.org/abs/2112.03605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.XP
public import Papers.arxiv_2112_03605.EventRemoval
public import Papers.arxiv_2112_03605.HittingSetW2
public import Papers.arxiv_2112_03605.StateRemoval
import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Boolean.Unbounded
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
import CslibFrontier.Computability.Circuit.MapOp
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Section 6: Parameterized Complexity of Petri Net Synthesis up to Component Removal

Formalization of Section 6 of Devillers & Tredup (arXiv:2112.03605):

* **Lemma `lem:para_reduction` (`para_reduction_fpt`)**: `FPT` is closed under parameterized
  (FPT) reductions.
* **Theorem `the:para` (`removalProblem_wp_and_w2Hard`)**: For every modification kind
  `mod ∈ {edge, event, state}` and every implementation kind
  `impl ∈ {embedding, langSim, realization}`, `RemovalProblem mod impl` parameterized by `κ`
  belongs to `W[P]` and is `W[2]`-hard.

## Main results

* `para_reduction_fpt`: **Lemma `lem:para_reduction`**.
* `RemovalProblem_mem_WP`: membership of all 9 parameterized removal problems in `W[P]`.
* `RemovalProblem_w2Hard`: `W[2]`-hardness of all 9 parameterized removal problems.
* `removalProblem_wp_and_w2Hard`: **Theorem `the:para`**.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Finset
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Lemma `lem:para_reduction` -/

/-- **Lemma `lem:para_reduction`**: If `L₁` reduces to `L₂` by an FPT reduction and `L₂ ∈ FPT`,
then `L₁ ∈ FPT`. -/
theorem para_reduction_fpt {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {L₁ : Set α} {L₂ : Set β}
    (hred : FPTReducible encA encB κA κB L₁ L₂) (hL₂ : L₂ ∈ FPT encB κB) :
    L₁ ∈ FPT encA κA :=
  hred.mem_FPT hL₂

/-! ### Translating De Morgan circuits to unbounded fan-in circuits in polynomial time -/

private theorem line_code_mapOp {σ τ : Signature} (φ : σ.Hom τ) {n k : ℕ}
    (line : Line σ n k) :
    (line.mapOp φ).code = (φ line.op, line.code.2) := by
  refine Prod.ext rfl ?_
  simp only [Line.code, Line.mapOp]
  refine List.ext_getElem (by simp only [List.length_ofFn]; exact φ.arity_eq line.op)
    fun i h₁ h₂ => ?_
  simp

private theorem program_code_mapOp {σ τ : Signature} (φ : σ.Hom τ) {n k : ℕ}
    (p : Program σ n k) :
    (p.mapOp φ).code = p.code.map fun g => (φ g.1, g.2) := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    rw [Program.mapOp_gate, Program.code, Program.code, List.map_append, List.map_singleton,
      ih, line_code_mapOp]
    rfl

private theorem circuit_code_mapOp {σ τ : Signature} (φ : σ.Hom τ) {n m : ℕ}
    (c : Circuit σ n m) :
    (c.mapOp φ).code = (c.code.1.map (fun g => (φ g.1, g.2)), c.code.2) :=
  Prod.ext (program_code_mapOp φ c.program) rfl

private theorem computableInPolyTime_deMorganOp :
    ComputableInPolyTime Unbounded.deMorganOp Boolean.encOp Unbounded.encOp := by
  have hnat : ComputableInPolyTime Boolean.Op.toNat Boolean.encOp encUnary :=
    of_eq fun _ => rfl
  have htbl : ComputableInPolyTime (fun op : Boolean.Op => [2, 1, 0, 5, 6].getD op.toNat 0)
      Boolean.encOp encUnary :=
    listGetDWithInput (const [2, 1, 0, 5, 6]) hnat 0
  exact htbl.of_enc_eq fun op => by
    rcases op with (_ | _) | _ | _ | _ <;> rfl

private theorem computableInPolyTime_mapDeMorganCode :
    ComputableInPolyTime
      (fun code : List (Boolean.Op × List ℕ) × List ℕ =>
        (code.1.map fun g => (Unbounded.deMorganOp g.1, g.2), code.2))
      Boolean.encCode (Circuit.encCode Unbounded.encOp) := by
  have hgates : ComputableInPolyTime
      (fun code : List (Boolean.Op × List ℕ) × List ℕ =>
        code.1.map fun g => (Unbounded.deMorganOp g.1, g.2))
      Boolean.encCode (encList (Circuit.encGate Unbounded.encOp)) := by
    refine mapWithInput (fst (encList Boolean.encGate) (encList encNat)) ?_
    have hg := snd Boolean.encCode Boolean.encGate
    exact (computableInPolyTime_deMorganOp.comp
      ((fst Boolean.encOp (encList encNat)).comp hg)).prod
      ((snd Boolean.encOp (encList encNat)).comp hg)
  exact hgates.prod (snd (encList Boolean.encGate) (encList encNat))

/-! ### `W[P]` membership for all 9 removal problems -/

private def candCount : ModKind → FinLTS → ℕ
  | .edge, A => A.edges.length
  | .event, A => A.numEvents
  | .state, A => A.numStates

private def cappedBound (mod : ModKind) (p : FinLTS × ℕ) : ℕ :=
  min p.2 (candCount mod p.1)

private def wpInWidth (mod : ModKind) (p : FinLTS × ℕ) : ℕ :=
  candCount mod p.1 + cappedBound mod p

private def checkRemovalFromBits (mod : ModKind) (impl : ImplKind)
    (A : FinLTS) (bits : List Bool) : Bool :=
  match mod with
  | .edge =>
    let R := ((List.range A.edges.length).filter fun i => bits.getD i false).map fun i =>
      A.edges.getD i (0, 0, 0)
    checkEdgeRemovalBool impl A R
  | .event =>
    let R := (List.range A.numEvents).filter fun i => bits.getD i false
    checkEventRemovalBool impl A R
  | .state =>
    let R := (List.range A.numStates).filter fun i => bits.getD i false
    checkStateRemovalBool impl A R

private theorem computableInPolyTime_candCount (mod : ModKind) :
    ComputableInPolyTime (fun p : FinLTS × ℕ => candCount mod p.1)
      encRemovalInstance encUnary := by
  have hA := fst encFinLTS encNat
  cases mod with
  | edge => exact (length (enc := encFinEdge)).comp (encFinLTS_edges_polyTime hA)
  | event => exact encFinLTS_numEvents_polyTime hA
  | state => exact encFinLTS_numStates_polyTime hA

private theorem computableInPolyTime_cappedBound (mod : ModKind) :
    ComputableInPolyTime (cappedBound mod) encRemovalInstance encUnary := by
  have hN := computableInPolyTime_candCount mod
  have hκ := snd encFinLTS encNat
  have hfilt : ComputableInPolyTime
      (fun p : FinLTS × ℕ =>
        ((List.range (candCount mod p.1)).filter fun i => decide (i < p.2)).length)
      encRemovalInstance encUnary := by
    refine (length (enc := encUnary)).comp (filterWithInput (range.comp hN) ?_)
    have hi := unary_to_binary.comp (snd encRemovalInstance encUnary)
    have hκ' := hκ.comp (fst encRemovalInstance encUnary)
    exact (binary_lt' hi hκ').of_enc_eq fun _ => rfl
  exact hfilt.of_enc_eq fun p => by
    congr 1
    have hcard : (((List.range (candCount mod p.1)).filter fun i => decide (i < p.2)).length) =
        ((Finset.range (candCount mod p.1)).filter fun i => i < p.2).card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1
      ext x
      simp [List.mem_toFinset]
    rw [hcard]
    have hset : (Finset.range (candCount mod p.1)).filter (fun i => i < p.2) =
        Finset.range (min p.2 (candCount mod p.1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
      tauto
    rw [hset, Finset.card_range]
    rfl

private theorem computableInPolyTime_checkRemovalFromBits (mod : ModKind) (impl : ImplKind) :
    ComputableInPolyTime
      (fun q : (FinLTS × ℕ) × List Bool => [checkRemovalFromBits mod impl q.1.1 q.2])
      (encPair encRemovalInstance encBits) encBits := by
  set E0 := encPair encRemovalInstance encBits
  have hA := (fst encFinLTS encNat).comp (fst encRemovalInstance encBits)
  have hbits := snd encRemovalInstance encBits
  have hbool : ComputableInPolyTime
      (fun q : (FinLTS × ℕ) × List Bool => checkRemovalFromBits mod impl q.1.1 q.2) E0 encBool := by
    cases mod with
    | edge =>
      have hedges := encFinLTS_edges_polyTime hA
      have hlen := (length (enc := encFinEdge)).comp hedges
      have hidx : ComputableInPolyTime
          (fun q : (FinLTS × ℕ) × List Bool =>
            (List.range q.1.1.edges.length).filter fun i => q.2.getD i false)
          E0 (encList encUnary) :=
        filterWithInput (range.comp hlen)
          (bitsGetDWithInput (hbits.comp (fst E0 encUnary)) (snd E0 encUnary) false)
      have hR : ComputableInPolyTime
          (fun q : (FinLTS × ℕ) × List Bool =>
            ((List.range q.1.1.edges.length).filter fun i => q.2.getD i false).map fun i =>
              q.1.1.edges.getD i (0, 0, 0))
          E0 (encList encFinEdge) :=
        mapWithInput hidx (listGetDWithInput (hedges.comp (fst E0 encUnary)) (snd E0 encUnary)
          (0, 0, 0))
      exact (computableInPolyTime_checkEdgeRemovalBool impl).comp (hA.prod hR)
    | event =>
      have hne := encFinLTS_numEvents_polyTime hA
      have hR : ComputableInPolyTime
          (fun q : (FinLTS × ℕ) × List Bool =>
            (List.range q.1.1.numEvents).filter fun i => q.2.getD i false)
          E0 (encList encUnary) :=
        filterWithInput (range.comp hne)
          (bitsGetDWithInput (hbits.comp (fst E0 encUnary)) (snd E0 encUnary) false)
      exact (computableInPolyTime_checkEventRemovalBool impl).comp (hA.prod hR)
    | state =>
      have hns := encFinLTS_numStates_polyTime hA
      have hR : ComputableInPolyTime
          (fun q : (FinLTS × ℕ) × List Bool =>
            (List.range q.1.1.numStates).filter fun i => q.2.getD i false)
          E0 (encList encUnary) :=
        filterWithInput (range.comp hns)
          (bitsGetDWithInput (hbits.comp (fst E0 encUnary)) (snd E0 encUnary) false)
      exact (computableInPolyTime_checkStateRemovalBool impl).comp (hA.prod hR)
  exact (of_finite (fun b : Bool => [b]) (encIn := encBool) (encOut := encBits)).comp hbool

private theorem filter_range_ofFn_length_le {N k : ℕ} (x : BitString (N + k)) :
    ((List.range N).filter fun i => (List.ofFn x).getD i false).length ≤ BitString.weight x := by
  have hnd : ((List.range N).filter fun i => (List.ofFn x).getD i false).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  let f : Fin N → Fin (N + k) := fun i => ⟨i.1, by omega⟩
  have hfinj : Function.Injective f := fun a b h =>
    Fin.ext (congrArg (Fin.val : Fin (N + k) → ℕ) h)
  have hcard : (((List.range N).filter fun i => (List.ofFn x).getD i false).toFinset).card =
      ((Finset.univ.filter fun i : Fin N => x (f i) = true).image f).card := by
    rw [Finset.card_image_of_injective _ hfinj]
    refine Finset.card_bij (fun a ha => ⟨a, List.mem_range.mp (List.mem_filter.mp
        (List.mem_toFinset.mp ha)).1⟩) ?_ ?_ ?_
    · intro a ha
      have h1 := List.mem_filter.mp (List.mem_toFinset.mp ha)
      have haN : a < N := List.mem_range.mp h1.1
      have hlt : a < (List.ofFn x).length := by simp; omega
      have hget : (List.ofFn x).getD a false = x ⟨a, by omega⟩ := by
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact hget ▸ h1.2
    · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hi
      refine ⟨i.1, ?_, Fin.ext rfl⟩
      have hlt : i.1 < (List.ofFn x).length := by simp; omega
      have hget : (List.ofFn x).getD i.1 false = x ⟨i.1, by omega⟩ := by
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn]
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
      exact ⟨i.2, hget.symm ▸ hi⟩
  rw [hcard, BitString.weight]
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩

private theorem weight_padded_bitString {N k : ℕ} (p : Fin N → Bool)
    (hw : (Finset.univ.filter fun i : Fin N => p i = true).card ≤ k) :
    let w := (Finset.univ.filter fun i : Fin N => p i = true).card
    let x : BitString (N + k) := fun j =>
      if hj : j.1 < N then p ⟨j.1, hj⟩ else decide (j.1 - N < k - w)
    BitString.weight x = k := by
  intro w x
  rw [BitString.weight]
  let f₁ : Fin N → Fin (N + k) := fun i => ⟨i.1, by omega⟩
  let f₂ : {m // m ∈ Finset.range (k - w)} → Fin (N + k) := fun m =>
    ⟨N + m.1, by have := Finset.mem_range.mp m.2; omega⟩
  have hf₁ : Function.Injective f₁ := fun a b h =>
    Fin.ext (congrArg (Fin.val : Fin (N + k) → ℕ) h)
  have hf₂ : Function.Injective f₂ := fun a b h => Subtype.ext (by
    have := congrArg Fin.val h; dsimp only [f₂] at this; omega)
  have hsplit : Finset.univ.filter (fun j : Fin (N + k) => x j = true) =
      (Finset.univ.filter fun i : Fin N => p i = true).image f₁ ∪
      (Finset.range (k - w)).attach.image f₂ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Finset.mem_attach, x, f₁, f₂]
    by_cases hj : j.1 < N
    · simp only [hj, ↓reduceDIte]
      constructor
      · intro hp
        left; exact ⟨⟨j.1, hj⟩, hp, Fin.ext rfl⟩
      · rintro (⟨i, hi, heq⟩ | ⟨m, heq⟩)
        · have hji : i = ⟨j.1, hj⟩ := Fin.ext (congrArg (Fin.val : Fin (N + k) → ℕ) heq)
          rwa [← hji]
        · have := congrArg (Fin.val : Fin (N + k) → ℕ) heq; dsimp only at this; omega
    · simp only [hj, ↓reduceDIte, decide_eq_true_eq]
      constructor
      · intro hlt
        right
        exact ⟨⟨j.1 - N, Finset.mem_range.mpr hlt⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro (⟨i, _, heq⟩ | ⟨m, heq⟩)
        · have := congrArg (Fin.val : Fin (N + k) → ℕ) heq; dsimp only at this; omega
        · have hm := Finset.mem_range.mp m.2
          have := congrArg (Fin.val : Fin (N + k) → ℕ) heq; dsimp only at this; omega
  rw [hsplit, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ hf₁, Finset.card_image_of_injective _ hf₂,
      Finset.card_attach, Finset.card_range]
    dsimp only [w]; omega
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj1
    obtain ⟨m, _, heq⟩ := Finset.mem_image.mp hj2
    have := congrArg (Fin.val : Fin (N + k) → ℕ) heq; dsimp only [f₁, f₂] at this; omega

/-- All 9 parameterized removal problems belong to `W[P]` (first half of **Theorem `the:para`**).
-/
theorem RemovalProblem_mem_WP (mod : ModKind) (impl : ImplKind) :
    RemovalProblem mod impl ∈ WP encRemovalInstance Prod.snd := by
  have hn : ComputableInPolyTime (wpInWidth mod) encRemovalInstance encUnary :=
    unary_add.comp
      ((computableInPolyTime_candCount mod).prod (computableInPolyTime_cappedBound mod))
  have hm : ComputableInPolyTime (fun _ : FinLTS × ℕ => (1 : ℕ)) encRemovalInstance encUnary :=
    const 1
  obtain ⟨circuits, hcode, hsem⟩ := CircuitValue.exists_uniformCircuitFamily
    hn hm (computableInPolyTime_checkRemovalFromBits mod impl)
  let reduce : FinLTS × ℕ → WeightedCircuitSATInstance := fun p =>
    ⟨⟨wpInWidth mod p, (circuits p).mapOp Unbounded.deMorganToUnbounded⟩, cappedBound mod p⟩
  have hred_poly : ComputableInPolyTime reduce encRemovalInstance encWeightedCircuitSAT := by
    have hcirc : ComputableInPolyTime (fun p => (reduce p).circuit)
        encRemovalInstance (Unbounded.encCircuit 1) := by
      have hpair := hn.prod (computableInPolyTime_mapDeMorganCode.comp hcode)
      exact hpair.of_enc_eq fun p => by
        simp only [reduce, Unbounded.encCircuit, Circuit.encCircuit_apply, Function.comp_apply,
          circuit_code_mapOp]
        rfl
    have hwt : ComputableInPolyTime (fun p => (reduce p).weight) encRemovalInstance encNat :=
      unary_to_binary.comp (computableInPolyTime_cappedBound mod)
    exact encWeightedCircuitSAT_mk_polyTime hcirc hwt
  rw [mem_WP]
  refine FPTReducible.of_computableInPolyTime hred_poly (h := id)
    (fun p => Nat.min_le_left p.2 (candCount mod p.1)) fun ⟨A, κ⟩ => ?_
  have heval : ∀ x : BitString (wpInWidth mod (A, κ)),
      ((circuits (A, κ)).mapOp Unbounded.deMorganToUnbounded).eval Unbounded.interpretation x 0 =
        checkRemovalFromBits mod impl A (List.ofFn x) := fun x => by
    have h1 := congrFun (Circuit.eval_mapOp (I := Boolean.interpretation)
      (J := Unbounded.interpretation) (φ := Unbounded.deMorganToUnbounded) (circuits (A, κ)) x) 0
    rw [h1, hsem (A, κ) x 0]
    rfl
  change (A, κ) ∈ RemovalProblem mod impl ↔ reduce (A, κ) ∈ WeightedCircuitSAT
  simp only [reduce, mem_WeightedCircuitSAT, Circuit.SatisfiableWithWeight, heval]
  constructor
  · -- `(A, κ) ∈ RemovalProblem mod impl → ∃ x` of exact weight `min κ N` accepted by circuit.
    intro hmem
    cases mod with
    | edge =>
      obtain ⟨hA, hAr, B, hBmod, hcard, hsep⟩ := hmem
      dsimp only at hA hAr hcard
      classical
      let k' := cappedBound .edge (A, κ)
      let p : Fin A.edges.length → Bool := fun i =>
        let t := A.edges[i.1]'i.2
        if hs : t.1 < A.numStates then
          if he : t.2.1 < A.numEvents then
            if hs' : t.2.2 < A.numStates then
              decide ((⟨t.1, hs⟩, ⟨t.2.1, he⟩, ⟨t.2.2, hs'⟩) ∈ B.removedEdges)
            else false
          else false
        else false
      have hw_eq : (Finset.univ.filter fun i : Fin A.edges.length => p i = true).card =
          B.removedEdges.ncard := by
        rw [← Set.ncard_coe_finset]
        let f : Fin A.edges.length → Fin A.numStates × Fin A.numEvents × Fin A.numStates := fun i =>
          let t := A.edges[i.1]'i.2
          let hbd := hA.2.1 t (List.getElem_mem i.2)
          (⟨t.1, hbd.1⟩, ⟨t.2.1, hbd.2.1⟩, ⟨t.2.2, hbd.2.2⟩)
        have hfinj :
            Set.InjOn f ↑(Finset.univ.filter fun i : Fin A.edges.length => p i = true) := by
          intro i₁ _ i₂ _ heq
          have ht : A.edges[i₁.1]'i₁.2 = A.edges[i₂.1]'i₂.2 := by
            simp only [f, Prod.mk.injEq, Fin.mk.injEq] at heq
            exact Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2)
          exact Fin.ext ((List.Nodup.getElem_inj_iff hA.2.2.2).mp ht)
        have hfimg : f '' ↑(Finset.univ.filter fun i : Fin A.edges.length => p i = true) =
            B.removedEdges := by
          ext e
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            have hbd := hA.2.1 (A.edges[i.1]'i.2) (List.getElem_mem i.2)
            simpa only [p, hbd.1, hbd.2.1, hbd.2.2, ↓reduceDIte, decide_eq_true_eq] using hi
          · intro he
            have hmem : (e.1.1, e.2.1.1, e.2.2.1) ∈ A.edges :=
              (FinLTS.toDetLTS_hasEdge_iff hA e.1 e.2.2 e.2.1).mp he.1
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
            have hbd := hA.2.1 (A.edges[idx]'hidx) (List.getElem_mem hidx)
            have hfeq : (⟨(A.edges[idx]'hidx).1, hbd.1⟩, ⟨(A.edges[idx]'hidx).2.1, hbd.2.1⟩,
                ⟨(A.edges[idx]'hidx).2.2, hbd.2.2⟩) = e := by
              simp only [hget]
            refine ⟨⟨idx, hidx⟩, ?_, hfeq⟩
            simp only [p, hbd.1, hbd.2.1, hbd.2.2, ↓reduceDIte, decide_eq_true_eq]
            rwa [hfeq]
        rw [← hfimg, hfinj.ncard_image]
      have hw_le : (Finset.univ.filter fun i : Fin A.edges.length => p i = true).card ≤ k' :=
        le_min (hw_eq ▸ hcard) (by
          simpa [candCount] using
            Finset.card_filter_le (Finset.univ : Finset (Fin A.edges.length)) _)
      let w := (Finset.univ.filter fun i : Fin A.edges.length => p i = true).card
      let x : BitString (A.edges.length + k') := fun j =>
        if hj : j.1 < A.edges.length then p ⟨j.1, hj⟩ else decide (j.1 - A.edges.length < k' - w)
      refine ⟨x, weight_padded_bitString p hw_le, ?_⟩
      change checkRemovalFromBits .edge impl A (List.ofFn x) = true
      dsimp only [checkRemovalFromBits]
      rw [checkEdgeRemovalBool_eq_true_iff impl A _ (by
        intro t ht
        obtain ⟨idx, hidx_f, rfl⟩ := List.mem_map.mp ht
        have hidx := List.mem_range.mp (List.mem_filter.mp hidx_f).1
        rw [List.getD_eq_getElem _ _ hidx]
        exact List.getElem_mem hidx)]
      refine ⟨hA, hAr, B, hBmod, fun t => ?_, hsep⟩
      simp only [List.mem_map, List.mem_filter, List.mem_range]
      constructor
      · intro ht
        have hmem : (t.1.1, t.2.1.1, t.2.2.1) ∈ A.edges :=
          (FinLTS.toDetLTS_hasEdge_iff hA t.1 t.2.2 t.2.1).mp ht.1
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
        refine ⟨idx, ⟨hidx, ?_⟩, by rw [List.getD_eq_getElem _ _ hidx, hget]⟩
        have hlt : idx < (List.ofFn x).length := by simp only [List.length_ofFn]; omega
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn]
        have hbd := hA.2.1 (A.edges[idx]'hidx) (List.getElem_mem hidx)
        simp only [x, hidx, ↓reduceDIte, p, hbd.1, hbd.2.1, hbd.2.2, decide_eq_true_eq]
        have hfeq : (⟨(A.edges[idx]'hidx).1, hbd.1⟩, ⟨(A.edges[idx]'hidx).2.1, hbd.2.1⟩,
            ⟨(A.edges[idx]'hidx).2.2, hbd.2.2⟩) = t := by
          simp only [hget]
        rwa [hfeq]
      · rintro ⟨idx, ⟨hidx, hbit⟩, hget⟩
        have hlt : idx < (List.ofFn x).length := by simp only [List.length_ofFn]; omega
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn] at hbit
        rw [List.getD_eq_getElem _ _ hidx] at hget
        have hbd := hA.2.1 (A.edges[idx]'hidx) (List.getElem_mem hidx)
        simp only [x, hidx, ↓reduceDIte, p, hbd.1, hbd.2.1, hbd.2.2, decide_eq_true_eq] at hbit
        have hfeq : (⟨(A.edges[idx]'hidx).1, hbd.1⟩, ⟨(A.edges[idx]'hidx).2.1, hbd.2.1⟩,
            ⟨(A.edges[idx]'hidx).2.2, hbd.2.2⟩) = t := by
          simp only [hget]
        rwa [← hfeq]
    | event =>
      obtain ⟨hA, hAr, B, hBmod, hcard, hsep⟩ := hmem
      dsimp only at hA hAr hcard
      classical
      let k' := cappedBound .event (A, κ)
      let p : Fin A.numEvents → Bool := fun i => decide (i ∈ B.removedEvents)
      have hw_eq : (Finset.univ.filter fun i : Fin A.numEvents => p i = true).card =
          B.removedEvents.ncard := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext e; simp [p]
      have hw_le : (Finset.univ.filter fun i : Fin A.numEvents => p i = true).card ≤ k' :=
        le_min (hw_eq ▸ hcard) (by
          simpa [candCount] using Finset.card_filter_le (Finset.univ : Finset (Fin A.numEvents)) _)
      let w := (Finset.univ.filter fun i : Fin A.numEvents => p i = true).card
      let x : BitString (A.numEvents + k') := fun j =>
        if hj : j.1 < A.numEvents then p ⟨j.1, hj⟩ else decide (j.1 - A.numEvents < k' - w)
      refine ⟨x, weight_padded_bitString p hw_le, ?_⟩
      change checkRemovalFromBits .event impl A (List.ofFn x) = true
      dsimp only [checkRemovalFromBits]
      rw [checkEventRemovalBool_eq_true_iff impl A]
      refine ⟨hA, hAr, B, hBmod, fun e => ?_, hsep⟩
      have hlt : e.1 < (List.ofFn x).length := by simp only [List.length_ofFn]; omega
      simp only [List.mem_filter, List.mem_range, e.2, true_and, List.getD_eq_getElem _ _ hlt,
        List.getElem_ofFn, x, ↓reduceDIte, p, decide_eq_true_eq]
    | state =>
      obtain ⟨hA, hAr, B, hBmod, hcard, hsep⟩ := hmem
      dsimp only at hA hAr hcard
      classical
      let k' := cappedBound .state (A, κ)
      let p : Fin A.numStates → Bool := fun i => decide (i ∈ B.removedStates)
      have hw_eq : (Finset.univ.filter fun i : Fin A.numStates => p i = true).card =
          B.removedStates.ncard := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext s; simp [p]
      have hw_le : (Finset.univ.filter fun i : Fin A.numStates => p i = true).card ≤ k' :=
        le_min (hw_eq ▸ hcard) (by
          simpa [candCount] using Finset.card_filter_le (Finset.univ : Finset (Fin A.numStates)) _)
      let w := (Finset.univ.filter fun i : Fin A.numStates => p i = true).card
      let x : BitString (A.numStates + k') := fun j =>
        if hj : j.1 < A.numStates then p ⟨j.1, hj⟩ else decide (j.1 - A.numStates < k' - w)
      refine ⟨x, weight_padded_bitString p hw_le, ?_⟩
      change checkRemovalFromBits .state impl A (List.ofFn x) = true
      dsimp only [checkRemovalFromBits]
      rw [checkStateRemovalBool_eq_true_iff impl A]
      refine ⟨hA, hAr, B, hBmod, fun s => ?_, hsep⟩
      have hlt : s.1 < (List.ofFn x).length := by simp only [List.length_ofFn]; omega
      simp only [List.mem_filter, List.mem_range, s.2, true_and, List.getD_eq_getElem _ _ hlt,
        List.getElem_ofFn, x, ↓reduceDIte, p, decide_eq_true_eq]
  · -- `∃ x` of weight `min κ N` accepted by circuit `→ (A, κ) ∈ RemovalProblem mod impl`.
    rintro ⟨x, hwt, hchk⟩
    have hfilt_le : ((List.range (candCount mod A)).filter fun i =>
        (List.ofFn x).getD i false).length ≤ κ :=
      (filter_range_ofFn_length_le x).trans (hwt.le.trans (Nat.min_le_left κ (candCount mod A)))
    cases mod with
    | edge =>
      dsimp only [checkRemovalFromBits] at hchk
      obtain ⟨hA, hAr, B, hBe, hmem, hsep⟩ := (checkEdgeRemovalBool_eq_true_iff impl A _ (by
        intro t ht
        obtain ⟨idx, hidx_f, rfl⟩ := List.mem_map.mp ht
        have hidx := List.mem_range.mp (List.mem_filter.mp hidx_f).1
        rw [List.getD_eq_getElem _ _ hidx]
        exact List.getElem_mem hidx)).mp hchk
      let R := ((List.range A.edges.length).filter fun i => (List.ofFn x).getD i false).map
        fun i => A.edges.getD i (0, 0, 0)
      have hcard_le : B.removedEdges.ncard ≤ R.length := by
        let g : Fin A.numStates × Fin A.numEvents × Fin A.numStates → FinEdge :=
          fun t => (t.1.1, t.2.1.1, t.2.2.1)
        have hginj : Function.Injective g := fun a b h => by
          simp only [g, Prod.mk.injEq] at h
          exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))
        have hsub : g '' B.removedEdges ⊆ (R.toFinset : Set FinEdge) := by
          rintro _ ⟨t, ht, rfl⟩
          exact List.mem_toFinset.mpr ((hmem t).mp ht)
        have h1 : B.removedEdges.ncard = (g '' B.removedEdges).ncard :=
          (Set.ncard_image_of_injective B.removedEdges hginj).symm
        have h2 : (g '' B.removedEdges).ncard ≤ R.toFinset.card := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        exact (h1 ▸ h2).trans (List.toFinset_card_le R)
      exact ⟨hA, hAr, B, hBe, hcard_le.trans (by simpa [R, candCount] using hfilt_le), hsep⟩
    | event =>
      dsimp only [checkRemovalFromBits] at hchk
      obtain ⟨hA, hAr, B, hBe, hmem, hsep⟩ := (checkEventRemovalBool_eq_true_iff impl A _).mp hchk
      let R := (List.range A.numEvents).filter fun i => (List.ofFn x).getD i false
      have hcard_le : B.removedEvents.ncard ≤ R.length := by
        have hsub : Fin.val '' B.removedEvents ⊆ (R.toFinset : Set ℕ) := by
          rintro _ ⟨e, he, rfl⟩
          exact List.mem_toFinset.mpr ((hmem e).mp he)
        have h1 : B.removedEvents.ncard = (Fin.val '' B.removedEvents).ncard :=
          (Set.ncard_image_of_injective B.removedEvents Fin.val_injective).symm
        have h2 : (Fin.val '' B.removedEvents).ncard ≤ R.toFinset.card := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        exact (h1 ▸ h2).trans (List.toFinset_card_le R)
      exact ⟨hA, hAr, B, hBe, hcard_le.trans (by simpa [R, candCount] using hfilt_le), hsep⟩
    | state =>
      dsimp only [checkRemovalFromBits] at hchk
      obtain ⟨hA, hAr, B, hBs, hmem, hsep⟩ := (checkStateRemovalBool_eq_true_iff impl A _).mp hchk
      let R := (List.range A.numStates).filter fun i => (List.ofFn x).getD i false
      have hcard_le : B.removedStates.ncard ≤ R.length := by
        have hsub : Fin.val '' B.removedStates ⊆ (R.toFinset : Set ℕ) := by
          rintro _ ⟨s, hs, rfl⟩
          exact List.mem_toFinset.mpr ((hmem s).mp hs)
        have h1 : B.removedStates.ncard = (Fin.val '' B.removedStates).ncard :=
          (Set.ncard_image_of_injective B.removedStates Fin.val_injective).symm
        have h2 : (Fin.val '' B.removedStates).ncard ≤ R.toFinset.card := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        exact (h1 ▸ h2).trans (List.toFinset_card_le R)
      exact ⟨hA, hAr, B, hBs, hcard_le.trans (by simpa [R, candCount] using hfilt_le), hsep⟩

/-! ### `W[2]`-hardness and Theorem `the:para` -/

/-- All 9 parameterized removal problems are `W[2]`-hard (second half of **Theorem `the:para`**).
-/
theorem RemovalProblem_w2Hard (mod : ModKind) (impl : ImplKind) :
    WHard 2 encRemovalInstance Prod.snd (RemovalProblem mod impl) := by
  refine HittingSet_w2Hard.trans ?_
  cases mod with
  | edge =>
    cases impl with
    | embedding =>
      exact FPTReducible.of_computableInPolyTime computableInPolyTime_edgeEmbReduce (h := id)
        edgeEmbReduce_snd_le
        (fun inst => (edgeEmbReduce_mem_iff inst).symm)
    | langSim =>
      exact FPTReducible.of_computableInPolyTime computableInPolyTime_edgeRealReduce (h := id)
        edgeRealReduce_snd_le
        (fun inst => (edgeRealReduce_mem_iff inst .langSim (Or.inl rfl)).symm)
    | realization =>
      exact FPTReducible.of_computableInPolyTime computableInPolyTime_edgeRealReduce (h := id)
        edgeRealReduce_snd_le
        (fun inst => (edgeRealReduce_mem_iff inst .realization (Or.inr rfl)).symm)
  | event =>
    exact FPTReducible.of_computableInPolyTime computableInPolyTime_eventRemReduce (h := id)
      eventRemReduce_snd_le
      (fun inst => (eventRemReduce_mem_iff inst impl).symm)
  | state =>
    cases impl with
    | embedding =>
      exact FPTReducible.of_computableInPolyTime computableInPolyTime_edgeEmbReduce (h := id)
        edgeEmbReduce_snd_le
        (fun inst => (stateEmbReduce_mem_iff inst).symm)
    | langSim =>
      exact FPTReducible.of_computableInPolyTime computableInPolyTime_edgeRealReduce (h := id)
        edgeRealReduce_snd_le
        (fun inst => (stateRealReduce_mem_iff inst .langSim (Or.inl rfl)).symm)
    | realization =>
      exact FPTReducible.of_computableInPolyTime computableInPolyTime_edgeRealReduce (h := id)
        edgeRealReduce_snd_le
        (fun inst => (stateRealReduce_mem_iff inst .realization (Or.inr rfl)).symm)

/-- **Theorem `the:para`**: For every modification kind `mod ∈ {edge, event, state}` and every
implementation kind `impl ∈ {embedding, langSim, realization}`, the parameterized problem
`RemovalProblem mod impl` (parameterized by `κ`) belongs to `W[P]` and is `W[2]`-hard. -/
theorem removalProblem_wp_and_w2Hard (mod : ModKind) (impl : ImplKind) :
    RemovalProblem mod impl ∈ WP encRemovalInstance Prod.snd ∧
      WHard 2 encRemovalInstance Prod.snd (RemovalProblem mod impl) :=
  ⟨RemovalProblem_mem_WP mod impl, RemovalProblem_w2Hard mod impl⟩

end Papers.arxiv_2112_03605
