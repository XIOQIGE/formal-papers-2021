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

public import Papers.arxiv_2112_11607.ComplexityClasses

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-!
# Section 3 (continued): Completeness of Iterated Reversible Logic Circuits

This module formalizes **Observation 10 (`obs:circuit-completeness`)** of David Eppstein,
*The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`): iterating a universal
reversible logic circuit on a given initial wire assignment is complete for `IB_canon` under both
polynomial-time functional many-one reductions and polynomial-time functional Turing reductions.
-/

public section

namespace Papers.arxiv_2112_11607

open Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Observation 10 (`obs:circuit-completeness`) -/

/-- Total polynomial-time decoder for `encUnivRevGate`. -/
@[expose] def decodeUnivRevGate (w : List Bool) : UnivRevGate :=
  let p := (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
    (Decoder.pair Decoder.nat Decoder.nat))).decode w
  match p.1.length with
  | 0 => .not p.2.1
  | 1 => .cnot p.2.1 p.2.2.1
  | 2 => .toffoli p.2.1 p.2.2.1 p.2.2.2
  | _ => .fredkin p.2.1 p.2.2.1 p.2.2.2

private theorem decodeUnivRevGate_enc (g : UnivRevGate) :
    decodeUnivRevGate (encUnivRevGate g) = g := by
  have henc_g : encUnivRevGate g =
      encPair encBits (encPair encNat (encPair encNat encNat))
        (encFinEnum (Fin 4) (univRevGateTuple g).1, (univRevGateTuple g).2) := rfl
  have hdec := (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
    (Decoder.pair Decoder.nat Decoder.nat))).decode_enc
  unfold decodeUnivRevGate; dsimp +zetaHave only
  rw [henc_g, hdec]
  cases g <;> rfl

private theorem computableInPolyTime_decodeUnivRevGate :
    ComputableInPolyTime decodeUnivRevGate encBits encUnivRevGate := by
  let D := Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
    (Decoder.pair Decoder.nat Decoder.nat))
  have hp := D.computableInPolyTime
  have htagLen := ComputableInPolyTime.length_bits.comp ((ComputableInPolyTime.fst _ _).comp hp)
  have htag : ComputableInPolyTime (fun w => (⟨min (D.decode w).1.length 3,
      Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin 4)) encBits (encFinEnum (Fin 4)) :=
    (ComputableInPolyTime.unary_min.comp
      (htagLen.prod (ComputableInPolyTime.const (encOut := encUnary) 3))).of_enc_eq fun _ => by simp
  have ha := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hp)
  have hb := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp))
  have hc := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp))
  have hmk0 : ComputableInPolyTime (fun w => UnivRevGate.not (D.decode w).2.1)
      encBits encUnivRevGate :=
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 4)) (0 : Fin 4)).prod
      (ha.prod ((ComputableInPolyTime.const (encOut := encNat) 0).prod
        (ComputableInPolyTime.const (encOut := encNat) 0)))).of_enc_eq fun _ => rfl
  have hmk1 : ComputableInPolyTime (fun w => UnivRevGate.cnot (D.decode w).2.1 (D.decode w).2.2.1)
      encBits encUnivRevGate :=
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 4)) (1 : Fin 4)).prod
      (ha.prod (hb.prod (ComputableInPolyTime.const (encOut := encNat) 0)))).of_enc_eq fun _ => rfl
  have hmk2 : ComputableInPolyTime
      (fun w => UnivRevGate.toffoli (D.decode w).2.1 (D.decode w).2.2.1 (D.decode w).2.2.2)
      encBits encUnivRevGate :=
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 4)) (2 : Fin 4)).prod
      (ha.prod (hb.prod hc))).of_enc_eq fun _ => rfl
  have hmk3 : ComputableInPolyTime
      (fun w => UnivRevGate.fredkin (D.decode w).2.1 (D.decode w).2.2.1 (D.decode w).2.2.2)
      encBits encUnivRevGate :=
    ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 4)) (3 : Fin 4)).prod
      (ha.prod (hb.prod hc))).of_enc_eq fun _ => rfl
  let br (t : Fin 4) (w : List Bool) : UnivRevGate :=
    match t.val with
    | 0 => .not (D.decode w).2.1
    | 1 => .cnot (D.decode w).2.1 (D.decode w).2.2.1
    | 2 => .toffoli (D.decode w).2.1 (D.decode w).2.2.1 (D.decode w).2.2.2
    | _ => .fredkin (D.decode w).2.1 (D.decode w).2.2.1 (D.decode w).2.2.2
  refine (ComputableInPolyTime.finite_cases (output := encUnivRevGate) (branch := br) htag
      fun t => ?_).of_enc_eq fun w => ?_
  · fin_cases t
    · exact hmk0
    · exact hmk1
    · exact hmk2
    · exact hmk3
  · congr 1
    unfold decodeUnivRevGate
    dsimp +zetaHave only [br]
    change (match (D.decode w).1.length with
      | 0 => UnivRevGate.not (D.decode w).2.1
      | 1 => UnivRevGate.cnot (D.decode w).2.1 (D.decode w).2.2.1
      | 2 => UnivRevGate.toffoli (D.decode w).2.1 (D.decode w).2.2.1 (D.decode w).2.2.2
      | _ => UnivRevGate.fredkin (D.decode w).2.1 (D.decode w).2.2.1 (D.decode w).2.2.2) = _
    rcases (D.decode w).1.length with _ | _ | _ | n <;> simp

/-- Total polynomial-time decoder for `encList encUnivRevGate`. -/
@[expose] def decodeUnivRevCircuit (w : List Bool) : List UnivRevGate :=
  ((Decoder.list Decoder.bits).decode w).map decodeUnivRevGate

theorem decodeUnivRevCircuit_enc (gs : List UnivRevGate) :
    decodeUnivRevCircuit (encList encUnivRevGate gs) = gs := by
  have henc : encList encUnivRevGate gs = encList encBits (gs.map encUnivRevGate) := by
    change gs.flatMap (frame ∘ encUnivRevGate) = (gs.map encUnivRevGate).flatMap (frame ∘ encBits)
    rw [List.flatMap_map]; rfl
  simp [decodeUnivRevCircuit, henc, (Decoder.list Decoder.bits).decode_enc,
    List.map_map, Function.comp_def, decodeUnivRevGate_enc]

theorem computableInPolyTime_decodeUnivRevCircuit :
    ComputableInPolyTime decodeUnivRevCircuit encBits (encList encUnivRevGate) :=
  (ComputableInPolyTime.map computableInPolyTime_decodeUnivRevGate).comp
    (Decoder.list Decoder.bits).computableInPolyTime

/-- Canonical encoding of an iterated reversible circuit problem instance `(C, n, x)` where `C` is
a universal reversible circuit (`List UnivRevGate`), `n : ℕ` is the iteration count, and
`x : List Bool` is the initial wire assignment. -/
@[expose] def encRevCircuitInstance : (List UnivRevGate × ℕ × List Bool) ↪ List Bool :=
  encPair (encList encUnivRevGate) (encPair encNat encBits)

/-- **The Iterated Reversible Logic Circuit Problem (`R` in Observation 10)**:
Given an encoded triple `(C, n, x)`, if `C` is well-formed on `x.length` wires, outputs the result
of applying `C` `n` times to `x`; otherwise outputs `x`. -/
@[expose] def iterRevCircuitProblem (w : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)).decode w
  let gs := decodeUnivRevCircuit p.1
  let n := p.2.1
  let x := p.2.2.take w.length
  if UnivRevCircuitWF x.length gs then (evalRevCircuit gs)^[n] x else x

theorem iterRevCircuitProblem_def (w : List Bool) :
    iterRevCircuitProblem w =
      let p := (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)).decode w
      let gs := decodeUnivRevCircuit p.1
      let n := p.2.1
      let x := p.2.2.take w.length
      if UnivRevCircuitWF x.length gs then (evalRevCircuit gs)^[n] x else x := rfl

theorem iterRevCircuitProblem_enc (gs : List UnivRevGate) (n : ℕ) (x : List Bool)
    (hwf : UnivRevCircuitWF x.length gs = true) :
    iterRevCircuitProblem (encRevCircuitInstance (gs, n, x)) = (evalRevCircuit gs)^[n] x := by
  have henc : encRevCircuitInstance (gs, n, x) =
      encPair encBits (encPair encNat encBits) (encList encUnivRevGate gs, n, x) := rfl
  have hxle : x.length ≤ (encRevCircuitInstance (gs, n, x)).length := by
    simp [encRevCircuitInstance]; omega
  unfold iterRevCircuitProblem; dsimp +zetaHave only
  rw [henc, (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)).decode_enc,
    decodeUnivRevCircuit_enc, ← henc, List.take_of_length_le hxle, hwf]
  rfl

/-- **Observation 10 (`obs:circuit-completeness`)**:
`iterRevCircuitProblem` is complete for `IB_canon` under both polynomial-time functional many-one
reductions and polynomial-time functional Turing reductions. -/
theorem obs_circuit_completeness :
    iterRevCircuitProblem ∈ IB_canon ∧
    (∀ F ∈ IB_canon, PolyTimeManyOneFuncRed F iterRevCircuitProblem) ∧
    (∀ F ∈ IB_canon, PolyTimeTuringFuncRed F iterRevCircuitProblem) := by
  -- Step 1: Membership in `IB_canon` via iterating a single circuit step on `(gs, x)`
  have hmem : iterRevCircuitProblem ∈ IB_canon := by
    let D := Decoder.pair Decoder.bits Decoder.bits
    let stepPair (s : List Bool) : List Bool :=
      let p := D.decode s
      let gs := decodeUnivRevCircuit p.1
      let x := p.2
      if decide (encPair (encList encUnivRevGate) encBits (gs, x) = s) &&
          UnivRevCircuitWF x.length gs then
        encPair (encList encUnivRevGate) encBits (gs, evalRevCircuit gs x)
      else s
    let stepPairInv (s : List Bool) : List Bool :=
      let p := D.decode s
      let gs := decodeUnivRevCircuit p.1
      let x := p.2
      if decide (encPair (encList encUnivRevGate) encBits (gs, x) = s) &&
          UnivRevCircuitWF x.length gs then
        encPair (encList encUnivRevGate) encBits (gs, evalRevCircuit gs.reverse x)
      else s
    have hlen_pair : ∀ (gs : List UnivRevGate) (x y : List Bool), x.length = y.length →
        (encPair (encList encUnivRevGate) encBits (gs, x)).length =
        (encPair (encList encUnivRevGate) encBits (gs, y)).length := fun gs x y hxy => by
      simp [hxy]
    have hlen_fwd : ∀ s, (stepPair s).length = s.length := fun s => by
      dsimp +zetaHave only [stepPair]
      split_ifs with h
      · have hcan : encPair (encList encUnivRevGate) encBits
            (decodeUnivRevCircuit (D.decode s).1, (D.decode s).2) = s :=
          of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1
        rw [hlen_pair _ _ (D.decode s).2 (length_evalRevCircuit _ _), hcan]
      · rfl
    have hdec_pair : ∀ (gs : List UnivRevGate) (x : List Bool),
        D.decode (encPair (encList encUnivRevGate) encBits (gs, x)) =
          (encList encUnivRevGate gs, x) := fun gs x => by
      have henc : encPair (encList encUnivRevGate) encBits (gs, x) =
          encPair encBits encBits (encList encUnivRevGate gs, x) := rfl
      rw [henc, D.decode_enc]
    have hleft : Function.LeftInverse stepPairInv stepPair := fun s => by
      dsimp +zetaHave only [stepPair]
      split_ifs with h
      · rcases (Bool.and_eq_true _ _).mp h with ⟨hcan, hwf⟩
        have hcan' : encPair (encList encUnivRevGate) encBits
            (decodeUnivRevCircuit (D.decode s).1, (D.decode s).2) = s := of_decide_eq_true hcan
        dsimp +zetaHave only [stepPairInv]
        rw [hdec_pair, decodeUnivRevCircuit_enc, length_evalRevCircuit]
        simp only [hwf, decide_true, Bool.and_self, ↓reduceIte,
          evalRevCircuit_reverse hwf, hcan']
      · dsimp +zetaHave only [stepPairInv]
        simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hright : Function.RightInverse stepPairInv stepPair := fun s => by
      dsimp +zetaHave only [stepPairInv]
      split_ifs with h
      · rcases (Bool.and_eq_true _ _).mp h with ⟨hcan, hwf⟩
        have hcan' : encPair (encList encUnivRevGate) encBits
            (decodeUnivRevCircuit (D.decode s).1, (D.decode s).2) = s := of_decide_eq_true hcan
        dsimp +zetaHave only [stepPair]
        rw [hdec_pair, decodeUnivRevCircuit_enc, length_evalRevCircuit]
        simp only [hwf, decide_true, Bool.and_self, ↓reduceIte,
          evalRevCircuit_reverse_left hwf, hcan']
      · dsimp +zetaHave only [stepPair]
        simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hD_pt := D.computableInPolyTime
    have hgs_pt := computableInPolyTime_decodeUnivRevCircuit.comp
      ((ComputableInPolyTime.fst _ _).comp hD_pt)
    have hx_pt := (ComputableInPolyTime.snd _ _).comp hD_pt
    have hcan_pt : ComputableInPolyTime
        (fun s => decide (encPair (encList encUnivRevGate) encBits
          (decodeUnivRevCircuit (D.decode s).1, (D.decode s).2) = s)) encBits encBool :=
      ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.of_eq (f := encPair (encList encUnivRevGate) encBits)
          (encOut := encBits) fun _ => rfl).comp (hgs_pt.prod hx_pt))
        .id'
    have hwf_pt : ComputableInPolyTime
        (fun s => UnivRevCircuitWF (D.decode s).2.length (decodeUnivRevCircuit (D.decode s).1))
        encBits encBool :=
      computableInPolyTime_univRevCircuitWF.comp
        ((ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.length_bits.comp hx_pt)).prod hgs_pt)
    have hcond_pt := ComputableInPolyTime.bool_and.comp (hcan_pt.prod hwf_pt)
    have hstep_pt : ComputableInPolyTime stepPair encBits encBits :=
      ComputableInPolyTime.ite hcond_pt
        ((ComputableInPolyTime.of_eq (f := encPair (encList encUnivRevGate) encBits)
          (encOut := encBits) fun _ => rfl).comp
          (hgs_pt.prod (computableInPolyTime_evalRevCircuit.comp (hgs_pt.prod hx_pt))))
        .id'
    have hstepInv_pt : ComputableInPolyTime stepPairInv encBits encBits :=
      ComputableInPolyTime.ite hcond_pt
        ((ComputableInPolyTime.of_eq (f := encPair (encList encUnivRevGate) encBits)
          (encOut := encBits) fun _ => rfl).comp
          (hgs_pt.prod (computableInPolyTime_evalRevCircuit.comp
            (((ComputableInPolyTime.listReverse encUnivRevGate).comp hgs_pt).prod hx_pt))))
        .id'
    have hstep_inv : IsPolyTimeInvertibleBijection stepPair :=
      ⟨⟨⟨hlen_fwd, Function.bijective_iff_has_inverse.mpr ⟨stepPairInv, hleft, hright⟩⟩,
        hstep_pt⟩, stepPairInv, hleft, hright, hstepInv_pt⟩
    let D3 := Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)
    let r₂ (w : List Bool) : List Bool :=
      let p := D3.decode w
      encPair encNat encBits (p.2.1,
        encPair (encList encUnivRevGate) encBits
          (decodeUnivRevCircuit p.1, p.2.2.take w.length))
    let r₁ (u : List Bool) : List Bool := (D.decode u).2
    have hr₂_pt : ComputableInPolyTime r₂ encBits encBits := by
      have h3 := D3.computableInPolyTime
      have hgs := computableInPolyTime_decodeUnivRevCircuit.comp
        ((ComputableInPolyTime.fst _ _).comp h3)
      have hn := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp h3)
      have hx := ComputableInPolyTime.bitsTakeWithInput
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp h3))
        ComputableInPolyTime.length_bits
      have hpair := (ComputableInPolyTime.of_eq (f := encPair (encList encUnivRevGate) encBits)
        (encOut := encBits) fun _ => rfl).comp (hgs.prod hx)
      exact (ComputableInPolyTime.of_eq (f := encPair encNat encBits) (encOut := encBits)
        fun _ => rfl).comp (hn.prod hpair)
    have hr₁_pt : ComputableInPolyTime r₁ encBits encBits := hx_pt
    have hiter_pair : ∀ (gs : List UnivRevGate) (x : List Bool) (n : ℕ),
        stepPair^[n] (encPair (encList encUnivRevGate) encBits (gs, x)) =
        encPair (encList encUnivRevGate) encBits
          (gs, if UnivRevCircuitWF x.length gs then (evalRevCircuit gs)^[n] x else x) := by
      intro gs x n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        dsimp only [stepPair]
        rw [hdec_pair, decodeUnivRevCircuit_enc]
        by_cases hwf : UnivRevCircuitWF x.length gs = true
        · have hlen : ((evalRevCircuit gs)^[n] x).length = x.length :=
            length_iterate_of_len_eq (length_evalRevCircuit gs) n x
          simp only [hwf, ↓reduceIte, decide_true, hlen, Bool.and_self,
            Function.iterate_succ_apply']
        · have hwf' : UnivRevCircuitWF x.length gs = false := Bool.eq_false_iff.mpr hwf
          simp [hwf']
    have hmem_mi : iterRevCircuitProblem ∈ IBClass .manyOne .invertible :=
      ⟨iterFunc stepPair, ⟨stepPair, hstep_inv, rfl⟩, r₁, r₂, hr₁_pt, hr₂_pt, fun w => by
        simp only [r₂, iterFunc_encPair, hiter_pair, r₁, hdec_pair]
        unfold iterRevCircuitProblem; dsimp +zetaHave only⟩
    rw [obs_invertible_to_reversible.2] at hmem_mi
    exact hmem_mi
  -- Step 2: Many-one hardness for `IB_canon`
  have hm_hard : ∀ F ∈ IB_canon, PolyTimeManyOneFuncRed F iterRevCircuitProblem := by
    rintro F ⟨G, ⟨g, ⟨_, C, hC_pt, hC_wf, hC_eval⟩, rfl⟩, hred⟩
    refine hred.trans ?_
    let r₂ (w : List Bool) : List Bool :=
      let q := decodeIterInput w
      encRevCircuitInstance (C q.2.length, q.1, q.2)
    have hr₂_pt : ComputableInPolyTime r₂ encBits encBits := by
      have h1 := computableInPolyTime_decodeIterInput_fst
      have h2 := computableInPolyTime_decodeIterInput_snd
      have hC := hC_pt.comp (ComputableInPolyTime.length_bits.comp h2)
      exact (ComputableInPolyTime.of_eq (f := encRevCircuitInstance) (encOut := encBits)
        fun _ => rfl).comp (hC.prod (h1.prod h2))
    refine ⟨id, r₂, .id', hr₂_pt, fun w => ?_⟩
    set q := decodeIterInput w
    rw [id_eq, iterRevCircuitProblem_enc (C q.2.length) q.1 q.2 (hC_wf q.2.length)]
    have heq : ∀ m, g^[m] q.2 = (evalRevCircuit (C q.2.length))^[m] q.2 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        have hlen : (g^[m] q.2).length = q.2.length :=
          length_iterate_of_len_eq (fun y => by rw [← hC_eval y, length_evalRevCircuit]) m q.2
        rw [← hC_eval (g^[m] q.2), hlen]
    exact heq q.1
  -- Step 3: Turing hardness follows immediately from many-one hardness + length bound
  have ht_hard : ∀ F ∈ IB_canon, PolyTimeTuringFuncRed F iterRevCircuitProblem := by
    intro F hF
    refine PolyTimeTuringFuncRed.of_manyOne_of_len_le ?_ (hm_hard F hF)
    intro w
    dsimp only [iterRevCircuitProblem]
    split_ifs
    · rw [length_iterate_of_len_eq (length_evalRevCircuit _)]
      exact List.length_take_le _ _
    · exact List.length_take_le _ _
  exact ⟨hmem, hm_hard, ht_hard⟩

end Papers.arxiv_2112_11607

