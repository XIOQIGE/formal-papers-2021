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

public import Papers.arxiv_2112_11607.PiecewiseLinearPoly
public import Papers.arxiv_2112_11607.PiecewiseLinearGates

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Section 6.3: Completeness of Iterated Piecewise Linear Bijections

This module formalizes **Theorem 25 (`thm:plb-complete`)** of David Eppstein,
*The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`): iterating an integer
piecewise linear bijection (`iterPLBProblem`) is complete for `IB_canon` under both polynomial-time
functional many-one reductions and polynomial-time functional Turing reductions.
-/

namespace Papers.arxiv_2112_11607

open Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Decoders and the Iterated Piecewise Linear Bijection Problem -/

/-- Total polynomial-time decoder for `encIntBin`. -/
@[expose] public def decodeIntBin (w : List Bool) : ℤ :=
  match w with
  | [] => 0
  | neg :: rest =>
    let n := Decoder.nat.decode rest
    if neg then -(n : ℤ) else (n : ℤ)

private theorem decodeIntBin_enc (z : ℤ) : decodeIntBin (encIntBin z) = z := by
  have henc : encIntBin z = decide (z < 0) :: encNat z.natAbs := rfl
  rw [henc]
  unfold decodeIntBin
  dsimp only
  rw [Decoder.nat.decode_enc]
  by_cases hz : z < 0
  · simp only [hz, decide_true, ↓reduceIte]
    have h := Int.ofNat_natAbs_of_nonpos (le_of_lt hz)
    omega
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact Int.natAbs_of_nonneg (not_lt.mp hz)

private theorem computableInPolyTime_decodeIntBin :
    ComputableInPolyTime decodeIntBin encBits encIntBin := by
  have hemp : ComputableInPolyTime (fun w : List Bool => w.isEmpty) encBits encBool :=
    (ComputableInPolyTime.decide_eq' ComputableInPolyTime.length_bits
      (ComputableInPolyTime.const (encOut := encUnary) 0)).of_enc_eq fun w =>
      congrArg encBool (by cases w <;> rfl)
  have hhd : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
    ComputableInPolyTime.headD false
  have htl : ComputableInPolyTime (fun w : List Bool => w.tail) encBits encBits :=
    (ComputableInPolyTime.bitsDropWithInput .id'
      (ComputableInPolyTime.const (encOut := encUnary) 1)).of_enc_eq fun w => by
      cases w <;> rfl
  have hn : ComputableInPolyTime (fun w : List Bool => (Decoder.nat.decode w.tail : ℤ))
      encBits encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (Decoder.nat.computableInPolyTime.comp htl)
  have hneg : ComputableInPolyTime (fun w : List Bool => -(Decoder.nat.decode w.tail : ℤ))
      encBits encIntBin :=
    ComputableInPolyTime.intBin_neg.comp hn
  refine (ComputableInPolyTime.ite hemp
    (ComputableInPolyTime.const (encOut := encIntBin) 0)
    (ComputableInPolyTime.ite hhd hneg hn)).of_enc_eq fun w => congrArg encIntBin ?_
  cases w with
  | nil => rfl
  | cons b rest => rfl

/-- Total polynomial-time decoder for `encPLPiece`. -/
@[expose] public def decodePLPiece (w : List Bool) : PLPiece :=
  let p := (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.bits Decoder.bits))).decode w
  ⟨decodeIntBin p.1, decodeIntBin p.2.1, decodeIntBin p.2.2.1, decodeIntBin p.2.2.2⟩

private theorem decodePLPiece_enc (p : PLPiece) : decodePLPiece (encPLPiece p) = p := by
  have henc : encPLPiece p = encPair encBits (encPair encBits (encPair encBits encBits))
      (encIntBin p.lo, encIntBin p.hi, encIntBin p.a, encIntBin p.b) := rfl
  unfold decodePLPiece; dsimp +zetaHave only
  rw [henc, (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.bits Decoder.bits))).decode_enc]
  rcases p with ⟨lo, hi, a, b⟩
  simp only [decodeIntBin_enc]

private theorem computableInPolyTime_decodePLPiece :
    ComputableInPolyTime decodePLPiece encBits encPLPiece := by
  let D := Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.bits Decoder.bits))
  have hp := D.computableInPolyTime
  have h1 := computableInPolyTime_decodeIntBin.comp ((ComputableInPolyTime.fst _ _).comp hp)
  have h2 := computableInPolyTime_decodeIntBin.comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hp))
  have h3 := computableInPolyTime_decodeIntBin.comp
    ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp)))
  have h4 := computableInPolyTime_decodeIntBin.comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp)))
  exact (h1.prod (h2.prod (h3.prod h4))).of_enc_eq fun _ => rfl

/-- Total polynomial-time decoder for `encPLMap`. -/
@[expose] public def decodePLMap (w : List Bool) : PLMap :=
  let p :=
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.list Decoder.bits))).decode w
  ⟨decodeIntBin p.1, decodeIntBin p.2.1, p.2.2.map decodePLPiece⟩

private theorem decodePLMap_enc (T : PLMap) : decodePLMap (encPLMap T) = T := by
  have hlist : encList encPLPiece T.pieces = encList encBits (T.pieces.map encPLPiece) := by
    change T.pieces.flatMap (frame ∘ encPLPiece) =
      (T.pieces.map encPLPiece).flatMap (frame ∘ encBits)
    rw [List.flatMap_map]; rfl
  have henc : encPLMap T = encPair encBits (encPair encBits (encList encBits))
      (encIntBin T.domLo, encIntBin T.domHi, T.pieces.map encPLPiece) := by
    change encPair encIntBin (encPair encIntBin (encList encPLPiece))
      (T.domLo, T.domHi, T.pieces) = _
    simp [encPair, hlist]
  unfold decodePLMap; dsimp +zetaHave only
  rw [henc, (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.list Decoder.bits))).decode_enc]
  rcases T with ⟨lo, hi, ps⟩
  simp only [decodeIntBin_enc, List.map_map, Function.comp_def, decodePLPiece_enc, List.map_id']

private theorem computableInPolyTime_decodePLMap :
    ComputableInPolyTime decodePLMap encBits encPLMap := by
  let D := Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.list Decoder.bits))
  have hp := D.computableInPolyTime
  have h1 := computableInPolyTime_decodeIntBin.comp ((ComputableInPolyTime.fst _ _).comp hp)
  have h2 := computableInPolyTime_decodeIntBin.comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hp))
  have h3 := (ComputableInPolyTime.map computableInPolyTime_decodePLPiece).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp))
  exact (h1.prod (h2.prod h3)).of_enc_eq fun _ => rfl

/-- Canonical encoding of an iterated piecewise linear bijection instance `(T, n, x)`. -/
@[expose] public def encPLBInstance : (PLMap × ℕ × ℤ) ↪ List Bool :=
  encPair encPLMap (encPair encNat encIntBin)

/-- **The Iterated Piecewise Linear Bijection Problem (Theorem 25)**:
Given an encoded triple `(T, n, x)`, if `T` is a valid piecewise linear bijection and
`T.domLo ≤ x < T.domHi`, outputs `encIntBin (T.eval^[n] x)`; otherwise outputs `encIntBin x`. -/
@[expose] public def iterPLBProblem (w : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)).decode w
  let T := decodePLMap p.1
  let n := p.2.1
  let x := decodeIntBin p.2.2
  if T.isValidBijectionBool && decide (T.domLo ≤ x ∧ x < T.domHi) then
    encIntBin (T.eval^[n] x)
  else encIntBin x

public theorem iterPLBProblem_enc (T : PLMap) (n : ℕ) (x : ℤ)
    (hT : IsPLBijection T) (hx : T.domLo ≤ x ∧ x < T.domHi) :
    iterPLBProblem (encPLBInstance (T, n, x)) = encIntBin (T.eval^[n] x) := by
  have henc : encPLBInstance (T, n, x) =
      encPair encBits (encPair encNat encBits) (encPLMap T, n, encIntBin x) := rfl
  unfold iterPLBProblem; dsimp +zetaHave only
  rw [henc, (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)).decode_enc,
    decodePLMap_enc, decodeIntBin_enc]
  have hv : T.isValidBijectionBool = true := obs_plb_poly.1 T |>.mpr hT
  simp [hv, hx]

/-! ### Membership of `iterPLBProblem` in `IB_canon` -/

private def domRangeWidth (T : PLMap) : ℕ :=
  (T.domHi - T.domLo).toNat.size

private theorem computableInPolyTime_domRangeWidth :
    ComputableInPolyTime domRangeWidth encPLMap encUnary := by
  have hlo : ComputableInPolyTime PLMap.domLo encPLMap encIntBin := by fun_prop
  have hhi : ComputableInPolyTime PLMap.domHi encPLMap encIntBin := by fun_prop
  have hdiff := ComputableInPolyTime.intBin_toNat.comp
    (ComputableInPolyTime.intBin_sub.comp (hhi.prod hlo))
  exact (ComputableInPolyTime.binary_size.comp hdiff).of_enc_eq fun _ => rfl

private theorem evalInv_mem_dom {T : PLMap} (hT : IsPLBijection T) {y : ℤ}
    (hlo : T.domLo ≤ y) (hhi : y < T.domHi) :
    T.domLo ≤ T.evalInv y ∧ T.evalInv y < T.domHi := by
  let S : Finset ℤ := Finset.Ico T.domLo T.domHi
  have hmaps : Set.MapsTo T.eval S S := fun x hx => by
    simp only [S, Finset.coe_Ico, Set.mem_Ico] at hx ⊢
    exact hT.eval_mem_dom hx.1 hx.2
  have hinj : Set.InjOn T.eval S := fun x₁ hx₁ x₂ hx₂ heq => by
    simp only [S, Finset.coe_Ico, Set.mem_Ico] at hx₁ hx₂
    rw [← hT.evalInv_eval hx₁.1 hx₁.2, heq, hT.evalInv_eval hx₂.1 hx₂.2]
  have hsurj : Set.SurjOn T.eval S S :=
    Finset.surjOn_of_injOn_of_card_le T.eval hmaps hinj le_rfl
  obtain ⟨x, hxS, hxy⟩ := hsurj (show y ∈ (S : Set ℤ) by simp [S, hlo, hhi])
  simp only [S, Finset.coe_Ico, Set.mem_Ico] at hxS
  rw [← hxy, hT.evalInv_eval hxS.1 hxS.2]
  exact hxS

private theorem iterPLBProblem_mem_IB_canon : iterPLBProblem ∈ IB_canon := by
  let D := Decoder.pair Decoder.bits Decoder.bits
  let stepPLB (s : List Bool) : List Bool :=
    let p := D.decode s
    let T := decodePLMap p.1
    let u := p.2
    let rng := (T.domHi - T.domLo).toNat
    if decide (encPair encPLMap encBits (T, u) = s) &&
        T.isValidBijectionBool &&
        decide (u.length = domRangeWidth T) &&
        decide (ofBits u < rng) then
      let x := T.domLo + (ofBits u : ℤ)
      let y := T.eval x
      encPair encPLMap encBits (T, bitsOfNat (domRangeWidth T) (y - T.domLo).toNat)
    else s
  let stepPLBInv (s : List Bool) : List Bool :=
    let p := D.decode s
    let T := decodePLMap p.1
    let u := p.2
    let rng := (T.domHi - T.domLo).toNat
    if decide (encPair encPLMap encBits (T, u) = s) &&
        T.isValidBijectionBool &&
        decide (u.length = domRangeWidth T) &&
        decide (ofBits u < rng) then
      let y := T.domLo + (ofBits u : ℤ)
      let x := T.evalInv y
      encPair encPLMap encBits (T, bitsOfNat (domRangeWidth T) (x - T.domLo).toNat)
    else s
  have hdec_pair : ∀ (T : PLMap) (u : List Bool),
      D.decode (encPair encPLMap encBits (T, u)) = (encPLMap T, u) := fun T u => by
    have henc : encPair encPLMap encBits (T, u) = encPair encBits encBits (encPLMap T, u) := rfl
    rw [henc, D.decode_enc]
  have hlen_fwd : ∀ s, (stepPLB s).length = s.length := fun s => by
    dsimp +zetaHave only [stepPLB]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨hcan, _⟩, hulen⟩, _⟩
      have hlen_eq : (encPair encPLMap encBits (decodePLMap (D.decode s).1,
          bitsOfNat (domRangeWidth (decodePLMap (D.decode s).1))
            ((decodePLMap (D.decode s).1).eval
              ((decodePLMap (D.decode s).1).domLo + ↑(ofBits (D.decode s).2)) -
                (decodePLMap (D.decode s).1).domLo).toNat)).length =
          (encPair encPLMap encBits (decodePLMap (D.decode s).1, (D.decode s).2)).length := by
        simp [length_bitsOfNat, hulen]
      rw [hlen_eq, hcan]
    · rfl
  have hleft : Function.LeftInverse stepPLBInv stepPLB := fun s => by
    dsimp +zetaHave only [stepPLB]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨hcan, hv⟩, hulen⟩, hlt⟩
      set T := decodePLMap (D.decode s).1
      set u := (D.decode s).2
      have hbij : IsPLBijection T := (obs_plb_poly.1 T).mp hv
      have hx_dom : T.domLo ≤ T.domLo + (ofBits u : ℤ) ∧
          T.domLo + (ofBits u : ℤ) < T.domHi := by
        have hdom : T.domLo ≤ T.domHi := hbij.1
        omega
      have hy_dom := hbij.eval_mem_dom hx_dom.1 hx_dom.2
      set y := T.eval (T.domLo + (ofBits u : ℤ))
      have hy_off_lt : (y - T.domLo).toNat < (T.domHi - T.domLo).toNat := by omega
      have hy_pow : (y - T.domLo).toNat < 2 ^ domRangeWidth T :=
        lt_trans hy_off_lt (Nat.lt_size_self _)
      dsimp +zetaHave only [stepPLBInv]
      rw [hdec_pair, decodePLMap_enc, length_bitsOfNat, ofBits_bitsOfNat hy_pow]
      have hcond : (decide (encPair encPLMap encBits (T, bitsOfNat (domRangeWidth T)
            (y - T.domLo).toNat) = encPair encPLMap encBits (T, bitsOfNat (domRangeWidth T)
            (y - T.domLo).toNat)) && T.isValidBijectionBool &&
          decide (domRangeWidth T = domRangeWidth T) &&
          decide ((y - T.domLo).toNat < (T.domHi - T.domLo).toNat)) = true := by
        simp [hv, hy_off_lt]
      rw [hcond]
      simp only [↓reduceIte]
      have hy_eq : T.domLo + ((y - T.domLo).toNat : ℤ) = y := by omega
      rw [hy_eq, hbij.evalInv_eval hx_dom.1 hx_dom.2]
      have hback : (T.domLo + (ofBits u : ℤ) - T.domLo).toNat = ofBits u := by omega
      rw [hback, ← hulen, bitsOfNat_ofBits, hcan]
    · dsimp +zetaHave only [stepPLBInv]
      simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hright : Function.RightInverse stepPLBInv stepPLB := fun s => by
    dsimp +zetaHave only [stepPLBInv]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨hcan, hv⟩, hulen⟩, hlt⟩
      set T := decodePLMap (D.decode s).1
      set u := (D.decode s).2
      have hbij : IsPLBijection T := (obs_plb_poly.1 T).mp hv
      have hy_dom : T.domLo ≤ T.domLo + (ofBits u : ℤ) ∧
          T.domLo + (ofBits u : ℤ) < T.domHi := by
        have hdom : T.domLo ≤ T.domHi := hbij.1
        omega
      have hx_dom := evalInv_mem_dom hbij hy_dom.1 hy_dom.2
      set x := T.evalInv (T.domLo + (ofBits u : ℤ))
      have hx_off_lt : (x - T.domLo).toNat < (T.domHi - T.domLo).toNat := by omega
      have hx_pow : (x - T.domLo).toNat < 2 ^ domRangeWidth T :=
        lt_trans hx_off_lt (Nat.lt_size_self _)
      dsimp +zetaHave only [stepPLB]
      rw [hdec_pair, decodePLMap_enc, length_bitsOfNat, ofBits_bitsOfNat hx_pow]
      have hcond : (decide (encPair encPLMap encBits (T, bitsOfNat (domRangeWidth T)
            (x - T.domLo).toNat) = encPair encPLMap encBits (T, bitsOfNat (domRangeWidth T)
            (x - T.domLo).toNat)) && T.isValidBijectionBool &&
          decide (domRangeWidth T = domRangeWidth T) &&
          decide ((x - T.domLo).toNat < (T.domHi - T.domLo).toNat)) = true := by
        simp [hv, hx_off_lt]
      rw [hcond]
      simp only [↓reduceIte]
      have hx_eq : T.domLo + ((x - T.domLo).toNat : ℤ) = x := by omega
      rw [hx_eq, hbij.eval_evalInv hy_dom.1 hy_dom.2]
      have hback : (T.domLo + (ofBits u : ℤ) - T.domLo).toNat = ofBits u := by omega
      rw [hback, ← hulen, bitsOfNat_ofBits, hcan]
    · dsimp +zetaHave only [stepPLB]
      simp only [h, Bool.false_eq_true, ↓reduceIte]
  have hD_pt := D.computableInPolyTime
  have hT_pt := computableInPolyTime_decodePLMap.comp ((ComputableInPolyTime.fst _ _).comp hD_pt)
  have hu_pt := (ComputableInPolyTime.snd _ _).comp hD_pt
  have hdomLo_pt : ComputableInPolyTime (fun s => (decodePLMap (D.decode s).1).domLo)
      encBits encIntBin := (by fun_prop : ComputableInPolyTime PLMap.domLo encPLMap encIntBin).comp
    hT_pt
  have hdomHi_pt : ComputableInPolyTime (fun s => (decodePLMap (D.decode s).1).domHi)
      encBits encIntBin := (by fun_prop : ComputableInPolyTime PLMap.domHi encPLMap encIntBin).comp
    hT_pt
  have hrng_pt : ComputableInPolyTime
      (fun s => ((decodePLMap (D.decode s).1).domHi - (decodePLMap (D.decode s).1).domLo).toNat)
      encBits encNat :=
    ComputableInPolyTime.intBin_toNat.comp
      (ComputableInPolyTime.intBin_sub.comp (hdomHi_pt.prod hdomLo_pt))
  have hW_pt := computableInPolyTime_domRangeWidth.comp hT_pt
  have hcan_pt : ComputableInPolyTime
      (fun s => decide (encPair encPLMap encBits (decodePLMap (D.decode s).1, (D.decode s).2) = s))
      encBits encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.of_eq (f := encPair encPLMap encBits) (encOut := encBits)
        fun _ => rfl).comp (hT_pt.prod hu_pt))
      .id'
  have hv_pt := obs_plb_poly.2.1.comp hT_pt
  have hlen_pt := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp hu_pt) hW_pt
  have hofBits_pt := ComputableInPolyTime.bitsToNat.comp hu_pt
  have hlt_pt := ComputableInPolyTime.binary_lt.comp (hofBits_pt.prod hrng_pt)
  have hcond_pt := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hcan_pt.prod hv_pt)).prod hlen_pt)).prod hlt_pt)
  have hx_pt := ComputableInPolyTime.intBin_add.comp
    (hdomLo_pt.prod (ComputableInPolyTime.intBin_natCast.comp hofBits_pt))
  have hy_pt := obs_plb_poly.2.2.1.comp (hT_pt.prod hx_pt)
  have hyInv_pt := obs_plb_poly.2.2.2.comp (hT_pt.prod hx_pt)
  have hstep_pt : ComputableInPolyTime stepPLB encBits encBits :=
    ComputableInPolyTime.ite hcond_pt
      ((ComputableInPolyTime.of_eq (f := encPair encPLMap encBits) (encOut := encBits)
        fun _ => rfl).comp
        (hT_pt.prod (computableInPolyTime_bitsOfNat.comp
          (hW_pt.prod (ComputableInPolyTime.intBin_toNat.comp
            (ComputableInPolyTime.intBin_sub.comp (hy_pt.prod hdomLo_pt)))))))
      .id'
  have hstepInv_pt : ComputableInPolyTime stepPLBInv encBits encBits :=
    ComputableInPolyTime.ite hcond_pt
      ((ComputableInPolyTime.of_eq (f := encPair encPLMap encBits) (encOut := encBits)
        fun _ => rfl).comp
        (hT_pt.prod (computableInPolyTime_bitsOfNat.comp
          (hW_pt.prod (ComputableInPolyTime.intBin_toNat.comp
            (ComputableInPolyTime.intBin_sub.comp (hyInv_pt.prod hdomLo_pt)))))))
      .id'
  have hstep_inv : IsPolyTimeInvertibleBijection stepPLB :=
    ⟨⟨⟨hlen_fwd, Function.bijective_iff_has_inverse.mpr ⟨stepPLBInv, hleft, hright⟩⟩,
      hstep_pt⟩, stepPLBInv, hleft, hright, hstepInv_pt⟩
  have hiter_valid : ∀ (T : PLMap) (x : ℤ) (n : ℕ),
      IsPLBijection T → T.domLo ≤ x → x < T.domHi →
      stepPLB^[n] (encPair encPLMap encBits
        (T, bitsOfNat (domRangeWidth T) (x - T.domLo).toNat)) =
      encPair encPLMap encBits
        (T, bitsOfNat (domRangeWidth T) ((T.eval^[n] x) - T.domLo).toNat) := by
    intro T x n hbij hlo hhi
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hmem : T.domLo ≤ T.eval^[n] x ∧ T.eval^[n] x < T.domHi := by
        clear ih
        induction n with
        | zero => exact ⟨hlo, hhi⟩
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          exact hbij.eval_mem_dom ihm.1 ihm.2
      have hoff_lt : (T.eval^[n] x - T.domLo).toNat < (T.domHi - T.domLo).toNat := by omega
      have hpow : (T.eval^[n] x - T.domLo).toNat < 2 ^ domRangeWidth T :=
        lt_trans hoff_lt (Nat.lt_size_self _)
      have hv : T.isValidBijectionBool = true := (obs_plb_poly.1 T).mpr hbij
      dsimp +zetaHave only [stepPLB]
      rw [hdec_pair, decodePLMap_enc, length_bitsOfNat, ofBits_bitsOfNat hpow]
      have hcond : (decide (encPair encPLMap encBits (T, bitsOfNat (domRangeWidth T)
            (T.eval^[n] x - T.domLo).toNat) = encPair encPLMap encBits (T, bitsOfNat
            (domRangeWidth T) (T.eval^[n] x - T.domLo).toNat)) && T.isValidBijectionBool &&
          decide (domRangeWidth T = domRangeWidth T) &&
          decide ((T.eval^[n] x - T.domLo).toNat < (T.domHi - T.domLo).toNat)) = true := by
        simp [hv, hoff_lt]
      rw [hcond]
      simp only [↓reduceIte]
      have heq : T.domLo + ((T.eval^[n] x - T.domLo).toNat : ℤ) = T.eval^[n] x := by omega
      rw [heq, ← Function.iterate_succ_apply' T.eval n x]
  let D3 := Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)
  let r₂ (w : List Bool) : List Bool :=
    let p := D3.decode w
    let T := decodePLMap p.1
    let n := p.2.1
    let x := decodeIntBin p.2.2
    if T.isValidBijectionBool && decide (T.domLo ≤ x ∧ x < T.domHi) then
      encPair encNat encBits (n,
        encPair encPLMap encBits (T, bitsOfNat (domRangeWidth T) (x - T.domLo).toNat))
    else
      encPair encNat encBits (0,
        encPair encPLMap encBits (⟨x, x + 1, []⟩, [false]))
  let r₁ (u : List Bool) : List Bool :=
    let p := D.decode u
    let T := decodePLMap p.1
    encIntBin (T.domLo + (ofBits p.2 : ℤ))
  have hr₂_pt : ComputableInPolyTime r₂ encBits encBits := by
    have h3 := D3.computableInPolyTime
    have hT := computableInPolyTime_decodePLMap.comp ((ComputableInPolyTime.fst _ _).comp h3)
    have hn := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp h3)
    have hx := computableInPolyTime_decodeIntBin.comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp h3))
    have hTlo : ComputableInPolyTime (fun w => (decodePLMap (D3.decode w).1).domLo)
        encBits encIntBin :=
      (by fun_prop : ComputableInPolyTime PLMap.domLo encPLMap encIntBin).comp hT
    have hThi : ComputableInPolyTime (fun w => (decodePLMap (D3.decode w).1).domHi)
        encBits encIntBin :=
      (by fun_prop : ComputableInPolyTime PLMap.domHi encPLMap encIntBin).comp hT
    have hv := obs_plb_poly.2.1.comp hT
    have hin := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.intBin_le.comp (hTlo.prod hx)).prod
        (ComputableInPolyTime.intBin_lt.comp (hx.prod hThi)))
    have hcond : ComputableInPolyTime
        (fun w => (decodePLMap (D3.decode w).1).isValidBijectionBool &&
          decide ((decodePLMap (D3.decode w).1).domLo ≤ decodeIntBin (D3.decode w).2.2 ∧
            decodeIntBin (D3.decode w).2.2 < (decodePLMap (D3.decode w).1).domHi))
        encBits encBool :=
      (ComputableInPolyTime.bool_and.comp (hv.prod hin)).of_enc_eq fun w =>
        congrArg encBool (by
          dsimp only [Function.comp_def]
          exact Bool.eq_iff_iff.mpr (by simp))
    have hW := computableInPolyTime_domRangeWidth.comp hT
    have hbits := computableInPolyTime_bitsOfNat.comp
      (hW.prod (ComputableInPolyTime.intBin_toNat.comp
        (ComputableInPolyTime.intBin_sub.comp (hx.prod hTlo))))
    have hthen := (ComputableInPolyTime.of_eq (f := encPair encNat encBits) (encOut := encBits)
      fun _ => rfl).comp
      (hn.prod ((ComputableInPolyTime.of_eq (f := encPair encPLMap encBits) (encOut := encBits)
        fun _ => rfl).comp (hT.prod hbits)))
    have hx1 := ComputableInPolyTime.intBin_add.comp
      (hx.prod (ComputableInPolyTime.const (encOut := encIntBin) 1))
    have hT0 : ComputableInPolyTime (fun w => PLMap.mk (decodeIntBin (D3.decode w).2.2)
        (decodeIntBin (D3.decode w).2.2 + 1) []) encBits encPLMap :=
      (hx.prod (hx1.prod (ComputableInPolyTime.const (encOut := encList encPLPiece) [])))
        |>.of_enc_eq fun _ => rfl
    have helse := (ComputableInPolyTime.of_eq (f := encPair encNat encBits) (encOut := encBits)
      fun _ => rfl).comp
      ((ComputableInPolyTime.const (encOut := encNat) 0).prod
        ((ComputableInPolyTime.of_eq (f := encPair encPLMap encBits) (encOut := encBits)
          fun _ => rfl).comp (hT0.prod (ComputableInPolyTime.const (encOut := encBits) [false]))))
    exact ComputableInPolyTime.ite hcond hthen helse
  have hr₁_pt : ComputableInPolyTime r₁ encBits encBits :=
    (ComputableInPolyTime.of_eq (f := encIntBin) (encOut := encBits) fun _ => rfl).comp hx_pt
  have hmem_mi : iterPLBProblem ∈ IBClass .manyOne .invertible :=
    ⟨iterFunc stepPLB, ⟨stepPLB, hstep_inv, rfl⟩, r₁, r₂, hr₁_pt, hr₂_pt, fun w => by
      dsimp +zetaHave only [r₂, iterPLBProblem]
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨hv, hlo, hhi⟩
        set T := decodePLMap (D3.decode w).1
        set n := (D3.decode w).2.1
        set x := decodeIntBin (D3.decode w).2.2
        have hbij : IsPLBijection T := (obs_plb_poly.1 T).mp hv
        rw [iterFunc_encPair, hiter_valid T x n hbij hlo hhi]
        have hmem : T.domLo ≤ T.eval^[n] x ∧ T.eval^[n] x < T.domHi := by
          induction n with
          | zero => exact ⟨hlo, hhi⟩
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            exact hbij.eval_mem_dom ihm.1 ihm.2
        have hoff_lt : (T.eval^[n] x - T.domLo).toNat < 2 ^ domRangeWidth T :=
          lt_trans (by omega : (T.eval^[n] x - T.domLo).toNat < (T.domHi - T.domLo).toNat)
            (Nat.lt_size_self _)
        dsimp +zetaHave only [r₁]
        rw [hdec_pair, decodePLMap_enc, ofBits_bitsOfNat hoff_lt]
        have heq : T.domLo + ((T.eval^[n] x - T.domLo).toNat : ℤ) = T.eval^[n] x := by omega
        rw [heq]
      · rw [iterFunc_encPair, Function.iterate_zero_apply]
        dsimp +zetaHave only [r₁]
        rw [hdec_pair, decodePLMap_enc]
        have h0 : ofBits [false] = 0 := rfl
        rw [h0]
        simp only [Nat.cast_zero, add_zero]
        rfl⟩
  rw [obs_invertible_to_reversible.2] at hmem_mi
  exact hmem_mi

/-! ### Polynomial-time computability of the circuit-to-PLB compiler -/

private theorem computableInPolyTime_twoPowInt :
    ComputableInPolyTime (fun k : ℕ => ((2 ^ k : ℕ) : ℤ)) encUnary encIntBin :=
  (ComputableInPolyTime.intBin_pow'
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encIntBin) 2) .id').of_enc_eq
    fun k => congrArg encIntBin (by norm_cast)

private theorem computableInPolyTime_mkPLPiece {α : Type} {enc : α ↪ List Bool}
    {lo hi a b : α → ℤ}
    (hlo : ComputableInPolyTime lo enc encIntBin)
    (hhi : ComputableInPolyTime hi enc encIntBin)
    (ha : ComputableInPolyTime a enc encIntBin)
    (hb : ComputableInPolyTime b enc encIntBin) :
    ComputableInPolyTime (fun x => PLPiece.mk (lo x) (hi x) (a x) (b x)) enc encPLPiece :=
  (hlo.prod (hhi.prod (ha.prod hb))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_mkPLMap {α : Type} {enc : α ↪ List Bool}
    {lo hi : α → ℤ} {ps : α → List PLPiece}
    (hlo : ComputableInPolyTime lo enc encIntBin)
    (hhi : ComputableInPolyTime hi enc encIntBin)
    (hps : ComputableInPolyTime ps enc (encList encPLPiece)) :
    ComputableInPolyTime (fun x => PLMap.mk (lo x) (hi x) (ps x)) enc encPLMap :=
  (hlo.prod (hhi.prod hps)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_listCons' {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {hd : α → β} {tl : α → List β}
    (hhd : ComputableInPolyTime hd encA encB)
    (htl : ComputableInPolyTime tl encA (encList encB)) :
    ComputableInPolyTime (fun x => hd x :: tl x) encA (encList encB) :=
  ((ComputableInPolyTime.cons encB).comp (hhd.prod htl)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_listAppend' {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → List β}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun x => f x ++ g x) encA (encList encB) :=
  ((ComputableInPolyTime.listAppend encB).comp (hf.prod hg)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_idPL :
    ComputableInPolyTime (fun k : ℕ => idPL (2 ^ k)) encUnary encPLMap := by
  have c0 : ComputableInPolyTime (fun _ : ℕ => (0 : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.const 0
  have c1 : ComputableInPolyTime (fun _ : ℕ => (1 : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.const 1
  have cnil : ComputableInPolyTime (fun _ : ℕ => ([] : List PLPiece)) encUnary
      (encList encPLPiece) := ComputableInPolyTime.const []
  have h2k := computableInPolyTime_twoPowInt
  have hp := computableInPolyTime_mkPLPiece c0 h2k c1 c0
  have hps := computableInPolyTime_listCons' hp cnil
  exact (computableInPolyTime_mkPLMap c0 h2k hps).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_rotLeftPL :
    ComputableInPolyTime rotLeftPL encUnary encPLMap := by
  have c0 : ComputableInPolyTime (fun _ : ℕ => (0 : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.const 0
  have c1 : ComputableInPolyTime (fun _ : ℕ => (1 : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.const 1
  have c2 : ComputableInPolyTime (fun _ : ℕ => (2 : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.const 2
  have cnil : ComputableInPolyTime (fun _ : ℕ => ([] : List PLPiece)) encUnary
      (encList encPLPiece) := ComputableInPolyTime.const []
  have h2k := computableInPolyTime_twoPowInt
  have h2k1 := computableInPolyTime_twoPowInt.comp
    (ComputableInPolyTime.unary_sub' .id' (ComputableInPolyTime.const 1))
  have hk0 := ComputableInPolyTime.decide_eq' .id'
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 0)
  have hp0 : ComputableInPolyTime (fun _ : ℕ => [PLPiece.mk 0 1 1 0])
      encUnary (encList encPLPiece) := ComputableInPolyTime.const _
  have hpA := computableInPolyTime_mkPLPiece c0 h2k1 c2 c0
  have h1sub := ComputableInPolyTime.intBin_sub.comp (c1.prod h2k)
  have hpB := computableInPolyTime_mkPLPiece h2k1 h2k c2 h1sub
  have hps2 := computableInPolyTime_listCons' hpA (computableInPolyTime_listCons' hpB cnil)
  have hps := ComputableInPolyTime.ite hk0 hp0 hps2
  exact (computableInPolyTime_mkPLMap c0 h2k hps).of_enc_eq fun k =>
    congrArg encPLMap (by
      simp only [rotLeftPL_def]; dsimp only [Function.comp_def]
      by_cases h : k = 0 <;> simp [h])

private theorem computableInPolyTime_rotLowPL :
    ComputableInPolyTime rotLowPL encUnary encPLMap := by
  have c0 : ComputableInPolyTime (fun _ : ℕ => (0 : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.const 0
  have c1 : ComputableInPolyTime (fun _ : ℕ => (1 : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.const 1
  have c2 : ComputableInPolyTime (fun _ : ℕ => (2 : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.const 2
  have cnil : ComputableInPolyTime (fun _ : ℕ => ([] : List PLPiece)) encUnary
      (encList encPLPiece) := ComputableInPolyTime.const []
  have h2k := computableInPolyTime_twoPowInt
  have h2k1 := computableInPolyTime_twoPowInt.comp
    (ComputableInPolyTime.unary_sub' .id' (ComputableInPolyTime.const 1))
  have h2k2 := computableInPolyTime_twoPowInt.comp
    (ComputableInPolyTime.unary_sub' .id' (ComputableInPolyTime.const 2))
  have hkle := ComputableInPolyTime.unary_le.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))
  have hpSmall := computableInPolyTime_listCons' (computableInPolyTime_mkPLPiece c0 h2k c1 c0) cnil
  have hhq := ComputableInPolyTime.intBin_add.comp (h2k1.prod h2k2)
  have h1h := ComputableInPolyTime.intBin_sub.comp (c1.prod h2k1)
  have hnh := ComputableInPolyTime.intBin_neg.comp h2k1
  have h1f := ComputableInPolyTime.intBin_sub.comp (c1.prod h2k)
  have hp1 := computableInPolyTime_mkPLPiece c0 h2k2 c2 c0
  have hp2 := computableInPolyTime_mkPLPiece h2k2 h2k1 c2 h1h
  have hp3 := computableInPolyTime_mkPLPiece h2k1 hhq c2 hnh
  have hp4 := computableInPolyTime_mkPLPiece hhq h2k c2 h1f
  have hps4 := computableInPolyTime_listCons' hp1
    (computableInPolyTime_listCons' hp2
      (computableInPolyTime_listCons' hp3
        (computableInPolyTime_listCons' hp4 cnil)))
  have hps := ComputableInPolyTime.ite hkle hpSmall hps4
  exact (computableInPolyTime_mkPLMap c0 h2k hps).of_enc_eq fun k =>
    congrArg encPLMap (by
      simp only [rotLowPL_def]; dsimp only [Function.comp_def]
      by_cases h : k ≤ 1 <;> simp [h])

private theorem computableInPolyTime_swapAdjBlocksPL (r idx : ℕ) :
    ComputableInPolyTime (fun k : ℕ => swapAdjBlocksPL k r idx) encUnary encPLMap := by
  have c0 : ComputableInPolyTime (fun _ : ℕ => (0 : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.const 0
  have c1 : ComputableInPolyTime (fun _ : ℕ => (1 : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.const 1
  have cnil : ComputableInPolyTime (fun _ : ℕ => ([] : List PLPiece)) encUnary
      (encList encPLPiece) := ComputableInPolyTime.const []
  have h2k := computableInPolyTime_twoPowInt
  have hB := computableInPolyTime_twoPowInt.comp
    (ComputableInPolyTime.unary_sub' .id' (ComputableInPolyTime.const r))
  have h0B := ComputableInPolyTime.intBin_mul.comp
    ((ComputableInPolyTime.const (encIn := encUnary) (encOut := encIntBin) (idx : ℤ)).prod hB)
  have h1B := ComputableInPolyTime.intBin_mul.comp
    ((ComputableInPolyTime.const (encIn := encUnary) (encOut := encIntBin)
      ((idx + 1 : ℕ) : ℤ)).prod hB)
  have h2B := ComputableInPolyTime.intBin_mul.comp
    ((ComputableInPolyTime.const (encIn := encUnary) (encOut := encIntBin)
      ((idx + 2 : ℕ) : ℤ)).prod hB)
  have hnB := ComputableInPolyTime.intBin_neg.comp hB
  have hp0 : ComputableInPolyTime
      (fun k : ℕ =>
        if 0 < idx then [PLPiece.mk 0 ((idx : ℤ) * ((2 ^ (k - r) : ℕ) : ℤ)) 1 0] else [])
      encUnary (encList encPLPiece) := by
    by_cases h : 0 < idx
    · simp only [h, ↓reduceIte]
      exact computableInPolyTime_listCons' (computableInPolyTime_mkPLPiece c0 h0B c1 c0) cnil
    · simp only [h, ↓reduceIte]; exact cnil
  have hp1 := computableInPolyTime_mkPLPiece h0B h1B c1 hB
  have hp2 := computableInPolyTime_mkPLPiece h1B h2B c1 hnB
  have hp3 : ComputableInPolyTime
      (fun k : ℕ => if idx + 2 < 2 ^ r then
        [PLPiece.mk (((idx + 2 : ℕ) : ℤ) * ((2 ^ (k - r) : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ) 1 0] else [])
      encUnary (encList encPLPiece) := by
    by_cases h : idx + 2 < 2 ^ r
    · simp only [h, ↓reduceIte]
      exact computableInPolyTime_listCons' (computableInPolyTime_mkPLPiece h2B h2k c1 c0) cnil
    · simp only [h, ↓reduceIte]; exact cnil
  have h12 := computableInPolyTime_listCons' hp1 (computableInPolyTime_listCons' hp2 cnil)
  have hps := computableInPolyTime_listAppend' (computableInPolyTime_listAppend' hp0 h12) hp3
  exact (computableInPolyTime_mkPLMap c0 h2k hps).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_movePosToMSBPLBs :
    ComputableInPolyTime (fun p : ℕ × ℕ => movePosToMSBPLBs p.1 p.2)
      (encPair encUnary encUnary) (encList encPLMap) := by
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hc1 := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1)) hi
  have hl := ComputableInPolyTime.replicate hc1 (computableInPolyTime_rotLeftPL.comp hk)
  have hr := ComputableInPolyTime.replicate hi (computableInPolyTime_rotLowPL.comp hk)
  exact (computableInPolyTime_listAppend' hl hr).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_movePosToMSBInvPLBs :
    ComputableInPolyTime (fun p : ℕ × ℕ => movePosToMSBInvPLBs p.1 p.2)
      (encPair encUnary encUnary) (encList encPLMap) := by
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hi0 := ComputableInPolyTime.decide_eq' hi (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hkle := ComputableInPolyTime.unary_le.comp (hk.prod (ComputableInPolyTime.const 1))
  have hor := ComputableInPolyTime.bool_or.comp (hi0.prod hkle)
  have hsub := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1)) hi
  have hc1 := ComputableInPolyTime.ite hor (ComputableInPolyTime.const (encOut := encUnary) 0) hsub
  have hmod := ComputableInPolyTime.unary_mod'
    (ComputableInPolyTime.unary_add.comp (hi.prod (ComputableInPolyTime.const 1))) hk
  have hc2 := ComputableInPolyTime.ite hkle (ComputableInPolyTime.const (encOut := encUnary) 0) hmod
  have hl := ComputableInPolyTime.replicate hc1 (computableInPolyTime_rotLowPL.comp hk)
  have hr := ComputableInPolyTime.replicate hc2 (computableInPolyTime_rotLeftPL.comp hk)
  refine (computableInPolyTime_listAppend' hl hr).of_enc_eq fun p =>
    congrArg (encList encPLMap) ?_
  simp only [movePosToMSBInvPLBs_def]; dsimp only [Function.comp_def]
  congr 1
  · congr 1; by_cases h : p.2 = 0 ∨ p.1 ≤ 1
    · rcases h with h | h <;> simp [h]
    · push Not at h; simp [h.1, not_le.mpr h.2]
  · congr 1; by_cases h : p.1 ≤ 1 <;> simp [h]

private theorem computableInPolyTime_applyMoveIdx :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => applyMoveIdx p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  let encIn := encPair encUnary (encPair encUnary encUnary)
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hx : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hx1 := ComputableInPolyTime.unary_mod'
    (ComputableInPolyTime.unary_add.comp
      (hx.prod (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1)) hi)))
    hk
  have hlt := ComputableInPolyTime.unary_lt.comp
    ((ComputableInPolyTime.unary_add.comp (hx1.prod (ComputableInPolyTime.const 1))).prod hk)
  have hbr := ComputableInPolyTime.unary_mod'
    (ComputableInPolyTime.unary_add.comp (hx1.prod hi))
    (ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1))
  exact (ComputableInPolyTime.ite hlt hbr hx1).of_enc_eq fun p =>
    congrArg encUnary (by
      simp only [applyMoveIdx_def]; dsimp only [Function.comp_def]
      by_cases h : (p.2.2 + (p.1 - 1 - p.2.1)) % p.1 + 1 < p.1 <;> simp [h])

private theorem computableInPolyTime_gatePLBs :
    ComputableInPolyTime (fun p : ℕ × UnivRevGate => gatePLBs p.1 p.2)
      (encPair encUnary encUnivRevGate) (encList encPLMap) := by
  let encIn := encPair encUnary encUnivRevGate
  have hk : ComputableInPolyTime (fun p : ℕ × UnivRevGate => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have htuple : ComputableInPolyTime (fun p : ℕ × UnivRevGate => univRevGateTuple p.2)
      encIn (encPair (encFinEnum (Fin 4)) (encPair encNat (encPair encNat encNat))) :=
    (ComputableInPolyTime.of_eq (f := univRevGateTuple) (encIn := encUnivRevGate)
      (encOut := encPair (encFinEnum (Fin 4)) (encPair encNat (encPair encNat encNat)))
      fun _ => rfl).comp (ComputableInPolyTime.snd _ _)
  have htag : ComputableInPolyTime (fun p : ℕ × UnivRevGate => (univRevGateTuple p.2).1)
      encIn (encFinEnum (Fin 4)) := (ComputableInPolyTime.fst _ _).comp htuple
  have ha : ComputableInPolyTime (fun p : ℕ × UnivRevGate => min p.1 (univRevGateTuple p.2).2.1)
      encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hk
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htuple))
  have hb : ComputableInPolyTime (fun p : ℕ × UnivRevGate => min p.1 (univRevGateTuple p.2).2.2.1)
      encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hk
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htuple)))
  have hc : ComputableInPolyTime (fun p : ℕ × UnivRevGate => min p.1 (univRevGateTuple p.2).2.2.2)
      encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hk
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htuple)))
  have mkSingle : ∀ (r idx : ℕ),
      ComputableInPolyTime (fun p : ℕ × UnivRevGate => [swapAdjBlocksPL p.1 r idx])
        encIn (encList encPLMap) := fun r idx =>
    computableInPolyTime_listCons' ((computableInPolyTime_swapAdjBlocksPL r idx).comp hk)
      (ComputableInPolyTime.const (encIn := encIn) (encOut := encList encPLMap) [])
  have mvF := fun {f : ℕ × UnivRevGate → ℕ} (hf : ComputableInPolyTime f encIn encUnary) =>
    (computableInPolyTime_movePosToMSBPLBs.comp (hk.prod hf)).of_enc_eq fun _ => rfl
  have mvB := fun {f : ℕ × UnivRevGate → ℕ} (hf : ComputableInPolyTime f encIn encUnary) =>
    (computableInPolyTime_movePosToMSBInvPLBs.comp (hk.prod hf)).of_enc_eq fun _ => rfl
  have app := @computableInPolyTime_listAppend' (ℕ × UnivRevGate) PLMap encIn encPLMap
  -- Branch 0: not
  have hbr0 : ComputableInPolyTime
      (fun p : ℕ × UnivRevGate =>
        let i0 := min p.1 (univRevGateTuple p.2).2.1
        movePosToMSBPLBs p.1 i0 ++ [swapAdjBlocksPL p.1 1 0] ++ movePosToMSBInvPLBs p.1 i0)
      encIn (encList encPLMap) :=
    app (app (mvF ha) (mkSingle 1 0)) (mvB ha)
  -- Branch 1: cnot
  have hi0_2 := computableInPolyTime_applyMoveIdx.comp (hk.prod (hb.prod ha))
  have hbr1 : ComputableInPolyTime
      (fun p : ℕ × UnivRevGate =>
        let a' := min p.1 (univRevGateTuple p.2).2.1
        let b' := min p.1 (univRevGateTuple p.2).2.2.1
        let i0 := applyMoveIdx p.1 b' a'
        movePosToMSBPLBs p.1 b' ++ movePosToMSBPLBs p.1 i0 ++ [swapAdjBlocksPL p.1 2 2] ++
          movePosToMSBInvPLBs p.1 i0 ++ movePosToMSBInvPLBs p.1 b')
      encIn (encList encPLMap) :=
    app (app (app (app (mvF hb) (mvF hi0_2)) (mkSingle 2 2)) (mvB hi0_2)) (mvB hb)
  -- Branches 2 & 3: toffoli & fredkin
  have hi1_3 := computableInPolyTime_applyMoveIdx.comp (hk.prod (hc.prod hb))
  have ha1_3 := computableInPolyTime_applyMoveIdx.comp (hk.prod (hc.prod ha))
  have hi0_3 := computableInPolyTime_applyMoveIdx.comp (hk.prod (hi1_3.prod ha1_3))
  have mk3 : ∀ idx, ComputableInPolyTime
      (fun p : ℕ × UnivRevGate =>
        let a' := min p.1 (univRevGateTuple p.2).2.1
        let b' := min p.1 (univRevGateTuple p.2).2.2.1
        let c' := min p.1 (univRevGateTuple p.2).2.2.2
        let i1 := applyMoveIdx p.1 c' b'
        let i0 := applyMoveIdx p.1 i1 (applyMoveIdx p.1 c' a')
        movePosToMSBPLBs p.1 c' ++ movePosToMSBPLBs p.1 i1 ++ movePosToMSBPLBs p.1 i0 ++
          [swapAdjBlocksPL p.1 3 idx] ++
          movePosToMSBInvPLBs p.1 i0 ++ movePosToMSBInvPLBs p.1 i1 ++ movePosToMSBInvPLBs p.1 c')
      encIn (encList encPLMap) := fun idx =>
    app (app (app (app (app (app (mvF hc) (mvF hi1_3)) (mvF hi0_3))
      (mkSingle 3 idx)) (mvB hi0_3)) (mvB hi1_3)) (mvB hc)
  let br (t : Fin 4) (p : ℕ × UnivRevGate) : List PLMap :=
    let a' := min p.1 (univRevGateTuple p.2).2.1
    let b' := min p.1 (univRevGateTuple p.2).2.2.1
    let c' := min p.1 (univRevGateTuple p.2).2.2.2
    match t.val with
    | 0 => movePosToMSBPLBs p.1 a' ++ [swapAdjBlocksPL p.1 1 0] ++ movePosToMSBInvPLBs p.1 a'
    | 1 =>
      let i0 := applyMoveIdx p.1 b' a'
      movePosToMSBPLBs p.1 b' ++ movePosToMSBPLBs p.1 i0 ++ [swapAdjBlocksPL p.1 2 2] ++
        movePosToMSBInvPLBs p.1 i0 ++ movePosToMSBInvPLBs p.1 b'
    | 2 =>
      let i1 := applyMoveIdx p.1 c' b'
      let i0 := applyMoveIdx p.1 i1 (applyMoveIdx p.1 c' a')
      movePosToMSBPLBs p.1 c' ++ movePosToMSBPLBs p.1 i1 ++ movePosToMSBPLBs p.1 i0 ++
        [swapAdjBlocksPL p.1 3 6] ++
        movePosToMSBInvPLBs p.1 i0 ++ movePosToMSBInvPLBs p.1 i1 ++ movePosToMSBInvPLBs p.1 c'
    | _ =>
      let i1 := applyMoveIdx p.1 c' b'
      let i0 := applyMoveIdx p.1 i1 (applyMoveIdx p.1 c' a')
      movePosToMSBPLBs p.1 c' ++ movePosToMSBPLBs p.1 i1 ++ movePosToMSBPLBs p.1 i0 ++
        [swapAdjBlocksPL p.1 3 5] ++
        movePosToMSBInvPLBs p.1 i0 ++ movePosToMSBInvPLBs p.1 i1 ++ movePosToMSBInvPLBs p.1 c'
  refine (ComputableInPolyTime.finite_cases (output := encList encPLMap) (branch := br) htag
      fun t => ?_).of_enc_eq fun p => congrArg (encList encPLMap) ?_
  · fin_cases t
    · exact hbr0
    · exact hbr1
    · exact mk3 6
    · exact mk3 5
  · rcases p with ⟨k, g⟩
    cases g <;> rfl

private theorem computableInPolyTime_composePLBs :
    ComputableInPolyTime (fun p : ℕ × List PLMap => composePLBs p.1 p.2)
      (encPair encNat (encList encPLMap)) encPLMap := by
  let encIn := encPair encNat (encList encPLMap)
  have hn : ComputableInPolyTime (fun p : ℕ × List PLMap => p.1) encIn encNat :=
    ComputableInPolyTime.fst _ _
  have hTs : ComputableInPolyTime (fun p : ℕ × List PLMap => p.2) encIn (encList encPLMap) :=
    ComputableInPolyTime.snd _ _
  have hk_un : ComputableInPolyTime (fun p : ℕ × List PLMap => p.2.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encPLMap).comp hTs
  have hk_bin : ComputableInPolyTime (fun p : ℕ × List PLMap => p.2.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hk_un
  have hdomHi : ComputableInPolyTime (fun p : ℕ × List PLMap => ((p.2.length * p.1 : ℕ) : ℤ))
      encIn encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.binary_mul.comp (hk_bin.prod hn))
  have hzi : ComputableInPolyTime (fun p : ℕ × List PLMap => p.2.zipIdx)
      encIn (encList (encPair encPLMap encUnary)) :=
    (ComputableInPolyTime.zipIdx encPLMap).comp hTs
  let encPar := encPair (encPair encNat encUnary) (encPair encPLMap encUnary)
  have hshift : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (PLMap × ℕ)) × PLPiece =>
        shiftPiece q.1.1.1 q.1.1.2 q.1.2.2 q.2)
      (encPair encPar encPLPiece) encPLPiece := by
    let encQ := encPair encPar encPLPiece
    have qn : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (PLMap × ℕ)) × PLPiece => (q.1.1.1 : ℤ))
        encQ encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have qk : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (PLMap × ℕ)) × PLPiece => q.1.1.2)
        encQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have qm : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (PLMap × ℕ)) × PLPiece => q.1.2.2)
        encQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have qmZ : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (PLMap × ℕ)) × PLPiece => (q.1.2.2 : ℤ))
        encQ encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.unary_to_binary.comp qm)
    have qm1 := ComputableInPolyTime.unary_add.comp (qm.prod (ComputableInPolyTime.const 1))
    have qnext : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (PLMap × ℕ)) × PLPiece => (((q.1.2.2 + 1) % q.1.1.2 : ℕ) : ℤ))
        encQ encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_mod' qm1 qk))
    have qp : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (PLMap × ℕ)) × PLPiece => q.2)
        encQ encPLPiece := ComputableInPolyTime.snd _ _
    have qlo : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (PLMap × ℕ)) × PLPiece => q.2.lo)
        encQ encIntBin :=
      (by fun_prop : ComputableInPolyTime PLPiece.lo encPLPiece encIntBin).comp qp
    have qhi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (PLMap × ℕ)) × PLPiece => q.2.hi)
        encQ encIntBin :=
      (by fun_prop : ComputableInPolyTime PLPiece.hi encPLPiece encIntBin).comp qp
    have qa : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (PLMap × ℕ)) × PLPiece => q.2.a)
        encQ encIntBin :=
      (by fun_prop : ComputableInPolyTime PLPiece.a encPLPiece encIntBin).comp qp
    have qb : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (PLMap × ℕ)) × PLPiece => q.2.b)
        encQ encIntBin :=
      (by fun_prop : ComputableInPolyTime PLPiece.b encPLPiece encIntBin).comp qp
    have hmn := ComputableInPolyTime.intBin_mul.comp (qmZ.prod qn)
    have hnn := ComputableInPolyTime.intBin_mul.comp (qnext.prod qn)
    have hlo' := ComputableInPolyTime.intBin_add.comp (qlo.prod hmn)
    have hhi' := ComputableInPolyTime.intBin_add.comp (qhi.prod hmn)
    have hb' := ComputableInPolyTime.intBin_sub.comp
      ((ComputableInPolyTime.intBin_add.comp (qb.prod hnn)).prod
        (ComputableInPolyTime.intBin_mul.comp (qa.prod hmn)))
    exact (computableInPolyTime_mkPLPiece hlo' hhi' qa hb').of_enc_eq fun q =>
      congrArg encPLPiece (by
        simp only [shiftPiece_def]; dsimp only [Function.comp_def]
        congr 1; push_cast; ring)
  have hinner : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (PLMap × ℕ) => q.2.1.pieces.map (shiftPiece q.1.1 q.1.2 q.2.2))
      encPar (encList encPLPiece) :=
    ComputableInPolyTime.mapWith hshift .id'
      ((by fun_prop : ComputableInPolyTime PLMap.pieces encPLMap (encList encPLPiece)).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  have hpieces : ComputableInPolyTime
      (fun p : ℕ × List PLMap =>
        (p.2.zipIdx).flatMap (fun Tm => Tm.1.pieces.map (shiftPiece p.1 p.2.length Tm.2)))
      encIn (encList encPLPiece) :=
    ComputableInPolyTime.flatMapWith hinner (hn.prod hk_un) hzi
  exact (computableInPolyTime_mkPLMap
      (ComputableInPolyTime.const (encIn := encIn) (encOut := encIntBin) 0) hdomHi hpieces)
    |>.of_enc_eq fun p => congrArg encPLMap (by simp only [composePLBs_def])

/-! ### Completeness: Theorem 25 (`thm:plb-complete`) -/

private theorem idPL_pow2_valid (k : ℕ) : IsPLBijection (idPL (2 ^ k)) := by
  have hpos : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := Nat.cast_pos.mpr (Nat.two_pow_pos k)
  refine ⟨Nat.cast_nonneg _, ?_, ?_, ?_⟩
  · intro p hp; simp only [idPL_def, List.mem_singleton] at hp; subst hp
    exact ⟨le_rfl, hpos, le_rfl, Or.inl one_ne_zero, fun x h1 h2 => by
      dsimp [PLPiece.apply_def, idPL_def] at h1 h2 ⊢; omega⟩
  · intro x h1 h2; exact ⟨⟨0, (2 ^ k : ℕ), 1, 0⟩, by simp [idPL_def], h1, h2⟩
  · simp [idPL_def]

/-- **Theorem 25 (`thm:plb-complete`)**: Iterating a piecewise linear bijection (`iterPLBProblem`)
is complete for `IB_canon` under both polynomial-time functional many-one reductions and
polynomial-time functional Turing reductions. -/
public theorem thm_plb_complete :
    iterPLBProblem ∈ IB_canon ∧
    (∀ F ∈ IB_canon, PolyTimeManyOneFuncRed F iterPLBProblem) ∧
    (∀ F ∈ IB_canon, PolyTimeTuringFuncRed F iterPLBProblem) := by
  have hmem : iterPLBProblem ∈ IB_canon := iterPLBProblem_mem_IB_canon
  have hred_data : ∃ (r₁ r₂ : List Bool → List Bool),
      ComputableInPolyTime r₁ encBits encBits ∧
      ComputableInPolyTime r₂ encBits encBits ∧
      (∀ w, iterPLBProblem (r₂ w) = encIntBin (ofBits (iterRevCircuitProblem w ++ [true]) : ℤ)) ∧
      (∀ w, r₁ (iterPLBProblem (r₂ w)) = iterRevCircuitProblem w) := by
    let D3 := Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)
    let r₂ (w : List Bool) : List Bool :=
      let p := D3.decode w
      let gs := decodeUnivRevCircuit p.1
      let n := p.2.1
      let x := p.2.2.take w.length
      let k' := x.length + 1
      let x0 : ℤ := (ofBits (x ++ [true]) : ℤ)
      if UnivRevCircuitWF x.length gs && !gs.isEmpty then
        let Ts := circuitPLBs k' gs
        let T := composePLBs (((2 : ℤ) ^ k').toNat) Ts
        encPLBInstance (T, n * Ts.length, x0)
      else
        encPLBInstance (idPL (2 ^ k'), 0, x0)
    let r₁ (u : List Bool) : List Bool :=
      (decodeIntBin u).toNat.bits.reverse.tail.reverse
    have hr₂_pt : ComputableInPolyTime r₂ encBits encBits := by
      have h3 := D3.computableInPolyTime
      have hgs := computableInPolyTime_decodeUnivRevCircuit.comp
        ((ComputableInPolyTime.fst _ _).comp h3)
      have hn := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp h3)
      have hx := ComputableInPolyTime.bitsTakeWithInput
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp h3))
        ComputableInPolyTime.length_bits
      have hk := ComputableInPolyTime.length_bits.comp hx
      have hk' := ComputableInPolyTime.unary_add.comp (hk.prod (ComputableInPolyTime.const 1))
      have hx0 : ComputableInPolyTime
          (fun w => (ofBits ((D3.decode w).2.2.take w.length ++ [true]) : ℤ))
          encBits encIntBin :=
        ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.bitsToNat.comp
            (ComputableInPolyTime.bitsAppend hx
              (ComputableInPolyTime.const (encOut := encBits) [true])))
      have hwf := computableInPolyTime_univRevCircuitWF.comp
        ((ComputableInPolyTime.unary_to_binary.comp hk).prod hgs)
      have hne := ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.listIsEmpty' encUnivRevGate).comp hgs)
      have hcond := ComputableInPolyTime.bool_and.comp (hwf.prod hne)
      have hTs : ComputableInPolyTime
          (fun w => circuitPLBs (((D3.decode w).2.2.take w.length).length + 1)
            (decodeUnivRevCircuit (D3.decode w).1))
          encBits (encList encPLMap) :=
        ComputableInPolyTime.flatMapWith computableInPolyTime_gatePLBs hk' hgs
      have h2k' := ComputableInPolyTime.intBin_toNat.comp
        (ComputableInPolyTime.intBin_pow'
          (ComputableInPolyTime.const (encIn := encBits) (encOut := encIntBin) 2) hk')
      have hT := computableInPolyTime_composePLBs.comp (h2k'.prod hTs)
      have hTsLen := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encPLMap).comp hTs)
      have hn' := ComputableInPolyTime.binary_mul.comp (hn.prod hTsLen)
      have hthen := (ComputableInPolyTime.of_eq (f := encPLBInstance) (encOut := encBits)
        fun _ => rfl).comp (hT.prod (hn'.prod hx0))
      have helse := (ComputableInPolyTime.of_eq (f := encPLBInstance) (encOut := encBits)
        fun _ => rfl).comp
        ((computableInPolyTime_idPL.comp hk').prod
          ((ComputableInPolyTime.const (encIn := encBits) (encOut := encNat) 0).prod hx0))
      exact ComputableInPolyTime.ite hcond hthen helse
    have hr₁_pt : ComputableInPolyTime r₁ encBits encBits := by
      have hrev := ComputableInPolyTime.bitsReverse.comp
        (ComputableInPolyTime.natBits.comp
          (ComputableInPolyTime.intBin_toNat.comp computableInPolyTime_decodeIntBin))
      have htl : ComputableInPolyTime (fun u => ((decodeIntBin u).toNat.bits.reverse).tail)
          encBits encBits :=
        (ComputableInPolyTime.bitsDropWithInput hrev
          (ComputableInPolyTime.const (encIn := encBits) (encOut := encUnary) 1)).of_enc_eq
          fun u => by
            dsimp only [Function.comp_def]
            cases (decodeIntBin u).toNat.bits.reverse <;> rfl
      exact ComputableInPolyTime.bitsReverse.comp htl
    have hout : ∀ w, iterPLBProblem (r₂ w) =
        encIntBin (ofBits (iterRevCircuitProblem w ++ [true]) : ℤ) := by
      intro w
      dsimp +zetaHave only [r₂, iterRevCircuitProblem_def]
      set p := D3.decode w
      set gs := decodeUnivRevCircuit p.1
      set n := p.2.1
      set x := p.2.2.take w.length
      set k' := x.length + 1
      have hx0_lt : ofBits (x ++ [true]) < 2 ^ k' := by
        have hlen : (x ++ [true]).length = k' := by simp [k']
        rw [← hlen]; exact ofBits_lt_two_pow _
      have hpow_toNat : ((2 : ℤ) ^ k').toNat = 2 ^ k' := by
        have : ((2 : ℤ) ^ k') = ((2 ^ k' : ℕ) : ℤ) := by norm_cast
        rw [this, Int.toNat_natCast]
      by_cases hwf : UnivRevCircuitWF x.length gs = true
      · by_cases hemp : gs.isEmpty = true
        · have hgs_nil : gs = [] := List.isEmpty_iff.mp hemp
          simp only [hwf, hemp, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [iterPLBProblem_enc (idPL (2 ^ k')) 0 (ofBits (x ++ [true]) : ℤ)
            (idPL_pow2_valid k')
            ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hx0_lt⟩,
            Function.iterate_zero_apply, hgs_nil]
          have : ∀ m, (evalRevCircuit ([] : List UnivRevGate))^[m] x = x := fun m => by
            induction m with
            | zero => rfl
            | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
          rw [this]
        · have hempf : gs.isEmpty = false := Bool.eq_false_iff.mpr hemp
          simp only [hwf, hempf, Bool.not_false, Bool.and_self, ↓reduceIte, hpow_toNat]
          have hgs_ne : gs ≠ [] := by intro h; simp [h] at hempf
          set Ts := circuitPLBs k' gs
          have hTs_ne : Ts ≠ [] := by
            cases hgs_c : gs with
            | nil => exact absurd hgs_c hgs_ne
            | cons g rest =>
              simp only [Ts, circuitPLBs_def, hgs_c, List.flatMap_cons, ne_eq,
                List.append_eq_nil_iff,
                not_and]
              intro h1; exact absurd h1 (gatePLBs_nonempty k' g)
          have hTs_spec := circuitPLBs_spec (univRevCircuitWF_succ hwf)
          have hcomp := lem_compose_plb (2 ^ k') Ts (List.length_pos_iff.mpr hTs_ne) hTs_spec.1
          set T := composePLBs (2 ^ k') Ts
          have hx0_dom : T.domLo ≤ (ofBits (x ++ [true]) : ℤ) ∧
              (ofBits (x ++ [true]) : ℤ) < T.domHi := by
            rw [hcomp.2.1, hcomp.2.2.1]
            refine ⟨Nat.cast_nonneg _, ?_⟩
            have h1 : 1 ≤ Ts.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hTs_ne |>.ne')
            have hle : 2 ^ k' ≤ Ts.length * 2 ^ k' := Nat.le_mul_of_pos_left _ h1
            exact Nat.cast_lt.mpr (lt_of_lt_of_le hx0_lt hle)
          rw [iterPLBProblem_enc T (n * Ts.length) (ofBits (x ++ [true]) : ℤ) hcomp.1 hx0_dom]
          have hiter : ∀ m : ℕ,
              T.eval^[m * Ts.length] (ofBits (x ++ [true]) : ℤ) =
                (ofBits ((evalRevCircuit gs)^[m] x ++ [true]) : ℤ) := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Function.iterate_add_apply, ih]
              set z := (evalRevCircuit gs)^[m] x
              have hz_len : z.length = x.length :=
                length_iterate_of_len_eq (length_evalRevCircuit gs) m x
              have hz1_len : (z ++ [true]).length = k' := by simp [k', hz_len]
              have hz_lt : ofBits (z ++ [true]) < 2 ^ k' := by
                rw [← hz1_len]; exact ofBits_lt_two_pow _
              rw [hcomp.2.2.2.2 _ (Nat.cast_nonneg _) (Nat.cast_lt.mpr hz_lt),
                hTs_spec.2 (z ++ [true]) hz1_len,
                evalRevCircuit_append_true hwf z hz_len,
                Function.iterate_succ_apply']
          rw [hiter n]
      · have hwff : UnivRevCircuitWF x.length gs = false := Bool.eq_false_iff.mpr hwf
        simp only [hwff, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [iterPLBProblem_enc (idPL (2 ^ k')) 0 (ofBits (x ++ [true]) : ℤ)
          (idPL_pow2_valid k')
          ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hx0_lt⟩,
          Function.iterate_zero_apply]
    refine ⟨r₁, r₂, hr₁_pt, hr₂_pt, hout, fun w => ?_⟩
    rw [hout w]
    dsimp only [r₁]
    rw [decodeIntBin_enc, Int.toNat_natCast, bits_ofBits_append_true]
    simp [List.reverse_append]
  rcases hred_data with ⟨r₁, r₂, hr₁_pt, hr₂_pt, hout, hred_eq⟩
  have hred_circ : PolyTimeManyOneFuncRed iterRevCircuitProblem iterPLBProblem :=
    ⟨r₁, r₂, hr₁_pt, hr₂_pt, fun w => (hred_eq w).symm⟩
  have hm_hard : ∀ F ∈ IB_canon, PolyTimeManyOneFuncRed F iterPLBProblem := fun F hF =>
    (obs_circuit_completeness.2.1 F hF).trans hred_circ
  have hlen_circ : ∀ w, (iterRevCircuitProblem w).length ≤ w.length := fun w => by
    dsimp only [iterRevCircuitProblem_def]
    split_ifs
    · rw [length_iterate_of_len_eq (length_evalRevCircuit _)]
      exact List.length_take_le _ _
    · exact List.length_take_le _ _
  have hlen_plb : ∀ w, (iterPLBProblem (r₂ w)).length ≤ w.length + 2 := fun w => by
    rw [hout w]
    have henc : encIntBin (ofBits (iterRevCircuitProblem w ++ [true]) : ℤ) =
        false :: (ofBits (iterRevCircuitProblem w ++ [true])).bits := by
      change decide ((ofBits (iterRevCircuitProblem w ++ [true]) : ℤ) < 0) ::
          encNat (ofBits (iterRevCircuitProblem w ++ [true]) : ℤ).natAbs = _
      simp only [decide_eq_false (Int.not_lt.mpr (Nat.cast_nonneg _)), Int.natAbs_natCast]
      rfl
    rw [henc, List.length_cons, bits_ofBits_append_true, List.length_append]
    have := hlen_circ w
    simp; omega
  have ht_hard : ∀ F ∈ IB_canon, PolyTimeTuringFuncRed F iterPLBProblem := by
    intro F hF
    rcases obs_circuit_completeness.2.1 F hF with ⟨r₁', r₂', hr₁', hr₂', hF_eq⟩
    have hcap_pt : ComputableInPolyTime (fun x => (r₂' x).length + 2) encBits encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.length_bits.comp hr₂').prod (ComputableInPolyTime.const 2))
    have hprog := BoundedOracleProgram.ofSingleQuery (encA := encBits) (encB := encBits)
      (oracle := iterPLBProblem) (req := r₂ ∘ r₂') (alenCap := fun x => (r₂' x).length + 2)
      (decode := fun p => r₁' (r₁ p.2)) (hr₂_pt.comp hr₂') hcap_pt
      ((hr₁'.comp hr₁_pt).comp (.snd encBits encBits)) (fun x => hlen_plb (r₂' x))
    exact ⟨{
      program := hprog.program
      bound := hprog.bound
      alenCap := hprog.alenCap
      isOraclePPTOn := hprog.isOraclePPTOn
      computableInPolyTime_alenCap := hprog.computableInPolyTime_alenCap
      eval_eq := fun x => (hprog.eval_eq x).trans (by
        dsimp only [Function.comp_def]
        rw [hred_eq (r₂' x), ← hF_eq x])
      respects_bound := hprog.respects_bound
      alen_le_alenCap := hprog.alen_le_alenCap
    }⟩
  exact ⟨hmem, hm_hard, ht_hard⟩

end Papers.arxiv_2112_11607
