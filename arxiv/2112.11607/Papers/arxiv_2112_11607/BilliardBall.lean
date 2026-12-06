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

public import Papers.arxiv_2112_11607.BilliardBallGrid

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-!
# Section 5.2: Completeness of the Margolus Billiard-Ball Model (Theorem 14)

This module proves **Theorem 14 (`thm:bbm-hardness`)** of David Eppstein,
*The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`):
iterating the Margolus billiard-ball cellular automaton (`bbmProblem`) is complete for `IB_canon`
under both polynomial-time functional many-one reductions and polynomial-time functional Turing
reductions.
-/

public section

namespace Papers.arxiv_2112_11607

open Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Polynomial-Time Compilation and Stadium Construction -/

private def bbmLayerTuple : BBMLayer → Fin 4 × ℕ
  | .delayAll => (0, 0)
  | .swapAt k => (1, k)
  | .switchAt k => (2, k)
  | .invSwitchAt k => (3, k)

private theorem bbmLayerTuple_injective : Function.Injective bbmLayerTuple := by
  intro a b h
  cases a <;> cases b <;> simp only [bbmLayerTuple, Prod.mk.injEq, Fin.reduceEq,
    false_and, true_and] at h
  · rfl
  · exact congrArg BBMLayer.swapAt h
  · exact congrArg BBMLayer.switchAt h
  · exact congrArg BBMLayer.invSwitchAt h

private def encBBMLayer : BBMLayer ↪ List Bool :=
  ⟨fun l => encPair (encFinEnum (Fin 4)) encUnary (bbmLayerTuple l),
    (encPair (encFinEnum (Fin 4)) encUnary).injective.comp bbmLayerTuple_injective⟩

private def mirrorTuple (m : Mirror) : ℤ × ℤ × ℤ × ℤ := (m.x, m.y, m.w, m.h)

private theorem mirrorTuple_injective : Function.Injective mirrorTuple := by
  intro ⟨x1, y1, w1, h1⟩ ⟨x2, y2, w2, h2⟩ h
  simp only [mirrorTuple, Prod.mk.injEq, Nat.cast_inj] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private def encMirror : Mirror ↪ List Bool :=
  ⟨fun m => encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin)) (mirrorTuple m),
    (encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin))).injective.comp
      mirrorTuple_injective⟩

private theorem computableInPolyTime_mkSwapAt :
    ComputableInPolyTime BBMLayer.swapAt encUnary encBBMLayer :=
  ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 4)) (1 : Fin 4)).prod .id').of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_bubbleRight :
    ComputableInPolyTime (fun p : ℕ × ℕ => bubbleRight p.1 p.2)
      (encPair encUnary encUnary) (encList encBBMLayer) := by
  have heq : ∀ i d, bubbleRight i d = (List.range d).map fun j => BBMLayer.swapAt (i + j) := by
    intro i d
    induction d generalizing i with
    | zero => rfl
    | succ d ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [bubbleRight_succ, Nat.add_zero, ih (i +
        1), List.cons.injEq, true_and]
      apply List.map_congr_left
      intro j _; congr 1; omega
  have hrng : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.2)
      (encPair encUnary encUnary) (encList encUnary) := by fun_prop
  have hbody : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => BBMLayer.swapAt (q.1.1 + q.2))
      (encPair (encPair encUnary encUnary) encUnary) encBBMLayer :=
    computableInPolyTime_mkSwapAt.comp (by fun_prop)
  have hpt : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.2).map fun j => BBMLayer.swapAt (p.1 + j))
      (encPair encUnary encUnary) (encList encBBMLayer) :=
    ComputableInPolyTime.mapWithInput hrng hbody
  exact hpt.of_enc_eq fun p => congrArg (encList encBBMLayer) (heq p.1 p.2)

private theorem computableInPolyTime_swapTwoLanes :
    ComputableInPolyTime (fun p : ℕ × ℕ => swapTwoLanes p.1 p.2)
      (encPair encUnary encUnary) (encList encBBMLayer) := by
  let encP := encPair encUnary encUnary
  have hp1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encP encUnary := by fun_prop
  have hp2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encP encUnary := by fun_prop
  have hdiff : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 - p.1) encP encUnary := by fun_prop
  have hdiff1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 - p.1 - 1) encP encUnary := by fun_prop
  have h1 : ComputableInPolyTime
      (fun p : ℕ × ℕ => bubbleRight p.1 (p.2 - p.1) ++ (bubbleRight p.1 (p.2 - p.1 - 1)).reverse)
      encP (encList encBBMLayer) :=
    ComputableInPolyTime.listAppend'
      (computableInPolyTime_bubbleRight.comp (hp1.prod hdiff))
      ((ComputableInPolyTime.listReverse encBBMLayer).comp
        (computableInPolyTime_bubbleRight.comp (hp1.prod hdiff1)))
  have h2 : ComputableInPolyTime
      (fun p : ℕ × ℕ => bubbleRight p.2 (p.1 - p.2) ++ (bubbleRight p.2 (p.1 - p.2 - 1)).reverse)
      encP (encList encBBMLayer) :=
    h1.comp (hp2.prod hp1)
  have hlt1 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) encP encBool :=
    ComputableInPolyTime.unary_lt
  have hlt2 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1)) encP encBool :=
    ComputableInPolyTime.unary_lt.comp (hp2.prod hp1)
  exact (ComputableInPolyTime.ite hlt1 h1
    (ComputableInPolyTime.ite hlt2 h2 (ComputableInPolyTime.const []))).of_enc_eq fun p => by
    simp only [swapTwoLanes_def]
    by_cases h12 : p.1 < p.2
    · simp [h12]
    · by_cases h21 : p.2 < p.1 <;> simp [h12, h21]

private theorem computableInPolyTime_applySwap :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => applySwap p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  let encP := encPair encUnary (encPair encUnary encUnary)
  have hp1 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) encP encUnary := by fun_prop
  have hp2 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) encP encUnary := by fun_prop
  have hp3 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) encP encUnary := by fun_prop
  have heq1 := ComputableInPolyTime.unary_eq' hp3 hp1
  have heq2 := ComputableInPolyTime.unary_eq' hp3 hp2
  exact (ComputableInPolyTime.ite heq1 hp2
    (ComputableInPolyTime.ite heq2 hp1 hp3)).of_enc_eq fun p => by
    simp only [applySwap_def]
    by_cases h1 : p.2.2 = p.1
    · simp [h1]
    · by_cases h2 : p.2.2 = p.2.1 <;> simp [h1, h2]

private theorem computableInPolyTime_cswapAt :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cswapAt p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      (encList encBBMLayer) := by
  let encP := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
  have ha0 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1) encP encUnary := by fun_prop
  have hx : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) encP encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) encP encUnary := by fun_prop
  have hy : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) encP encUnary := by
    fun_prop
  have ha1 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) encP encUnary := by
    fun_prop
  let hsw := computableInPolyTime_applySwap
  let hst := computableInPolyTime_swapTwoLanes
  have hp1 := hsw.comp ((ComputableInPolyTime.const 0).prod (ha0.prod hx))
  have hc1 := hsw.comp ((ComputableInPolyTime.const 0).prod (ha0.prod hc))
  have hp2 := hsw.comp ((ComputableInPolyTime.const 1).prod (hp1.prod hc1))
  have hy1 := hsw.comp ((ComputableInPolyTime.const 0).prod (ha0.prod hy))
  have hy2 := hsw.comp ((ComputableInPolyTime.const 1).prod (hp1.prod hy1))
  have hp3 := hsw.comp ((ComputableInPolyTime.const 2).prod (hp2.prod hy2))
  have ha11 := hsw.comp ((ComputableInPolyTime.const 0).prod (ha0.prod ha1))
  have ha12 := hsw.comp ((ComputableInPolyTime.const 1).prod (hp1.prod ha11))
  have ha13 := hsw.comp ((ComputableInPolyTime.const 2).prod (hp2.prod ha12))
  have hp4 := hsw.comp ((ComputableInPolyTime.const 3).prod (hp3.prod ha13))
  have hs0 := hst.comp ((ComputableInPolyTime.const 0).prod ha0)
  have hs1 := hst.comp ((ComputableInPolyTime.const 1).prod hp1)
  have hs2 := hst.comp ((ComputableInPolyTime.const 2).prod hp2)
  have hs3 := hst.comp ((ComputableInPolyTime.const 3).prod hp3)
  have hs4 := hst.comp ((ComputableInPolyTime.const 4).prod hp4)
  have hf : ComputableInPolyTime (fun _ => fredkin5Layers) encP (encList encBBMLayer) :=
    ComputableInPolyTime.const fredkin5Layers
  have h1 := ComputableInPolyTime.listAppend' hs0 hs1
  have h2 := ComputableInPolyTime.listAppend' h1 hs2
  have h3 := ComputableInPolyTime.listAppend' h2 hs3
  have h4 := ComputableInPolyTime.listAppend' h3 hs4
  have h5 := ComputableInPolyTime.listAppend' h4 hf
  have h6 := ComputableInPolyTime.listAppend' h5 hs4
  have h7 := ComputableInPolyTime.listAppend' h6 hs3
  have h8 := ComputableInPolyTime.listAppend' h7 hs2
  have h9 := ComputableInPolyTime.listAppend' h8 hs1
  exact ComputableInPolyTime.listAppend' h9 hs0

private theorem computableInPolyTime_compileClampedGate :
    ComputableInPolyTime (fun p : ℕ × UnivRevGate => compileGate (clampGate p.1 p.2))
      (encPair encUnary encUnivRevGate) (encList encBBMLayer) := by
  let encP := encPair encUnary encUnivRevGate
  have hw : ComputableInPolyTime (fun p : ℕ × UnivRevGate => p.1) encP encUnary := by fun_prop
  have htuple : ComputableInPolyTime (fun p : ℕ × UnivRevGate => univRevGateTuple p.2) encP
      (encPair (encFinEnum (Fin 4)) (encPair encNat (encPair encNat encNat))) :=
    (ComputableInPolyTime.of_eq (f := univRevGateTuple) fun _ => rfl).comp
      (ComputableInPolyTime.snd encUnary encUnivRevGate)
  have htag := htuple.fst'
  have ha : ComputableInPolyTime (fun p : ℕ × UnivRevGate => min (univRevGateTuple p.2).2.1 p.1)
      encP encUnary :=
    (ComputableInPolyTime.binary_min_unary.comp (hw.prod htuple.snd'.fst')).of_enc_eq
      fun p => congrArg encUnary (Nat.min_comm _ p.1)
  have hb : ComputableInPolyTime (fun p : ℕ × UnivRevGate => min (univRevGateTuple p.2).2.2.1 p.1)
      encP encUnary :=
    (ComputableInPolyTime.binary_min_unary.comp (hw.prod htuple.snd'.snd'.fst')).of_enc_eq
      fun p => congrArg encUnary (Nat.min_comm _ p.1)
  have hc : ComputableInPolyTime (fun p : ℕ × UnivRevGate => min (univRevGateTuple p.2).2.2.2 p.1)
      encP encUnary :=
    (ComputableInPolyTime.binary_min_unary.comp (hw.prod htuple.snd'.snd'.snd')).of_enc_eq
      fun p => congrArg encUnary (Nat.min_comm _ p.1)
  let br (t : Fin 4) (p : ℕ × UnivRevGate) : List BBMLayer :=
    let a := min (univRevGateTuple p.2).2.1 p.1
    let b := min (univRevGateTuple p.2).2.2.1 p.1
    let c := min (univRevGateTuple p.2).2.2.2 p.1
    match t.val with
    | 0 => [.swapAt (3 + 2 * a)]
    | 1 => cswapAt 0 (3 + 2 * b) (3 + 2 * a + 1) (3 + 2 * b + 1) 1
    | 2 =>
      swapTwoLanes 1 (3 + 2 * b + 1) ++ swapTwoLanes 2 (3 + 2 * a + 1) ++
      [.switchAt 0] ++
      cswapAt (3 + 2 * b + 1) (3 + 2 * c) 1 (3 + 2 * c + 1) (3 + 2 * a + 1) ++
      [.invSwitchAt 0] ++
      swapTwoLanes 2 (3 + 2 * a + 1) ++ swapTwoLanes 1 (3 + 2 * b + 1)
    | _ =>
      cswapAt 0 (3 + 2 * b) (3 + 2 * a + 1) (3 + 2 * c) 1 ++
      cswapAt 0 (3 + 2 * b + 1) (3 + 2 * a + 1) (3 + 2 * c + 1) 1
  refine (ComputableInPolyTime.finite_cases (output := encList encBBMLayer) (branch := br) htag
      fun t => ?_).of_enc_eq fun p => ?_
  · have mk2p3 {f : ℕ × UnivRevGate → ℕ} (hf : ComputableInPolyTime f encP encUnary) :
        ComputableInPolyTime (fun p => 3 + 2 * f p) encP encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.const 3).prod
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hf)))
    have mkSucc {f : ℕ × UnivRevGate → ℕ} (hf : ComputableInPolyTime f encP encUnary) :
        ComputableInPolyTime (fun p => f p + 1) encP encUnary :=
      ComputableInPolyTime.unary_add.comp (hf.prod (ComputableInPolyTime.const 1))
    have ha0 := mk2p3 ha
    have ha1 := mkSucc ha0
    have hb0 := mk2p3 hb
    have hb1 := mkSucc hb0
    have hc0 := mk2p3 hc
    have hc1 := mkSucc hc0
    have c0 := ComputableInPolyTime.const (encIn := encP) (encOut := encUnary) 0
    have c1 := ComputableInPolyTime.const (encIn := encP) (encOut := encUnary) 1
    have c2 := ComputableInPolyTime.const (encIn := encP) (encOut := encUnary) 2
    fin_cases t
    · exact (ComputableInPolyTime.cons' (computableInPolyTime_mkSwapAt.comp ha0)
        (ComputableInPolyTime.const [])).of_enc_eq fun _ => congrArg (encList encBBMLayer) rfl
    · exact (computableInPolyTime_cswapAt.comp
        (c0.prod (hb0.prod (ha1.prod (hb1.prod c1))))).of_enc_eq fun _ =>
          congrArg (encList encBBMLayer) rfl
    · have s1 := computableInPolyTime_swapTwoLanes.comp (c1.prod hb1)
      have s2 := computableInPolyTime_swapTwoLanes.comp (c2.prod ha1)
      have sw := ComputableInPolyTime.const (encIn := encP) (encOut := encList encBBMLayer)
        [BBMLayer.switchAt 0]
      have isw := ComputableInPolyTime.const (encIn := encP) (encOut := encList encBBMLayer)
        [BBMLayer.invSwitchAt 0]
      have cs := computableInPolyTime_cswapAt.comp (hb1.prod (hc0.prod (c1.prod (hc1.prod ha1))))
      have a1 := ComputableInPolyTime.listAppend' s1 s2
      have a2 := ComputableInPolyTime.listAppend' a1 sw
      have a3 := ComputableInPolyTime.listAppend' a2 cs
      have a4 := ComputableInPolyTime.listAppend' a3 isw
      have a5 := ComputableInPolyTime.listAppend' a4 s2
      exact (ComputableInPolyTime.listAppend' a5 s1).of_enc_eq fun _ =>
        congrArg (encList encBBMLayer) rfl
    · exact (ComputableInPolyTime.listAppend'
        (computableInPolyTime_cswapAt.comp (c0.prod (hb0.prod (ha1.prod (hc0.prod c1)))))
        (computableInPolyTime_cswapAt.comp
          (c0.prod (hb1.prod (ha1.prod (hc1.prod c1)))))).of_enc_eq fun _ =>
            congrArg (encList encBBMLayer) rfl
  · congr 1
    rcases p with ⟨w, g⟩
    cases g <;> rfl

private theorem computableInPolyTime_bbmHardLayers :
    ComputableInPolyTime (fun p : ℕ × List UnivRevGate => bbmHardLayers p.1 p.2)
      (encPair encUnary (encList encUnivRevGate)) (encList encBBMLayer) := by
  have heq : ∀ w gs, bbmHardLayers w gs =
      if gs.isEmpty then [.delayAll] else gs.flatMap (fun g => compileGate (clampGate w g)) := by
    intro w gs
    cases gs <;> simp [bbmHardLayers_def, compileCircuit_def, List.flatMap_map]
  have hflat : ComputableInPolyTime
      (fun p : ℕ × List UnivRevGate => p.2.flatMap (fun g => compileGate (clampGate p.1 g)))
      (encPair encUnary (encList encUnivRevGate)) (encList encBBMLayer) :=
    ComputableInPolyTime.flatMapWith computableInPolyTime_compileClampedGate
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have hemp : ComputableInPolyTime (fun p : ℕ × List UnivRevGate => p.2.isEmpty)
      (encPair encUnary (encList encUnivRevGate)) encBool :=
    (ComputableInPolyTime.listIsEmpty' encUnivRevGate).comp (ComputableInPolyTime.snd _ _)
  exact (ComputableInPolyTime.ite hemp (ComputableInPolyTime.const [BBMLayer.delayAll])
    hflat).of_enc_eq fun p => congrArg (encList encBBMLayer) (heq p.1 p.2)

private theorem computableInPolyTime_natUnaryToIntBin :
    ComputableInPolyTime (fun n : ℕ => (n : ℤ)) encUnary encIntBin :=
  ComputableInPolyTime.intBin_natCast.comp ComputableInPolyTime.unary_to_binary

private theorem computableInPolyTime_shiftMirror :
    ComputableInPolyTime (fun p : (ℤ × ℤ) × Mirror => shiftMirror p.1.1 p.1.2 p.2)
      (encPair (encPair encIntBin encIntBin) encMirror) encMirror := by
  let encP := encPair (encPair encIntBin encIntBin) encMirror
  have ha : ComputableInPolyTime (fun p : (ℤ × ℤ) × Mirror => p.1.1) encP encIntBin := by fun_prop
  have hb : ComputableInPolyTime (fun p : (ℤ × ℤ) × Mirror => p.1.2) encP encIntBin := by fun_prop
  have hm : ComputableInPolyTime (fun p : (ℤ × ℤ) × Mirror => mirrorTuple p.2) encP
      (encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin))) :=
    (ComputableInPolyTime.of_eq (f := mirrorTuple) fun _ => rfl).comp
      (ComputableInPolyTime.snd _ _)
  have hx := ComputableInPolyTime.intBin_add.comp
    (hm.fst'.prod (ComputableInPolyTime.intBin_mul.comp
      ((ComputableInPolyTime.const (2 : ℤ)).prod ha)))
  have hy := ComputableInPolyTime.intBin_add.comp
    (hm.snd'.fst'.prod (ComputableInPolyTime.intBin_mul.comp
      ((ComputableInPolyTime.const (2 : ℤ)).prod hb)))
  exact (hx.prod (hy.prod (hm.snd'.snd'.fst'.prod hm.snd'.snd'.snd'))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_shiftMirrors :
    ComputableInPolyTime (fun p : (ℤ × ℤ) × List Mirror => shiftMirrors p.1.1 p.1.2 p.2)
      (encPair (encPair encIntBin encIntBin) (encList encMirror)) (encList encMirror) :=
  ComputableInPolyTime.mapWith computableInPolyTime_shiftMirror
    (ComputableInPolyTime.fst (encPair encIntBin encIntBin) (encList encMirror))
    (ComputableInPolyTime.snd (encPair encIntBin encIntBin) (encList encMirror))

private theorem computableInPolyTime_shiftMirrorsConst (ms : List Mirror) :
    ComputableInPolyTime (fun p : ℤ × ℤ => shiftMirrors p.1 p.2 ms)
      (encPair encIntBin encIntBin) (encList encMirror) :=
  (computableInPolyTime_shiftMirrors.comp
    ((by fun_prop : ComputableInPolyTime (fun p : ℤ × ℤ => p)
      (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)).prod
      (ComputableInPolyTime.const ms))).of_enc_eq fun _ => congrArg (encList encMirror) rfl

private theorem computableInPolyTime_tileAB :
    ComputableInPolyTime (fun p : ℕ × ℕ => (tileA p.1 p.2, tileB p.1 p.2))
      (encPair encUnary encUnary) (encPair encIntBin encIntBin) := by
  have hs := computableInPolyTime_natUnaryToIntBin.comp (ComputableInPolyTime.fst encUnary encUnary)
  have hk := computableInPolyTime_natUnaryToIntBin.comp (ComputableInPolyTime.snd encUnary encUnary)
  have h256 := ComputableInPolyTime.intBin_mul.comp ((ComputableInPolyTime.const (256 : ℤ)).prod hs)
  have h64 := ComputableInPolyTime.intBin_mul.comp ((ComputableInPolyTime.const (64 : ℤ)).prod hk)
  exact (ComputableInPolyTime.intBin_sub.comp (h256.prod h64)).prod
    (ComputableInPolyTime.intBin_add.comp (h256.prod h64))

private def delayStripCell (ms : List Mirror) (p : ℕ × ℕ × ℕ) (i : ℕ) : List Mirror :=
  shiftMirrors (tileA p.1 (p.2.1 + i : ℕ)) (tileB p.1 (p.2.1 + i : ℕ)) ms

private theorem computableInPolyTime_delayStripCell (ms : List Mirror) :
    ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => delayStripCell ms q.1 q.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary) (encList encMirror) := by
  let encP := encPair encUnary (encPair encUnary encUnary)
  let encQ := encPair encP encUnary
  have hs : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1) encQ encUnary :=
    ((ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp
      (ComputableInPolyTime.fst encP encUnary)).of_enc_eq fun _ => by
        simp only [Function.comp_apply]
  have ha : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.1) encQ encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp
        (ComputableInPolyTime.fst encP encUnary))).of_enc_eq fun _ => by
          simp only [Function.comp_apply]
  have hi : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd encP encUnary
  have hai : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.1 + q.2) encQ encUnary :=
    (ComputableInPolyTime.unary_add.comp (ha.prod hi)).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  have htile : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ =>
        (tileA q.1.1 (q.1.2.1 + q.2 : ℕ), tileB q.1.1 (q.1.2.1 + q.2 : ℕ)))
      encQ (encPair encIntBin encIntBin) :=
    (computableInPolyTime_tileAB.comp (hs.prod hai)).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  exact ((computableInPolyTime_shiftMirrorsConst ms).comp htile).of_enc_eq fun _ => by
    simp only [Function.comp_apply, delayStripCell]

private theorem computableInPolyTime_delayStripMirrorsAux (ms : List Mirror) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => (List.range p.2.2).flatMap (delayStripCell ms p))
      (encPair encUnary (encPair encUnary encUnary)) (encList encMirror) := by
  let encP := encPair encUnary (encPair encUnary encUnary)
  have hrng : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => List.range p.2.2) encP (encList encUnary)
    :=
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.snd encUnary encUnary).comp
        (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)))).of_enc_eq fun _ => by
          simp only [Function.comp_apply]
  exact ComputableInPolyTime.flatMapWithInput hrng (computableInPolyTime_delayStripCell ms)

private theorem computableInPolyTime_delayStripMirrors :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => delayStripMirrors (p.1 : ℤ) p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) (encList encMirror) := by
  have heq : ∀ p : ℕ × ℕ × ℕ,
      (List.range p.2.2).flatMap (delayStripCell subDelayMirrors p) =
        delayStripMirrors (p.1 : ℤ) p.2.1 p.2.2 := by
    rintro ⟨s, a, n⟩
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [delayStripMirrors_succ, delayStripCell, Nat.add_zero]
      rw [← ih (a + 1)]
      congr 1
      apply List.flatMap_congr
      intro i _
      simp only [delayStripCell]
      rw [show a + 1 + i = a + (i + 1) by omega]
  exact (computableInPolyTime_delayStripMirrorsAux subDelayMirrors).of_enc_eq fun p =>
    congrArg (encList encMirror) (heq p).symm

private theorem computableInPolyTime_layerMirrors :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × BBMLayer => layerMirrors p.1.1 (p.1.2 : ℤ) p.2)
      (encPair (encPair encUnary encUnary) encBBMLayer) (encList encMirror) := by
  let encP := encPair (encPair encUnary encUnary) encBBMLayer
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × BBMLayer => p.1.1) encP encUnary := by fun_prop
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ) × BBMLayer => p.1.2) encP encUnary := by fun_prop
  have hl : ComputableInPolyTime (fun p : (ℕ × ℕ) × BBMLayer => bbmLayerTuple p.2) encP
      (encPair (encFinEnum (Fin 4)) encUnary) :=
    (ComputableInPolyTime.of_eq (f := bbmLayerTuple) fun _ => rfl).comp
      (ComputableInPolyTime.snd _ _)
  have htag := hl.fst'
  have hk := hl.snd'
  have hdelayAll := computableInPolyTime_delayStripMirrors.comp
    (hs.prod ((ComputableInPolyTime.const 0).prod hM))
  have hdelayPre := computableInPolyTime_delayStripMirrors.comp
    (hs.prod ((ComputableInPolyTime.const 0).prod hk))
  have htile := computableInPolyTime_tileAB.comp (hs.prod hk)
  let br (t : Fin 4) (p : (ℕ × ℕ) × BBMLayer) : List Mirror :=
    let M := p.1.1; let s := p.1.2; let k := (bbmLayerTuple p.2).2
    match t.val with
    | 0 => delayStripMirrors s 0 M
    | 1 =>
      if k + 1 < M then
        delayStripMirrors s 0 k ++
        shiftMirrors (tileA s k) (tileB s k) subSwapMirrors ++
        delayStripMirrors s (k + 2) (M - (k + 2))
      else delayStripMirrors s 0 M
    | 2 =>
      if k + 2 < M then
        delayStripMirrors s 0 k ++
        shiftMirrors (tileA s k) (tileB s k) stdSwitchMirrors ++
        delayStripMirrors s (k + 3) (M - (k + 3))
      else delayStripMirrors s 0 M
    | _ =>
      if k + 2 < M then
        delayStripMirrors s 0 k ++
        shiftMirrors (tileA s k) (tileB s k) stdInvSwitchMirrors ++
        delayStripMirrors s (k + 3) (M - (k + 3))
      else delayStripMirrors s 0 M
  refine (ComputableInPolyTime.finite_cases (output := encList encMirror) (branch := br) htag
      fun t => ?_).of_enc_eq fun p => ?_
  · fin_cases t
    · exact hdelayAll
    · have hk1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × BBMLayer => (bbmLayerTuple p.2).2 + 1)
          encP encUnary :=
            ComputableInPolyTime.unary_add.comp (hk.prod (ComputableInPolyTime.const 1))
      have hk2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × BBMLayer => (bbmLayerTuple p.2).2 + 2)
          encP encUnary :=
            ComputableInPolyTime.unary_add.comp (hk.prod (ComputableInPolyTime.const 2))
      have hpost := computableInPolyTime_delayStripMirrors.comp
        (hs.prod (hk2.prod (ComputableInPolyTime.unary_sub.comp (hM.prod hk2))))
      exact (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt.comp (hk1.prod hM))
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' hdelayPre
            ((computableInPolyTime_shiftMirrorsConst subSwapMirrors).comp htile)) hpost)
        hdelayAll).of_enc_eq fun p => by dsimp only [br]; by_cases h : (bbmLayerTuple p.2).2 +
          1 < p.1.1 <;> simp [h]
    · have hk2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × BBMLayer => (bbmLayerTuple p.2).2 + 2)
          encP encUnary :=
            ComputableInPolyTime.unary_add.comp (hk.prod (ComputableInPolyTime.const 2))
      have hk3 : ComputableInPolyTime (fun p : (ℕ × ℕ) × BBMLayer => (bbmLayerTuple p.2).2 + 3)
          encP encUnary :=
            ComputableInPolyTime.unary_add.comp (hk.prod (ComputableInPolyTime.const 3))
      have hpost := computableInPolyTime_delayStripMirrors.comp
        (hs.prod (hk3.prod (ComputableInPolyTime.unary_sub.comp (hM.prod hk3))))
      exact (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt.comp (hk2.prod hM))
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' hdelayPre
            ((computableInPolyTime_shiftMirrorsConst stdSwitchMirrors).comp htile)) hpost)
        hdelayAll).of_enc_eq fun p => by dsimp only [br]; by_cases h : (bbmLayerTuple p.2).2 +
          2 < p.1.1 <;> simp [h]
    · have hk2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × BBMLayer => (bbmLayerTuple p.2).2 + 2)
          encP encUnary :=
            ComputableInPolyTime.unary_add.comp (hk.prod (ComputableInPolyTime.const 2))
      have hk3 : ComputableInPolyTime (fun p : (ℕ × ℕ) × BBMLayer => (bbmLayerTuple p.2).2 + 3)
          encP encUnary :=
            ComputableInPolyTime.unary_add.comp (hk.prod (ComputableInPolyTime.const 3))
      have hpost := computableInPolyTime_delayStripMirrors.comp
        (hs.prod (hk3.prod (ComputableInPolyTime.unary_sub.comp (hM.prod hk3))))
      exact (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt.comp (hk2.prod hM))
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' hdelayPre
            ((computableInPolyTime_shiftMirrorsConst stdInvSwitchMirrors).comp htile)) hpost)
        hdelayAll).of_enc_eq fun p => by dsimp only [br]; by_cases h : (bbmLayerTuple p.2).2 +
          2 < p.1.1 <;> simp [h]
  · congr 1
    rcases p with ⟨⟨M, s⟩, l⟩
    cases l <;> rfl

private theorem computableInPolyTime_returnLaneMirrors :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => returnLaneMirrors p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encMirror) := by
  let encP := encPair (encPair encUnary encUnary) encUnary
  let alt (p : (ℕ × ℕ) × ℕ) : List Mirror :=
    let M : ℤ := p.1.1; let L : ℤ := p.1.2; let i : ℤ := p.2
    let mi : ℤ := (p.1.1 - p.2 : ℕ)
    let s1x := 512 * L + 24 * (i + 1) - 128 * i
    let s1y := 512 * L + 24 * (i + 1) + 128 * i
    let hR := 128 * M + 64
    let hL := 128 * M + 66
    let s2x := s1x - 1 - hR
    let s2y := s1y + 4 + hR
    let s3x := -24 * mi - 128 * i - 128 * M - 69
    let s3y := -24 * mi + 128 * i + 128 * M + 69
    let s4x := s3x - 1 + hL
    let s4y := s3y - 4 - hL
    [ ⟨s1x + 3, s1y, 2, 4⟩,
      ⟨s2x - 4, s2y + 4, 4, 2⟩,
      ⟨s3x - 5, s3y - 4, 2, 4⟩,
      ⟨s4x, s4y - 4, 4, 2⟩ ]
  have heq : ∀ p, alt p = returnLaneMirrors p.1.1 p.1.2 p.2 := by
    rintro ⟨⟨M, L⟩, i⟩
    simp only [alt, returnLaneMirrors_def, sigSE_uv_def, U_tile_def, D_lane_def, H_right_def,
      H_left_def, List.cons.injEq,
      Mirror.mk.injEq, and_true]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      ⟨by omega, by omega⟩⟩
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.1 : ℤ)) encP encIntBin :=
    computableInPolyTime_natUnaryToIntBin.comp (by fun_prop)
  have hL : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.2 : ℤ)) encP encIntBin :=
    computableInPolyTime_natUnaryToIntBin.comp (by fun_prop)
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.2 : ℤ)) encP encIntBin :=
    computableInPolyTime_natUnaryToIntBin.comp (by fun_prop)
  have hmi : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => ((p.1.1 - p.2 : ℕ) : ℤ)) encP encIntBin :=
    computableInPolyTime_natUnaryToIntBin.comp (by fun_prop)
  have hmk (fx fy : ((ℕ × ℕ) × ℕ) → ℤ) (w h : ℕ)
      (hfx : ComputableInPolyTime fx encP encIntBin)
      (hfy : ComputableInPolyTime fy encP encIntBin) :
      ComputableInPolyTime (fun p => Mirror.mk (fx p) (fy p) w h) encP encMirror :=
    (hfx.prod (hfy.prod ((ComputableInPolyTime.const (w : ℤ)).prod
      (ComputableInPolyTime.const (h : ℤ))))).of_enc_eq fun _ => rfl
  have cZ (z : ℤ) : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℕ => z) encP encIntBin :=
    ComputableInPolyTime.const z
  have addZ {f g : ((ℕ × ℕ) × ℕ) → ℤ} (hf : ComputableInPolyTime f encP encIntBin)
      (hg : ComputableInPolyTime g encP encIntBin) :=
    ComputableInPolyTime.intBin_add.comp (hf.prod hg)
  have subZ {f g : ((ℕ × ℕ) × ℕ) → ℤ} (hf : ComputableInPolyTime f encP encIntBin)
      (hg : ComputableInPolyTime g encP encIntBin) :=
    ComputableInPolyTime.intBin_sub.comp (hf.prod hg)
  have mulZ {f g : ((ℕ × ℕ) × ℕ) → ℤ} (hf : ComputableInPolyTime f encP encIntBin)
      (hg : ComputableInPolyTime g encP encIntBin) :=
    ComputableInPolyTime.intBin_mul.comp (hf.prod hg)
  have hs1x := subZ (addZ (mulZ (cZ 512) hL) (mulZ (cZ 24) (addZ hi (cZ 1)))) (mulZ (cZ 128) hi)
  have hs1y := addZ (addZ (mulZ (cZ 512) hL) (mulZ (cZ 24) (addZ hi (cZ 1)))) (mulZ (cZ 128) hi)
  have hhR := addZ (mulZ (cZ 128) hM) (cZ 64)
  have hhL := addZ (mulZ (cZ 128) hM) (cZ 66)
  have hs2x := subZ (subZ hs1x (cZ 1)) hhR
  have hs2y := addZ (addZ hs1y (cZ 4)) hhR
  have hs3x := subZ (subZ (subZ (mulZ (cZ (-24)) hmi) (mulZ (cZ 128) hi)) (mulZ (cZ 128) hM))
    (cZ 69)
  have hs3y := addZ (addZ (addZ (mulZ (cZ (-24)) hmi) (mulZ (cZ 128) hi)) (mulZ (cZ 128) hM))
    (cZ 69)
  have hs4x := addZ (subZ hs3x (cZ 1)) hhL
  have hs4y := subZ (subZ hs3y (cZ 4)) hhL
  have hm1 := hmk _ _ 2 4 (addZ hs1x (cZ 3)) hs1y
  have hm2 := hmk _ _ 4 2 (subZ hs2x (cZ 4)) (addZ hs2y (cZ 4))
  have hm3 := hmk _ _ 2 4 (subZ hs3x (cZ 5)) (subZ hs3y (cZ 4))
  have hm4 := hmk _ _ 4 2 hs4x (subZ hs4y (cZ 4))
  have halt : ComputableInPolyTime alt encP (encList encMirror) :=
    ComputableInPolyTime.cons' hm1 (ComputableInPolyTime.cons' hm2
      (ComputableInPolyTime.cons' hm3 (ComputableInPolyTime.cons' hm4
        (ComputableInPolyTime.const []))))
  exact halt.of_enc_eq fun p => congrArg (encList encMirror) (heq p).symm

private theorem computableInPolyTime_stadiumMirrors :
    ComputableInPolyTime (fun p : ℕ × List BBMLayer => stadiumMirrors p.1 p.2)
      (encPair encUnary (encList encBBMLayer)) (encList encMirror) := by
  let encP := encPair encUnary (encList encBBMLayer)
  have hcirc_eq : ∀ M (s : ℕ) (ls : List BBMLayer),
      circuitMirrors M (s : ℤ) ls =
        (ls.zipIdx s).flatMap fun p => layerMirrors M (p.2 : ℤ) p.1 := by
    intro M s ls
    induction ls generalizing s with
    | nil => rfl
    | cons l rest ih =>
      simp only [circuitMirrors_cons, List.zipIdx_cons, List.flatMap_cons]
      rw [← ih (s + 1)]
      push_cast; rfl
  have hcirc : ComputableInPolyTime (fun p : ℕ × List BBMLayer => circuitMirrors p.1 0 p.2)
      encP (encList encMirror) := by
    have hzip : ComputableInPolyTime (fun p : ℕ × List BBMLayer => p.2.zipIdx)
        encP (encList (encPair encBBMLayer encUnary)) :=
      (ComputableInPolyTime.zipIdx encBBMLayer).comp
        (ComputableInPolyTime.snd encUnary (encList encBBMLayer))
    let encQ := encPair encP (encPair encBBMLayer encUnary)
    have hq1 : ComputableInPolyTime (fun q : (ℕ × List BBMLayer) × (BBMLayer × ℕ) => q.1.1)
        encQ encUnary :=
      (ComputableInPolyTime.fst encUnary (encList encBBMLayer)).comp
        (ComputableInPolyTime.fst encP (encPair encBBMLayer encUnary))
    have hq2 : ComputableInPolyTime (fun q : (ℕ × List BBMLayer) × (BBMLayer × ℕ) => q.2.2)
        encQ encUnary :=
      (ComputableInPolyTime.snd encBBMLayer encUnary).comp
        (ComputableInPolyTime.snd encP (encPair encBBMLayer encUnary))
    have hq3 : ComputableInPolyTime (fun q : (ℕ × List BBMLayer) × (BBMLayer × ℕ) => q.2.1)
        encQ encBBMLayer :=
      (ComputableInPolyTime.fst encBBMLayer encUnary).comp
        (ComputableInPolyTime.snd encP (encPair encBBMLayer encUnary))
    have hbody : ComputableInPolyTime
        (fun q : (ℕ × List BBMLayer) × (BBMLayer × ℕ) => layerMirrors q.1.1 (q.2.2 : ℤ) q.2.1)
        encQ (encList encMirror) :=
      (computableInPolyTime_layerMirrors.comp ((hq1.prod hq2).prod hq3)).of_enc_eq fun _ => rfl
    have hpt : ComputableInPolyTime
        (fun p : ℕ × List BBMLayer =>
          p.2.zipIdx.flatMap fun q => layerMirrors p.1 (q.2 : ℤ) q.1)
        encP (encList encMirror) :=
      ComputableInPolyTime.flatMapWithInput
        (f := fun p q => layerMirrors p.1 (q.2 : ℤ) q.1) hzip hbody
    exact hpt.of_enc_eq fun p => congrArg (encList encMirror) (by
      simpa using (hcirc_eq p.1 0 p.2))
  have hret : ComputableInPolyTime (fun p : ℕ × List BBMLayer => returnMirrors p.1 p.2.length)
      encP (encList encMirror) := by
    simp only [returnMirrors_def]
    have hrng : ComputableInPolyTime (fun p : ℕ × List BBMLayer => List.range p.1)
        encP (encList encUnary) :=
      ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary (encList encBBMLayer))
    let encQ := encPair encP encUnary
    have hq1 : ComputableInPolyTime (fun q : (ℕ × List BBMLayer) × ℕ => q.1.1) encQ encUnary :=
      (ComputableInPolyTime.fst encUnary (encList encBBMLayer)).comp
        (ComputableInPolyTime.fst encP encUnary)
    have hq2 : ComputableInPolyTime (fun q : (ℕ × List BBMLayer) × ℕ => q.1.2.length)
        encQ encUnary :=
      (ComputableInPolyTime.length_list encBBMLayer).comp
        ((ComputableInPolyTime.snd encUnary (encList encBBMLayer)).comp
          (ComputableInPolyTime.fst encP encUnary))
    have hq3 : ComputableInPolyTime (fun q : (ℕ × List BBMLayer) × ℕ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd encP encUnary
    have hbody : ComputableInPolyTime
        (fun q : (ℕ × List BBMLayer) × ℕ => returnLaneMirrors q.1.1 q.1.2.length q.2)
        encQ (encList encMirror) :=
      (computableInPolyTime_returnLaneMirrors.comp ((hq1.prod hq2).prod hq3)).of_enc_eq
        fun _ => rfl
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (p : ℕ × List BBMLayer) (i : ℕ) => returnLaneMirrors p.1 p.2.length i) hrng hbody
  exact ComputableInPolyTime.listAppend' hcirc hret

private theorem computableInPolyTime_dualRailEncode :
    ComputableInPolyTime dualRailEncode encBits encBits := by
  have heq : ∀ x : List Bool, dualRailEncode x =
      [false, false, false] ++ x.flatMap fun b => [!b, b] := by
    intro x
    simp only [dualRailEncode_def]
  have hflat : ComputableInPolyTime (fun x : List Bool => x.flatMap fun b => [!b, b])
      encBits encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput
      ((bits_encList_polyTime encBool).1)
      ((ComputableInPolyTime.of_finite (fun b : Bool => [!b, b])
        (encIn := encBool) (encOut := encBits)).comp (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false, false, false])
    hflat).of_enc_eq fun x => congrArg encBits (heq x)

private theorem computableInPolyTime_unaryLinear (a b c : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => a * p.1 + b * p.2 + c)
      (encPair encUnary encUnary) encUnary :=
  ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const a).prod (ComputableInPolyTime.fst encUnary encUnary))).prod
       (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const b).prod (ComputableInPolyTime.snd encUnary encUnary))))).prod
     (ComputableInPolyTime.const c))

private theorem computableInPolyTime_bbmHardW :
    ComputableInPolyTime (fun p : ℕ × ℕ => bbmHardW p.1 p.2)
      (encPair encUnary encUnary) encUnary :=
  (computableInPolyTime_unaryLinear 152 256 88).of_enc_eq fun p =>
    congrArg encUnary (by simp only [bbmHardW_def]; omega)

private theorem computableInPolyTime_bbmShiftOx :
    ComputableInPolyTime bbmShiftOx encUnary encUnary :=
  have hid : ComputableInPolyTime (fun M : ℕ => M) encUnary encUnary := by fun_prop
  (ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 140).prod hid)).prod
     (ComputableInPolyTime.const 46))).of_enc_eq fun M =>
    congrArg encUnary (by dsimp only [Function.comp_apply]; simp only [bbmShiftOx_def])

private theorem computableInPolyTime_bbmShiftOy :
    ComputableInPolyTime bbmShiftOy encUnary encUnary :=
  have hid : ComputableInPolyTime (fun M : ℕ => M) encUnary encUnary := by fun_prop
  (ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 12).prod hid)).prod
     (ComputableInPolyTime.const 40))).of_enc_eq fun M =>
    congrArg encUnary (by dsimp only [Function.comp_apply]; simp only [bbmShiftOy_def])

private theorem computableInPolyTime_T_loop :
    ComputableInPolyTime (fun p : ℕ × ℕ => T_loop p.1 p.2)
      (encPair encUnary encUnary) encUnary :=
  (computableInPolyTime_unaryLinear 304 1524 202).of_enc_eq fun p =>
    congrArg encUnary (by simp only [T_loop_def, T_tile_def, T_return_def]; omega)

private theorem computableInPolyTime_bbmHardInitBits :
    ComputableInPolyTime (fun p : List BBMLayer × List Bool => bbmHardInitBits p.1 p.2)
      (encPair (encList encBBMLayer) encBits) encBits := by
  let encP := encPair (encList encBBMLayer) encBits
  have hls : ComputableInPolyTime (fun p : List BBMLayer × List Bool => p.1) encP
      (encList encBBMLayer) := by fun_prop
  have hx : ComputableInPolyTime (fun p : List BBMLayer × List Bool => p.2) encP encBits := by
    fun_prop
  have hw : ComputableInPolyTime (fun p : List BBMLayer × List Bool => p.2.length) encP encUnary :=
    ComputableInPolyTime.length_bits.comp hx
  have hM : ComputableInPolyTime (fun p : List BBMLayer × List Bool => 2 * p.2.length + 3) encP
      encUnary := by fun_prop
  have hL : ComputableInPolyTime (fun p : List BBMLayer × List Bool => p.1.length) encP encUnary :=
    (ComputableInPolyTime.length_list encBBMLayer).comp hls
  have hW : ComputableInPolyTime
      (fun p : List BBMLayer × List Bool => bbmHardW (2 * p.2.length + 3) p.1.length)
      encP encUnary :=
    (computableInPolyTime_bbmHardW.comp (hM.prod hL)).of_enc_eq fun _ => congrArg encUnary rfl
  have hox : ComputableInPolyTime
      (fun p : List BBMLayer × List Bool => (bbmShiftOx (2 * p.2.length + 3) : ℤ))
      encP encIntBin :=
    (computableInPolyTime_natUnaryToIntBin.comp
      (computableInPolyTime_bbmShiftOx.comp hM)).of_enc_eq fun _ => congrArg encIntBin rfl
  have hoy : ComputableInPolyTime
      (fun p : List BBMLayer × List Bool => (bbmShiftOy (2 * p.2.length + 3) : ℤ))
      encP encIntBin :=
    (computableInPolyTime_natUnaryToIntBin.comp
      (computableInPolyTime_bbmShiftOy.comp hM)).of_enc_eq fun _ => congrArg encIntBin rfl
  have hruler : ComputableInPolyTime
      (fun p : List BBMLayer × List Bool => widthRulerMirrors p.2.length) encP (encList encMirror)
        := by
    simp only [widthRulerMirrors_def]
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hw) ?_
    have hi := computableInPolyTime_natUnaryToIntBin.comp (ComputableInPolyTime.snd encP encUnary)
    have hfx := ComputableInPolyTime.intBin_add.comp ((ComputableInPolyTime.const (5 : ℤ)).prod
      (ComputableInPolyTime.intBin_mul.comp ((ComputableInPolyTime.const (4 : ℤ)).prod hi)))
    exact (hfx.prod ((ComputableInPolyTime.const (4 : ℤ)).prod
      ((ComputableInPolyTime.const (2 : ℤ)).prod (ComputableInPolyTime.const (2 : ℤ))))).of_enc_eq
      fun _ => rfl
  have hstadM : ComputableInPolyTime
      (fun p : List BBMLayer × List Bool => stadiumMirrors (2 * p.2.length + 3) p.1)
      encP (encList encMirror) :=
    (computableInPolyTime_stadiumMirrors.comp (hM.prod hls)).of_enc_eq fun _ =>
      congrArg (encList encMirror) rfl
  have hshiftedM : ComputableInPolyTime
      (fun p : List BBMLayer × List Bool =>
        shiftMirrors (bbmShiftOx (2 * p.2.length + 3)) (bbmShiftOy (2 * p.2.length + 3))
          (stadiumMirrors (2 * p.2.length + 3) p.1)) encP (encList encMirror) :=
    (computableInPolyTime_shiftMirrors.comp ((hox.prod hoy).prod hstadM)).of_enc_eq fun _ =>
      congrArg (encList encMirror) rfl
  have hms := ComputableInPolyTime.listAppend' hruler hshiftedM
  have hst := computableInPolyTime_dualRailEncode.comp hx
  let encCtx := encPair (encList encMirror) (encPair encBits
    (encPair encUnary (encPair encUnary (encPair encIntBin encIntBin))))
  have hctx : ComputableInPolyTime
      (fun p : List BBMLayer × List Bool =>
        (widthRulerMirrors p.2.length ++
          shiftMirrors (bbmShiftOx (2 * p.2.length + 3)) (bbmShiftOy (2 * p.2.length + 3))
            (stadiumMirrors (2 * p.2.length + 3) p.1),
         dualRailEncode p.2, 2 * p.2.length + 3, bbmHardW (2 * p.2.length + 3) p.1.length,
         (bbmShiftOx (2 * p.2.length + 3) : ℤ), (bbmShiftOy (2 * p.2.length + 3) : ℤ)))
      encP encCtx :=
    hms.prod (hst.prod (hM.prod (hW.prod (hox.prod hoy))))
  let evalCell (q : (List Mirror × List Bool × ℕ × ℕ × ℤ × ℤ) × ℕ) : Bool :=
    let ms := q.1.1; let st := q.1.2.1; let M := q.1.2.2.1
    let W := q.1.2.2.2.1; let ox := q.1.2.2.2.2.1; let oy := q.1.2.2.2.2.2
    let idx := q.2; let rw := 2 * W
    let px : ℤ := (idx % rw : ℕ)
    let py : ℤ := (idx / rw : ℕ)
    ms.any (fun m => m.toConfig (px, py)) ||
    (List.range M).any (fun k =>
      st.getD k false &&
      let sx : ℤ := 2 * ox - 128 * (k : ℤ)
      let sy : ℤ := 2 * oy + 128 * (k : ℤ)
      (px == sx && py == sy) || (px == sx + 2 && py == sy + 2))
  have hevalCell : ComputableInPolyTime evalCell (encPair encCtx encUnary) encBool := by
    let encQ := encPair encCtx encUnary
    have hms_q : ComputableInPolyTime
        (fun q : (List Mirror × List Bool × ℕ × ℕ × ℤ × ℤ) × ℕ => q.1.1)
        encQ (encList encMirror) := by fun_prop
    have hst_q : ComputableInPolyTime
        (fun q : (List Mirror × List Bool × ℕ × ℕ × ℤ × ℤ) × ℕ => q.1.2.1)
        encQ encBits := by fun_prop
    have hM_q : ComputableInPolyTime
        (fun q : (List Mirror × List Bool × ℕ × ℕ × ℤ × ℤ) × ℕ => q.1.2.2.1)
        encQ encUnary := by fun_prop
    have hW_q : ComputableInPolyTime
        (fun q : (List Mirror × List Bool × ℕ × ℕ × ℤ × ℤ) × ℕ => q.1.2.2.2.1)
        encQ encUnary := by fun_prop
    have hox_q : ComputableInPolyTime
        (fun q : (List Mirror × List Bool × ℕ × ℕ × ℤ × ℤ) × ℕ => q.1.2.2.2.2.1)
        encQ encIntBin := by fun_prop
    have hoy_q : ComputableInPolyTime
        (fun q : (List Mirror × List Bool × ℕ × ℕ × ℤ × ℤ) × ℕ => q.1.2.2.2.2.2)
        encQ encIntBin := by fun_prop
    have hidx_q : ComputableInPolyTime
        (fun q : (List Mirror × List Bool × ℕ × ℕ × ℤ × ℤ) × ℕ => q.2)
        encQ encUnary := by fun_prop
    have hpx_q : ComputableInPolyTime
        (fun q : (List Mirror × List Bool × ℕ × ℕ × ℤ × ℤ) × ℕ =>
          ((q.2 % (2 * q.1.2.2.2.1) : ℕ) : ℤ))
        encQ encIntBin :=
      computableInPolyTime_natUnaryToIntBin.comp
        (ComputableInPolyTime.unary_mod.comp
          (hidx_q.prod (ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const 2).prod hW_q))))
    have hpy_q : ComputableInPolyTime
        (fun q : (List Mirror × List Bool × ℕ × ℕ × ℤ × ℤ) × ℕ =>
          ((q.2 / (2 * q.1.2.2.2.1) : ℕ) : ℤ))
        encQ encIntBin :=
      computableInPolyTime_natUnaryToIntBin.comp
        (ComputableInPolyTime.unary_div.comp
          (hidx_q.prod (ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const 2).prod hW_q))))
    have hmirCheck : ComputableInPolyTime
        (fun r : (ℤ × ℤ) × Mirror => r.2.toConfig r.1)
        (encPair (encPair encIntBin encIntBin) encMirror) encBool := by
      let encR := encPair (encPair encIntBin encIntBin) encMirror
      have hm : ComputableInPolyTime (fun r : (ℤ × ℤ) × Mirror => mirrorTuple r.2) encR
          (encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin))) :=
        (ComputableInPolyTime.of_eq (f := mirrorTuple) fun _ => rfl).comp
          (ComputableInPolyTime.snd _ _)
      have rx : ComputableInPolyTime (fun r : (ℤ × ℤ) × Mirror => r.1.1) encR encIntBin := by
        fun_prop
      have ry : ComputableInPolyTime (fun r : (ℤ × ℤ) × Mirror => r.1.2) encR encIntBin := by
        fun_prop
      have c1 := ComputableInPolyTime.intBin_le.comp (hm.fst'.prod rx)
      have c2 := ComputableInPolyTime.intBin_lt.comp
        (rx.prod (ComputableInPolyTime.intBin_add.comp (hm.fst'.prod hm.snd'.snd'.fst')))
      have c3 := ComputableInPolyTime.intBin_le.comp (hm.snd'.fst'.prod ry)
      have c4 := ComputableInPolyTime.intBin_lt.comp
        (ry.prod (ComputableInPolyTime.intBin_add.comp (hm.snd'.fst'.prod hm.snd'.snd'.snd')))
      exact (ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (c1.prod c2)).prod c3)).prod c4)).of_enc_eq fun r =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by
          simp [Mirror.toConfig_def, mirrorTuple, and_assoc]))
    have hanyM : ComputableInPolyTime
        (fun q : (List Mirror × List Bool × ℕ × ℕ × ℤ × ℤ) × ℕ =>
          q.1.1.any fun m => m.toConfig
            (((q.2 % (2 * q.1.2.2.2.1) : ℕ) : ℤ), ((q.2 / (2 * q.1.2.2.2.1) : ℕ) : ℤ)))
        encQ encBool :=
      ComputableInPolyTime.anyWith hmirCheck (hpx_q.prod hpy_q) hms_q
    have hsigCheck : ComputableInPolyTime
        (fun r : (List Bool × ℤ × ℤ × ℤ × ℤ) × ℕ =>
          r.1.1.getD r.2 false &&
          let sx : ℤ := 2 * r.1.2.1 - 128 * (r.2 : ℤ)
          let sy : ℤ := 2 * r.1.2.2.1 + 128 * (r.2 : ℤ)
          (r.1.2.2.2.1 == sx && r.1.2.2.2.2 == sy) ||
          (r.1.2.2.2.1 == sx + 2 && r.1.2.2.2.2 == sy + 2))
        (encPair (encPair encBits (encPair encIntBin (encPair encIntBin
          (encPair encIntBin encIntBin)))) encUnary) encBool := by
      let encR := encPair (encPair encBits (encPair encIntBin (encPair encIntBin
        (encPair encIntBin encIntBin)))) encUnary
      have rst : ComputableInPolyTime (fun r : (List Bool × ℤ × ℤ × ℤ × ℤ) × ℕ => r.1.1)
          encR encBits := by fun_prop
      have rox : ComputableInPolyTime (fun r : (List Bool × ℤ × ℤ × ℤ × ℤ) × ℕ => r.1.2.1)
          encR encIntBin := by fun_prop
      have roy : ComputableInPolyTime (fun r : (List Bool × ℤ × ℤ × ℤ × ℤ) × ℕ => r.1.2.2.1)
          encR encIntBin := by fun_prop
      have rpx : ComputableInPolyTime (fun r : (List Bool × ℤ × ℤ × ℤ × ℤ) × ℕ => r.1.2.2.2.1)
          encR encIntBin := by fun_prop
      have rpy : ComputableInPolyTime (fun r : (List Bool × ℤ × ℤ × ℤ × ℤ) × ℕ => r.1.2.2.2.2)
          encR encIntBin := by fun_prop
      have rk : ComputableInPolyTime (fun r : (List Bool × ℤ × ℤ × ℤ × ℤ) × ℕ => r.2)
          encR encUnary := by fun_prop
      have rkZ := computableInPolyTime_natUnaryToIntBin.comp rk
      have hsx := ComputableInPolyTime.intBin_sub.comp
        ((ComputableInPolyTime.intBin_mul.comp ((ComputableInPolyTime.const (2 : ℤ)).prod rox)).prod
          (ComputableInPolyTime.intBin_mul.comp ((ComputableInPolyTime.const (128 : ℤ)).prod rkZ)))
      have hsy := ComputableInPolyTime.intBin_add.comp
        ((ComputableInPolyTime.intBin_mul.comp ((ComputableInPolyTime.const (2 : ℤ)).prod roy)).prod
          (ComputableInPolyTime.intBin_mul.comp ((ComputableInPolyTime.const (128 : ℤ)).prod rkZ)))
      have hsx2 := ComputableInPolyTime.intBin_add.comp
        (hsx.prod (ComputableInPolyTime.const (2 : ℤ)))
      have hsy2 := ComputableInPolyTime.intBin_add.comp
        (hsy.prod (ComputableInPolyTime.const (2 : ℤ)))
      have hbit := ComputableInPolyTime.bitsGetDWithInput rst rk false
      have heqZ {f g : ((List Bool × ℤ × ℤ × ℤ × ℤ) × ℕ) → ℤ}
          (hf : ComputableInPolyTime f encR encIntBin) (hg : ComputableInPolyTime g encR encIntBin)
            :
          ComputableInPolyTime (fun r => f r == g r) encR encBool :=
        (ComputableInPolyTime.decide_eq' hf hg).of_enc_eq fun r =>
          congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
      exact ComputableInPolyTime.bool_and.comp (hbit.prod
        (ComputableInPolyTime.bool_or.comp
          ((ComputableInPolyTime.bool_and.comp ((heqZ rpx hsx).prod (heqZ rpy hsy))).prod
            (ComputableInPolyTime.bool_and.comp ((heqZ rpx hsx2).prod (heqZ rpy hsy2))))))
    have hanyS := ComputableInPolyTime.anyWith hsigCheck
      (hst_q.prod (hox_q.prod (hoy_q.prod (hpx_q.prod hpy_q))))
      (ComputableInPolyTime.range.comp hM_q)
    exact ComputableInPolyTime.bool_or.comp (hanyM.prod hanyS)
  have h4WW : ComputableInPolyTime
      (fun p : List BBMLayer × List Bool =>
        4 * bbmHardW (2 * p.2.length + 3) p.1.length * bbmHardW (2 * p.2.length + 3) p.1.length)
      encP encUnary :=
    (ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 4).prod hW)).prod
        hW)).of_enc_eq fun _ => congrArg encUnary rfl
  have hlist : ComputableInPolyTime
      (fun p : List BBMLayer × List Bool => bbmHardInitBits p.1 p.2)
      encP (encList encBool) := by
    have hmap := ComputableInPolyTime.mapWith hevalCell hctx
      (ComputableInPolyTime.range.comp h4WW)
    exact hmap.of_enc_eq fun p => congrArg (encList encBool) (by
      simp only [Function.comp_apply, evalCell, bbmHardInitBits_def])
  exact ((bits_encList_polyTime encBool).2.comp hlist).of_enc_eq fun p => by
    simp only [Function.comp_apply]

theorem computableInPolyTime_bbmReadOutput :
    ComputableInPolyTime bbmReadOutput encBits encBits := by
  have hreadW : ComputableInPolyTime bbmReadWidth encBits encUnary := by
    rw [show bbmReadWidth = _ from funext bbmReadWidth_def]
    fun_prop
  have hlist : ComputableInPolyTime bbmReadOutput encBits (encList encBool) := by
    rw [show bbmReadOutput = _ from funext bbmReadOutput_def]
    have _ := computableInPolyTime_bbmShiftOx
    have _ := computableInPolyTime_bbmShiftOy
    fun_prop
  exact (bits_encList_polyTime encBool).2.comp hlist

/-! ### Reusable Reduction Tuple and Theorem 14 (`thm:bbm-hardness`) -/

private theorem bitsOfBBMGrid_heq {W₁ W₂ : ℕ} (h1 : 0 < W₁) (h2 : 0 < W₂) (hW : W₁ = W₂)
    (cfg : BBMConfig) :
    bitsOfBBMGrid h1 h1 (restrictGrid W₁ W₁ cfg) =
      bitsOfBBMGrid h2 h2 (restrictGrid W₂ W₂ cfg) := by
  subst hW; rfl

/-- Polynomial-time reduction from an `iterRevCircuitProblem` input `w` to a BBM simulation tuple
`(W, steps, initBits)` with `0 < W`, even `steps`, and `initBits.length = 4 * W * W`. -/
def bbmHardReduceTuple (w : List Bool) : ℕ × ℕ × List Bool :=
  let D3 := Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)
  let p := D3.decode w
  let gs := decodeUnivRevCircuit p.1
  let n := p.2.1
  let x := p.2.2.take w.length
  if UnivRevCircuitWF x.length gs then
    let ls := bbmHardLayers x.length gs
    let M := 2 * x.length + 3
    let W := bbmHardW M ls.length
    (W, n * T_loop M ls.length, bbmHardInitBits ls x)
  else
    let ls : List BBMLayer := [.delayAll]
    let M := 2 * x.length + 3
    let W := bbmHardW M 1
    (W, 0, bbmHardInitBits ls x)

/-- `bbmHardReduceTuple` is computable in polynomial time. -/
theorem computableInPolyTime_bbmHardReduceTuple :
    ComputableInPolyTime bbmHardReduceTuple encBits
      (encPair encUnary (encPair encNat encBits)) := by
  let D3 := Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)
  have h3 := D3.computableInPolyTime
  have hgs := computableInPolyTime_decodeUnivRevCircuit.comp h3.fst'
  have hn := h3.snd'.fst'
  have hx := ComputableInPolyTime.bitsTakeWithInput h3.snd'.snd'
    ComputableInPolyTime.length_bits
  have hxlen : ComputableInPolyTime (fun w => ((D3.decode w).2.2.take w.length).length)
      encBits encUnary := ComputableInPolyTime.length_bits.comp hx
  have hwf := computableInPolyTime_univRevCircuitWF.comp
    ((ComputableInPolyTime.unary_to_binary.comp hxlen).prod hgs)
  have hls := computableInPolyTime_bbmHardLayers.comp (hxlen.prod hgs)
  have hM : ComputableInPolyTime
      (fun w => 2 * ((D3.decode w).2.2.take w.length).length + 3) encBits encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 2).prod hxlen)).prod (ComputableInPolyTime.const 3))
  have hL : ComputableInPolyTime
      (fun w => (bbmHardLayers ((D3.decode w).2.2.take w.length).length
        (decodeUnivRevCircuit (D3.decode w).1)).length) encBits encUnary :=
    (ComputableInPolyTime.length_list encBBMLayer).comp hls
  have hW : ComputableInPolyTime
      (fun w => bbmHardW (2 * ((D3.decode w).2.2.take w.length).length + 3)
        (bbmHardLayers ((D3.decode w).2.2.take w.length).length
          (decodeUnivRevCircuit (D3.decode w).1)).length)
      encBits encUnary :=
    (computableInPolyTime_bbmHardW.comp (hM.prod hL)).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  have hTloopU : ComputableInPolyTime
      (fun w => T_loop (2 * ((D3.decode w).2.2.take w.length).length + 3)
        (bbmHardLayers ((D3.decode w).2.2.take w.length).length
          (decodeUnivRevCircuit (D3.decode w).1)).length)
      encBits encUnary :=
    (computableInPolyTime_T_loop.comp (hM.prod hL)).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  have hTloop : ComputableInPolyTime
      (fun w => T_loop (2 * ((D3.decode w).2.2.take w.length).length + 3)
        (bbmHardLayers ((D3.decode w).2.2.take w.length).length
          (decodeUnivRevCircuit (D3.decode w).1)).length)
      encBits encNat :=
    (ComputableInPolyTime.unary_to_binary.comp hTloopU).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  have hsteps := ComputableInPolyTime.binary_mul.comp (hn.prod hTloop)
  have hinit := computableInPolyTime_bbmHardInitBits.comp (hls.prod hx)
  have htrue : ComputableInPolyTime
      (fun w =>
        let p := D3.decode w
        let gs := decodeUnivRevCircuit p.1
        let n := p.2.1
        let x := p.2.2.take w.length
        let ls := bbmHardLayers x.length gs
        let M := 2 * x.length + 3
        let W := bbmHardW M ls.length
        (W, n * T_loop M ls.length, bbmHardInitBits ls x))
      encBits (encPair encUnary (encPair encNat encBits)) :=
    (hW.prod (hsteps.prod hinit)).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  have hls0 : ComputableInPolyTime (fun _ : List Bool => ([BBMLayer.delayAll] : List BBMLayer))
      encBits (encList encBBMLayer) := ComputableInPolyTime.const [BBMLayer.delayAll]
  have hW0 : ComputableInPolyTime
      (fun w => bbmHardW (2 * ((D3.decode w).2.2.take w.length).length + 3) 1)
      encBits encUnary :=
    (computableInPolyTime_bbmHardW.comp
      (hM.prod (ComputableInPolyTime.const 1))).of_enc_eq fun _ => by
        simp only [Function.comp_apply]
  have hinit0 := computableInPolyTime_bbmHardInitBits.comp (hls0.prod hx)
  have hfalse : ComputableInPolyTime
      (fun w =>
        let p := D3.decode w
        let x := p.2.2.take w.length
        let M := 2 * x.length + 3
        let W := bbmHardW M 1
        (W, 0, bbmHardInitBits [BBMLayer.delayAll] x))
      encBits (encPair encUnary (encPair encNat encBits)) :=
    (hW0.prod ((ComputableInPolyTime.const (encOut := encNat) 0).prod hinit0)).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  exact (ComputableInPolyTime.ite hwf htrue hfalse).of_enc_eq fun w =>
    congrArg (encPair encUnary (encPair encNat encBits)) (by unfold bbmHardReduceTuple; rfl)

/-- Semantic correctness of `bbmHardReduceTuple`: for every `w`, it produces a confined BBM
configuration on a `2W × 2W` grid (`0 < W`) with even step count whose final grid decodes via
`bbmReadOutput` to `iterRevCircuitProblem w`. -/
theorem bbmHardReduceTuple_spec (w : List Bool) :
    let t := bbmHardReduceTuple w
    ∃ (hW : 0 < t.1) (cfg : BBMConfig),
      t.2.1 % 2 = 0 ∧
      t.2.2 = bitsOfBBMGrid hW hW (restrictGrid t.1 t.1 cfg) ∧
      (∀ j < t.2.1, ConfinedIn t.1 t.1 (bbmRun j cfg)) ∧
      bbmReadOutput (bitsOfBBMGrid hW hW (restrictGrid t.1 t.1 (bbmRun t.2.1 cfg))) =
        iterRevCircuitProblem w := by
  let D3 := Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.bits)
  dsimp only
  simp only [iterRevCircuitProblem_def]
  set p := D3.decode w
  set gs := decodeUnivRevCircuit p.1
  set n := p.2.1
  set x := p.2.2.take w.length
  by_cases hwf : UnivRevCircuitWF x.length gs = true
  · have hclamp : bbmHardLayers x.length gs = compileCircuit gs := by
      simp only [bbmHardLayers_def]; rw [map_clampGate_of_wf hwf]
    set ls := compileCircuit gs
    set M := 2 * x.length + 3
    set W := bbmHardW M ls.length
    have ht : bbmHardReduceTuple w = (W, n * T_loop M ls.length, bbmHardInitBits ls x) := by
      change (if UnivRevCircuitWF x.length gs = true then
        let ls' := bbmHardLayers x.length gs
        let M' := 2 * x.length + 3
        let W' := bbmHardW M' ls'.length
        (W', n * T_loop M' ls'.length, bbmHardInitBits ls' x)
      else _) = _
      simp only [hwf, ↓reduceIte, hclamp, ls, M, W]
    rw [ht]
    dsimp only
    simp only [hwf, ↓reduceIte]
    have hW := bbmHardW_pos M ls.length
    have hspec := bbmHardConfig_spec gs x n hwf
    refine ⟨hW, bbmHardConfig ls x, ?_, bbmHardInitBits_eq ls x, hspec.2, ?_⟩
    · have hTeven : T_loop M ls.length % 2 = 0 := by
        simp only [T_loop_def, T_tile_def, T_return_def]; omega
      rw [Nat.mul_mod, hTeven, mul_zero, Nat.zero_mod]
    · rw [hspec.1]
      have hspec0 := compileCircuit_spec gs x hwf
      have hcomp := compileCircuit_iter gs x hwf
      have hlen_n : ((evalRevCircuit gs)^[n] x).length = x.length :=
        length_iterate_of_len_eq (length_evalRevCircuit gs) n x
      have hvalid_n : layersValid (2 * ((evalRevCircuit gs)^[n] x).length + 3) ls
          (dualRailEncode ((evalRevCircuit gs)^[n] x)) := by
        rw [hlen_n, ← (hcomp n).1]
        exact (hcomp n).2
      have hread := bbmHard_readout ls hspec0.1 ((evalRevCircuit gs)^[n] x) hvalid_n
      have hW_eq : W = bbmHardW (2 * ((evalRevCircuit gs)^[n] x).length + 3) ls.length := by
        dsimp only [W, M]; rw [hlen_n]
      rw [bitsOfBBMGrid_heq hW
        (bbmHardW_pos (2 * ((evalRevCircuit gs)^[n] x).length + 3) ls.length) hW_eq]
      exact hread
  · have hwff : UnivRevCircuitWF x.length gs = false := Bool.eq_false_iff.mpr hwf
    set M := 2 * x.length + 3
    set W := bbmHardW M 1
    have ht : bbmHardReduceTuple w = (W, 0, bbmHardInitBits [BBMLayer.delayAll] x) := by
      change (if UnivRevCircuitWF x.length gs = true then _ else
        let ls' : List BBMLayer := [.delayAll]
        let M' := 2 * x.length + 3
        let W' := bbmHardW M' 1
        (W', 0, bbmHardInitBits ls' x)) = _
      simp only [hwff, Bool.false_eq_true, ↓reduceIte, M, W]
    rw [ht]
    dsimp only
    simp only [hwff, Bool.false_eq_true, ↓reduceIte]
    have hW := bbmHardW_pos M 1
    refine ⟨hW, bbmHardConfig [.delayAll] x, trivial, bbmHardInitBits_eq [.delayAll] x,
      fun j hj => (Nat.not_lt_zero j hj).elim, ?_⟩
    simp only [bbmRun_def]
    have hvalid0 : layersValid M [BBMLayer.delayAll] (dualRailEncode x) := by
      simp [layersValid_nil, layersValid_cons, layerValid_def, layerEval_def, M]
    exact bbmHard_readout [BBMLayer.delayAll] (by decide) x hvalid0

/-- **Theorem 14 (`thm:bbm-hardness`)**: Iterating the Margolus billiard-ball cellular automaton
(`bbmProblem`) is complete for `IB_canon` under both polynomial-time functional many-one reductions
and polynomial-time functional Turing reductions. -/
public theorem thm_bbm_hardness :
    bbmProblem ∈ IB_canon ∧
    (∀ F ∈ IB_canon, PolyTimeManyOneFuncRed F bbmProblem) ∧
    (∀ F ∈ IB_canon, PolyTimeTuringFuncRed F bbmProblem) := by
  have hred : PolyTimeManyOneFuncRed iterRevCircuitProblem bbmProblem := by
    let r₂ (w : List Bool) : List Bool :=
      let t := bbmHardReduceTuple w
      encBBMInstance (t.1, t.1, t.2.1, t.2.2)
    have hr₂_pt : ComputableInPolyTime r₂ encBits encBits := by
      have ht := computableInPolyTime_bbmHardReduceTuple
      exact ((ComputableInPolyTime.of_eq (f := encBBMInstance) (encOut := encBits)
        fun _ => rfl).comp (ht.fst'.prod (ht.fst'.prod (ht.snd'.fst'.prod ht.snd'.snd')))).of_enc_eq
        fun _ => by simp only [Function.comp_apply, r₂]
    refine ⟨bbmReadOutput, r₂, computableInPolyTime_bbmReadOutput, hr₂_pt, fun w => ?_⟩
    obtain ⟨hW, cfg, _, hbits, hconf, hread⟩ := bbmHardReduceTuple_spec w
    dsimp only [r₂]
    set t := bbmHardReduceTuple w
    rw [hbits, bbmProblem_enc t.1 t.1 t.2.1 _ hW hW (length_bitsOfBBMGrid hW hW _),
      bbmBitsRun_eq_grid hW hW,
      bbmGridRun_eq_infinite_of_confined hW hW t.2.1 cfg hconf, hread]
  have hm_hard : ∀ F ∈ IB_canon, PolyTimeManyOneFuncRed F bbmProblem :=
    fun F hF => (obs_circuit_completeness.2.1 F hF).trans hred
  have ht_hard : ∀ F ∈ IB_canon, PolyTimeTuringFuncRed F bbmProblem := by
    intro F hF
    refine PolyTimeTuringFuncRed.of_manyOne_of_len_le ?_ (hm_hard F hF)
    intro w
    dsimp only [bbmProblem_def]
    split_ifs with h
    · rw [bbmBitsRun_def, length_bbmBitsRunFrom _ _ _ _ _ h.2.2.1, ← h.2.2.1]
      exact h.2.2.2
    · exact Nat.zero_le _
  exact ⟨bbmProblem_mem_IB, hm_hard, ht_hard⟩

end Papers.arxiv_2112_11607
