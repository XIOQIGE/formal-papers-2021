module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikito Nanashima, "On Basing
   Auxiliary-Input Cryptography on NP-Hardness via Nonadaptive Black-Box Reductions",
   lipics-itcs-2021-29, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.29. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_29.ProtocolCompleteness
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Collapse
import CslibFrontier.Computability.Complexity.Classes.IP.Games.GoldwasserSipser
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness and PH Collapse (Theorem 4)

This module proves soundness of the 4-message private-coin interactive proof (`proto_soundness`)
and combines it with `proto_completeness`, Goldwasser–Sipser (`IPGameClass_subset_AM`), and
Boppana–Håstad–Zachos (`PH_eq_SigmaP_two_of_coNP_subset_AM`) to establish Theorem 4:

* `proto_soundness`: on `x ∈ L`, any prover `P_prov` is accepted on at most `1/3` of private coins.
* `compl_mem_IPGameClass` and `compl_mem_AM`: `Lᶜ ∈ AM`.
* `theorem_4`: if an `NP`-hard language `L` has a nonadaptive black-box reduction to
  distinguishing an auxiliary-input stretching function `G`, then `PH = Σ₂`.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Finset Cslib Cslib.Complexity Cslib.BitString Cslib.BitString.LinearHash
open Cslib.Probability Turing.MultiTapeTM

section Soundness

variable (G : AuxInputFunction)
variable (R₀ : NonadaptiveOraclePPT (List Bool) Bool encBits encBool)
variable (q₀ : Polynomial ℕ)

private noncomputable def sndZ (x : List Bool)
    (W : BitString ((paramsOf R₀ q₀).TPoly.eval x.length * (paramsOf R₀ q₀).D x.length))
    (i : Fin ((paramsOf R₀ q₀).TPoly.eval x.length)) : Option (List Bool) :=
  emit R₀ q₀ x (List.ofFn (BitString.block W i))

private noncomputable def sndM1 (x : List Bool)
    (cu : BitString ((paramsOf R₀ q₀).lenU.eval x.length))
    (cr : BitString ((paramsOf R₀ q₀).lenR.eval x.length))
    (z : Fin ((paramsOf R₀ q₀).TPoly.eval x.length) → Option (List Bool)) : List Bool :=
  let P := paramsOf R₀ q₀
  let N := x.length
  let T := P.TPoly.eval N
  List.ofFn cu ++ List.ofFn cr ++
    ((List.range T).map fun i =>
      encodeOptBits (q₀.eval N) (if h : i < T then z ⟨i, h⟩ else none)).flatten

private noncomputable def sndM2 (x : List Bool) (P_prov : ℕ → List Bool → List Bool)
    (cu : BitString ((paramsOf R₀ q₀).lenU.eval x.length))
    (cr : BitString ((paramsOf R₀ q₀).lenR.eval x.length))
    (z : Fin ((paramsOf R₀ q₀).TPoly.eval x.length) → Option (List Bool)) : List Bool :=
  List.ofFn (BitString.ofList ((paramsOf R₀ q₀).msg2Len.eval x.length)
    (P_prov 1 (sndM1 R₀ q₀ x cu cr z)))

private noncomputable def sndMHash (x : List Bool) (P_prov : ℕ → List Bool → List Bool)
    (cu : BitString ((paramsOf R₀ q₀).lenU.eval x.length))
    (cr : BitString ((paramsOf R₀ q₀).lenR.eval x.length))
    (z : Fin ((paramsOf R₀ q₀).TPoly.eval x.length) → Option (List Bool)) : ℕ :=
  computeMhash R₀ q₀ x.length (sndM2 R₀ q₀ x P_prov cu cr z)

private noncomputable def sndM3 (N : ℕ)
    (cslb : BitString ((paramsOf R₀ q₀).lenSLB.eval N))
    (chash : BitString ((paramsOf R₀ q₀).lenHash.eval N)) (hVal : List Bool) : List Bool :=
  List.ofFn cslb ++ List.ofFn chash ++ listRow ((paramsOf R₀ q₀).MubPoly.eval N) 0 hVal

private noncomputable def sndWclaim (x : List Bool) (P_prov : ℕ → List Bool → List Bool)
    (cu : BitString ((paramsOf R₀ q₀).lenU.eval x.length))
    (cr : BitString ((paramsOf R₀ q₀).lenR.eval x.length))
    (z : Fin ((paramsOf R₀ q₀).TPoly.eval x.length) → Option (List Bool))
    (cslb : BitString ((paramsOf R₀ q₀).lenSLB.eval x.length))
    (chash : BitString ((paramsOf R₀ q₀).lenHash.eval x.length)) (hVal : List Bool) : List Bool :=
  let P := paramsOf R₀ q₀
  let N := x.length
  let m₁ := sndM1 R₀ q₀ x cu cr z
  let m₂ := sndM2 R₀ q₀ x P_prov cu cr z
  let m₃ := sndM3 R₀ q₀ N cslb chash hVal
  let m₄ := List.ofFn (BitString.ofList (P.msg4Len.eval N) (P_prov 3 (m₁ ++ m₂ ++ m₃)))
  (m₄.drop (P.numSLBPoly.eval N * P.slbWitSlotPoly.eval N)).take (P.TPoly.eval N * P.D N)

private def sndBadSlot (x : List Bool) (P_prov : ℕ → List Bool → List Bool)
    (cu : BitString ((paramsOf R₀ q₀).lenU.eval x.length))
    (cr : BitString ((paramsOf R₀ q₀).lenR.eval x.length))
    (cw : BitString ((paramsOf R₀ q₀).lenW.eval x.length))
    (slot : Fin ((paramsOf R₀ q₀).numSLBPoly.eval x.length))
    (sBlk : BitString ((paramsOf R₀ q₀).slbSeedSlotPoly.eval x.length)) : Prop :=
  let P := paramsOf R₀ q₀
  let N := x.length
  let S := P.SPoly.eval N
  let qNum := P.qNumPoly.eval N
  let T := P.TPoly.eval N
  let m := P.mPoly.eval N
  let D := P.D N
  let u := extractU R₀ q₀ N (List.ofFn cu)
  if slot.val < S * qNum then
    let s := slot.val / qNum
    let j := slot.val % qNum
    match queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s (List.ofFn cr)) j with
    | none => False
    | some y =>
      match findK G y with
      | none => False
      | some k =>
        isLight G R₀ q₀ x u y ∧
        0 < (P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k) ∧
        ∃ wits : List Bool,
          slbPowerAmplified (P.RSlb N) m D
            ((P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k))
            (P.seedStridePoly.eval N) (P.witStridePoly.eval N)
            (fun w => decide (emit R₀ q₀ x w = some y)) (List.ofFn sBlk) wits = true
  else
    ∃ ht : slot.val - S * qNum < T,
      let z := sndZ R₀ q₀ x (BitString.ofList (T * D) (List.ofFn cw))
      let b_t := decodeBt R₀ q₀ N (sndM2 R₀ q₀ x P_prov cu cr z) (slot.val - S * qNum)
      0 < b_t ∧ 4 * cnt R₀ q₀ x (z ⟨slot.val - S * qNum, ht⟩) ^ (5 * m) ≤ 2 ^ (5 * b_t - 2) ∧
      ∃ wits : List Bool,
        slbPowerAmplified (P.RSlb N) (5 * m) D (5 * b_t - 2) (P.seedStridePoly.eval N)
          (P.witStridePoly.eval N)
          (fun w => decide (emit R₀ q₀ x w = z ⟨slot.val - S * qNum, ht⟩))
          (List.ofFn sBlk) wits = true

private def sndBadHashW (x : List Bool) (P_prov : ℕ → List Bool → List Bool)
    (cu : BitString ((paramsOf R₀ q₀).lenU.eval x.length))
    (cr : BitString ((paramsOf R₀ q₀).lenR.eval x.length))
    (cslb : BitString ((paramsOf R₀ q₀).lenSLB.eval x.length))
    (chash : BitString ((paramsOf R₀ q₀).lenHash.eval x.length))
    (W : BitString ((paramsOf R₀ q₀).TPoly.eval x.length * (paramsOf R₀ q₀).D x.length)) : Prop :=
  let z := sndZ R₀ q₀ x W
  let Mh := sndMHash R₀ q₀ x P_prov cu cr z
  1024 * 2 ^ Mh ≤ #(fiberOmega R₀ q₀ x z) ∧
  sndWclaim R₀ q₀ x P_prov cu cr z cslb chash
    (wordAffineHash Mh (List.ofFn chash) (List.ofFn W)) = List.ofFn W

private theorem card_sndBadSLB_le (x : List Bool) (P_prov : ℕ → List Bool → List Bool)
    (cu : BitString ((paramsOf R₀ q₀).lenU.eval x.length))
    (cr : BitString ((paramsOf R₀ q₀).lenR.eval x.length))
    (cw : BitString ((paramsOf R₀ q₀).lenW.eval x.length)) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let _ := Classical.decPred fun cslb : BitString (P.lenSLB.eval N) =>
      ∃ slot : Fin (P.numSLBPoly.eval N),
        sndBadSlot G R₀ q₀ x P_prov cu cr cw slot (slbBlock R₀ q₀ N cslb slot)
    1000 * #{cslb : BitString (P.lenSLB.eval N) |
        ∃ slot : Fin (P.numSLBPoly.eval N),
          sndBadSlot G R₀ q₀ x P_prov cu cr cw slot (slbBlock R₀ q₀ N cslb slot)} ≤
      2 ^ P.lenSLB.eval N := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀
  let N := x.length
  let S := P.SPoly.eval N
  let qNum := P.qNumPoly.eval N
  let T := P.TPoly.eval N
  let m := P.mPoly.eval N
  let D := P.D N
  let u := extractU R₀ q₀ N (List.ofFn cu)
  convert card_union_slb_slots_le R₀ q₀ N (sndBadSlot G R₀ q₀ x P_prov cu cr cw) fun slot => ?_
  by_cases h1 : slot.val < S * qNum
  · cases hq : queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) (slot.val / qNum) (List.ofFn cr))
        (slot.val % qNum) with
    | none =>
      have hemp : #{sBlk : BitString (P.slbSeedSlotPoly.eval N) |
          sndBadSlot G R₀ q₀ x P_prov cu cr cw slot sBlk} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro sBlk _ h; unfold sndBadSlot at h
        dsimp only [P, N, S, qNum] at h1 hq
        simp only [h1, ↓reduceIte, hq] at h
      rw [hemp]; simp
    | some y =>
      cases hfk : findK G y with
      | none =>
        have hemp : #{sBlk : BitString (P.slbSeedSlotPoly.eval N) |
            sndBadSlot G R₀ q₀ x P_prov cu cr cw slot sBlk} = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro sBlk _ h; unfold sndBadSlot at h
          dsimp only [P, N, S, qNum] at h1 hq
          simp only [h1, ↓reduceIte, hq, hfk] at h
        rw [hemp]; simp
      | some k =>
        by_cases hL : isLight G R₀ q₀ x u y
        · by_cases hpos : 0 < (P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k)
          · have hlt : m * (P.bK N + P.bB N + hsgInputLen G k) <
                P.theta N u + m * D + 4 := by omega
            have hS := slb_soundness_of_light G R₀ q₀ x hL hfk hlt
            have hhh := P.hExp1_le_Hmax N u (m * (P.bK N + P.bB N + hsgInputLen G k))
              (extractU_lt_K R₀ q₀ N _)
            have hhk := P.witStride_ge_m N
            have hcard_eq : #(univ.filter fun w : BitString D =>
                decide (emit R₀ q₀ x (List.ofFn w) = some y) = true) = cnt R₀ q₀ x (some y) := by
              rw [cnt_eq]; simp only [decide_eq_true_eq]; congr 1
            have hS' : 4 * (#(univ.filter fun w : BitString D =>
                decide (emit R₀ q₀ x (List.ofFn w) = some y) = true)) ^ m ≤
                2 ^ ((P.theta N u + m * D + 4) -
                  m * (P.bK N + P.bB N + hsgInputLen G k)) := by
              rw [hcard_eq]; exact hS
            have hfilt : #{sBlk : BitString (P.slbSeedSlotPoly.eval N) |
                sndBadSlot G R₀ q₀ x P_prov cu cr cw slot sBlk} =
              #{sBlk : BitString (P.slbSeedSlotPoly.eval N) |
                ∃ wits : List Bool,
                  slbPowerAmplified (P.RSlb N) m D
                    ((P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k))
                    (P.seedStridePoly.eval N) (P.witStridePoly.eval N)
                    (fun w => decide (emit R₀ q₀ x w = some y))
                    (List.ofFn sBlk) wits = true} := by
              congr 1; ext sBlk; simp only [mem_filter, mem_univ, true_and]
              unfold sndBadSlot
              dsimp only [P, N, S, qNum, m, D, u] at h1 hq hL hpos ⊢
              simp only [h1, ↓reduceIte, hq, hfk, hL, hpos, true_and]
            rw [hfilt]
            convert card_slot_slb_soundness_le R₀ q₀ N m
              ((P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k)) hpos hhh hhk
              (fun w => decide (emit R₀ q₀ x w = some y)) hS'
          · have hemp : #{sBlk : BitString (P.slbSeedSlotPoly.eval N) |
                sndBadSlot G R₀ q₀ x P_prov cu cr cw slot sBlk} = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              intro sBlk _ h; unfold sndBadSlot at h
              dsimp only [P, N, S, qNum, m, D, u] at h1 hq hpos
              simp only [h1, ↓reduceIte, hq, hfk] at h; exact hpos h.2.1
            rw [hemp]; simp
        · have hemp : #{sBlk : BitString (P.slbSeedSlotPoly.eval N) |
              sndBadSlot G R₀ q₀ x P_prov cu cr cw slot sBlk} = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            intro sBlk _ h; unfold sndBadSlot at h
            dsimp only [P, N, S, qNum, u] at h1 hq hL
            simp only [h1, ↓reduceIte, hq, hfk] at h; exact hL h.1
          rw [hemp]; simp
  · by_cases ht : slot.val - S * qNum < T
    · let tFin : Fin T := ⟨slot.val - S * qNum, ht⟩
      let z := sndZ R₀ q₀ x (BitString.ofList (T * D) (List.ofFn cw))
      let b_t := decodeBt R₀ q₀ N (sndM2 R₀ q₀ x P_prov cu cr z) tFin.val
      by_cases hcond : 0 < b_t ∧ 4 * cnt R₀ q₀ x (z tFin) ^ (5 * m) ≤ 2 ^ (5 * b_t - 2)
      · have hbt_le : b_t ≤ m * D := Nat.min_le_left _ _
        have h5pos : 0 < 5 * b_t - 2 := by omega
        have hhh := P.hExp2_le_Hmax N b_t hbt_le
        have hhk := P.witStride_ge_5m N
        have hcard_eq : #(univ.filter fun w : BitString D =>
            decide (emit R₀ q₀ x (List.ofFn w) = z tFin) = true) = cnt R₀ q₀ x (z tFin) := by
          rw [cnt_eq]; simp only [decide_eq_true_eq]; congr 1
        have hS' : 4 * (#(univ.filter fun w : BitString D =>
            decide (emit R₀ q₀ x (List.ofFn w) = z tFin) = true)) ^ (5 * m) ≤
            2 ^ (5 * b_t - 2) := by
          rw [hcard_eq]; exact hcond.2
        have hfilt : #{sBlk : BitString (P.slbSeedSlotPoly.eval N) |
            sndBadSlot G R₀ q₀ x P_prov cu cr cw slot sBlk} =
          #{sBlk : BitString (P.slbSeedSlotPoly.eval N) |
            ∃ wits : List Bool,
              slbPowerAmplified (P.RSlb N) (5 * m) D (5 * b_t - 2) (P.seedStridePoly.eval N)
                (P.witStridePoly.eval N) (fun w => decide (emit R₀ q₀ x w = z tFin))
                (List.ofFn sBlk) wits = true} := by
          congr 1; ext sBlk; simp only [mem_filter, mem_univ, true_and]
          unfold sndBadSlot
          dsimp only [P, N, S, qNum, T, m, D, tFin, z, b_t] at h1 hcond ⊢
          simp only [h1, ↓reduceIte]
          exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨ht, hcond.1, hcond.2, h⟩⟩
        rw [hfilt]
        convert card_slot_slb_soundness_le R₀ q₀ N (5 * m) (5 * b_t - 2) h5pos hhh hhk
          (fun w => decide (emit R₀ q₀ x w = z tFin)) hS'
      · have hemp : #{sBlk : BitString (P.slbSeedSlotPoly.eval N) |
            sndBadSlot G R₀ q₀ x P_prov cu cr cw slot sBlk} = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro sBlk _ h; unfold sndBadSlot at h
          dsimp only [P, N, S, qNum, T, m, D] at h1 ht hcond
          simp only [h1, ↓reduceIte] at h
          obtain ⟨_, hb1, hb2, _⟩ := h; exact hcond ⟨hb1, hb2⟩
        rw [hemp]; simp
    · have hemp : #{sBlk : BitString (P.slbSeedSlotPoly.eval N) |
          sndBadSlot G R₀ q₀ x P_prov cu cr cw slot sBlk} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro sBlk _ h; unfold sndBadSlot at h
        dsimp only [P, N, S, qNum, T] at h1 ht
        simp only [h1, ↓reduceIte] at h
        obtain ⟨ht', _⟩ := h; exact ht ht'
      rw [hemp]; simp

private theorem card_sndBadHash_le (x : List Bool) (P_prov : ℕ → List Bool → List Bool)
    (cu : BitString ((paramsOf R₀ q₀).lenU.eval x.length))
    (cr : BitString ((paramsOf R₀ q₀).lenR.eval x.length))
    (cslb : BitString ((paramsOf R₀ q₀).lenSLB.eval x.length))
    (chash : BitString ((paramsOf R₀ q₀).lenHash.eval x.length)) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let _ := Classical.decPred fun cw : BitString (P.lenW.eval N) =>
      sndBadHashW R₀ q₀ x P_prov cu cr cslb chash
        (BitString.ofList (P.TPoly.eval N * P.D N) (List.ofFn cw))
    1024 * #{cw : BitString (P.lenW.eval N) |
        sndBadHashW R₀ q₀ x P_prov cu cr cslb chash
          (BitString.ofList (P.TPoly.eval N * P.D N) (List.ofFn cw))} ≤
      2 ^ P.lenW.eval N := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀
  let N := x.length
  let T := P.TPoly.eval N
  let D := P.D N
  have hstep := card_filter_secretW R₀ q₀ N (sndBadHashW R₀ q₀ x P_prov cu cr cslb chash)
  have hle : T * D ≤ P.lenW.eval N := by
    simp only [CollapseParams.lenW_eq, Polynomial.eval_mul]
    exact Nat.mul_le_mul_left _ (P.D_le_DPoly N)
  have hpowW : 2 ^ P.lenW.eval N = 2 ^ (P.lenW.eval N - T * D) * 2 ^ (T * D) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  let Zimg : Finset (Fin T → Option (List Bool)) := univ.image (sndZ R₀ q₀ x)
  have hpart_bad : #{W : BitString (T * D) | sndBadHashW R₀ q₀ x P_prov cu cr cslb chash W} ≤
      ∑ z ∈ Zimg, #{W ∈ fiberOmega R₀ q₀ x z | sndBadHashW R₀ q₀ x P_prov cu cr cslb chash W} := by
    calc #{W : BitString (T * D) | sndBadHashW R₀ q₀ x P_prov cu cr cslb chash W}
        ≤ #(Zimg.biUnion fun z =>
            (fiberOmega R₀ q₀ x z).filter (sndBadHashW R₀ q₀ x P_prov cu cr cslb chash)) := by
          refine card_le_card fun W hW => ?_
          rw [mem_filter] at hW
          refine mem_biUnion.mpr ⟨sndZ R₀ q₀ x W, mem_image_of_mem (sndZ R₀ q₀ x) (mem_univ W),
            mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩, hW.2⟩⟩
      _ ≤ _ := card_biUnion_le
  have hpart_all : ∑ z ∈ Zimg, #(fiberOmega R₀ q₀ x z) = 2 ^ (T * D) := by
    have hdisj : (Zimg : Set (Fin T → Option (List Bool))).PairwiseDisjoint
        (fiberOmega R₀ q₀ x) := by
      intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro W h1 h2
      simp only [fiberOmega_eq, mem_filter] at h1 h2
      exact hne (funext fun i => (h1.2 i).symm.trans (h2.2 i))
    rw [← card_biUnion hdisj]
    have huniv : Zimg.biUnion (fiberOmega R₀ q₀ x) = univ := by
      ext W
      simp only [mem_biUnion, mem_univ, iff_true]
      exact ⟨sndZ R₀ q₀ x W, mem_image_of_mem (sndZ R₀ q₀ x) (mem_univ W),
        mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩⟩
    rw [huniv, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hfiber_le : ∀ z ∈ Zimg,
      1024 * #{W ∈ fiberOmega R₀ q₀ x z | sndBadHashW R₀ q₀ x P_prov cu cr cslb chash W} ≤
        #(fiberOmega R₀ q₀ x z) := by
    intro z _
    let Mh := sndMHash R₀ q₀ x P_prov cu cr z
    by_cases hbig : 1024 * 2 ^ Mh ≤ #(fiberOmega R₀ q₀ x z)
    · let hmap : BitString (T * D) → BitString Mh := fun W =>
        LinearHash.affineHash (unpackAffineSeed Mh (T * D) (List.ofFn chash)) W
      let recov : BitString Mh → BitString (T * D) := fun hVal =>
        BitString.ofList (T * D) (sndWclaim R₀ q₀ x P_prov cu cr z cslb chash (List.ofFn hVal))
      have hrec := productHash_recover_card_le (fiberOmega R₀ q₀ x z) hmap recov
      have hsub : #{W ∈ fiberOmega R₀ q₀ x z | sndBadHashW R₀ q₀ x P_prov cu cr cslb chash W} ≤
          #{W ∈ fiberOmega R₀ q₀ x z | recov (hmap W) = W} := by
        refine card_le_card fun W hW => ?_
        rw [mem_filter] at hW ⊢
        refine ⟨hW.1, ?_⟩
        have hzW : sndZ R₀ q₀ x W = z := funext fun i => (mem_filter.mp hW.1).2 i
        have hclaim := hW.2.2
        change (sndWclaim _ _ _ _ _ _ (sndZ R₀ q₀ x W) _ _ _) = _ at hclaim
        rw [hzW] at hclaim
        dsimp only [recov, hmap]
        rw [← wordAffineHash_eq_ofFn, hclaim, BitString.ofList_ofFn]
      exact (Nat.mul_le_mul_left 1024 hsub).trans ((Nat.mul_le_mul_left 1024 hrec).trans hbig)
    · have hemp : #{W ∈ fiberOmega R₀ q₀ x z |
          sndBadHashW R₀ q₀ x P_prov cu cr cslb chash W} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro W hW hbad
        have hzW : sndZ R₀ q₀ x W = z := funext fun i => (mem_filter.mp hW).2 i
        have h1 := hbad.1
        change 1024 * 2 ^ sndMHash _ _ _ _ _ _ (sndZ R₀ q₀ x W) ≤ _ at h1
        rw [hzW] at h1
        exact hbig h1
      rw [hemp]; simp
  have h1024_W : 1024 * #{W : BitString (T * D) |
      sndBadHashW R₀ q₀ x P_prov cu cr cslb chash W} ≤ 2 ^ (T * D) := by
    calc 1024 * #{W : BitString (T * D) | sndBadHashW R₀ q₀ x P_prov cu cr cslb chash W}
        ≤ 1024 * ∑ z ∈ Zimg,
            #{W ∈ fiberOmega R₀ q₀ x z | sndBadHashW R₀ q₀ x P_prov cu cr cslb chash W} :=
          Nat.mul_le_mul_left 1024 hpart_bad
      _ = ∑ z ∈ Zimg,
            1024 * #{W ∈ fiberOmega R₀ q₀ x z | sndBadHashW R₀ q₀ x P_prov cu cr cslb chash W} :=
          mul_sum _ _ _
      _ ≤ ∑ z ∈ Zimg, #(fiberOmega R₀ q₀ x z) := sum_le_sum hfiber_le
      _ = 2 ^ (T * D) := hpart_all
  have hres : 1024 * #{cw : BitString (P.lenW.eval N) |
        sndBadHashW R₀ q₀ x P_prov cu cr cslb chash
          (BitString.ofList (T * D) (List.ofFn cw))} ≤ 2 ^ P.lenW.eval N := by
    rw [show #{cw : BitString (P.lenW.eval N) |
        sndBadHashW R₀ q₀ x P_prov cu cr cslb chash
          (BitString.ofList (T * D) (List.ofFn cw))} =
        2 ^ (P.lenW.eval N - T * D) *
          #{W : BitString (T * D) | sndBadHashW R₀ q₀ x P_prov cu cr cslb chash W} by convert hstep,
      hpowW]
    calc 1024 * (2 ^ (P.lenW.eval N - T * D) * _)
        = 2 ^ (P.lenW.eval N - T * D) * (1024 * _) := by ring
      _ ≤ 2 ^ (P.lenW.eval N - T * D) * 2 ^ (T * D) := Nat.mul_le_mul_left _ h1024_W
  convert hres

/-- Deterministic rejection against any prover on a coin tuple outside the 7 bad events. -/
private theorem soundness_reject_of_good
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length)
    (x : List Bool) (P_prov : ℕ → List Bool → List Bool)
    (c : BitString ((paramsOf R₀ q₀).protoRho.eval x.length))
    (hE1 : ¬ (((paramsOf R₀ q₀).SPoly.eval x.length : ℕ) : ℝ) / 100 ≤
      |(∑ s : Fin ((paramsOf R₀ q₀).SPoly.eval x.length),
          (heavyCountR G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))
            (runBlock R₀ q₀ x.length (coinEquiv (paramsOf R₀ q₀) x.length c).2.1 s) : ℝ)) -
        (((paramsOf R₀ q₀).SPoly.eval x.length : ℕ) : ℝ) *
          (((paramsOf R₀ q₀).Qpow x.length : ℕ) : ℝ) *
          pHeavy G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))|)
    (hE2 : ¬ (paramsOf R₀ q₀).SPoly.eval x.length ≤ 100 *
      ∑ s : Fin ((paramsOf R₀ q₀).SPoly.eval x.length),
        grayCountR G R₀ q₀ x
          (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))
          (runBlock R₀ q₀ x.length (coinEquiv (paramsOf R₀ q₀) x.length c).2.1 s))
    (hE3 : ¬ (((paramsOf R₀ q₀).TPoly.eval x.length : ℕ) : ℝ) /
        (((paramsOf R₀ q₀).deltaInvPoly.eval x.length : ℕ) : ℝ) ≤
      |(∑ i : Fin ((paramsOf R₀ q₀).TPoly.eval x.length),
          (heavyIndW G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))
            (secretWtBit R₀ q₀ x.length (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1 i) : ℝ)) -
        (((paramsOf R₀ q₀).TPoly.eval x.length : ℕ) : ℝ) *
          pHeavy G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))|)
    (hE4 : ¬ 3 * (paramsOf R₀ q₀).SPoly.eval x.length ≤ 100 *
      #{s : Fin ((paramsOf R₀ q₀).SPoly.eval x.length) |
        ampEvalDet R₀
          (hlOracle G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1)))
          x (List.ofFn (runBlock R₀ q₀ x.length
            (coinEquiv (paramsOf R₀ q₀) x.length c).2.1 s)) ≠ true})
    (hSLB : ¬ ∃ slot : Fin ((paramsOf R₀ q₀).numSLBPoly.eval x.length),
      sndBadSlot G R₀ q₀ x P_prov (coinEquiv (paramsOf R₀ q₀) x.length c).1
        (coinEquiv (paramsOf R₀ q₀) x.length c).2.1 (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1
        slot (slbBlock R₀ q₀ x.length (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.2.1 slot))
    (hHash : ¬ sndBadHashW R₀ q₀ x P_prov
      (coinEquiv (paramsOf R₀ q₀) x.length c).1 (coinEquiv (paramsOf R₀ q₀) x.length c).2.1
      (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.2.1
      (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.2.2
      (BitString.ofList ((paramsOf R₀ q₀).TPoly.eval x.length * (paramsOf R₀ q₀).D x.length)
        (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1))) :
    protoDec G R₀ q₀ (x, List.ofFn c,
      IPGame.run (fun j p => protoMsg R₀ q₀ (x, List.ofFn c, j, p)) P_prov
        (IPGame.evalShape (paramsOf R₀ q₀).protoShape x.length) 0 []) = false := by
  classical
  by_contra hne
  have hacc : protoDec G R₀ q₀ (x, List.ofFn c,
      IPGame.run (fun j p => protoMsg R₀ q₀ (x, List.ofFn c, j, p)) P_prov
        (IPGame.evalShape (paramsOf R₀ q₀).protoShape x.length) 0 []) = true :=
    Bool.eq_true_of_not_eq_false hne
  let P := paramsOf R₀ q₀
  let N := x.length
  let S := P.SPoly.eval N
  let qNum := P.qNumPoly.eval N
  let T := P.TPoly.eval N
  let m := P.mPoly.eval N
  let D := P.D N
  let dI := P.deltaInvPoly.eval N
  let t := coinEquiv P N c
  let u := extractU R₀ q₀ N (List.ofFn t.1)
  let W_sec := BitString.ofList (T * D) (List.ofFn t.2.2.1)
  let z := sndZ R₀ q₀ x W_sec
  have hTpos : 0 < T := P.TPoly_pos N
  have hmpos : 0 < m := P.mPoly_pos N
  have hSpos : 0 < S := P.SPoly_pos N
  have ⟨hcU, hcR, hcW, hcSLB, hcHash⟩ := coinSlices_ofFn R₀ q₀ N c
  have ⟨_, hdrop2, hdrop4⟩ := protoDec_extract R₀ q₀ x c P_prov
  have hsecW_eq : secretW R₀ q₀ N (List.ofFn t.2.2.1) = List.ofFn W_sec :=
    secretW_eq_ofFn_ofList R₀ q₀ N t.2.2.1
  have hsecWt_eq : ∀ i : Fin T,
      emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn t.2.2.1) i.val) = z i := fun i => by
    rw [← ofFn_secretWtBit R₀ q₀ N t.2.2.1 i]; rfl
  have hm1_eq : protoMsg R₀ q₀ (x, List.ofFn c, 0, []) = sndM1 R₀ q₀ x t.1 t.2.1 z := by
    rw [protoMsg_eq]; dsimp only [sndM1]; simp only [↓reduceIte]
    rw [hcU, hcR, hcW]; congr 2
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    dsimp only [P, N, T] at hi ⊢
    simp only [hi, ↓reduceDIte]
    exact congrArg (encodeOptBits _) (hsecWt_eq ⟨i, hi⟩)
  let m₂ := sndM2 R₀ q₀ x P_prov t.1 t.2.1 z
  have hm2_eq : List.ofFn (BitString.ofList (P.msg2Len.eval N)
      (P_prov 1 (protoMsg R₀ q₀ (x, List.ofFn c, 0, [])))) = m₂ := by
    dsimp only [m₂, sndM2, P, N, t]; rw [hm1_eq]
  have hm1Len : (sndM1 R₀ q₀ x t.1 t.2.1 z).length = P.msg1Len.eval N := by
    rw [← hm1_eq]; exact length_protoMsg_zero R₀ q₀ x (List.ofFn c) (by simp)
  have hm2Len : m₂.length = P.msg2Len.eval N := by
    simp only [m₂, sndM2, List.length_ofFn]; rfl
  have hm3_eq : protoMsg R₀ q₀ (x, List.ofFn c, 2,
      protoMsg R₀ q₀ (x, List.ofFn c, 0, []) ++ m₂) =
      sndM3 R₀ q₀ N t.2.2.2.1 t.2.2.2.2
        (wordAffineHash (sndMHash R₀ q₀ x P_prov t.1 t.2.1 z)
          (List.ofFn t.2.2.2.2) (List.ofFn W_sec)) := by
    have hm1_eq' : protoMsg R₀ q₀ (x, List.ofFn c, 0, []) = sndM1 R₀ q₀ x t.1 t.2.1 z := hm1_eq
    have hdrop_m1 : ((protoMsg R₀ q₀ (x, List.ofFn c, 0, []) ++ m₂).drop (P.msg1Len.eval N)).take
        (P.msg2Len.eval N) = m₂ := by
      rw [hm1_eq', List.drop_left' hm1Len, List.take_of_length_le hm2Len.le]
    rw [protoMsg_eq]; dsimp only [sndM3, sndMHash]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    change coinSLB R₀ q₀ N (List.ofFn c) ++ coinHash R₀ q₀ N (List.ofFn c) ++
      listRow (P.MubPoly.eval N) 0 (wordAffineHash (computeMhash R₀ q₀ N
        (((protoMsg R₀ q₀ (x, List.ofFn c, 0, []) ++ m₂).drop (P.msg1Len.eval N)).take
          (P.msg2Len.eval N))) (coinHash R₀ q₀ N (List.ofFn c))
        (secretW R₀ q₀ N (coinW R₀ q₀ N (List.ofFn c)))) = _
    rw [hcSLB, hcHash, hcW, hdrop_m1, hsecW_eq]
  let m₄ := List.ofFn (BitString.ofList (P.msg4Len.eval N)
    (P_prov 3 (sndM1 R₀ q₀ x t.1 t.2.1 z ++ m₂ ++
      sndM3 R₀ q₀ N t.2.2.2.1 t.2.2.2.2
        (wordAffineHash (sndMHash R₀ q₀ x P_prov t.1 t.2.1 z)
          (List.ofFn t.2.2.2.2) (List.ofFn W_sec)))))
  have hm4_eq : List.ofFn (BitString.ofList (P.msg4Len.eval N)
      (P_prov 3 (protoMsg R₀ q₀ (x, List.ofFn c, 0, []) ++
        List.ofFn (BitString.ofList (P.msg2Len.eval N)
          (P_prov 1 (protoMsg R₀ q₀ (x, List.ofFn c, 0, [])))) ++
        protoMsg R₀ q₀ (x, List.ofFn c, 2,
          protoMsg R₀ q₀ (x, List.ofFn c, 0, []) ++
          List.ofFn (BitString.ofList (P.msg2Len.eval N)
            (P_prov 1 (protoMsg R₀ q₀ (x, List.ofFn c, 0, [])))))))) = m₄ := by
    dsimp only [P, N, t] at hm1_eq hm2_eq hm3_eq ⊢
    dsimp only [m₄, P, N, t]
    rw [hm2_eq, hm3_eq, hm1_eq]
  rw [protoDec_eq] at hacc; dsimp only at hacc
  dsimp only [P, N, t] at hm2_eq hm4_eq hcU hcR hcW hcSLB hdrop2 hdrop4 hacc
  rw [hcU, hcR, hcW, hcSLB, hdrop2, hdrop4, hm4_eq, hm2_eq] at hacc
  simp only [Bool.and_eq_true] at hacc
  obtain ⟨⟨⟨⟨hokSLB1, hokSLB2⟩, hokW⟩, hokCount⟩, hokDec⟩ := hacc
  rw [decide_eq_true_eq] at hokW hokCount hokDec
  -- Step A: `okSLB1 = true` and `¬ badSLB` imply every claimed `a_{s,j} = true` is non-Light
  have ha_notLight : ∀ s < S, ∀ j < qNum, m₂.getD (s * qNum + j) false = true →
      ∃ y k, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s (List.ofFn t.2.1)) j = some y ∧
        findK G y = some k ∧ isTiny G R₀ q₀ N k = false ∧ ¬ isLight G R₀ q₀ x u y := by
    intro s hs j hj ha
    have hqNum_pos : 0 < qNum := Nat.zero_lt_of_lt hj
    have hc1 : checkSlot1 G R₀ q₀ x (List.ofFn t.2.1) (List.ofFn t.2.2.2.1) m₂ m₄ u s j = true := by
      rw [List.all_eq_true] at hokSLB1
      have hs1 := hokSLB1 s (List.mem_range.mpr hs)
      rw [List.all_eq_true] at hs1
      exact hs1 j (List.mem_range.mpr hj)
    rw [checkSlot1_eq] at hc1; dsimp only at hc1
    dsimp only [P, N, S, qNum] at ha
    simp only [ha, ↓reduceIte] at hc1
    cases hq : queryAt R₀ q₀ x
        (listRow ((paramsOf R₀ q₀).cRPoly.eval x.length) s (List.ofFn t.2.1)) j with
    | none => rw [hq] at hc1; simp at hc1
    | some y =>
      rw [hq] at hc1; dsimp only at hc1
      cases hfk : findK G y with
      | none => simp [hfk] at hc1
      | some k =>
        rw [hfk] at hc1; dsimp only at hc1
        by_cases hti : isTiny G R₀ q₀ x.length k = true
        · rw [hti] at hc1; simp at hc1
        · have hnt : isTiny G R₀ q₀ x.length k = false := Bool.eq_false_iff.mpr hti
          rw [hnt] at hc1; simp only [Bool.false_eq_true, ↓reduceIte] at hc1
          refine ⟨y, k, rfl, hfk, hnt, fun hL => ?_⟩
          let slot := s * qNum + j
          have hslot_lt : slot < S * qNum := by
            have hle : (s + 1) * qNum ≤ S * qNum := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)
            dsimp only [slot]; nlinarith
          have hslot_num : slot < P.numSLBPoly.eval N := by
            simp only [CollapseParams.numSLBPoly_eq, Polynomial.eval_add, Polynomial.eval_mul]
            change slot < S * qNum + T; omega
          let hExp := (P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k)
          by_cases hpos : 0 < hExp
          · have hnot := not_exists.mp hSLB ⟨slot, hslot_num⟩
            have hdiv : slot / qNum = s := by
              dsimp only [slot]
              rw [Nat.mul_comm, Nat.mul_add_div hqNum_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
            have hmod : slot % qNum = j := by
              dsimp only [slot]
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
            unfold sndBadSlot at hnot
            dsimp only [P, N, S, qNum, m, D, u] at hslot_lt hdiv hmod hpos hnot
            simp only [hslot_lt, ↓reduceIte] at hnot
            rw [hdiv, hmod, hq] at hnot; dsimp only at hnot
            rw [hfk] at hnot; dsimp only at hnot
            rw [ofFn_slbBlock R₀ q₀ N t.2.2.2.1 ⟨slot, hslot_num⟩] at hnot
            exact hnot ⟨hL, hpos, listRow (P.slbWitSlotPoly.eval N) slot m₄, hc1⟩
          · have h0 : hExp = 0 := by omega
            dsimp only [hExp, P, N, m, D] at h0
            have hcnt0 := cnt_eq_zero_of_light_of_hExp_zero G R₀ q₀ x hL hfk (by omega)
            rw [slbPowerAmplified_eq] at hc1
            simp only [h0, ↓reduceIte, decide_eq_true_eq] at hc1
            have hlen : (listRow D 0 (listRow (P.slbWitSlotPoly.eval N) slot m₄)).length = D :=
              length_listRow ..
            have hpos_cnt : 0 < cnt R₀ q₀ x (some y) := by
              refine Finset.card_pos.mpr
                ⟨BitString.ofList D (listRow D 0 (listRow (P.slbWitSlotPoly.eval N) slot m₄)), ?_⟩
              simp only [mem_filter, mem_univ, true_and, BitString.ofFn_ofList hlen]
              exact hc1
            omega
  -- Step B: `okSLB2 = true` and `¬ badSLB` imply `2 ^ (5 * b_t) ≤ 16 * cnt ^ (5 * m)`
  have hb_upper : ∀ i : Fin T,
      2 ^ (5 * decodeBt R₀ q₀ N m₂ i.val) ≤ 16 * cnt R₀ q₀ x (z i) ^ (5 * m) := by
    intro i
    let b_t := decodeBt R₀ q₀ N m₂ i.val
    have hcnt_pos : 1 ≤ cnt R₀ q₀ x (z i) := Finset.card_pos.mpr
      ⟨BitString.block W_sec i, by simp only [mem_filter, mem_univ, true_and, z, sndZ]⟩
    by_cases hb0 : b_t = 0
    · change 2 ^ (5 * b_t) ≤ _; rw [hb0]; simp only [mul_zero, pow_zero]
      have : 1 ≤ cnt R₀ q₀ x (z i) ^ (5 * m) := Nat.one_le_pow _ _ hcnt_pos
      omega
    · have hb_pos : 1 ≤ b_t := Nat.pos_of_ne_zero hb0
      have hc2 : checkSlot2 R₀ q₀ x (List.ofFn t.2.2.1)
          (List.ofFn t.2.2.2.1) m₂ m₄ i.val = true := by
        rw [List.all_eq_true] at hokSLB2
        exact hokSLB2 i.val (List.mem_range.mpr i.isLt)
      rw [checkSlot2_eq] at hc2; dsimp only at hc2
      dsimp only [P, N, t, b_t] at hb0
      simp only [hb0, ↓reduceIte] at hc2
      rw [hsecWt_eq i] at hc2
      let slot := S * qNum + i.val
      have hslot_num : slot < P.numSLBPoly.eval N := by
        simp only [CollapseParams.numSLBPoly_eq, Polynomial.eval_add, Polynomial.eval_mul]
        change S * qNum + i.val < S * qNum + T; have := i.isLt; omega
      have hnot := not_exists.mp hSLB ⟨slot, hslot_num⟩
      unfold sndBadSlot at hnot
      have hnotlt : ¬ slot < S * qNum := by omega
      have hsub : slot - S * qNum = i.val := by omega
      change ¬ (if slot < S * qNum then _ else _) at hnot
      simp only [hnotlt, ↓reduceIte] at hnot
      have hnot' := not_exists.mp hnot (by omega : slot - S * qNum < T)
      have hfin_eq : (⟨slot - S * qNum, by omega⟩ : Fin T) = i := Fin.ext hsub
      dsimp only [P, N, S, qNum, t] at hsub
      rw [hfin_eq, hsub, ofFn_slbBlock R₀ q₀ N t.2.2.2.1 ⟨slot, hslot_num⟩] at hnot'
      have hnotle : ¬ (4 * cnt R₀ q₀ x (z i) ^ (5 * m) ≤ 2 ^ (5 * b_t - 2)) := by
        intro hle
        dsimp only [z, m₂, W_sec, b_t, P, N, m, T, D, t] at hle hc2 hb_pos
        exact hnot' ⟨by omega, hle, ⟨listRow (P.slbWitSlotPoly.eval N) slot m₄, hc2⟩⟩
      have hlt : 2 ^ (5 * b_t - 2) < 4 * cnt R₀ q₀ x (z i) ^ (5 * m) := lt_of_not_ge hnotle
      calc 2 ^ (5 * b_t) = 4 * 2 ^ (5 * b_t - 2) := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
        _ ≤ 4 * (4 * cnt R₀ q₀ x (z i) ^ (5 * m)) := Nat.mul_le_mul_left 4 hlt.le
        _ = 16 * cnt R₀ q₀ x (z i) ^ (5 * m) := by ring
  -- Step C: `¬ badHash` and `okW` imply `#badHeavy * dI < T`
  let badHeavy : Finset (Fin T) := univ.filter fun i : Fin T =>
    (∃ y, z i = some y ∧ isHeavy G R₀ q₀ x u y) ∧
      ctOf G R₀ q₀ x u (decodeBt R₀ q₀ N m₂ i.val) (z i) = false
  have hkbad_lt : #badHeavy * dI < T := by
    by_contra hge
    have hTle : T ≤ #badHeavy * dI := Nat.le_of_not_lt hge
    let Mh := sndMHash R₀ q₀ x P_prov t.1 t.2.1 z
    let sumB := ∑ i : Fin T, decodeBt R₀ q₀ N m₂ i.val
    have hsumB_eq : ((List.range T).map fun i => decodeBt R₀ q₀ N m₂ i).sum = sumB := by
      rw [← ofFn_fin_val_eq_range T, List.map_ofFn, List.sum_ofFn]; rfl
    have hbad_pow : ∀ i ∈ badHeavy,
        2 ^ (5 * (P.LgapPoly.eval N - 1)) * 2 ^ (5 * decodeBt R₀ q₀ N m₂ i.val) ≤
          16 * cnt R₀ q₀ x (z i) ^ (5 * m) := by
      intro i hi
      rw [mem_filter] at hi
      obtain ⟨⟨y, hz, hH⟩, hct_f⟩ := hi.2
      have ⟨k, hfk, hnt, _⟩ := hH
      rw [ctOf_eq] at hct_f; dsimp only at hct_f
      rw [hz] at hct_f; dsimp only at hct_f
      rw [hfk] at hct_f; dsimp only at hct_f
      rw [hnt] at hct_f
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt] at hct_f
      have hgap := heavy_false_light_gap G R₀ q₀ x (extractU_lt_K R₀ q₀ N _) hH hfk hct_f
      have hpow5 := Nat.pow_le_pow_left hgap 5
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm _ 5, mul_comm _ 5, mul_comm m 5]
        at hpow5
      rw [hz]
      exact hpow5.trans (Nat.le_mul_of_pos_left _ (by decide))
    have hprod_bound :
        2 ^ (5 * (P.LgapPoly.eval N - 1) * #badHeavy + 5 * sumB) ≤
          2 ^ (4 * T) * (#(fiberOmega R₀ q₀ x z)) ^ (5 * m) := by
      have hL1 : ∏ i : Fin T, (if i ∈ badHeavy then 2 ^ (5 * (P.LgapPoly.eval N - 1)) else 1) =
          2 ^ (5 * (P.LgapPoly.eval N - 1) * #badHeavy) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_mul,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hL2 : ∏ i : Fin T, 2 ^ (5 * decodeBt R₀ q₀ N m₂ i.val) = 2 ^ (5 * sumB) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
      have hR : ∏ i : Fin T, (16 * cnt R₀ q₀ x (z i) ^ (5 * m)) =
          2 ^ (4 * T) * (#(fiberOmega R₀ q₀ x z)) ^ (5 * m) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
          Finset.prod_pow, ← card_fiberOmega, show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_mul]
      calc 2 ^ (5 * (P.LgapPoly.eval N - 1) * #badHeavy + 5 * sumB)
          = (∏ i : Fin T, if i ∈ badHeavy then 2 ^ (5 * (P.LgapPoly.eval N - 1)) else 1) *
              (∏ i : Fin T, 2 ^ (5 * decodeBt R₀ q₀ N m₂ i.val)) := by rw [pow_add, hL1, hL2]
        _ = ∏ i : Fin T, (if i ∈ badHeavy then 2 ^ (5 * (P.LgapPoly.eval N - 1)) else 1) *
              2 ^ (5 * decodeBt R₀ q₀ N m₂ i.val) := (Finset.prod_mul_distrib).symm
        _ ≤ ∏ i : Fin T, (16 * cnt R₀ q₀ x (z i) ^ (5 * m)) := by
            refine Finset.prod_le_prod fun i _ => ?_
            split_ifs with hi
            · exact hbad_pow i hi
            · rw [one_mul]; exact hb_upper i
        _ = 2 ^ (4 * T) * (#(fiberOmega R₀ q₀ x z)) ^ (5 * m) := hR
    have hexp_le : 4 * T + 5 * m * (Mh + 10) ≤
        5 * (P.LgapPoly.eval N - 1) * #badHeavy + 5 * sumB := by
      have hdiv_le : m * ((sumB + T) / m) ≤ sumB + T := Nat.mul_div_le (sumB + T) m
      have hMh_eq : Mh = (sumB + T) / m + 12 := by
        dsimp only [Mh, sndMHash]; rw [computeMhash_eq]; dsimp only; rw [hsumB_eq]
      have h22m : 22 * m ≤ T := by
        simp only [T, m, CollapseParams.TPoly_eq, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C]; omega
      have hLgap_ge : 3 * dI ≤ P.LgapPoly.eval N - 1 := by
        have hdpos : 1 ≤ dI := by
          have := P.qPoly_pos N
          simp only [dI, CollapseParams.deltaInvPoly_eq, CollapseParams.QubPoly_eq,
            Polynomial.eval_mul, Polynomial.eval_C]; omega
        simp only [CollapseParams.LgapPoly_eq, Polynomial.eval_mul, Polynomial.eval_C]; omega
      have h15T : 15 * T ≤ 5 * (P.LgapPoly.eval N - 1) * #badHeavy := by
        calc 15 * T ≤ 15 * (#badHeavy * dI) := Nat.mul_le_mul_left 15 hTle
          _ = 5 * (3 * dI) * #badHeavy := by ring
          _ ≤ 5 * (P.LgapPoly.eval N - 1) * #badHeavy :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hLgap_ge)
      have h5mMh : 5 * m * (Mh + 10) ≤ 5 * sumB + 10 * T := by
        rw [hMh_eq]
        have : m * ((sumB + T) / m + 12 + 10) = m * ((sumB + T) / m) + 22 * m := by ring
        nlinarith
      omega
    have hpow_le : 2 ^ (4 * T) * (2 ^ (Mh + 10)) ^ (5 * m) ≤
        2 ^ (4 * T) * (#(fiberOmega R₀ q₀ x z)) ^ (5 * m) := by
      calc 2 ^ (4 * T) * (2 ^ (Mh + 10)) ^ (5 * m)
          = 2 ^ (4 * T + 5 * m * (Mh + 10)) := by rw [← pow_mul, mul_comm (Mh + 10), ← pow_add]
        _ ≤ 2 ^ (5 * (P.LgapPoly.eval N - 1) * #badHeavy + 5 * sumB) :=
            Nat.pow_le_pow_right (by decide) hexp_le
        _ ≤ 2 ^ (4 * T) * (#(fiberOmega R₀ q₀ x z)) ^ (5 * m) := hprod_bound
    have hroot : 2 ^ (Mh + 10) ≤ #(fiberOmega R₀ q₀ x z) :=
      (Nat.pow_le_pow_iff_left (by positivity : 5 * m ≠ 0)).mp
        (Nat.le_of_mul_le_mul_left hpow_le (Nat.two_pow_pos _))
    have hbig : 1024 * 2 ^ Mh ≤ #(fiberOmega R₀ q₀ x z) := by
      simpa [pow_add, mul_comm] using hroot
    exact hHash ⟨hbig, hokW.trans hsecW_eq⟩
  -- Step D: Bound `H_runs` vs `sumA`
  let sumA := (List.range (S * qNum)).countP fun idx => m₂.getD idx false
  let sumC := (List.range T).countP fun i =>
    ctOf G R₀ q₀ x u (decodeBt R₀ q₀ N m₂ i)
      (emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn t.2.2.1) i))
  have hsumH_le_C : (∑ i : Fin T,
      heavyIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i)) ≤ sumC + #badHeavy := by
    have hsumC_card : sumC = #{i : Fin T |
        ctOf G R₀ q₀ x u (decodeBt R₀ q₀ N m₂ i.val) (z i) = true} := by
      dsimp only [sumC]; rw [← ofFn_fin_val_eq_range T, List.countP_ofFn]
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and, hsecWt_eq i]
    rw [hsumC_card]
    calc (∑ i : Fin T, heavyIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i))
        = #{i : Fin T | ∃ y, z i = some y ∧ isHeavy G R₀ q₀ x u y} := by
          rw [card_filter]; refine sum_congr rfl fun i _ => ?_
          rw [heavyIndW_eq]; dsimp only; rw [ofFn_secretWtBit, hsecWt_eq i]
          split_ifs <;> rfl
      _ ≤ #((univ.filter fun i : Fin T =>
            ctOf G R₀ q₀ x u (decodeBt R₀ q₀ N m₂ i.val) (z i) = true) ∪ badHeavy) := by
          refine card_le_card fun i hi => ?_
          rw [mem_filter] at hi; rw [mem_union]
          cases hct : ctOf G R₀ q₀ x u (decodeBt R₀ q₀ N m₂ i.val) (z i) with
          | true => exact Or.inl (mem_filter.mpr ⟨mem_univ _, hct⟩)
          | false => exact Or.inr (mem_filter.mpr ⟨mem_univ _, ⟨hi.2, hct⟩⟩)
      _ ≤ _ := card_union_le _ _
  let H_runs := ∑ s : Fin S, heavyCountR G R₀ q₀ x u (runBlock R₀ q₀ N t.2.1 s)
  let G_runs := ∑ s : Fin S, grayCountR G R₀ q₀ x u (runBlock R₀ q₀ N t.2.1 s)
  have hH_lt_A : 100 * H_runs < 100 * sumA + 6 * S := by
    have hE1' : (H_runs : ℝ) <
        (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x u + (S : ℝ) / 100 := by
      have hlt : |(H_runs : ℝ) - (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x u| <
          (S : ℝ) / 100 := by simpa [H_runs] using lt_of_not_ge hE1
      rw [abs_lt] at hlt; linarith only [hlt.2]
    have hE3' : (T : ℝ) * pHeavy G R₀ q₀ x u - (T : ℝ) / (dI : ℝ) <
        (∑ i : Fin T, (heavyIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i) : ℝ)) := by
      have hlt := lt_of_not_ge hE3; rw [abs_lt] at hlt; linarith only [hlt.1]
    have hdI_ge : (200 : ℝ) * (P.Qpow N : ℝ) ≤ (dI : ℝ) := by
      have h1 : 200 * P.Qpow N ≤ dI := by
        have := P.Qpow_le_Qub N
        simp only [dI, CollapseParams.deltaInvPoly_eq, Polynomial.eval_mul,
          Polynomial.eval_C]; omega
      exact_mod_cast h1
    have hQposR : (0 : ℝ) < (P.Qpow N : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
    have hdIposR : (0 : ℝ) < (dI : ℝ) := by linarith only [hdI_ge, hQposR]
    have hQdiv : (P.Qpow N : ℝ) * ((T : ℝ) / (dI : ℝ)) ≤ (T : ℝ) / 200 := by
      rw [mul_div_assoc', div_le_div_iff₀ hdIposR (by norm_num : (0 : ℝ) < 200)]
      have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
      nlinarith only [hdI_ge, hTnn]
    have hkbadR : (#badHeavy : ℝ) < (T : ℝ) / (dI : ℝ) := by
      rw [lt_div_iff₀ hdIposR]; exact_mod_cast hkbad_lt
    have hsumH_R : (∑ i : Fin T, (heavyIndW G R₀ q₀ x u
        (secretWtBit R₀ q₀ N t.2.2.1 i) : ℝ)) ≤ (sumC : ℝ) + (#badHeavy : ℝ) := by
      exact_mod_cast hsumH_le_C
    have hokCountR : (100 : ℝ) * (S : ℝ) * (P.Qpow N : ℝ) * (sumC : ℝ) ≤
        100 * (T : ℝ) * (sumA : ℝ) + 4 * (S : ℝ) * (T : ℝ) := by exact_mod_cast hokCount
    have hTposR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
    have hSposR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hSpos
    have hC_gt : (P.Qpow N : ℝ) * ((T : ℝ) * pHeavy G R₀ q₀ x u) - (T : ℝ) / 100 <
        (P.Qpow N : ℝ) * (sumC : ℝ) := by
      have h1 : (T : ℝ) * pHeavy G R₀ q₀ x u - 2 * ((T : ℝ) / (dI : ℝ)) < (sumC : ℝ) := by
        linarith only [hE3', hsumH_R, hkbadR]
      have h2 := mul_lt_mul_of_pos_left h1 hQposR
      linarith only [h2, hQdiv]
    have h100T : (100 : ℝ) * (T : ℝ) * (H_runs : ℝ) <
        (100 : ℝ) * (T : ℝ) * (sumA : ℝ) + 6 * (S : ℝ) * (T : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hC_gt (by positivity : (0 : ℝ) < 100 * (S : ℝ))
      have hmulE1 := mul_lt_mul_of_pos_left hE1' (by positivity : (0 : ℝ) < 100 * (T : ℝ))
      linarith only [hmul, hmulE1, hokCountR]
    have hdivT : (100 : ℝ) * (H_runs : ℝ) < (100 : ℝ) * (sumA : ℝ) + 6 * (S : ℝ) := by
      nlinarith only [h100T, hTposR]
    exact_mod_cast hdivT
  -- Step E: Count false-negatives `FN` and derive the final contradiction against `hokDec`
  let FN : ℕ := #{p : Fin S × Fin qNum |
    (∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) p.1.val (List.ofFn t.2.1)) p.2.val = some y ∧
      isHeavy G R₀ q₀ x u y) ∧
    m₂.getD (p.1.val * qNum + p.2.val) false = false}
  have hH_card : H_runs = #{p : Fin S × Fin qNum |
      ∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) p.1.val (List.ofFn t.2.1)) p.2.val =
        some y ∧ isHeavy G R₀ q₀ x u y} := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [heavyCountR_eq]; dsimp only
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext j
    simp only [mem_filter, mem_univ, true_and, ofFn_runBlock R₀ q₀ N t.2.1 s]; rfl
  have hG_card : G_runs = #{p : Fin S × Fin qNum |
      ∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) p.1.val (List.ofFn t.2.1)) p.2.val =
        some y ∧ isGray G R₀ q₀ x u y} := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [grayCountR_eq]; dsimp only
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext j
    simp only [mem_filter, mem_univ, true_and, ofFn_runBlock R₀ q₀ N t.2.1 s]; rfl
  have hsumA_plus_FN : sumA + FN ≤ H_runs + G_runs := by
    rw [show sumA = #{p : Fin S × Fin qNum | m₂.getD (p.1.val * qNum + p.2.val) false = true} by
      exact countP_range_mul_eq_card_prod S qNum (fun idx => m₂.getD idx false)]
    rw [hH_card, hG_card]
    have hdisj : Disjoint
        (univ.filter fun p : Fin S × Fin qNum =>
          m₂.getD (p.1.val * qNum + p.2.val) false = true)
        (univ.filter fun p : Fin S × Fin qNum =>
          (∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) p.1.val (List.ofFn t.2.1))
            p.2.val = some y ∧ isHeavy G R₀ q₀ x u y) ∧
          m₂.getD (p.1.val * qNum + p.2.val) false = false) := by
      rw [Finset.disjoint_left]
      intro p h1 h2; rw [mem_filter] at h1 h2
      exact (by decide : (true : Bool) ≠ false) (h1.2.symm.trans h2.2.2)
    rw [← card_union_of_disjoint hdisj]
    have hsub : ((univ.filter fun p : Fin S × Fin qNum =>
          m₂.getD (p.1.val * qNum + p.2.val) false = true) ∪
        (univ.filter fun p : Fin S × Fin qNum =>
          (∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) p.1.val (List.ofFn t.2.1))
            p.2.val = some y ∧ isHeavy G R₀ q₀ x u y) ∧
          m₂.getD (p.1.val * qNum + p.2.val) false = false)) ⊆
        (univ.filter fun p : Fin S × Fin qNum =>
          ∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) p.1.val (List.ofFn t.2.1))
            p.2.val = some y ∧ isHeavy G R₀ q₀ x u y) ∪
        (univ.filter fun p : Fin S × Fin qNum =>
          ∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) p.1.val (List.ofFn t.2.1))
            p.2.val = some y ∧ isGray G R₀ q₀ x u y) := by
      intro p hp
      rw [mem_union] at hp ⊢
      rcases hp with h1 | h2
      · rw [mem_filter] at h1
        obtain ⟨y, k, hq, hfk, hnt, hnotL⟩ := ha_notLight p.1.val p.1.isLt p.2.val p.2.isLt h1.2
        rcases trichotomy_nonTiny G R₀ q₀ x u y hfk hnt with hL | hG | hH
        · exact absurd hL hnotL
        · exact Or.inr (mem_filter.mpr ⟨mem_univ _, ⟨y, hq, hG⟩⟩)
        · exact Or.inl (mem_filter.mpr ⟨mem_univ _, ⟨y, hq, hH⟩⟩)
      · rw [mem_filter] at h2
        exact Or.inl (mem_filter.mpr ⟨mem_univ _, h2.2.1⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hdiff_runs : #{s : Fin S |
      evalRunProto G R₀ q₀ x (List.ofFn t.2.1) m₂ s.val ≠
        ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x
          (List.ofFn (runBlock R₀ q₀ N t.2.1 s))} ≤ FN + G_runs := by
    have hsub : (univ.filter fun s : Fin S =>
        evalRunProto G R₀ q₀ x (List.ofFn t.2.1) m₂ s.val ≠
          ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x
            (List.ofFn (runBlock R₀ q₀ N t.2.1 s))) ⊆
        (univ.filter fun s : Fin S => ∃ j : Fin qNum,
          (∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s.val (List.ofFn t.2.1)) j.val =
            some y ∧ isHeavy G R₀ q₀ x u y) ∧
          m₂.getD (s.val * qNum + j.val) false = false) ∪
        (univ.filter fun s : Fin S => ∃ j : Fin qNum,
          ∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s.val (List.ofFn t.2.1)) j.val =
            some y ∧ isGray G R₀ q₀ x u y) := by
      intro s hs; rw [mem_filter] at hs
      by_contra hnone; rw [mem_union, not_or] at hnone
      apply hs.2
      rw [ofFn_runBlock R₀ q₀ N t.2.1 s]
      refine evalRunProto_eq_ampEvalDet_hlOracle G R₀ q₀ hqBound x (List.ofFn t.2.1) m₂ u
        s.val fun j hj y k hqAt hfk hnt => ?_
      constructor
      · intro ha
        obtain ⟨y', k', hq', _, _, hnotL⟩ := ha_notLight s.val s.isLt j hj ha
        rw [Option.some.inj (hq'.symm.trans hqAt)] at hnotL
        rcases trichotomy_nonTiny G R₀ q₀ x u y hfk hnt with hL | hG | hH
        · exact absurd hL hnotL
        · exact absurd (mem_filter.mpr ⟨mem_univ _, ⟨⟨j, hj⟩, y, hqAt, hG⟩⟩) hnone.2
        · exact hH
      · intro hH
        cases ha : m₂.getD (s.val * qNum + j) false with
        | true => rfl
        | false =>
          exact absurd (mem_filter.mpr ⟨mem_univ _, ⟨⟨j, hj⟩, ⟨y, hqAt, hH⟩, ha⟩⟩) hnone.1
    have h1 : #{s : Fin S | ∃ j : Fin qNum,
          (∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s.val (List.ofFn t.2.1)) j.val =
            some y ∧ isHeavy G R₀ q₀ x u y) ∧
          m₂.getD (s.val * qNum + j.val) false = false} ≤ FN := by
      rw [show FN = ∑ s : Fin S, #{j : Fin qNum |
          (∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s.val (List.ofFn t.2.1)) j.val =
            some y ∧ isHeavy G R₀ q₀ x u y) ∧
          m₂.getD (s.val * qNum + j.val) false = false} by
        dsimp only [FN]; rw [card_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun s _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]]
      rw [card_filter]
      refine sum_le_sum fun s _ => ?_
      split_ifs with hex
      · obtain ⟨j, hj⟩ := hex; exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      · exact Nat.zero_le _
    have h2 : #{s : Fin S | ∃ j : Fin qNum,
          ∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s.val (List.ofFn t.2.1)) j.val =
            some y ∧ isGray G R₀ q₀ x u y} ≤ G_runs := by
      rw [hG_card, card_filter, card_filter, Fintype.sum_prod_type]
      refine sum_le_sum fun s _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      split_ifs with hex
      · obtain ⟨j, hj⟩ := hex; exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      · exact Nat.zero_le _
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
  have hE2_lt : 100 * G_runs < S := lt_of_not_ge hE2
  have hE4_lt : 100 * #{s : Fin S |
      ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x
        (List.ofFn (runBlock R₀ q₀ N t.2.1 s)) ≠ true} < 3 * S := lt_of_not_ge hE4
  have hfalse_le : ((List.range S).countP fun s =>
      !(evalRunProto G R₀ q₀ x (List.ofFn t.2.1) m₂ s)) ≤
      #{s : Fin S |
        ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x
          (List.ofFn (runBlock R₀ q₀ N t.2.1 s)) ≠ true} +
      #{s : Fin S |
        evalRunProto G R₀ q₀ x (List.ofFn t.2.1) m₂ s.val ≠
          ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x
            (List.ofFn (runBlock R₀ q₀ N t.2.1 s))} := by
    rw [← ofFn_fin_val_eq_range S, List.countP_ofFn]
    refine (card_le_card fun s hs => ?_).trans (card_union_le _ _)
    rw [mem_filter] at hs; rw [mem_union]
    by_cases heq : evalRunProto G R₀ q₀ x (List.ofFn t.2.1) m₂ s.val =
        ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn (runBlock R₀ q₀ N t.2.1 s))
    · refine Or.inl (mem_filter.mpr ⟨mem_univ _, ?_⟩); rw [← heq]; simpa using hs.2
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, heq⟩)
  have hokDec' : S ≤ 2 * ((List.range S).countP fun s =>
      !(evalRunProto G R₀ q₀ x (List.ofFn t.2.1) m₂ s)) := hokDec
  omega

/-- Soundness of the interactive protocol on `x ∈ L` against any prover `P_prov`. -/
theorem proto_soundness {L : Set (List Bool)}
    (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (hRed : ∀ O : List Bool → PMF Bool, AvoidsStretchedHSG G (3 / 4) O → R₀.DecidesWithOracle O L)
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length)
    (x : List Bool) (hx : x ∈ L) (P_prov : ℕ → List Bool → List Bool) :
    let P := paramsOf R₀ q₀
    let N := x.length
    3 * #{c : BitString (P.protoRho.eval N) |
        protoDec G R₀ q₀ (x, List.ofFn c,
          IPGame.run (fun j p => protoMsg R₀ q₀ (x, List.ofFn c, j, p)) P_prov
            (IPGame.evalShape P.protoShape N) 0 []) = true} ≤
      2 ^ P.protoRho.eval N := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀
  let N := x.length
  let S := P.SPoly.eval N
  let T := P.TPoly.eval N
  let dI := P.deltaInvPoly.eval N
  let eC : BitString (P.protoRho.eval N) ≃ CoinTuple P N := coinEquiv P N
  let uOf : BitString (P.lenU.eval N) → ℕ := fun cu => extractU R₀ q₀ N (List.ofFn cu)
  let badU : CoinTuple P N → Prop := fun t => ¬ isGoodU G R₀ q₀ x (uOf t.1)
  let badE1 : CoinTuple P N → Prop := fun t =>
    (S : ℝ) / 100 ≤ |(∑ s : Fin S,
      (heavyCountR G R₀ q₀ x (uOf t.1) (runBlock R₀ q₀ N t.2.1 s) : ℝ)) -
      (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x (uOf t.1)|
  let badE2 : CoinTuple P N → Prop := fun t =>
    isGoodU G R₀ q₀ x (uOf t.1) ∧
    S ≤ 100 * ∑ s : Fin S, grayCountR G R₀ q₀ x (uOf t.1) (runBlock R₀ q₀ N t.2.1 s)
  let badE3 : CoinTuple P N → Prop := fun t =>
    (T : ℝ) / (dI : ℝ) ≤ |(∑ i : Fin T,
      (heavyIndW G R₀ q₀ x (uOf t.1) (secretWtBit R₀ q₀ N t.2.2.1 i) : ℝ)) -
      (T : ℝ) * pHeavy G R₀ q₀ x (uOf t.1)|
  let badE4 : CoinTuple P N → Prop := fun t =>
    isGoodU G R₀ q₀ x (uOf t.1) ∧
    3 * S ≤ 100 * #{s : Fin S |
      ampEvalDet R₀ (hlOracle G R₀ q₀ x (uOf t.1)) x
        (List.ofFn (runBlock R₀ q₀ N t.2.1 s)) ≠ true}
  let badSLB : CoinTuple P N → Prop := fun t =>
    ∃ slot : Fin (P.numSLBPoly.eval N),
      sndBadSlot G R₀ q₀ x P_prov t.1 t.2.1 t.2.2.1 slot (slbBlock R₀ q₀ N t.2.2.2.1 slot)
  let badHash : CoinTuple P N → Prop := fun t =>
    sndBadHashW R₀ q₀ x P_prov t.1 t.2.1 t.2.2.2.1 t.2.2.2.2
      (BitString.ofList (T * P.D N) (List.ofFn t.2.2.1))
  have hB_U : 100 * #{t : CoinTuple P N | badU t} ≤ 2 ^ P.protoRho.eval N := by
    refine card_coinTuple_of_u P N 100 badU (fun cu => ¬ isGoodU G R₀ q₀ x (uOf cu))
      (fun _ => Iff.rfl) ?_
    have h1 := card_filter_extractU R₀ q₀ N (fun u : Fin (P.K N) => ¬ isGoodU G R₀ q₀ x u.val)
    have h2 := card_badU_le G R₀ q₀ x
    have hpow : 2 ^ P.lenU.eval N = 2 ^ (P.lenU.eval N - P.bK N) * P.K N := by
      simp only [CollapseParams.K_eq, CollapseParams.lenU_eq]
      rw [← pow_add, Nat.sub_add_cancel (P.bK_le_bKPoly N)]
    have heq : #{cu : BitString (P.lenU.eval N) | ¬ isGoodU G R₀ q₀ x (uOf cu)} =
        2 ^ (P.lenU.eval N - P.bK N) * #{u : Fin (P.K N) | ¬ isGoodU G R₀ q₀ x u.val} := by
      convert h1
    have h2' : 100 * #{u : Fin (P.K N) | ¬ isGoodU G R₀ q₀ x u.val} ≤ P.K N := by convert h2
    rw [heq, hpow]
    calc 100 * (2 ^ (P.lenU.eval N - P.bK N) * _)
        = 2 ^ (P.lenU.eval N - P.bK N) * (100 * _) := by ring
      _ ≤ 2 ^ (P.lenU.eval N - P.bK N) * P.K N := Nat.mul_le_mul_left _ h2'
  have hB_E1 : 50 * #{t : CoinTuple P N | badE1 t} ≤ 2 ^ P.protoRho.eval N := by
    refine card_coinTuple_of_r P N 50 badE1 (fun cu cr =>
      (S : ℝ) / 100 ≤ |(∑ s : Fin S,
        (heavyCountR G R₀ q₀ x (uOf cu) (runBlock R₀ q₀ N cr s) : ℝ)) -
        (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x (uOf cu)|) (fun _ => Iff.rfl) fun cu => ?_
    convert card_badE1_le G R₀ q₀ x (uOf cu)
  have hB_E2 : 200 * #{t : CoinTuple P N | badE2 t} ≤ 2 ^ P.protoRho.eval N := by
    refine card_coinTuple_of_r P N 200 badE2 (fun cu cr =>
      isGoodU G R₀ q₀ x (uOf cu) ∧
      S ≤ 100 * ∑ s : Fin S, grayCountR G R₀ q₀ x (uOf cu) (runBlock R₀ q₀ N cr s))
      (fun _ => Iff.rfl) fun cu => ?_
    by_cases hg : isGoodU G R₀ q₀ x (uOf cu)
    · have h1 := card_badE2_le G R₀ q₀ x hg
      have heq : #{cr : BitString (P.lenR.eval N) |
            isGoodU G R₀ q₀ x (uOf cu) ∧
            S ≤ 100 * ∑ s : Fin S, grayCountR G R₀ q₀ x (uOf cu) (runBlock R₀ q₀ N cr s)} =
          #{cr : BitString (P.lenR.eval N) |
            S ≤ 100 * ∑ s : Fin S, grayCountR G R₀ q₀ x (uOf cu) (runBlock R₀ q₀ N cr s)} :=
        congrArg Finset.card (by ext cr; simp [hg])
      rw [heq]; convert h1
    · simp [hg]
  have hB_E3 : 100 * #{t : CoinTuple P N | badE3 t} ≤ 2 ^ P.protoRho.eval N := by
    refine card_coinTuple_of_w P N 100 badE3 (fun cu cw =>
      (T : ℝ) / (dI : ℝ) ≤ |(∑ i : Fin T,
        (heavyIndW G R₀ q₀ x (uOf cu) (secretWtBit R₀ q₀ N cw i) : ℝ)) -
        (T : ℝ) * pHeavy G R₀ q₀ x (uOf cu)|) (fun _ => Iff.rfl) fun cu => ?_
    convert card_badE3_le G R₀ q₀ x (uOf cu)
  have hB_E4 : 50 * #{t : CoinTuple P N | badE4 t} ≤ 2 ^ P.protoRho.eval N := by
    refine card_coinTuple_of_r P N 50 badE4 (fun cu cr =>
      isGoodU G R₀ q₀ x (uOf cu) ∧
      3 * S ≤ 100 * #{s : Fin S |
        ampEvalDet R₀ (hlOracle G R₀ q₀ x (uOf cu)) x
          (List.ofFn (runBlock R₀ q₀ N cr s)) ≠ true}) (fun _ => Iff.rfl) fun cu => ?_
    by_cases hg : isGoodU G R₀ q₀ x (uOf cu)
    · have h1 := card_badE4_le G R₀ q₀ hstretch hRed hqBound x true
        (by simp [hx]) (extractU_lt_K R₀ q₀ N _) hg
      have heq : #{cr : BitString (P.lenR.eval N) |
            isGoodU G R₀ q₀ x (uOf cu) ∧
            3 * S ≤ 100 * #{s : Fin S |
              ampEvalDet R₀ (hlOracle G R₀ q₀ x (uOf cu)) x
                (List.ofFn (runBlock R₀ q₀ N cr s)) ≠ true}} =
          #{cr : BitString (P.lenR.eval N) |
            3 * S ≤ 100 * #{s : Fin S |
              ampEvalDet R₀ (hlOracle G R₀ q₀ x (uOf cu)) x
                (List.ofFn (runBlock R₀ q₀ N cr s)) ≠ true}} :=
        congrArg Finset.card (by ext cr; simp [hg])
      rw [heq]; convert h1
    · simp [hg]
  have hB_SLB : 1000 * #{t : CoinTuple P N | badSLB t} ≤ 2 ^ P.protoRho.eval N := by
    refine card_coinTuple_of_slb P N 1000 badSLB (fun cu cr cw cslb =>
      ∃ slot : Fin (P.numSLBPoly.eval N),
        sndBadSlot G R₀ q₀ x P_prov cu cr cw slot (slbBlock R₀ q₀ N cslb slot))
      (fun _ => Iff.rfl) fun cu cr cw => ?_
    convert card_sndBadSLB_le G R₀ q₀ x P_prov cu cr cw
  have hB_Hash : 1024 * #{t : CoinTuple P N | badHash t} ≤ 2 ^ P.protoRho.eval N := by
    refine card_coinTuple_of_w_all P N 1024 badHash (fun cu cr cw cslb chash =>
      sndBadHashW R₀ q₀ x P_prov cu cr cslb chash (BitString.ofList (T * P.D N) (List.ofFn cw)))
      (fun _ => Iff.rfl) fun cu cr cslb chash => ?_
    convert card_sndBadHash_le R₀ q₀ x P_prov cu cr cslb chash
  let accP : BitString (P.protoRho.eval N) → Prop := fun c =>
    protoDec G R₀ q₀ (x, List.ofFn c,
      IPGame.run (fun j p => protoMsg R₀ q₀ (x, List.ofFn c, j, p)) P_prov
        (IPGame.evalShape P.protoShape N) 0 []) = true
  have hmap : #{c : BitString (P.protoRho.eval N) | accP c} ≤
      #{t : CoinTuple P N | badU t ∨ badE1 t ∨ badE2 t ∨ badE3 t ∨ badE4 t ∨
        badSLB t ∨ badHash t} := by
    refine Finset.card_le_card_of_injOn eC (fun c hc => ?_) (fun a _ b _ h => eC.injective h)
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hc ⊢
    by_contra hnone
    push Not at hnone
    have hgU : isGoodU G R₀ q₀ x (uOf (eC c).1) := not_not.mp hnone.1
    have hE2_n : ¬ S ≤ 100 * ∑ s : Fin S,
        grayCountR G R₀ q₀ x (uOf (eC c).1) (runBlock R₀ q₀ N (eC c).2.1 s) :=
      fun h => hnone.2.2.1 ⟨hgU, h⟩
    have hE4_n : ¬ 3 * S ≤ 100 * #{s : Fin S |
        ampEvalDet R₀ (hlOracle G R₀ q₀ x (uOf (eC c).1)) x
          (List.ofFn (runBlock R₀ q₀ N (eC c).2.1 s)) ≠ true} :=
      fun h => hnone.2.2.2.2.1 ⟨hgU, h⟩
    have hrej := soundness_reject_of_good G R₀ q₀ hqBound x P_prov c hnone.2.1 hE2_n
      hnone.2.2.2.1 hE4_n hnone.2.2.2.2.2.1 hnone.2.2.2.2.2.2
    have h1 : (true : Bool) = false := hc.symm.trans hrej
    exact absurd h1 (by decide)
  have hacc_le : #{c : BitString (P.protoRho.eval N) | accP c} ≤
      #{t : CoinTuple P N | badU t} + #{t : CoinTuple P N | badE1 t} +
      #{t : CoinTuple P N | badE2 t} + #{t : CoinTuple P N | badE3 t} +
      #{t : CoinTuple P N | badE4 t} + #{t : CoinTuple P N | badSLB t} +
      #{t : CoinTuple P N | badHash t} :=
    hmap.trans (card_filter_or7_le badU badE1 badE2 badE3 badE4 badSLB badHash)
  change 3 * #{c : BitString (P.protoRho.eval N) | accP c} ≤ 2 ^ P.protoRho.eval N
  omega

/-- Membership of `Lᶜ` in the 4-message private-coin interactive proof class. -/
theorem compl_mem_IPGameClass {L : Set (List Bool)}
    (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (hRed : ∀ O : List Bool → PMF Bool, AvoidsStretchedHSG G (3 / 4) O → R₀.DecidesWithOracle O L)
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length) :
    Lᶜ ∈ IPGameClass encBits [.verifier, .prover, .verifier, .prover] := by
  classical
  let P := paramsOf R₀ q₀
  refine ⟨P.protoShape, P.protoRho, protoMsg R₀ q₀, protoDec G R₀ q₀, rfl,
    computableInPolyTime_protoMsg R₀ q₀, computableInPolyTime_protoDec G R₀ q₀, ?_⟩
  rw [isIPGameVerifier_iff_provers]
  intro x
  simp only [encBits_apply, Set.mem_compl_iff]
  refine ⟨fun hx => ⟨honestProver G R₀ q₀ x, ?_⟩, fun hnx P_prov => ?_⟩
  · exact proto_completeness G R₀ q₀ hstretch hRed hqBound x hx
  · have hxL : x ∈ L := not_not.mp hnx
    exact proto_soundness G R₀ q₀ hstretch hRed hqBound x hxL P_prov

/-- Membership of `Lᶜ` in `AM`. -/
theorem compl_mem_AM {L : Set (List Bool)}
    (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (hRed : ∀ O : List Bool → PMF Bool, AvoidsStretchedHSG G (3 / 4) O → R₀.DecidesWithOracle O L)
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length) :
    Lᶜ ∈ AM encBits :=
  IPGameClass_subset_AM [.verifier, .prover, .verifier, .prover]
    (compl_mem_IPGameClass G R₀ q₀ hstretch hRed hqBound)

end Soundness

/-! ### Main Theorem 4 -/

/-- **Theorem 4** (Nanashima, ITCS 2021): If there exists a nonadaptive black-box reduction from
an `NP`-hard language `L` to distinguishing an auxiliary-input stretching function `G`
(`∀ k, G.inputLen k < G.outputLen k`), then the polynomial hierarchy collapses to the second level
(`PH = Σ₂`). -/
theorem theorem_4 (G : AuxInputFunction)
    (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (L : Set (List Bool))
    (hNP : NPHard encBits L)
    (hRed : HasNonadaptiveBBReductionToDistinguish L G) :
    PH encBits = SigmaP 2 encBits := by
  obtain ⟨R₀, hR₀⟩ := nonadaptive_reduction_to_hsg L G hstretch hRed
  obtain ⟨q₀, hqBound⟩ := R₀.query_bounds
  have hAM : Lᶜ ∈ AM encBits := compl_mem_AM G R₀ q₀ hstretch hR₀ hqBound
  exact PH_eq_SigmaP_two_of_coNP_subset_AM fun {β} encB A hA =>
    (NPHard.compl hNP encB A hA).mem_AM hAM

end Papers.lipics_itcs_2021_29
