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

public import Papers.lipics_itcs_2021_29.ProtocolHelpers
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Honest Prover and Completeness of the Interactive Protocol (`x ∈ Lᶜ`)

This module defines the honest prover strategy `honestProver` for the 4-message private-coin
interactive protocol of `ProtocolDef.lean` and proves `proto_completeness`: whenever `x ∈ Lᶜ`,
the verifier accepts the honest prover on at least `2/3` of all private coin tapes.
-/

public section

namespace Papers.lipics_itcs_2021_29

open Finset Cslib Cslib.BitString Cslib.BitString.LinearHash Cslib.Complexity
open Cslib.Probability Turing.MultiTapeTM

section Completeness

variable (G : AuxInputFunction)
variable (R₀ : NonadaptiveOraclePPT (List Bool) Bool encBits encBool)
variable (q₀ : Polynomial ℕ)

/-! ### Honest Prover Strategy -/

/-- Honest prover strategy for `x ∈ Lᶜ`. -/
@[expose] noncomputable def honestProver (x : List Bool) : ℕ → List Bool → List Bool := by
  classical
  let P := paramsOf R₀ q₀
  let N := x.length
  let S := P.SPoly.eval N
  let qNum := P.qNumPoly.eval N
  let T := P.TPoly.eval N
  let m := P.mPoly.eval N
  let D := P.D N
  let rowW := m * P.DPoly.eval N
  let witW := P.slbWitSlotPoly.eval N
  exact fun j hist =>
    let m₁ := hist.take (P.msg1Len.eval N)
    let c_u := m₁.take (P.lenU.eval N)
    let c_r := (m₁.drop (P.lenU.eval N)).take (P.lenR.eval N)
    let encZ := m₁.drop (P.lenU.eval N + P.lenR.eval N)
    let u := extractU R₀ q₀ N c_u
    let zOf : ℕ → Option (List Bool) := fun t =>
      decodeOptBits (q₀.eval N) (listRow (P.zSlotPoly.eval N) t encZ)
    if j = 1 then
      let aBits : List Bool := (List.range (S * qNum)).map fun idx =>
        let s := idx / qNum
        let jj := idx % qNum
        match queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s c_r) jj with
        | none => false
        | some y => decide (isHeavy G R₀ q₀ x u y)
      let bBits : List Bool := ((List.range T).map fun t =>
        let b_t := Nat.log 2 (cnt R₀ q₀ x (zOf t) ^ m)
        List.replicate b_t true ++ List.replicate (rowW - b_t) false).flatten
      aBits ++ bBits
    else
      let m₂ := (hist.drop (P.msg1Len.eval N)).take (P.msg2Len.eval N)
      let m₃ := (hist.drop (P.msg1Len.eval N + P.msg2Len.eval N)).take (P.msg3Len.eval N)
      let c_slb := m₃.take (P.lenSLB.eval N)
      let c_hash := (m₃.drop (P.lenSLB.eval N)).take (P.lenHash.eval N)
      let hValPad := m₃.drop (P.lenSLB.eval N + P.lenHash.eval N)
      let M_hash := computeMhash R₀ q₀ N m₂
      let hVal := hValPad.take M_hash
      let wits1 : List Bool := ((List.range (S * qNum)).map fun slot =>
        let s := slot / qNum
        let jj := slot % qNum
        if m₂.getD slot false then
          match queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s c_r) jj with
          | none => List.replicate witW false
          | some y =>
            match findK G y with
            | none => List.replicate witW false
            | some k =>
              if isTiny G R₀ q₀ N k then List.replicate witW false
              else
                let hExp := (P.theta N u + m * D + 4) -
                  m * (P.bK N + P.bB N + hsgInputLen G k)
                let seedBlk := listRow (P.slbSeedSlotPoly.eval N) slot c_slb
                if h : ∃ w : BitString witW,
                    slbPowerAmplified (P.RSlb N) m D hExp (P.seedStridePoly.eval N)
                      (P.witStridePoly.eval N) (fun w' => decide (emit R₀ q₀ x w' = some y))
                      seedBlk (List.ofFn w) = true then
                  List.ofFn (Classical.choose h)
                else List.replicate witW false
        else List.replicate witW false).flatten
      let wits2 : List Bool := ((List.range T).map fun t =>
        let b_t := decodeBt R₀ q₀ N m₂ t
        if b_t = 0 then List.replicate witW false
        else
          let slot := S * qNum + t
          let seedBlk := listRow (P.slbSeedSlotPoly.eval N) slot c_slb
          if h : ∃ w : BitString witW,
              slbPowerAmplified (P.RSlb N) (5 * m) D (5 * b_t - 2) (P.seedStridePoly.eval N)
                (P.witStridePoly.eval N) (fun w' => decide (emit R₀ q₀ x w' = zOf t))
                seedBlk (List.ofFn w) = true then
            List.ofFn (Classical.choose h)
          else List.replicate witW false).flatten
      let wRec : List Bool :=
        if h : ∃ W' : BitString (T * D),
            W' ∈ fiberOmega R₀ q₀ x (fun t : Fin T => zOf t.val) ∧
            wordAffineHash M_hash c_hash (List.ofFn W') = hVal then
          List.ofFn (Classical.choose h) ++ List.replicate (P.lenW.eval N - T * D) false
        else List.replicate (P.lenW.eval N) false
      wits1 ++ wits2 ++ wRec

/-! ### Completeness Bad-Event Predicates and Bounds -/

private noncomputable def compZ (x : List Bool)
    (cw : BitString ((paramsOf R₀ q₀).lenW.eval x.length))
    (i : Fin ((paramsOf R₀ q₀).TPoly.eval x.length)) : Option (List Bool) :=
  emit R₀ q₀ x (List.ofFn (BitString.block
    (BitString.ofList ((paramsOf R₀ q₀).TPoly.eval x.length * (paramsOf R₀ q₀).D x.length)
      (List.ofFn cw)) i))

private noncomputable def compB (x : List Bool)
    (cw : BitString ((paramsOf R₀ q₀).lenW.eval x.length))
    (i : Fin ((paramsOf R₀ q₀).TPoly.eval x.length)) : ℕ :=
  Nat.log 2 (cnt R₀ q₀ x (compZ R₀ q₀ x cw i) ^ (paramsOf R₀ q₀).mPoly.eval x.length)

private noncomputable def compM (x : List Bool)
    (cw : BitString ((paramsOf R₀ q₀).lenW.eval x.length)) : ℕ :=
  ((∑ i : Fin ((paramsOf R₀ q₀).TPoly.eval x.length), compB R₀ q₀ x cw i) +
    (paramsOf R₀ q₀).TPoly.eval x.length) / (paramsOf R₀ q₀).mPoly.eval x.length + 12

private theorem compB_le (x : List Bool)
    (cw : BitString ((paramsOf R₀ q₀).lenW.eval x.length))
    (i : Fin ((paramsOf R₀ q₀).TPoly.eval x.length)) :
    compB R₀ q₀ x cw i ≤
      (paramsOf R₀ q₀).mPoly.eval x.length * (paramsOf R₀ q₀).D x.length := by
  dsimp only [compB]
  have hcnt_le : cnt R₀ q₀ x (compZ R₀ q₀ x cw i) ≤ 2 ^ (paramsOf R₀ q₀).D x.length := by
    calc _ ≤ #(univ : Finset (BitString ((paramsOf R₀ q₀).D x.length))) := card_le_univ _
      _ = 2 ^ (paramsOf R₀ q₀).D x.length := by simp [Fintype.card_fin, Fintype.card_bool]
  have hpow : cnt R₀ q₀ x (compZ R₀ q₀ x cw i) ^ (paramsOf R₀ q₀).mPoly.eval x.length ≤
      2 ^ ((paramsOf R₀ q₀).mPoly.eval x.length * (paramsOf R₀ q₀).D x.length) :=
    (Nat.pow_le_pow_left hcnt_le _).trans (by rw [← pow_mul, mul_comm])
  exact (Nat.log_mono_right hpow).trans (by rw [Nat.log_pow (by decide : 1 < 2)])

private def compBadSlot (x : List Bool)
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
        isHeavy G R₀ q₀ x u y ∧
        0 < (P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k) ∧
        ¬ ∃ wits : BitString (P.slbWitSlotPoly.eval N),
          slbPowerAmplified (P.RSlb N) m D
            ((P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k))
            (P.seedStridePoly.eval N) (P.witStridePoly.eval N)
            (fun w => decide (emit R₀ q₀ x w = some y))
            (List.ofFn sBlk) (List.ofFn wits) = true
  else
    ∃ ht : slot.val - S * qNum < T,
      let b_t := compB R₀ q₀ x cw ⟨slot.val - S * qNum, ht⟩
      0 < b_t ∧
      ¬ ∃ wits : BitString (P.slbWitSlotPoly.eval N),
        slbPowerAmplified (P.RSlb N) (5 * m) D (5 * b_t - 2) (P.seedStridePoly.eval N)
          (P.witStridePoly.eval N)
          (fun w => decide (emit R₀ q₀ x w = compZ R₀ q₀ x cw ⟨slot.val - S * qNum, ht⟩))
          (List.ofFn sBlk) (List.ofFn wits) = true

private theorem card_compBadSLB_le (x : List Bool)
    (cu : BitString ((paramsOf R₀ q₀).lenU.eval x.length))
    (cr : BitString ((paramsOf R₀ q₀).lenR.eval x.length))
    (cw : BitString ((paramsOf R₀ q₀).lenW.eval x.length)) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let _ := Classical.decPred fun cslb : BitString (P.lenSLB.eval N) =>
      ∃ slot : Fin (P.numSLBPoly.eval N),
        compBadSlot G R₀ q₀ x cu cr cw slot (slbBlock R₀ q₀ N cslb slot)
    1000 * #{cslb : BitString (P.lenSLB.eval N) |
        ∃ slot : Fin (P.numSLBPoly.eval N),
          compBadSlot G R₀ q₀ x cu cr cw slot (slbBlock R₀ q₀ N cslb slot)} ≤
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
  convert card_union_slb_slots_le R₀ q₀ N (compBadSlot G R₀ q₀ x cu cr cw) fun slot => ?_
  by_cases h1 : slot.val < S * qNum
  · cases hq : queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) (slot.val / qNum) (List.ofFn cr))
        (slot.val % qNum) with
    | none =>
      have hemp : #{sBlk | compBadSlot G R₀ q₀ x cu cr cw slot sBlk} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro sBlk _ h; unfold compBadSlot at h
        dsimp only [P, N, S, qNum] at h1 hq
        simp only [h1, ↓reduceIte, hq] at h
      rw [hemp]; simp
    | some y =>
      cases hfk : findK G y with
      | none =>
        have hemp : #{sBlk | compBadSlot G R₀ q₀ x cu cr cw slot sBlk} = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro sBlk _ h; unfold compBadSlot at h
          dsimp only [P, N, S, qNum] at h1 hq
          simp only [h1, ↓reduceIte, hq, hfk] at h
        rw [hemp]; simp
      | some k =>
        by_cases hH : isHeavy G R₀ q₀ x u y
        · by_cases hpos : 0 < (P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k)
          · have hlt : m * (P.bK N + P.bB N + hsgInputLen G k) <
                P.theta N u + m * D + 4 := by omega
            have hS := slb_completeness_of_heavy G R₀ q₀ x (extractU_lt_K R₀ q₀ N _) hH hfk hlt
            have hhh := P.hExp1_le_Hmax N u (m * (P.bK N + P.bB N + hsgInputLen G k))
              (extractU_lt_K R₀ q₀ N _)
            have hhk := P.witStride_ge_m N
            have hcard_eq : #(univ.filter fun w : BitString D =>
                decide (emit R₀ q₀ x (List.ofFn w) = some y) = true) = cnt R₀ q₀ x (some y) := by
              simp only [cnt_eq, decide_eq_true_eq]; congr 1
            have hS' : 4 * 2 ^ ((P.theta N u + m * D + 4) -
                m * (P.bK N + P.bB N + hsgInputLen G k)) ≤
                (#(univ.filter fun w : BitString D =>
                  decide (emit R₀ q₀ x (List.ofFn w) = some y) = true)) ^ m := by
              rw [hcard_eq]; exact hS
            have hfilt : #{sBlk | compBadSlot G R₀ q₀ x cu cr cw slot sBlk} =
              #{sBlk : BitString (P.slbSeedSlotPoly.eval N) |
                ¬ ∃ wits : BitString (P.slbWitSlotPoly.eval N),
                  slbPowerAmplified (P.RSlb N) m D
                    ((P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k))
                    (P.seedStridePoly.eval N) (P.witStridePoly.eval N)
                    (fun w => decide (emit R₀ q₀ x w = some y))
                    (List.ofFn sBlk) (List.ofFn wits) = true} := by
              congr 1; ext sBlk; simp only [mem_filter, mem_univ, true_and]
              unfold compBadSlot
              dsimp only [P, N, S, qNum, m, D, u] at h1 hq hH hpos ⊢
              simp only [h1, ↓reduceIte, hq, hfk, hH, hpos, true_and]
            rw [hfilt]
            convert card_slot_slb_completeness_le R₀ q₀ N m
              ((P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k)) hpos hhh hhk
              (fun w => decide (emit R₀ q₀ x w = some y)) hS'
          · have hemp : #{sBlk | compBadSlot G R₀ q₀ x cu cr cw slot sBlk} = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              intro sBlk _ h; unfold compBadSlot at h
              dsimp only [P, N, S, qNum, m, D, u] at h1 hq hpos
              simp only [h1, ↓reduceIte, hq, hfk] at h; exact hpos h.2.1
            rw [hemp]; simp
        · have hemp : #{sBlk | compBadSlot G R₀ q₀ x cu cr cw slot sBlk} = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            intro sBlk _ h; unfold compBadSlot at h
            dsimp only [P, N, S, qNum, u] at h1 hq hH
            simp only [h1, ↓reduceIte, hq, hfk] at h; exact hH h.1
          rw [hemp]; simp
  · by_cases ht : slot.val - S * qNum < T
    · let tFin : Fin T := ⟨slot.val - S * qNum, ht⟩
      by_cases hbt : 0 < compB R₀ q₀ x cw tFin
      · have hcnt_pos : 0 < cnt R₀ q₀ x (compZ R₀ q₀ x cw tFin) := by
          refine Finset.card_pos.mpr
            ⟨BitString.block (BitString.ofList (T * D) (List.ofFn cw)) tFin, ?_⟩
          rw [mem_filter]; exact ⟨mem_univ _, rfl⟩
        have hbt_le := compB_le R₀ q₀ x cw tFin
        have h5pos : 0 < 5 * compB R₀ q₀ x cw tFin - 2 := by omega
        have hhh := P.hExp2_le_Hmax N (compB R₀ q₀ x cw tFin) hbt_le
        have hhk := P.witStride_ge_5m N
        have hpow_b : 2 ^ compB R₀ q₀ x cw tFin ≤ cnt R₀ q₀ x (compZ R₀ q₀ x cw tFin) ^ m :=
          Nat.pow_log_le_self 2 (by positivity)
        have hS : 4 * 2 ^ (5 * compB R₀ q₀ x cw tFin - 2) ≤
            cnt R₀ q₀ x (compZ R₀ q₀ x cw tFin) ^ (5 * m) := by
          calc 4 * 2 ^ (5 * compB R₀ q₀ x cw tFin - 2)
              = 2 ^ 2 * 2 ^ (5 * compB R₀ q₀ x cw tFin - 2) := by norm_num
            _ = 2 ^ (5 * compB R₀ q₀ x cw tFin) := by rw [← pow_add]; congr 1; omega
            _ = (2 ^ compB R₀ q₀ x cw tFin) ^ 5 := by rw [← pow_mul, mul_comm]
            _ ≤ (cnt R₀ q₀ x (compZ R₀ q₀ x cw tFin) ^ m) ^ 5 := Nat.pow_le_pow_left hpow_b 5
            _ = cnt R₀ q₀ x (compZ R₀ q₀ x cw tFin) ^ (5 * m) := by rw [← pow_mul, mul_comm]
        have hcard_eq : #(univ.filter fun w : BitString D =>
            decide (emit R₀ q₀ x (List.ofFn w) = compZ R₀ q₀ x cw tFin) = true) =
            cnt R₀ q₀ x (compZ R₀ q₀ x cw tFin) := by
          simp only [cnt_eq, decide_eq_true_eq]; congr 1
        have hS' : 4 * 2 ^ (5 * compB R₀ q₀ x cw tFin - 2) ≤
            (#(univ.filter fun w : BitString D =>
              decide (emit R₀ q₀ x (List.ofFn w) = compZ R₀ q₀ x cw tFin) = true)) ^ (5 * m) := by
          rw [hcard_eq]; exact hS
        have hfilt : #{sBlk | compBadSlot G R₀ q₀ x cu cr cw slot sBlk} =
          #{sBlk : BitString (P.slbSeedSlotPoly.eval N) |
            ¬ ∃ wits : BitString (P.slbWitSlotPoly.eval N),
              slbPowerAmplified (P.RSlb N) (5 * m) D (5 * compB R₀ q₀ x cw tFin - 2)
                (P.seedStridePoly.eval N) (P.witStridePoly.eval N)
                (fun w => decide (emit R₀ q₀ x w = compZ R₀ q₀ x cw tFin))
                (List.ofFn sBlk) (List.ofFn wits) = true} := by
          congr 1; ext sBlk; simp only [mem_filter, mem_univ, true_and]
          unfold compBadSlot; dsimp only [P, N, S, qNum, T, m, D] at h1 ht hbt ⊢
          simp only [h1, ↓reduceIte]
          exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨ht, hbt, h⟩⟩
        rw [hfilt]
        convert card_slot_slb_completeness_le R₀ q₀ N (5 * m) (5 * compB R₀ q₀ x cw tFin - 2)
          h5pos hhh hhk (fun w => decide (emit R₀ q₀ x w = compZ R₀ q₀ x cw tFin)) hS'
      · have hemp : #{sBlk | compBadSlot G R₀ q₀ x cu cr cw slot sBlk} = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro sBlk _ h; unfold compBadSlot at h
          dsimp only [P, N, S, qNum, T] at h1 ht hbt
          simp only [h1, ↓reduceIte] at h
          obtain ⟨_, hbt_pos, _⟩ := h; exact hbt hbt_pos
        rw [hemp]; simp
    · have hemp : #{sBlk | compBadSlot G R₀ q₀ x cu cr cw slot sBlk} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro sBlk _ h; unfold compBadSlot at h
        dsimp only [P, N, S, qNum, T] at h1 ht
        simp only [h1, ↓reduceIte] at h
        obtain ⟨ht', _⟩ := h; exact ht ht'
      rw [hemp]; simp

private theorem card_compBadHash_le (x : List Bool)
    (cw : BitString ((paramsOf R₀ q₀).lenW.eval x.length)) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let W := BitString.ofList (P.TPoly.eval N * P.D N) (List.ofFn cw)
    let _ := Classical.decPred fun chash : BitString (P.lenHash.eval N) =>
      ∃ W' ∈ fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw), W' ≠ W ∧
        wordAffineHash (compM R₀ q₀ x cw) (List.ofFn chash) (List.ofFn W') =
          wordAffineHash (compM R₀ q₀ x cw) (List.ofFn chash) (List.ofFn W)
    2048 * #{chash : BitString (P.lenHash.eval N) |
        ∃ W' ∈ fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw), W' ≠ W ∧
          wordAffineHash (compM R₀ q₀ x cw) (List.ofFn chash) (List.ofFn W') =
            wordAffineHash (compM R₀ q₀ x cw) (List.ofFn chash) (List.ofFn W)} ≤
      2 ^ P.lenHash.eval N := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀
  let N := x.length
  let T := P.TPoly.eval N
  let m := P.mPoly.eval N
  let D := P.D N
  let W := BitString.ofList (T * D) (List.ofFn cw)
  let Mh := compM R₀ q₀ x cw
  have hTpos : 0 < T := P.TPoly_pos N
  have hmpos : 0 < m := P.mPoly_pos N
  have hsumB_le : ∑ i : Fin T, compB R₀ q₀ x cw i ≤ T * (m * D) := by
    calc ∑ i : Fin T, compB R₀ q₀ x cw i
        ≤ ∑ _i : Fin T, (m * D) := sum_le_sum fun i _ => compB_le R₀ q₀ x cw i
      _ = T * (m * D) := by simp
  have hMh_le : Mh ≤ P.MubPoly.eval N := P.Mhash_le_Mub N _ hsumB_le
  have hseed_le : Mh * (T * D) + Mh ≤ P.lenHash.eval N := by
    have hTD : T * D ≤ T * P.DPoly.eval N := Nat.mul_le_mul_left _ (P.D_le_DPoly N)
    simp only [CollapseParams.lenHash_eq, Polynomial.eval_add, Polynomial.eval_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hMh_le hTD) hMh_le
  have hOm_pow : (#(fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw))) ^ m <
      2 ^ (m * ((∑ i : Fin T, compB R₀ q₀ x cw i + T) / m + 1)) := by
    rw [card_fiberOmega, ← Finset.prod_pow]
    have hlt_each : ∀ i : Fin T,
        cnt R₀ q₀ x (compZ R₀ q₀ x cw i) ^ m < 2 ^ (compB R₀ q₀ x cw i + 1) := fun i =>
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hprod_lt : ∏ i : Fin T, cnt R₀ q₀ x (compZ R₀ q₀ x cw i) ^ m <
        ∏ i : Fin T, 2 ^ (compB R₀ q₀ x cw i + 1) :=
      nat_prod_lt_prod ⟨⟨0, hTpos⟩, mem_univ _⟩ (fun i _ => hlt_each i)
    have hprod_eq : ∏ i : Fin T, 2 ^ (compB R₀ q₀ x cw i + 1) =
        2 ^ (∑ i : Fin T, compB R₀ q₀ x cw i + T) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have hdiv_lt : ∑ i : Fin T, compB R₀ q₀ x cw i + T <
        m * ((∑ i : Fin T, compB R₀ q₀ x cw i + T) / m + 1) := by
      have := Nat.div_add_mod (∑ i : Fin T, compB R₀ q₀ x cw i + T) m
      have := Nat.mod_lt (∑ i : Fin T, compB R₀ q₀ x cw i + T) hmpos
      nlinarith
    exact hprod_lt.trans (by rw [hprod_eq]; exact Nat.pow_lt_pow_right (by decide) hdiv_lt)
  have hOm_le : 2048 * #(fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw)) ≤ 2 ^ Mh := by
    have h1 : #(fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw)) <
        2 ^ ((∑ i : Fin T, compB R₀ q₀ x cw i + T) / m + 1) := by
      by_contra hge
      have hp := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) m
      rw [← pow_mul, mul_comm _ m] at hp
      omega
    have hexp : 11 + ((∑ i : Fin T, compB R₀ q₀ x cw i + T) / m + 1) = Mh := by
      dsimp only [Mh, compM, T, m, P, N]; omega
    calc 2048 * #(fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw))
        ≤ 2 ^ 11 * 2 ^ ((∑ i : Fin T, compB R₀ q₀ x cw i + T) / m + 1) :=
          Nat.mul_le_mul_left 2048 h1.le
      _ = 2 ^ Mh := by rw [← pow_add, hexp]
  have hcoll := productHash_collision_card_le (M := Mh) (fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw)) W
  have htake := BitString.card_filter_take hseed_le (fun u : List Bool =>
    ∃ W' ∈ fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw), W' ≠ W ∧
      LinearHash.affineHash (unpackAffineSeed Mh (T * D) u) W' =
        LinearHash.affineHash (unpackAffineSeed Mh (T * D) u) W)
  have hfilter_eq : #{chash : BitString (P.lenHash.eval N) |
        ∃ W' ∈ fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw), W' ≠ W ∧
          wordAffineHash Mh (List.ofFn chash) (List.ofFn W') =
            wordAffineHash Mh (List.ofFn chash) (List.ofFn W)} =
      #{chash : BitString (P.lenHash.eval N) |
        ∃ W' ∈ fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw), W' ≠ W ∧
          LinearHash.affineHash
            (unpackAffineSeed Mh (T * D) ((List.ofFn chash).take (Mh * (T * D) + Mh))) W' =
          LinearHash.affineHash
            (unpackAffineSeed Mh (T * D) ((List.ofFn chash).take (Mh * (T * D) + Mh))) W} := by
    congr 1; ext chash
    simp only [mem_filter, mem_univ, true_and, wordAffineHash_eq_ofFn, unpackAffineSeed_take]
    constructor <;> rintro ⟨W', hW', hne, heq⟩ <;> refine ⟨W', hW', hne, ?_⟩
    · exact List.ofFn_injective heq
    · exact congrArg List.ofFn heq
  have hpowH : 2 ^ P.lenHash.eval N =
      2 ^ (P.lenHash.eval N - (Mh * (T * D) + Mh)) * 2 ^ (Mh * (T * D) + Mh) := by
    rw [← pow_add, Nat.sub_add_cancel hseed_le]
  have hscale : 2 ^ Mh * (2048 * #{r : BitString (Mh * (T * D) + Mh) |
      ∃ W' ∈ fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw), W' ≠ W ∧
        LinearHash.affineHash (affineSeedEquiv Mh (T * D) r) W' =
          LinearHash.affineHash (affineSeedEquiv Mh (T * D) r) W}) ≤
      2 ^ Mh * 2 ^ (Mh * (T * D) + Mh) := by
    calc 2 ^ Mh * (2048 * _)
        = 2048 * (2 ^ Mh * _) := by ring
      _ ≤ 2048 * (#(fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw)) * 2 ^ (Mh * (T * D) + Mh)) :=
          Nat.mul_le_mul_left 2048 hcoll
      _ = (2048 * #(fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw))) * 2 ^ (Mh * (T * D) + Mh) := by ring
      _ ≤ 2 ^ Mh * 2 ^ (Mh * (T * D) + Mh) := Nat.mul_le_mul_right _ hOm_le
  have h2048_r : 2048 * #{r : BitString (Mh * (T * D) + Mh) |
      ∃ W' ∈ fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw), W' ≠ W ∧
        LinearHash.affineHash (unpackAffineSeed Mh (T * D) (List.ofFn r)) W' =
          LinearHash.affineHash (unpackAffineSeed Mh (T * D) (List.ofFn r)) W} ≤
      2 ^ (Mh * (T * D) + Mh) := by
    simpa only [affineSeedEquiv_apply] using
      Nat.le_of_mul_le_mul_left hscale (Nat.two_pow_pos Mh)
  have hres : 2048 * #{chash : BitString (P.lenHash.eval N) |
        ∃ W' ∈ fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw), W' ≠ W ∧
          wordAffineHash Mh (List.ofFn chash) (List.ofFn W') =
            wordAffineHash Mh (List.ofFn chash) (List.ofFn W)} ≤ 2 ^ P.lenHash.eval N := by
    rw [hfilter_eq, htake, hpowH]
    calc 2048 * (2 ^ (P.lenHash.eval N - (Mh * (T * D) + Mh)) * _)
        = 2 ^ (P.lenHash.eval N - (Mh * (T * D) + Mh)) * (2048 * _) := by ring
      _ ≤ 2 ^ (P.lenHash.eval N - (Mh * (T * D) + Mh)) * 2 ^ (Mh * (T * D) + Mh) :=
          Nat.mul_le_mul_left _ h2048_r
  convert hres

/-! ### Modular Acceptance Lemmas for the Honest Prover -/

private noncomputable def honestABits (x : List Bool)
    (cu : BitString ((paramsOf R₀ q₀).lenU.eval x.length))
    (cr : BitString ((paramsOf R₀ q₀).lenR.eval x.length)) : List Bool := by
  classical
  let P := paramsOf R₀ q₀
  let N := x.length
  let S := P.SPoly.eval N
  let qNum := P.qNumPoly.eval N
  let u := extractU R₀ q₀ N (List.ofFn cu)
  exact (List.range (S * qNum)).map fun idx =>
    match queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) (idx / qNum) (List.ofFn cr))
        (idx % qNum) with
    | none => false
    | some y => decide (isHeavy G R₀ q₀ x u y)

private noncomputable def honestBRows (x : List Bool)
    (cw : BitString ((paramsOf R₀ q₀).lenW.eval x.length)) : List (List Bool) :=
  let P := paramsOf R₀ q₀
  let N := x.length
  let T := P.TPoly.eval N
  let rowW := P.mPoly.eval N * P.DPoly.eval N
  (List.range T).map fun i =>
    let b_t := Nat.log 2 (cnt R₀ q₀ x
      (emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn cw) i)) ^ P.mPoly.eval N)
    List.replicate b_t true ++ List.replicate (rowW - b_t) false

private theorem honest_m2_spec
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length)
    (x : List Bool) (c : BitString ((paramsOf R₀ q₀).protoRho.eval x.length)) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let t := coinEquiv P N c
    let u := extractU R₀ q₀ N (List.ofFn t.1)
    let m₁ := protoMsg R₀ q₀ (x, List.ofFn c, 0, [])
    let m₂ := List.ofFn (BitString.ofList (P.msg2Len.eval N) (honestProver G R₀ q₀ x 1 m₁))
    (∀ i : Fin (P.TPoly.eval N),
      decodeOptBits (q₀.eval N)
        (listRow (P.zSlotPoly.eval N) i.val (m₁.drop (P.lenU.eval N + P.lenR.eval N))) =
        compZ R₀ q₀ x t.2.2.1 i) ∧
    (∀ s < P.SPoly.eval N, ∀ j < P.qNumPoly.eval N,
      m₂.getD (s * P.qNumPoly.eval N + j) false = true ↔
        ∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s (List.ofFn t.2.1)) j = some y ∧
          isHeavy G R₀ q₀ x u y) ∧
    (∀ i : Fin (P.TPoly.eval N), decodeBt R₀ q₀ N m₂ i.val = compB R₀ q₀ x t.2.2.1 i) ∧
    computeMhash R₀ q₀ N m₂ = compM R₀ q₀ x t.2.2.1 := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀; let N := x.length
  let S := P.SPoly.eval N; let qNum := P.qNumPoly.eval N; let T := P.TPoly.eval N
  let m := P.mPoly.eval N; let D := P.D N; let rowW := m * P.DPoly.eval N
  let t := coinEquiv P N c
  let u := extractU R₀ q₀ N (List.ofFn t.1)
  let m₁ := protoMsg R₀ q₀ (x, List.ofFn c, 0, [])
  let m₂ := List.ofFn (BitString.ofList (P.msg2Len.eval N) (honestProver G R₀ q₀ x 1 m₁))
  have ⟨hcU, hcR, hcW, _, _⟩ := coinSlices_ofFn R₀ q₀ N c
  have hm1Len : m₁.length = P.msg1Len.eval N :=
    length_protoMsg_zero R₀ q₀ x (List.ofFn c) (by simp)
  have hm1_eq : m₁ = List.ofFn t.1 ++ List.ofFn t.2.1 ++
      ((List.range T).map fun i =>
        encodeOptBits (q₀.eval N)
          (emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn t.2.2.1) i))).flatten := by
    change protoMsg R₀ q₀ (x, List.ofFn c, 0, []) = _
    rw [protoMsg_eq]
    simp only [↓reduceIte]
    change coinU R₀ q₀ x.length (List.ofFn c) ++ coinR R₀ q₀ x.length (List.ofFn c) ++
      ((List.range (P.TPoly.eval x.length)).map fun t => encodeOptBits (q₀.eval x.length)
        (emit R₀ q₀ x (secretWt R₀ q₀ x.length (coinW R₀ q₀ x.length (List.ofFn c)) t))).flatten = _
    rw [hcU, hcR, hcW]
  have hm1_u : m₁.take (P.lenU.eval N) = List.ofFn t.1 := by
    rw [hm1_eq, List.append_assoc, List.take_left' List.length_ofFn]
  have hm1_r : (m₁.drop (P.lenU.eval N)).take (P.lenR.eval N) = List.ofFn t.2.1 := by
    rw [hm1_eq, List.append_assoc, List.drop_left' List.length_ofFn,
      List.take_left' List.length_ofFn]
  have hm1_z : m₁.drop (P.lenU.eval N + P.lenR.eval N) =
      ((List.range T).map fun i =>
        encodeOptBits (q₀.eval N)
          (emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn t.2.2.1) i))).flatten := by
    rw [hm1_eq, List.drop_left' (by simp)]
  have hsecWt_eq : ∀ i : Fin T,
      emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn t.2.2.1) i.val) = compZ R₀ q₀ x t.2.2.1 i := by
    intro i; rw [← ofFn_secretWtBit R₀ q₀ N t.2.2.1 i]; rfl
  have hdecZ : ∀ i : Fin T,
      decodeOptBits (q₀.eval N)
        (listRow (P.zSlotPoly.eval N) i.val (m₁.drop (P.lenU.eval N + P.lenR.eval N))) =
        compZ R₀ q₀ x t.2.2.1 i := by
    intro i
    rw [hm1_z]
    have hrow := listRow_flatten_fixed (P.zSlotPoly.eval N)
      ((List.range T).map fun idx =>
        encodeOptBits (q₀.eval N) (emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn t.2.2.1) idx)))
      (fun l hl => by
        rw [List.mem_map] at hl; obtain ⟨idx, _, rfl⟩ := hl
        simp [length_encodeOptBits, P, paramsOf_eq, CollapseParams.zSlotPoly_eq])
      (i := i.val) (by simp [i.isLt])
    rw [hrow]
    simp only [List.getElem_map, List.getElem_range, hsecWt_eq i]
    exact decodeOptBits_encodeOptBits (q₀.eval N) _
      (fun y hy => emit_length_le R₀ q₀ hqBound x _ y hy)
  have hmD_le_rowW : m * D ≤ rowW := Nat.mul_le_mul_left m (P.D_le_DPoly N)
  have hraw2 : honestProver G R₀ q₀ x 1 m₁ =
      honestABits G R₀ q₀ x t.1 t.2.1 ++ (honestBRows R₀ q₀ x t.2.2.1).flatten := by
    dsimp only [honestProver, honestABits, honestBRows]
    rw [List.take_of_length_le hm1Len.le, hm1_u, hm1_r]
    simp only [↓reduceIte]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    have hd := hdecZ ⟨i, hi⟩
    change List.replicate
      (Nat.log 2 (cnt R₀ q₀ x (decodeOptBits (q₀.eval N)
        (listRow (P.zSlotPoly.eval N) i (m₁.drop (P.lenU.eval N + P.lenR.eval N)))) ^ m))
      true ++ List.replicate
      (rowW - Nat.log 2 (cnt R₀ q₀ x (decodeOptBits (q₀.eval N)
        (listRow (P.zSlotPoly.eval N) i (m₁.drop (P.lenU.eval N + P.lenR.eval N)))) ^ m))
      false = _
    rw [hd, ← hsecWt_eq ⟨i, hi⟩]
  have haLen : (honestABits G R₀ q₀ x t.1 t.2.1).length = S * qNum := by
    simp [honestABits, S, qNum, P, N]
  have hbRowLen : ∀ l ∈ honestBRows R₀ q₀ x t.2.2.1, l.length = rowW := by
    intro l hl
    dsimp only [honestBRows] at hl
    rw [List.mem_map] at hl; obtain ⟨i, hi, rfl⟩ := hl
    rw [List.mem_range] at hi
    rw [hsecWt_eq ⟨i, hi⟩, List.length_append, List.length_replicate, List.length_replicate]
    have hble : compB R₀ q₀ x t.2.2.1 ⟨i, hi⟩ ≤ rowW :=
      (compB_le R₀ q₀ x t.2.2.1 ⟨i, hi⟩).trans hmD_le_rowW
    change compB R₀ q₀ x t.2.2.1 ⟨i, hi⟩ + (rowW - compB R₀ q₀ x t.2.2.1 ⟨i, hi⟩) = rowW
    omega
  have hbLen : (honestBRows R₀ q₀ x t.2.2.1).flatten.length = T * rowW := by
    rw [List.length_flatten]
    have hc : (honestBRows R₀ q₀ x t.2.2.1).map List.length = List.replicate T rowW := by
      refine List.ext_getElem (by simp [honestBRows, T, P, N]) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact hbRowLen _ (List.getElem_mem _)
    rw [hc, List.sum_replicate, smul_eq_mul]
  have hm2_eq : m₂ = honestABits G R₀ q₀ x t.1 t.2.1 ++ (honestBRows R₀ q₀ x t.2.2.1).flatten := by
    dsimp only [m₂]
    rw [hraw2]
    refine BitString.ofFn_ofList ?_
    rw [List.length_append, haLen, hbLen]
    simp [CollapseParams.msg2Len_eq, S, qNum, T, rowW, m, P, N]
  have hm2_getD : ∀ s < S, ∀ j < qNum,
      m₂.getD (s * qNum + j) false = true ↔
        ∃ y, queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s (List.ofFn t.2.1)) j = some y ∧
          isHeavy G R₀ q₀ x u y := by
    intro s hs j hj
    have hqNum_pos : 0 < qNum := Nat.zero_lt_of_lt hj
    have hidx : s * qNum + j < S * qNum := by
      have : (s + 1) * qNum ≤ S * qNum := Nat.mul_le_mul_right qNum hs
      nlinarith
    rw [hm2_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some, honestABits, List.getElem_map, List.getElem_range]
    have hdiv : (s * qNum + j) / qNum = s := by
      rw [Nat.mul_comm, Nat.mul_add_div hqNum_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (s * qNum + j) % qNum = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    change (match queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) ((s * qNum + j) / qNum)
        (List.ofFn t.2.1)) ((s * qNum + j) % qNum) with
      | none => false | some y => _) = true ↔ _
    rw [hdiv, hmod]
    cases hq : queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s (List.ofFn t.2.1)) j with
    | none => simp
    | some y =>
      simp only [decide_eq_true_eq, Option.some.injEq, exists_eq_left']; exact Iff.rfl
  have hdecBt : ∀ i : Fin T, decodeBt R₀ q₀ N m₂ i.val = compB R₀ q₀ x t.2.2.1 i := by
    intro i
    rw [decodeBt_eq]; dsimp only
    rw [hm2_eq, List.drop_left' haLen]
    have hi_len : i.val < (honestBRows R₀ q₀ x t.2.2.1).length := by
      simp only [honestBRows, List.length_map, List.length_range]; exact i.isLt
    have hrow := listRow_flatten_fixed rowW (honestBRows R₀ q₀ x t.2.2.1) hbRowLen hi_len
    change min (m * D) ((listRow rowW i.val (honestBRows R₀ q₀ x t.2.2.1).flatten).count true) =
      compB R₀ q₀ x t.2.2.1 i
    rw [hrow]
    have hget : (honestBRows R₀ q₀ x t.2.2.1)[i.val]'hi_len =
        List.replicate (compB R₀ q₀ x t.2.2.1 i) true ++
          List.replicate (rowW - compB R₀ q₀ x t.2.2.1 i) false := by
      change (List.map (fun idx =>
        let b_t := Nat.log 2 (cnt R₀ q₀ x
          (emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn t.2.2.1) idx)) ^ m)
        List.replicate b_t true ++ List.replicate (rowW - b_t) false)
        (List.range T))[i.val]'(by simp [i.isLt]) = _
      rw [List.getElem_map, List.getElem_range]
      simp only [hsecWt_eq i]; rfl
    rw [hget, List.count_append, List.count_replicate, List.count_replicate]
    have hct : (if (true == true) = true then compB R₀ q₀ x t.2.2.1 i else 0) =
        compB R₀ q₀ x t.2.2.1 i := rfl
    have hcf : (if (false == true) = true then rowW - compB R₀ q₀ x t.2.2.1 i else 0) = 0 := rfl
    rw [hct, hcf, Nat.add_zero]
    exact Nat.min_eq_right (compB_le R₀ q₀ x t.2.2.1 i)
  have hMhash_eq : computeMhash R₀ q₀ N m₂ = compM R₀ q₀ x t.2.2.1 := by
    rw [computeMhash_eq]; dsimp only [compM]
    congr 3
    rw [← ofFn_fin_val_eq_range T, List.map_ofFn, List.sum_ofFn]
    exact sum_congr rfl fun i _ => hdecBt i
  exact ⟨hdecZ, hm2_getD, hdecBt, hMhash_eq⟩

private theorem honest_m4_parts
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length)
    (x : List Bool) (c : BitString ((paramsOf R₀ q₀).protoRho.eval x.length)) :
    let P := paramsOf R₀ q₀
    let N := x.length
    let S := P.SPoly.eval N
    let qNum := P.qNumPoly.eval N
    let T := P.TPoly.eval N
    let m := P.mPoly.eval N
    let D := P.D N
    let witW := P.slbWitSlotPoly.eval N
    let t := coinEquiv P N c
    let u := extractU R₀ q₀ N (List.ofFn t.1)
    let W := BitString.ofList (T * D) (List.ofFn t.2.2.1)
    let m₁ := protoMsg R₀ q₀ (x, List.ofFn c, 0, [])
    let m₂ := List.ofFn (BitString.ofList (P.msg2Len.eval N) (honestProver G R₀ q₀ x 1 m₁))
    let m₃ := protoMsg R₀ q₀ (x, List.ofFn c, 2, m₁ ++ m₂)
    let m₄ := List.ofFn (BitString.ofList (P.msg4Len.eval N)
      (honestProver G R₀ q₀ x 3 (m₁ ++ m₂ ++ m₃)))
    (∀ s < S, ∀ j < qNum, ∀ y k,
      queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s (List.ofFn t.2.1)) j = some y →
      findK G y = some k → isHeavy G R₀ q₀ x u y →
      (∃ w : BitString witW,
        slbPowerAmplified (P.RSlb N) m D
          ((P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k))
          (P.seedStridePoly.eval N) (P.witStridePoly.eval N)
          (fun w' => decide (emit R₀ q₀ x w' = some y))
          (listRow (P.slbSeedSlotPoly.eval N) (s * qNum + j) (List.ofFn t.2.2.2.1))
          (List.ofFn w) = true) →
      slbPowerAmplified (P.RSlb N) m D
        ((P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k))
        (P.seedStridePoly.eval N) (P.witStridePoly.eval N)
        (fun w' => decide (emit R₀ q₀ x w' = some y))
        (listRow (P.slbSeedSlotPoly.eval N) (s * qNum + j) (List.ofFn t.2.2.2.1))
        (listRow witW (s * qNum + j) m₄) = true) ∧
    (∀ i : Fin T, compB R₀ q₀ x t.2.2.1 i ≠ 0 →
      (∃ w : BitString witW,
        slbPowerAmplified (P.RSlb N) (5 * m) D (5 * compB R₀ q₀ x t.2.2.1 i - 2)
          (P.seedStridePoly.eval N) (P.witStridePoly.eval N)
          (fun w' => decide (emit R₀ q₀ x w' = compZ R₀ q₀ x t.2.2.1 i))
          (listRow (P.slbSeedSlotPoly.eval N) (S * qNum + i.val) (List.ofFn t.2.2.2.1))
          (List.ofFn w) = true) →
      slbPowerAmplified (P.RSlb N) (5 * m) D (5 * compB R₀ q₀ x t.2.2.1 i - 2)
        (P.seedStridePoly.eval N) (P.witStridePoly.eval N)
        (fun w' => decide (emit R₀ q₀ x w' = compZ R₀ q₀ x t.2.2.1 i))
        (listRow (P.slbSeedSlotPoly.eval N) (S * qNum + i.val) (List.ofFn t.2.2.2.1))
        (listRow witW (S * qNum + i.val) m₄) = true) ∧
    ((¬ ∃ W' ∈ fiberOmega R₀ q₀ x (compZ R₀ q₀ x t.2.2.1), W' ≠ W ∧
        wordAffineHash (compM R₀ q₀ x t.2.2.1) (List.ofFn t.2.2.2.2) (List.ofFn W') =
          wordAffineHash (compM R₀ q₀ x t.2.2.1) (List.ofFn t.2.2.2.2) (List.ofFn W)) →
      (m₄.drop (P.numSLBPoly.eval N * witW)).take (T * D) =
        secretW R₀ q₀ N (List.ofFn t.2.2.1)) := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀; let N := x.length
  let S := P.SPoly.eval N; let qNum := P.qNumPoly.eval N; let T := P.TPoly.eval N
  let m := P.mPoly.eval N; let D := P.D N; let witW := P.slbWitSlotPoly.eval N
  let t := coinEquiv P N c
  let u := extractU R₀ q₀ N (List.ofFn t.1)
  let W := BitString.ofList (T * D) (List.ofFn t.2.2.1)
  let m₁ := protoMsg R₀ q₀ (x, List.ofFn c, 0, [])
  let m₂ := List.ofFn (BitString.ofList (P.msg2Len.eval N) (honestProver G R₀ q₀ x 1 m₁))
  let m₃ := protoMsg R₀ q₀ (x, List.ofFn c, 2, m₁ ++ m₂)
  let m₄ := List.ofFn (BitString.ofList (P.msg4Len.eval N)
    (honestProver G R₀ q₀ x 3 (m₁ ++ m₂ ++ m₃)))
  have ⟨hcU, hcR, hcW, hcSLB, hcHash⟩ := coinSlices_ofFn R₀ q₀ N c
  have ⟨hdecZ, hm2_getD, hdecBt, hMhash_eq⟩ := honest_m2_spec G R₀ q₀ hqBound x c
  have hm1Len : m₁.length = P.msg1Len.eval N :=
    length_protoMsg_zero R₀ q₀ x (List.ofFn c) (by simp)
  have hm2Len : m₂.length = P.msg2Len.eval N := by simp [m₂]
  have hm3Len : m₃.length = P.msg3Len.eval N :=
    length_protoMsg_two R₀ q₀ x (List.ofFn c) (m₁ ++ m₂) (by simp)
  have hm1_eq : m₁ = List.ofFn t.1 ++ List.ofFn t.2.1 ++
      ((List.range T).map fun i =>
        encodeOptBits (q₀.eval N)
          (emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn t.2.2.1) i))).flatten := by
    change protoMsg R₀ q₀ (x, List.ofFn c, 0, []) = _
    rw [protoMsg_eq]; simp only [↓reduceIte]
    change coinU R₀ q₀ x.length (List.ofFn c) ++ coinR R₀ q₀ x.length (List.ofFn c) ++
      ((List.range (P.TPoly.eval x.length)).map fun t => encodeOptBits (q₀.eval x.length)
        (emit R₀ q₀ x (secretWt R₀ q₀ x.length (coinW R₀ q₀ x.length (List.ofFn c)) t))).flatten = _
    rw [hcU, hcR, hcW]
  have hm1_u : m₁.take (P.lenU.eval N) = List.ofFn t.1 := by
    rw [hm1_eq, List.append_assoc, List.take_left' List.length_ofFn]
  have hm1_r : (m₁.drop (P.lenU.eval N)).take (P.lenR.eval N) = List.ofFn t.2.1 := by
    rw [hm1_eq, List.append_assoc, List.drop_left' List.length_ofFn,
      List.take_left' List.length_ofFn]
  have hsecW_eq : secretW R₀ q₀ N (List.ofFn t.2.2.1) = List.ofFn W :=
    secretW_eq_ofFn_ofList R₀ q₀ N t.2.2.1
  have hm3_eq : m₃ = List.ofFn t.2.2.2.1 ++ List.ofFn t.2.2.2.2 ++
      listRow (P.MubPoly.eval N) 0
        (wordAffineHash (compM R₀ q₀ x t.2.2.1) (List.ofFn t.2.2.2.2) (List.ofFn W)) := by
    have hm2_take : ((m₁ ++ m₂).drop (P.msg1Len.eval N)).take (P.msg2Len.eval N) = m₂ := by
      rw [List.drop_left' hm1Len, List.take_of_length_le hm2Len.le]
    change protoMsg R₀ q₀ (x, List.ofFn c, 2, m₁ ++ m₂) = _
    rw [protoMsg_eq]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    change coinSLB R₀ q₀ x.length (List.ofFn c) ++ coinHash R₀ q₀ x.length (List.ofFn c) ++
      listRow (P.MubPoly.eval x.length) 0
        (wordAffineHash (computeMhash R₀ q₀ x.length
          (((m₁ ++ m₂).drop (P.msg1Len.eval x.length)).take (P.msg2Len.eval x.length)))
          (coinHash R₀ q₀ x.length (List.ofFn c))
          (secretW R₀ q₀ x.length (coinW R₀ q₀ x.length (List.ofFn c)))) = _
    rw [hcSLB, hcHash, hcW, hm2_take, hMhash_eq, hsecW_eq]
  have hMh_le : compM R₀ q₀ x t.2.2.1 ≤ P.MubPoly.eval N := by
    refine P.Mhash_le_Mub N _ ?_
    calc ∑ i : Fin T, compB R₀ q₀ x t.2.2.1 i
        ≤ ∑ _i : Fin T, (m * D) := sum_le_sum fun i _ => compB_le R₀ q₀ x t.2.2.1 i
      _ = T * (m * D) := by simp
  have hhist_m1 : (m₁ ++ m₂ ++ m₃).take (P.msg1Len.eval N) = m₁ := by
    rw [List.append_assoc, List.take_left' hm1Len]
  have hhist_m2 : ((m₁ ++ m₂ ++ m₃).drop (P.msg1Len.eval N)).take (P.msg2Len.eval N) = m₂ := by
    rw [List.append_assoc, List.drop_left' hm1Len, List.take_left' hm2Len]
  have hhist_m3 : ((m₁ ++ m₂ ++ m₃).drop (P.msg1Len.eval N + P.msg2Len.eval N)).take
      (P.msg3Len.eval N) = m₃ := by
    rw [List.drop_left' (by simp [hm1Len, hm2Len]), List.take_of_length_le hm3Len.le]
  have hm3_slb : m₃.take (P.lenSLB.eval N) = List.ofFn t.2.2.2.1 := by
    rw [hm3_eq, List.append_assoc, List.take_left' List.length_ofFn]
  have hm3_hash : (m₃.drop (P.lenSLB.eval N)).take (P.lenHash.eval N) = List.ofFn t.2.2.2.2 := by
    rw [hm3_eq, List.append_assoc, List.drop_left' List.length_ofFn,
      List.take_left' List.length_ofFn]
  have hm3_hval : (m₃.drop (P.lenSLB.eval N + P.lenHash.eval N)).take (compM R₀ q₀ x t.2.2.1) =
      wordAffineHash (compM R₀ q₀ x t.2.2.1) (List.ofFn t.2.2.2.2) (List.ofFn W) := by
    rw [hm3_eq, List.drop_left' (by simp)]
    have hlen_w : (wordAffineHash (compM R₀ q₀ x t.2.2.1) (List.ofFn t.2.2.2.2)
        (List.ofFn W)).length = compM R₀ q₀ x t.2.2.1 := length_wordAffineHash ..
    rw [listRow_eq_ofFn (P.MubPoly.eval N) (⟨0, by decide⟩ : Fin 1)]
    refine List.ext_getElem (by simp [hlen_w, hMh_le]) fun idx h1 h2 => ?_
    have hidx_M : idx < compM R₀ q₀ x t.2.2.1 := by simpa [hlen_w] using h2
    simp only [List.getElem_take, List.getElem_ofFn, BitString.block, BitString.ofList,
      List.getD_eq_getElem?_getD]
    have h0 : (finProdFinEquiv ((⟨0, by decide⟩ : Fin 1),
        ⟨idx, lt_of_lt_of_le hidx_M hMh_le⟩)).val = idx := by
      simp [finProdFinEquiv]
    rw [h0, List.getElem?_eq_getElem (by simpa [hlen_w] using h2)]
    rfl
  let w1List : List (List Bool) := (List.range (S * qNum)).map fun slot =>
    let s := slot / qNum
    let jj := slot % qNum
    if m₂.getD slot false then
      match queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s (List.ofFn t.2.1)) jj with
      | none => List.replicate witW false
      | some y =>
        match findK G y with
        | none => List.replicate witW false
        | some k =>
          if isTiny G R₀ q₀ N k then List.replicate witW false
          else
            let hExp := (P.theta N u + m * D + 4) -
              m * (P.bK N + P.bB N + hsgInputLen G k)
            let seedBlk := listRow (P.slbSeedSlotPoly.eval N) slot (List.ofFn t.2.2.2.1)
            if h : ∃ w : BitString witW,
                slbPowerAmplified (P.RSlb N) m D hExp (P.seedStridePoly.eval N)
                  (P.witStridePoly.eval N) (fun w' => decide (emit R₀ q₀ x w' = some y))
                  seedBlk (List.ofFn w) = true then
              List.ofFn (Classical.choose h)
            else List.replicate witW false
    else List.replicate witW false
  let w2List : List (List Bool) := (List.range T).map fun i =>
    let b_t := decodeBt R₀ q₀ N m₂ i
    if b_t = 0 then List.replicate witW false
    else
      let slot := S * qNum + i
      let seedBlk := listRow (P.slbSeedSlotPoly.eval N) slot (List.ofFn t.2.2.2.1)
      if h : ∃ w : BitString witW,
          slbPowerAmplified (P.RSlb N) (5 * m) D (5 * b_t - 2) (P.seedStridePoly.eval N)
            (P.witStridePoly.eval N)
            (fun w' => decide (emit R₀ q₀ x w' =
              decodeOptBits (q₀.eval N)
                (listRow (P.zSlotPoly.eval N) i (m₁.drop (P.lenU.eval N + P.lenR.eval N)))))
            seedBlk (List.ofFn w) = true then
        List.ofFn (Classical.choose h)
      else List.replicate witW false
  let wRec : List Bool :=
    if h : ∃ W' : BitString (T * D),
        W' ∈ fiberOmega R₀ q₀ x (fun i : Fin T =>
          decodeOptBits (q₀.eval N)
            (listRow (P.zSlotPoly.eval N) i.val (m₁.drop (P.lenU.eval N + P.lenR.eval N)))) ∧
        wordAffineHash (compM R₀ q₀ x t.2.2.1) (List.ofFn t.2.2.2.2) (List.ofFn W') =
          wordAffineHash (compM R₀ q₀ x t.2.2.1) (List.ofFn t.2.2.2.2) (List.ofFn W) then
      List.ofFn (Classical.choose h) ++ List.replicate (P.lenW.eval N - T * D) false
    else List.replicate (P.lenW.eval N) false
  have hw1Len : ∀ l ∈ w1List, l.length = witW := by
    intro l hl; rw [List.mem_map] at hl; obtain ⟨slot, _, rfl⟩ := hl
    dsimp only; split_ifs <;> try simp
    split <;> try simp
    split <;> try simp
    split_ifs <;> simp
  have hw2Len : ∀ l ∈ w2List, l.length = witW := by
    intro l hl; rw [List.mem_map] at hl; obtain ⟨i, _, rfl⟩ := hl
    dsimp only; split_ifs <;> simp
  have hwRecLen : wRec.length = P.lenW.eval N := by
    dsimp only [wRec]
    have hTD : T * D ≤ P.lenW.eval N := by
      simp only [CollapseParams.lenW_eq, Polynomial.eval_mul]
      exact Nat.mul_le_mul_left _ (P.D_le_DPoly N)
    split_ifs <;> simp; omega
  have hw12Len : (w1List ++ w2List).flatten.length = P.numSLBPoly.eval N * witW := by
    have hall : ∀ l ∈ w1List ++ w2List, l.length = witW := fun l hl => by
      rcases List.mem_append.mp hl with h | h
      · exact hw1Len l h
      · exact hw2Len l h
    rw [List.length_flatten]
    have hmap : (w1List ++ w2List).map List.length =
        List.replicate (P.numSLBPoly.eval N) witW := by
      refine List.ext_getElem
        (by simp [w1List, w2List, CollapseParams.numSLBPoly_eq, S, qNum, T]) fun idx h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact hall _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hraw4 : honestProver G R₀ q₀ x 3 (m₁ ++ m₂ ++ m₃) =
      w1List.flatten ++ w2List.flatten ++ wRec := by
    dsimp only [honestProver]
    rw [hhist_m1, hhist_m2, hhist_m3, hm1_u, hm1_r, hm3_slb, hm3_hash, hMhash_eq, hm3_hval]
    simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rfl
  have hm4_eq : m₄ = (w1List ++ w2List).flatten ++ wRec := by
    have hlen : (w1List.flatten ++ w2List.flatten ++ wRec).length = P.msg4Len.eval N := by
      rw [← List.flatten_append, List.length_append, hw12Len, hwRecLen]
      simp [CollapseParams.msg4Len_eq, witW]
    dsimp only [m₄]
    rw [hraw4, BitString.ofFn_ofList hlen, List.flatten_append]
  have hw12_len_list : (w1List ++ w2List).length = S * qNum + T := by
    simp [w1List, w2List]
  have hall_len : ∀ l ∈ w1List ++ w2List, l.length = witW := fun l hl => by
    rcases List.mem_append.mp hl with h | h
    · exact hw1Len l h
    · exact hw2Len l h
  refine ⟨?_, ?_, ?_⟩
  · intro s hs j hj y k hq hfk hH hex
    have hqNum_pos : 0 < qNum := Nat.zero_lt_of_lt hj
    have hslot_lt : s * qNum + j < S * qNum := by
      have : (s + 1) * qNum ≤ S * qNum := Nat.mul_le_mul_right qNum hs
      nlinarith
    have hslot_num : s * qNum + j < P.numSLBPoly.eval N := by
      simp only [CollapseParams.numSLBPoly_eq, Polynomial.eval_add, Polynomial.eval_mul]
      change s * qNum + j < S * qNum + T; omega
    have hdiv : (s * qNum + j) / qNum = s := by
      rw [Nat.mul_comm, Nat.mul_add_div hqNum_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (s * qNum + j) % qNum = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hnt : isTiny G R₀ q₀ N k = false := by
      obtain ⟨k', hfk', hnt', _⟩ := hH
      rw [hfk] at hfk'; cases hfk'; exact hnt'
    have hrow_m4 : listRow witW (s * qNum + j) m₄ =
        w1List[s * qNum + j]'(by simp [w1List, hslot_lt]) := by
      have hbound : (s * qNum + j + 1) * witW ≤ (w1List ++ w2List).flatten.length := by
        rw [hw12Len]; exact Nat.mul_le_mul_right _ hslot_num
      have hlt_app : s * qNum + j < (w1List ++ w2List).length := by
        rw [hw12_len_list]; omega
      rw [hm4_eq, ← listRow_take_of_le witW (s * qNum + j) (w1List ++ w2List).flatten.length _
          hbound, List.take_left' rfl,
        listRow_flatten_fixed witW (w1List ++ w2List) hall_len hlt_app,
        List.getElem_append_left (by simp [w1List, hslot_lt])]
    have hm2t : m₂.getD (s * qNum + j) false = true := (hm2_getD s hs j hj).mpr ⟨y, hq, hH⟩
    have hm4_slot : listRow witW (s * qNum + j) m₄ = List.ofFn (Classical.choose hex) := by
      rw [hrow_m4]
      dsimp only [w1List]
      rw [List.getElem_map, List.getElem_range, hm2t, hdiv, hmod, hq]
      simp only [↓reduceIte, hfk, hnt, Bool.false_eq_true]
      split_ifs with h'
      · rfl
      · exact absurd hex h'
    rw [hm4_slot]
    exact Classical.choose_spec hex
  · intro i hb0 hex
    have hi : i.val < T := i.isLt
    have hslot_num : S * qNum + i.val < P.numSLBPoly.eval N := by
      simp only [CollapseParams.numSLBPoly_eq, Polynomial.eval_add, Polynomial.eval_mul]
      change S * qNum + i.val < S * qNum + T; omega
    have hrow_m4 : listRow witW (S * qNum + i.val) m₄ =
        w2List[i.val]'(by simp [w2List, hi]) := by
      have hbound : (S * qNum + i.val + 1) * witW ≤ (w1List ++ w2List).flatten.length := by
        rw [hw12Len]; exact Nat.mul_le_mul_right _ hslot_num
      have hlt_app : S * qNum + i.val < (w1List ++ w2List).length := by
        rw [hw12_len_list]; omega
      rw [hm4_eq, ← listRow_take_of_le witW (S * qNum + i.val) (w1List ++ w2List).flatten.length _
          hbound, List.take_left' rfl,
        listRow_flatten_fixed witW (w1List ++ w2List) hall_len hlt_app,
        List.getElem_append_right (by simp [w1List])]
      congr 1; simp [w1List]
    have hbt' : decodeBt R₀ q₀ N m₂ i.val = compB R₀ q₀ x t.2.2.1 i := hdecBt i
    have hz' : decodeOptBits (q₀.eval N)
        (listRow (P.zSlotPoly.eval N) i.val (m₁.drop (P.lenU.eval N + P.lenR.eval N))) =
        compZ R₀ q₀ x t.2.2.1 i := hdecZ i
    have hb0' : compB R₀ q₀ x t.2.2.1 i ≠ 0 := hb0
    have hm4_slot : listRow witW (S * qNum + i.val) m₄ = List.ofFn (Classical.choose hex) := by
      rw [hrow_m4]
      dsimp only [w2List]
      rw [List.getElem_map, List.getElem_range]
      simp only [hbt', hb0', ↓reduceIte, hz']
      split_ifs with h'
      · rfl
      · exact absurd hex h'
    rw [hm4_slot]
    exact Classical.choose_spec hex
  · intro hHash
    change (m₄.drop (P.numSLBPoly.eval N * witW)).take (T * D) = secretW R₀ q₀ N (List.ofFn t.2.2.1)
    rw [hm4_eq, List.drop_left' hw12Len, hsecW_eq]
    have hexW : ∃ W' : BitString (T * D),
        W' ∈ fiberOmega R₀ q₀ x (fun i : Fin T =>
          decodeOptBits (q₀.eval N)
            (listRow (P.zSlotPoly.eval N) i.val (m₁.drop (P.lenU.eval N + P.lenR.eval N)))) ∧
        wordAffineHash (compM R₀ q₀ x t.2.2.1) (List.ofFn t.2.2.2.2) (List.ofFn W') =
          wordAffineHash (compM R₀ q₀ x t.2.2.1) (List.ofFn t.2.2.2.2) (List.ofFn W) := by
      refine ⟨W, ?_, rfl⟩
      rw [fiberOmega_eq]; simp only [mem_filter, mem_univ, true_and]
      intro i; rw [hdecZ i]; rfl
    have hwRec_eq : wRec = List.ofFn (Classical.choose hexW) ++
        List.replicate (P.lenW.eval N - T * D) false := by
      dsimp only [wRec]; split_ifs; rfl
    have hspec := Classical.choose_spec hexW
    have hmemOm : Classical.choose hexW ∈ fiberOmega R₀ q₀ x (compZ R₀ q₀ x t.2.2.1) := by
      convert hspec.1 using 2; funext i; exact (hdecZ i).symm
    have huniq : Classical.choose hexW = W := by
      by_contra hne; exact hHash ⟨Classical.choose hexW, hmemOm, hne, hspec.2⟩
    rw [hwRec_eq, huniq, List.take_left' List.length_ofFn]

private theorem honest_okCount
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length)
    (x : List Bool) (c : BitString ((paramsOf R₀ q₀).protoRho.eval x.length))
    (hE1 : ¬ (((paramsOf R₀ q₀).SPoly.eval x.length : ℕ) : ℝ) / 100 ≤
      |(∑ s : Fin ((paramsOf R₀ q₀).SPoly.eval x.length),
          (heavyCountR G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))
            (runBlock R₀ q₀ x.length (coinEquiv (paramsOf R₀ q₀) x.length c).2.1 s) : ℝ)) -
        (((paramsOf R₀ q₀).SPoly.eval x.length : ℕ) : ℝ) *
          (((paramsOf R₀ q₀).Qpow x.length : ℕ) : ℝ) * pHeavy G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))|)
    (hE3 : ¬ (((paramsOf R₀ q₀).TPoly.eval x.length : ℕ) : ℝ) /
        (((paramsOf R₀ q₀).deltaInvPoly.eval x.length : ℕ) : ℝ) ≤
      |(∑ i : Fin ((paramsOf R₀ q₀).TPoly.eval x.length),
          (heavyIndW G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))
            (secretWtBit R₀ q₀ x.length (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1 i) : ℝ)) -
        (((paramsOf R₀ q₀).TPoly.eval x.length : ℕ) : ℝ) * pHeavy G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))|)
    (hE3' : ¬ (paramsOf R₀ q₀).TPoly.eval x.length ≤ 200 * (paramsOf R₀ q₀).Qpow x.length *
      ∑ i : Fin ((paramsOf R₀ q₀).TPoly.eval x.length),
        grayIndW G R₀ q₀ x
          (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))
          (secretWtBit R₀ q₀ x.length (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1 i)) :
    100 * (paramsOf R₀ q₀).SPoly.eval x.length * (paramsOf R₀ q₀).Qpow x.length *
        ((List.range ((paramsOf R₀ q₀).TPoly.eval x.length)).countP fun i =>
          ctOf G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))
            (decodeBt R₀ q₀ x.length
              (List.ofFn (BitString.ofList ((paramsOf R₀ q₀).msg2Len.eval x.length)
                (honestProver G R₀ q₀ x 1 (protoMsg R₀ q₀ (x, List.ofFn c, 0, []))))) i)
            (emit R₀ q₀ x (secretWt R₀ q₀ x.length
              (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1) i))) ≤
      100 * (paramsOf R₀ q₀).TPoly.eval x.length *
          ((List.range ((paramsOf R₀ q₀).SPoly.eval x.length *
            (paramsOf R₀ q₀).qNumPoly.eval x.length)).countP fun idx =>
              (List.ofFn (BitString.ofList ((paramsOf R₀ q₀).msg2Len.eval x.length)
                (honestProver G R₀ q₀ x 1
                  (protoMsg R₀ q₀ (x, List.ofFn c, 0, []))))).getD idx false) +
        4 * (paramsOf R₀ q₀).SPoly.eval x.length * (paramsOf R₀ q₀).TPoly.eval x.length := by
  classical
  let P := paramsOf R₀ q₀; let N := x.length; let S := P.SPoly.eval N
  let qNum := P.qNumPoly.eval N; let T := P.TPoly.eval N; let m := P.mPoly.eval N
  let D := P.D N; let dI := P.deltaInvPoly.eval N; let t := coinEquiv P N c
  let u := extractU R₀ q₀ N (List.ofFn t.1); let W := BitString.ofList (T * D) (List.ofFn t.2.2.1)
  let m₁ := protoMsg R₀ q₀ (x, List.ofFn c, 0, [])
  let m₂ := List.ofFn (BitString.ofList (P.msg2Len.eval N) (honestProver G R₀ q₀ x 1 m₁))
  have ⟨_, hm2_getD, hdecBt, _⟩ := honest_m2_spec G R₀ q₀ hqBound x c
  have hsecWt_eq : ∀ i : Fin T,
      emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn t.2.2.1) i.val) = compZ R₀ q₀ x t.2.2.1 i := by
    intro i; rw [← ofFn_secretWtBit R₀ q₀ N t.2.2.1 i]; rfl
  let sumA := (List.range (S * qNum)).countP fun idx => m₂.getD idx false
  let sumC := (List.range T).countP fun i =>
    ctOf G R₀ q₀ x u (decodeBt R₀ q₀ N m₂ i)
      (emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn t.2.2.1) i))
  have hsumA_eq : sumA = ∑ s : Fin S, heavyCountR G R₀ q₀ x u (runBlock R₀ q₀ N t.2.1 s) := by
    rw [show sumA = #{p : Fin S × Fin qNum | m₂.getD (p.1.val * qNum + p.2.val) false = true} by
      exact countP_range_mul_eq_card_prod S qNum (fun idx => m₂.getD idx false)]
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [heavyCountR_eq]; dsimp only
    congr 1; ext j
    simp only [mem_filter, mem_univ, true_and, ofFn_runBlock R₀ q₀ N t.2.1 s]
    exact hm2_getD s.val s.isLt j.val j.isLt
  have hsumC_le : sumC ≤
      (∑ i : Fin T, heavyIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i)) +
      (∑ i : Fin T, grayIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i)) := by
    dsimp only [sumC]
    rw [← ofFn_fin_val_eq_range T, List.countP_ofFn, card_filter, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hct
    · rw [hdecBt i, hsecWt_eq i] at hct
      rw [ctOf_eq] at hct; dsimp only at hct
      cases hz : compZ R₀ q₀ x t.2.2.1 i with
      | none => simp [hz] at hct
      | some y =>
        rw [hz] at hct; dsimp only at hct
        cases hfk : findK G y with
        | none => simp [hfk] at hct
        | some k =>
          rw [hfk] at hct; dsimp only at hct
          cases ht : isTiny G R₀ q₀ N k with
          | true => dsimp only [N] at ht; simp [ht] at hct
          | false =>
            have hnt : isTiny G R₀ q₀ N k = false := ht
            dsimp only [N] at ht
            simp only [ht, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hct
            have hnotL : ¬ isLight G R₀ q₀ x u y := by
              intro hL
              have hcnt_pos : 0 < cnt R₀ q₀ x (some y) := by
                refine Finset.card_pos.mpr ⟨BitString.block W i, ?_⟩
                simp only [mem_filter, mem_univ, true_and]; exact hz
              have hb_pow : 2 ^ compB R₀ q₀ x t.2.2.1 i ≤ cnt R₀ q₀ x (some y) ^ m := by
                dsimp only [compB]; rw [hz]; exact Nat.pow_log_le_self 2 (by positivity)
              have hbound := theta_light_bound G R₀ q₀ x hL hfk hb_pow
              dsimp only [t, P, N, m, D, u] at hbound hct; omega
            have hemit_w : emit R₀ q₀ x (List.ofFn (secretWtBit R₀ q₀ N t.2.2.1 i)) = some y := by
              rw [ofFn_secretWtBit, hsecWt_eq i, hz]
            rcases trichotomy_nonTiny G R₀ q₀ x u y hfk hnt with hL | hG | hH
            · exact absurd hL hnotL
            · have h1 : grayIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i) = 1 := by
                rw [grayIndW_eq]; dsimp only
                split_ifs with h
                · rfl
                · exact absurd ⟨y, hemit_w, hG⟩ h
              omega
            · have h1 : heavyIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i) = 1 := by
                rw [heavyIndW_eq]; dsimp only
                split_ifs with h
                · rfl
                · exact absurd ⟨y, hemit_w, hH⟩ h
              omega
    · exact Nat.zero_le _
  have hE1' : (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x u - (S : ℝ) / 100 < (sumA : ℝ) := by
    have hlt := lt_of_not_ge hE1; rw [abs_lt] at hlt
    have hcast : (sumA : ℝ) = ∑ s : Fin S,
        (heavyCountR G R₀ q₀ x u (runBlock R₀ q₀ N t.2.1 s) : ℝ) := by exact_mod_cast hsumA_eq
    linarith
  have hE3'r : (∑ i : Fin T, (heavyIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i) : ℝ)) <
      (T : ℝ) * pHeavy G R₀ q₀ x u + (T : ℝ) / (dI : ℝ) := by
    have hlt := lt_of_not_ge hE3; rw [abs_lt] at hlt; linarith
  have hE3'' : 200 * P.Qpow N *
      (∑ i : Fin T, grayIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i)) < T := lt_of_not_ge hE3'
  have hdI_ge : (200 : ℝ) * (P.Qpow N : ℝ) ≤ (dI : ℝ) := by
    have h1 : 200 * P.Qpow N ≤ dI := by
      have := P.Qpow_le_Qub N
      simp only [dI, CollapseParams.deltaInvPoly_eq, Polynomial.eval_mul, Polynomial.eval_C]; omega
    exact_mod_cast h1
  have hQposR : (0 : ℝ) < (P.Qpow N : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hdIposR : (0 : ℝ) < (dI : ℝ) := by linarith
  have hQdiv : (P.Qpow N : ℝ) * ((T : ℝ) / (dI : ℝ)) ≤ (T : ℝ) / 200 := by
    rw [mul_div_assoc', div_le_div_iff₀ hdIposR (by norm_num : (0 : ℝ) < 200)]
    have : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _; nlinarith
  have hgrayR : (P.Qpow N : ℝ) * (∑ i : Fin T,
      (grayIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i) : ℝ)) < (T : ℝ) / 200 := by
    have hnatR : (200 : ℝ) * (P.Qpow N : ℝ) * (∑ i : Fin T,
        (grayIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i) : ℝ)) < (T : ℝ) := by
      exact_mod_cast hE3''
    linarith
  have hsumCR : (sumC : ℝ) ≤
      (∑ i : Fin T, (heavyIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i) : ℝ)) +
      (∑ i : Fin T, (grayIndW G R₀ q₀ x u (secretWtBit R₀ q₀ N t.2.2.1 i) : ℝ)) := by
    exact_mod_cast hsumC_le
  have hreal : (100 : ℝ) * (S : ℝ) * (P.Qpow N : ℝ) * (sumC : ℝ) ≤
      100 * (T : ℝ) * (sumA : ℝ) + 4 * (S : ℝ) * (T : ℝ) := by
    have hSnn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
    have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
    have h1 : (P.Qpow N : ℝ) * (sumC : ℝ) ≤
        (P.Qpow N : ℝ) * ((T : ℝ) * pHeavy G R₀ q₀ x u) + (T : ℝ) / 100 := by
      have := mul_le_mul_of_nonneg_left hsumCR hQposR.le
      have := mul_lt_mul_of_pos_left hE3'r hQposR; nlinarith
    have h2 : (100 : ℝ) * (S : ℝ) * ((P.Qpow N : ℝ) * (sumC : ℝ)) ≤
        (100 : ℝ) * (S : ℝ) * ((P.Qpow N : ℝ) * ((T : ℝ) * pHeavy G R₀ q₀ x u) +
          (T : ℝ) / 100) := by gcongr
    nlinarith
  exact_mod_cast hreal

/-- Deterministic acceptance of `honestProver` on any coin tuple outside the 7 bad events. -/
private theorem honest_accept_of_good
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length)
    (x : List Bool) (c : BitString ((paramsOf R₀ q₀).protoRho.eval x.length))
    (hE1 : ¬ (((paramsOf R₀ q₀).SPoly.eval x.length : ℕ) : ℝ) / 100 ≤
      |(∑ s : Fin ((paramsOf R₀ q₀).SPoly.eval x.length),
          (heavyCountR G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))
            (runBlock R₀ q₀ x.length (coinEquiv (paramsOf R₀ q₀) x.length c).2.1 s) : ℝ)) -
        (((paramsOf R₀ q₀).SPoly.eval x.length : ℕ) : ℝ) *
          (((paramsOf R₀ q₀).Qpow x.length : ℕ) : ℝ) * pHeavy G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))|)
    (hE3 : ¬ (((paramsOf R₀ q₀).TPoly.eval x.length : ℕ) : ℝ) /
        (((paramsOf R₀ q₀).deltaInvPoly.eval x.length : ℕ) : ℝ) ≤
      |(∑ i : Fin ((paramsOf R₀ q₀).TPoly.eval x.length),
          (heavyIndW G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))
            (secretWtBit R₀ q₀ x.length (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1 i) : ℝ)) -
        (((paramsOf R₀ q₀).TPoly.eval x.length : ℕ) : ℝ) * pHeavy G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))|)
    (hE3' : ¬ (paramsOf R₀ q₀).TPoly.eval x.length ≤ 200 * (paramsOf R₀ q₀).Qpow x.length *
      ∑ i : Fin ((paramsOf R₀ q₀).TPoly.eval x.length),
        grayIndW G R₀ q₀ x
          (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1))
          (secretWtBit R₀ q₀ x.length (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1 i))
    (hE4 : ¬ 3 * (paramsOf R₀ q₀).SPoly.eval x.length ≤ 100 *
      #{s : Fin ((paramsOf R₀ q₀).SPoly.eval x.length) |
        ampEvalDet R₀ (hlOracle G R₀ q₀ x
            (extractU R₀ q₀ x.length (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).1)))
          x (List.ofFn (runBlock R₀ q₀ x.length
            (coinEquiv (paramsOf R₀ q₀) x.length c).2.1 s)) ≠ false})
    (hSLB : ¬ ∃ slot : Fin ((paramsOf R₀ q₀).numSLBPoly.eval x.length),
      compBadSlot G R₀ q₀ x (coinEquiv (paramsOf R₀ q₀) x.length c).1
        (coinEquiv (paramsOf R₀ q₀) x.length c).2.1 (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1
        slot (slbBlock R₀ q₀ x.length (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.2.1 slot))
    (hHash : ¬ ∃ W' ∈ fiberOmega R₀ q₀ x
        (compZ R₀ q₀ x (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1),
      W' ≠ BitString.ofList ((paramsOf R₀ q₀).TPoly.eval x.length * (paramsOf R₀ q₀).D x.length)
        (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1) ∧
      wordAffineHash (compM R₀ q₀ x (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1)
        (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.2.2) (List.ofFn W') =
      wordAffineHash (compM R₀ q₀ x (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1)
        (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.2.2)
        (List.ofFn (BitString.ofList
          ((paramsOf R₀ q₀).TPoly.eval x.length * (paramsOf R₀ q₀).D x.length)
          (List.ofFn (coinEquiv (paramsOf R₀ q₀) x.length c).2.2.1)))) :
    protoDec G R₀ q₀ (x, List.ofFn c,
      IPGame.run (fun j p => protoMsg R₀ q₀ (x, List.ofFn c, j, p)) (honestProver G R₀ q₀ x)
        (IPGame.evalShape (paramsOf R₀ q₀).protoShape x.length) 0 []) = true := by
  classical
  let P := paramsOf R₀ q₀; let N := x.length; let S := P.SPoly.eval N
  let qNum := P.qNumPoly.eval N; let T := P.TPoly.eval N; let m := P.mPoly.eval N
  let D := P.D N; let witW := P.slbWitSlotPoly.eval N
  let t := coinEquiv P N c; let u := extractU R₀ q₀ N (List.ofFn t.1)
  have ⟨hcU, hcR, hcW, hcSLB, _⟩ := coinSlices_ofFn R₀ q₀ N c
  have ⟨_, hdrop2, hdrop4⟩ := protoDec_extract R₀ q₀ x c (honestProver G R₀ q₀ x)
  have ⟨_, hm2_getD, hdecBt, _⟩ := honest_m2_spec G R₀ q₀ hqBound x c
  have ⟨hm4_1, hm4_2, hm4_w⟩ := honest_m4_parts G R₀ q₀ hqBound x c
  let m₁ := protoMsg R₀ q₀ (x, List.ofFn c, 0, [])
  let m₂ := List.ofFn (BitString.ofList (P.msg2Len.eval N) (honestProver G R₀ q₀ x 1 m₁))
  let m₃ := protoMsg R₀ q₀ (x, List.ofFn c, 2, m₁ ++ m₂)
  let m₄ := List.ofFn (BitString.ofList (P.msg4Len.eval N)
    (honestProver G R₀ q₀ x 3 (m₁ ++ m₂ ++ m₃)))
  have hsecWt_eq : ∀ i : Fin T,
      emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn t.2.2.1) i.val) = compZ R₀ q₀ x t.2.2.1 i := by
    intro i; rw [← ofFn_secretWtBit R₀ q₀ N t.2.2.1 i]; rfl
  -- Check 1: `okSLB1 = true`
  have hokSLB1 : ((List.range S).all fun s => (List.range qNum).all fun j =>
        checkSlot1 G R₀ q₀ x (List.ofFn t.2.1) (List.ofFn t.2.2.2.1) m₂ m₄ u s j) = true := by
    rw [List.all_eq_true]; intro s hs; rw [List.mem_range] at hs
    rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
    have hqNum_pos : 0 < qNum := Nat.zero_lt_of_lt hj
    rw [checkSlot1_eq]; dsimp only
    by_cases hm2b : m₂.getD (s * qNum + j) false = true
    · obtain ⟨y, hq, hH⟩ := (hm2_getD s hs j hj).mp hm2b
      have ⟨k, hfk, hnt, _⟩ := hH
      have hq' : queryAt R₀ q₀ x (listRow (P.cRPoly.eval N) s (List.ofFn t.2.1)) j = some y := hq
      dsimp only [P, N, S, qNum, m, D, u] at hm2b hq' hnt ⊢
      simp only [hm2b, ↓reduceIte, hq', hfk, hnt, Bool.false_eq_true]
      have hslot_lt : s * qNum + j < S * qNum := by
        have : (s + 1) * qNum ≤ S * qNum := Nat.mul_le_mul_right qNum hs; nlinarith
      have hslot_num : s * qNum + j < P.numSLBPoly.eval N := by
        simp only [CollapseParams.numSLBPoly_eq, Polynomial.eval_add, Polynomial.eval_mul]
        change s * qNum + j < S * qNum + T; omega
      have hdiv : (s * qNum + j) / qNum = s := by
        rw [Nat.mul_comm, Nat.mul_add_div hqNum_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
      have hmod : (s * qNum + j) % qNum = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      refine hm4_1 s hs j hj y k hq hfk hH ?_
      by_cases hpos : 0 < (P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k)
      · have hnot := not_exists.mp hSLB ⟨s * qNum + j, hslot_num⟩
        unfold compBadSlot at hnot
        have hdiv' : (s * qNum + j) / qNum = s := hdiv
        have hmod' : (s * qNum + j) % qNum = j := hmod
        dsimp only [P, N, S, qNum, m, D, u] at hslot_lt hdiv' hmod' hpos hnot
        simp only [hslot_lt, ↓reduceIte] at hnot
        rw [hdiv', hmod', hq'] at hnot; dsimp only at hnot
        rw [hfk] at hnot; dsimp only at hnot
        simp only [not_and, not_not] at hnot
        rw [ofFn_slbBlock R₀ q₀ N t.2.2.2.1 ⟨s * qNum + j, hslot_num⟩] at hnot
        exact hnot hH hpos
      · have h0 : (P.theta N u + m * D + 4) - m * (P.bK N + P.bB N + hsgInputLen G k) = 0 := by
          omega
        obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (cnt_pos_of_heavy G R₀ q₀ x hH)
        rw [mem_filter] at hw0; refine ⟨BitString.ofList witW (List.ofFn w0), ?_⟩
        dsimp only [P, N, m, D, u] at h0
        rw [slbPowerAmplified_eq, ite_eq_left_iff.mpr (fun h => absurd h0 h), decide_eq_true_eq]
        have hD_le : D ≤ witW := by
          have h1 := P.witStride_ge_m N; have hm1 := P.mPoly_pos N
          have hR1 : 1 ≤ P.RSlbPoly.eval N := by
            simp only [CollapseParams.RSlbPoly_eq, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_one]; omega
          simp only [witW, CollapseParams.slbWitSlotPoly_eq, Polynomial.eval_mul, Polynomial.eval_C]
          nlinarith
        have hrow0 : listRow D 0 (List.ofFn (BitString.ofList witW (List.ofFn w0))) =
            List.ofFn w0 := by
          rw [listRow_eq_ofFn D (⟨0, by decide⟩ : Fin 1)]
          refine List.ext_getElem (by simp [D, P, N]) fun idx _ h2 => ?_
          have hidx : idx < D := by simpa using h2
          simp only [List.getElem_ofFn, BitString.block, BitString.ofList,
            List.getD_eq_getElem?_getD]
          have h0' : (finProdFinEquiv ((⟨0, by decide⟩ : Fin 1), ⟨idx, hidx⟩)).val = idx := by
            simp [finProdFinEquiv]
          rw [h0', List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
            List.getElem_ofFn]
          dsimp only [P, N, D] at hidx
          simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx,
            ↓reduceDIte, Option.getD_some]
        rw [hrow0]; exact hw0.2
    · have hm2b' : m₂.getD (s * (paramsOf R₀ q₀).qNumPoly.eval x.length + j) false = false :=
        Bool.eq_false_iff.mpr hm2b
      simp only [hm2b', Bool.false_eq_true, ↓reduceIte]
  -- Check 2: `okSLB2 = true`
  have hokSLB2 : ((List.range T).all fun i =>
      checkSlot2 R₀ q₀ x (List.ofFn t.2.2.1) (List.ofFn t.2.2.2.1) m₂ m₄ i) = true := by
    rw [List.all_eq_true]; intro i hi; rw [List.mem_range] at hi
    let iFin : Fin T := ⟨i, hi⟩
    have hbt' : decodeBt R₀ q₀ N m₂ i = compB R₀ q₀ x t.2.2.1 iFin := hdecBt iFin
    rw [checkSlot2_eq]; dsimp only
    change (if decodeBt R₀ q₀ N m₂ i = 0 then true else _) = true
    rw [hbt']
    by_cases hb0 : compB R₀ q₀ x t.2.2.1 iFin = 0
    · simp only [hb0, ↓reduceIte]
    · simp only [hb0, ↓reduceIte]
      have hz' : emit R₀ q₀ x (secretWt R₀ q₀ x.length (List.ofFn t.2.2.1) i) =
          compZ R₀ q₀ x t.2.2.1 iFin := hsecWt_eq iFin
      rw [hz']
      have hslot_num : S * qNum + i < P.numSLBPoly.eval N := by
        simp only [CollapseParams.numSLBPoly_eq, Polynomial.eval_add, Polynomial.eval_mul]
        change S * qNum + i < S * qNum + T; omega
      refine hm4_2 iFin hb0 ?_
      have hnot := not_exists.mp hSLB ⟨S * qNum + i, hslot_num⟩
      unfold compBadSlot at hnot
      have hnotlt : ¬ S * qNum + i < S * qNum := by omega
      have hsub : S * qNum + i - S * qNum = i := by omega
      change ¬ (if S * qNum + i < S * qNum then _ else _) at hnot
      simp only [hnotlt, ↓reduceIte] at hnot
      have hnot' := not_exists.mp hnot (by omega : S * qNum + i - S * qNum < T)
      have hfin_eq : (⟨S * qNum + i - S * qNum, by omega⟩ : Fin T) = iFin := Fin.ext hsub
      rw [hfin_eq, ofFn_slbBlock R₀ q₀ N t.2.2.2.1 ⟨S * qNum + i, hslot_num⟩] at hnot'
      exact not_not.mp fun hnex => hnot' ⟨Nat.pos_of_ne_zero hb0, hnex⟩
  -- Checks 3, 4, 5: `okW`, `okCount`, `okDec`
  have hokW : decide (((m₄.drop (P.numSLBPoly.eval N * witW)).take (T * D)) =
      secretW R₀ q₀ N (List.ofFn t.2.2.1)) = true := decide_eq_true (hm4_w hHash)
  have hokCount : decide (100 * S * P.Qpow N *
      ((List.range T).countP fun i =>
        ctOf G R₀ q₀ x u (decodeBt R₀ q₀ N m₂ i)
          (emit R₀ q₀ x (secretWt R₀ q₀ N (List.ofFn t.2.2.1) i))) ≤
      100 * T * ((List.range (S * qNum)).countP fun idx => m₂.getD idx false) +
        4 * S * T) = true := decide_eq_true (honest_okCount G R₀ q₀ hqBound x c hE1 hE3 hE3')
  have hokDec : decide (S ≤ 2 * ((List.range S).countP fun s =>
      !(evalRunProto G R₀ q₀ x (List.ofFn t.2.1) m₂ s))) = true := by
    rw [decide_eq_true_eq]
    have heval_eq : ∀ s : Fin S,
        evalRunProto G R₀ q₀ x (List.ofFn t.2.1) m₂ s.val =
          ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x (List.ofFn (runBlock R₀ q₀ N t.2.1 s)) := by
      intro s
      rw [ofFn_runBlock R₀ q₀ N t.2.1 s]
      refine evalRunProto_eq_ampEvalDet_hlOracle G R₀ q₀ hqBound x (List.ofFn t.2.1) m₂ u
        s.val fun j hj y k hqAt _ _ => ?_
      rw [hm2_getD s.val s.isLt j hj]
      exact ⟨fun ⟨y', hy', hH'⟩ => by rw [Option.some.inj (hy'.symm.trans hqAt)] at hH'; exact hH',
        fun hH => ⟨y, hqAt, hH⟩⟩
    have hcnt_f : ((List.range S).countP fun s =>
        !(evalRunProto G R₀ q₀ x (List.ofFn t.2.1) m₂ s)) =
        #{s : Fin S |
          ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x
            (List.ofFn (runBlock R₀ q₀ N t.2.1 s)) = false} := by
      rw [← ofFn_fin_val_eq_range S, List.countP_ofFn]
      congr 1; ext s
      simp only [mem_filter, mem_univ, true_and, heval_eq s, Bool.not_eq_true']
    have hE4_lt : 100 * #{s : Fin S |
        ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x
          (List.ofFn (runBlock R₀ q₀ N t.2.1 s)) ≠ false} < 3 * S := lt_of_not_ge hE4
    have hsum_s : #{s : Fin S |
          ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x
            (List.ofFn (runBlock R₀ q₀ N t.2.1 s)) = false} +
        #{s : Fin S |
          ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x
            (List.ofFn (runBlock R₀ q₀ N t.2.1 s)) ≠ false} = S := by
      simpa [Fintype.card_fin] using card_filter_add_card_filter_not
        (s := (univ : Finset (Fin S)))
        (p := fun s => ampEvalDet R₀ (hlOracle G R₀ q₀ x u) x
          (List.ofFn (runBlock R₀ q₀ N t.2.1 s)) = false)
    rw [hcnt_f]; omega
  rw [protoDec_eq]; dsimp only
  rw [hcU, hcR, hcW, hcSLB, hdrop2, hdrop4]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨hokSLB1, hokSLB2⟩, hokW⟩, hokCount⟩, hokDec⟩

/-! ### Main Completeness Theorem -/

/-- Completeness of the interactive protocol on `x ∈ Lᶜ`. -/
theorem proto_completeness {L : Set (List Bool)}
    (hstretch : ∀ k, G.inputLen k < G.outputLen k)
    (hRed : ∀ O : List Bool → PMF Bool, AvoidsStretchedHSG G (3 / 4) O → R₀.DecidesWithOracle O L)
    (hqBound : ∀ x r : List Bool, r.length = R₀.coinPoly.eval x.length →
      (R₀.queryGen (x, r)).length ≤ q₀.eval x.length ∧
      ∀ q ∈ R₀.queryGen (x, r), (encBits q).length ≤ q₀.eval x.length)
    (x : List Bool) (hx : x ∈ Lᶜ) :
    let P := paramsOf R₀ q₀
    let N := x.length
    2 * 2 ^ P.protoRho.eval N ≤
      3 * #{c : BitString (P.protoRho.eval N) |
        protoDec G R₀ q₀ (x, List.ofFn c,
          IPGame.run (fun j p => protoMsg R₀ q₀ (x, List.ofFn c, j, p)) (honestProver G R₀ q₀ x)
            (IPGame.evalShape P.protoShape N) 0 []) = true} := by
  classical
  dsimp only
  let P := paramsOf R₀ q₀; let N := x.length
  let S := P.SPoly.eval N; let T := P.TPoly.eval N; let dI := P.deltaInvPoly.eval N
  let eC : BitString (P.protoRho.eval N) ≃ CoinTuple P N := coinEquiv P N
  let uOf : BitString (P.lenU.eval N) → ℕ := fun cu => extractU R₀ q₀ N (List.ofFn cu)
  let badU : CoinTuple P N → Prop := fun t => ¬ isGoodU G R₀ q₀ x (uOf t.1)
  let badE1 : CoinTuple P N → Prop := fun t =>
    (S : ℝ) / 100 ≤ |(∑ s : Fin S,
      (heavyCountR G R₀ q₀ x (uOf t.1) (runBlock R₀ q₀ N t.2.1 s) : ℝ)) -
      (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x (uOf t.1)|
  let badE3 : CoinTuple P N → Prop := fun t =>
    (T : ℝ) / (dI : ℝ) ≤ |(∑ i : Fin T,
      (heavyIndW G R₀ q₀ x (uOf t.1) (secretWtBit R₀ q₀ N t.2.2.1 i) : ℝ)) -
      (T : ℝ) * pHeavy G R₀ q₀ x (uOf t.1)|
  let badE3' : CoinTuple P N → Prop := fun t =>
    isGoodU G R₀ q₀ x (uOf t.1) ∧
    T ≤ 200 * P.Qpow N * ∑ i : Fin T,
      grayIndW G R₀ q₀ x (uOf t.1) (secretWtBit R₀ q₀ N t.2.2.1 i)
  let badE4 : CoinTuple P N → Prop := fun t =>
    isGoodU G R₀ q₀ x (uOf t.1) ∧
    3 * S ≤ 100 * #{s : Fin S |
      ampEvalDet R₀ (hlOracle G R₀ q₀ x (uOf t.1)) x
        (List.ofFn (runBlock R₀ q₀ N t.2.1 s)) ≠ false}
  let badSLB : CoinTuple P N → Prop := fun t =>
    ∃ slot : Fin (P.numSLBPoly.eval N),
      compBadSlot G R₀ q₀ x t.1 t.2.1 t.2.2.1 slot (slbBlock R₀ q₀ N t.2.2.2.1 slot)
  let badHash : CoinTuple P N → Prop := fun t =>
    ∃ W' ∈ fiberOmega R₀ q₀ x (compZ R₀ q₀ x t.2.2.1),
      W' ≠ BitString.ofList (T * P.D N) (List.ofFn t.2.2.1) ∧
      wordAffineHash (compM R₀ q₀ x t.2.2.1) (List.ofFn t.2.2.2.2) (List.ofFn W') =
        wordAffineHash (compM R₀ q₀ x t.2.2.1) (List.ofFn t.2.2.2.2)
          (List.ofFn (BitString.ofList (T * P.D N) (List.ofFn t.2.2.1)))
  have hB_U : 100 * #{t : CoinTuple P N | badU t} ≤ 2 ^ P.protoRho.eval N := by
    refine card_coinTuple_of_u P N 100 badU (fun cu => ¬ isGoodU G R₀ q₀ x (uOf cu))
      (fun _ => Iff.rfl) ?_
    have h1 := card_filter_extractU R₀ q₀ N (fun u : Fin (P.K N) => ¬ isGoodU G R₀ q₀ x u.val)
    have h2 : 100 * #{u : Fin (P.K N) | ¬ isGoodU G R₀ q₀ x u.val} ≤ P.K N := by
      convert card_badU_le G R₀ q₀ x
    have hpow : 2 ^ P.lenU.eval N = 2 ^ (P.lenU.eval N - P.bK N) * P.K N := by
      change 2 ^ (P.bKPoly.eval N) = 2 ^ (P.bKPoly.eval N - P.bK N) * 2 ^ (P.bK N)
      rw [← pow_add, Nat.sub_add_cancel (P.bK_le_bKPoly N)]
    have heq : #{cu : BitString (P.lenU.eval N) | ¬ isGoodU G R₀ q₀ x (uOf cu)} =
        2 ^ (P.lenU.eval N - P.bK N) * #{u : Fin (P.K N) | ¬ isGoodU G R₀ q₀ x u.val} := by
      convert h1
    rw [heq, hpow, mul_left_comm]; exact Nat.mul_le_mul_left _ h2
  have hB_E1 : 50 * #{t : CoinTuple P N | badE1 t} ≤ 2 ^ P.protoRho.eval N :=
    card_coinTuple_of_r P N 50 badE1 (fun cu cr => (S : ℝ) / 100 ≤
      |(∑ s : Fin S, (heavyCountR G R₀ q₀ x (uOf cu) (runBlock R₀ q₀ N cr s) : ℝ)) -
        (S : ℝ) * (P.Qpow N : ℝ) * pHeavy G R₀ q₀ x (uOf cu)|) (fun _ => Iff.rfl) fun cu => by
      convert card_badE1_le G R₀ q₀ x (uOf cu)
  have hB_E3 : 100 * #{t : CoinTuple P N | badE3 t} ≤ 2 ^ P.protoRho.eval N :=
    card_coinTuple_of_w P N 100 badE3 (fun cu cw => (T : ℝ) / (dI : ℝ) ≤
      |(∑ i : Fin T, (heavyIndW G R₀ q₀ x (uOf cu) (secretWtBit R₀ q₀ N cw i) : ℝ)) -
        (T : ℝ) * pHeavy G R₀ q₀ x (uOf cu)|) (fun _ => Iff.rfl) fun cu => by
      convert card_badE3_le G R₀ q₀ x (uOf cu)
  have hB_E3' : 50 * #{t : CoinTuple P N | badE3' t} ≤ 2 ^ P.protoRho.eval N := by
    refine card_coinTuple_of_w P N 50 badE3' (fun cu cw => isGoodU G R₀ q₀ x (uOf cu) ∧
      T ≤ 200 * P.Qpow N * ∑ i : Fin T, grayIndW G R₀ q₀ x (uOf cu) (secretWtBit R₀ q₀ N cw i))
      (fun _ => Iff.rfl) fun cu => ?_
    by_cases hg : isGoodU G R₀ q₀ x (uOf cu)
    · rw [show #{cw : BitString (P.lenW.eval N) | isGoodU G R₀ q₀ x (uOf cu) ∧
          T ≤ 200 * P.Qpow N * ∑ i : Fin T, grayIndW G R₀ q₀ x (uOf cu)
            (secretWtBit R₀ q₀ N cw i)} = #{cw : BitString (P.lenW.eval N) |
          T ≤ 200 * P.Qpow N * ∑ i : Fin T, grayIndW G R₀ q₀ x (uOf cu)
            (secretWtBit R₀ q₀ N cw i)} from congrArg Finset.card (by ext cw; simp [hg])]
      convert card_badE3'_le G R₀ q₀ x hg
    · simp [hg]
  have hB_E4 : 50 * #{t : CoinTuple P N | badE4 t} ≤ 2 ^ P.protoRho.eval N := by
    refine card_coinTuple_of_r P N 50 badE4 (fun cu cr => isGoodU G R₀ q₀ x (uOf cu) ∧
      3 * S ≤ 100 * #{s : Fin S | ampEvalDet R₀ (hlOracle G R₀ q₀ x (uOf cu)) x
        (List.ofFn (runBlock R₀ q₀ N cr s)) ≠ false}) (fun _ => Iff.rfl) fun cu => ?_
    by_cases hg : isGoodU G R₀ q₀ x (uOf cu)
    · rw [show #{cr : BitString (P.lenR.eval N) | isGoodU G R₀ q₀ x (uOf cu) ∧
          3 * S ≤ 100 * #{s : Fin S | ampEvalDet R₀ (hlOracle G R₀ q₀ x (uOf cu)) x
            (List.ofFn (runBlock R₀ q₀ N cr s)) ≠ false}} = #{cr : BitString (P.lenR.eval N) |
          3 * S ≤ 100 * #{s : Fin S | ampEvalDet R₀ (hlOracle G R₀ q₀ x (uOf cu)) x
            (List.ofFn (runBlock R₀ q₀ N cr s)) ≠ false}} from
        congrArg Finset.card (by ext cr; simp [hg])]
      convert card_badE4_le G R₀ q₀ hstretch hRed hqBound x false
        (by simp [show x ∉ L from hx]) (extractU_lt_K R₀ q₀ N _) hg
    · simp [hg]
  have hB_SLB : 1000 * #{t : CoinTuple P N | badSLB t} ≤ 2 ^ P.protoRho.eval N :=
    card_coinTuple_of_slb P N 1000 badSLB (fun cu cr cw cslb =>
      ∃ slot : Fin (P.numSLBPoly.eval N),
        compBadSlot G R₀ q₀ x cu cr cw slot (slbBlock R₀ q₀ N cslb slot))
      (fun _ => Iff.rfl) fun cu cr cw => by convert card_compBadSLB_le G R₀ q₀ x cu cr cw
  have hB_Hash : 2048 * #{t : CoinTuple P N | badHash t} ≤ 2 ^ P.protoRho.eval N :=
    card_coinTuple_of_hash P N 2048 badHash (fun _ _ cw _ chash =>
      ∃ W' ∈ fiberOmega R₀ q₀ x (compZ R₀ q₀ x cw),
        W' ≠ BitString.ofList (T * P.D N) (List.ofFn cw) ∧
        wordAffineHash (compM R₀ q₀ x cw) (List.ofFn chash) (List.ofFn W') =
          wordAffineHash (compM R₀ q₀ x cw) (List.ofFn chash)
            (List.ofFn (BitString.ofList (T * P.D N) (List.ofFn cw))))
      (fun _ => Iff.rfl) fun _ _ cw _ => by convert card_compBadHash_le R₀ q₀ x cw
  let accP : BitString (P.protoRho.eval N) → Prop := fun c => protoDec G R₀ q₀ (x, List.ofFn c,
    IPGame.run (fun j p => protoMsg R₀ q₀ (x, List.ofFn c, j, p)) (honestProver G R₀ q₀ x)
      (IPGame.evalShape P.protoShape N) 0 []) = true
  have hmap : #{c : BitString (P.protoRho.eval N) | ¬ accP c} ≤ #{t : CoinTuple P N |
      badU t ∨ badE1 t ∨ badE3 t ∨ badE3' t ∨ badE4 t ∨ badSLB t ∨ badHash t} := by
    refine Finset.card_le_card_of_injOn eC (fun c hc => ?_) (fun a _ b _ h => eC.injective h)
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hc ⊢
    by_contra hnone; push Not at hnone
    have hgU : isGoodU G R₀ q₀ x (uOf (eC c).1) := not_not.mp hnone.1
    exact hc (honest_accept_of_good G R₀ q₀ hqBound x c hnone.2.1 hnone.2.2.1
      (fun h => hnone.2.2.2.1 ⟨hgU, h⟩) (fun h => hnone.2.2.2.2.1 ⟨hgU, h⟩)
      hnone.2.2.2.2.2.1 hnone.2.2.2.2.2.2)
  have hbad_le : #{c : BitString (P.protoRho.eval N) | ¬ accP c} ≤ #{t : CoinTuple P N | badU t} +
      #{t : CoinTuple P N | badE1 t} + #{t : CoinTuple P N | badE3 t} +
      #{t : CoinTuple P N | badE3' t} + #{t : CoinTuple P N | badE4 t} +
      #{t : CoinTuple P N | badSLB t} + #{t : CoinTuple P N | badHash t} :=
    hmap.trans (card_filter_or7_le badU badE1 badE3 badE3' badE4 badSLB badHash)
  have hsum_all : #{c : BitString (P.protoRho.eval N) | accP c} +
      #{c : BitString (P.protoRho.eval N) | ¬ accP c} = 2 ^ P.protoRho.eval N := by
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
      card_filter_add_card_filter_not (s := (univ : Finset (BitString (P.protoRho.eval N))))
        (p := accP)
  change 2 * 2 ^ P.protoRho.eval N ≤ 3 * #{c : BitString (P.protoRho.eval N) | accP c}
  omega
end Completeness
end Papers.lipics_itcs_2021_29
