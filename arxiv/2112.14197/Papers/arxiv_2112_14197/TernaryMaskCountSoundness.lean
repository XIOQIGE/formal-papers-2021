module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14197.TernaryQueue
public import Papers.arxiv_2112_14197.TernaryMeetInMiddle
public import Papers.arxiv_2112_14197.TernaryMaskDP
public import Papers.arxiv_2112_14197.TernaryMaskTrieStepSoundness
public import Papers.arxiv_2112_14197.TernaryMaskTrieBuildSoundness
public import Papers.arxiv_2112_14197.TernaryMaskCollectSoundness

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

/-!
# Full Count Soundness of `evalAllChunks`

Proves `evalAllChunks_eq`, equating the 4-tuple output of `evalAllChunks s base chunkSz` to the
exact cardinalities of ternary words `Fin s → Fin 3` containing `2`-twins of lengths
`base, base - 1, base - 2, base - 3` for all `s ≤ 14` and `0 < chunkSz`.
-/

public section

namespace Papers.arxiv_2112_14197

open Finset

/-! ### 1. `dcCountTree` Soundness -/

private lemma listSum_map_snd (ws : List (List (Fin 3) × ℕ)) :
    listSum (ws.map Prod.snd) =
      ∑ i ∈ Finset.range ws.length, if hi : i < ws.length then ws[i].2 else 0 := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    simp only [List.map_cons, listSum_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih, add_comm]
    simp

private lemma bit_or_mask_eq {sz x y : ℕ} (hx : x < 2 ^ sz) (hy : y < 2 ^ sz)
    (P Q : ℕ → Prop)
    (hP : ∀ j < sz, x.testBit j = true ↔ P j)
    (hQ : ∀ j < sz, y.testBit j = true ↔ Q j) :
    (if Nat.beq x (2 ^ sz - 1) then 2 ^ sz - 1 else x ||| y) < 2 ^ sz ∧
    ∀ j < sz, ((if Nat.beq x (2 ^ sz - 1) then 2 ^ sz - 1 else x ||| y).testBit j = true) ↔
      (P j ∨ Q j) := by
  by_cases hfull : Nat.beq x (2 ^ sz - 1) = true
  · have hxeq : x = 2 ^ sz - 1 := Nat.beq_eq.mp hfull
    simp only [hfull, ↓reduceIte]
    refine ⟨Nat.sub_lt (by positivity) (by decide), fun j hj ↦ ?_⟩
    have hxj : x.testBit j = true := by rw [hxeq]; simp [hj]
    have hPj : P j := (hP j hj).mp hxj
    simp [hj, hPj]
  · have hfalse : Nat.beq x (2 ^ sz - 1) = false := by
      cases h : Nat.beq x (2 ^ sz - 1) <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    refine ⟨or_lt_two_pow hx hy, fun j hj ↦ ?_⟩
    rw [Nat.testBit_or, Bool.or_eq_true, hP j hj, hQ j hj]

private lemma pop243_count_eq {sz m : ℕ} (hsz : sz ≤ 256) (hm : m < 2 ^ sz)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ j < sz, m.testBit j = true ↔ P j) :
    pop243 (2 ^ sz - 1) sz m = ∑ j ∈ Finset.range sz, if P j then 1 else 0 := by
  rw [pop243_eq hsz hm, bitPopcount_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < sz := Finset.mem_range.mp hj
  simp [hP j hj_lt]

private lemma dcCountTree_leaf_sound (sz : ℕ) (hsz : sz ≤ 256) (depth : ℕ)
    (x : List (Fin 3) × ℕ) (p0 p1 p2 p3 : List (ℕ × ℕ)) (a0 a1 a2 a3 : ℕ)
    (Q0 Q1 Q2 Q3 : ℕ → ℕ → Prop)
    (hb0 : PairsBounded [x].length sz p0 a0)
    (hb1 : PairsBounded [x].length sz p1 a1)
    (hb2 : PairsBounded [x].length sz p2 a2)
    (hb3 : PairsBounded [x].length sz p3 a3)
    (hq0 : ∀ i < [x].length, ∀ j < sz, pairsHit p0 a0 i j = true ↔ Q0 i j)
    (hq1 : ∀ i < [x].length, ∀ j < sz, pairsHit p1 a1 i j = true ↔ Q1 i j)
    (hq2 : ∀ i < [x].length, ∀ j < sz, pairsHit p2 a2 i j = true ↔ Q2 i j)
    (hq3 : ∀ i < [x].length, ∀ j < sz, pairsHit p3 a3 i j = true ↔ Q3 i j) :
    let res := dcCountTree (2 ^ sz - 1) sz (buildWtTree depth ([x].map Prod.snd))
      p0 p1 p2 p3 a0 a1 a2 a3
    res.1 = (∑ i ∈ Finset.range [x].length,
      (if hi : i < [x].length then [x][i].2 else 0) *
        ∑ j ∈ Finset.range sz, by classical exact if Q0 i j then 1 else 0) ∧
    res.2.1 = (∑ i ∈ Finset.range [x].length,
      (if hi : i < [x].length then [x][i].2 else 0) *
        ∑ j ∈ Finset.range sz,
          by classical exact if (Q0 i j ∨ Q1 i j) then 1 else 0) ∧
    res.2.2.1 = (∑ i ∈ Finset.range [x].length,
      (if hi : i < [x].length then [x][i].2 else 0) *
        ∑ j ∈ Finset.range sz,
          by classical exact if (Q0 i j ∨ Q1 i j ∨ Q2 i j) then 1 else 0) ∧
    res.2.2.2 = (∑ i ∈ Finset.range [x].length,
      (if hi : i < [x].length then [x][i].2 else 0) *
        ∑ j ∈ Finset.range sz,
          by classical exact if (Q0 i j ∨ Q1 i j ∨ Q2 i j ∨ Q3 i j) then 1 else 0) := by
  classical
  simp only [List.map_cons, List.map_nil, buildWtTree_singleton, dcCountTree_leaf]
  obtain ⟨hm0_lt, hm0_bit⟩ := orPairs_sound sz p0 a0 hb0
  obtain ⟨ho1_lt, ho1_bit⟩ := orPairs_sound sz p1 a1 hb1
  obtain ⟨ho2_lt, ho2_bit⟩ := orPairs_sound sz p2 a2 hb2
  obtain ⟨ho3_lt, ho3_bit⟩ := orPairs_sound sz p3 a3 hb3
  have h0 : ∀ j < sz, (orPairs p0 a0).testBit j = true ↔ Q0 0 j := fun j hj ↦ by
    rw [hm0_bit j hj, hq0 0 (by simp) j hj]
  have ho1' : ∀ j < sz, (orPairs p1 a1).testBit j = true ↔ Q1 0 j := fun j hj ↦ by
    rw [ho1_bit j hj, hq1 0 (by simp) j hj]
  have ho2' : ∀ j < sz, (orPairs p2 a2).testBit j = true ↔ Q2 0 j := fun j hj ↦ by
    rw [ho2_bit j hj, hq2 0 (by simp) j hj]
  have ho3' : ∀ j < sz, (orPairs p3 a3).testBit j = true ↔ Q3 0 j := fun j hj ↦ by
    rw [ho3_bit j hj, hq3 0 (by simp) j hj]
  obtain ⟨hm1_lt, h1⟩ := bit_or_mask_eq hm0_lt ho1_lt (Q0 0) (Q1 0) h0 ho1'
  obtain ⟨hm2_lt, h2⟩ := bit_or_mask_eq hm1_lt ho2_lt
    (fun j ↦ Q0 0 j ∨ Q1 0 j) (Q2 0) h1 ho2'
  obtain ⟨hm3_lt, h3⟩ := bit_or_mask_eq hm2_lt ho3_lt
    (fun j ↦ (Q0 0 j ∨ Q1 0 j) ∨ Q2 0 j) (Q3 0) h2 ho3'
  set m0 := orPairs p0 a0
  set m1 := if Nat.beq m0 (2 ^ sz - 1) then 2 ^ sz - 1 else m0 ||| orPairs p1 a1
  set m2 := if Nat.beq m1 (2 ^ sz - 1) then 2 ^ sz - 1 else m1 ||| orPairs p2 a2
  set m3 := if Nat.beq m2 (2 ^ sz - 1) then 2 ^ sz - 1 else m2 ||| orPairs p3 a3
  have hc0 : pop243 (2 ^ sz - 1) sz m0 =
      ∑ j ∈ Finset.range sz, if Q0 0 j then 1 else 0 := pop243_count_eq hsz hm0_lt _ h0
  have hc1 : (if Nat.beq m1 m0 then pop243 (2 ^ sz - 1) sz m0
      else pop243 (2 ^ sz - 1) sz m1) =
      ∑ j ∈ Finset.range sz, if (Q0 0 j ∨ Q1 0 j) then 1 else 0 := by
    have hpop1 := pop243_count_eq hsz hm1_lt _ h1
    split_ifs with heq
    · rw [Nat.beq_eq.mp heq] at hpop1; exact hpop1
    · exact hpop1
  have hc2 : (if Nat.beq m2 m1 then
        (if Nat.beq m1 m0 then pop243 (2 ^ sz - 1) sz m0 else pop243 (2 ^ sz - 1) sz m1)
      else pop243 (2 ^ sz - 1) sz m2) =
      ∑ j ∈ Finset.range sz, if (Q0 0 j ∨ Q1 0 j ∨ Q2 0 j) then 1 else 0 := by
    have hpop2 := pop243_count_eq hsz hm2_lt (fun j ↦ Q0 0 j ∨ Q1 0 j ∨ Q2 0 j)
      (fun j hj ↦ by simpa [or_assoc] using h2 j hj)
    split_ifs with h21 h10
    · rw [Nat.beq_eq.mp h21, Nat.beq_eq.mp h10] at hpop2; exact hpop2
    · rw [Nat.beq_eq.mp h21] at hpop2; exact hpop2
    · exact hpop2
  have hc3 : (if Nat.beq m3 m2 then
        (if Nat.beq m2 m1 then
          (if Nat.beq m1 m0 then pop243 (2 ^ sz - 1) sz m0 else pop243 (2 ^ sz - 1) sz m1)
        else pop243 (2 ^ sz - 1) sz m2)
      else pop243 (2 ^ sz - 1) sz m3) =
      ∑ j ∈ Finset.range sz, if (Q0 0 j ∨ Q1 0 j ∨ Q2 0 j ∨ Q3 0 j) then 1 else 0 := by
    have hpop3 := pop243_count_eq hsz hm3_lt (fun j ↦ Q0 0 j ∨ Q1 0 j ∨ Q2 0 j ∨ Q3 0 j)
      (fun j hj ↦ by simpa [or_assoc] using h3 j hj)
    split_ifs with h32 h21 h10
    · rw [Nat.beq_eq.mp h32, Nat.beq_eq.mp h21, Nat.beq_eq.mp h10] at hpop3; exact hpop3
    · rw [Nat.beq_eq.mp h32, Nat.beq_eq.mp h21] at hpop3; exact hpop3
    · rw [Nat.beq_eq.mp h32] at hpop3; exact hpop3
    · exact hpop3
  simp only [List.length_singleton, Finset.sum_range_one, Nat.zero_lt_succ, ↓reduceDIte,
    List.getElem_cons_zero]
  exact ⟨congrArg (x.2 * ·) hc0, congrArg (x.2 * ·) hc1,
    congrArg (x.2 * ·) hc2, congrArg (x.2 * ·) hc3⟩

private lemma dcCountTree_sound (sz : ℕ) (hsz : sz ≤ 256) (depth : ℕ) :
    ∀ (ws : List (List (Fin 3) × ℕ)),
      0 < ws.length → ws.length ≤ 2 ^ depth →
      ∀ (p0 p1 p2 p3 : List (ℕ × ℕ)) (a0 a1 a2 a3 : ℕ)
        (Q0 Q1 Q2 Q3 : ℕ → ℕ → Prop),
        PairsBounded ws.length sz p0 a0 →
        PairsBounded ws.length sz p1 a1 →
        PairsBounded ws.length sz p2 a2 →
        PairsBounded ws.length sz p3 a3 →
        (∀ i < ws.length, ∀ j < sz, pairsHit p0 a0 i j = true ↔ Q0 i j) →
        (∀ i < ws.length, ∀ j < sz, pairsHit p1 a1 i j = true ↔ Q1 i j) →
        (∀ i < ws.length, ∀ j < sz, pairsHit p2 a2 i j = true ↔ Q2 i j) →
        (∀ i < ws.length, ∀ j < sz, pairsHit p3 a3 i j = true ↔ Q3 i j) →
        let res := dcCountTree (2 ^ sz - 1) sz (buildWtTree depth (ws.map Prod.snd))
          p0 p1 p2 p3 a0 a1 a2 a3
        res.1 = (∑ i ∈ Finset.range ws.length,
          (if hi : i < ws.length then ws[i].2 else 0) *
            ∑ j ∈ Finset.range sz, by classical exact if Q0 i j then 1 else 0) ∧
        res.2.1 = (∑ i ∈ Finset.range ws.length,
          (if hi : i < ws.length then ws[i].2 else 0) *
            ∑ j ∈ Finset.range sz,
              by classical exact if (Q0 i j ∨ Q1 i j) then 1 else 0) ∧
        res.2.2.1 = (∑ i ∈ Finset.range ws.length,
          (if hi : i < ws.length then ws[i].2 else 0) *
            ∑ j ∈ Finset.range sz,
              by classical exact if (Q0 i j ∨ Q1 i j ∨ Q2 i j) then 1 else 0) ∧
        res.2.2.2 = (∑ i ∈ Finset.range ws.length,
          (if hi : i < ws.length then ws[i].2 else 0) *
            ∑ j ∈ Finset.range sz,
              by classical exact if (Q0 i j ∨ Q1 i j ∨ Q2 i j ∨ Q3 i j) then 1 else 0) := by
  induction depth with
  | zero =>
    intro ws hpos hle p0 p1 p2 p3 a0 a1 a2 a3 Q0 Q1 Q2 Q3 hb0 hb1 hb2 hb3 hq0 hq1 hq2 hq3
    rcases ws with _ | ⟨x, rest⟩
    · simp at hpos
    rcases rest with _ | ⟨y, tail⟩
    · exact dcCountTree_leaf_sound sz hsz 0 x p0 p1 p2 p3 a0 a1 a2 a3 Q0 Q1 Q2 Q3
        hb0 hb1 hb2 hb3 hq0 hq1 hq2 hq3
    · simp only [List.length_cons, pow_zero] at hle; omega
  | succ d ih =>
    intro ws hpos hle p0 p1 p2 p3 a0 a1 a2 a3 Q0 Q1 Q2 Q3 hb0 hb1 hb2 hb3 hq0 hq1 hq2 hq3
    rcases ws with _ | ⟨x, rest⟩
    · simp at hpos
    rcases rest with _ | ⟨y, tail⟩
    · exact dcCountTree_leaf_sound sz hsz (d + 1) x p0 p1 p2 p3 a0 a1 a2 a3 Q0 Q1 Q2 Q3
        hb0 hb1 hb2 hb3 hq0 hq1 hq2 hq3
    · set ws := x :: y :: tail
      set n := ws.length
      set mid := n / 2
      have hmid_pos : 0 < mid := by simp [mid, n, ws]
      have hnR_pos : 0 < n - mid := by simp [mid, n, ws]; omega
      have hmid_le : mid ≤ 2 ^ d := by rw [pow_succ'] at hle; omega
      have hnR_le : n - mid ≤ 2 ^ d := by rw [pow_succ'] at hle; omega
      have hn_split : mid + (n - mid) = n := Nat.add_sub_cancel' (Nat.div_le_self n 2)
      have hsplit0 := splitPairsTail_sound mid (n - mid) sz p0 a0 [] [] hb0.acc_lt
        (fun p hp ↦ by simpa only [hn_split] using hb0.mem hp)
        (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      have hsplit1 := splitPairsTail_sound mid (n - mid) sz p1 a1 [] [] hb1.acc_lt
        (fun p hp ↦ by simpa only [hn_split] using hb1.mem hp)
        (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      have hsplit2 := splitPairsTail_sound mid (n - mid) sz p2 a2 [] [] hb2.acc_lt
        (fun p hp ↦ by simpa only [hn_split] using hb2.mem hp)
        (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      have hsplit3 := splitPairsTail_sound mid (n - mid) sz p3 a3 [] [] hb3.acc_lt
        (fun p hp ↦ by simpa only [hn_split] using hb3.mem hp)
        (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      simp only [List.any_nil, Bool.or_false, hn_split] at hsplit0 hsplit1 hsplit2 hsplit3
      have hn_map : (ws.map Prod.snd).length = n := by simp [n]
      have hmid_map : (ws.map Prod.snd).length / 2 = mid := by simp [mid, n]
      have htake_map : (ws.map Prod.snd).take mid = (ws.take mid).map Prod.snd := by
        rw [List.map_take]
      have hdrop_map : (ws.map Prod.snd).drop mid = (ws.drop mid).map Prod.snd := by
        rw [List.map_drop]
      have htake_len : (ws.take mid).length = mid := by
        rw [List.length_take]; exact Nat.min_eq_left (Nat.div_le_self n 2)
      have hdrop_len : (ws.drop mid).length = n - mid := by rw [List.length_drop]
      have hmap_cons : ws.map Prod.snd = x.2 :: y.2 :: tail.map Prod.snd := rfl
      rw [hmap_cons, buildWtTree_succ_cons_cons, dcCountTree_node]
      dsimp only
      rw [← hmap_cons, hmid_map, hn_map]
      cases hna0 : Nat.beq (splitPairsTail (2 ^ mid - 1) mid (2 ^ n - 1) p0 a0 [] []).1
          (2 ^ sz - 1) with
      | true =>
        dsimp only
        have hna0_eq :
            (splitPairsTail (2 ^ mid - 1) mid (2 ^ n - 1) p0 a0 [] []).1 = 2 ^ sz - 1 :=
          Nat.beq_eq.mp hna0
        have hQ0_all : ∀ i < n, ∀ j < sz, Q0 i j := fun i hi j hj ↦ by
          have hbit : (2 ^ sz - 1).testBit j = true := by simp [hj]
          by_cases him : i < mid
          · have hhit := hsplit0.2.2.1 i him j hj
            rw [← hq0 i hi j hj, ← hhit]
            exact pairsHit_of_acc_testBit (hna0_eq ▸ hbit)
          · have hiR : i - mid < n - mid := by omega
            have him_eq : mid + (i - mid) = i := by omega
            have hhit := hsplit0.2.2.2 (i - mid) hiR j hj
            rw [him_eq] at hhit
            rw [← hq0 i hi j hj, ← hhit]
            exact pairsHit_of_acc_testBit (hna0_eq ▸ hbit)
        have hsum_eq : ∀ (R : ℕ → ℕ → Prop) (hinst : ∀ i j, Decidable (R i j)),
            (∀ i < n, ∀ j < sz, R i j) →
            (∑ i ∈ Finset.range n, (if hi : i < n then ws[i].2 else 0) *
              ∑ j ∈ Finset.range sz, @ite ℕ (R i j) (hinst i j) 1 0) =
              listSum (ws.map Prod.snd) * sz := by
          intro R hinst hR
          rw [listSum_map_snd, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt : i < n := Finset.mem_range.mp hi
          congr 1
          have hc : ∑ j ∈ Finset.range sz, @ite ℕ (R i j) (hinst i j) 1 0 =
              ∑ _j ∈ Finset.range sz, 1 := Finset.sum_congr rfl fun j hj ↦ by
            simp [hR i hi_lt j (Finset.mem_range.mp hj)]
          rw [hc, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        refine ⟨(hsum_eq Q0 _ hQ0_all).symm, ?_, ?_, ?_⟩
        · exact (hsum_eq (fun i j ↦ Q0 i j ∨ Q1 i j) _
            fun i hi j hj ↦ Or.inl (hQ0_all i hi j hj)).symm
        · exact (hsum_eq (fun i j ↦ Q0 i j ∨ Q1 i j ∨ Q2 i j) _
            fun i hi j hj ↦ Or.inl (hQ0_all i hi j hj)).symm
        · exact (hsum_eq (fun i j ↦ Q0 i j ∨ Q1 i j ∨ Q2 i j ∨ Q3 i j) _
            fun i hi j hj ↦ Or.inl (hQ0_all i hi j hj)).symm
      | false =>
        dsimp only
        rw [htake_map, hdrop_map]
        have ihL := ih (ws.take mid)
          (by rw [htake_len]; exact hmid_pos) (by rw [htake_len]; exact hmid_le)
          _ _ _ _ _ _ _ _ Q0 Q1 Q2 Q3
          (by rw [htake_len]; exact hsplit0.1) (by rw [htake_len]; exact hsplit1.1)
          (by rw [htake_len]; exact hsplit2.1) (by rw [htake_len]; exact hsplit3.1)
          (fun i hi j hj ↦ by
            rw [htake_len] at hi
            rw [hsplit0.2.2.1 i hi j hj, hq0 i (by omega) j hj])
          (fun i hi j hj ↦ by
            rw [htake_len] at hi
            rw [hsplit1.2.2.1 i hi j hj, hq1 i (by omega) j hj])
          (fun i hi j hj ↦ by
            rw [htake_len] at hi
            rw [hsplit2.2.2.1 i hi j hj, hq2 i (by omega) j hj])
          (fun i hi j hj ↦ by
            rw [htake_len] at hi
            rw [hsplit3.2.2.1 i hi j hj, hq3 i (by omega) j hj])
        have ihR := ih (ws.drop mid)
          (by rw [hdrop_len]; exact hnR_pos) (by rw [hdrop_len]; exact hnR_le)
          _ _ _ _ _ _ _ _
          (fun i j ↦ Q0 (mid + i) j) (fun i j ↦ Q1 (mid + i) j)
          (fun i j ↦ Q2 (mid + i) j) (fun i j ↦ Q3 (mid + i) j)
          (by rw [hdrop_len]; exact hsplit0.2.1) (by rw [hdrop_len]; exact hsplit1.2.1)
          (by rw [hdrop_len]; exact hsplit2.2.1) (by rw [hdrop_len]; exact hsplit3.2.1)
          (fun i hi j hj ↦ by
            rw [hdrop_len] at hi
            rw [hsplit0.2.2.2 i hi j hj, hq0 (mid + i) (by omega) j hj])
          (fun i hi j hj ↦ by
            rw [hdrop_len] at hi
            rw [hsplit1.2.2.2 i hi j hj, hq1 (mid + i) (by omega) j hj])
          (fun i hi j hj ↦ by
            rw [hdrop_len] at hi
            rw [hsplit2.2.2.2 i hi j hj, hq2 (mid + i) (by omega) j hj])
          (fun i hi j hj ↦ by
            rw [hdrop_len] at hi
            rw [hsplit3.2.2.2 i hi j hj, hq3 (mid + i) (by omega) j hj])
        have hmerge : ∀ f : ℕ → ℕ,
            (∑ i ∈ Finset.range (ws.take mid).length,
              (if hi : i < (ws.take mid).length then (ws.take mid)[i].2 else 0) * f i) +
            (∑ i ∈ Finset.range (ws.drop mid).length,
              (if hi : i < (ws.drop mid).length then (ws.drop mid)[i].2 else 0) *
                f (mid + i)) =
            ∑ i ∈ Finset.range n, (if hi : i < n then ws[i].2 else 0) * f i := by
          intro f
          have hLsum :
              ∑ i ∈ Finset.range (ws.take mid).length,
                (if hi : i < (ws.take mid).length then (ws.take mid)[i].2 else 0) * f i =
              ∑ i ∈ Finset.range mid, (if hi : i < n then ws[i].2 else 0) * f i := by
            simp only [htake_len]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have him : i < mid := Finset.mem_range.mp hi
            have hin : i < n := by omega
            simp [him, hin]
          have hRsum :
              ∑ i ∈ Finset.range (ws.drop mid).length,
                (if hi : i < (ws.drop mid).length then (ws.drop mid)[i].2 else 0) *
                  f (mid + i) =
              ∑ i ∈ Finset.range (n - mid),
                (if hi : mid + i < n then ws[mid + i].2 else 0) * f (mid + i) := by
            simp only [hdrop_len]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hiR : i < n - mid := Finset.mem_range.mp hi
            have hin : mid + i < n := by omega
            simp [hiR, hin, List.getElem_drop]
          rw [hLsum, hRsum, ← Finset.sum_range_add, hn_split]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ihL.1, ihR.1]; exact hmerge _
        · rw [ihL.2.1, ihR.2.1]; exact hmerge _
        · rw [ihL.2.2.1, ihR.2.2.1]; exact hmerge _
        · rw [ihL.2.2.2, ihR.2.2.2]; exact hmerge _

/-! ### 2. Chunk Evaluation and Exact Total Twin Counts (`evalAllChunks_eq`) -/

private lemma lookupQTrie_qtState_le4 {u : List (Fin 3)} (hu : u.length ≤ 7) (q : List (Fin 3)) :
    lookupQTrie (qtState u) q ≤ 4 := by
  by_cases h0 : lookupQTrie (qtState u) q = 0
  · omega
  · obtain ⟨m, hm⟩ : ∃ m, lookupQTrie (qtState u) q = m + 1 :=
      ⟨lookupQTrie (qtState u) q - 1, by omega⟩
    have hbd := lookupQTrie_qtState_bounds (u := u) (q := q) (m := m) (by omega)
    omega

private lemma evalWeightedWords_sum_range (ws' : List (List (Fin 3) × ℕ))
    (g : List (Fin 3) → ℕ) :
    evalWeightedWords g ws' =
      ∑ i ∈ Finset.range ws'.length,
        (if hi : i < ws'.length then ws'[i].2 else 0) *
          (if hi : i < ws'.length then g ws'[i].1 else 0) := by
  rw [evalWeightedWords_eq]
  induction ws' with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih, add_comm]
    simp

private def chunkWordCount (L R sz c t : ℕ) (uList : List (Fin 3)) : ℕ :=
  ∑ j ∈ Finset.range sz,
    if HasRTwins 2 t
      (Fin.append (fun i : Fin L ↦ uList.getD i.val 0)
        (rightWord R (c * sz + j))) then 1 else 0

private lemma sum_ite_eq_evalWeightedWords (L R sz c t : ℕ)
    (ws : List (List (Fin 3) × ℕ))
    (P : ℕ → ℕ → Prop) (inst : ∀ i j, Decidable (P i j))
    (hP : ∀ (i : ℕ) (hi : i < ws.length) (j : ℕ) (_hj : j < sz),
      P i j ↔ HasRTwins 2 t
        (Fin.append (fun a : Fin L ↦ ws[i].1.getD a.val 0)
          (rightWord R (c * sz + j)))) :
    (∑ i ∈ Finset.range ws.length, (if hi : i < ws.length then ws[i].2 else 0) *
      ∑ j ∈ Finset.range sz, @ite ℕ (P i j) (inst i j) 1 0) =
    evalWeightedWords (chunkWordCount L R sz c t) ws := by
  rw [evalWeightedWords_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < ws.length := Finset.mem_range.mp hi
  simp only [hi_lt, ↓reduceDIte]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < sz := Finset.mem_range.mp hj
  have hiff := hP i hi_lt j hj_lt
  split_ifs
  · rfl
  · exact absurd (hiff.mp ‹P i j›) ‹¬ HasRTwins 2 t _›
  · exact absurd (hiff.mpr ‹HasRTwins 2 t _›) ‹¬ P i j›
  · rfl

private lemma or4_equiv_hasRTwins {f : List (Fin 3) → ℕ} {g : List (Fin 3) → ℕ}
    {base : ℕ} {q0 q1 q2 q3 : Prop} {H : ℕ → Prop}
    (htw : ∀ t : ℕ, H t ↔ ∃ q, 1 ≤ f q ∧ 1 ≤ g q ∧ t ≤ (f q - 1) + q.length + (g q - 1))
    (hp0 : q0 ↔ ∃ q, 1 ≤ f q ∧ 1 ≤ g q ∧ base ≤ (f q - 1) + q.length + (g q - 1))
    (hp1 : q1 ↔ ∃ q, 1 ≤ f q ∧ 1 ≤ g q ∧ (f q - 1) + q.length + (g q - 1) = base - 1)
    (hp2 : q2 ↔ ∃ q, 1 ≤ f q ∧ 1 ≤ g q ∧ (f q - 1) + q.length + (g q - 1) = base - 2)
    (hp3 : q3 ↔ ∃ q, 1 ≤ f q ∧ 1 ≤ g q ∧ (f q - 1) + q.length + (g q - 1) = base - 3) :
    (q0 ↔ H base) ∧ ((q0 ∨ q1) ↔ H (base - 1)) ∧
    ((q0 ∨ q1 ∨ q2) ↔ H (base - 2)) ∧ ((q0 ∨ q1 ∨ q2 ∨ q3) ↔ H (base - 3)) := by
  refine ⟨hp0.trans (htw base).symm, ?_, ?_, ?_⟩
  · refine (or_congr hp0 hp1).trans (Iff.trans ?_ (htw (base - 1)).symm)
    constructor
    · rintro (⟨q, h1, h2, hge⟩ | ⟨q, h1, h2, heq⟩) <;> exact ⟨q, h1, h2, by omega⟩
    · rintro ⟨q, h1, h2, hge⟩
      by_cases hge0 : base ≤ (f q - 1) + q.length + (g q - 1)
      · exact Or.inl ⟨q, h1, h2, hge0⟩
      · exact Or.inr ⟨q, h1, h2, by omega⟩
  · refine (or_congr hp0 (or_congr hp1 hp2)).trans (Iff.trans ?_ (htw (base - 2)).symm)
    constructor
    · rintro (⟨q, h1, h2, hge⟩ | ⟨q, h1, h2, heq⟩ | ⟨q, h1, h2, heq⟩) <;>
        exact ⟨q, h1, h2, by omega⟩
    · rintro ⟨q, h1, h2, hge⟩
      by_cases hge0 : base ≤ (f q - 1) + q.length + (g q - 1)
      · exact Or.inl ⟨q, h1, h2, hge0⟩
      · by_cases hge1 : (f q - 1) + q.length + (g q - 1) = base - 1
        · exact Or.inr (Or.inl ⟨q, h1, h2, hge1⟩)
        · exact Or.inr (Or.inr ⟨q, h1, h2, by omega⟩)
  · refine (or_congr hp0 (or_congr hp1 (or_congr hp2 hp3))).trans
      (Iff.trans ?_ (htw (base - 3)).symm)
    constructor
    · rintro (⟨q, h1, h2, hge⟩ | ⟨q, h1, h2, heq⟩ | ⟨q, h1, h2, heq⟩ | ⟨q, h1, h2, heq⟩) <;>
        exact ⟨q, h1, h2, by omega⟩
    · rintro ⟨q, h1, h2, hge⟩
      by_cases hge0 : base ≤ (f q - 1) + q.length + (g q - 1)
      · exact Or.inl ⟨q, h1, h2, hge0⟩
      · by_cases hge1 : (f q - 1) + q.length + (g q - 1) = base - 1
        · exact Or.inr (Or.inl ⟨q, h1, h2, hge1⟩)
        · by_cases hge2 : (f q - 1) + q.length + (g q - 1) = base - 2
          · exact Or.inr (Or.inr (Or.inl ⟨q, h1, h2, hge2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨q, h1, h2, by omega⟩))

private lemma evalSliceWithRT_eq {L R base sz c : ℕ}
    (hL : L ≤ 7) (hR : R ≤ 7) (hsz_le : sz ≤ 256)
    (hc : R ≤ 5 → c = 0) (hsz_eq : sz = if R ≤ 5 then 3 ^ R else 243)
    (ws : List (List (Fin 3) × ℕ)) (hws_pos : 0 < ws.length) (hws_le : ws.length ≤ 1024)
    (hw_len : ∀ p ∈ ws, p.1.length = L) :
    let rt := buildRightChunkTrie R c
    let res := evalSliceWithRT L base sz (2 ^ sz - 1) rt ws
    res.1 = evalWeightedWords (chunkWordCount L R sz c base) ws ∧
    res.2.1 = evalWeightedWords (chunkWordCount L R sz c (base - 1)) ws ∧
    res.2.2.1 = evalWeightedWords (chunkWordCount L R sz c (base - 2)) ws ∧
    res.2.2.2 = evalWeightedWords (chunkWordCount L R sz c (base - 3)) ws := by
  classical
  dsimp only
  rw [evalSliceWithRT_def]
  dsimp only
  set lt := buildLeftMaskTrie ws L
  set rt := buildRightChunkTrie R c
  let fL : ℕ → List (Fin 3) → ℕ := fun i q ↦
    if hi : i < ws.length then lookupQTrie (qtState ws[i].1) q else 0
  let fR : ℕ → List (Fin 3) → ℕ := fun j q ↦
    if hj : j < sz then
      lookupQTrie (qtState (List.ofFn (rightWord R (c * sz + j))).reverse) q.reverse
    else 0
  have hfL_bd : ∀ i q, i < ws.length → fL i q ≤ 4 := fun i q hi ↦ by
    simp only [fL, hi, ↓reduceDIte]
    exact lookupQTrie_qtState_le4 (by rw [hw_len _ (List.getElem_mem _)]; exact hL) q
  have hfR_bd : ∀ j q, j < sz → fR j q ≤ 4 := fun j q hj ↦ by
    simp only [fR, hj, ↓reduceDIte]
    exact lookupQTrie_qtState_le4 (by simpa using hR) q.reverse
  have hmL : MatchesAt ws.length fL lt := (matchesAt_iff _ _ _).mpr fun q i k ↦ by
    have hbl := buildLeftMaskTrie_matches ws L hw_len q i k
    by_cases hi : i < ws.length <;> simp [lt, fL, hi, hbl]
  have hmR : MatchesAt sz fR rt := (matchesAt_iff _ _ _).mpr fun q j k ↦ by
    have hbr := buildRightChunkTrie_matchesRev R c hc q j k
    dsimp only at hbr
    rw [← hsz_eq] at hbr
    by_cases hj : j < sz <;> simp [rt, fR, hj, hbr]
  have hcp := collectPairs_sound ws.length sz base lt rt 0 fL fR hfL_bd hfR_bd hmL hmR
    ([], [], [], []) (tuple4Bounded_empty ws.length sz)
  generalize collectPairs base 0 lt rt ([], [], [], []) = cp at hcp ⊢
  rcases cp with ⟨p0, p1, p2, p3⟩
  dsimp only
  have htw_equiv : ∀ (i : ℕ) (hi : i < ws.length) (j : ℕ) (_hj : j < sz) (t : ℕ),
      HasRTwins 2 t (Fin.append (fun a : Fin L ↦ ws[i].1.getD a.val 0)
        (rightWord R (c * sz + j))) ↔
      ∃ q : List (Fin 3), 1 ≤ fL i q ∧ 1 ≤ fR j q ∧
        t ≤ (fL i q - 1) + q.length + (fR j q - 1) := by
    intro i hi j hj t
    have hlen : ws[i].1.length = L := hw_len _ (List.getElem_mem _)
    have hu_eq : List.ofFn (fun a : Fin L ↦ ws[i].1.getD a.val 0) = ws[i].1 := by
      refine List.ext_getElem (by simp [hlen]) fun a ha1 _ ↦ ?_
      rw [List.length_ofFn] at ha1
      simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hlen ▸ ha1), Option.getD_some]
    rw [hasRTwins_append_iff_qtState, hu_eq]
    constructor
    · rintro ⟨q, mL, mR, hmL', hmR', ht⟩
      refine ⟨q, ?_, ?_, ?_⟩
      · simp only [fL, hi, ↓reduceDIte]; omega
      · simp only [fR, hj, ↓reduceDIte]; omega
      · simp only [fL, fR, hi, hj, ↓reduceDIte]; omega
    · rintro ⟨q, h1, h2, ht⟩
      refine ⟨q, fL i q - 1, fR j q - 1, ?_, ?_, ht⟩
      · simp only [fL, hi, ↓reduceDIte] at h1 ⊢; omega
      · simp only [fR, hj, ↓reduceDIte] at h2 ⊢; omega
  let Q0 : ℕ → ℕ → Prop := fun i j ↦ pairsHit p0 0 i j = true
  let Q1 : ℕ → ℕ → Prop := fun i j ↦ pairsHit p1 0 i j = true
  let Q2 : ℕ → ℕ → Prop := fun i j ↦ pairsHit p2 0 i j = true
  let Q3 : ℕ → ℕ → Prop := fun i j ↦ pairsHit p3 0 i j = true
  have hQ_equiv : ∀ (i : ℕ) (hi : i < ws.length) (j : ℕ) (_hj : j < sz),
      (Q0 i j ↔ HasRTwins 2 base (Fin.append (fun a : Fin L ↦ ws[i].1.getD a.val 0)
        (rightWord R (c * sz + j)))) ∧
      ((Q0 i j ∨ Q1 i j) ↔ HasRTwins 2 (base - 1)
        (Fin.append (fun a : Fin L ↦ ws[i].1.getD a.val 0)
          (rightWord R (c * sz + j)))) ∧
      ((Q0 i j ∨ Q1 i j ∨ Q2 i j) ↔ HasRTwins 2 (base - 2)
        (Fin.append (fun a : Fin L ↦ ws[i].1.getD a.val 0)
          (rightWord R (c * sz + j)))) ∧
      ((Q0 i j ∨ Q1 i j ∨ Q2 i j ∨ Q3 i j) ↔ HasRTwins 2 (base - 3)
        (Fin.append (fun a : Fin L ↦ ws[i].1.getD a.val 0)
          (rightWord R (c * sz + j)))) := fun i hi j hj ↦ by
    have hpair := hcp.2 i hi j hj
    simp only [pairsHit_nil, Nat.zero_testBit, Bool.false_eq_true, false_or, zero_add] at hpair
    exact or4_equiv_hasRTwins (htw_equiv i hi j hj) hpair.1 hpair.2.1 hpair.2.2.1 hpair.2.2.2
  have hdc := dcCountTree_sound sz hsz_le 10 ws hws_pos (by simpa using hws_le)
    p0 p1 p2 p3 0 0 0 0 Q0 Q1 Q2 Q3
    hcp.1.unpack.1 hcp.1.unpack.2.1 hcp.1.unpack.2.2.1 hcp.1.unpack.2.2.2
    (fun _ _ _ _ ↦ Iff.rfl) (fun _ _ _ _ ↦ Iff.rfl)
    (fun _ _ _ _ ↦ Iff.rfl) (fun _ _ _ _ ↦ Iff.rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hdc.1.trans (sum_ite_eq_evalWeightedWords L R sz c base ws Q0
      (fun i j ↦ Classical.propDecidable (Q0 i j)) fun i hi j hj ↦ (hQ_equiv i hi j hj).1)
  · exact hdc.2.1.trans (sum_ite_eq_evalWeightedWords L R sz c (base - 1) ws
      (fun i j ↦ Q0 i j ∨ Q1 i j)
      (fun i j ↦ @instDecidableOr _ _ (Classical.propDecidable (Q0 i j))
        (Classical.propDecidable (Q1 i j)))
      fun i hi j hj ↦ (hQ_equiv i hi j hj).2.1)
  · exact hdc.2.2.1.trans (sum_ite_eq_evalWeightedWords L R sz c (base - 2) ws
      (fun i j ↦ Q0 i j ∨ Q1 i j ∨ Q2 i j)
      (fun i j ↦ @instDecidableOr _ _ (Classical.propDecidable (Q0 i j))
        (@instDecidableOr _ _ (Classical.propDecidable (Q1 i j))
          (Classical.propDecidable (Q2 i j))))
      fun i hi j hj ↦ (hQ_equiv i hi j hj).2.2.1)
  · exact hdc.2.2.2.trans (sum_ite_eq_evalWeightedWords L R sz c (base - 3) ws
      (fun i j ↦ Q0 i j ∨ Q1 i j ∨ Q2 i j ∨ Q3 i j)
      (fun i j ↦ @instDecidableOr _ _ (Classical.propDecidable (Q0 i j))
        (@instDecidableOr _ _ (Classical.propDecidable (Q1 i j))
          (@instDecidableOr _ _ (Classical.propDecidable (Q2 i j))
            (Classical.propDecidable (Q3 i j)))))
      fun i hi j hj ↦ (hQ_equiv i hi j hj).2.2.2)

private lemma evalWeightedWords_append (f : List (Fin 3) → ℕ)
    (xs ys : List (List (Fin 3) × ℕ)) :
    evalWeightedWords f (xs ++ ys) = evalWeightedWords f xs + evalWeightedWords f ys := by
  simp [evalWeightedWords_eq]

private lemma chunksOf_flatten {α : Type} :
    ∀ (fuel k : ℕ) (xs : List α), (chunksOf fuel k xs).flatten = xs
  | _, _, [] => by simp
  | 0, _, _ :: _ => by simp [chunksOf_zero_cons]
  | fuel + 1, k, x :: xs => by
    rw [chunksOf_succ_cons, List.flatten_cons, chunksOf_flatten fuel k _, List.take_append_drop]

private lemma chunksOf_mem_bounds {α : Type} :
    ∀ (fuel k : ℕ), 0 < k → ∀ (xs : List α) (ws : List α),
      ws ∈ chunksOf fuel k xs → 0 < ws.length ∧ ws.length ≤ xs.length
  | _, _, _, [], _, h => by simp at h
  | 0, _, _, x :: xs, ws, h => by
    rw [chunksOf_zero_cons, List.mem_singleton] at h
    subst h
    simp
  | fuel + 1, k, hk, x :: xs, ws, h => by
    rw [chunksOf_succ_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [List.length_take, List.length_cons]
      exact ⟨lt_min hk (Nat.succ_pos _), Nat.min_le_right _ _⟩
    · obtain ⟨hp, hl⟩ := chunksOf_mem_bounds fuel k hk ((x :: xs).drop k) ws h
      exact ⟨hp, hl.trans (List.length_drop.le.trans (Nat.sub_le _ _))⟩

private lemma evalSlicesWithRT_eq {L R base sz c : ℕ}
    (hL : L ≤ 7) (hR : R ≤ 7) (hsz_le : sz ≤ 256)
    (hc : R ≤ 5 → c = 0) (hsz_eq : sz = if R ≤ 5 then 3 ^ R else 243)
    (xss : List (List (List (Fin 3) × ℕ)))
    (hws : ∀ ws ∈ xss, 0 < ws.length ∧ ws.length ≤ 1024 ∧ ∀ p ∈ ws, p.1.length = L) :
    let rt := buildRightChunkTrie R c
    let res := evalSlicesWithRT L base sz (2 ^ sz - 1) rt xss
    res.1 = evalWeightedWords (chunkWordCount L R sz c base) xss.flatten ∧
    res.2.1 = evalWeightedWords (chunkWordCount L R sz c (base - 1)) xss.flatten ∧
    res.2.2.1 = evalWeightedWords (chunkWordCount L R sz c (base - 2)) xss.flatten ∧
    res.2.2.2 = evalWeightedWords (chunkWordCount L R sz c (base - 3)) xss.flatten := by
  induction xss with
  | nil =>
    simp [evalWeightedWords_eq]
  | cons ws rest ih =>
    dsimp only
    rw [evalSlicesWithRT_cons, List.flatten_cons]
    have hw := hws ws (by simp)
    have hs := evalSliceWithRT_eq (base := base) hL hR hsz_le hc hsz_eq ws hw.1 hw.2.1 hw.2.2
    have ihr := ih fun w' hw' ↦ hws w' (by simp [hw'])
    dsimp only at hs ihr
    rw [evalWeightedWords_append, evalWeightedWords_append,
      evalWeightedWords_append, evalWeightedWords_append]
    exact ⟨congrArg₂ (· + ·) hs.1 ihr.1, congrArg₂ (· + ·) hs.2.1 ihr.2.1,
      congrArg₂ (· + ·) hs.2.2.1 ihr.2.2.1, congrArg₂ (· + ·) hs.2.2.2 ihr.2.2.2⟩

private lemma canonWords_length_le_1024 {L : ℕ} (hL : L ≤ 7) :
    (canonWords L).length ≤ 1024 := by
  interval_cases L <;> decide +kernel

private lemma evalWeightedWords_sum {α : Type*} (S : Finset α)
    (f : α → List (Fin 3) → ℕ) (ps : List (List (Fin 3) × ℕ)) :
    (∑ c ∈ S, evalWeightedWords (f c) ps) =
      evalWeightedWords (fun uList ↦ ∑ c ∈ S, f c uList) ps := by
  induction ps with
  | nil => simp [evalWeightedWords_eq]
  | cons p rest ih =>
    simp only [evalWeightedWords_eq, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih, Finset.mul_sum]

private lemma sum_range_mul_eq (m sz : ℕ) (f : ℕ → ℕ) :
    (∑ c ∈ Finset.range m, ∑ j ∈ Finset.range sz, f (c * sz + j)) =
      ∑ idx ∈ Finset.range (m * sz), f idx := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, Finset.sum_range_add, ih]

private lemma card_filter_hasRTwins_congr {a b r t : ℕ} (hab : a = b) :
    (Finset.univ.filter fun w : Fin a → Fin 3 ↦ HasRTwins r t w).card =
      (Finset.univ.filter fun w : Fin b → Fin 3 ↦ HasRTwins r t w).card := by
  subst hab
  rfl

/-- Exact correctness of `evalAllChunks s base chunkSz` for `s ≤ 14` and `0 < chunkSz`:
the 4 returned counts match the number of words `w : Fin s → Fin 3` satisfying
`HasRTwins 2 (base - k) w` for `k = 0, 1, 2, 3`. -/
theorem evalAllChunks_eq (s base chunkSz : ℕ) (hs14 : s ≤ 14) (hchunk : 0 < chunkSz) :
    let h := evalAllChunks s base chunkSz
    h.1 = (Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 base w).card ∧
    h.2.1 = (Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 (base - 1) w).card ∧
    h.2.2.1 = (Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 (base - 2) w).card ∧
    h.2.2.2 = (Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 (base - 3) w).card := by
  classical
  set L := s / 2
  set R := s - L
  set sz := if R ≤ 5 then 3 ^ R else 243
  set numChunks := if R ≤ 5 then 1 else 3 ^ (R - 5)
  have hL7 : L ≤ 7 := by omega
  have hR7 : R ≤ 7 := by omega
  have hLR : L + R = s := by omega
  have hsz_le : sz ≤ 256 := by
    dsimp only [sz]
    split_ifs with hR5
    · exact (Nat.pow_le_pow_right (by decide) hR5).trans (by decide)
    · decide
  have hnum_mul : numChunks * sz = 3 ^ R := by
    dsimp only [numChunks, sz]
    split_ifs with hR5
    · rw [one_mul]
    · rw [show (243 : ℕ) = 3 ^ 5 by decide, ← pow_add]
      congr 1; omega
  have hchunk_ws : ∀ ws ∈ chunksOf 20 chunkSz (canonWords L),
      0 < ws.length ∧ ws.length ≤ 1024 ∧ ∀ p ∈ ws, p.1.length = L := by
    intro ws hws
    obtain ⟨hp, hl⟩ := chunksOf_mem_bounds 20 chunkSz hchunk (canonWords L) ws hws
    refine ⟨hp, hl.trans (canonWords_length_le_1024 hL7), fun p hp' ↦ ?_⟩
    have hmem : p ∈ (chunksOf 20 chunkSz (canonWords L)).flatten :=
      List.mem_flatten.mpr ⟨ws, hws, hp'⟩
    rw [chunksOf_flatten] at hmem
    exact canonWords_length hmem
  have hright_c : ∀ c < numChunks,
      let res := evalRightChunk s base chunkSz c
      res.1 = evalWeightedWords (chunkWordCount L R sz c base) (canonWords L) ∧
      res.2.1 = evalWeightedWords (chunkWordCount L R sz c (base - 1)) (canonWords L) ∧
      res.2.2.1 = evalWeightedWords (chunkWordCount L R sz c (base - 2)) (canonWords L) ∧
      res.2.2.2 = evalWeightedWords (chunkWordCount L R sz c (base - 3)) (canonWords L) := by
    intro c hc
    have hc0 : R ≤ 5 → c = 0 := fun hR5 ↦ by
      have hnc : numChunks = 1 := by simp [numChunks, hR5]
      omega
    rw [evalRightChunk_def]
    have hes := evalSlicesWithRT_eq (base := base) hL7 hR7 hsz_le hc0 rfl
      (chunksOf 20 chunkSz (canonWords L)) hchunk_ws
    rwa [chunksOf_flatten] at hes
  have hsum_chunks : ∀ m ≤ numChunks,
      let res := sumRightChunks s base chunkSz m
      let chunkCount (t : ℕ) (uList : List (Fin 3)) : ℕ :=
        ∑ c ∈ Finset.range m, chunkWordCount L R sz c t uList
      res.1 = evalWeightedWords (chunkCount base) (canonWords L) ∧
      res.2.1 = evalWeightedWords (chunkCount (base - 1)) (canonWords L) ∧
      res.2.2.1 = evalWeightedWords (chunkCount (base - 2)) (canonWords L) ∧
      res.2.2.2 = evalWeightedWords (chunkCount (base - 3)) (canonWords L) := by
    intro m hm
    induction m with
    | zero => simp [evalWeightedWords_eq]
    | succ m ih =>
      have ih' := ih (Nat.le_of_succ_le hm)
      have hc := hright_c m hm
      rw [sumRightChunks_succ, add4_apply]
      have hadd : ∀ (t : ℕ),
          evalWeightedWords (fun uList ↦ ∑ c ∈ Finset.range m, chunkWordCount L R sz c t uList)
            (canonWords L) +
          evalWeightedWords (chunkWordCount L R sz m t) (canonWords L) =
          evalWeightedWords
            (fun uList ↦ ∑ c ∈ Finset.range (m + 1), chunkWordCount L R sz c t uList)
            (canonWords L) := by
        intro t
        rw [← evalWeightedWords_sum (Finset.range m)]
        have hsing :
            ∑ c ∈ Finset.range (m + 1),
              evalWeightedWords (chunkWordCount L R sz c t) (canonWords L) =
            (∑ c ∈ Finset.range m,
              evalWeightedWords (chunkWordCount L R sz c t) (canonWords L)) +
            evalWeightedWords (chunkWordCount L R sz m t) (canonWords L) :=
          Finset.sum_range_succ _ m
        rw [← hsing, evalWeightedWords_sum (Finset.range (m + 1))]
      exact ⟨congrArg₂ (· + ·) ih'.1 hc.1 |>.trans (hadd base),
        congrArg₂ (· + ·) ih'.2.1 hc.2.1 |>.trans (hadd (base - 1)),
        congrArg₂ (· + ·) ih'.2.2.1 hc.2.2.1 |>.trans (hadd (base - 2)),
        congrArg₂ (· + ·) ih'.2.2.2 hc.2.2.2 |>.trans (hadd (base - 3))⟩
  have htot := hsum_chunks numChunks le_rfl
  have hbij : ∀ (uList : List (Fin 3)) (t : ℕ),
      (∑ c ∈ Finset.range numChunks, chunkWordCount L R sz c t uList) =
      (Finset.univ.filter fun v : Fin R → Fin 3 ↦
        HasRTwins 2 t (Fin.append (fun i : Fin L ↦ uList.getD i.val 0) v)).card := by
    intro uList t
    simp_rw [chunkWordCount]
    rw [sum_range_mul_eq numChunks sz (fun idx ↦ if HasRTwins 2 t
      (Fin.append (fun i : Fin L ↦ uList.getD i.val 0) (rightWord R idx)) then 1 else 0),
      hnum_mul, ← Fin.sum_univ_eq_sum_range]
    have hcomp :
        (∑ idx : Fin (3 ^ R), if HasRTwins 2 t (Fin.append (fun i : Fin L ↦ uList.getD i.val 0)
            (rightWord R idx.val)) then 1 else 0) =
          ∑ v : Fin R → Fin 3, if HasRTwins 2 t (Fin.append (fun i : Fin L ↦ uList.getD i.val 0)
            v) then 1 else 0 :=
      Fintype.sum_equiv (rightWordEquiv R) _ _ fun _ ↦ rfl
    rw [hcomp, ← Finset.card_filter]
  have heval_eq : ∀ t : ℕ,
      evalWeightedWords (fun uList ↦ ∑ c ∈ Finset.range numChunks, chunkWordCount L R sz c t uList)
        (canonWords L) =
      (Finset.univ.filter fun w : Fin s → Fin 3 ↦ HasRTwins 2 t w).card := fun t ↦ by
    simp_rw [hbij]
    rw [← card_filter_hasRTwins_append_canonWords L R t]
    exact card_filter_hasRTwins_congr hLR
  rw [evalAllChunks_def]
  exact ⟨htot.1.trans (heval_eq base), htot.2.1.trans (heval_eq (base - 1)),
    htot.2.2.1.trans (heval_eq (base - 2)), htot.2.2.2.trans (heval_eq (base - 3))⟩

end Papers.arxiv_2112_14197
