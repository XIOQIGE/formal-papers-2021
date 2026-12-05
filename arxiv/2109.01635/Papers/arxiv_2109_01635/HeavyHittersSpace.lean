module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.HeavyHitters
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Fintype.Grid
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space Bounds for Sliding-Window Approximate Heavy Hitters (`thm:hh`, `arXiv:2109.01635`)

Companion module to `Papers.arxiv_2109_01635.HeavyHitters` proving the deterministic reachable
state-space bounds (`slidingWindowHHAlgMasked_state_bounds`, `hhStateFinset`) and the
`O((1 / (ν³ η²)) log³ n)`-bit `Cslib.Streaming.Randomized.SpaceLE` bound for **Theorem `thm:hh`**
(`main.tex:315, 725-731`) in both masked and unmasked forms.
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Streaming Cslib.Probability Finset
open scoped BigOperators

/-- Deterministic state bounds for `slidingWindowHHAlgMasked` on ALL seeds (used for `SpaceLE`). -/
theorem slidingWindowHHAlgMasked_state_bounds {n W : ℕ} {η ν : ℝ} {r K_ams K_T K_H : ℕ}
    (mask : Fin n → Bool) (ω : HHSeed n ν η r) (s : List (Fin n)) :
    let q := (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s
    q.amsState = (slidingWindowAMSAlgMasked n r K_ams mask ω.1).state s ∧
      q.checkpoints.length ≤ K_T ∧
      (∀ b ∈ q.checkpoints, b.1 < s.length ∧
        b.2 = (countSketchHHAlg n (ν * η / 32) r ω.2).state ((s.drop b.1).filter mask)) ∧
      q.counters.length ≤ K_H ∧
      (∀ e ∈ q.counters, e.2.1 < s.length ∧
        e.2.2 = (slidingWindowCounterAlg n e.1 ν).state (s.drop e.2.1)) := by
  classical
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, Nat.zero_le _, by simp [Algorithm.state, slidingWindowHHAlgMasked_init],
      Nat.zero_le _, by simp [Algorithm.state, slidingWindowHHAlgMasked_init]⟩
  | append_singleton s u ih =>
    have hst : (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state (s ++ [u]) =
        (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).update
          ((slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s) u := by
      rw [Algorithm.state_append]; rfl
    rw [hst]
    set q := (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s
    obtain ⟨hams, _, hcps, _, hcnts⟩ := ih
    have htime : q.amsState.1 = s.length := by
      rw [hams]
      exact (slidingWindowAMSAlgMasked_state_bounds (K_max := K_ams) mask ω.1 s).1
    have hams' : (slidingWindowAMSAlgMasked n r K_ams mask ω.1).update q.amsState u =
        (slidingWindowAMSAlgMasked n r K_ams mask ω.1).state (s ++ [u]) := by
      rw [hams, Algorithm.state_append]; rfl
    obtain ⟨hupd_ams, hupd_cp_len, hupd_cp_mem, hupd_cnt_len, hupd_cnt_mem⟩ :=
      slidingWindowHHAlgMasked_update_step (W := W) (K_T := K_T) (K_H := K_H) mask ω q u
    refine ⟨hupd_ams.trans hams', hupd_cp_len, fun b hb ↦ ?_, hupd_cnt_len, fun e he ↦ ?_⟩
    · have hbm := hupd_cp_mem b hb
      by_cases hmu : mask u = true
      · simp only [hmu, ↓reduceIte] at hbm
        rcases hbm with ⟨b₀, hb₀, rfl⟩ | rfl
        · obtain ⟨hlt, hcs⟩ := hcps b₀ hb₀
          refine ⟨by simp; omega, ?_⟩
          rw [hcs, List.drop_append_of_le_length hlt.le, List.filter_append]
          simp only [List.filter_cons, hmu, ↓reduceIte, List.filter_nil, Algorithm.state_append]
          rfl
        · refine ⟨by simp [htime], ?_⟩
          rw [htime, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
          simp only [List.filter_cons, hmu, ↓reduceIte, List.filter_nil]
          rfl
      · have hmu_f : mask u = false := Bool.eq_false_iff.mpr hmu
        simp only [hmu_f, Bool.false_eq_true, ↓reduceIte] at hbm
        obtain ⟨hlt, hcs⟩ := hcps b hbm
        refine ⟨by simp; omega, ?_⟩
        rw [hcs, List.drop_append_of_le_length hlt.le, List.filter_append]
        simp [hmu_f]
    · rcases hupd_cnt_mem e he with ⟨e₀, he₀, rfl⟩ | ⟨i, rfl⟩
      · obtain ⟨hlt0, hst0⟩ := hcnts e₀ he₀
        refine ⟨by simp; omega, ?_⟩
        rw [hst0, List.drop_append_of_le_length hlt0.le, Algorithm.state_append]
        rfl
      · refine ⟨by simp [htime], ?_⟩
        rw [htime, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
        rfl

/-- Cardinality upper bound for a single masked `HHState` over streams of length `≤ m`, usable
directly both for `spaceLE_slidingWindowHH` and for product-space bounds in Section 4. -/
@[expose]
noncomputable def hhStateCap (n m : ℕ) (η ν : ℝ) (r K_ams K_T K_H K_cnt : ℕ) : ℕ :=
  ((m + 1) * (K_ams + 1) * ((m + 1) * (2 * m + 1) ^ (2 * r * amsInnerK)) ^ K_ams) *
  ((K_T + 1) * ((m + 1) * (2 * m + 1) ^ (2 * r * (2 ^ csBucketBits (ν * η / 32) + 100))) ^ K_T) *
  ((K_H + 1) * (max (n * (m + 1) * ((m + 1) * (2 * K_cnt + 1) *
    ((m + 1) ^ 2) ^ (2 * K_cnt))) 1) ^ K_H)

theorem hhStateCap_eq (n m : ℕ) (η ν : ℝ) (r K_ams K_T K_H K_cnt : ℕ) :
    hhStateCap n m η ν r K_ams K_T K_H K_cnt =
      ((m + 1) * (K_ams + 1) * ((m + 1) * (2 * m + 1) ^ (2 * r * amsInnerK)) ^ K_ams) *
      ((K_T + 1) *
        ((m + 1) * (2 * m + 1) ^ (2 * r * (2 ^ csBucketBits (ν * η / 32) + 100))) ^ K_T) *
      ((K_H + 1) * (max (n * (m + 1) * ((m + 1) * (2 * K_cnt + 1) *
        ((m + 1) ^ 2) ^ (2 * K_cnt))) 1) ^ K_H) := rfl

/-- Explicit finite set containing every reachable state of `slidingWindowHHAlgMasked` on streams
of length `≤ m`, with cardinality at most `hhStateCap n m η ν r K_ams K_T K_H K_cnt`. -/
theorem exists_finset_reachable_hhMasked {n W m : ℕ} {η ν : ℝ} {r K_ams K_T K_H K_cnt : ℕ}
    (hν : 0 < ν) (hKcnt : (m : ℝ) < (1 + ν / 4) ^ K_cnt)
    (mask : Fin n → Bool) (ω : HHSeed n ν η r) :
    ∃ T : Finset (HHState n ν η r),
      (∀ s : List (Fin n), s.length ≤ m →
        (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s ∈ T) ∧
      T.card ≤ hhStateCap n m η ν r K_ams K_T K_H K_cnt := by
  classical
  set M := csBucketBits (ν * η / 32)
  let Cset : Finset (AMSWindowCounters r) :=
    Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ Finset.Icc (-(m : ℤ)) m
  let BsetAMS : Finset (ℕ × AMSWindowCounters r) := Finset.range (m + 1) ×ˢ Cset
  let T_ams : Finset (AMSWindowState r) := Finset.range (m + 1) ×ˢ boundedLists BsetAMS K_ams
  let CS1 : Finset (CountSketchState (TrinomialBucketSeed n M) (TrinomialSignSeed n 2) r (2 ^ M)) :=
    {ω.2.1} ×ˢ Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ Finset.Icc (-(m : ℤ)) m
  let CS2 : Finset (AMSState (TrinomialSignSeed n 4) r 100) :=
    {ω.2.2} ×ˢ Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ Finset.Icc (-(m : ℤ)) m
  let BsetCP : Finset (ℕ × CountSketchHHState n M r) := Finset.range (m + 1) ×ˢ (CS1 ×ˢ CS2)
  let T_cp : Finset (List (ℕ × CountSketchHHState n M r)) := boundedLists BsetCP K_T
  let Scnt : Finset (ℕ × ℕ) := Finset.range (m + 1) ×ˢ Finset.range (m + 1)
  let T_cnt1 : Finset CounterState := Finset.range (m + 1) ×ˢ boundedLists Scnt (2 * K_cnt)
  let BsetCnt : Finset (Fin n × ℕ × CounterState) :=
    Finset.univ ×ˢ (Finset.range (m + 1) ×ˢ T_cnt1)
  let T_cnt : Finset (List (Fin n × ℕ × CounterState)) := boundedLists BsetCnt K_H
  let T : Finset (HHState n ν η r) :=
    (T_ams ×ˢ (T_cp ×ˢ T_cnt)).image fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
  refine ⟨T, ?_, ?_⟩
  · intro s hs
    obtain ⟨hams, hcp_len, hcp_ent, hcnt_len, hcnt_ent⟩ :=
      slidingWindowHHAlgMasked_state_bounds (W := W) (K_ams := K_ams) (K_T := K_T) (K_H := K_H)
        mask ω s
    set q := (slidingWindowHHAlgMasked n W η ν r K_ams K_T K_H mask ω).state s
    rw [Finset.mem_image]
    refine ⟨(q.amsState, q.checkpoints, q.counters), ?_, rfl⟩
    simp only [Finset.mem_product]
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨htime, hlen, hent⟩ :=
        slidingWindowAMSAlgMasked_state_bounds (K_max := K_ams) mask ω.1 s
      rw [hams]
      simp only [T_ams, Finset.mem_product, Finset.mem_range]
      refine ⟨by omega, mem_boundedLists hlen fun c hc ↦ ?_⟩
      obtain ⟨hlt, hbdd⟩ := hent c hc
      simp only [BsetAMS, Cset, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset,
        Finset.mem_Icc]
      refine ⟨by omega, fun i l ↦ ?_⟩
      have h1 := abs_le.mp (hbdd i l)
      omega
    · refine mem_boundedLists hcp_len fun b hb ↦ ?_
      obtain ⟨hlt, hcs_st⟩ := hcp_ent b hb
      obtain ⟨h1, h2, hb_cs, hb_ams⟩ :=
        state_countSketchHHAlg_bounds n (ν * η / 32) r ω.2 ((s.drop b.1).filter mask)
      have hdrop_le : ((s.drop b.1).filter mask).length ≤ m := by
        have h1' := List.length_filter_le mask (s.drop b.1)
        simp only [List.length_drop] at h1'
        omega
      simp only [BsetCP, CS1, CS2, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
        Fintype.mem_piFinset, Finset.mem_Icc]
      rw [hcs_st]
      refine ⟨by omega, ⟨h1, fun i j ↦ ?_⟩, ⟨h2, fun i l ↦ ?_⟩⟩
      · have h := Finset.mem_Icc.mp (hb_cs i j); omega
      · have h := Finset.mem_Icc.mp (hb_ams i l); omega
    · refine mem_boundedLists hcnt_len fun e he ↦ ?_
      obtain ⟨hlt, hst⟩ := hcnt_ent e he
      have hs_drop_le : (s.drop e.2.1).length ≤ m := by simp only [List.length_drop]; omega
      have hlen_c := slidingWindowCounter_buckets_le e.1 hν hKcnt hs_drop_le
      obtain ⟨htime_c, hcb_all⟩ := slidingWindowCounterAlg_state_bounds e.1 hν (s.drop e.2.1)
      simp only [BsetCnt, T_cnt1, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      refine ⟨by omega, ?_, ?_⟩
      · rw [hst, htime_c]; omega
      · rw [hst]
        refine mem_boundedLists hlen_c fun c hc ↦ ?_
        obtain ⟨hc1, hc2⟩ := hcb_all c hc
        simp only [Scnt, Finset.mem_product, Finset.mem_range]
        exact ⟨by omega, by omega⟩
  · have hT_ams : T_ams.card ≤
        (m + 1) * (K_ams + 1) * ((m + 1) * (2 * m + 1) ^ (2 * r * amsInnerK)) ^ K_ams := by
      have hC : Cset.card = (2 * m + 1) ^ (2 * r * amsInnerK) := by
        dsimp only [Cset]
        rw [Fintype.card_piFinset_Icc, Fintype.card_fin, Fintype.card_fin]
      have hB : BsetAMS.card = (m + 1) * (2 * m + 1) ^ (2 * r * amsInnerK) := by
        simp [BsetAMS, Finset.card_product, Finset.card_range, hC]
      have hB_pos : 1 ≤ BsetAMS.card := by
        rw [hB]; exact Nat.mul_pos (Nat.succ_pos m) (pow_pos (by omega) _)
      have hbl := card_boundedLists_le BsetAMS K_ams
      rw [max_eq_left hB_pos, hB] at hbl
      calc T_ams.card = (m + 1) * (boundedLists BsetAMS K_ams).card := by
            simp [T_ams, Finset.card_product, Finset.card_range]
        _ ≤ (m + 1) * ((K_ams + 1) * ((m + 1) * (2 * m + 1) ^ (2 * r * amsInnerK)) ^ K_ams) :=
            Nat.mul_le_mul_left (m + 1) hbl
        _ = _ := by ring
    have hT_cp : T_cp.card ≤
        (K_T + 1) * ((m + 1) * (2 * m + 1) ^ (2 * r * (2 ^ M + 100))) ^ K_T := by
      have hCS1 : CS1.card = (2 * m + 1) ^ (2 * r * 2 ^ M) := by
        dsimp only [CS1]
        rw [Finset.card_product, Finset.card_singleton, one_mul, Fintype.card_piFinset_Icc,
          Fintype.card_fin, Fintype.card_fin]
      have hCS2 : CS2.card = (2 * m + 1) ^ (2 * r * 100) := by
        dsimp only [CS2]
        rw [Finset.card_product, Finset.card_singleton, one_mul, Fintype.card_piFinset_Icc,
          Fintype.card_fin, Fintype.card_fin]
      have hB : BsetCP.card = (m + 1) * (2 * m + 1) ^ (2 * r * (2 ^ M + 100)) := by
        rw [show BsetCP = Finset.range (m + 1) ×ˢ (CS1 ×ˢ CS2) from rfl, Finset.card_product,
          Finset.card_product, Finset.card_range, hCS1, hCS2, ← pow_add, ← mul_add]
      have hB_pos : 1 ≤ BsetCP.card := by
        rw [hB]; exact Nat.mul_pos (Nat.succ_pos m) (pow_pos (by omega) _)
      have hbl := card_boundedLists_le BsetCP K_T
      rwa [max_eq_left hB_pos, hB] at hbl
    have hT_cnt : T_cnt.card ≤
        (K_H + 1) * (max (n * (m + 1) * ((m + 1) * (2 * K_cnt + 1) *
          ((m + 1) ^ 2) ^ (2 * K_cnt))) 1) ^ K_H := by
      have hScnt : Scnt.card = (m + 1) ^ 2 := by
        simp [Scnt, Finset.card_product, Finset.card_range, sq]
      have hScnt_pos : 1 ≤ Scnt.card := by rw [hScnt]; nlinarith
      have hbl_c := card_boundedLists_le Scnt (2 * K_cnt)
      rw [max_eq_left hScnt_pos, hScnt] at hbl_c
      have hcnt1 : T_cnt1.card ≤ (m + 1) * (2 * K_cnt + 1) * ((m + 1) ^ 2) ^ (2 * K_cnt) := by
        calc T_cnt1.card = (m + 1) * (boundedLists Scnt (2 * K_cnt)).card := by
              simp [T_cnt1, Finset.card_product, Finset.card_range]
          _ ≤ (m + 1) * ((2 * K_cnt + 1) * ((m + 1) ^ 2) ^ (2 * K_cnt)) :=
              Nat.mul_le_mul_left (m + 1) hbl_c
          _ = _ := by ring
      have hBcnt : BsetCnt.card ≤
          n * (m + 1) * ((m + 1) * (2 * K_cnt + 1) * ((m + 1) ^ 2) ^ (2 * K_cnt)) := by
        calc BsetCnt.card = n * ((m + 1) * T_cnt1.card) := by
              simp [BsetCnt, Finset.card_product, Finset.card_univ, Fintype.card_fin,
                Finset.card_range]
          _ = n * (m + 1) * T_cnt1.card := by ring
          _ ≤ n * (m + 1) * ((m + 1) * (2 * K_cnt + 1) * ((m + 1) ^ 2) ^ (2 * K_cnt)) :=
              Nat.mul_le_mul_left _ hcnt1
      have hbl := card_boundedLists_le BsetCnt K_H
      exact hbl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le_max_right 1 hBcnt) K_H))
    calc T.card ≤ (T_ams ×ˢ (T_cp ×ˢ T_cnt)).card := Finset.card_image_le
      _ = T_ams.card * (T_cp.card * T_cnt.card) := by simp [Finset.card_product]
      _ = T_ams.card * T_cp.card * T_cnt.card := by ring
      _ ≤ hhStateCap n m η ν r K_ams K_T K_H K_cnt :=
          Nat.mul_le_mul (Nat.mul_le_mul hT_ams hT_cp) hT_cnt

/-- **Theorem `thm:hh` (Space bound, `main.tex:315, 725-731`)**:
`slidingWindowHH n W η ν r K_ams K_T K_H` uses at most `b` bits of memory on streams of length at
most `m` whenever `hhStateCap n m η ν r K_ams K_T K_H K_cnt ≤ 2 ^ b`. -/
theorem spaceLE_slidingWindowHH {n W m : ℕ} {η ν : ℝ} {r K_ams K_T K_H K_cnt b : ℕ}
    (hν : 0 < ν) (hKcnt : (m : ℝ) < (1 + ν / 4) ^ K_cnt)
    (hb : hhStateCap n m η ν r K_ams K_T K_H K_cnt ≤ 2 ^ b) :
    (slidingWindowHH n W η ν r K_ams K_T K_H).SpaceLE m b := by
  intro A hA
  rw [slidingWindowHH_eq, PMF.support_map] at hA
  obtain ⟨ω, -, rfl⟩ := hA
  obtain ⟨T, hT_mem, hT_card⟩ :=
    exists_finset_reachable_hhMasked (W := W) (K_ams := K_ams) (K_T := K_T) (K_H := K_H)
      hν hKcnt (fun _ ↦ true) ω
  exact Algorithm.spaceLE_of_subset_finset (T := T)
    (by rintro _ ⟨s, hs, rfl⟩; exact hT_mem s hs) (hT_card.trans hb)

/-! ### Theorem `thm:hh` correctness (masked and unmasked) -/

/-- Union bound on the fraction of bad seeds for masked Algorithm 2 on `(mask, s)`. -/
theorem dens_badHHSeedMasked_le {n : ℕ} {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) (r : ℕ)
    (mask : Fin n → Bool) (s : List (Fin n))
    [DecidablePred fun ω : HHSeed n ν η r ↦ ¬IsGoodHHSeedMasked mask s ω] :
    (dens (Finset.univ.filter fun ω : HHSeed n ν η r ↦
        ¬IsGoodHHSeedMasked mask s ω) : ℝ) ≤
      (s.length : ℝ) ^ 2 * (n + 2 : ℝ) * (8 / 9 : ℝ) ^ r := by
  classical
  set Ω₁ := AMSWindowSeed n r
  set Ω₂ := CountSketchHHSeed n (csBucketBits (ν * η / 32)) r
  let badAMS : Finset Ω₁ := Finset.univ.filter fun ω₁ ↦ ¬IsGoodAMSSeedMasked mask s ω₁
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.range s.length ×ˢ Finset.Icc 1 s.length).filter fun p ↦
      p.1 < p.2 ∧ (listSeg s p.1 p.2).filter mask ≠ []
  let badCS (p : ℕ × ℕ) : Finset Ω₂ := Finset.univ.filter fun ω₂ ↦
    ¬IsCountSketchHeavyHitters (ν * η / 32) ((listSeg s p.1 p.2).filter mask)
      ((countSketchHHAlg n (ν * η / 32) r ω₂).run ((listSeg s p.1 p.2).filter mask))
  have hsub : (Finset.univ.filter fun ω : Ω₁ × Ω₂ ↦ ¬IsGoodHHSeedMasked mask s ω) ⊆
      (badAMS ×ˢ (Finset.univ : Finset Ω₂)) ∪
        (pairs.biUnion fun p ↦ (Finset.univ : Finset Ω₁) ×ˢ badCS p) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGoodHHSeedMasked_iff, not_and_or,
      not_forall] at hω
    rw [Finset.mem_union]
    rcases hω with hams | ⟨a, b, hab, hb, hne, hcs⟩
    · left; simp [badAMS, hams]
    · right
      rw [Finset.mem_biUnion]
      refine ⟨(a, b), ?_, ?_⟩
      · simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega, hb⟩, hab, hne⟩
      · simp [badCS, hcs]
  have hprod1 : (dens (badAMS ×ˢ (Finset.univ : Finset Ω₂)) : ℝ) = (dens badAMS : ℝ) := by
    simp only [Finset.nnratCast_dens, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      Nat.cast_mul]
    have h2 : (Fintype.card Ω₂ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp [h2]
  have hprod2 : ∀ p ∈ pairs,
      (dens ((Finset.univ : Finset Ω₁) ×ˢ badCS p) : ℝ) = (dens (badCS p) : ℝ) := by
    intro p _
    simp only [Finset.nnratCast_dens, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      Nat.cast_mul]
    have h1 : (Fintype.card Ω₁ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp [h1]
  have hdens_cs : ∀ p ∈ pairs, (dens (badCS p) : ℝ) ≤ (n + 1 : ℝ) * (8 / 9 : ℝ) ^ r := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    exact dens_countSketchHH_error_le (by positivity) r hp.2.2
  have hpairs_card : pairs.card ≤ s.length ^ 2 := by
    calc pairs.card
        ≤ (Finset.range s.length ×ˢ Finset.Icc 1 s.length).card := Finset.card_filter_le _ _
      _ = s.length * s.length := by simp [Finset.card_product]
      _ = s.length ^ 2 := (sq s.length).symm
  have hstep1 :
      (dens (Finset.univ.filter fun ω : Ω₁ × Ω₂ ↦ ¬IsGoodHHSeedMasked mask s ω) : ℝ) ≤
        (dens ((badAMS ×ˢ (Finset.univ : Finset Ω₂)) ∪
          (pairs.biUnion fun p ↦ (Finset.univ : Finset Ω₁) ×ˢ badCS p)) : ℝ) :=
    NNRat.cast_le.mpr (Finset.dens_mono hsub)
  have hstep2 : (dens ((badAMS ×ˢ (Finset.univ : Finset Ω₂)) ∪
        (pairs.biUnion fun p ↦ (Finset.univ : Finset Ω₁) ×ˢ badCS p)) : ℝ) ≤
      (dens (badAMS ×ˢ (Finset.univ : Finset Ω₂)) : ℝ) +
        ∑ p ∈ pairs, (dens ((Finset.univ : Finset Ω₁) ×ˢ badCS p) : ℝ) := by
    simp only [Finset.nnratCast_dens]
    rw [← Finset.sum_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hcard_le :
        ((badAMS ×ˢ (Finset.univ : Finset Ω₂)) ∪
          (pairs.biUnion fun p ↦ (Finset.univ : Finset Ω₁) ×ˢ badCS p)).card ≤
        (badAMS ×ˢ (Finset.univ : Finset Ω₂)).card +
          ∑ p ∈ pairs, ((Finset.univ : Finset Ω₁) ×ˢ badCS p).card :=
      (Finset.card_union_le (badAMS ×ˢ (Finset.univ : Finset Ω₂))
        (pairs.biUnion fun p ↦ (Finset.univ : Finset Ω₁) ×ˢ badCS p)).trans
        (Nat.add_le_add_left (Finset.card_biUnion_le (s := pairs)
          (t := fun p ↦ (Finset.univ : Finset Ω₁) ×ˢ badCS p))
          (badAMS ×ˢ (Finset.univ : Finset Ω₂)).card)
    exact_mod_cast hcard_le
  calc (dens (Finset.univ.filter fun ω : Ω₁ × Ω₂ ↦ ¬IsGoodHHSeedMasked mask s ω) : ℝ)
      ≤ (dens badAMS : ℝ) + ∑ p ∈ pairs, (dens (badCS p) : ℝ) := by
        have hsum_eq : ∑ p ∈ pairs, (dens ((Finset.univ : Finset Ω₁) ×ˢ badCS p) : ℝ) =
            ∑ p ∈ pairs, (dens (badCS p) : ℝ) := Finset.sum_congr rfl hprod2
        rw [hprod1, hsum_eq] at hstep2
        exact hstep1.trans hstep2
    _ ≤ (s.length : ℝ) ^ 2 * (8 / 9 : ℝ) ^ r +
          ∑ _p ∈ pairs, (n + 1 : ℝ) * (8 / 9 : ℝ) ^ r := by
        gcongr
        · exact dens_badAMSSeedMasked_le mask s
        · exact hdens_cs _ ‹_›
    _ = (s.length : ℝ) ^ 2 * (8 / 9 : ℝ) ^ r +
          (pairs.card : ℝ) * ((n + 1 : ℝ) * (8 / 9 : ℝ) ^ r) := by
        simp [Finset.sum_const]
    _ ≤ (s.length : ℝ) ^ 2 * (8 / 9 : ℝ) ^ r +
          (s.length : ℝ) ^ 2 * ((n + 1 : ℝ) * (8 / 9 : ℝ) ^ r) := by
        gcongr
        exact_mod_cast hpairs_card
    _ = (s.length : ℝ) ^ 2 * (n + 2 : ℝ) * (8 / 9 : ℝ) ^ r := by ring

/-- Union bound on the fraction of bad seeds for Algorithm 2 on a stream `s`. -/
theorem dens_badHHSeed_le {n : ℕ} {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) (r : ℕ)
    (s : List (Fin n))
    [DecidablePred fun ω : HHSeed n ν η r ↦ ¬IsGoodHHSeed s ω] :
    (dens (Finset.univ.filter fun ω : HHSeed n ν η r ↦ ¬IsGoodHHSeed s ω) : ℝ) ≤
      (s.length : ℝ) ^ 2 * (n + 2 : ℝ) * (8 / 9 : ℝ) ^ r := by
  classical
  have h := dens_badHHSeedMasked_le hν hη r (fun _ ↦ true) s
  refine (le_of_eq (by congr 2; ext ω; simp [isGoodHHSeedMasked_true_iff])).trans h

/-- **Theorem `thm:hh` (Correctness, `main.tex:310-316`)**:
For any `η ∈ (0, 1)` and `ν ∈ (0, 1 / 4)`, on every stream of length at most `m` with nonempty
active window, `slidingWindowHH n W η ν r K_ams K_T K_H` solves `IsApproxHeavyHitters ν η (1 / 4)`
(with exact `f̂_i ≤ f_i ≤ (1 + ν) * f̂_i` and `η / 8` exclusion threshold) with failure probability
at most `δ`. -/
theorem solves_slidingWindowHH {n W m : ℕ} {η ν δ : ℝ} {r K_a K_ams K_t K_T K_H : ℕ}
    (hη : 0 < η) (hν : 0 < ν) (hν_lt : ν < 1 / 4)
    (hKa : (m : ℝ) ^ 2 < amsDecayGamma ^ K_a) (hKams : 2 * K_a ≤ K_ams)
    (hKt : (m : ℝ) < hhDecayGamma ^ K_t) (hKT : 2 * K_t ≤ K_T)
    (hKH : (K_T : ℝ) * (4096 / (ν * η) ^ 2) ≤ (K_H : ℝ))
    (hδ : (m : ℝ) ^ 2 * (n + 2 : ℝ) * (8 / 9 : ℝ) ^ r ≤ δ) :
    (slidingWindowHH n W η ν r K_ams K_T K_H).Solves δ
      (fun s out ↦ 0 < ‖windowFreqVec W s‖ →
        IsApproxHeavyHitters ν η (1 / 4) (windowFreqVec W s) out.1 out.2 ∧
        (∀ i ∈ out.1, out.2 i ≤ ((activeWindow W s).count i : ℝ) ∧
          ((activeWindow W s).count i : ℝ) ≤ (1 + ν) * out.2 i)) m := by
  classical
  intro s hs
  rw [slidingWindowHH_eq, Randomized.errorProb_map_uniformOfFintype]
  have hsub :
      (Finset.univ.filter fun ω : HHSeed n ν η r ↦
          ¬(0 < ‖windowFreqVec W s‖ →
            IsApproxHeavyHitters ν η (1 / 4) (windowFreqVec W s)
              ((slidingWindowHHAlg n W η ν r K_ams K_T K_H ω).run s).1
              ((slidingWindowHHAlg n W η ν r K_ams K_T K_H ω).run s).2 ∧
            ∀ i ∈ ((slidingWindowHHAlg n W η ν r K_ams K_T K_H ω).run s).1,
              ((slidingWindowHHAlg n W η ν r K_ams K_T K_H ω).run s).2 i ≤
                ((activeWindow W s).count i : ℝ) ∧
              ((activeWindow W s).count i : ℝ) ≤
                (1 + ν) * ((slidingWindowHHAlg n W η ν r K_ams K_T K_H ω).run s).2 i)) ⊆
        Finset.univ.filter fun ω : HHSeed n ν η r ↦ ¬IsGoodHHSeed s ω := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    intro hgood
    apply hω
    intro hpos_f
    have hs_le : (s.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs
    have hKas : (s.length : ℝ) ^ 2 < amsDecayGamma ^ K_a := by
      have hsq : (s.length : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) s.length]
      exact hsq.trans_lt hKa
    have hKts : (s.length : ℝ) < hhDecayGamma ^ K_t := hs_le.trans_lt hKt
    have hhi := slidingWindowHH_high_reported_and_accurate (W := W) hη hν hν_lt hgood
      hKas hKams hKts hKT hKH hpos_f
    refine ⟨isApproxHeavyHitters_iff.mpr
      ⟨fun i hi ↦ hhi.1 i (by simpa [windowFreqVec_eq_freqVec, freqVec_apply] using hi),
      fun j hj ↦ slidingWindowHH_low_not_reported (W := W) hη hν hgood hKas hKams hKts hKT hKH
        (by
          have hj' : ((activeWindow W s).count j : ℝ) ≤
              (1 / 4 : ℝ) * η / 2 * ‖windowFreqVec W s‖ := by
            simpa [windowFreqVec_eq_freqVec, freqVec_apply] using hj
          linarith),
      fun i hi ↦ ?_⟩, hhi.2⟩
    obtain ⟨h1, h2⟩ := hhi.2 i hi
    have hfi_nn : 0 ≤ ((activeWindow W s).count i : ℝ) := Nat.cast_nonneg _
    have hconv : (windowFreqVec W s) i = ((activeWindow W s).count i : ℝ) := by
      rw [windowFreqVec_eq_freqVec, freqVec_apply]
    rw [hconv]
    constructor
    · nlinarith [show (1 - ν) * (1 + ν) ≤ 1 by nlinarith]
    · nlinarith
  have hlen2 : (s.length : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
    have h1 : (s.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs
    nlinarith [Nat.cast_nonneg (α := ℝ) s.length]
  calc (dens _ : ℝ)
      ≤ (dens (Finset.univ.filter fun ω : HHSeed n ν η r ↦ ¬IsGoodHHSeed s ω) : ℝ) :=
        NNRat.cast_le.mpr (Finset.dens_mono hsub)
    _ ≤ (s.length : ℝ) ^ 2 * (n + 2 : ℝ) * (8 / 9 : ℝ) ^ r := dens_badHHSeed_le hν hη r s
    _ ≤ (m : ℝ) ^ 2 * (n + 2 : ℝ) * (8 / 9 : ℝ) ^ r := by gcongr
    _ ≤ δ := hδ

end Papers.arxiv_2109_01635
