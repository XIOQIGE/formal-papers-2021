module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg, "Minimal Envy
   Matchings in the Hospitals/Residents Problem with Lower Quotas", arXiv:2110.15559,
   https://arxiv.org/abs/2110.15559. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15559.WordRAMAnnotatePass1

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Rank Annotation (`annotateProg`, Section 3.1)

Completes Pass 2 (`writeRankStep`, `readRankStep`, `annotateResStep`) and the top-level
`annotateProg` preprocessing routine (`O(m + n + E)` instructions), proving `annotateProg_spec`,
`annotateProg_realizes`, and `validHistory_annotateProg`.

## Main definitions

- `Papers.arxiv_2110_15559.annotateProg`: linear-time Word-RAM preprocessing computing
  `edgeResRank[0 .. E-1]`.
- `Papers.arxiv_2110_15559.Annotated`: postcondition invariant asserting input preservation and
  exact resident ranks in `edgeResRank[0 .. E-1]`.

## Main results

- `Papers.arxiv_2110_15559.annotateProg_spec`: correctness and `≤ 4m + 2n + 11E` memory cost.
- `Papers.arxiv_2110_15559.annotateProg_realizes`: exact-basis Word-RAM realization certificate.
- `Papers.arxiv_2110_15559.validHistory_annotateProg`: memory-safety history validity.
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Algorithms.Lean.StableMatching
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] StateTransitionSpec.clientState
  runClient_read runClient_write runClient_allocDirty runClient_ite
  StateTransitionSpec.clientState_map

/-- Write `rankBuf[h] := idx` for the `idx`-th hospital in resident `r`'s preference list. -/
@[expose] def writeRankStep : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((m, n), E), lo), idx) => do
    let h ← Memory.read (resAdjBase m n + lo + idx)
    Memory.write (rankBufBase m n E + h) idx
    pure (idx + 1)

/-- Traverse one node `cur < E` of resident `r`'s bucket, recording `edgeResRank[cur]`. -/
@[expose] def readRankStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((m, n), E), cur) => do
    let h ← Memory.read (edgeHospBase m n E + cur)
    let rk ← Memory.read (rankBufBase m n E + h)
    Memory.write (edgeResRankBase m n E + cur) rk
    Memory.read (nextEdgeBase m n E + cur)

/-- Annotate all hospital-CSR edges incident to resident `r` with their rank in `I.resPref r`. -/
@[expose] def annotateResStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((m, n), E), r) => do
    let lo ← Memory.read (resOffBase n + r)
    let hi ← Memory.read (resOffBase n + r + 1)
    let _ ← iterate writeRankStep (((m, n), E), lo) (hi - lo) 0
    let cur0 ← Memory.read (headBase m n E + r)
    let _ ← boundedWhile (fun (d : (ℕ × ℕ) × ℕ) cur ↦ cur < d.2) readRankStep ((m, n), E) E cur0
    pure (r + 1)

/-- Linear-time Word-RAM preprocessing: computes `edgeResRank[0 .. E-1]` for every hospital CSR
edge of `I`, given `d = ((m, n), E)`. -/
@[expose] def annotateProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let m := d.1.1
  let n := d.1.2
  let E := d.2
  hrlqFillRange ((headBase m n E, E), m)
  let _ ← iterate bucketHospStep ((m, n), E) n 0
  let _ ← iterate annotateResStep ((m, n), E) m 0
  pure ()


/-- Postcondition of `annotateProg`: input is preserved and `edgeResRank[e]` stores the exact
resident rank of every hospital-CSR edge `e`. -/
structure Annotated {m n : ℕ} (I : HRLQInstance m n) (s : Memory.State) : Prop where
  /-- Input region is intact. -/
  loaded : InputLoaded I s
  /-- Every hospital-CSR edge `e = hospOffVal I h + j` stores
  `I.resRank ((I.hospPref h)[j]) (some h)`. -/
  edge_resRank : ∀ (h : Fin n) (j : ℕ) (hj : j < (I.hospPref h).length),
    s.mem (edgeResRankBase m n I.edges.card + (hospOffVal I h.1 + j)) =
      I.resRank ((I.hospPref h)[j]'hj) (some h)


/-- Internal helper `pass2_step_spec` for the split verification module. -/
private lemma pass2_step_spec {m n : ℕ} (I : HRLQInstance m n) (r : Fin m) (s : Memory.State)
    (hB : BucketMem I I.edges.card s)
    (hprev : ∀ r' : Fin m, r'.1 < r.1 → ∀ e ∈ bucketList I r'.1 I.edges.card,
      ∀ (heE : e < I.edges.card),
        s.mem (edgeResRankBase m n I.edges.card + e) =
          I.resRank r' (some (exists_unique_hosp_of_edge I heE).choose)) :
    let E := I.edges.card
    let s' := (Memory.spec 0).clientState s (annotateResStep (((m, n), E), r.1))
    (Memory.spec 0).clientResult s (annotateResStep (((m, n), E), r.1)) = r.1 + 1 ∧
    s'.frontier = s.frontier ∧
    BucketMem I E s' ∧
    (∀ r' : Fin m, r'.1 < r.1 + 1 → ∀ e ∈ bucketList I r'.1 E, ∀ (heE : e < E),
      s'.mem (edgeResRankBase m n E + e) =
        I.resRank r' (some (exists_unique_hosp_of_edge I heE).choose)) ∧
    (∀ a, deletedBase m n E ≤ a → s'.mem a = s.mem a) ∧
    memoryCost (annotateResStep (((m, n), E), r.1)) s ≤
      3 + 2 * (I.resPref r).length + 4 * (bucketList I r.1 E).length := by
  let E := I.edges.card
  have hLay : inputEnd m n E = headBase m n E ∧
      headBase m n E + m ≤ rankBufBase m n E ∧
      nextEdgeBase m n E + E ≤ rankBufBase m n E ∧
      edgeHospBase m n E + E ≤ rankBufBase m n E ∧
      rankBufBase m n E + n = edgeResRankBase m n E ∧
      edgeResRankBase m n E + E = deletedBase m n E := by
    have hL := hrlqAnnotateLayout m n E
    have := hL.head_eq; have := hL.nextEdge_eq; have := hL.edgeHosp_eq
    have := hL.rankBuf_eq; have := hL.edgeResRank_eq; have := hL.deleted_eq; omega
  have hlo : s.mem (resOffBase n + r.1) = resOffVal I r.1 := hB.loaded.mem_resOff r.1 (le_of_lt r.2)
  have hhi : s.mem (resOffBase n + r.1 + 1) = resOffVal I (r.1 + 1) := by
    simpa [Nat.add_assoc] using hB.loaded.mem_resOff (r.1 + 1) (Nat.add_one_le_iff.2 r.2)
  have hdiff : resOffVal I (r.1 + 1) - resOffVal I r.1 = (I.resPref r).length := by
    have := resOffVal_succ I r; omega
  -- Inner loop 1: write `rankBuf[h] = idx` for every `idx < (I.resPref r).length`.
  have hloop1 := iterate_invariant_of writeRankStep (((m, n), E), resOffVal I r.1)
    (fun rem (idx : ℕ) t ↦ idx + rem = (I.resPref r).length ∧ t.frontier = s.frontier ∧
      (∀ j < idx, ∀ (hj : j < (I.resPref r).length),
        t.mem (rankBufBase m n E + ((I.resPref r)[j]'hj).1) = j) ∧
      (∀ a, (a < rankBufBase m n E ∨ edgeResRankBase m n E ≤ a) → t.mem a = s.mem a))
    (fun rem idx t ⟨hsum, htfr, hrk, hpres⟩ ↦ by
      have hidx : idx < (I.resPref r).length := by omega
      have hL_t : InputLoaded I t := hB.loaded.of_agree_lt fun a ha ↦ hpres a (Or.inl (by
        have := hLay.1; have := hLay.2.1; dsimp only [E] at *; omega))
      have hread_h : t.mem (resAdjBase m n + resOffVal I r.1 + idx) = ((I.resPref r)[idx]'hidx).1 :=
        hL_t.mem_resAdj r idx hidx
      unfold writeRankStep
      simp only [client_simps, hread_h]
      refine ⟨by omega, htfr, fun j hj_lt hj ↦ ?_, fun a ha ↦ ?_⟩
      · by_cases hEq : j = idx
        · subst hEq; simp
        · have hne : ((I.resPref r)[j]'hj).1 ≠ ((I.resPref r)[idx]'hidx).1 := by
            intro hval
            have := (List.Nodup.getElem_inj_iff (I.resPref_nodup r)).1 (Fin.ext hval)
            exact hEq this
          rw [Function.update_of_ne (by omega)]
          exact hrk j (by omega) hj
      · rw [Function.update_of_ne (by
          have := ((I.resPref r)[idx]'hidx).2; have := hLay.2.2.2.2.1; dsimp only [E] at *; omega)]
        exact hpres a ha)
    (n := (I.resPref r).length) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ h _ ↦ absurd h (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  set s1 := (Memory.spec 0).clientState s
    (iterate writeRankStep (((m, n), E), resOffVal I r.1) (I.resPref r).length 0)
  have hB1 : BucketMem I E s1 :=
    { loaded := hB.loaded.of_agree_lt fun a ha ↦ hloop1.2.2.2 a (Or.inl (by
        have := hLay.1; have := hLay.2.1; dsimp only [E] at *; omega))
      frontier_ge := hloop1.2.1 ▸ hB.frontier_ge
      edge_hosp := fun e he heE ↦
        (hloop1.2.2.2 _ (Or.inl (by
          have := hLay.2.2.2.1; dsimp only [E] at *; omega))).trans
          (hB.edge_hosp e he heE)
      head_eq := fun r' ↦
        (hloop1.2.2.2 _ (Or.inl (by
          have := hLay.2.1; dsimp only [E] at *; omega))).trans
          (hB.head_eq r')
      next_eq := fun r' i hi ↦
        (hloop1.2.2.2 _ (Or.inl (by
          have hlt := bucketList_lt I r'.1 E _ (List.getElem_mem hi)
          have := hLay.2.2.1; dsimp only [E] at *; omega))).trans
          (hB.next_eq r' i hi) }
  have hrankBuf : ∀ h : Fin n, h ∈ I.resPref r →
      s1.mem (rankBufBase m n E + h.1) = I.resRank r (some h) := by
    intro h hh
    have hidx_lt : (I.resPref r).idxOf h < (I.resPref r).length := List.idxOf_lt_length_of_mem hh
    have hget : (I.resPref r)[(I.resPref r).idxOf h]'hidx_lt = h := List.getElem_idxOf hidx_lt
    have := hloop1.2.2.1 ((I.resPref r).idxOf h) (by omega) hidx_lt
    simpa [hget, ManyToOneInstance.resRank_some] using this
  -- Inner loop 2: walk `bucketList I r.1 E` starting at `head[r]` using `boundedWhile`.
  let bl := bucketList I r.1 E
  have hbl_len : bl.length ≤ E := by
    have hsum := sum_length_bucketList I E le_rfl
    have hle : bl.length ≤ ∑ r' : Fin m, (bucketList I r'.1 E).length :=
      Finset.single_le_sum (f := fun r' : Fin m ↦ (bucketList I r'.1 E).length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    omega
  have hwalk : ∀ rem i (t : Memory.State),
      i ≤ bl.length → bl.length - i ≤ rem →
      t.frontier = s.frontier → BucketMem I E t →
      (∀ h : Fin n, h ∈ I.resPref r → t.mem (rankBufBase m n E + h.1) = I.resRank r (some h)) →
      (∀ j (hj : j < i) (hj_bl : j < bl.length), ∀ (heE : bl[j]'hj_bl < E),
        t.mem (edgeResRankBase m n E + bl[j]'hj_bl) =
          I.resRank r (some (exists_unique_hosp_of_edge I heE).choose)) →
      (∀ a, (a < edgeResRankBase m n E ∨ deletedBase m n E ≤ a) → t.mem a = s1.mem a) →
      (∀ e < E, e ∉ bl → t.mem (edgeResRankBase m n E + e) = s.mem (edgeResRankBase m n E + e)) →
      let cur := bl.getD i E
      let t' := (Memory.spec 0).clientState t
        (boundedWhile (fun (d : (ℕ × ℕ) × ℕ) cur ↦ cur < d.2) readRankStep ((m, n), E) rem cur)
      t'.frontier = s.frontier ∧
      BucketMem I E t' ∧
      (∀ j (hj : j < bl.length), ∀ (heE : bl[j]'hj < E),
        t'.mem (edgeResRankBase m n E + bl[j]'hj) =
          I.resRank r (some (exists_unique_hosp_of_edge I heE).choose)) ∧
      (∀ e < E, e ∉ bl → t'.mem (edgeResRankBase m n E + e) = s.mem (edgeResRankBase m n E + e)) ∧
      (∀ a, deletedBase m n E ≤ a → t'.mem a = s1.mem a) ∧
      memoryCost (boundedWhile (fun (d : (ℕ × ℕ) × ℕ) cur ↦ cur < d.2) readRankStep
        ((m, n), E) rem cur) t ≤ 4 * (bl.length - i) := by
    intro rem
    induction rem with
    | zero =>
      intro i t hi hrem htfr hBt _ hdone hpres_t hother
      have hi_eq : i = bl.length := by omega
      have hcur : bl.getD i E = E := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      simp only [boundedWhile, client_simps, hcur]
      exact ⟨htfr, hBt, fun j hj heE ↦ hdone j (by omega) hj heE, hother,
        fun a ha ↦ hpres_t a (Or.inr ha), Nat.zero_le _⟩
    | succ rem ih =>
      intro i t hi hrem htfr hBt hrk_t hdone hpres_t hother
      by_cases hilt : i < bl.length
      · have hcur_eq : bl.getD i E = bl[i]'hilt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]; rfl
        let e := bl[i]'hilt
        have heE : e < E := bucketList_lt I r.1 E e (List.getElem_mem hilt)
        let h := (exists_unique_hosp_of_edge I heE).choose
        have hh_mem : h ∈ I.resPref r := by
          have hm := (mem_bucketList_iff I le_rfl).1 (List.getElem_mem hilt)
          rcases hm with ⟨he', hval⟩
          have hh_spec := (exists_unique_hosp_of_edge I heE).choose_spec.1
          have hj : e - hospOffVal I h.1 < (I.hospPref h).length := by
            have := hospOffVal_succ I h
            dsimp only [h] at *
            omega
          have hr_eq : (I.hospPref h)[e - hospOffVal I h.1]'hj = r := Fin.ext hval
          have hr_mem : r ∈ I.hospPref h := hr_eq ▸ List.getElem_mem hj
          exact (I.mem_resPref_iff r h).2 hr_mem
        have hread1 : t.mem (edgeHospBase m n E + e) = h.1 := hBt.edge_hosp e heE heE
        have hread2 : t.mem (rankBufBase m n E + h.1) = I.resRank r (some h) := hrk_t h hh_mem
        have hread3 : t.mem (nextEdgeBase m n E + e) = bl.getD (i + 1) E := hBt.next_eq r i hilt
        have hstep_cost : memoryCost (readRankStep (((m, n), E), e)) t ≤ 4 := by
          unfold readRankStep
          exact le_trans (memoryCost_bind_le (memoryCost_read _ t).le fun _ u1 ↦
            memoryCost_bind_le (memoryCost_read _ u1).le fun _ u2 ↦
              memoryCost_bind_le (memoryCost_write _ _ u2).le fun _ u3 ↦
                (memoryCost_read _ u3).le) (by decide)
        set t1 := (Memory.spec 0).clientState t (readRankStep (((m, n), E), e))
        have ht1_mem : t1.mem =
          Function.update t.mem (edgeResRankBase m n E + e) (I.resRank r (some h)) := by
          unfold t1 readRankStep
          simp only [client_simps, hread1, hread2]
        have ht1_fr : t1.frontier = s.frontier := by
          unfold t1 readRankStep; simp only [client_simps]; exact htfr
        have hres1 : (Memory.spec 0).clientResult t (readRankStep (((m, n), E), e)) =
          bl.getD (i + 1) E := by
          unfold readRankStep
          simp only [client_simps, hread1, hread2]
          rw [Function.update_of_ne (by
            have := hLay.2.2.1; have := hLay.2.2.2.2.1; dsimp only [E] at *; omega)]
          exact hread3
        have hpres_t1 : ∀ a, (a < edgeResRankBase m n E ∨ deletedBase m n E ≤ a) →
            t1.mem a = s1.mem a := by
          intro a ha
          rw [ht1_mem, Function.update_of_ne (by
            have := hLay.2.2.2.2.2; dsimp only [E] at *; omega)]
          exact hpres_t a ha
        have hBt1 : BucketMem I E t1 :=
          { loaded := hBt.loaded.of_agree_lt fun a ha ↦ by
              rw [ht1_mem, Function.update_of_ne (by
                have := hLay.1; have := hLay.2.1; have := hLay.2.2.2.2.1
                dsimp only [E] at *; omega)]
            frontier_ge := ht1_fr ▸ (htfr ▸ hBt.frontier_ge)
            edge_hosp := fun e' he' heE' ↦ by
              rw [ht1_mem, Function.update_of_ne (by
                have := hLay.2.2.2.1; have := hLay.2.2.2.2.1; dsimp only [E] at *; omega)]
              exact hBt.edge_hosp e' he' heE'
            head_eq := fun r' ↦ by
              rw [ht1_mem, Function.update_of_ne (by
                have := hLay.2.1; have := hLay.2.2.2.2.1; dsimp only [E] at *; omega)]
              exact hBt.head_eq r'
            next_eq := fun r' j hj ↦ by
              rw [ht1_mem, Function.update_of_ne (by
                have hlt := bucketList_lt I r'.1 E _ (List.getElem_mem hj)
                have := hLay.2.2.1; have := hLay.2.2.2.2.1; dsimp only [E] at *; omega)]
              exact hBt.next_eq r' j hj }
        have hrk_t1 : ∀ h' : Fin n, h' ∈ I.resPref r →
            t1.mem (rankBufBase m n E + h'.1) = I.resRank r (some h') := by
          intro h' hh'
          rw [ht1_mem, Function.update_of_ne (by
            have := hLay.2.2.2.2.1; dsimp only [E] at *; omega)]
          exact hrk_t h' hh'
        have hdone_t1 : ∀ j (hj : j < i + 1) (hj_bl : j < bl.length), ∀ (heE' : bl[j]'hj_bl < E),
            t1.mem (edgeResRankBase m n E + bl[j]'hj_bl) =
              I.resRank r (some (exists_unique_hosp_of_edge I heE').choose) := by
          intro j hj hj_bl heE'
          rw [ht1_mem]
          by_cases hEq : j = i
          · subst hEq; simp [e, h]
          · have hne : bl[j]'hj_bl ≠ e := by
              have hnodup : bl.Nodup := bucketList_nodup I r.1 E
              intro hval
              exact hEq ((List.Nodup.getElem_inj_iff hnodup).1 hval)
            rw [Function.update_of_ne (by omega)]
            exact hdone j (by omega) hj_bl heE'
        have hother_t1 : ∀ e' < E, e' ∉ bl →
            t1.mem (edgeResRankBase m n E + e') = s.mem (edgeResRankBase m n E + e') := by
          intro e' he' hnot
          have hne : e' ≠ e := fun hEq ↦ hnot (hEq ▸ List.getElem_mem hilt)
          rw [ht1_mem, Function.update_of_ne (by omega)]
          exact hother e' he' hnot
        have hrec := ih (i + 1) t1 (by omega) (by omega) ht1_fr hBt1 hrk_t1 hdone_t1 hpres_t1
          hother_t1
        have heE' : bl[i]'hilt < E := heE
        have hstep_cost' : memoryCost (readRankStep (((m, n), E), bl[i]'hilt)) t ≤ 4 := hstep_cost
        have hres1' : (Memory.spec 0).clientResult t (readRankStep (((m, n), E), bl[i]'hilt)) =
            bl.getD (i + 1) E := hres1
        simp only [boundedWhile, hcur_eq, heE', ↓reduceIte]
        refine ⟨by simpa only [client_simps, hres1'] using hrec.1,
          by simpa only [client_simps, hres1'] using hrec.2.1,
          by simpa only [client_simps, hres1'] using hrec.2.2.1,
          by simpa only [client_simps, hres1'] using hrec.2.2.2.1,
          by simpa only [client_simps, hres1'] using hrec.2.2.2.2.1, ?_⟩
        rw [memoryCost_bind', hres1']
        have hrec_c := hrec.2.2.2.2.2
        dsimp only [e, t1] at hrec_c
        omega
      · have hcur : bl.getD i E = E := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        simp only [boundedWhile, hcur, lt_self_iff_false, ↓reduceIte, client_simps]
        exact ⟨htfr, hBt, fun j hj heE ↦ hdone j (by omega) hj heE, hother,
          fun a ha ↦ hpres_t a (Or.inr ha), by omega⟩
  have hcur0 : ((Memory.spec 0).runClient s
      (iterate writeRankStep (((m, n), I.edges.card), resOffVal I r.1)
        (I.resPref r).length 0)).2.1.mem (headBase m n I.edges.card + r.1) = bl.getD 0 E := by
    change s1.mem (headBase m n E + r.1) = bl.getD 0 E
    rw [hB1.head_eq r]
    dsimp only [bl, E]
    cases hbl : bucketList I r.1 I.edges.card <;> simp
  have hwalk0 := hwalk E 0 s1 (Nat.zero_le _) (by omega) hloop1.2.1 hB1 hrankBuf
    (fun _ h _ _ ↦ absurd h (Nat.not_lt_zero _)) (fun _ _ ↦ rfl)
    (fun e he _ ↦ hloop1.2.2.2 _ (Or.inr (by omega)))
  -- Combine into `annotateResStep`.
  have hcost1 : memoryCost (iterate writeRankStep (((m, n), E), resOffVal I r.1)
      (I.resPref r).length 0) s ≤ 2 * (I.resPref r).length := by
    have := memoryCost_iterate_le_of writeRankStep 2 (((m, n), E), resOffVal I r.1)
      (fun _ u ↦ by
        unfold writeRankStep
        exact le_trans (memoryCost_bind_le (memoryCost_read _ u).le fun _ u1 ↦
          memoryCost_bind_le (memoryCost_write _ _ u1).le fun _ u2 ↦
            (memoryCost_pure _ u2).le) (by decide))
      (I.resPref r).length 0 s
    omega
  unfold annotateResStep
  refine ⟨by simp only [client_simps], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [client_simps, hlo, hhi, hdiff, hcur0]
    exact hwalk0.1
  · simp only [client_simps, hlo, hhi, hdiff, hcur0]
    exact hwalk0.2.1
  · intro r' hr' e he_bl heE
    simp only [client_simps, hlo, hhi, hdiff, hcur0]
    by_cases hEq : r' = r
    · subst hEq
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he_bl
      exact hwalk0.2.2.1 j hj heE
    · have hnot_bl : e ∉ bl := by
        intro hmem
        have h1 := (mem_bucketList_iff I le_rfl).1 he_bl
        have h2 := (mem_bucketList_iff I le_rfl).1 hmem
        rcases h1 with ⟨_, hv1⟩
        rcases h2 with ⟨_, hv2⟩
        exact hEq (Fin.ext (hv1.symm.trans hv2))
      change ((Memory.spec 0).clientState s1
        (boundedWhile (fun (d : (ℕ × ℕ) × ℕ) cur ↦ cur < d.2) readRankStep
          ((m, n), E) E (bl.getD 0 E))).mem (edgeResRankBase m n E + e) = _
      rw [hwalk0.2.2.2.1 e heE hnot_bl]
      exact hprev r' (by have : r'.1 ≠ r.1 := fun h ↦ hEq (Fin.ext h); omega) e he_bl heE
  · intro a ha
    simp only [client_simps, hlo, hhi, hdiff, hcur0]
    exact (hwalk0.2.2.2.2.1 a ha).trans
      (hloop1.2.2.2 a (Or.inr (by have := hLay.2.2.2.2.2; dsimp only [E] at *; omega)))
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      hlo, hhi, hdiff, memoryCost_bind']
    change 1 + (1 + (memoryCost (iterate writeRankStep (((m, n), E), resOffVal I r.1)
        (I.resPref r).length 0) s +
      memoryCost (do
        let cur ← Memory.read (headBase m n E + r.1)
        let _ ← boundedWhile (fun (d : (ℕ × ℕ) × ℕ) cur ↦ cur < d.2) readRankStep
          ((m, n), E) E cur
        pure (r.1 + 1)) s1)) ≤ _
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hcur0_s1 : s1.mem (headBase m n E + r.1) = bl.getD 0 E := hcur0
    rw [hcur0_s1]
    have hw_cost := hwalk0.2.2.2.2.2
    dsimp only [E, bl] at hcost1 hw_cost ⊢
    omega

/-- Functional correctness and `O(m + n + E)` memory cost of `annotateProg`. -/
theorem annotateProg_spec {m n : ℕ} (I : HRLQInstance m n) (s : Memory.State)
    (hL : InputLoaded I s) (hfr : hrlqWorkspace m n I.edges.card ≤ s.frontier) :
    let E := I.edges.card
    let s' := (Memory.spec 0).clientState s (annotateProg ((m, n), E))
    Annotated I s' ∧
    s'.frontier = s.frontier ∧
    memoryCost (annotateProg ((m, n), E)) s ≤ 4 * m + 2 * n + 11 * E ∧
    (∀ a, deletedBase m n E ≤ a → s'.mem a = s.mem a) := by
  let E := I.edges.card
  obtain ⟨hB_p1, hfr_p1, hcost_p1, hpres_p1⟩ := pass1_spec I s hL hfr
  let p1 : Memory.Prog Unit := do
    hrlqFillRange ((headBase m n E, E), m)
    let _ ← iterate bucketHospStep ((m, n), E) n 0
    pure ()
  set s1 := (Memory.spec 0).clientState s p1
  have hinv := iterate_invariant_of annotateResStep ((m, n), E)
    (fun rem (r : ℕ) t ↦ r + rem = m ∧ t.frontier = s.frontier ∧ BucketMem I E t ∧
      (∀ r' : Fin m, r'.1 < r → ∀ e ∈ bucketList I r'.1 E, ∀ (heE : e < E),
        t.mem (edgeResRankBase m n E + e) =
          I.resRank r' (some (exists_unique_hosp_of_edge I heE).choose)) ∧
      (∀ a, deletedBase m n E ≤ a → t.mem a = s.mem a))
    (fun rem r t ⟨hsum, htfr, hBt, hdone, hpres⟩ ↦ by
      have hr : r < m := by omega
      have hst := pass2_step_spec I ⟨r, hr⟩ t hBt hdone
      dsimp only [E] at hst
      exact ⟨by rw [hst.1]; omega, hst.2.1.trans htfr, hst.2.2.1,
        by rw [hst.1]; exact hst.2.2.2.1,
        fun a ha ↦ (hst.2.2.2.2.1 a ha).trans (hpres a ha)⟩)
    (n := m) (a := 0) (s := s1)
    ⟨Nat.zero_add m, hfr_p1, hB_p1, fun _ h _ _ _ ↦ absurd h (Nat.not_lt_zero _),
      fun a ha ↦ hpres_p1 a (Or.inr (by
        have hL := hrlqAnnotateLayout m n E
        have := hL.edgeResRank_eq; have := hL.deleted_eq
        dsimp only [E] at *; omega))⟩
  -- Cost bound for Pass 2.
  have hcost_p2 : ∀ rem r (t : Memory.State), r + rem = m → BucketMem I E t →
      (∀ r' : Fin m, r'.1 < r → ∀ e ∈ bucketList I r'.1 E, ∀ (heE : e < E),
        t.mem (edgeResRankBase m n E + e) =
          I.resRank r' (some (exists_unique_hosp_of_edge I heE).choose)) →
      memoryCost (iterate annotateResStep ((m, n), E) rem r) t ≤
        3 * rem + 2 * (∑ r' ∈ Finset.univ.filter (fun x : Fin m ↦ r ≤ x.1), (I.resPref r').length) +
          4 * (∑ r' ∈ Finset.univ.filter (fun x : Fin m ↦ r ≤
            x.1), (bucketList I r'.1 E).length) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _; simp [iterate]
    | succ rem ih =>
      intro r t hsum hBt hdone
      have hr : r < m := by omega
      let rf : Fin m := ⟨r, hr⟩
      have hst := pass2_step_spec I rf t hBt hdone
      have hfilt : (Finset.univ.filter fun x : Fin m ↦ r ≤ x.1) =
          insert rf (Finset.univ.filter fun x : Fin m ↦ r + 1 ≤ x.1) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        dsimp only [rf]
        omega
      have hnotmem : rf ∉ (Finset.univ.filter fun x : Fin m ↦ r + 1 ≤ x.1) := by
        simp [rf]
      simp only [iterate]
      rw [memoryCost_bind', hst.1]
      have hrec_c := ih (r + 1) _ (by omega) hst.2.2.1 hst.2.2.2.1
      rw [hfilt, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      have hst_c := hst.2.2.2.2.2
      dsimp only [E, rf] at hst_c hrec_c ⊢
      omega
  have hcost_p2_0 := hcost_p2 m 0 s1 (Nat.zero_add m) hB_p1
    (fun _ h _ _ _ ↦ absurd h (Nat.not_lt_zero _))
  have hfilt0 : (Finset.univ.filter fun x : Fin m ↦ 0 ≤ x.1) = Finset.univ := by
    ext x; simp
  rw [hfilt0, ← I.card_edges_eq_sum_resPref, sum_length_bucketList I E le_rfl] at hcost_p2_0
  -- Re-associate `annotateProg` as `p1 >>= fun _ ↦ iterate annotateResStep ... >>= pure ()`.
  have hprog_eq : annotateProg ((m, n), E) =
      p1 >>= fun _ ↦ (do let _ ← iterate annotateResStep ((m, n), E) m 0; pure ()) := by
    unfold annotateProg
    dsimp only [p1]
    simp only [bind_assoc, pure_bind]
  have hs'_eq : (Memory.spec 0).clientState s (annotateProg ((m, n), E)) =
      (Memory.spec 0).clientState s1 (iterate annotateResStep ((m, n), E) m 0) := by
    rw [hprog_eq]; simp only [client_simps, s1]
  have hcost_all : memoryCost (annotateProg ((m, n), E)) s ≤ 4 * m + 2 * n + 11 * E := by
    rw [hprog_eq, memoryCost_bind']
    change memoryCost p1 s +
      memoryCost (do let _ ← iterate annotateResStep ((m, n), E) m 0; pure ()) s1 ≤ _
    have hwrap : memoryCost (do let _ ← iterate annotateResStep ((m, n), E) m 0; pure ()) s1 =
        memoryCost (iterate annotateResStep ((m, n), E) m 0) s1 := by
      rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    rw [hwrap]
    dsimp only [E, p1] at hcost_p1 hcost_p2_0 ⊢
    omega
  have hres_m : (Memory.spec 0).clientResult s1 (iterate annotateResStep ((m, n), E) m 0) = m := by
    have := hinv.1; omega
  refine ⟨?_, ?_, hcost_all, ?_⟩
  · refine ⟨hs'_eq ▸ hinv.2.2.1.loaded, fun h j hj ↦ ?_⟩
    rw [hs'_eq]
    let e := hospOffVal I h.1 + j
    have heE : e < E := by
      have h1 := hospOffVal_succ I h
      have h2 := hospOffVal_mono I (Nat.add_one_le_iff.2 h.2) le_rfl
      rw [hospOffVal_last] at h2; omega
    have hch : (exists_unique_hosp_of_edge I heE).choose = h := choose_hosp_of_slice I h j hj
    let r : Fin m := (I.hospPref h)[j]'hj
    have he_bl : e ∈ bucketList I r.1 E := by
      rw [mem_bucketList_iff I le_rfl]
      refine ⟨heE, ?_⟩
      have hval_aux : ∀ (h' : Fin n) (_ : h = h')
          (hj' : e - hospOffVal I h'.1 < (I.hospPref h').length),
          ((I.hospPref h')[e - hospOffVal I h'.1]'hj').1 = r.1 := by
        rintro _ rfl hj'
        have hsub : e - hospOffVal I h.1 = j := by dsimp only [e]; omega
        simp only [r, hsub]
      exact hval_aux (exists_unique_hosp_of_edge I heE).choose hch.symm _
    have hres := hinv.2.2.2.1 r (by rw [hres_m]; exact r.2) e he_bl heE
    rw [hch] at hres
    exact hres
  · rw [hs'_eq]; exact hinv.2.1
  · intro a ha; rw [hs'_eq]; exact hinv.2.2.2.2 a ha


private theorem writeRankStep_realizes :
    Realizes .exact writeRankStep (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let m := d.1.1.1.1; let n := d.1.1.1.2; let E := d.1.1.2; let lo := d.1.2; let idx := d.2
        Fits w (hrlqWorkspace m n E) ∧ lo + idx < E ∧ s.mem (resAdjBase m n + lo + idx) < n)
      (fun _ _ ↦ 0) := by
  unfold writeRankStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨m, n⟩, E⟩, lo⟩, idx⟩
    dsimp only at h ⊢
    obtain ⟨hw, hlo, hh⟩ := h
    obtain ⟨_h_ro, _h_ra, _h_ho, _h_ha, _h_in, _h_hd, _h_ne, _h_eh, _h_rb, _h_er, _h_de,
    _h_dws, _h_ws⟩ := hrlqAnnotateLayout m n E
    first | omega | (apply hw.of_le; omega)

private theorem readRankStep_realizes :
    Realizes .exact readRankStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let m := d.1.1.1; let n := d.1.1.2; let E := d.1.2; let cur := d.2
        Fits w (hrlqWorkspace m n E) ∧ cur < E ∧ s.mem (edgeHospBase m n E + cur) < n)
      (fun _ _ ↦ 0) := by
  unfold readRankStep
  realize
  all_goals
    rcases d with ⟨⟨⟨m, n⟩, E⟩, cur⟩
    dsimp only at h ⊢
    obtain ⟨hw, hcur, hh⟩ := h
    obtain ⟨_h_ro, _h_ra, _h_ho, _h_ha, _h_in, _h_hd, _h_ne, _h_eh, _h_rb, _h_er, _h_de,
    _h_dws, _h_ws⟩ := hrlqAnnotateLayout m n E
    first | omega | (apply hw.of_le; omega)

private theorem whileSafe_of_rank {δ σ : Type} {guard : δ → σ → Prop}
    {inst : ∀ d a, Decidable (guard d a)} {body : δ × σ → Memory.Prog σ}
    {safe : ℕ → (δ × σ) → Memory.State → Prop} {w : ℕ} {d : δ}
    (I : σ → Memory.State → Prop) (rank : σ → Memory.State → ℕ)
    (hzero : ∀ a s, I a s → rank a s = 0 → ¬guard d a)
    (hstep : ∀ a s, I a s → guard d a →
      safe w (d, a) s ∧
      I ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a))) ∧
      rank ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a))) < rank a s)
    {n : ℕ} {a : σ} {s : Memory.State} (hi : I a s) (hr : rank a s ≤ n) :
    @whileSafe δ σ guard inst body safe w d n a s := by
  induction n generalizing a s with
  | zero => exact hzero a s hi (by omega)
  | succ n ih =>
    by_cases hg : guard d a
    · obtain ⟨hs, hi', hr'⟩ := hstep a s hi hg
      simpa only [whileSafe, hg, ↓reduceIte] using ⟨hs, ih hi' (by omega)⟩
    · simp [whileSafe, hg]

private theorem annotateResStep_realizes :
    Realizes .exact annotateResStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let m := d.1.1.1; let n := d.1.1.2; let E := d.1.2; let r := d.2
        Fits w (hrlqWorkspace m n E) ∧ r < m ∧
        s.mem (resOffBase n + r) ≤ s.mem (resOffBase n + r + 1) ∧
        s.mem (resOffBase n + r + 1) ≤ E ∧
        (∀ idx, s.mem (resOffBase n + r) + idx < s.mem (resOffBase n + r + 1) →
          s.mem (resAdjBase m n + s.mem (resOffBase n + r) + idx) < n) ∧
        (∀ e < E, s.mem (edgeHospBase m n E + e) < n ∧
          (s.mem (nextEdgeBase m n E + e) = E ∨ s.mem (nextEdgeBase m n E + e) < e)) ∧
        s.mem (headBase m n E + r) ≤ E)
      (fun _ _ ↦ 0) := by
  unfold annotateResStep
  realize [writeRankStep_realizes, readRankStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨m, n⟩, E⟩, r⟩
    dsimp only at h ⊢
    obtain ⟨hw, hr, hlo_hi, hhi_E, hradj, hbucket, hhead⟩ := h
    have hLay : resOffBase n + m < hrlqWorkspace m n E ∧
        resAdjBase m n + E ≤ rankBufBase m n E ∧
        headBase m n E + m ≤ rankBufBase m n E ∧
        nextEdgeBase m n E + E ≤ rankBufBase m n E ∧
        edgeHospBase m n E + E ≤ rankBufBase m n E ∧
        rankBufBase m n E ≤ edgeResRankBase m n E ∧
        rankBufBase m n E ≤ hrlqWorkspace m n E ∧
        6 + m + n + E ≤ hrlqWorkspace m n E := by
      have hL := hrlqAnnotateLayout m n E
      have := hL.resOff_eq; have := hL.resAdj_eq; have := hL.inputEnd_eq; have := hL.head_eq
      have := hL.nextEdge_eq; have := hL.edgeHosp_eq; have := hL.rankBuf_eq
      have := hL.edgeResRank_eq; have := hL.ws_eq; omega
    try exact hw.of_le (by
      have := hLay.1; have := hLay.2.2.1; have := hLay.2.2.2.2.2.2.1
      have := hLay.2.2.2.2.2.2.2; omega)
  · exact hlo_hi
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem idx u ↦ idx + rem = s.mem (resOffBase n + r + 1) - s.mem (resOffBase n + r) ∧
        ∀ e < E, u.mem (resAdjBase m n + e) = s.mem (resAdjBase m n + e))
      ?_ ?_
    · intro rem idx u ⟨hsum, hradj_u⟩
      have hlt : s.mem (resOffBase n + r) + idx < s.mem (resOffBase n + r + 1) := by omega
      have hh : u.mem (resAdjBase m n + s.mem (resOffBase n + r) + idx) < n := by
        have hadd : resAdjBase m n + s.mem (resOffBase n + r) + idx =
            resAdjBase m n + (s.mem (resOffBase n + r) + idx) := Nat.add_assoc _ _ _
        rw [hadd, hradj_u (s.mem (resOffBase n + r) + idx) (by omega), ← hadd]
        exact hradj idx hlt
      refine ⟨⟨hw, by dsimp only; omega, hh⟩, ?_, ?_⟩
      · dsimp only [writeRankStep]; simp only [client_simps]; omega
      · intro e he
        dsimp only [writeRankStep]; simp only [client_simps]
        rw [Function.update_of_ne (by have := hLay.2.1; omega)]
        exact hradj_u e he
    · exact ⟨by omega, fun _ _ ↦ rfl⟩
  · -- Prove `whileSafe` for the linked-list walk using rank `if cur < E then cur + 1 else 0`!
    intro _
    have hpres_w := iterate_invariant_of writeRankStep
      (((m, n), E), s.mem (resOffBase n + r))
      (fun _ _ u ↦ ∀ a < rankBufBase m n E, u.mem a = s.mem a)
      (fun _ _ u hpu a ha ↦ by
        unfold writeRankStep; simp only [client_simps]
        rw [Function.update_of_ne (by omega)]
        exact hpu a ha)
      (n := s.mem (resOffBase n + r + 1) - s.mem (resOffBase n + r))
      (a := 0) (s := s) (fun _ _ ↦ rfl)
    refine whileSafe_of_rank
      (fun cur u ↦ cur ≤ E ∧
        ∀ e < E, u.mem (edgeHospBase m n E + e) < n ∧
          (u.mem (nextEdgeBase m n E + e) = E ∨ u.mem (nextEdgeBase m n E + e) < e))
      (fun cur _ ↦ if cur < E then cur + 1 else 0)
      ?_ ?_ ?_ ?_
    · intro cur _ _ hrank
      by_cases hlt : cur < E
      · simp [hlt] at hrank
      · exact hlt
    · intro cur u ⟨hcur_le, hb_u⟩ hguard
      have hcur : cur < E := hguard
      have hbn := hb_u cur hcur
      have h_ne_rb := hLay.2.2.2.1
      have h_eh_rb := hLay.2.2.2.2.1
      have h_rb_er := hLay.2.2.2.2.2.1
      refine ⟨⟨hw, hcur, hbn.1⟩, ⟨?_, ?_⟩, ?_⟩
      · dsimp only [readRankStep]; simp only [client_simps]
        rw [Function.update_of_ne (by omega)]
        omega
      · intro e he
        dsimp only [readRankStep]; simp only [client_simps]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hb_u e he
      · dsimp only [readRankStep]; simp only [client_simps]
        rw [Function.update_of_ne (by omega)]
        rcases hbn.2 with heq | hlt
        · simp [heq, hcur]
        · simp [hcur, show u.mem (nextEdgeBase m n E + cur) < E by omega]; omega
    · refine ⟨?_, fun e he ↦ ?_⟩
      · rw [hpres_w _ (by have := hLay.2.2.1; omega)]
        exact hhead
      · rw [hpres_w _ (by have := hLay.2.2.2.2.1; omega),
          hpres_w _ (by have := hLay.2.2.2.1; omega)]
        exact hbucket e he
    · split_ifs <;> omega

/-- Exact-basis Word-RAM realization certificate for `annotateProg`. -/
theorem annotateProg_realizes :
    Realizes .exact annotateProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let m := d.1.1; let n := d.1.2; let E := d.2
        Fits w (hrlqWorkspace m n E) ∧
        s.mem (hospOffBase m n E) = 0 ∧
        s.mem (hospOffBase m n E + n) = E ∧
        (∀ h < n, s.mem (hospOffBase m n E + h) ≤ s.mem (hospOffBase m n E + h + 1) ∧
          s.mem (hospOffBase m n E + h + 1) ≤ E) ∧
        (∀ e < E, s.mem (hospAdjBase m n E + e) < m) ∧
        (∀ r < m, s.mem (resOffBase n + r) ≤ s.mem (resOffBase n + r + 1) ∧
          s.mem (resOffBase n + r + 1) ≤ E) ∧
        (∀ e < E, s.mem (resAdjBase m n + e) < n))
      (fun _ _ ↦ 0) := by
  unfold annotateProg
  realize [hrlqFillRange_realizes, bucketHospStep_realizes, annotateResStep_realizes]
  all_goals
    rcases d with ⟨⟨m, n⟩, E⟩
    dsimp only at h ⊢
    obtain ⟨hw, hhoff0, hhoffn, hhoff, hhadj, hroff, hradj⟩ := h
    obtain ⟨_h_ro, _h_ra, _h_ho, _h_ha, _h_in, _h_hd, _h_ne, _h_eh, _h_rb, _h_er, _h_de,
    _h_dws, _h_ws⟩ := hrlqAnnotateLayout m n E
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · obtain ⟨_, _, hpres0⟩ := hrlqFillRange_spec (headBase m n E) E m s
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem h t ↦ h + rem = n ∧ ∀ a < inputEnd m n E, t.mem a = s.mem a)
      ?_ ?_
    · intro rem h t ⟨hsum, hpres_in⟩
      have hh : h < n := by omega
      have h1 := hhoff h hh
      refine ⟨⟨hw, hh,
        by dsimp only; rw [hpres_in _ (by omega), hpres_in _ (by omega)]; exact h1.1,
        by dsimp only; rw [hpres_in _ (by omega)]; exact h1.2,
        fun e _ he_hi ↦ by
          dsimp only at he_hi ⊢
          rw [hpres_in _ (by omega)] at he_hi
          rw [hpres_in _ (by omega)]
          exact hhadj e (lt_of_lt_of_le he_hi h1.2)⟩,
        by rw [(bucketHospStep_res_and_pres_input t).1]; omega,
        fun a ha ↦ ((bucketHospStep_res_and_pres_input t).2 a ha).trans (hpres_in a ha)⟩
    · exact ⟨Nat.zero_add _,
      fun a ha ↦ hpres0 a (Or.inl (by omega))⟩
  · obtain ⟨hp1_in, hhead_le_s1, hnode_s1⟩ :=
      pass1_acyclic_inv (d := ((m, n), E)) hhoff0 hhoffn hhoff hhadj
    set s0 := (Memory.spec 0).clientState s (hrlqFillRange ((headBase m n E, E), m))
    set s1 := (Memory.spec 0).clientState s0 (iterate bucketHospStep ((m, n), E) n 0)
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem r t ↦ r + rem = m ∧ ∀ a < rankBufBase m n E, t.mem a = s1.mem a)
      ?_ ?_
    · intro rem r t ⟨hsum, hpres_lt⟩
      have hr : r < m := by omega
      have h1 := hroff r hr
      have hpin : ∀ a < inputEnd m n E, t.mem a = s.mem a := fun a ha ↦
        (hpres_lt a (by
          omega)).trans (hp1_in a ha)
      refine ⟨⟨hw, hr,
        by dsimp only; rw [hpin _ (by omega), hpin _ (by omega)]; exact h1.1,
        by dsimp only; rw [hpin _ (by omega)]; exact h1.2,
        fun idx hidx ↦ by
          dsimp only at hidx ⊢
          have hlo_t : t.mem (resOffBase n + r) = s.mem (resOffBase n + r) :=
            hpin _ (by omega)
          have hhi_t : t.mem (resOffBase n + r + 1) = s.mem (resOffBase n + r + 1) :=
            hpin _ (by omega)
          rw [hlo_t, hhi_t] at hidx
          rw [hlo_t, hpin _ (by
            have : s.mem (resOffBase n + r) + idx < E := lt_of_lt_of_le hidx h1.2
            omega)]
          have : s.mem (resOffBase n + r) + idx < E := lt_of_lt_of_le hidx h1.2
          simpa [Nat.add_assoc] using hradj (s.mem (resOffBase n + r) + idx) this,
        fun e he ↦ by
          dsimp only at he ⊢
          rw [hpres_lt _ (by omega),
            hpres_lt _ (by omega)]
          exact hnode_s1 e he,
        by dsimp only; rw [hpres_lt _ (by omega)]; exact hhead_le_s1 r hr⟩,
        by dsimp only [annotateResStep]; simp only [client_simps]; omega, ?_⟩
      intro a ha
      dsimp only [annotateResStep]; simp only [client_simps]
      have hp_w := iterate_invariant_of writeRankStep (((m, n), E), t.mem (resOffBase n + r))
        (fun _ _ u ↦ u.mem a = t.mem a)
        (fun _ _ u hu ↦ by
          unfold writeRankStep; simp only [client_simps]
          rw [Function.update_of_ne (by omega)]; exact hu)
        (n := t.mem (resOffBase n + r + 1) - t.mem (resOffBase n + r))
        (a := 0) (s := t) rfl
      have hp_r : ∀ rem' cur (u : Memory.State), u.mem a = t.mem a →
          ((Memory.spec 0).clientState u
            (boundedWhile (fun (d' : (ℕ × ℕ) × ℕ) c ↦ c < d'.2)
              readRankStep ((m, n), E) rem' cur)).mem a = t.mem a := by
        intro rem'
        induction rem' with
        | zero => intro _ _ hu; exact hu
        | succ rem' ih' =>
          intro cur u hu
          simp only [boundedWhile]
          split_ifs
          · simp only [client_simps]
            refine ih' _ _ ?_
            unfold readRankStep; simp only [client_simps]
            rw [Function.update_of_ne (by omega)]; exact hu
          · exact hu
      exact (hp_r _ _ _ hp_w).trans (hpres_lt a ha)
    · exact ⟨Nat.zero_add _, fun _ _ ↦ rfl⟩

/-- Memory-safety history validity of `annotateProg` on a loaded HRLQ instance. -/
theorem validHistory_annotateProg {m n w : ℕ} (I : HRLQInstance m n) {s : Memory.State}
    (hw : Fits w (hrlqWordBound I)) (hL : InputLoaded I s)
    (hready : MemReady w m n I.edges.card s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (annotateProg ((m, n), I.edges.card))) := by
  let E := I.edges.card
  have hLay : resOffBase n + m < hrlqWorkspace m n E ∧
      resAdjBase m n + E ≤ hrlqWorkspace m n E ∧
      inputEnd m n E = headBase m n E ∧
      headBase m n E + m ≤ rankBufBase m n E ∧
      nextEdgeBase m n E + E ≤ rankBufBase m n E ∧
      edgeHospBase m n E + E ≤ rankBufBase m n E ∧
      rankBufBase m n E + n = edgeResRankBase m n E ∧
      edgeResRankBase m n E + E ≤ hrlqWorkspace m n E ∧
      E ≤ hrlqWorkspace m n E := by
    have hL := hrlqAnnotateLayout m n E
    have := hL.resOff_eq; have := hL.resAdj_eq; have := hL.inputEnd_eq; have := hL.head_eq
    have := hL.nextEdge_eq; have := hL.edgeHosp_eq; have := hL.rankBuf_eq
    have := hL.edgeResRank_eq; have := hL.ws_eq; omega
  have hw_ws : Fits w (hrlqWorkspace m n E) := hw.of_le (Nat.le_max_left _ _)
  have hwf_upd : ∀ {t : Memory.State} {a v : ℕ},
      Memory.WellFormed w t → Fits w v →
      Memory.WellFormed w { t with mem := Function.update t.mem a v } :=
    fun {_ a _} hwf hv ↦ ⟨hwf.1, fun x ↦ by
      dsimp only
      by_cases h : x = a
      · subst h; simpa using hv
      · rw [Function.update_of_ne h]; exact hwf.2 x⟩
  unfold annotateProg
  refine validHistory_bind_step
    (validHistory_hrlqFillRange hready.1
      (by
        have := hready.2; have := hLay.2.2.2.1; have := hLay.2.2.2.2.2.2.1
        have := hLay.2.2.2.2.2.2.2.1; dsimp only [E] at *; omega)
      (hw_ws.of_le (by have := hLay.2.2.2.2.2.2.2.2; omega))) ?_
  set s0 := (Memory.spec 0).clientState s (hrlqFillRange ((headBase m n E, E), m))
  have hs0_spec := hrlqFillRange_spec (headBase m n E) E m s
  have hs0_wf : Memory.WellFormed w s0 := ⟨hs0_spec.1 ▸ hready.1.1, fun a ↦ by
    by_cases ha : headBase m n E ≤ a ∧ a < headBase m n E + m
    · have hEq : a = headBase m n E + (a - headBase m n E) := by omega
      rw [hEq, hs0_spec.2.1 _ (by omega)]
      exact hw_ws.of_le (by have := hLay.2.2.2.2.2.2.2.2; omega)
    · rw [hs0_spec.2.2 a (by omega)]
      exact hready.1.2 a⟩
  have hB0 : BucketMem I (hospOffVal I 0) s0 :=
    { loaded := hL.of_agree_lt fun a ha ↦ hs0_spec.2.2 a (Or.inl (by
        have := hLay.2.2.1; dsimp only [E] at *; omega))
      frontier_ge := hs0_spec.1 ▸ hready.2
      edge_hosp := fun e he _ ↦ by rw [hospOffVal_zero] at he; omega
      head_eq := fun r ↦ by rw [hospOffVal_zero]; simpa [bucketList_zero] using hs0_spec.2.1 r.1 r.2
      next_eq := fun r i hi ↦ by rw [hospOffVal_zero] at hi; simp [bucketList_zero] at hi }
  -- ValidHistory for Pass 1 (`iterate bucketHospStep`).
  have hp1_vh := validHistory_pass1 I hw hs0_wf hB0
  have hp1_sp := pass1_spec I s hL hready.2
  set s1 := (Memory.spec 0).clientState s0 (iterate bucketHospStep ((m, n), E) n 0)
  have hB1 : BucketMem I E s1 := by
    have heq : s1 = (Memory.spec 0).clientState s (do
        hrlqFillRange ((headBase m n E, E), m)
        let _ ← iterate bucketHospStep ((m, n), E) n 0
        pure ()) := by
      simp only [client_simps, s0, s1]
    exact heq ▸ hp1_sp.1
  -- ValidHistory for Pass 2 (`iterate annotateResStep`).
  have hvh_p2 : ∀ rem r (t : Memory.State), r + rem = m → Memory.WellFormed w t →
      BucketMem I E t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate annotateResStep ((m, n), E) rem r)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro r t hsum hwf hBt
      have hr : r < m := by omega
      let rf : Fin m := ⟨r, hr⟩
      have hlo : t.mem (resOffBase n + r) = resOffVal I r := hBt.loaded.mem_resOff r (by omega)
      have hhi : t.mem (resOffBase n + r + 1) = resOffVal I (r + 1) := by
        simpa [Nat.add_assoc] using hBt.loaded.mem_resOff (r + 1) (by omega)
      have hdiff : resOffVal I (r + 1) - resOffVal I r = (I.resPref rf).length := by
        have h := resOffVal_succ I rf
        change resOffVal I (r + 1) = resOffVal I r + (I.resPref rf).length at h
        omega
      have hfr_t := hBt.frontier_ge
      -- ValidHistory for `writeRankStep` loop.
      have hvh_w : ∀ rem' idx (u : Memory.State),
          idx + rem' = (I.resPref rf).length → Memory.WellFormed w u → BucketMem I E u →
          (Memory.spec w).ValidHistory u
            ((Memory.spec w).clientHistory u
              (iterate writeRankStep (((m, n), E), resOffVal I r) rem' idx)) ∧
          Memory.WellFormed w ((Memory.spec 0).clientState u
            (iterate writeRankStep (((m, n), E), resOffVal I r) rem' idx)) ∧
          BucketMem I E ((Memory.spec 0).clientState u
            (iterate writeRankStep (((m, n), E), resOffVal I r) rem' idx)) := by
        intro rem'
        induction rem' with
        | zero => intro _ _ _ hwf' hBu; exact ⟨validHistory_pure _ _ _, hwf', hBu⟩
        | succ rem' ih' =>
          intro idx u hsum' hwf' hBu
          have hidx : idx < (I.resPref rf).length := by omega
          have hleE : resOffVal I r + idx < E := by
            have h1 := resOffVal_succ I rf
            have h2 := resOffVal_mono I (Nat.add_one_le_iff.2 hr) le_rfl
            rw [resOffVal_last] at h2; dsimp only [rf] at h1; omega
          have hh_val : u.mem (resAdjBase m n + resOffVal I r + idx) =
            ((I.resPref rf)[idx]'hidx).1 :=
            hBu.loaded.mem_resAdj rf idx hidx
          have hh_lt : u.mem (resAdjBase m n + resOffVal I r + idx) < n := by
            rw [hh_val]; exact ((I.resPref rf)[idx]'hidx).2
          have hfr_u := hBu.frontier_ge
          have hvh_s : (Memory.spec w).ValidHistory u
              ((Memory.spec w).clientHistory u (writeRankStep ((((m, n), E), resOffVal I r),
                idx))) := by
            have := hLay.2.1; have := hLay.2.2.2.2.2.2.1; have := hLay.2.2.2.2.2.2.2.1
            have := hLay.2.2.2.2.2.2.2.2
            unfold writeRankStep
            dsimp only [E] at *
            exact validHistory_read_bind (by omega)
              (validHistory_write_bind (by omega)
                (hw_ws.of_le (by omega))
                (validHistory_pure _ _ _))
          have hwf1 : Memory.WellFormed w ((Memory.spec 0).clientState u
              (writeRankStep ((((m, n), E), resOffVal I r), idx))) := by
            unfold writeRankStep; simp only [client_simps]
            exact hwf_upd hwf' (hw_ws.of_le (by have := hLay.2.2.2.2.2.2.2.2; omega))
          have hBu1 : BucketMem I E ((Memory.spec 0).clientState u
              (writeRankStep ((((m, n), E), resOffVal I r), idx))) := by
            have := hLay.2.2.1; have := hLay.2.2.2.1; have := hLay.2.2.2.2.1
            have := hLay.2.2.2.2.2.1
            unfold writeRankStep; simp only [client_simps]
            exact
              { loaded := hBu.loaded.of_agree_lt fun a ha ↦ Function.update_of_ne (by
                  dsimp only [E] at *; omega) _ _
                frontier_ge := hBu.frontier_ge
                edge_hosp := fun e he heE ↦ by
                  dsimp only
                  rw [Function.update_of_ne (by dsimp only [E] at *; omega)]
                  exact hBu.edge_hosp e he heE
                head_eq := fun r' ↦ by
                  dsimp only
                  rw [Function.update_of_ne (by dsimp only [E] at *; omega)]
                  exact hBu.head_eq r'
                next_eq := fun r' i hi ↦ by
                  dsimp only
                  rw [Function.update_of_ne (by
                    have hlt := bucketList_lt I r'.1 E _ (List.getElem_mem hi)
                    dsimp only [E] at *; omega)]
                  exact hBu.next_eq r' i hi }
          have hrec := ih' (idx + 1) _ (by omega) hwf1 hBu1
          simp only [iterate]
          have hres_w : (Memory.spec 0).clientResult u
              (writeRankStep ((((m, n), E), resOffVal I r), idx)) = idx + 1 := by
            unfold writeRankStep; simp only [client_simps]
          exact ⟨validHistory_bind_step hvh_s (by rw [hres_w]; exact hrec.1),
            by simp only [client_simps]; rw [hres_w]; exact hrec.2.1,
            by simp only [client_simps]; rw [hres_w]; exact hrec.2.2⟩
      -- ValidHistory for `readRankStep` while-loop.
      let bl := bucketList I r E
      have hbl_len : bl.length ≤ E := by
        have hsum_b := sum_length_bucketList I E le_rfl
        have hle := Finset.single_le_sum (f := fun r' : Fin m ↦ (bucketList I r'.1 E).length)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ rf)
        dsimp only [bl, rf] at hle ⊢
        omega
      have hvh_r : ∀ rem' i (u : Memory.State),
          i ≤ bl.length → bl.length - i ≤ rem' → Memory.WellFormed w u → BucketMem I E u →
          let cur := bl.getD i E
          (Memory.spec w).ValidHistory u
            ((Memory.spec w).clientHistory u
              (boundedWhile (fun (d : (ℕ × ℕ) × ℕ) cur ↦ cur < d.2) readRankStep ((m, n),
                E) rem' cur)) ∧
          Memory.WellFormed w ((Memory.spec 0).clientState u
            (boundedWhile (fun (d : (ℕ × ℕ) × ℕ) cur ↦ cur < d.2) readRankStep ((m, n),
              E) rem' cur)) ∧
          BucketMem I E ((Memory.spec 0).clientState u
            (boundedWhile (fun (d : (ℕ × ℕ) × ℕ) cur ↦ cur < d.2) readRankStep ((m, n),
              E) rem' cur)) := by
        intro rem'
        induction rem' with
        | zero => intro i u _ _ hwf' hBu; exact ⟨validHistory_pure _ _ _, hwf', hBu⟩
        | succ rem' ih' =>
          intro i u hi hrem' hwf' hBu
          by_cases hilt : i < bl.length
          · have hcur_eq : bl.getD i E = bl[i]'hilt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]; rfl
            let e := bl[i]'hilt
            have heE : e < E := bucketList_lt I r E e (List.getElem_mem hilt)
            have hh_lt : u.mem (edgeHospBase m n E + e) < n := by
              rw [hBu.edge_hosp e heE heE]; exact (exists_unique_hosp_of_edge I heE).choose.2
            have hfr_u := hBu.frontier_ge
            have hvh_s : (Memory.spec w).ValidHistory u
                ((Memory.spec w).clientHistory u (readRankStep (((m, n), E), e))) := by
              have := hLay.2.2.2.2.1; have := hLay.2.2.2.2.2.1
              have := hLay.2.2.2.2.2.2.1; have := hLay.2.2.2.2.2.2.2.1
              unfold readRankStep
              dsimp only [E] at *
              refine validHistory_read_bind (by omega) ?_
              refine validHistory_read_bind (by omega) ?_
              refine validHistory_write_bind (by omega) (hwf'.2 _) ?_
              exact validHistory_read (by dsimp only; omega)
            have hwf1 : Memory.WellFormed w
                ((Memory.spec 0).clientState u (readRankStep (((m, n), E), e))) := by
              unfold readRankStep; simp only [client_simps]
              exact hwf_upd hwf' (hwf'.2 _)
            have hBu1 : BucketMem I E
                ((Memory.spec 0).clientState u (readRankStep (((m, n), E), e))) := by
              have := hLay.2.2.1; have := hLay.2.2.2.1; have := hLay.2.2.2.2.1
              have := hLay.2.2.2.2.2.1; have := hLay.2.2.2.2.2.2.1
              unfold readRankStep; simp only [client_simps]
              exact
                { loaded := hBu.loaded.of_agree_lt fun a ha ↦ Function.update_of_ne (by
                    dsimp only [E] at *; omega) _ _
                  frontier_ge := hBu.frontier_ge
                  edge_hosp := fun e' he' heE' ↦ by
                    dsimp only
                    rw [Function.update_of_ne (by dsimp only [E] at *; omega)]
                    exact hBu.edge_hosp e' he' heE'
                  head_eq := fun r' ↦ by
                    dsimp only
                    rw [Function.update_of_ne (by dsimp only [E] at *; omega)]
                    exact hBu.head_eq r'
                  next_eq := fun r' j hj ↦ by
                    dsimp only
                    rw [Function.update_of_ne (by
                      have hlt := bucketList_lt I r'.1 E _ (List.getElem_mem hj)
                      dsimp only [E] at *
                      omega)]
                    exact hBu.next_eq r' j hj }
            have hres_s : (Memory.spec 0).clientResult u (readRankStep (((m, n), E), e)) =
              bl.getD (i + 1) E := by
              have := hLay.2.2.2.2.1; have := hLay.2.2.2.2.2.2.1
              unfold readRankStep; simp only [client_simps]
              rw [Function.update_of_ne (by dsimp only [E] at *; omega)]
              exact hBu.next_eq rf i hilt
            have hrec := ih' (i + 1) _ (by omega) (by omega) hwf1 hBu1
            dsimp only [e] at heE hvh_s hwf1 hBu1 hres_s hrec
            simp only [boundedWhile, hcur_eq, heE, ↓reduceIte]
            exact ⟨validHistory_bind_step hvh_s (by rw [hres_s]; exact hrec.1),
              by simp only [client_simps]; rw [hres_s]; exact hrec.2.1,
              by simp only [client_simps]; rw [hres_s]; exact hrec.2.2⟩
          · have hcur : bl.getD i E = E := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            simp only [boundedWhile, hcur, lt_self_iff_false, ↓reduceIte]
            exact ⟨validHistory_pure _ _ _, hwf', hBu⟩
      have hw_res := hvh_w (I.resPref rf).length 0 t (Nat.zero_add _) hwf hBt
      set t1 := (Memory.spec 0).clientState t
        (iterate writeRankStep (((m, n), E), resOffVal I r) (I.resPref rf).length 0)
      have hcur0 : t1.mem (headBase m n E + r) = bl.getD 0 E := by
        rw [hw_res.2.2.head_eq rf]
        dsimp only [bl, E, rf]
        cases hbl : bucketList I r I.edges.card <;> simp
      have hr_res := hvh_r E 0 t1 (Nat.zero_le _) (by omega) hw_res.2.1 hw_res.2.2
      have hvh_step : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (annotateResStep (((m, n), E), r))) := by
        have := hLay.1; have := hLay.2.2.2.1; have := hLay.2.2.2.2.2.2.1
        have := hLay.2.2.2.2.2.2.2.1
        unfold annotateResStep
        refine validHistory_read_bind
          (by dsimp only [E] at *; omega)
          (validHistory_read_bind
            (by dsimp only [E] at *; omega) ?_)
        simp only [hlo, hhi, hdiff]
        refine validHistory_bind_step hw_res.1 ?_
        have hfr_t1 := hw_res.2.2.frontier_ge
        refine validHistory_read_bind
          (by dsimp only [E, t1] at *; omega) ?_
        rw [hcur0]
        exact validHistory_bind_step hr_res.1 (validHistory_pure _ _ _)
      have hst_step : (Memory.spec 0).clientState t (annotateResStep (((m, n), E), r)) =
          (Memory.spec 0).clientState t1
            (boundedWhile (fun (d : (ℕ × ℕ) × ℕ) cur ↦ cur < d.2) readRankStep ((m, n),
              E) E (bl.getD 0 E)) := by
        unfold annotateResStep
        simp only [client_simps, hlo, hhi, hdiff, t1, hcur0]
      have hres_step : (Memory.spec 0).clientResult t (annotateResStep (((m, n), E), r)) =
        r + 1 := by
        unfold annotateResStep; simp only [client_simps]
      simp only [iterate]
      refine validHistory_bind_step hvh_step ?_
      rw [hres_step]
      exact ih (r + 1) _ (by omega) (hst_step ▸ hr_res.2.1) (hst_step ▸ hr_res.2.2)
  refine validHistory_bind_step hp1_vh.1 ?_
  exact validHistory_bind_step (hvh_p2 m 0 s1 (Nat.zero_add m) hp1_vh.2 hB1)
    (validHistory_pure _ _ _)

end Papers.arxiv_2110_15559

