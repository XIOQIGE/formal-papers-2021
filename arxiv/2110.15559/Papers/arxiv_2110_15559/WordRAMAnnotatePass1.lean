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

public import Papers.arxiv_2110_15559.WordRAMLayout

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Edge-Rank Annotation (`annotateProg`, Section 3.1)

Precomputes `edgeResRank[e] = I.resRank r (some h)` for every hospital-CSR edge `e = (r, h)` of an
`HRLQInstance m n` in `O(m + n + E)` Word-RAM instructions and `O(m + n + E)` linear workspace,
using a single linked-list bucket pass grouped by resident `r` followed by a per-resident lookup
through `rankBuf[0 .. n-1]`.

## Main definitions

- `Papers.arxiv_2110_15559.annotateProg`: `Memory.Prog Unit` computing `edgeResRank[0 .. E-1]`.
- `Papers.arxiv_2110_15559.Annotated`: memory invariant asserting `InputLoaded I s` and
  `s.mem (edgeResRankBase m n E + hospOffVal I h + j) = I.resRank ((I.hospPref h)[j]) (some h)`.

## Main results

- `Papers.arxiv_2110_15559.annotateProg_realizes`: exact-basis Word-RAM realization certificate.
- `Papers.arxiv_2110_15559.annotateProg_spec`: functional correctness and preservation of input.
- `Papers.arxiv_2110_15559.memoryCost_annotateProg_le`: `O(m + n + E)` memory-cost upper bound.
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

/-! ### 1. Program Definitions -/

/-- Insert hospital CSR edge `e` (of hospital `h`) at the head of resident `r`'s bucket. -/
@[expose] def bucketEdgeStep : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((m, n), E), h), e) => do
    let r ← Memory.read (hospAdjBase m n E + e)
    let prev ← Memory.read (headBase m n E + r)
    Memory.write (edgeHospBase m n E + e) h
    Memory.write (nextEdgeBase m n E + e) prev
    Memory.write (headBase m n E + r) e
    pure (e + 1)

/-- Scatter all hospital CSR edges of hospital `h` into resident buckets. -/
@[expose] def bucketHospStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((m, n), E), h) => do
    let lo ← Memory.read (hospOffBase m n E + h)
    let hi ← Memory.read (hospOffBase m n E + h + 1)
    let _ ← iterate bucketEdgeStep (((m, n), E), h) (hi - lo) lo
    pure (h + 1)


/-! ### 2. Bucket-List Invariant and Functional Specification -/

/-- Exact list of hospital-CSR edge indices `e < eLim` incident to resident `r`, in strictly
decreasing order of `e`. -/
@[expose] noncomputable def bucketList {m n : ℕ} (I : HRLQInstance m n) (r : ℕ) : ℕ → List ℕ
  | 0 => []
  | e + 1 =>
    if he : e < I.edges.card then
      if ((I.hospPref (exists_unique_hosp_of_edge I he).choose)[
          e - hospOffVal I (exists_unique_hosp_of_edge I he).choose.1]'(by
            have hh := (exists_unique_hosp_of_edge I he).choose_spec.1
            have := hospOffVal_succ I (exists_unique_hosp_of_edge I he).choose; omega)).1 = r then
        e :: bucketList I r e
      else bucketList I r e
    else bucketList I r e

/-- Internal helper `bucketList_lt` for the split verification module. -/
lemma bucketList_lt {m n : ℕ} (I : HRLQInstance m n) (r lim : ℕ) :
    ∀ x ∈ bucketList I r lim, x < lim := by
  induction lim with
  | zero => intro _ hx; simp [bucketList] at hx
  | succ k ih =>
    intro x hx
    unfold bucketList at hx
    split_ifs at hx
    · rcases List.mem_cons.1 hx with rfl | hmem
      · omega
      · exact Nat.lt_succ_of_lt (ih x hmem)
    · exact Nat.lt_succ_of_lt (ih x hx)
    · exact Nat.lt_succ_of_lt (ih x hx)

/-- Internal helper `mem_bucketList_iff` for the split verification module. -/
lemma mem_bucketList_iff {m n : ℕ} (I : HRLQInstance m n) {r lim : ℕ} (hlim : lim ≤ I.edges.card)
    {e : ℕ} :
    e ∈ bucketList I r lim ↔
      ∃ (he : e < lim),
        let heE : e < I.edges.card := lt_of_lt_of_le he hlim
        let h := (exists_unique_hosp_of_edge I heE).choose
        have hj : e - hospOffVal I h.1 < (I.hospPref h).length := by
          have hh : hospOffVal I h.1 ≤ e ∧ e < hospOffVal I (h.1 + 1) :=
            (exists_unique_hosp_of_edge I heE).choose_spec.1
          have := hospOffVal_succ I h; omega
        ((I.hospPref h)[e - hospOffVal I h.1]'hj).1 = r := by
  induction lim with
  | zero => simp [bucketList]
  | succ k ih =>
    have hk : k < I.edges.card := by omega
    unfold bucketList
    simp only [hk, ↓reduceDIte]
    split_ifs with hEq
    · rw [List.mem_cons, ih (by omega)]
      constructor
      · rintro (rfl | ⟨he_k, hmem⟩)
        · exact ⟨Nat.lt_succ_self e, hEq⟩
        · exact ⟨Nat.lt_succ_of_lt he_k, hmem⟩
      · rintro ⟨he_s, hmem⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 he_s with hlt | rfl
        · exact Or.inr ⟨hlt, hmem⟩
        · exact Or.inl rfl
    · rw [ih (by omega)]
      constructor
      · rintro ⟨he_k, hmem⟩
        exact ⟨Nat.lt_succ_of_lt he_k, hmem⟩
      · rintro ⟨he_s, hmem⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 he_s with hlt | rfl
        · exact ⟨hlt, hmem⟩
        · exact absurd hmem hEq

/-- Internal helper `bucketList_nodup` for the split verification module. -/
lemma bucketList_nodup {m n : ℕ} (I : HRLQInstance m n) (r lim : ℕ) :
    (bucketList I r lim).Nodup := by
  induction lim with
  | zero => simp [bucketList]
  | succ k ih =>
    unfold bucketList
    split_ifs
    · refine List.nodup_cons.2 ⟨fun hk ↦ ?_, ih⟩
      have := bucketList_lt I r k k hk
      omega
    · exact ih
    · exact ih

/-- Internal helper `sum_length_bucketList` for the split verification module. -/
lemma sum_length_bucketList {m n : ℕ} (I : HRLQInstance m n) :
    ∀ lim ≤ I.edges.card, (∑ r : Fin m, (bucketList I r.1 lim).length) = lim := by
  intro lim
  induction lim with
  | zero => intro _; simp [bucketList]
  | succ k ih =>
    intro hle
    have hk : k < I.edges.card := by omega
    let h := (exists_unique_hosp_of_edge I hk).choose
    have hh : hospOffVal I h.1 ≤ k ∧ k < hospOffVal I (h.1 + 1) :=
      (exists_unique_hosp_of_edge I hk).choose_spec.1
    have hj : k - hospOffVal I h.1 < (I.hospPref h).length := by
      have := hospOffVal_succ I h; omega
    let r₀ : Fin m := (I.hospPref h)[k - hospOffVal I h.1]'hj
    have hstep : ∀ r : Fin m,
        (bucketList I r.1 (k + 1)).length =
          (bucketList I r.1 k).length + if r = r₀ then 1 else 0 := by
      intro r
      conv_lhs => unfold bucketList
      simp only [hk, ↓reduceDIte]
      change (if r₀.1 = r.1 then k :: bucketList I r.1 k else bucketList I r.1 k).length = _
      by_cases hr : r = r₀
      · subst hr
        simp
      · have hne : r₀.1 ≠ r.1 := fun hEq ↦ hr (Fin.ext hEq.symm)
        simp [hr, hne]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ih (by omega)]

/-- Linked-list bucket memory invariant after inserting edges `0 .. eLim - 1`. -/
structure BucketMem {m n : ℕ} (I : HRLQInstance m n) (eLim : ℕ) (s : Memory.State)
  : Prop where
  /-- Input region is intact. -/
  loaded : InputLoaded I s
  /-- Frontier is preserved. -/
  frontier_ge : hrlqWorkspace m n I.edges.card ≤ s.frontier
  /-- For every `e < eLim`, `edgeHosp[e]` holds the unique hospital owning edge `e`. -/
  edge_hosp : ∀ e, e < eLim → ∀ (heE : e < I.edges.card),
    s.mem (edgeHospBase m n I.edges.card + e) = (exists_unique_hosp_of_edge I heE).choose.1
  /-- For every `r < m`, `head[r]` holds `headD` of `bucketList I r eLim` (default `E`). -/
  head_eq : ∀ r : Fin m,
    s.mem (headBase m n I.edges.card + r.1) = (bucketList I r.1 eLim).headD I.edges.card
  /-- For every `r < m`, following `nextEdge` from `head[r]` walks `bucketList I r eLim`. -/
  next_eq : ∀ r : Fin m, ∀ i (hi : i < (bucketList I r.1 eLim).length),
    s.mem (nextEdgeBase m n I.edges.card + (bucketList I r.1 eLim)[i]'hi) =
      (bucketList I r.1 eLim).getD (i + 1) I.edges.card


/-- `bucketList` on prefix length `0` is empty. -/
theorem bucketList_zero {m n : ℕ} (I : HRLQInstance m n) (r : ℕ) :
    bucketList I r 0 = [] := rfl

/-- Internal helper `choose_hosp_of_slice` for the split verification module. -/
lemma choose_hosp_of_slice {m n : ℕ} (I : HRLQInstance m n) (h : Fin n) (j : ℕ)
    (hj : j < (I.hospPref h).length) :
    have heE : hospOffVal I h.1 + j < I.edges.card := by
      have h1 := hospOffVal_succ I h
      have h2 := hospOffVal_mono I (Nat.add_one_le_iff.2 h.2) le_rfl
      rw [hospOffVal_last] at h2; omega
    (exists_unique_hosp_of_edge I heE).choose = h := by
  intro heE
  have h1 := hospOffVal_succ I h
  exact (exists_unique_hosp_of_edge I heE).choose_spec.2 h ⟨Nat.le_add_right _ _, by omega⟩ |>.symm

/-- Internal helper `bucketEdgeStep_spec` for the split verification module. -/
lemma bucketEdgeStep_spec {m n : ℕ} (I : HRLQInstance m n) (h : Fin n) (j : ℕ)
    (hj : j < (I.hospPref h).length) (s : Memory.State)
    (hB : BucketMem I (hospOffVal I h.1 + j) s) :
    let E := I.edges.card
    let e := hospOffVal I h.1 + j
    let res := (Memory.spec 0).clientResult s (bucketEdgeStep ((((m, n), E), h.1), e))
    let s' := (Memory.spec 0).clientState s (bucketEdgeStep ((((m, n), E), h.1), e))
    res = e + 1 ∧
    s'.frontier = s.frontier ∧
    BucketMem I (e + 1) s' ∧
    (∀ a, (a < headBase m n E ∨ rankBufBase m n E ≤ a) → s'.mem a = s.mem a) := by
  let E := I.edges.card
  obtain ⟨_h_ro, _h_ra, _h_ho, _h_ha, _h_in, _h_hd, _h_ne, _h_eh, _h_rb, _h_er, _h_de,
    _h_dws, _h_ws⟩ := hrlqAnnotateLayout m n I.edges.card
  let e := hospOffVal I h.1 + j
  have heE : e < E := by
    have h1 := hospOffVal_succ I h
    have h2 := hospOffVal_mono I (Nat.add_one_le_iff.2 h.2) le_rfl
    rw [hospOffVal_last] at h2; omega
  have hch : (exists_unique_hosp_of_edge I heE).choose = h := choose_hosp_of_slice I h j hj
  let r₀ : Fin m := (I.hospPref h)[j]'hj
  have hread_r : s.mem (hospAdjBase m n I.edges.card + (hospOffVal I h.1 + j)) = r₀.1 := by
    simpa [r₀, Nat.add_assoc] using hB.loaded.mem_hospAdj h j hj
  have hread_prev : s.mem (headBase m n I.edges.card + r₀.1) =
      (bucketList I r₀.1 (hospOffVal I h.1 + j)).headD I.edges.card :=
    hB.head_eq r₀
  dsimp only
  unfold bucketEdgeStep
  simp only [client_simps, hread_r, hread_prev]
  have hpres : ∀ a, (a < headBase m n I.edges.card ∨ rankBufBase m n I.edges.card ≤ a) →
      (Function.update
        (Function.update
          (Function.update s.mem (edgeHospBase m n I.edges.card + (hospOffVal I h.1 + j)) h.1)
          (nextEdgeBase m n I.edges.card + (hospOffVal I h.1 + j))
          ((bucketList I r₀.1 (hospOffVal I h.1 + j)).headD I.edges.card))
        (headBase m n I.edges.card + r₀.1) (hospOffVal I h.1 + j)) a =
      s.mem a := by
    intro a ha
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  refine ⟨trivial, trivial, ?_, hpres⟩
  have hloaded' : InputLoaded I
      ⟨Function.update
        (Function.update
          (Function.update s.mem (edgeHospBase m n I.edges.card + (hospOffVal I h.1 + j)) h.1)
          (nextEdgeBase m n I.edges.card + (hospOffVal I h.1 + j))
          ((bucketList I r₀.1 (hospOffVal I h.1 + j)).headD I.edges.card))
        (headBase m n I.edges.card + r₀.1) (hospOffVal I h.1 + j),
       s.frontier⟩ :=
    hB.loaded.of_agree_lt fun a ha ↦ hpres a (Or.inl (by omega))
  have hbl_eq : ∀ r : Fin m,
      bucketList I r.1 (hospOffVal I h.1 + j + 1) =
        if r = r₀ then (hospOffVal I h.1 + j) :: bucketList I r.1 (hospOffVal I h.1 + j)
        else bucketList I r.1 (hospOffVal I h.1 + j) := by
    intro r
    conv_lhs => unfold bucketList
    have heE' : hospOffVal I h.1 + j < I.edges.card := heE
    simp only [heE', ↓reduceDIte]
    have hval_aux : ∀ (h' : Fin n) (_ : h = h')
        (hj' : hospOffVal I h.1 + j - hospOffVal I h'.1 < (I.hospPref h').length),
        ((I.hospPref h')[hospOffVal I h.1 + j - hospOffVal I h'.1]'hj').1 = r₀.1 := by
      rintro _ rfl hj'
      have hsub : hospOffVal I h.1 + j - hospOffVal I h.1 = j := by omega
      simp only [r₀, hsub]
    have hval := hval_aux (exists_unique_hosp_of_edge I heE').choose hch.symm (by
      have hh := (exists_unique_hosp_of_edge I heE').choose_spec.1
      have := hospOffVal_succ I (exists_unique_hosp_of_edge I heE').choose; omega)
    rw [hval]
    by_cases hr : r = r₀
    · subst hr; simp
    · have hne : r₀.1 ≠ r.1 := fun hEq ↦ hr (Fin.ext hEq.symm)
      simp [hr, hne]
  refine
    { loaded := hloaded'
      frontier_ge := hB.frontier_ge
      edge_hosp := fun e' he' heE' ↦ ?_
      head_eq := fun r ↦ ?_
      next_eq := fun r i hi ↦ ?_ }
  · dsimp only
    rw [Function.update_of_ne (by
        omega),
      Function.update_of_ne (by
        omega)]
    by_cases hEq : e' = e
    · subst hEq
      rw [Function.update_self, hch]
    · rw [Function.update_of_ne (by omega)]
      exact hB.edge_hosp e' (by omega) heE'
  · dsimp only
    rw [hbl_eq r]
    by_cases hr : r = r₀
    · subst hr; simp
    · have hne : r.1 ≠ r₀.1 := fun hEq ↦ hr (Fin.ext hEq)
      simp only [hr, ↓reduceIte]
      rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by omega),
        Function.update_of_ne (by
          omega)]
      exact hB.head_eq r
  · dsimp only
    simp only [hbl_eq r] at hi ⊢
    by_cases hr : r = r₀
    · subst hr
      simp only [↓reduceIte] at hi ⊢
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getD_cons_succ]
        rw [Function.update_of_ne (by omega),
          Function.update_self]
        cases hbl : bucketList I r₀.1 e <;> simp
      | succ i' =>
        simp only [List.getElem_cons_succ, List.getD_cons_succ]
        have hlt_e : (bucketList I r₀.1 (hospOffVal I h.1 + j))[i']'(Nat.lt_of_succ_lt_succ hi) <
            hospOffVal I h.1 + j :=
          bucketList_lt I r₀.1 (hospOffVal I h.1 + j) _ (List.getElem_mem _)
        rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by omega),
          Function.update_of_ne (by
            omega)]
        exact hB.next_eq r₀ i' (Nat.lt_of_succ_lt_succ hi)
    · simp only [hr, ↓reduceIte] at hi ⊢
      have hlt_e : (bucketList I r.1 (hospOffVal I h.1 + j))[i]'hi < hospOffVal I h.1 + j :=
        bucketList_lt I r.1 (hospOffVal I h.1 + j) _ (List.getElem_mem _)
      rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by omega),
        Function.update_of_ne (by
          omega)]
      exact hB.next_eq r i hi

/-- Internal helper `pass1_spec` for the split verification module. -/
lemma pass1_spec {m n : ℕ} (I : HRLQInstance m n) (s : Memory.State)
    (hL : InputLoaded I s) (hfr : hrlqWorkspace m n I.edges.card ≤ s.frontier) :
    let E := I.edges.card
    let p1 : Memory.Prog Unit := do
      hrlqFillRange ((headBase m n E, E), m)
      let _ ← iterate bucketHospStep ((m, n), E) n 0
      pure ()
    let s' := (Memory.spec 0).clientState s p1
    BucketMem I E s' ∧
    s'.frontier = s.frontier ∧
    memoryCost p1 s ≤ m + 2 * n + 5 * E ∧
    (∀ a, (a < headBase m n E ∨ rankBufBase m n E ≤ a) → s'.mem a = s.mem a) := by
  set E := I.edges.card
  obtain ⟨_h_ro, _h_ra, _h_ho, _h_ha, _h_in, _h_hd, _h_ne, _h_eh, _h_rb, _h_er, _h_de,
    _h_dws, _h_ws⟩ := hrlqAnnotateLayout m n E
  obtain ⟨hfr0, hfill0, hpres0⟩ := hrlqFillRange_spec (headBase m n E) E m s
  set s0 := (Memory.spec 0).clientState s (hrlqFillRange ((headBase m n E, E), m))
  have hB0 : BucketMem I (hospOffVal I 0) s0 :=
    { loaded := hL.of_agree_lt fun a ha ↦
        hpres0 a (Or.inl (by omega))
      frontier_ge := hfr0 ▸ hfr
      edge_hosp := fun e he _ ↦ by rw [hospOffVal_zero] at he; omega
      head_eq := fun r ↦ by rw [hospOffVal_zero]; simpa [bucketList] using hfill0 r.1 r.2
      next_eq := fun r i hi ↦ by rw [hospOffVal_zero] at hi; simp [bucketList] at hi }
  -- Invariant over `h = 0 .. n`.
  have hinv := iterate_invariant_of bucketHospStep ((m, n), E)
    (fun rem (h : ℕ) t ↦ h + rem = n ∧ t.frontier = s.frontier ∧
      BucketMem I (hospOffVal I h) t ∧
      (∀ a, (a < headBase m n E ∨ rankBufBase m n E ≤ a) → t.mem a = s.mem a))
    (fun rem h t ⟨hsum, htfr, hBh, hprest⟩ ↦ by
      have hh : h < n := by omega
      let hf : Fin n := ⟨h, hh⟩
      have hsucc : hospOffVal I (h + 1) = hospOffVal I h + (I.hospPref hf).length :=
        hospOffVal_succ I hf
      have hlo : t.mem (hospOffBase m n E + h) = hospOffVal I h :=
        hBh.loaded.mem_hospOff h (by omega)
      have hhi : t.mem (hospOffBase m n E + h + 1) = hospOffVal I (h + 1) := by
        simpa [Nat.add_assoc] using hBh.loaded.mem_hospOff (h + 1) (by omega)
      have hinner := iterate_invariant_of bucketEdgeStep (((m, n), E), h)
        (fun rem' (e : ℕ) u ↦ e + rem' = hospOffVal I (h + 1) ∧ hospOffVal I h ≤ e ∧
          u.frontier = s.frontier ∧ BucketMem I e u ∧
          (∀ a, (a < headBase m n E ∨ rankBufBase m n E ≤ a) → u.mem a = s.mem a))
        (fun rem' e u ⟨hsum', hge', hufr, hBu, hpresu⟩ ↦ by
          have hj : e - hospOffVal I h < (I.hospPref hf).length := by omega
          have he_eq : hospOffVal I h + (e - hospOffVal I h) = e := by omega
          have hstep := bucketEdgeStep_spec I hf (e - hospOffVal I h) hj u (by rwa [he_eq])
          dsimp only [hf] at hstep
          rw [he_eq] at hstep
          exact ⟨by rw [hstep.1]; omega, by rw [hstep.1]; omega, hstep.2.1.trans hufr,
            hstep.2.2.1, fun a ha ↦ (hstep.2.2.2 a ha).trans (hpresu a ha)⟩)
        (n := hospOffVal I (h + 1) - hospOffVal I h) (a := hospOffVal I h) (s := t)
        ⟨by omega, le_rfl, htfr, hBh, hprest⟩
      unfold bucketHospStep
      simp only [client_simps, hlo, hhi]
      exact ⟨by omega, hinner.2.2.1, by simpa [show hospOffVal I (h + 1) = _ from rfl] using
        (show BucketMem I (hospOffVal I (h + 1)) _ by
          have heq : (Memory.spec 0).clientResult t
              (iterate bucketEdgeStep (((m, n), E), h) (hospOffVal I (h + 1) - hospOffVal I h)
                (hospOffVal I h)) = hospOffVal I (h + 1) := by omega
          simpa [heq] using hinner.2.2.2.1),
        hinner.2.2.2.2⟩)
    (n := n) (a := 0) (s := s0)
    ⟨Nat.zero_add n, hfr0, hB0, fun a ha ↦ hpres0 a (by
      omega)⟩
  -- Cost bound for Pass 1.
  have hcost_loop : ∀ rem h (t : Memory.State), h + rem = n → BucketMem I (hospOffVal I h) t →
      memoryCost (iterate bucketHospStep ((m, n), E) rem h) t ≤
        2 * rem + 5 * (E - hospOffVal I h) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _; simp [iterate]
    | succ rem ih =>
      intro h t hsum hBt
      have hh : h < n := by omega
      let hf : Fin n := ⟨h, hh⟩
      have hsucc : hospOffVal I (h + 1) = hospOffVal I h + (I.hospPref hf).length :=
        hospOffVal_succ I hf
      have hlo : t.mem (hospOffBase m n E + h) = hospOffVal I h :=
        hBt.loaded.mem_hospOff h (by omega)
      have hhi : t.mem (hospOffBase m n E + h + 1) = hospOffVal I (h + 1) := by
        simpa [Nat.add_assoc] using hBt.loaded.mem_hospOff (h + 1) (by omega)
      have hstep_cost : memoryCost (bucketHospStep (((m, n), E), h)) t ≤
          2 + 5 * (hospOffVal I (h + 1) - hospOffVal I h) := by
        unfold bucketHospStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_pure, Nat.add_zero, hlo, hhi]
        have hit := memoryCost_iterate_le_of bucketEdgeStep 5 (((m, n), E), h)
          (fun _ u ↦ by
            unfold bucketEdgeStep
            exact le_trans (memoryCost_bind_le (memoryCost_read _ u).le fun _ u1 ↦
              memoryCost_bind_le (memoryCost_read _ u1).le fun _ u2 ↦
                memoryCost_bind_le (memoryCost_write _ _ u2).le fun _ u3 ↦
                  memoryCost_bind_le (memoryCost_write _ _ u3).le fun _ u4 ↦
                    memoryCost_bind_le (memoryCost_write _ _ u4).le fun _ u5 ↦
                      (memoryCost_pure _ u5).le) (by decide))
          (hospOffVal I (h + 1) - hospOffVal I h) (hospOffVal I h) t
        omega
      -- Advance `BucketMem` by one hospital step to apply `ih`.
      have hnext := iterate_invariant_of bucketEdgeStep (((m, n), E), h)
        (fun rem' (e : ℕ) u ↦ e + rem' = hospOffVal I (h + 1) ∧ hospOffVal I h ≤ e ∧
          BucketMem I e u)
        (fun rem' e u ⟨hsum', hge', hBu⟩ ↦ by
          have hj : e - hospOffVal I h < (I.hospPref hf).length := by omega
          have he_eq : hospOffVal I h + (e - hospOffVal I h) = e := by omega
          have hst := bucketEdgeStep_spec I hf (e - hospOffVal I h) hj u (by rwa [he_eq])
          dsimp only [hf] at hst
          rw [he_eq] at hst
          exact ⟨by rw [hst.1]; omega, by rw [hst.1]; omega, hst.2.2.1⟩)
        (n := hospOffVal I (h + 1) - hospOffVal I h) (a := hospOffVal I h) (s := t)
        ⟨by omega, le_rfl, hBt⟩
      have hBt1 : BucketMem I (hospOffVal I (h + 1))
          ((Memory.spec 0).clientState t (bucketHospStep (((m, n), E), h))) := by
        unfold bucketHospStep
        simp only [client_simps, hlo, hhi]
        have heq : (Memory.spec 0).clientResult t
            (iterate bucketEdgeStep (((m, n), E), h) (hospOffVal I (h + 1) - hospOffVal I h)
              (hospOffVal I h)) = hospOffVal I (h + 1) := by omega
        simpa [heq] using hnext.2.2
      have hres1 : (Memory.spec 0).clientResult t (bucketHospStep (((m, n), E), h)) = h + 1 := by
        unfold bucketHospStep; simp only [client_simps]
      simp only [iterate]
      rw [memoryCost_bind', hres1]
      have hih := ih (h + 1) _ (by omega) hBt1
      have hle2 := hospOffVal_mono I (Nat.add_one_le_iff.2 hh) le_rfl
      rw [hospOffVal_last] at hle2
      omega
  have hcost_p1 : memoryCost (do
      hrlqFillRange ((headBase m n E, E), m)
      let _ ← iterate bucketHospStep ((m, n), E) n 0
      pure ()) s ≤ m + 2 * n + 5 * E := by
    rw [memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have h1 := memoryCost_hrlqFillRange_le ((headBase m n E, E), m) s
    have h2 := hcost_loop n 0 s0 (Nat.zero_add n) hB0
    rw [hospOffVal_zero] at h2
    dsimp only [s0] at h1 h2
    omega
  have hres_n : (Memory.spec 0).clientResult s0 (iterate bucketHospStep ((m, n), E) n 0) = n := by
    have := hinv.1; omega
  refine ⟨?_, ?_, hcost_p1, ?_⟩
  · have hb := hinv.2.2.1
    rw [hres_n, hospOffVal_last] at hb
    simpa [client_simps, s0] using hb
  · simpa [client_simps, s0] using hinv.2.1
  · intro a ha
    simpa [client_simps, s0] using hinv.2.2.2 a ha


private theorem bucketEdgeStep_realizes :
    Realizes .exact bucketEdgeStep (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let m := d.1.1.1.1; let n := d.1.1.1.2; let E := d.1.1.2; let e := d.2
        Fits w (hrlqWorkspace m n E) ∧ e < E ∧ s.mem (hospAdjBase m n E + e) < m)
      (fun _ _ ↦ 0) := by
  unfold bucketEdgeStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨m, n⟩, E⟩, _h⟩, e⟩
    dsimp only at h ⊢
    obtain ⟨hw, he, hr⟩ := h
    obtain ⟨_h_ro, _h_ra, _h_ho, _h_ha, _h_in, _h_hd, _h_ne, _h_eh, _h_rb, _h_er, _h_de,
      _h_dws, _h_ws⟩ := hrlqAnnotateLayout m n E
    first | omega | (apply hw.of_le; omega)

/-- Exact-basis Word-RAM realization certificate for `bucketHospStep`. -/
theorem bucketHospStep_realizes :
    Realizes .exact bucketHospStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let m := d.1.1.1; let n := d.1.1.2; let E := d.1.2; let h := d.2
        Fits w (hrlqWorkspace m n E) ∧ h < n ∧
        s.mem (hospOffBase m n E + h) ≤ s.mem (hospOffBase m n E + h + 1) ∧
        s.mem (hospOffBase m n E + h + 1) ≤ E ∧
        ∀ e, s.mem (hospOffBase m n E + h) ≤ e → e < s.mem (hospOffBase m n E + h + 1) →
          s.mem (hospAdjBase m n E + e) < m)
      (fun _ _ ↦ 0) := by
  unfold bucketHospStep
  realize [bucketEdgeStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨m, n⟩, E⟩, h'⟩
    dsimp only at h ⊢
    obtain ⟨hw, hh, hlo_hi, hhi_E, hres_lt⟩ := h
    obtain ⟨_h_ro, _h_ra, _h_ho, _h_ha, _h_in, _h_hd, _h_ne, _h_eh, _h_rb, _h_er, _h_de,
    _h_dws, _h_ws⟩ := hrlqAnnotateLayout m n E
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · exact hw.of_le (by omega)
  · exact hlo_hi
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem e u ↦ e + rem = s.mem (hospOffBase m n E + h' + 1) ∧
        s.mem (hospOffBase m n E + h') ≤ e ∧
        ∀ e' < E, u.mem (hospAdjBase m n E + e') = s.mem (hospAdjBase m n E + e'))
      ?_ ?_
    · intro rem e u ⟨hsum, hge, hadj⟩
      have heE : e < E := by omega
      have hr : u.mem (hospAdjBase m n E + e) < m := by
        rw [hadj e heE]; exact hres_lt e hge (by omega)
      refine ⟨⟨hw, heE, hr⟩, ?_, ?_, ?_⟩
      · dsimp only [bucketEdgeStep]; simp only [client_simps]; omega
      · dsimp only [bucketEdgeStep]; simp only [client_simps]; omega
      · intro e' he'
        dsimp only [bucketEdgeStep]; simp only [client_simps]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hadj e' he'
    · exact ⟨by omega, le_rfl, fun _ _ ↦ rfl⟩
  · exact hw.of_le (by omega)


/-- Iteration safety of `iterate bucketHospStep` for `annotateProg_realizes`. -/
theorem pass1_iter_safe {w : ℕ} {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hw : Fits w (hrlqWorkspace d.1.1 d.1.2 d.2))
    (hhoff : ∀ h < d.1.2, s.mem (hospOffBase d.1.1 d.1.2 d.2 + h) ≤
      s.mem (hospOffBase d.1.1 d.1.2 d.2 + h + 1) ∧
      s.mem (hospOffBase d.1.1 d.1.2 d.2 + h + 1) ≤ d.2)
    (hhadj : ∀ e < d.2, s.mem (hospAdjBase d.1.1 d.1.2 d.2 + e) < d.1.1) :
    iterationSafe bucketHospStep
      (fun w d s ↦
        let m := d.1.1.1; let n := d.1.1.2; let E := d.1.2; let h := d.2
        Fits w (hrlqWorkspace m n E) ∧ h < n ∧
        s.mem (hospOffBase m n E + h) ≤ s.mem (hospOffBase m n E + h + 1) ∧
        s.mem (hospOffBase m n E + h + 1) ≤ E ∧
        (∀ e, s.mem (hospOffBase m n E + h) ≤ e → e < s.mem (hospOffBase m n E + h + 1) →
          s.mem (hospAdjBase m n E + e) < m))
      w d d.1.2 0
      ((Memory.spec 0).clientState s (hrlqFillRange ((headBase d.1.1 d.1.2 d.2, d.2), d.1.1))) := by
  rcases d with ⟨⟨m, n⟩, E⟩
  dsimp only at hw hhoff hhadj ⊢
  obtain ⟨_h_ro, _h_ra, _h_ho, _h_ha, _h_in, _h_hd, _h_ne, _h_eh, _h_rb, _h_er, _h_de,
    _h_dws, _h_ws⟩ := hrlqAnnotateLayout m n E
  obtain ⟨_, hfill, hpres0⟩ := hrlqFillRange_spec (headBase m n E) E m s
  refine iterationSafe_of_stepInv bucketHospStep _ w ((m, n), E)
    (fun rem h t ↦ h + rem = n ∧
      ∀ a < inputEnd m n E, t.mem a = s.mem a)
    (fun rem h t ⟨hsum, hpres_in⟩ ↦ by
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
        by unfold bucketHospStep; simp only [client_simps]; omega, ?_⟩
      intro a ha
      unfold bucketHospStep; simp only [client_simps]
      have hinner := iterate_invariant_of bucketEdgeStep (((m, n), E), h)
        (fun _ _ u ↦ u.mem a = t.mem a)
        (fun _ _ u hu ↦ by
          unfold bucketEdgeStep; simp only [client_simps]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hu)
        (n := t.mem (hospOffBase m n E + h + 1) - t.mem (hospOffBase m n E + h))
        (a := t.mem (hospOffBase m n E + h)) (s := t) rfl
      exact hinner.trans (hpres_in a ha))
    ⟨Nat.zero_add _, fun a ha ↦ hpres0 a (Or.inl (by omega))⟩

/-- After Pass 1, input addresses `< inputEnd` are preserved and all resident buckets are acyclic
with valid hospital indices. -/
theorem pass1_acyclic_inv {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hhoff0 : s.mem (hospOffBase d.1.1 d.1.2 d.2) = 0)
    (hhoffn : s.mem (hospOffBase d.1.1 d.1.2 d.2 + d.1.2) = d.2)
    (hhoff : ∀ h < d.1.2, s.mem (hospOffBase d.1.1 d.1.2 d.2 + h) ≤
      s.mem (hospOffBase d.1.1 d.1.2 d.2 + h + 1) ∧
      s.mem (hospOffBase d.1.1 d.1.2 d.2 + h + 1) ≤ d.2)
    (hhadj : ∀ e < d.2, s.mem (hospAdjBase d.1.1 d.1.2 d.2 + e) < d.1.1) :
    let s0 := (Memory.spec 0).clientState s (hrlqFillRange ((headBase d.1.1 d.1.2 d.2, d.2), d.1.1))
    let s1 := (Memory.spec 0).clientState s0 (iterate bucketHospStep d d.1.2 0)
    (∀ a < inputEnd d.1.1 d.1.2 d.2, s1.mem a = s.mem a) ∧
    (∀ r < d.1.1, s1.mem (headBase d.1.1 d.1.2 d.2 + r) ≤ d.2) ∧
    (∀ e < d.2, s1.mem (edgeHospBase d.1.1 d.1.2 d.2 + e) < d.1.2 ∧
      (s1.mem (nextEdgeBase d.1.1 d.1.2 d.2 + e) = d.2 ∨
       s1.mem (nextEdgeBase d.1.1 d.1.2 d.2 + e) < e)) := by
  rcases d with ⟨⟨m, n⟩, E⟩
  dsimp only at hhoff0 hhoffn hhoff hhadj ⊢
  obtain ⟨_h_ro, _h_ra, _h_ho, _h_ha, _h_in, _h_hd, _h_ne, _h_eh, _h_rb, _h_er, _h_de,
    _h_dws, _h_ws⟩ := hrlqAnnotateLayout m n E
  obtain ⟨_, hfill, hpres0⟩ := hrlqFillRange_spec (headBase m n E) E m s
  set s0 := (Memory.spec 0).clientState s (hrlqFillRange ((headBase m n E, E), m))
  have hp1_inv := iterate_invariant_of bucketHospStep ((m, n), E)
    (fun rem (h : ℕ) t ↦ h + rem = n ∧
      (∀ a < inputEnd m n E, t.mem a = s.mem a) ∧
      (∀ r < m, t.mem (headBase m n E + r) = E ∨
        (h < n ∧ t.mem (headBase m n E + r) < s.mem (hospOffBase m n E + h)) ∨
        (h = n ∧ t.mem (headBase m n E + r) < E)) ∧
      (∀ e < E,
        (∃ h' < h, s.mem (hospOffBase m n E + h') ≤ e ∧
          e < s.mem (hospOffBase m n E + h' + 1)) →
        t.mem (edgeHospBase m n E + e) < n ∧
        (t.mem (nextEdgeBase m n E + e) = E ∨
         t.mem (nextEdgeBase m n E + e) < e)))
    (fun rem h t ⟨hsum, hpres_in, hhead_inv, hnode_inv⟩ ↦ by
      have hh : h < n := by omega
      have hlo_eq : t.mem (hospOffBase m n E + h) = s.mem (hospOffBase m n E + h) :=
        hpres_in _ (by omega)
      have hhi_eq : t.mem (hospOffBase m n E + h + 1) = s.mem (hospOffBase m n E + h + 1) :=
        hpres_in _ (by omega)
      have h1 := hhoff h hh
      have hhead_lt_lo : ∀ r < m, t.mem (headBase m n E + r) = E ∨
          t.mem (headBase m n E + r) < s.mem (hospOffBase m n E + h) := by
        intro r hr
        rcases hhead_inv r hr with hE | ⟨_, hlt⟩ | ⟨heq, _⟩
        · exact Or.inl hE
        · exact Or.inr hlt
        · omega
      have hinner := iterate_invariant_of bucketEdgeStep (((m, n), E), h)
        (fun rem' e u ↦ e + rem' = s.mem (hospOffBase m n E + h + 1) ∧
          s.mem (hospOffBase m n E + h) ≤ e ∧
          (∀ a < inputEnd m n E, u.mem a = s.mem a) ∧
          (∀ r < m, u.mem (headBase m n E + r) = E ∨ u.mem (headBase m n E + r) < e) ∧
          (∀ e' < E,
            ((∃ h' < h, s.mem (hospOffBase m n E + h') ≤ e' ∧
              e' < s.mem (hospOffBase m n E + h' + 1)) ∨
             (s.mem (hospOffBase m n E + h) ≤ e' ∧ e' < e)) →
            u.mem (edgeHospBase m n E + e') < n ∧
            (u.mem (nextEdgeBase m n E + e') = E ∨
             u.mem (nextEdgeBase m n E + e') < e')))
        (fun rem' e u ⟨hsum', hge', hpin', hhd', hnd'⟩ ↦ by
          have heE : e < E := by omega
          have hr_lt : u.mem (hospAdjBase m n E + e) < m := by
            rw [hpin' _ (by omega)]; exact hhadj e heE
          have hprev_lt := hhd' _ hr_lt
          unfold bucketEdgeStep; simp only [client_simps]
          refine ⟨by omega, by omega, fun a ha ↦ ?_, fun r hr ↦ ?_, fun e' he' hcond' ↦ ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
            exact hpin' a ha
          · by_cases hEq : r = u.mem (hospAdjBase m n E + e)
            · subst hEq; simp
            · rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by omega),
                Function.update_of_ne (by
                  omega)]
              rcases hhd' r hr with hE | hlt
              · exact Or.inl hE
              · exact Or.inr (by omega)
          · by_cases hEq : e' = e
            · subst hEq
              rw [Function.update_of_ne (by
                  omega),
                Function.update_of_ne (by
                  omega),
                Function.update_self,
                Function.update_of_ne (by omega),
                Function.update_self]
              exact ⟨hh, hprev_lt⟩
            · rw [Function.update_of_ne (by
                  omega),
                Function.update_of_ne (by
                  omega),
                Function.update_of_ne (by omega),
                Function.update_of_ne (by omega),
                Function.update_of_ne (by omega),
                Function.update_of_ne (by
                  omega)]
              refine hnd' e' he' ?_
              rcases hcond' with h1 | ⟨hlo', hhi'⟩
              · exact Or.inl h1
              · exact Or.inr ⟨hlo', by omega⟩)
        (n := s.mem (hospOffBase m n E + h + 1) - s.mem (hospOffBase m n E + h))
        (a := s.mem (hospOffBase m n E + h)) (s := t)
        ⟨by omega, le_rfl, hpres_in, hhead_lt_lo, fun e' he' hc ↦ by
          rcases hc with h1 | ⟨hlo', hhi'⟩
          · exact hnode_inv e' he' h1
          · omega⟩
      unfold bucketHospStep; simp only [client_simps, hlo_eq, hhi_eq]
      have he_end : (Memory.spec 0).clientResult t
          (iterate bucketEdgeStep (((m, n), E), h)
            (s.mem (hospOffBase m n E + h + 1) - s.mem (hospOffBase m n E + h))
            (s.mem (hospOffBase m n E + h))) =
          s.mem (hospOffBase m n E + h + 1) := by omega
      refine ⟨by omega, hinner.2.2.1, fun r hr ↦ ?_, fun e' he' ⟨h', hh', hlo', hhi'⟩ ↦ ?_⟩
      · have hhr := hinner.2.2.2.1 r hr
        rw [he_end] at hhr
        rcases hhr with hE | hlt
        · exact Or.inl hE
        · by_cases hlast : h + 1 = n
          · exact Or.inr (Or.inr ⟨hlast, lt_of_lt_of_le hlt h1.2⟩)
          · exact Or.inr (Or.inl ⟨by omega, hlt⟩)
      · refine hinner.2.2.2.2 e' he' ?_
        rw [he_end]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hh' with hlt' | rfl
        · exact Or.inl ⟨h', hlt', hlo', hhi'⟩
        · exact Or.inr ⟨hlo', hhi'⟩)
    (n := n) (a := 0) (s := s0)
    ⟨Nat.zero_add _, fun a ha ↦ hpres0 a (Or.inl (by omega)),
     fun r hr ↦ Or.inl (hfill r hr), fun _ _ ⟨_, h, _, _⟩ ↦ absurd h (Nat.not_lt_zero _)⟩
  -- Every `e < E` lies in `[hospOff[h'], hospOff[h'+1])` for some `h' < n`.
  have hex_slice : ∀ k ≤ n, ∀ e, e < s.mem (hospOffBase m n E + k) →
      ∃ h' < k, s.mem (hospOffBase m n E + h') ≤ e ∧
        e < s.mem (hospOffBase m n E + h' + 1) := by
    intro k
    induction k with
    | zero => intro _ e he; simp [hhoff0] at he
    | succ k ih =>
      intro hk e he
      by_cases hle : s.mem (hospOffBase m n E + k) ≤ e
      · exact ⟨k, Nat.lt_succ_self k, hle, he⟩
      · obtain ⟨h', hh', h1, h2⟩ := ih (by omega) e (by omega)
        exact ⟨h', by omega, h1, h2⟩
  set s1 := (Memory.spec 0).clientState s0 (iterate bucketHospStep ((m, n), E) n 0)
  have hres_n : (Memory.spec 0).clientResult s0 (iterate bucketHospStep ((m, n), E) n 0) = n := by
    have := hp1_inv.1; omega
  have hhead_le_s1 : ∀ r < m, s1.mem (headBase m n E + r) ≤ E := by
    intro r hr
    rcases hp1_inv.2.2.1 r hr with hE | ⟨hlt, _⟩ | ⟨_, hlt⟩
    · omega
    · omega
    · omega
  have hnode_s1 : ∀ e < E, s1.mem (edgeHospBase m n E + e) < n ∧
      (s1.mem (nextEdgeBase m n E + e) = E ∨
       s1.mem (nextEdgeBase m n E + e) < e) := by
    intro e he
    have hnd := hp1_inv.2.2.2 e he
    rw [hres_n] at hnd
    exact hnd (hex_slice n le_rfl e (by rwa [hhoffn]))
  exact ⟨hp1_inv.2.1, hhead_le_s1, hnode_s1⟩

/-- Memory-safety history validity and `WellFormed` preservation for Pass 1
(`iterate bucketHospStep`). -/
theorem validHistory_pass1 {m n w : ℕ} (I : HRLQInstance m n) {s0 : Memory.State}
    (hw : Fits w (hrlqWordBound I)) (hs0_wf : Memory.WellFormed w s0)
    (hB0 : BucketMem I (hospOffVal I 0) s0) :
    let E := I.edges.card
    (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (iterate bucketHospStep ((m, n), E) n 0)) ∧
    Memory.WellFormed w
      ((Memory.spec 0).clientState s0 (iterate bucketHospStep ((m, n), E) n 0)) := by
  set E := I.edges.card
  have hLay : hospOffBase m n E + n < hrlqWorkspace m n E ∧
      hospAdjBase m n E + E ≤ hrlqWorkspace m n E ∧
      headBase m n E + m ≤ hrlqWorkspace m n E ∧
      nextEdgeBase m n E + E ≤ hrlqWorkspace m n E ∧
      edgeHospBase m n E + E ≤ hrlqWorkspace m n E ∧
      n ≤ hrlqWorkspace m n E ∧ E ≤ hrlqWorkspace m n E := by
    obtain ⟨_, _, h_ho, h_ha, h_in, h_hd, h_ne, h_eh, _, _, _, _, h_ws⟩ :=
      hrlqAnnotateLayout m n E
    omega
  have hw_ws : Fits w (hrlqWorkspace m n E) := hw.of_le (Nat.le_max_left _ _)
  have hwf_upd : ∀ {t : Memory.State} {a v : ℕ},
      Memory.WellFormed w t → Fits w v →
      Memory.WellFormed w { t with mem := Function.update t.mem a v } :=
    fun {_ a _} hwf hv ↦ ⟨hwf.1, fun x ↦ by
      dsimp only
      by_cases h : x = a
      · subst h; simpa using hv
      · rw [Function.update_of_ne h]; exact hwf.2 x⟩
  have hvh_p1 : ∀ rem h (t : Memory.State), h + rem = n → Memory.WellFormed w t →
      BucketMem I (hospOffVal I h) t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate bucketHospStep ((m, n), E) rem h)) ∧
      Memory.WellFormed w ((Memory.spec 0).clientState t (iterate bucketHospStep ((m, n),
        E) rem h)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ hwf _; exact ⟨validHistory_pure _ _ _, hwf⟩
    | succ rem ih =>
      intro h t hsum hwf hBt
      have hh : h < n := by omega
      let hf : Fin n := ⟨h, hh⟩
      have hsucc : hospOffVal I (h + 1) = hospOffVal I h + (I.hospPref hf).length :=
        hospOffVal_succ I hf
      have hlo : t.mem (hospOffBase m n E + h) = hospOffVal I h :=
        hBt.loaded.mem_hospOff h (by omega)
      have hhi : t.mem (hospOffBase m n E + h + 1) = hospOffVal I (h + 1) := by
        simpa [Nat.add_assoc] using hBt.loaded.mem_hospOff (h + 1) (by omega)
      have hfr_t : hrlqWorkspace m n E ≤ t.frontier := hBt.frontier_ge
      have hvh_inner : ∀ rem' e (u : Memory.State),
          e + rem' = hospOffVal I (h + 1) → hospOffVal I h ≤ e → Memory.WellFormed w u →
          BucketMem I e u →
          (Memory.spec w).ValidHistory u
            ((Memory.spec w).clientHistory u (iterate bucketEdgeStep (((m, n), E), h) rem' e)) ∧
          Memory.WellFormed w ((Memory.spec 0).clientState u (iterate bucketEdgeStep (((m, n), E),
            h) rem' e)) ∧
          BucketMem I (hospOffVal I (h + 1))
            ((Memory.spec 0).clientState u (iterate bucketEdgeStep (((m, n), E), h) rem' e)) := by
        intro rem'
        induction rem' with
        | zero =>
          intro e u hsum' _ hwf' hBu
          have heq : e = hospOffVal I (h + 1) := by omega
          exact ⟨validHistory_pure _ _ _, hwf', heq ▸ hBu⟩
        | succ rem' ih' =>
          intro e u hsum' hge' hwf' hBu
          have hj : e - hospOffVal I h < (I.hospPref hf).length := by omega
          have heE : e < E := by
            have h1 := hospOffVal_mono I (Nat.add_one_le_iff.2 hh) le_rfl
            rw [hospOffVal_last] at h1; omega
          have he_eq : hospOffVal I h + (e - hospOffVal I h) = e := by omega
          have hstep := bucketEdgeStep_spec I hf (e - hospOffVal I h) hj u (by rwa [he_eq])
          dsimp only [hf] at hstep
          rw [he_eq] at hstep
          have hr_val : u.mem (hospAdjBase m n E + e) =
            ((I.hospPref hf)[e - hospOffVal I h]'hj).1 := by
            simpa [E, hf, he_eq, Nat.add_assoc] using
              hBu.loaded.mem_hospAdj hf (e - hospOffVal I h) hj
          have hr_lt : u.mem (hospAdjBase m n E + e) < m := by
            rw [hr_val]; exact ((I.hospPref hf)[e - hospOffVal I h]'hj).2
          have hfr_u : hrlqWorkspace m n E ≤ u.frontier := hBu.frontier_ge
          have hvh_step : (Memory.spec w).ValidHistory u
              ((Memory.spec w).clientHistory u (bucketEdgeStep ((((m, n), E), h), e))) := by
            obtain ⟨_, h_ha_ws, h_hd_ws, h_ne_ws, h_eh_ws, h_n_ws, h_E_ws⟩ := hLay
            unfold bucketEdgeStep
            refine validHistory_read_bind (by omega) ?_
            refine validHistory_read_bind (by omega) ?_
            refine validHistory_write_bind (by omega)
              (hw_ws.of_le (by omega)) ?_
            refine validHistory_write_bind (by dsimp only; omega) (hwf'.2 _) ?_
            refine validHistory_write_bind (by dsimp only; omega)
              (hw_ws.of_le (by omega)) ?_
            exact validHistory_pure _ _ _
          have hwf1 : Memory.WellFormed w
              ((Memory.spec 0).clientState u (bucketEdgeStep ((((m, n), E), h), e))) := by
            unfold bucketEdgeStep; simp only [client_simps]
            exact hwf_upd (hwf_upd (hwf_upd hwf'
              (hw_ws.of_le (by have := hLay.2.2.2.2.2.1; omega))) (hwf'.2 _))
              (hw_ws.of_le (by have := hLay.2.2.2.2.2.2; omega))
          have hrec := ih' (e + 1) _ (by omega) (by omega) hwf1 hstep.2.2.1
          simp only [iterate]
          refine ⟨validHistory_bind_step hvh_step (by rw [hstep.1]; exact hrec.1),
            by simp only [client_simps]; rw [hstep.1]; exact hrec.2.1,
            by simp only [client_simps]; rw [hstep.1]; exact hrec.2.2⟩
      have hhi_ge : hospOffVal I h ≤ hospOffVal I (h + 1) := by omega
      have hres_in := hvh_inner (hospOffVal I (h + 1) - hospOffVal I h) (hospOffVal I h) t
        (by omega) le_rfl hwf hBt
      have hvh_b : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (bucketHospStep (((m, n), E), h))) := by
        have h_ho_ws := hLay.1
        unfold bucketHospStep
        refine validHistory_read_bind
          (by omega)
          (validHistory_read_bind
            (by omega) ?_)
        simp only [hlo, hhi]
        exact validHistory_bind_step hres_in.1 (validHistory_pure _ _ _)
      have hst_b : (Memory.spec 0).clientState t (bucketHospStep (((m, n), E), h)) =
          (Memory.spec 0).clientState t (iterate bucketEdgeStep (((m, n), E), h)
            (hospOffVal I (h + 1) - hospOffVal I h) (hospOffVal I h)) := by
        unfold bucketHospStep; simp only [client_simps, hlo, hhi]
      have hres_b : (Memory.spec 0).clientResult t (bucketHospStep (((m, n), E), h)) = h + 1 := by
        unfold bucketHospStep; simp only [client_simps]
      have hrec := ih (h + 1) _ (by omega) (hst_b ▸ hres_in.2.1) (hst_b ▸ hres_in.2.2)
      simp only [iterate]
      exact ⟨validHistory_bind_step hvh_b (by rw [hres_b]; exact hrec.1),
        by simp only [client_simps, hres_b]; exact hrec.2⟩
  exact hvh_p1 n 0 s0 (Nat.zero_add n) hs0_wf hB0

/-- A single `bucketHospStep` advances the hospital counter by `1` and preserves all input-region
cells below `inputEnd m n E`. -/
theorem bucketHospStep_res_and_pres_input {m n E h : ℕ} (t : Memory.State) :
    (Memory.spec 0).clientResult t (bucketHospStep (((m, n), E), h)) = h + 1 ∧
    ∀ a < inputEnd m n E,
      ((Memory.spec 0).clientState t (bucketHospStep (((m, n), E), h))).mem a = t.mem a := by
  refine ⟨by unfold bucketHospStep; simp only [client_simps], fun a ha ↦ ?_⟩
  obtain ⟨_h_ro, _h_ra, _h_ho, _h_ha, _h_in, _h_hd, _h_ne, _h_eh, _h_rb, _h_er, _h_de,
    _h_dws, _h_ws⟩ := hrlqAnnotateLayout m n E
  unfold bucketHospStep; simp only [client_simps]
  exact iterate_invariant_of bucketEdgeStep (((m, n), E), h)
    (fun _ _ u ↦ u.mem a = t.mem a)
    (fun _ _ u hu ↦ by
      unfold bucketEdgeStep; simp only [client_simps]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hu)
    (n := t.mem (hospOffBase m n E + h + 1) - t.mem (hospOffBase m n E + h))
    (a := t.mem (hospOffBase m n E + h)) (s := t) rfl

end Papers.arxiv_2110_15559
