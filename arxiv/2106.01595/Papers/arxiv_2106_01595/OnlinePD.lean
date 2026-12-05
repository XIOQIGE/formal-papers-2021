module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akio Nishimoto, Noriki Fujisato, Yuto
   Nakashima, Shunsuke Inenaga, "Position Heaps for Cartesian-tree Matching on Strings and
   Tries", arXiv:2106.01595, https://arxiv.org/abs/2106.01595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01595.CartesianTree
import Mathlib.Data.List.Range

/-!
# Online Right-to-Left Parent-Distance Encoding (Lemma 3)

This module formalizes Lemma 3 (`lem:online_PD`, `main.tex:528-559`) of
Nishimoto, Fujisato, Nakashima, and Inenaga (`arXiv:2106.01595`):
for decreasing `i = n - 1, ..., 0`, `PD(S[i..])` is maintained in a right-to-left online manner
from `PD(S[i+1..])` in `O(n)` total time (`≤ 4 * S.length` primitive steps) and `O(σ_S)` working
space (`≤ alphabetSize S` entries in the maintained zero-position stack).
-/

public section

namespace Papers.arxiv_2106_01595

section OnlinePD

variable {α : Type*} [LinearOrder α]

/-- Two strictly increasing lists of natural numbers with the same elements are equal. -/
private theorem eq_of_mem_iff_of_pairwise_lt' {l₁ l₂ : List ℕ}
    (hp₁ : l₁.Pairwise (· < ·)) (hp₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      exfalso
      have := (hmem b).mpr List.mem_cons_self
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      exfalso
      have := (hmem a).mp List.mem_cons_self
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at hp₁ hp₂
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · have h1 := hp₂.1 a ha'
            have h2 := hp₁.1 b hb'
            omega
      subst hab
      congr 1
      refine ih hp₁.2 hp₂.2 fun x => ?_
      constructor
      · intro hx
        have hne : x ≠ a := ne_of_gt (hp₁.1 x hx)
        exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
      · intro hx
        have hne : x ≠ a := ne_of_gt (hp₂.1 x hx)
        exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne

/-- State of the right-to-left online `PD` computation (`main.tex:534-559`) after processing
suffix `S.drop pos`: `zeros` stores the global `0`-based zero positions of `pd (S.drop pos)` in
increasing order, `pdArr` maps each global index `g ≥ pos` to `pdAt (S.drop pos) (g - pos)`,
`steps` counts primitive operations performed so far, and `maxWorkSpace` records the peak size of
`zeros`. -/
@[ext] structure OnlinePDState where
  /-- Current suffix start index `pos` (`0 ≤ pos ≤ S.length`). -/
  pos : ℕ
  /-- Global `0`-based zero positions of `pd (S.drop pos)` in strictly increasing order. -/
  zeros : List ℕ
  /-- Global-indexed parent-distance table (`pdArr[g] = pdAt (S.drop pos) (g - pos)` for `g ≥ pos`).
  -/
  pdArr : List ℕ
  /-- Cumulative step count (comparisons, pops, updates, and pushes). -/
  steps : ℕ
  /-- Peak size of the `zeros` working list across all steps so far. -/
  maxWorkSpace : ℕ
  deriving DecidableEq, Repr

/-- Pop the prefix of global zero positions `z` with `c ≤ S[z]`, returning
`(popped, remaining, steps)` where `steps` charges `1` per inspected element
(`main.tex:536-545`). -/
def popZerosLE (S : List α) (c : α) : List ℕ → List ℕ × List ℕ × ℕ
  | [] => ([], [], 1)
  | z :: zs =>
    if h : z < S.length then
      if c ≤ S[z] then
        let (popped, rem, st) := popZerosLE S c zs
        (z :: popped, rem, st + 1)
      else
        ([], z :: zs, 1)
    else
      ([], z :: zs, 1)

/-- Exact specification of `popZerosLE`: splits a strictly increasing list of valid indices
on which `S` is strictly decreasing into the prefix where `c ≤ S[z]` and the remaining suffix,
in `popped.length + 1` steps. -/
theorem popZerosLE_spec (S : List α) (c : α) (zs : List ℕ)
    (hvalid : ∀ z ∈ zs, z < S.length)
    (hanti : zs.Pairwise fun z₁ z₂ =>
      ∀ (h₁ : z₁ < S.length) (h₂ : z₂ < S.length), S[z₂] < S[z₁]) :
    let res := popZerosLE S c zs
    res.1 ++ res.2.1 = zs ∧
    (∀ z ∈ res.1, ∃ hz : z < S.length, c ≤ S[z]) ∧
    (∀ z ∈ res.2.1, ∃ hz : z < S.length, S[z] < c) ∧
    res.2.2 = res.1.length + 1 := by
  induction zs with
  | nil => simp [popZerosLE]
  | cons z rest ih =>
    have hz : z < S.length := hvalid z List.mem_cons_self
    rw [List.pairwise_cons] at hanti
    simp only [popZerosLE, hz, ↓reduceDIte]
    split_ifs with hle
    · obtain ⟨happ, hpop, hrem, hst⟩ :=
        ih (fun w hw => hvalid w (List.mem_cons_of_mem z hw)) hanti.2
      refine ⟨by simpa using happ, ?_, hrem, by simp [hst]⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨hz, hle⟩
      · exact hpop w hw'
    · have hlt : S[z] < c := lt_of_not_ge hle
      refine ⟨rfl, by simp, ?_, by simp⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨hz, hlt⟩
      · have hw_lt : w < S.length := hvalid w (List.mem_cons_of_mem z hw')
        exact ⟨hw_lt, lt_trans (hanti.1 w hw' hz hw_lt) hlt⟩

/-- Update global-indexed `pdArr` at each popped position `z` to `z - i` (costing `1` per popped
position). -/
def applyPopUpdates (i : ℕ) (pdArr : List ℕ) : List ℕ → List ℕ
  | [] => pdArr
  | z :: zs => applyPopUpdates i (pdArr.set z (z - i)) zs

/-- `applyPopUpdates` preserves list length. -/
theorem length_applyPopUpdates (i : ℕ) (pdArr popped : List ℕ) :
    (applyPopUpdates i pdArr popped).length = pdArr.length := by
  induction popped generalizing pdArr with
  | nil => rfl
  | cons z zs ih => simp [applyPopUpdates, ih]

/-- Entry specification for `applyPopUpdates`. -/
theorem getElem_applyPopUpdates (i : ℕ) (pdArr popped : List ℕ) (hnodup : popped.Nodup)
    (g : ℕ) (hg : g < (applyPopUpdates i pdArr popped).length) :
    (applyPopUpdates i pdArr popped)[g] =
      if g ∈ popped then g - i else pdArr[g]'(by rwa [length_applyPopUpdates] at hg) := by
  induction popped generalizing pdArr with
  | nil => simp [applyPopUpdates]
  | cons z zs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [applyPopUpdates]
    rw [ih (pdArr.set z (z - i)) hnodup.2]
    by_cases hgz : g = z
    · subst hgz
      simp [hnodup.1, List.getElem_set_self]
    · by_cases hmem : g ∈ zs
      · simp [hmem, hgz]
      · simp [hmem, hgz, List.getElem_set_ne (Ne.symm hgz)]

/-- One right-to-left online step updating `st` from suffix `i + 1` to suffix `i`
(`main.tex:535-547`). -/
def onlinePDStep (S : List α) (st : OnlinePDState) (i : ℕ) : OnlinePDState :=
  if h : i < S.length then
    let c := S[i]
    let res := popZerosLE S c st.zeros
    let pdArr' := applyPopUpdates i st.pdArr res.1
    let zeros' := i :: res.2.1
    { pos := i
      zeros := zeros'
      pdArr := pdArr'
      steps := st.steps + res.2.2 + res.1.length + 1
      maxWorkSpace := max st.maxWorkSpace zeros'.length }
  else st

/-- Run the online `PD` algorithm right-to-left over `i = S.length - 1, ..., 0`. -/
def onlinePDRunFrom (S : List α) : ℕ → OnlinePDState → OnlinePDState
  | 0, st => st
  | k + 1, st => onlinePDRunFrom S k (onlinePDStep S st k)

/-- `pos` field after `onlinePDStep S st i` for `i < S.length`. -/
theorem onlinePDStep_pos (S : List α) (st : OnlinePDState) {i : ℕ} (hi : i < S.length) :
    (onlinePDStep S st i).pos = i := by
  simp [onlinePDStep, hi]

/-- `zeros` field after `onlinePDStep S st i` for `i < S.length`. -/
theorem onlinePDStep_zeros (S : List α) (st : OnlinePDState) {i : ℕ} (hi : i < S.length) :
    (onlinePDStep S st i).zeros = i :: (popZerosLE S S[i] st.zeros).2.1 := by
  simp [onlinePDStep, hi]

/-- Initial empty state at `pos = S.length` with zero-initialized global `pdArr` of length
`S.length`. -/
def onlinePDInit (S : List α) : OnlinePDState :=
  { pos := S.length
    zeros := []
    pdArr := List.replicate S.length 0
    steps := 0
    maxWorkSpace := 0 }

omit [LinearOrder α] in
/-- `pos` field of `onlinePDInit S`. -/
@[simp] theorem onlinePDInit_pos (S : List α) : (onlinePDInit S).pos = S.length := by
  simp [onlinePDInit]

omit [LinearOrder α] in
/-- `zeros` field of `onlinePDInit S`. -/
@[simp] theorem onlinePDInit_zeros (S : List α) : (onlinePDInit S).zeros = [] := by
  simp [onlinePDInit]

/-- Full right-to-left online computation of `PD(S[i..])` for `i = n - 1, ..., 0`. -/
def onlinePDBuild (S : List α) : OnlinePDState :=
  onlinePDRunFrom S S.length (onlinePDInit S)

/-- Invariant maintained by `onlinePDStep` at suffix start `pos ≤ S.length`. -/
@[expose] def OnlinePDInv (S : List α) (st : OnlinePDState) : Prop :=
  st.pos ≤ S.length ∧
  st.zeros = (zeroPositions (pd (S.drop st.pos))).map (· + st.pos) ∧
  st.pdArr.length = S.length ∧
  (∀ g (hg : g < st.pdArr.length), g < st.pos → st.pdArr[g] = 0) ∧
  (∀ g (hg : g < st.pdArr.length), st.pos ≤ g →
    st.pdArr[g] = pdAt (S.drop st.pos) (g - st.pos)) ∧
  st.steps + 2 * st.zeros.length ≤ 4 * (S.length - st.pos) ∧
  st.maxWorkSpace ≤ alphabetSize S

/-- The initial state satisfies `OnlinePDInv S`. -/
theorem onlinePDInv_init (S : List α) : OnlinePDInv S (onlinePDInit S) := by
  refine ⟨le_refl _, ?_, List.length_replicate, ?_, ?_, by simp [onlinePDInit], Nat.zero_le _⟩
  · simp only [onlinePDInit, List.drop_length, pd_nil]
    have hzn : zeroPositions ([] : List ℕ) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
        have := ((mem_zeroPositions_iff [] x).mp hx).1; simp at this
    simp [hzn]
  · intro g hg _; simp [onlinePDInit]
  · intro g hg hge
    simp only [onlinePDInit, List.length_replicate] at hg hge
    omega

/-- Each online step preserves `OnlinePDInv S`. -/
theorem onlinePDInv_step (S : List α) (st : OnlinePDState) (i : ℕ)
    (hpos : st.pos = i + 1) (hi : i < S.length) (hinv : OnlinePDInv S st) :
    OnlinePDInv S (onlinePDStep S st i) := by
  obtain ⟨_, hzeros, hlen, hpdZero, hpdArr, hsteps, hws⟩ := hinv
  have hvalid : ∀ z ∈ st.zeros, z < S.length := by
    intro z hz
    rw [hzeros, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hwlt := ((mem_zeroPositions_iff _ _).mp hw).1
    rw [length_pd, List.length_drop] at hwlt
    omega
  have hstrictInc : st.zeros.Pairwise (· < ·) := by
    rw [hzeros]
    exact (pairwise_lt_zeroPositions _).map (· + st.pos) fun _ _ h => by omega
  have hanti : st.zeros.Pairwise
      fun z₁ z₂ => ∀ (h₁ : z₁ < S.length) (h₂ : z₂ < S.length), S[z₂] < S[z₁] := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab h1 h2
    have hlt : st.zeros[a] < st.zeros[b] :=
      List.pairwise_iff_getElem.mp hstrictInc a b ha hb hab
    have hma : st.zeros[a] ∈ (zeroPositions (pd (S.drop st.pos))).map (· + st.pos) :=
      hzeros ▸ List.getElem_mem ha
    have hmb : st.zeros[b] ∈ (zeroPositions (pd (S.drop st.pos))).map (· + st.pos) :=
      hzeros ▸ List.getElem_mem hb
    rw [List.mem_map] at hma hmb
    obtain ⟨wa, hwa, hwa_eq⟩ := hma
    obtain ⟨wb, hwb, hwb_eq⟩ := hmb
    have hdrop_lt := getElem_strictAnti_on_zeroPositions (S.drop st.pos) hwa hwb (by omega)
    simpa [List.getElem_drop, Nat.add_comm st.pos, hwa_eq, hwb_eq] using hdrop_lt
  set res := popZerosLE S S[i] st.zeros
  obtain ⟨happ, hpop, hrem, hscan⟩ := popZerosLE_spec S S[i] st.zeros hvalid hanti
  have hnodup_zeros : st.zeros.Nodup := hstrictInc.imp ne_of_lt
  have hnodup_pop : res.1.Nodup := (List.nodup_append.mp (happ.symm ▸ hnodup_zeros)).1
  have hpop_ge : ∀ z ∈ res.1, i + 1 ≤ z := by
    intro z hz
    have hz_old : z ∈ st.zeros := happ ▸ List.mem_append_left _ hz
    rw [hzeros, List.mem_map] at hz_old
    obtain ⟨w, _, rfl⟩ := hz_old; omega
  have hdrop_eq : S.drop i = S[i] :: S.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hzeros' : i :: res.2.1 = (zeroPositions (pd (S.drop i))).map (· + i) := by
    have hp1 : (i :: res.2.1).Pairwise (· < ·) := by
      rw [List.pairwise_cons]
      refine ⟨fun g hg => ?_, (List.pairwise_append.mp (happ.symm ▸ hstrictInc)).2.1⟩
      have hg_old : g ∈ st.zeros := happ ▸ List.mem_append_right _ hg
      rw [hzeros, List.mem_map] at hg_old
      obtain ⟨w, _, rfl⟩ := hg_old; omega
    have hp2 : ((zeroPositions (pd (S.drop i))).map (· + i)).Pairwise (· < ·) :=
      (pairwise_lt_zeroPositions _).map (· + i) fun _ _ h => by omega
    refine eq_of_mem_iff_of_pairwise_lt' hp1 hp2 fun g => ?_
    rw [List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | hg)
      · refine ⟨0, ?_, by omega⟩
        rw [mem_zeroPositions_iff]
        exact ⟨by rw [length_pd, List.length_drop]; omega, by rw [getElem_pd, pdAt_zero]⟩
      · have hg_old : g ∈ st.zeros := happ ▸ List.mem_append_right _ hg
        rw [hzeros, List.mem_map] at hg_old
        obtain ⟨w, hw, rfl⟩ := hg_old
        obtain ⟨_, hSlt⟩ := hrem (w + st.pos) hg
        obtain ⟨hw_lt, hw_z⟩ := (mem_zeroPositions_iff _ _).mp hw
        rw [length_pd, hpos] at hw_lt
        rw [getElem_pd, hpos] at hw_z
        refine ⟨w + 1, ?_, by omega⟩
        rw [mem_zeroPositions_iff]
        refine ⟨by rw [length_pd, hdrop_eq, List.length_cons]; omega, ?_⟩
        have hnotle : ¬ S[i] ≤ (S.drop (i + 1))[w]'hw_lt := by
          rw [List.getElem_drop]
          exact not_le_of_gt (by simpa [show i + 1 + w = w + st.pos by omega] using hSlt)
        rw [getElem_pd, hdrop_eq, pdAt_cons_succ S[i] (S.drop (i + 1)) hw_lt]
        simp only [hw_z, hnotle, ↓reduceIte]
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hk_lt, hk_z⟩ := (mem_zeroPositions_iff _ _).mp hk
      rw [length_pd] at hk_lt
      rw [getElem_pd] at hk_z
      cases k with
      | zero => left; omega
      | succ w =>
        right
        have hw_lt : w < (S.drop (i + 1)).length := by
          rw [hdrop_eq, List.length_cons] at hk_lt; omega
        rw [hdrop_eq, pdAt_cons_succ S[i] (S.drop (i + 1)) hw_lt] at hk_z
        have hw_z : pdAt (S.drop (i + 1)) w = 0 := by
          by_contra hnz
          simp only [hnz, ↓reduceIte] at hk_z
        have hnotle : ¬ S[i] ≤ (S.drop (i + 1))[w]'hw_lt := by
          intro hle
          simp only [hw_z, hle, ↓reduceIte] at hk_z
          omega
        have hmem_old : w + 1 + i ∈ st.zeros := by
          rw [hzeros, List.mem_map]
          refine ⟨w, ?_, by omega⟩
          rw [mem_zeroPositions_iff]
          exact ⟨by rw [length_pd, hpos]; exact hw_lt, by rw [getElem_pd, hpos]; exact hw_z⟩
        rw [← happ, List.mem_append] at hmem_old
        rcases hmem_old with hmem_pop | hmem_rem
        · obtain ⟨_, hle⟩ := hpop (w + 1 + i) hmem_pop
          rw [List.getElem_drop] at hnotle
          exact absurd (by simpa [show i + 1 + w = w + 1 + i by omega] using hle) hnotle
        · exact hmem_rem
  unfold OnlinePDInv
  simp only [onlinePDStep, hi, ↓reduceDIte]
  refine ⟨by omega, hzeros', by rw [length_applyPopUpdates, hlen], ?_, ?_, ?_, ?_⟩
  · intro g hg hlt
    rw [getElem_applyPopUpdates i st.pdArr res.1 hnodup_pop g hg]
    have hnotpop : g ∉ res.1 := fun hm => by have := hpop_ge g hm; omega
    simp only [hnotpop, ↓reduceIte]
    exact hpdZero g (by rwa [length_applyPopUpdates] at hg) (by omega)
  · intro g hg hge
    have hgS : g < S.length := by rw [length_applyPopUpdates, hlen] at hg; exact hg
    rw [getElem_applyPopUpdates i st.pdArr res.1 hnodup_pop g hg]
    rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · subst heq
      have hnotpop : i ∉ res.1 := fun hm => by have := hpop_ge i hm; omega
      simp only [hnotpop, ↓reduceIte]
      rw [hpdZero i (by rwa [length_applyPopUpdates] at hg) (by omega), Nat.sub_self, pdAt_zero]
    · set w := g - (i + 1)
      have hw_lt : w < (S.drop (i + 1)).length := by rw [List.length_drop]; omega
      have hsub : g - i = w + 1 := by omega
      rw [hsub, hdrop_eq, pdAt_cons_succ S[i] (S.drop (i + 1)) hw_lt]
      by_cases hmem_pop : g ∈ res.1
      · simp only [hmem_pop, ↓reduceIte]
        have hg_old : g ∈ st.zeros := happ ▸ List.mem_append_left _ hmem_pop
        rw [hzeros, List.mem_map] at hg_old
        obtain ⟨w', hw', hw'_eq⟩ := hg_old
        have hw_eq : w' = w := by omega
        subst hw_eq
        have hw_z : pdAt (S.drop (i + 1)) w = 0 := by
          have := ((mem_zeroPositions_iff _ _).mp hw').2
          rw [getElem_pd, hpos] at this; exact this
        obtain ⟨_, hle⟩ := hpop g hmem_pop
        have hle' : S[i] ≤ (S.drop (i + 1))[w]'hw_lt := by
          rw [List.getElem_drop]; simpa [show i + 1 + w = g by omega] using hle
        simp only [hw_z, hle', ↓reduceIte]
      · simp only [hmem_pop, ↓reduceIte]
        rw [hpdArr g (by rwa [length_applyPopUpdates] at hg) (by omega), hpos,
          show g - (i + 1) = w by omega]
        by_cases hw_z : pdAt (S.drop (i + 1)) w = 0
        · have hg_old : g ∈ st.zeros := by
            rw [hzeros, List.mem_map]
            refine ⟨w, ?_, by omega⟩
            rw [mem_zeroPositions_iff]
            exact ⟨by rw [length_pd, hpos]; exact hw_lt, by rw [getElem_pd, hpos]; exact hw_z⟩
          rw [← happ, List.mem_append] at hg_old
          have hg_rem : g ∈ res.2.1 := hg_old.resolve_left hmem_pop
          obtain ⟨_, hSlt⟩ := hrem g hg_rem
          have hnotle : ¬ S[i] ≤ (S.drop (i + 1))[w]'hw_lt := by
            rw [List.getElem_drop]
            exact not_le_of_gt (by simpa [show i + 1 + w = g by omega] using hSlt)
          simp only [hw_z, hnotle, ↓reduceIte]
        · simp only [hw_z, ↓reduceIte]
  · have hlen_app : res.1.length + res.2.1.length = st.zeros.length := by
      rw [← List.length_append, happ]
    have hdiff : S.length - i = S.length - st.pos + 1 := by omega
    have hscan' : res.2.2 = res.1.length + 1 := hscan
    change st.steps + res.2.2 + res.1.length + 1 + 2 * (i :: res.2.1).length ≤
      4 * (S.length - i)
    simp only [hscan', List.length_cons]
    omega
  · rw [max_le_iff]
    refine ⟨hws, ?_⟩
    rw [hzeros', List.length_map]
    exact (length_zeroPositions_pd_le (S.drop i)).trans (alphabetSize_drop_le S i)

/-- Running `onlinePDRunFrom S k st` preserves `OnlinePDInv S` and ends at `pos = 0`. -/
theorem onlinePDRunFrom_spec (S : List α) :
    ∀ (k : ℕ) (st : OnlinePDState),
      st.pos = k → k ≤ S.length → OnlinePDInv S st →
      (onlinePDRunFrom S k st).pos = 0 ∧ OnlinePDInv S (onlinePDRunFrom S k st)
  | 0, st, hpos, _, hinv => ⟨hpos, hinv⟩
  | k + 1, st, hpos, hk, hinv => by
    simp only [onlinePDRunFrom]
    have hstep := onlinePDInv_step S st k hpos (by omega) hinv
    have hpos' : (onlinePDStep S st k).pos = k := by simp [onlinePDStep, show k < S.length by omega]
    exact onlinePDRunFrom_spec S k (onlinePDStep S st k) hpos' (by omega) hstep

/-- **Lemma 3 (`lem:online_PD`, `main.tex:528-559`)**:
The right-to-left online algorithm computes `PD(S[i..])` for decreasing `i = n - 1, ..., 0`
(preserving `OnlinePDInv` at every intermediate suffix `i`, ending with `pdArr = pd S`),
in at most `4 * S.length` total steps (`O(n)` time) and at most `alphabetSize S` working space
(`O(σ_S)` working space). -/
theorem onlinePDBuild_spec (S : List α) :
    (onlinePDBuild S).pdArr = pd S ∧
    (onlinePDBuild S).zeros = zeroPositions (pd S) ∧
    (onlinePDBuild S).steps ≤ 4 * S.length ∧
    (onlinePDBuild S).maxWorkSpace ≤ alphabetSize S := by
  unfold onlinePDBuild
  obtain ⟨hpos0, _, hzeros, hlen, _, hpdArr, hsteps, hws⟩ :=
    onlinePDRunFrom_spec S S.length (onlinePDInit S) rfl (le_refl _) (onlinePDInv_init S)
  refine ⟨?_, ?_, by omega, hws⟩
  · apply List.ext_getElem
    · rw [hlen, length_pd]
    · intro g hg₁ hg₂
      rw [hpdArr g hg₁ (by omega), hpos0, List.drop_zero, Nat.sub_zero, getElem_pd]
  · simpa [hpos0] using hzeros

end OnlinePD

end Papers.arxiv_2106_01595
