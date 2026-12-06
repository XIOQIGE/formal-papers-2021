module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.PlanarDecompBuild

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 7 (Tree-Decomposition DP): State Tables, Cardinality Bound, and Tree Partition

This module defines the bottom-up tree-decomposition DP state tables and proves both the
exponential state-space bound (`≤ 2 ^ dpBudgetExp k w`) and the parent-tree forgotten-vertex
partition lemmas needed for exact DP correctness in `PlanarDPProof`:

* `DPState`, `dpBudgetExp`, `bagVerts`, `allAllowedMasks`, `tdDPInit`, `selInBag`, `cntInBag`,
  `tdMergePair`, `tdMergeChild`, `tdProcessNode`, `solveTDHarmless`.
* `dpState_nodup_length_le`: combinatorial bound `≤ 2 ^ dpBudgetExp k w` on deduplicated valid DP
  states at any bag of size `≤ w + 1`.
* `inSubtree`, `bagFinset`, `topNode`, `Forgotten`, `NewForgotten`, and edge-separation lemmas.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph

/-! ### Part 1: DP State, Table Operations, and Cardinality Bound -/

section PlanarDPDefs

/-- A DP table entry `((fCnt, sel), cnts)` at bag `B_i`:
* `fCnt` is the number of selected vertices already forgotten below `i` (`≤ k`),
* `sel : List Bool` records `S ∩ B_i`,
* `cnts : List ℕ` records for each `u ∈ B_i` its number of selected forgotten neighbors (`≤ fCnt`).
-/
abbrev DPState : Type := (ℕ × List Bool) × List ℕ

/-- Exponential budget exponent sufficient for deduplicated DP tables of size `≤ 2 ^ dpBudgetExp`.
-/
@[expose] def dpBudgetExp (k w : ℕ) : ℕ :=
  (k + 1) * (w + 2) + (w + 1)

/-- Strictly increasing list of vertex indices in bag mask `bagMask` within `0..m-1`. -/
@[expose] def bagVerts (m : ℕ) (bagMask : List Bool) : List ℕ :=
  (List.range m).filter fun u ↦ bagMask.getD u false

/-- Generate all allowed selection masks over `bag` (`sel[r] = true → allowed[bag[r]] = true`),
capped at every fold step by `dpBudget`. -/
@[expose] def allAllowedMasks (allowed : List Bool) (bag : List ℕ) (dpBudget : ℕ) :
    List (List Bool) :=
  bag.foldl
    (fun acc u ↦
      if allowed.getD u false then
        (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take dpBudget
      else
        (acc.map fun s ↦ s ++ [false]).take dpBudget)
    [[]]

/-- Initial DP table at a node before merging any children. -/
@[expose] def tdDPInit (allowed : List Bool) (bag : List ℕ) (dpBudget : ℕ) : List DPState :=
  let b := bag.length
  (allAllowedMasks allowed bag dpBudget).map fun sel ↦ ((0, sel), List.replicate b 0)

/-- Look up the boolean selection bit of vertex `u` inside `(bag, sel)`. -/
@[expose] def selInBag (bag : List ℕ) (sel : List Bool) (u : ℕ) : Bool :=
  (List.range bag.length).any fun r ↦ decide (bag.getD r 0 = u) && sel.getD r false

/-- Look up the forgotten-neighbor count of vertex `u` inside `(bag, cnts)`. -/
@[expose] def cntInBag (bag : List ℕ) (cnts : List ℕ) (u : ℕ) : ℕ :=
  (List.range bag.length).foldl (fun a r ↦ if bag.getD r 0 = u then cnts.getD r 0 else a) 0

/-- Combine parent DP state `stP` with child DP state `stC`, checking bag-intersection agreement,
threshold satisfaction for newly forgotten vertices in `bagC \ bagP`, and cardinality `≤ k`. -/
@[expose] def tdMergePair (k : ℕ) (adj : List (List Bool)) (caps : List ℕ)
    (bagP bagC : List ℕ) (stP stC : DPState) : Option DPState :=
  let agree := (List.range bagP.length).all fun rp ↦
    let u := bagP.getD rp 0
    !(bagC.any fun v ↦ decide (v = u)) ||
      (stP.1.2.getD rp false == selInBag bagC stC.1.2 u)
  let threshOk := (List.range bagC.length).all fun rc ↦
    let w := bagC.getD rc 0
    (bagP.any fun u ↦ decide (u = w)) ||
      decide (stC.2.getD rc 0 +
        ((List.range bagC.length).filter fun r2 ↦
          stC.1.2.getD r2 false && adjAt adj w (bagC.getD r2 0)).length < caps.getD w 0)
  let forgotInC := ((List.range bagC.length).filter fun rc ↦
    !(bagP.any fun u ↦ decide (u = bagC.getD rc 0)) && stC.1.2.getD rc false).length
  let newFCnt := stP.1.1 + stC.1.1 + forgotInC
  if agree && threshOk && decide (newFCnt ≤ k) then
    let newCnts := (List.range bagP.length).map fun rp ↦
      let u := bagP.getD rp 0
      let fromC := if bagC.any fun v ↦ decide (v = u) then
        let addForg := ((List.range bagC.length).filter fun rc ↦
          !(bagP.any fun v ↦ decide (v = bagC.getD rc 0)) &&
            stC.1.2.getD rc false && adjAt adj u (bagC.getD rc 0)).length
        cntInBag bagC stC.2 u + addForg
      else 0
      stP.2.getD rp 0 + fromC
    some ((newFCnt, stP.1.2), newCnts)
  else none

/-- Merge child table `tblC` into parent table `tblP`, deduplicating and capping by `dpBudget`. -/
@[expose] def tdMergeChild (k : ℕ) (adj : List (List Bool)) (caps : List ℕ)
    (bagP bagC : List ℕ) (dpBudget : ℕ) (tblP tblC : List DPState) : List DPState :=
  let raw := tblP.flatMap fun stP ↦
    tblC.flatMap fun stC ↦
      match tdMergePair k adj caps bagP bagC stP stC with
      | none => []
      | some st => [st]
  (raw.eraseDupsBy fun a b ↦ decide (a = b)).take dpBudget

/-- Compute the DP table at node `i` from previously computed child tables in `tables`. -/
@[expose] def tdProcessNode (m k : ℕ) (adj : List (List Bool)) (allowed : List Bool)
    (caps : List ℕ) (nodes : List (List Bool × ℕ)) (dpBudget : ℕ)
    (tables : List (List DPState)) (i : ℕ) : List (List DPState) :=
  let bagP := bagVerts m (nodes.getD i ([], 0)).1
  let initTbl := tdDPInit allowed bagP dpBudget
  let kids := (List.range nodes.length).filter fun c ↦
    0 < c && decide ((nodes.getD c ([], 0)).2 = i)
  let tbl := kids.foldl
    (fun cur c ↦ tdMergeChild k adj caps bagP
      (bagVerts m (nodes.getD c ([], 0)).1) dpBudget cur (tables.getD c []))
    initTbl
  (List.range tables.length).map fun j ↦ if j = i then tbl else tables.getD j []

/-- Bottom-up tree-decomposition DP decision procedure for `HasAllowedHarmlessSet`. -/
@[expose] def solveTDHarmless (m : ℕ) (adj : List (List Bool)) (allowed : List Bool)
    (caps : List ℕ) (k : ℕ) (nodes : List (List Bool × ℕ)) (dpBudget : ℕ) : Bool :=
  if nodes.isEmpty then false
  else
    let initTables : List (List DPState) := List.replicate nodes.length []
    let finalTables := (List.range nodes.length).reverse.foldl
      (tdProcessNode m k adj allowed caps nodes dpBudget) initTables
    let rootTbl := finalTables.getD 0 []
    let bag0 := bagVerts m (nodes.getD 0 ([], 0)).1
    rootTbl.any fun st ↦
      decide (st.1.1 +
        ((List.range bag0.length).filter fun r ↦ st.1.2.getD r false).length = k) &&
      (List.range bag0.length).all fun r ↦
        decide (st.2.getD r 0 +
          ((List.range bag0.length).filter fun r2 ↦
            st.1.2.getD r2 false && adjAt adj (bag0.getD r 0) (bag0.getD r2 0)).length <
          caps.getD (bag0.getD r 0) 0)

lemma bagVerts_nodup (m : ℕ) (mask : List Bool) : (bagVerts m mask).Nodup :=
  List.nodup_range.filter _

lemma mem_bagVerts_iff (m : ℕ) (mask : List Bool) (u : ℕ) :
    u ∈ bagVerts m mask ↔ u < m ∧ mask.getD u false = true := by
  simp [bagVerts, List.mem_filter, List.mem_range]

lemma bagVerts_length_le_of_count {m : ℕ} (mask : List Bool) {b : ℕ}
    (hcnt : mask.count true ≤ b) :
    (bagVerts m mask).length ≤ b := by
  rw [bagVerts, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hsub : ((List.range m).filter fun u ↦ mask.getD u false).toFinset ⊆
      ((List.range mask.length).filter fun u ↦ mask.getD u false).toFinset := by
    intro u hu
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hu ⊢
    refine ⟨?_, hu.2⟩
    by_contra hge
    have hnone : mask[u]? = none := List.getElem?_eq_none (not_lt.mp hge)
    have hget : mask.getD u false = false := by
      simp [List.getD_eq_getElem?_getD, hnone]
    rw [hu.2] at hget; contradiction
  refine (Finset.card_le_card hsub).trans ?_
  rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hcount : ((List.range mask.length).filter fun u ↦ mask.getD u false).length =
      mask.count true := by
    clear hcnt hsub
    induction mask using List.reverseRecOn with
    | nil => simp
    | append_singleton l a ih =>
      rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
        List.length_append, List.count_append, List.count_singleton]
      have hpref : (List.range l.length).filter (fun u ↦ (l ++ [a]).getD u false) =
          (List.range l.length).filter (fun u ↦ l.getD u false) := by
        refine List.filter_congr fun u hu ↦ ?_
        have hul : u < l.length := List.mem_range.mp hu
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hul]
      rw [hpref, ih]
      cases a <;> simp [List.getD_eq_getElem?_getD]
  omega

lemma selInBag_getD {bag : List ℕ} (hnodup : bag.Nodup) (sel : List Bool)
    {r : ℕ} (hr : r < bag.length) :
    selInBag bag sel (bag.getD r 0) = sel.getD r false := by
  simp only [selInBag]
  cases h : sel.getD r false
  · simp only [List.any_eq_false, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    rintro r' hr' ⟨heq, hsr'⟩
    have hr_eq : r' = r := hnodup.getElem_inj_iff.mp (by
      simpa [List.getD_eq_getElem?_getD, hr, hr'] using heq)
    subst hr_eq
    rw [hsr'] at h; contradiction
  · rw [List.any_eq_true]
    exact ⟨r, List.mem_range.mpr hr, Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true rfl, h⟩⟩

lemma cntInBag_getD {bag : List ℕ} (hnodup : bag.Nodup) (cnts : List ℕ)
    {r : ℕ} (hr : r < bag.length) :
    cntInBag bag cnts (bag.getD r 0) = cnts.getD r 0 := by
  let f : ℕ → ℕ → ℕ := fun a r' ↦ if bag.getD r' 0 = bag.getD r 0 then cnts.getD r' 0 else a
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      (∀ x ∈ l, x < bag.length) →
      (r ∈ l → l.foldl f init = cnts.getD r 0) ∧
      (r ∉ l → l.foldl f init = init) := by
    intro l
    induction l with
    | nil => intro init _; exact ⟨fun h ↦ by simp at h, fun _ ↦ rfl⟩
    | cons a t ih =>
      intro init ha
      rw [List.foldl_cons]
      have hat := ih (f init a) fun x hx ↦ ha x (List.mem_cons_of_mem _ hx)
      have ha_lt : a < bag.length := ha a List.mem_cons_self
      constructor
      · intro hr_mem
        rcases List.mem_cons.mp hr_mem with rfl | ht
        · by_cases hrt : r ∈ t
          · exact hat.1 hrt
          · rw [hat.2 hrt]; dsimp [f]; simp
        · exact hat.1 ht
      · intro hr_nmem
        have hne : a ≠ r := fun h ↦ hr_nmem (h ▸ List.mem_cons_self)
        have hne_val : bag.getD a 0 ≠ bag.getD r 0 := fun heq ↦ hne (hnodup.getElem_inj_iff.mp (by
          simpa [List.getD_eq_getElem?_getD, ha_lt, hr] using heq))
        rw [hat.2 (fun h ↦ hr_nmem (List.mem_cons_of_mem _ h))]
        dsimp [f]
        split_ifs with h
        · exact absurd h hne_val
        · rfl
  exact (hfold (List.range bag.length) 0 (fun _ h ↦ List.mem_range.mp h)).1
    (List.mem_range.mpr hr)

/-- Predicate characterizing well-formed DP states in table `i` of width-`b` bag. -/
@[expose] def ValidDPState (k b : ℕ) (st : DPState) : Prop :=
  st.1.1 ≤ k ∧ st.1.2.length = b ∧ st.2.length = b ∧ ∀ c ∈ st.2, c ≤ k

lemma validDPState_allAllowedMasks {allowed : List Bool} {bag : List ℕ} {dpBudget : ℕ} :
    ∀ sel ∈ allAllowedMasks allowed bag dpBudget, sel.length = bag.length := by
  let f : List (List Bool) → ℕ → List (List Bool) := fun acc u ↦
    if allowed.getD u false then
      (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take dpBudget
    else (acc.map fun s ↦ s ++ [false]).take dpBudget
  have hfold : ∀ (l : List ℕ) (acc : List (List Bool)) (m : ℕ),
      (∀ s ∈ acc, s.length = m) → ∀ s ∈ l.foldl f acc, s.length = m + l.length := by
    intro l
    induction l with
    | nil => intro acc m h s hs; simpa using h s hs
    | cons a t ih =>
      intro acc m h s hs
      rw [List.foldl_cons] at hs
      rw [List.length_cons]
      have h' := ih (f acc a) (m + 1) ?_ s hs
      · omega
      · intro s' hs'
        dsimp only [f] at hs'
        split_ifs at hs'
        · have hm := List.mem_of_mem_take hs'
          rw [List.mem_flatMap] at hm
          obtain ⟨p, hp, hps⟩ := hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hps
          rcases hps with rfl | rfl <;> simp [h p hp]
        · have hm := List.mem_of_mem_take hs'
          rw [List.mem_map] at hm
          obtain ⟨p, hp, rfl⟩ := hm
          simp [h p hp]
  intro sel hsel
  simpa using hfold bag [[]] 0 (fun s hs ↦ by rw [List.mem_singleton] at hs; subst hs; rfl)
    sel hsel

lemma allAllowedMasks_nodup_and_mem {allowed : List Bool} {bag : List ℕ} {dpBudget : ℕ}
    (hbd : 2 ^ bag.length ≤ dpBudget) :
    (allAllowedMasks allowed bag dpBudget).Nodup ∧
    ∀ sel : List Bool, sel.length = bag.length →
      (∀ r < bag.length, sel.getD r false = true → allowed.getD (bag.getD r 0) false = true) →
      sel ∈ allAllowedMasks allowed bag dpBudget := by
  let f : List (List Bool) → ℕ → List (List Bool) := fun acc u ↦
    if allowed.getD u false then
      (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take dpBudget
    else (acc.map fun s ↦ s ++ [false]).take dpBudget
  let Inv (consumed : List ℕ) (acc : List (List Bool)) : Prop :=
    acc.Nodup ∧ acc.length ≤ 2 ^ consumed.length ∧
    (∀ s ∈ acc, s.length = consumed.length) ∧
    ∀ s : List Bool, s.length = consumed.length →
      (∀ r < consumed.length, s.getD r false = true →
        allowed.getD (consumed.getD r 0) false = true) →
      s ∈ acc
  have hbase : Inv [] [[]] := by
    refine ⟨List.nodup_singleton _, by simp, fun s hs ↦ ?_, fun s hs _ ↦ ?_⟩
    · rw [List.mem_singleton] at hs; subst hs; rfl
    · rw [List.length_nil] at hs; rw [List.length_eq_zero_iff.mp hs]; simp
  have hstep : ∀ (consumed : List ℕ) (u : ℕ) (acc : List (List Bool)),
      2 ^ (consumed.length + 1) ≤ dpBudget → Inv consumed acc →
        Inv (consumed ++ [u]) (f acc u) := by
    intro consumed u acc hpow ⟨hnd, hlen, hs_len, hcomp⟩
    have hpow' : 2 ^ consumed.length ≤ dpBudget :=
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans hpow
    dsimp only [f]
    have hnodup_map : ∀ b : Bool, (acc.map fun s ↦ s ++ [b]).Nodup := fun b ↦
      hnd.map fun _ _ h ↦ List.append_cancel_right h
    by_cases hu : allowed.getD u false = true
    · simp only [hu, ↓reduceIte]
      have hfm_len : (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).length ≤ dpBudget := by
        rw [List.length_flatMap]
        have hsum : (acc.map fun s ↦ ([s ++ [false], s ++ [true]] : List (List Bool)).length).sum =
            2 * acc.length := by
          clear hnd hlen hs_len hcomp hpow hpow' hnodup_map
          induction acc with
          | nil => simp
          | cons a t ih => rw [List.map_cons, List.sum_cons, List.length_cons, ih]; simp; omega
        rw [hsum, Nat.pow_succ'] at *
        omega
      rw [List.take_of_length_le hfm_len]
      have hfm_nd : (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).Nodup := by
        clear hlen hs_len hcomp hpow hpow' hfm_len hnodup_map
        induction acc with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
            List.nodup_cons]
          refine ⟨?_, ?_⟩
          · intro hmem
            rw [List.mem_cons, List.mem_flatMap] at hmem
            rcases hmem with h1 | ⟨b, hb, h1⟩
            · simp at h1
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with h1 | h1 <;> have := List.append_inj_left' h1 (by simp)
              · subst this; exact hnd.1 hb
              · simp at h1
          · rw [List.nodup_cons]
            refine ⟨?_, ih hnd.2⟩
            intro hmem
            rw [List.mem_flatMap] at hmem
            obtain ⟨b, hb, h1⟩ := hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with h1 | h1 <;> have := List.append_inj_left' h1 (by simp)
            · simp at h1
            · subst this; exact hnd.1 hb
      refine ⟨hfm_nd, ?_, fun s hs ↦ ?_, fun s hs hallow ↦ ?_⟩
      · rw [List.length_flatMap]
        have hsum : (acc.map fun s ↦ ([s ++ [false], s ++ [true]] : List (List Bool)).length).sum =
            2 * acc.length := by
          clear hnd hlen hs_len hcomp hpow hpow' hfm_len hfm_nd hnodup_map
          induction acc with
          | nil => simp
          | cons a t ih => rw [List.map_cons, List.sum_cons, List.length_cons, ih]; simp; omega
        rw [hsum, List.length_append, List.length_singleton, Nat.pow_succ']
        omega
      · rw [List.mem_flatMap] at hs
        obtain ⟨p, hp, hps⟩ := hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hps
        rcases hps with rfl | rfl <;> simp [hs_len p hp]
      · rw [List.length_append, List.length_singleton] at hs
        obtain ⟨s₀, b, rfl⟩ : ∃ s₀ b, s = s₀ ++ [b] := by
          have hne : s ≠ [] := by intro h; simp [h] at hs
          exact ⟨s.dropLast, s.getLast hne, (List.dropLast_append_getLast hne).symm⟩
        have hs0_len : s₀.length = consumed.length := by
          simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hs
          exact hs
        have hs0_mem : s₀ ∈ acc := hcomp s₀ hs0_len fun r hr hsr ↦ by
          have hr' : r < (consumed ++ [u]).length := by simp; omega
          have h1 := hallow r hr' (by
            simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (hs0_len ▸ hr)] using hsr)
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hr] using h1
        rw [List.mem_flatMap]
        refine ⟨s₀, hs0_mem, ?_⟩
        cases b <;> simp
    · have huf : allowed.getD u false = false := Bool.eq_false_of_not_eq_true hu
      simp only [huf, Bool.false_eq_true, ↓reduceIte]
      have hm_len : (acc.map fun s ↦ s ++ [false]).length ≤ dpBudget := by
        rw [List.length_map]; exact hlen.trans hpow'
      rw [List.take_of_length_le hm_len]
      refine ⟨hnodup_map false, ?_, fun s hs ↦ ?_, fun s hs hallow ↦ ?_⟩
      · rw [List.length_map, List.length_append, List.length_singleton]
        exact hlen.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
      · rw [List.mem_map] at hs
        obtain ⟨p, hp, rfl⟩ := hs
        simp [hs_len p hp]
      · rw [List.length_append, List.length_singleton] at hs
        obtain ⟨s₀, b, rfl⟩ : ∃ s₀ b, s = s₀ ++ [b] := by
          have hne : s ≠ [] := by intro h; simp [h] at hs
          exact ⟨s.dropLast, s.getLast hne, (List.dropLast_append_getLast hne).symm⟩
        have hs0_len : s₀.length = consumed.length := by
          simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hs
          exact hs
        have hb : b = false := by
          by_contra hb_ne
          have hbt : b = true := Bool.eq_true_of_not_eq_false hb_ne
          have hr' : consumed.length < (consumed ++ [u]).length := by simp
          have hget_s : (s₀ ++ [b]).getD consumed.length false = true := by
            simp [List.getD_eq_getElem?_getD, hs0_len, hbt]
          have hget_c : (consumed ++ [u]).getD consumed.length 0 = u := by
            simp [List.getD_eq_getElem?_getD]
          have := hallow consumed.length hr' hget_s
          rw [hget_c, huf] at this; contradiction
        subst hb
        rw [List.mem_map]
        refine ⟨s₀, hcomp s₀ hs0_len fun r hr hsr ↦ ?_, rfl⟩
        have hr' : r < (consumed ++ [u]).length := by simp; omega
        have h1 := hallow r hr' (by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (hs0_len ▸ hr)] using hsr)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hr] using h1
  have hfold : ∀ (rem consumed : List ℕ) (acc : List (List Bool)),
      consumed ++ rem = bag → Inv consumed acc → Inv bag (rem.foldl f acc) := by
    intro rem
    induction rem with
    | nil => intro consumed acc heq hi; rw [List.append_nil] at heq; subst heq; exact hi
    | cons u tail ih =>
      intro consumed acc heq hi
      rw [List.foldl_cons]
      have hlen_le : consumed.length + 1 ≤ bag.length := by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_cons] at this
        omega
      refine ih (consumed ++ [u]) (f acc u) (by simpa [List.append_assoc] using heq)
        (hstep consumed u acc ((Nat.pow_le_pow_right (by omega) hlen_le).trans hbd) hi)
  have hfin := hfold bag [] [[]] rfl hbase
  exact ⟨hfin.1, fun sel hsl hallow ↦ hfin.2.2.2 sel hsl hallow⟩

theorem dpState_nodup_length_le {k b w : ℕ} (hb : b ≤ w + 1)
    {l : List DPState} (hnodup : l.Nodup) (hval : ∀ st ∈ l, ValidDPState k b st) :
    l.length ≤ 2 ^ dpBudgetExp k w := by
  classical
  let U := Fin (k + 1) × (Fin b → Bool) × (Fin b → Fin (k + 1))
  let toU : DPState → U := fun st ↦
    (⟨min st.1.1 k, Nat.lt_succ_of_le (min_le_right _ _)⟩,
     fun r ↦ st.1.2.getD r.val false,
     fun r ↦ ⟨min (st.2.getD r.val 0) k, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  have hinj : Set.InjOn toU l.toFinset := by
    intro st₁ h1 st₂ h2 heq
    have hm1 := hval st₁ (List.mem_toFinset.mp h1)
    have hm2 := hval st₂ (List.mem_toFinset.mp h2)
    have hf1 : st₁.1.1 = st₂.1.1 := by
      have hfst := congrArg (fun x : U ↦ x.1.val) heq
      dsimp only [toU] at hfst
      simpa [min_eq_left hm1.1, min_eq_left hm2.1] using hfst
    have hs : st₁.1.2 = st₂.1.2 := by
      refine List.ext_getElem (hm1.2.1.trans hm2.2.1.symm) fun r hr1 hr2 ↦ ?_
      have hget := congrFun (congrArg (fun x : U ↦ x.2.1) heq) ⟨r, hm1.2.1 ▸ hr1⟩
      dsimp only [toU] at hget
      simpa [List.getD_eq_getElem?_getD, hr1, hr2] using hget
    have hc : st₁.2 = st₂.2 := by
      refine List.ext_getElem (hm1.2.2.1.trans hm2.2.2.1.symm) fun r hr1 hr2 ↦ ?_
      have hget := congrArg Fin.val (congrFun (congrArg (fun x : U ↦ x.2.2) heq)
        ⟨r, hm1.2.2.1 ▸ hr1⟩)
      dsimp only [toU] at hget
      have hc1 : st₁.2[r] ≤ k := hm1.2.2.2 st₁.2[r] (List.getElem_mem hr1)
      have hc2 : st₂.2[r] ≤ k := hm2.2.2.2 st₂.2[r] (List.getElem_mem hr2)
      simpa [List.getD_eq_getElem?_getD, hr1, hr2, min_eq_left hc1, min_eq_left hc2] using hget
    exact Prod.ext (Prod.ext hf1 hs) hc
  have hcard_le : l.length ≤ Fintype.card U := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card_of_injOn toU (fun _ _ ↦ Finset.mem_univ _) hinj
  have hU_card : Fintype.card U = (k + 1) * (2 ^ b * (k + 1) ^ b) := by
    simp [U, Fintype.card_prod]
  have hk_lt : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_pow_self (by omega : 1 < 2)).le
  have h2b : 2 ^ b ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) hb
  have hkb : (k + 1) ^ b ≤ 2 ^ ((k + 1) * (w + 1)) := by
    calc (k + 1) ^ b ≤ (k + 1) ^ (w + 1) := Nat.pow_le_pow_right (by omega) hb
      _ ≤ (2 ^ (k + 1)) ^ (w + 1) := Nat.pow_le_pow_left hk_lt _
      _ = 2 ^ ((k + 1) * (w + 1)) := (Nat.pow_mul 2 _ _).symm
  have hprod : (k + 1) * (2 ^ b * (k + 1) ^ b) ≤ 2 ^ dpBudgetExp k w := by
    calc (k + 1) * (2 ^ b * (k + 1) ^ b)
        ≤ 2 ^ (k + 1) * (2 ^ (w + 1) * 2 ^ ((k + 1) * (w + 1))) :=
          Nat.mul_le_mul hk_lt (Nat.mul_le_mul h2b hkb)
      _ = 2 ^ ((k + 1) + ((w + 1) + (k + 1) * (w + 1))) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
      _ = 2 ^ dpBudgetExp k w := by
          congr 1; simp [dpBudgetExp]; ring
  exact hcard_le.trans (hU_card ▸ hprod)

end PlanarDPDefs

/-! ### Part 2: Parent-Tree Subtrees and Forgotten-Vertex Partition -/

section TreePartition

variable {m w : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
  (nodes : List (List Bool × ℕ))

/-- Subtree membership in a well-ordered parent array (`nodes[j].2 < j` for `j > 0`). -/
@[expose] def inSubtree (i j : Fin nodes.length) : Prop :=
  j = i ∨ ∃ hpos : 0 < j.val, ∃ hp : nodes[j].2 < j.val,
    inSubtree i ⟨nodes[j].2, hp.trans j.isLt⟩
  termination_by j.val

lemma inSubtree_refl (i : Fin nodes.length) : inSubtree nodes i i := by
  rw [inSubtree]; exact Or.inl rfl

lemma inSubtree_step {i j : Fin nodes.length} (hpos : 0 < j.val)
    (hp : nodes[j].2 < j.val) (h : inSubtree nodes i ⟨nodes[j].2, hp.trans j.isLt⟩) :
    inSubtree nodes i j := by
  rw [inSubtree]; exact Or.inr ⟨hpos, hp, h⟩

lemma inSubtree_le {i j : Fin nodes.length} (h : inSubtree nodes i j) :
    i.val ≤ j.val := by
  have aux : ∀ k : ℕ, ∀ (j : Fin nodes.length), j.val = k → inSubtree nodes i j →
    i.val ≤ j.val := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j rfl hj
      rw [inSubtree] at hj
      rcases hj with rfl | ⟨_, hp, hpar⟩
      · exact le_rfl
      · exact (ih _ hp _ rfl hpar).trans hp.le
  exact aux j.val j rfl h

lemma inSubtree_trans {i j k : Fin nodes.length}
    (hij : inSubtree nodes i j) (hjk : inSubtree nodes j k) : inSubtree nodes i k := by
  have aux : ∀ r : ℕ, ∀ (k : Fin nodes.length), k.val = r →
      inSubtree nodes j k → inSubtree nodes i k := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro k rfl hjk'
      rw [inSubtree] at hjk'
      rcases hjk' with rfl | ⟨hpos, hp, hpar⟩
      · exact hij
      · exact inSubtree_step nodes hpos hp (ih _ hp _ rfl hpar)
  exact aux k.val k rfl hjk

lemma inSubtree_zero (hne : 0 < nodes.length)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (j : Fin nodes.length) : inSubtree nodes ⟨0, hne⟩ j := by
  have aux : ∀ k : ℕ, ∀ (j : Fin nodes.length), j.val = k → inSubtree nodes ⟨0, hne⟩ j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j rfl
      rcases Nat.eq_zero_or_pos j.val with hj0 | hpos
      · have hj_eq : j = ⟨0, hne⟩ := Fin.ext hj0
        subst hj_eq
        exact inSubtree_refl nodes _
      · exact inSubtree_step nodes hpos (hlt j hpos) (ih _ (hlt j hpos) _ rfl)
  exact aux j.val j rfl

lemma inSubtree_child_unique
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    {i c₁ c₂ j : Fin nodes.length}
    (hc1p : 0 < c₁.val ∧ nodes[c₁].2 = i.val)
    (hc2p : 0 < c₂.val ∧ nodes[c₂].2 = i.val)
    (hj1 : inSubtree nodes c₁ j) (hj2 : inSubtree nodes c₂ j) : c₁ = c₂ := by
  have hi_lt1 : i.val < c₁.val := hc1p.2 ▸ hlt c₁ hc1p.1
  have hi_lt2 : i.val < c₂.val := hc2p.2 ▸ hlt c₂ hc2p.1
  have aux : ∀ r : ℕ, ∀ (j : Fin nodes.length), j.val = r →
      inSubtree nodes c₁ j → inSubtree nodes c₂ j → c₁ = c₂ := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro j rfl hj1' hj2'
      rw [inSubtree] at hj1' hj2'
      rcases hj1' with rfl | ⟨_, hp1, hpar1⟩
      · rcases hj2' with heq | ⟨_, hp2, hpar2⟩
        · exact heq
        · have hle := inSubtree_le nodes hpar2
          dsimp only at hle
          rw [hc1p.2] at hle
          omega
      · rcases hj2' with rfl | ⟨_, hp2, hpar2⟩
        · have hle := inSubtree_le nodes hpar1
          dsimp only at hle
          rw [hc2p.2] at hle
          omega
        · exact ih _ hp1 _ rfl hpar1 (by simpa using hpar2)
  exact aux j.val j rfl hj1 hj2

lemma inSubtree_iff_eq_or_child
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (i j : Fin nodes.length) :
    inSubtree nodes i j ↔
      j = i ∨ ∃ c : Fin nodes.length, 0 < c.val ∧ nodes[c].2 = i.val ∧ inSubtree nodes c j := by
  constructor
  · intro hij
    have aux : ∀ r : ℕ, ∀ (j : Fin nodes.length), j.val = r →
        inSubtree nodes i j →
        j = i ∨ ∃ c : Fin nodes.length, 0 < c.val ∧ nodes[c].2 = i.val ∧
          inSubtree nodes c j := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro j rfl hj
        rw [inSubtree] at hj
        rcases hj with rfl | ⟨hpos, hp, hpar⟩
        · exact Or.inl rfl
        · rcases ih _ hp _ rfl hpar with heq | ⟨c, hcp, hci, hcj⟩
          · right
            refine ⟨j, hpos, congrArg Fin.val heq, inSubtree_refl nodes j⟩
          · right
            refine ⟨c, hcp, hci, inSubtree_step nodes hpos hp hcj⟩
    exact aux j.val j rfl hij
  · rintro (rfl | ⟨c, hcp, hci, hcj⟩)
    · exact inSubtree_refl nodes j
    · have hic : inSubtree nodes i c := inSubtree_step nodes hcp (hlt c hcp) (by
        have hpar : (⟨nodes[c].2, (hlt c hcp).trans c.isLt⟩ : Fin nodes.length) = i :=
          Fin.ext hci
        rw [hpar]; exact inSubtree_refl nodes i)
      exact inSubtree_trans nodes hic hcj

lemma walk_crosses_subtree
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    {i a b : Fin nodes.length} (ha : inSubtree nodes i a) (hb : ¬ inSubtree nodes i b)
    (q : (ParentTree.toSimpleGraph nodes).Walk a b) :
    i ∈ q.support := by
  induction q with
  | nil => exact absurd ha hb
  | @cons a b c hadj tail ih =>
    rw [Walk.support_cons]
    by_cases hbin : inSubtree nodes i b
    · exact List.mem_cons_of_mem _ (ih hbin hb)
    · rw [List.mem_cons]; left
      rcases hadj with ⟨hne, hpa | hpb⟩
      · have ha0 : 0 < a.val := by
          by_contra h0
          have haz : a.val = 0 := by omega
          have hr := hroot (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)
          have hza : nodes[a].2 = a.val := by
            simp only [Fin.getElem_fin, haz]; exact hr
          exact hne (Fin.ext (hza.symm.trans hpa))
        rw [inSubtree] at ha
        rcases ha with rfl | ⟨_, hp, hpar⟩
        · rfl
        · exfalso
          have hpar_eq : (⟨nodes[a].2, hp.trans a.isLt⟩ : Fin nodes.length) = b := Fin.ext hpa
          rw [hpar_eq] at hpar
          exact hbin hpar
      · exfalso
        have hb0 : 0 < b.val := by
          by_contra h0
          have hbz : b.val = 0 := by omega
          have hr := hroot (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)
          have hzb : nodes[b].2 = b.val := by
            simp only [Fin.getElem_fin, hbz]; exact hr
          exact hne.symm (Fin.ext (hzb.symm.trans hpb))
        have hpar_eq : (⟨nodes[b].2, (hlt b hb0).trans b.isLt⟩ : Fin nodes.length) = a :=
          Fin.ext hpb
        exact hbin (inSubtree_step nodes hb0 (hlt b hb0) (hpar_eq ▸ ha))

lemma inSubtree_of_minimal_walk_aux
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    {m a b : Fin nodes.length} (q : (ParentTree.toSimpleGraph nodes).Walk a b)
    (ha : inSubtree nodes m a) (hmin : ∀ z ∈ q.support, m.val ≤ z.val) :
    inSubtree nodes m b := by
  induction q with
  | nil => exact ha
  | @cons x y z hadj tail ih =>
    have hy_in : inSubtree nodes m y := by
      rcases hadj with ⟨hne, hxy | hyx⟩
      · have hx0 : 0 < x.val := by
          by_contra h0
          have hxz : x.val = 0 := by omega
          have hr := hroot (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)
          have hzx : nodes[x].2 = x.val := by simp only [Fin.getElem_fin, hxz]; exact hr
          exact hne (Fin.ext (hzx.symm.trans hxy))
        have hpx : nodes[x].2 < x.val := hlt x hx0
        have hym : m.val ≤ y.val := hmin y (List.mem_cons_of_mem _ tail.start_mem_support)
        have hmx : m.val < x.val := by omega
        rw [inSubtree] at ha
        rcases ha with rfl | ⟨_, _, hpar⟩
        · omega
        · have hpeq : (⟨nodes[x].2, (hlt x hx0).trans x.isLt⟩ : Fin nodes.length) = y :=
            Fin.ext hxy
          exact hpeq ▸ hpar
      · have hy0 : 0 < y.val := by
          by_contra h0
          have hyz : y.val = 0 := by omega
          have hr := hroot (Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt)
          have hzy : nodes[y].2 = y.val := by simp only [Fin.getElem_fin, hyz]; exact hr
          exact hne.symm (Fin.ext (hzy.symm.trans hyx))
        have hpy : nodes[y].2 < y.val := hlt y hy0
        have hpeq : (⟨nodes[y].2, hpy.trans y.isLt⟩ : Fin nodes.length) = x := Fin.ext hyx
        exact inSubtree_step nodes hy0 hpy (hpeq ▸ ha)
    exact ih hy_in (fun w hw ↦ hmin w (List.mem_cons_of_mem _ hw))

lemma inSubtree_of_minimal_walk
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    {m b : Fin nodes.length} (q : (ParentTree.toSimpleGraph nodes).Walk m b)
    (hmin : ∀ z ∈ q.support, m.val ≤ z.val) :
    inSubtree nodes m b :=
  inSubtree_of_minimal_walk_aux nodes hroot hlt q (inSubtree_refl nodes m) hmin

/-- Finset of vertices in bag `i`. -/
@[expose] def bagFinset (n : ℕ) (nodes : List (List Bool × ℕ)) (i : Fin nodes.length) :
    Finset (Fin n) :=
  Finset.univ.filter fun v ↦ nodes[i].1.getD v.val false = true

lemma mem_bagFinset_iff {n : ℕ} {nodes : List (List Bool × ℕ)} {i : Fin nodes.length}
    {v : Fin n} :
    v ∈ bagFinset n nodes i ↔ nodes[i].1.getD v.val false = true := by
  simp [bagFinset]

lemma mem_bagVerts_iff_bagFinset {n : ℕ} {nodes : List (List Bool × ℕ)}
    {i : Fin nodes.length} {u : ℕ} :
    u ∈ bagVerts n nodes[i].1 ↔ ∃ v : Fin n, v.val = u ∧ v ∈ bagFinset n nodes i := by
  rw [mem_bagVerts_iff]
  constructor
  · rintro ⟨hu, hm⟩; exact ⟨⟨u, hu⟩, rfl, mem_bagFinset_iff.mpr hm⟩
  · rintro ⟨v, rfl, hv⟩; exact ⟨v.isLt, mem_bagFinset_iff.mp hv⟩

/-- Minimum tree-decomposition node index whose bag contains vertex `v`. -/
@[expose] noncomputable def topNode {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    (v : Fin n) : Fin nodes.length := by
  classical
  let S := Finset.univ.filter fun i : Fin nodes.length ↦ v ∈ bagFinset n nodes i
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := htd.1.exists_mem_of_vertex v
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_bagFinset_iff.mpr hi⟩⟩
  exact S.min' hne

lemma topNode_mem {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    (v : Fin n) :
    v ∈ bagFinset n nodes (topNode nodes htd v) := by
  classical
  unfold topNode
  have hne : (Finset.univ.filter fun i : Fin nodes.length ↦ v ∈ bagFinset n nodes i).Nonempty := by
    obtain ⟨i, hi⟩ := htd.1.exists_mem_of_vertex v
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_bagFinset_iff.mpr hi⟩⟩
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun i : Fin nodes.length ↦ v ∈ bagFinset n nodes i) hne
  exact (Finset.mem_filter.mp hmem).2

lemma topNode_le {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {v : Fin n} {j : Fin nodes.length} (hj : v ∈ bagFinset n nodes j) :
    (topNode nodes htd v).val ≤ j.val := by
  classical
  unfold topNode
  have hle : _ ≤ j := Finset.min'_le
    (Finset.univ.filter fun i : Fin nodes.length ↦ v ∈ bagFinset n nodes i) j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  exact hle

lemma walk_in_bag_of_mem {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {v : Fin n} {a b : Fin nodes.length}
    (ha : v ∈ bagFinset n nodes a) (hb : v ∈ bagFinset n nodes b) :
    ∃ q : (ParentTree.toSimpleGraph nodes).Walk a b, ∀ z ∈ q.support, v ∈ bagFinset n nodes z := by
  obtain ⟨q0⟩ := htd.1.preconnected_fiber v ⟨a, mem_bagFinset_iff.mp ha⟩
    ⟨b, mem_bagFinset_iff.mp hb⟩
  let ι : (ParentTree.toSimpleGraph nodes).induce
      {i : Fin nodes.length | nodes[i].1.getD v.val false = true} →g
      ParentTree.toSimpleGraph nodes :=
    { toFun := Subtype.val, map_rel' := fun h ↦ h }
  refine ⟨q0.map ι, fun z hz ↦ ?_⟩
  rw [Walk.support_map] at hz
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
  exact mem_bagFinset_iff.mpr y.2

lemma inSubtree_topNode_of_mem {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {v : Fin n} {j : Fin nodes.length} (hj : v ∈ bagFinset n nodes j) :
    inSubtree nodes (topNode nodes htd v) j := by
  obtain ⟨q, hq⟩ := walk_in_bag_of_mem nodes htd (topNode_mem nodes htd v) hj
  exact inSubtree_of_minimal_walk nodes hroot hlt q fun z hz ↦
    topNode_le nodes htd (hq z hz)

/-- Vertices strictly forgotten below node `i` (top bag is strictly below `i`). -/
@[expose] noncomputable def Forgotten {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    (i : Fin nodes.length) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v ↦
    inSubtree nodes i (topNode nodes htd v) ∧ i ≠ topNode nodes htd v

lemma mem_Forgotten_iff {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    (i : Fin nodes.length) (v : Fin n) :
    v ∈ Forgotten nodes htd i ↔
      inSubtree nodes i (topNode nodes htd v) ∧ i ≠ topNode nodes htd v := by
  classical
  simp [Forgotten]

lemma bagFinset_disjoint_Forgotten {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    (i : Fin nodes.length) :
    Disjoint (bagFinset n nodes i) (Forgotten nodes htd i) := by
  rw [Finset.disjoint_left]
  intro v hvb hvf
  rw [mem_Forgotten_iff] at hvf
  have h1 := topNode_le nodes htd hvb
  have h2 := inSubtree_le nodes hvf.1
  exact hvf.2 (Fin.ext (le_antisymm h2 h1))

lemma univ_eq_root_union_Forgotten {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (hne : 0 < nodes.length)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out) :
    (Finset.univ : Finset (Fin n)) =
      bagFinset n nodes ⟨0, hne⟩ ∪ Forgotten nodes htd ⟨0, hne⟩ := by
  ext v
  simp only [Finset.mem_univ, Finset.mem_union, mem_Forgotten_iff, true_iff]
  by_cases hmem : v ∈ bagFinset n nodes ⟨0, hne⟩
  · exact Or.inl hmem
  · right
    refine ⟨inSubtree_zero nodes hne hlt _, ?_⟩
    intro heq
    apply hmem
    rw [heq]
    exact topNode_mem nodes htd v

/-- Vertices newly forgotten when merging child `c` into parent `i`. -/
@[expose] noncomputable def NewForgotten {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    (i c : Fin nodes.length) : Finset (Fin n) :=
  Forgotten nodes htd c ∪ (bagFinset n nodes c \ bagFinset n nodes i)

lemma mem_NewForgotten_inSubtree {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {i c : Fin nodes.length} (hc : 0 < c.val ∧ nodes[c].2 = i.val)
    {v : Fin n} (hv : v ∈ NewForgotten nodes htd i c) :
    inSubtree nodes c (topNode nodes htd v) := by
  rw [NewForgotten, Finset.mem_union, mem_Forgotten_iff, Finset.mem_sdiff] at hv
  rcases hv with ⟨hsub, _⟩ | ⟨hvc, hvni⟩
  · exact hsub
  · have hsub : inSubtree nodes (topNode nodes htd v) c :=
      inSubtree_topNode_of_mem nodes hroot hlt htd hvc
    have hmc : topNode nodes htd v = c := by
      by_contra hne
      rw [inSubtree] at hsub
      rcases hsub with heq | ⟨_, hpc, hpar⟩
      · exact hne heq.symm
      · have hpar_eq : (⟨nodes[c].2, hpc.trans c.isLt⟩ : Fin nodes.length) = i := Fin.ext hc.2
        have hm_in_i : inSubtree nodes (topNode nodes htd v) i := hpar_eq ▸ hpar
        have hm_le_i := inSubtree_le nodes hm_in_i
        have hne_i : topNode nodes htd v ≠ i := fun h ↦
          hvni (h ▸ topNode_mem nodes htd v)
        have hnot_i_m : ¬ inSubtree nodes i (topNode nodes htd v) := fun h ↦ by
          have := inSubtree_le nodes h; omega
        have hic : inSubtree nodes i c := inSubtree_step nodes hc.1 (hlt c hc.1) (by
          have hp_eq : (⟨nodes[c].2, (hlt c hc.1).trans c.isLt⟩ : Fin nodes.length) = i :=
            Fin.ext hc.2
          rw [hp_eq]; exact inSubtree_refl nodes i)
        obtain ⟨q, hq⟩ := walk_in_bag_of_mem nodes htd hvc (topNode_mem nodes htd v)
        exact hvni (hq i (walk_crosses_subtree nodes hroot hlt hic hnot_i_m q))
    rw [hmc]
    exact inSubtree_refl nodes c

lemma newForgotten_not_mem_parent {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {i c : Fin nodes.length} (hc : 0 < c.val ∧ nodes[c].2 = i.val)
    {v : Fin n} (hv : v ∈ NewForgotten nodes htd i c) :
    v ∉ bagFinset n nodes i := by
  intro hvi
  have hsub := mem_NewForgotten_inSubtree nodes hroot hlt htd hc hv
  have hle1 := inSubtree_le nodes hsub
  have hle2 := topNode_le nodes htd hvi
  have hic : i.val < c.val := hc.2 ▸ hlt c hc.1
  omega

lemma newForgotten_sub_Forgotten {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {i c : Fin nodes.length} (hc : 0 < c.val ∧ nodes[c].2 = i.val) :
    NewForgotten nodes htd i c ⊆ Forgotten nodes htd i := by
  intro v hv
  have hsub := mem_NewForgotten_inSubtree nodes hroot hlt htd hc hv
  have hic : inSubtree nodes i c := inSubtree_step nodes hc.1 (hlt c hc.1) (by
    have heq : (⟨nodes[c].2, (hlt c hc.1).trans c.isLt⟩ : Fin nodes.length) = i := Fin.ext hc.2
    rw [heq]; exact inSubtree_refl nodes i)
  have hlt_ic : i.val < c.val := hc.2 ▸ hlt c hc.1
  have hle : c.val ≤ (topNode nodes htd v).val := inSubtree_le nodes hsub
  rw [mem_Forgotten_iff]
  exact ⟨inSubtree_trans nodes hic hsub, fun h ↦ by rw [← h] at hle; omega⟩

lemma forgotten_eq_biUnion_newForgotten {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    (i : Fin nodes.length) :
    Forgotten nodes htd i =
      (Finset.univ.filter fun c : Fin nodes.length ↦ 0 < c.val ∧ nodes[c].2 = i.val).biUnion
        (NewForgotten nodes htd i) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hv
    rw [mem_Forgotten_iff] at hv
    obtain ⟨hsub, hne⟩ := hv
    rw [inSubtree_iff_eq_or_child nodes hlt] at hsub
    rcases hsub with heq | ⟨c, hcp, hci, hsc⟩
    · exact absurd heq.symm hne
    · refine ⟨c, ⟨hcp, hci⟩, ?_⟩
      rw [NewForgotten, Finset.mem_union, mem_Forgotten_iff, Finset.mem_sdiff]
      by_cases hct : c = topNode nodes htd v
      · right
        refine ⟨hct ▸ topNode_mem nodes htd v, fun hvi ↦ ?_⟩
        have hle := topNode_le nodes htd hvi
        have hlt_ic : i.val < c.val := hci ▸ hlt c hcp
        rw [hct] at hlt_ic
        omega
      · exact Or.inl ⟨hsc, hct⟩
  · rintro ⟨c, hc, hvc⟩
    exact newForgotten_sub_Forgotten nodes hroot hlt htd hc hvc

lemma newForgotten_pairwise_disjoint {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {i c₁ c₂ : Fin nodes.length} (hc1 : 0 < c₁.val ∧ nodes[c₁].2 = i.val)
    (hc2 : 0 < c₂.val ∧ nodes[c₂].2 = i.val) (hne : c₁ ≠ c₂) :
    Disjoint (NewForgotten nodes htd i c₁) (NewForgotten nodes htd i c₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact hne (inSubtree_child_unique nodes hlt hc1 hc2
    (mem_NewForgotten_inSubtree nodes hroot hlt htd hc1 hv1)
    (mem_NewForgotten_inSubtree nodes hroot hlt htd hc2 hv2))

lemma adj_mem_of_inSubtree_not {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {k : Fin nodes.length} {u v : Fin n} (huv : G.Adj u v)
    (hk : inSubtree nodes k (topNode nodes htd v))
    (hnot : ¬ inSubtree nodes k (topNode nodes htd u)) :
    u ∈ bagFinset n nodes k := by
  obtain ⟨j, hju, hjv⟩ := htd.1.exists_bag_of_adj huv
  have hju' : u ∈ bagFinset n nodes j := mem_bagFinset_iff.mpr hju
  have hjv' : v ∈ bagFinset n nodes j := mem_bagFinset_iff.mpr hjv
  have hkj : inSubtree nodes k j :=
    inSubtree_trans nodes hk (inSubtree_topNode_of_mem nodes hroot hlt htd hjv')
  obtain ⟨q, hq⟩ := walk_in_bag_of_mem nodes htd hju' (topNode_mem nodes htd u)
  exact hq k (walk_crosses_subtree nodes hroot hlt hkj hnot q)

lemma edge_between_newForgotten_eq {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {i c₁ c₂ : Fin nodes.length} (hc1 : 0 < c₁.val ∧ nodes[c₁].2 = i.val)
    (hc2 : 0 < c₂.val ∧ nodes[c₂].2 = i.val) {u v : Fin n} (huv : G.Adj u v)
    (hu : u ∈ NewForgotten nodes htd i c₁) (hv : v ∈ NewForgotten nodes htd i c₂) :
    c₁ = c₂ := by
  by_contra hne
  have hsub1 := mem_NewForgotten_inSubtree nodes hroot hlt htd hc1 hu
  have hsub2 := mem_NewForgotten_inSubtree nodes hroot hlt htd hc2 hv
  have hnot : ¬ inSubtree nodes c₂ (topNode nodes htd u) := fun h ↦
    hne (inSubtree_child_unique nodes hlt hc1 hc2 hsub1 h)
  have huc2 : u ∈ bagFinset n nodes c₂ :=
    adj_mem_of_inSubtree_not nodes hroot hlt htd huv hsub2 hnot
  have htu_c2 : inSubtree nodes (topNode nodes htd u) c₂ :=
    inSubtree_topNode_of_mem nodes hroot hlt htd huc2
  exact hne (inSubtree_child_unique nodes hlt hc1 hc2
    (inSubtree_trans nodes hsub1 htu_c2) (inSubtree_refl nodes c₂))

lemma edge_bag_to_newForgotten {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {i c : Fin nodes.length} (hc : 0 < c.val ∧ nodes[c].2 = i.val) {u v : Fin n}
    (huv : G.Adj u v) (hu : u ∈ bagFinset n nodes i) (hv : v ∈ NewForgotten nodes htd i c) :
    u ∈ bagFinset n nodes c := by
  have hnot : ¬ inSubtree nodes c (topNode nodes htd u) := by
    intro hsub
    have h1 := inSubtree_le nodes hsub
    have h2 := topNode_le nodes htd hu
    have hic : i.val < c.val := hc.2 ▸ hlt c hc.1
    omega
  exact adj_mem_of_inSubtree_not nodes hroot hlt htd huv
    (mem_NewForgotten_inSubtree nodes hroot hlt htd hc hv) hnot

lemma edge_from_Forgotten {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {k : Fin nodes.length} {u v : Fin n} (huv : G.Adj u v) (hv : v ∈ Forgotten nodes htd k) :
    u ∈ bagFinset n nodes k ∪ Forgotten nodes htd k := by
  rw [Finset.mem_union, mem_Forgotten_iff]
  by_cases hsub : inSubtree nodes k (topNode nodes htd u)
  · by_cases heq : k = topNode nodes htd u
    · exact Or.inl (heq ▸ topNode_mem nodes htd u)
    · exact Or.inr ⟨hsub, heq⟩
  · rw [mem_Forgotten_iff] at hv
    exact Or.inl (adj_mem_of_inSubtree_not nodes hroot hlt htd huv hv.1 hsub)

end TreePartition

section EquationLemmas

/-- Equation lemma for `dpBudgetExp`. -/
theorem dpBudgetExp_def (k w : ℕ) :
    dpBudgetExp k w = (k + 1) * (w + 2) + (w + 1) := rfl

/-- Equation lemma for `bagVerts`. -/
theorem bagVerts_def (m : ℕ) (bagMask : List Bool) :
    bagVerts m bagMask = (List.range m).filter fun u ↦ bagMask.getD u false := rfl

/-- Equation lemma for `allAllowedMasks`. -/
theorem allAllowedMasks_def (allowed : List Bool) (bag : List ℕ) (dpBudget : ℕ) :
    allAllowedMasks allowed bag dpBudget =
      bag.foldl
        (fun acc u ↦
          if allowed.getD u false then
            (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take dpBudget
          else
            (acc.map fun s ↦ s ++ [false]).take dpBudget)
        [[]] := rfl

/-- Equation lemma for `tdDPInit`. -/
theorem tdDPInit_def (allowed : List Bool) (bag : List ℕ) (dpBudget : ℕ) :
    tdDPInit allowed bag dpBudget =
      let b := bag.length
      (allAllowedMasks allowed bag dpBudget).map fun sel ↦ ((0, sel), List.replicate b 0) := rfl

/-- Equation lemma for `selInBag`. -/
theorem selInBag_def (bag : List ℕ) (sel : List Bool) (u : ℕ) :
    selInBag bag sel u =
      (List.range bag.length).any fun r ↦ decide (bag.getD r 0 = u) && sel.getD r false := rfl

/-- Equation lemma for `cntInBag`. -/
theorem cntInBag_def (bag : List ℕ) (cnts : List ℕ) (u : ℕ) :
    cntInBag bag cnts u =
      (List.range bag.length).foldl (fun a r ↦ if bag.getD r 0 = u then cnts.getD r 0 else a)
        0 := rfl

/-- Equation lemma for `tdMergePair`. -/
theorem tdMergePair_def (k : ℕ) (adj : List (List Bool)) (caps : List ℕ)
    (bagP bagC : List ℕ) (stP stC : DPState) :
    tdMergePair k adj caps bagP bagC stP stC =
      let agree := (List.range bagP.length).all fun rp ↦
        let u := bagP.getD rp 0
        !(bagC.any fun v ↦ decide (v = u)) ||
          (stP.1.2.getD rp false == selInBag bagC stC.1.2 u)
      let threshOk := (List.range bagC.length).all fun rc ↦
        let w := bagC.getD rc 0
        (bagP.any fun u ↦ decide (u = w)) ||
          decide (stC.2.getD rc 0 +
            ((List.range bagC.length).filter fun r2 ↦
              stC.1.2.getD r2 false && adjAt adj w (bagC.getD r2 0)).length < caps.getD w 0)
      let forgotInC := ((List.range bagC.length).filter fun rc ↦
        !(bagP.any fun u ↦ decide (u = bagC.getD rc 0)) && stC.1.2.getD rc false).length
      let newFCnt := stP.1.1 + stC.1.1 + forgotInC
      if agree && threshOk && decide (newFCnt ≤ k) then
        let newCnts := (List.range bagP.length).map fun rp ↦
          let u := bagP.getD rp 0
          let fromC := if bagC.any fun v ↦ decide (v = u) then
            let addForg := ((List.range bagC.length).filter fun rc ↦
              !(bagP.any fun v ↦ decide (v = bagC.getD rc 0)) &&
                stC.1.2.getD rc false && adjAt adj u (bagC.getD rc 0)).length
            cntInBag bagC stC.2 u + addForg
          else 0
          stP.2.getD rp 0 + fromC
        some ((newFCnt, stP.1.2), newCnts)
      else none := rfl

/-- Equation lemma for `tdMergeChild`. -/
theorem tdMergeChild_def (k : ℕ) (adj : List (List Bool)) (caps : List ℕ)
    (bagP bagC : List ℕ) (dpBudget : ℕ) (tblP tblC : List DPState) :
    tdMergeChild k adj caps bagP bagC dpBudget tblP tblC =
      let raw := tblP.flatMap fun stP ↦
        tblC.flatMap fun stC ↦
          match tdMergePair k adj caps bagP bagC stP stC with
          | none => []
          | some st => [st]
      (raw.eraseDupsBy fun a b ↦ decide (a = b)).take dpBudget := rfl

/-- Equation lemma for `tdProcessNode`. -/
theorem tdProcessNode_def (m k : ℕ) (adj : List (List Bool)) (allowed : List Bool)
    (caps : List ℕ) (nodes : List (List Bool × ℕ)) (dpBudget : ℕ)
    (tables : List (List DPState)) (i : ℕ) :
    tdProcessNode m k adj allowed caps nodes dpBudget tables i =
      let bagP := bagVerts m (nodes.getD i ([], 0)).1
      let initTbl := tdDPInit allowed bagP dpBudget
      let kids := (List.range nodes.length).filter fun c ↦
        0 < c && decide ((nodes.getD c ([], 0)).2 = i)
      let tbl := kids.foldl
        (fun cur c ↦ tdMergeChild k adj caps bagP
          (bagVerts m (nodes.getD c ([], 0)).1) dpBudget cur (tables.getD c []))
        initTbl
      (List.range tables.length).map fun j ↦ if j = i then tbl else tables.getD j [] := rfl

/-- Equation lemma for `solveTDHarmless`. -/
theorem solveTDHarmless_def (m : ℕ) (adj : List (List Bool)) (allowed : List Bool)
    (caps : List ℕ) (k : ℕ) (nodes : List (List Bool × ℕ)) (dpBudget : ℕ) :
    solveTDHarmless m adj allowed caps k nodes dpBudget =
      if nodes.isEmpty then false
      else
        let initTables : List (List DPState) := List.replicate nodes.length []
        let finalTables := (List.range nodes.length).reverse.foldl
          (tdProcessNode m k adj allowed caps nodes dpBudget) initTables
        let rootTbl := finalTables.getD 0 []
        let bag0 := bagVerts m (nodes.getD 0 ([], 0)).1
        rootTbl.any fun st ↦
          decide (st.1.1 +
            ((List.range bag0.length).filter fun r ↦ st.1.2.getD r false).length = k) &&
          (List.range bag0.length).all fun r ↦
            decide (st.2.getD r 0 +
              ((List.range bag0.length).filter fun r2 ↦
                st.1.2.getD r2 false && adjAt adj (bag0.getD r 0) (bag0.getD r2 0)).length <
              caps.getD (bag0.getD r 0) 0) := rfl

/-- Equation lemma for `bagFinset`. -/
theorem bagFinset_def (n : ℕ) (nodes : List (List Bool × ℕ)) (i : Fin nodes.length) :
    bagFinset n nodes i =
      Finset.univ.filter fun v ↦ nodes[i].1.getD v.val false = true := rfl

end EquationLemmas

end Papers.arxiv_2111_06267
