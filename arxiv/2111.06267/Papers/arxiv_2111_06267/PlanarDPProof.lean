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

public import Papers.arxiv_2111_06267.PlanarDP

import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 7 (Tree-Decomposition DP Proof): Exactness of `solveTDHarmless`

This module proves `solveTDHarmless_iff`: whenever `nodes` is a valid parent-indexed tree
decomposition of width `w_out` (`IsTreeDecompositionOfWidthLe`) and `2 ^ dpBudgetExp k w_out ≤
dpBudget`, `solveTDHarmless` returns `true` if and only if `HasAllowedHarmlessSet` holds.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph

section PlanarDPProof

private lemma bagVerts_length_le_of_td {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    (i : Fin nodes.length) :
    (bagVerts n nodes[i].1).length ≤ w_out + 1 := by
  have hlen : (bagVerts n nodes[i].1).length = (bagFinset n nodes i).card := by
    rw [← List.toFinset_card_of_nodup (bagVerts_nodup n nodes[i].1)]
    refine Finset.card_bij
      (fun u hu ↦ ⟨u, (mem_bagVerts_iff n _ u).mp (List.mem_toFinset.mp hu) |>.1⟩)
      ?_ (fun _ _ _ _ h ↦ congrArg Fin.val h) ?_
    · intro u hu
      exact mem_bagFinset_iff.mpr ((mem_bagVerts_iff n _ u).mp (List.mem_toFinset.mp hu) |>.2)
    · intro v hv
      exact ⟨v.val, List.mem_toFinset.mpr ((mem_bagVerts_iff n _ v.val).mpr
        ⟨v.isLt, mem_bagFinset_iff.mp hv⟩), Fin.ext rfl⟩
  have hnc : (bagFinset n nodes i).card =
      ({v : Fin n | nodes[i].1.getD v.val false = true} : Set (Fin n)).ncard := by
    rw [show ({v : Fin n | nodes[i].1.getD v.val false = true} : Set (Fin n)) =
        ↑(bagFinset n nodes i) by ext v; simp [bagFinset_def], Set.ncard_coe_finset]
  have hle := (htd.2 i).2
  rw [← hnc] at hle
  omega

private lemma mem_bagVerts_lt {n : ℕ} {mask : List Bool} {r : ℕ}
    (hr : r < (bagVerts n mask).length) :
    (bagVerts n mask).getD r 0 < n := by
  have hmem : (bagVerts n mask)[r] ∈ bagVerts n mask := List.getElem_mem hr
  have hlt := ((mem_bagVerts_iff n mask _).mp hmem).1
  simpa [List.getD_eq_getElem?_getD, hr] using hlt

private lemma allAllowedMasks_allowed {allowed : List Bool} {bag : List ℕ} {dpBudget : ℕ}
    {sel : List Bool} (hsel : sel ∈ allAllowedMasks allowed bag dpBudget)
    {r : ℕ} (hr : r < bag.length) (ht : sel.getD r false = true) :
    allowed.getD (bag.getD r 0) false = true := by
  let f : List (List Bool) → ℕ → List (List Bool) := fun acc u ↦
    if allowed.getD u false then
      (acc.flatMap fun s ↦ [s ++ [false], s ++ [true]]).take dpBudget
    else (acc.map fun s ↦ s ++ [false]).take dpBudget
  let Inv (consumed : List ℕ) (acc : List (List Bool)) : Prop :=
    ∀ s ∈ acc, s.length = consumed.length ∧
      ∀ r < consumed.length, s.getD r false = true →
        allowed.getD (consumed.getD r 0) false = true
  have hbase : Inv [] [[]] := by
    intro s hs
    rw [List.mem_singleton] at hs; subst hs
    exact ⟨rfl, fun r hr _ ↦ by simp at hr⟩
  have hstep : ∀ (consumed : List ℕ) (u : ℕ) (acc : List (List Bool)),
      Inv consumed acc → Inv (consumed ++ [u]) (f acc u) := by
    intro consumed u acc hi s hs
    dsimp only [f] at hs
    by_cases hu : allowed.getD u false = true
    · simp only [hu, ↓reduceIte] at hs
      obtain ⟨p, hp, hps⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hs)
      obtain ⟨hplen, hpall⟩ := hi p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hps
      rcases hps with rfl | rfl <;> refine ⟨by simp [hplen], fun r' hr' ht' ↦ ?_⟩
      · simp only [List.length_append, List.length_singleton] at hr'
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr') with hr0 | rfl
        · have h1 := hpall r' hr0 (by
            simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (hplen ▸ hr0)] using ht')
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hr0] using h1
        · simp [List.getD_eq_getElem?_getD, hplen] at ht'
      · simp only [List.length_append, List.length_singleton] at hr'
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr') with hr0 | rfl
        · have h1 := hpall r' hr0 (by
            simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (hplen ▸ hr0)] using ht')
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hr0] using h1
        · simpa [List.getD_eq_getElem?_getD] using hu
    · have huf : allowed.getD u false = false := Bool.eq_false_of_not_eq_true hu
      simp only [huf, Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hs)
      obtain ⟨hplen, hpall⟩ := hi p hp
      refine ⟨by simp [hplen], fun r' hr' ht' ↦ ?_⟩
      simp only [List.length_append, List.length_singleton] at hr'
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr') with hr0 | rfl
      · have h1 := hpall r' hr0 (by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (hplen ▸ hr0)] using ht')
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hr0] using h1
      · simp [List.getD_eq_getElem?_getD, hplen] at ht'
  have hfold : ∀ (rem consumed : List ℕ) (acc : List (List Bool)),
      consumed ++ rem = bag → Inv consumed acc → Inv bag (rem.foldl f acc) := by
    intro rem
    induction rem with
    | nil => intro c a heq hi; rw [List.append_nil] at heq; subst heq; exact hi
    | cons u t ih =>
      intro c a heq hi
      rw [List.foldl_cons]
      exact ih (c ++ [u]) (f a u) (by simpa [List.append_assoc] using heq) (hstep c u a hi)
  exact (hfold bag [] [[]] rfl hbase sel hsel).2 r hr ht

private noncomputable def PForgotten {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    (i : Fin nodes.length) (pkids : List ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v ↦
    ∃ c : Fin nodes.length, c.val ∈ pkids ∧ 0 < c.val ∧ nodes[c].2 = i.val ∧
      v ∈ NewForgotten nodes htd i c

private lemma mem_PForgotten_iff {n w_out : ℕ} {G : SimpleGraph (Fin n)}
    (nodes : List (List Bool × ℕ))
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    (i : Fin nodes.length) (pkids : List ℕ) (v : Fin n) :
    v ∈ PForgotten nodes htd i pkids ↔
      ∃ c : Fin nodes.length, c.val ∈ pkids ∧ 0 < c.val ∧ nodes[c].2 = i.val ∧
        v ∈ NewForgotten nodes htd i c := by
  classical
  simp [PForgotten]

private def RealizesBag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (allowed : List Bool) (caps : Fin n → ℕ) (k : ℕ) (bagMask : List Bool)
    (Fset : Finset (Fin n)) (st : DPState) (S : Finset (Fin n)) : Prop :=
  let bag := bagVerts n bagMask
  (∀ v ∈ S, v ∈ Fset ∨ v.val ∈ bag) ∧
  (∀ v ∈ S, allowed.getD v.val false = true) ∧
  (∀ w ∈ Fset, degIn G S w < caps w) ∧
  st.1.1 = (S ∩ Fset).card ∧
  st.1.1 ≤ k ∧
  st.1.2.length = bag.length ∧
  (∀ r, r < bag.length → (st.1.2.getD r false = true ↔
    ∃ v : Fin n, v.val = bag.getD r 0 ∧ v ∈ S)) ∧
  st.2.length = bag.length ∧
  (∀ r, r < bag.length → st.2.getD r 0 =
    (S.filter fun w ↦ w ∈ Fset ∧ ∃ u : Fin n, u.val = bag.getD r 0 ∧ G.Adj u w).card)

private def TableRealizes {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (allowed : List Bool) (caps : Fin n → ℕ) (k : ℕ) (bagMask : List Bool)
    (Fset : Finset (Fin n)) (tbl : List DPState) : Prop :=
  tbl.Nodup ∧
  (∀ st ∈ tbl, ∃ S : Finset (Fin n), RealizesBag G allowed caps k bagMask Fset st S) ∧
  (∀ S : Finset (Fin n),
    (∀ v ∈ S, v ∈ Fset ∨ v.val ∈ bagVerts n bagMask) →
    (∀ v ∈ S, allowed.getD v.val false = true) →
    (∀ w ∈ Fset, degIn G S w < caps w) →
    (S ∩ Fset).card ≤ k →
    ∃ st ∈ tbl, RealizesBag G allowed caps k bagMask Fset st S)

private lemma validDPState_of_realizes {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {allowed : List Bool} {caps : Fin n → ℕ} {k : ℕ} {bagMask : List Bool}
    {Fset : Finset (Fin n)} {st : DPState} {S : Finset (Fin n)}
    (h : RealizesBag G allowed caps k bagMask Fset st S) :
    ValidDPState k (bagVerts n bagMask).length st := by
  refine ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, fun c hc ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
  have hr' : r < (bagVerts n bagMask).length := h.2.2.2.2.2.2.2.1 ▸ hr
  have hcnt := h.2.2.2.2.2.2.2.2 r hr'
  have hget : st.2[r] = st.2.getD r 0 := by simp [List.getD_eq_getElem?_getD, hr]
  rw [hget, hcnt]
  have hsub : (S.filter fun w ↦ w ∈ Fset ∧
      ∃ u : Fin n, u.val = (bagVerts n bagMask).getD r 0 ∧ G.Adj u w) ⊆ S ∩ Fset := by
    intro w hw
    rw [Finset.mem_filter] at hw
    exact Finset.mem_inter.mpr ⟨hw.1, hw.2.1⟩
  exact (Finset.card_le_card hsub).trans (h.2.2.2.1 ▸ h.2.2.2.2.1)

private lemma bag_filter_card_eq {n : ℕ} {bag : List ℕ} (hnodup : bag.Nodup)
    (hlt : ∀ r, r < bag.length → bag.getD r 0 < n)
    {S : Finset (Fin n)} {sel : List Bool}
    (hsel : ∀ r, r < bag.length →
      (sel.getD r false = true ↔ ∃ v : Fin n, v.val = bag.getD r 0 ∧ v ∈ S))
    (Q : ℕ → Bool) :
    ((List.range bag.length).filter fun r ↦ sel.getD r false && Q (bag.getD r 0)).length =
      (S.filter fun v : Fin n ↦ v.val ∈ bag ∧ Q v.val = true).card := by
  have hnd : ((List.range bag.length).filter fun r ↦
      sel.getD r false && Q (bag.getD r 0)).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun r hr ↦ ⟨bag.getD r 0, hlt r (by
      rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hr; exact hr.1)⟩)
    ?_ ?_ ?_
  · intro r hr
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true] at hr
    obtain ⟨v, hveq, hvS⟩ := (hsel r hr.1).mp hr.2.1
    have hveq' : v = ⟨bag.getD r 0, hlt r hr.1⟩ := Fin.ext hveq
    subst hveq'
    refine Finset.mem_filter.mpr ⟨hvS, ?_, hr.2.2⟩
    simp [List.getD_eq_getElem?_getD, hr.1]
  · intro r₁ h1 r₂ h2 heq
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at h1 h2
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact hnodup.getElem_inj_iff.mp (by
      simpa [List.getD_eq_getElem?_getD, h1.1, h2.1] using hval)
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hv.2.1
    have hgetD : bag.getD r 0 = v.val := by simpa [List.getD_eq_getElem?_getD, hr] using hget
    have hselr : sel.getD r false = true := (hsel r hr).mpr ⟨v, hgetD.symm, hv.1⟩
    refine ⟨r, ?_, Fin.ext hgetD⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true]
    exact ⟨hr, hselr, hgetD ▸ hv.2.2⟩

private lemma degIn_eq_cnt_add_bag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (allowed : List Bool) (caps : Fin n → ℕ) (k : ℕ)
    (bagMask : List Bool) (Fset : Finset (Fin n))
    (hdisj : ∀ v : Fin n, v ∈ Fset → v.val ∉ bagVerts n bagMask)
    {st : DPState} {S : Finset (Fin n)} (hreal : RealizesBag G allowed caps k bagMask Fset st S)
    {r : ℕ} (hr : r < (bagVerts n bagMask).length) :
    let bag := bagVerts n bagMask
    let w : Fin n := ⟨bag.getD r 0, mem_bagVerts_lt hr⟩
    degIn G S w = st.2.getD r 0 +
      ((List.range bag.length).filter fun r2 ↦
        st.1.2.getD r2 false && adjAt adj w.val (bag.getD r2 0)).length := by
  dsimp only
  let bag := bagVerts n bagMask
  let w : Fin n := ⟨bag.getD r 0, mem_bagVerts_lt hr⟩
  have h1 : st.2.getD r 0 = (S.filter fun u ↦ u ∈ Fset ∧ G.Adj w u).card := by
    rw [hreal.2.2.2.2.2.2.2.2 r hr]
    congr 1; ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨huS, huF, u', hu'eq, hadj⟩
      exact ⟨huS, huF, Fin.ext (show w.val = u'.val from hu'eq.symm) ▸ hadj⟩
    · rintro ⟨huS, huF, hadj⟩
      exact ⟨huS, huF, w, rfl, hadj⟩
  have h2 : ((List.range bag.length).filter fun r2 ↦
      st.1.2.getD r2 false && adjAt adj w.val (bag.getD r2 0)).length =
      (S.filter fun u : Fin n ↦ u.val ∈ bag ∧ G.Adj w u).card := by
    have hsub := bag_filter_card_eq (bagVerts_nodup n bagMask)
      (fun r' hr' ↦ mem_bagVerts_lt hr') hreal.2.2.2.2.2.2.1 (fun u ↦ adjAt adj w.val u)
    rw [hsub]
    congr 1; ext u
    dsimp only [bag]
    simp only [Finset.mem_filter, hadj w u, decide_eq_true_eq]
  rw [degIn_eq_card_filter]
  have hpart : S.filter (G.Adj w) =
      (S.filter fun u ↦ u ∈ Fset ∧ G.Adj w u) ∪
        (S.filter fun u : Fin n ↦ u.val ∈ bag ∧ G.Adj w u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨huS, hadju⟩
      rcases hreal.1 u huS with huF | hub
      · exact Or.inl ⟨huS, huF, hadju⟩
      · exact Or.inr ⟨huS, hub, hadju⟩
    · rintro (⟨huS, _, hadju⟩ | ⟨huS, _, hadju⟩) <;> exact ⟨huS, hadju⟩
  have hdisj_f : Disjoint (S.filter fun u ↦ u ∈ Fset ∧ G.Adj w u)
      (S.filter fun u : Fin n ↦ u.val ∈ bag ∧ G.Adj w u) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [Finset.mem_filter] at hu1 hu2
    exact hdisj u hu1.2.1 hu2.2.1
  change (S.filter (G.Adj w)).card = _
  rw [hpart, Finset.card_union_of_disjoint hdisj_f, h1, h2]

private lemma tdDPInit_spec {n w_out : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (allowed : List Bool) (caps : Fin n → ℕ) (k dpBudget : ℕ) (bagMask : List Bool)
    (hwid : (bagVerts n bagMask).length ≤ w_out + 1)
    (hbd : 2 ^ dpBudgetExp k w_out ≤ dpBudget) :
    TableRealizes G allowed caps k bagMask ∅
      (tdDPInit allowed (bagVerts n bagMask) dpBudget) := by
  let bag := bagVerts n bagMask
  have hpow : 2 ^ bag.length ≤ dpBudget := by
    have hexp : bag.length ≤ dpBudgetExp k w_out := by
      rw [dpBudgetExp_def]; nlinarith
    exact (Nat.pow_le_pow_right (by omega) hexp).trans hbd
  obtain ⟨hnd, hmem_all⟩ := allAllowedMasks_nodup_and_mem hpow
  refine ⟨?_, ?_, ?_⟩
  · exact hnd.map fun a b h ↦ by
      have := congrArg (fun st : DPState ↦ st.1.2) h
      exact this
  · intro st hst
    rw [tdDPInit_def, List.mem_map] at hst
    obtain ⟨sel, hsel, rfl⟩ := hst
    have hslen := validDPState_allAllowedMasks sel hsel
    let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
      ∃ r : ℕ, r < bag.length ∧ bag.getD r 0 = v.val ∧ sel.getD r false = true
    refine ⟨S, fun v hv ↦ ?_, fun v hv ↦ ?_, fun _ hw ↦ by simp at hw, by simp, Nat.zero_le _,
        hslen, fun r hr ↦ ?_, List.length_replicate, fun r hr ↦ ?_⟩
    · right
      obtain ⟨r, hr, heq, _⟩ := (Finset.mem_filter.mp hv).2
      rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
      exact List.getElem_mem hr
    · obtain ⟨r, hr, heq, htr⟩ := (Finset.mem_filter.mp hv).2
      rw [← heq]
      exact allAllowedMasks_allowed hsel hr htr
    · constructor
      · intro hsr
        refine ⟨⟨bag.getD r 0, mem_bagVerts_lt hr⟩, rfl,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, rfl, hsr⟩⟩
      · rintro ⟨v, hveq, hvS⟩
        obtain ⟨r', hr', hveq', hsr'⟩ := (Finset.mem_filter.mp hvS).2
        have hreq : r' = r := (bagVerts_nodup n bagMask).getElem_inj_iff.mp (by
          simpa [List.getD_eq_getElem?_getD, hr, hr'] using (hveq'.trans hveq))
        exact hreq ▸ hsr'
    · simp [List.getD_eq_getElem?_getD, hr]
  · intro S hsub hall _ _
    let sel : List Bool := (List.range bag.length).map fun r ↦
      decide (∃ v : Fin n, v.val = bag.getD r 0 ∧ v ∈ S)
    have hslen : sel.length = bag.length := by simp [sel]
    have hsel_mem : sel ∈ allAllowedMasks allowed bag dpBudget := by
      refine hmem_all sel hslen fun r hr htr ↦ ?_
      simp only [sel, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hr, Option.map_some, Option.getD_some, decide_eq_true_eq] at htr
      obtain ⟨v, hveq, hvS⟩ := htr
      have hall_r := hall v hvS
      simpa [hveq] using hall_r
    refine ⟨((0, sel), List.replicate bag.length 0), ?_, ?_⟩
    · rw [tdDPInit_def, List.mem_map]; exact ⟨sel, hsel_mem, rfl⟩
    · refine ⟨hsub, hall, fun _ hw ↦ by simp at hw, by simp, Nat.zero_le _, hslen, fun r hr ↦ ?_,
          List.length_replicate, fun r _ ↦ ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
          Option.map_some, Option.getD_some, decide_eq_true_eq]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, Finset.notMem_empty,
          false_and, Finset.filter_false, Finset.card_empty]
        split_ifs <;> simp

private lemma tdMergePair_sound {n w_out : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (allowed : List Bool) (caps : Fin n → ℕ) (capsList : List ℕ)
    (hcaps : ∀ v : Fin n, capsList.getD v.val 0 = caps v) (k : ℕ)
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {i c : Fin nodes.length} (hc : 0 < c.val ∧ nodes[c].2 = i.val)
    (pkids : List ℕ) (hc_nmem : c.val ∉ pkids)
    {stP stC st' : DPState} {S₁ S₂ : Finset (Fin n)}
    (hP : RealizesBag G allowed caps k nodes[i].1 (PForgotten nodes htd i pkids) stP S₁)
    (hC : RealizesBag G allowed caps k nodes[c].1 (Forgotten nodes htd c) stC S₂)
    (hm : tdMergePair k adj capsList (bagVerts n nodes[i].1) (bagVerts n nodes[c].1) stP stC =
      some st') :
    RealizesBag G allowed caps k nodes[i].1
      (PForgotten nodes htd i pkids ∪ NewForgotten nodes htd i c) st' (S₁ ∪ S₂) := by
  let bagP := bagVerts n nodes[i].1
  let bagC := bagVerts n nodes[c].1
  let F1 := PForgotten nodes htd i pkids
  let FC := Forgotten nodes htd c
  let NF := NewForgotten nodes htd i c
  have hF1_sub : F1 ⊆ Forgotten nodes htd i := by
    intro v hv
    rw [mem_PForgotten_iff] at hv
    obtain ⟨c', _, hc'p, hc'i, hvnf⟩ := hv
    exact newForgotten_sub_Forgotten nodes hroot hlt htd ⟨hc'p, hc'i⟩ hvnf
  have hF1_disj_bagP : ∀ v : Fin n, v ∈ F1 → v.val ∉ bagP := fun v hvF hvb ↦
    Finset.disjoint_left.mp (bagFinset_disjoint_Forgotten nodes htd i)
      (by obtain ⟨u, hu, hub⟩ := mem_bagVerts_iff_bagFinset.mp hvb; exact Fin.ext hu ▸ hub)
      (hF1_sub hvF)
  have hFC_disj_bagC : ∀ v : Fin n, v ∈ FC → v.val ∉ bagC := fun v hvF hvb ↦
    Finset.disjoint_left.mp (bagFinset_disjoint_Forgotten nodes htd c)
      (by obtain ⟨u, hu, hub⟩ := mem_bagVerts_iff_bagFinset.mp hvb; exact Fin.ext hu ▸ hub)
      hvF
  have hF1_disj_NF : Disjoint F1 NF := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_PForgotten_iff] at hv1
    obtain ⟨c', hc'm, hc'p, hc'i, hvnf⟩ := hv1
    have hsub1 := mem_NewForgotten_inSubtree nodes hroot hlt htd ⟨hc'p, hc'i⟩ hvnf
    have hsub2 := mem_NewForgotten_inSubtree nodes hroot hlt htd hc hv2
    have heq := inSubtree_child_unique nodes hlt ⟨hc'p, hc'i⟩ hc hsub1 hsub2
    subst heq
    exact hc_nmem hc'm
  have hNF_disj_bagP : ∀ v : Fin n, v ∈ NF → v.val ∉ bagP := fun v hv hvb ↦
    newForgotten_not_mem_parent nodes hroot hlt htd hc hv (by
      obtain ⟨u, hu, hub⟩ := mem_bagVerts_iff_bagFinset.mp hvb; exact Fin.ext hu ▸ hub)
  rw [tdMergePair_def] at hm
  dsimp only at hm
  split_ifs at hm with hcond
  simp only [Option.some.injEq] at hm
  subst hm
  obtain ⟨h12, hfc_le_b⟩ := (Bool.and_eq_true _ _).mp hcond
  obtain ⟨hagree_b, hthresh_b⟩ := (Bool.and_eq_true _ _).mp h12
  have hfc_le := decide_eq_true_eq.mp hfc_le_b
  have hagree : ∀ rp, rp < bagP.length →
      bagP.getD rp 0 ∈ bagC →
      stP.1.2.getD rp false = selInBag bagC stC.1.2 (bagP.getD rp 0) := by
    intro rp hrp hmem
    have h1 := (List.all_eq_true.mp hagree_b) rp (List.mem_range.mpr hrp)
    change (!(bagC.any fun v ↦ decide (v = bagP.getD rp 0)) ||
      (stP.1.2.getD rp false == selInBag bagC stC.1.2 (bagP.getD rp 0))) = true at h1
    have hmem_any : (bagC.any fun v ↦ decide (v = bagP.getD rp 0)) = true :=
      List.any_eq_true.mpr ⟨bagP.getD rp 0, hmem, decide_eq_true rfl⟩
    simp only [hmem_any, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
    exact h1
  have hagree_fin : ∀ v : Fin n, v.val ∈ bagP → v.val ∈ bagC → (v ∈ S₁ ↔ v ∈ S₂) := by
    intro v hvP hvC
    obtain ⟨rp, hrp, hgrp⟩ := List.mem_iff_getElem.mp hvP
    have hgrpD : bagP.getD rp 0 = v.val := by simpa [List.getD_eq_getElem?_getD, hrp] using hgrp
    obtain ⟨rc, hrc, hgrc⟩ := List.mem_iff_getElem.mp hvC
    have hgrcD : bagC.getD rc 0 = v.val := by simpa [List.getD_eq_getElem?_getD, hrc] using hgrc
    have hsel_eq := hagree rp hrp (hgrpD ▸ hvC)
    rw [hgrpD, ← hgrcD, selInBag_getD (bagVerts_nodup n nodes[c].1) stC.1.2 hrc] at hsel_eq
    have h1 : stP.1.2.getD rp false = true ↔ v ∈ S₁ := by
      rw [hP.2.2.2.2.2.2.1 rp hrp, hgrpD]
      exact ⟨fun ⟨u, hu, huS⟩ ↦ Fin.ext hu ▸ huS, fun hvS ↦ ⟨v, rfl, hvS⟩⟩
    have h2 : stC.1.2.getD rc false = true ↔ v ∈ S₂ := by
      rw [hC.2.2.2.2.2.2.1 rc hrc, hgrcD]
      exact ⟨fun ⟨u, hu, huS⟩ ↦ Fin.ext hu ▸ huS, fun hvS ↦ ⟨v, rfl, hvS⟩⟩
    rw [← h1, hsel_eq, h2]
  have hS_split : ∀ v : Fin n, v ∈ S₂ → v ∈ NF ∨ (v.val ∈ bagP ∧ v.val ∈ bagC) := by
    intro v hv2
    rcases hC.1 v hv2 with hvFC | hvC
    · exact Or.inl (Finset.mem_union_left _ hvFC)
    · by_cases hvP : v.val ∈ bagP
      · exact Or.inr ⟨hvP, hvC⟩
      · left; refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, fun hvbi ↦ hvP ?_⟩)
        · obtain ⟨u, hu, hub⟩ := mem_bagVerts_iff_bagFinset.mp hvC
          exact Fin.ext hu ▸ hub
        · exact (mem_bagVerts_iff n _ v.val).mpr ⟨v.isLt, mem_bagFinset_iff.mp hvbi⟩
  have hS1_disj_NF : Disjoint S₁ NF := by
    rw [Finset.disjoint_left]
    intro v hv1 hvNF
    rcases hP.1 v hv1 with hvF1 | hvP
    · exact Finset.disjoint_left.mp hF1_disj_NF hvF1 hvNF
    · exact hNF_disj_bagP v hvNF hvP
  have hS2_disj_F1 : Disjoint S₂ F1 := by
    rw [Finset.disjoint_left]
    intro v hv2 hvF1
    rcases hS_split v hv2 with hvNF | ⟨hvP, _⟩
    · exact Finset.disjoint_left.mp hF1_disj_NF hvF1 hvNF
    · exact hF1_disj_bagP v hvF1 hvP
  have hS2_bagP : ∀ v : Fin n, v.val ∈ bagP → (v ∈ S₂ ↔ v ∈ S₁ ∧ v.val ∈ bagC) := by
    intro v hvP
    constructor
    · intro hv2
      rcases hS_split v hv2 with hvNF | ⟨_, hvC⟩
      · exact absurd hvP (hNF_disj_bagP v hvNF)
      · exact ⟨(hagree_fin v hvP hvC).mpr hv2, hvC⟩
    · rintro ⟨hv1, hvC⟩
      exact (hagree_fin v hvP hvC).mp hv1
  have hNF_in_bagC : ∀ v : Fin n, v ∈ S₂ → v ∈ NF →
      v ∈ FC ∨ (v.val ∈ bagC ∧ v.val ∉ bagP) := by
    intro v hv2 hvNF
    rcases hC.1 v hv2 with hvFC | hvC
    · exact Or.inl hvFC
    · exact Or.inr ⟨hvC, fun hvP ↦ hNF_disj_bagP v hvNF hvP⟩
  have hfc_eq : stP.1.1 + stC.1.1 + ((List.range bagC.length).filter fun rc ↦
      !(bagP.any fun u ↦ decide (u = bagC.getD rc 0)) && stC.1.2.getD rc false).length =
      ((S₁ ∪ S₂) ∩ (F1 ∪ NF)).card := by
    symm
    have hfilt_bagC : ((List.range bagC.length).filter fun rc ↦
        !(bagP.any fun u ↦ decide (u = bagC.getD rc 0)) && stC.1.2.getD rc false).length =
        (S₂.filter fun v : Fin n ↦ v.val ∈ bagC ∧ v.val ∉ bagP).card := by
      have hcomm : ((List.range bagC.length).filter fun rc ↦
          !(bagP.any fun u ↦ decide (u = bagC.getD rc 0)) && stC.1.2.getD rc false) =
          (List.range bagC.length).filter fun rc ↦
          stC.1.2.getD rc false && !(bagP.any fun u ↦ decide (u = bagC.getD rc 0)) := by
        refine List.filter_congr fun rc _ ↦ Bool.and_comm _ _
      rw [hcomm, bag_filter_card_eq (bagVerts_nodup n nodes[c].1) (fun r hr ↦ mem_bagVerts_lt hr)
        hC.2.2.2.2.2.2.1 (fun x ↦ !(bagP.any fun u ↦ decide (u = x)))]
      congr 1; ext v
      simp only [Finset.mem_filter, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun hm ↦ h3 v.val hm rfl⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x hx heq ↦ h3 (heq ▸ hx)⟩⟩
    rw [hfilt_bagC, hP.2.2.2.1, hC.2.2.2.1]
    have hdecomp : (S₁ ∪ S₂) ∩ (F1 ∪ NF) =
        (S₁ ∩ F1) ∪ ((S₂ ∩ FC) ∪ (S₂.filter fun v : Fin n ↦ v.val ∈ bagC ∧ v.val ∉ bagP)) := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hv1 | hv2, hvF1 | hvNF⟩
        · exact Or.inl ⟨hv1, hvF1⟩
        · exact absurd hvNF (Finset.disjoint_left.mp hS1_disj_NF hv1)
        · exact absurd hvF1 (Finset.disjoint_left.mp hS2_disj_F1 hv2)
        · rcases hNF_in_bagC v hv2 hvNF with hvFC | ⟨hvC, hvnP⟩
          · exact Or.inr (Or.inl ⟨hv2, hvFC⟩)
          · exact Or.inr (Or.inr ⟨hv2, hvC, hvnP⟩)
      · rintro (⟨hv1, hvF1⟩ | (⟨hv2, hvFC⟩ | ⟨hv2, hvC, hvnP⟩))
        · exact ⟨Or.inl hv1, Or.inl hvF1⟩
        · exact ⟨Or.inr hv2, Or.inr (Finset.mem_union_left _ hvFC)⟩
        · refine ⟨Or.inr hv2, Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩))⟩
          · obtain ⟨u, hu, hub⟩ := mem_bagVerts_iff_bagFinset.mp hvC; exact Fin.ext hu ▸ hub
          · intro hbi; exact hvnP ((mem_bagVerts_iff n _ v.val).mpr ⟨v.isLt,
            mem_bagFinset_iff.mp hbi⟩)
    rw [hdecomp, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · ring
    · rw [Finset.disjoint_left]; intro v hv1 hv2
      rw [Finset.mem_inter] at hv1; rw [Finset.mem_filter] at hv2
      exact hFC_disj_bagC v hv1.2 hv2.2.1
    · rw [Finset.disjoint_left]; intro v hv1 hv2
      rw [Finset.mem_inter] at hv1
      rcases Finset.mem_union.mp hv2 with h2 | h2
      · rw [Finset.mem_inter] at h2
        exact Finset.disjoint_left.mp hF1_disj_NF hv1.2 (Finset.mem_union_left _ h2.2)
      · rw [Finset.mem_filter] at h2
        exact Finset.disjoint_left.mp hS2_disj_F1 h2.1 hv1.2
  refine ⟨?_, ?_, ?_, hfc_eq, hfc_le, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases hP.1 v hv1 with h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr h
    · rcases hS_split v hv2 with h | ⟨h, _⟩
      · exact Or.inl (Finset.mem_union_right _ h)
      · exact Or.inr h
  · intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact hP.2.1 v hv1
    · exact hC.2.1 v hv2
  · intro w hw
    rcases Finset.mem_union.mp hw with hwF1 | hwNF
    · have hsub_nbr : ((S₁ ∪ S₂).filter (G.Adj w)) = (S₁.filter (G.Adj w)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hu1 | hu2, hadju⟩
          · exact ⟨hu1, hadju⟩
          · rcases hS_split u hu2 with huNF | ⟨huP, huC⟩
            · exfalso
              rw [mem_PForgotten_iff] at hwF1
              obtain ⟨c', hc'm, hc'p, hc'i, hunf⟩ := hwF1
              have heq := edge_between_newForgotten_eq nodes hroot hlt htd ⟨hc'p, hc'i⟩ hc
                hadju hunf huNF
              subst heq
              exact hc_nmem hc'm
            · exact ⟨(hagree_fin u huP huC).mpr hu2, hadju⟩
        · rintro ⟨hu1, hadju⟩; exact ⟨Or.inl hu1, hadju⟩
      rw [degIn_eq_card_filter, hsub_nbr, ← degIn_eq_card_filter]
      exact hP.2.2.1 w hwF1
    · have hsub_nbr : ((S₁ ∪ S₂).filter (G.Adj w)) = (S₂.filter (G.Adj w)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hu1 | hu2, hadju⟩
          · rcases hP.1 u hu1 with huF1 | huP
            · exfalso
              rw [mem_PForgotten_iff] at huF1
              obtain ⟨c', hc'm, hc'p, hc'i, hunf⟩ := huF1
              have heq := edge_between_newForgotten_eq nodes hroot hlt htd ⟨hc'p, hc'i⟩ hc
                hadju.symm hunf hwNF
              subst heq; exact hc_nmem hc'm
            · obtain ⟨u', hu', hub⟩ := mem_bagVerts_iff_bagFinset.mp huP
              have hu_bi : u ∈ bagFinset n nodes i := Fin.ext hu' ▸ hub
              have hu_bc : u ∈ bagFinset n nodes c :=
                edge_bag_to_newForgotten nodes hroot hlt htd hc hadju.symm hu_bi hwNF
              have huC : u.val ∈ bagC :=
                (mem_bagVerts_iff n _ u.val).mpr ⟨u.isLt, mem_bagFinset_iff.mp hu_bc⟩
              exact ⟨(hagree_fin u huP huC).mp hu1, hadju⟩
          · exact ⟨hu2, hadju⟩
        · rintro ⟨hu2, hadju⟩; exact ⟨Or.inr hu2, hadju⟩
      rw [degIn_eq_card_filter, hsub_nbr, ← degIn_eq_card_filter]
      rcases Finset.mem_union.mp hwNF with hwFC | hwdiff
      · exact hC.2.2.1 w hwFC
      · rw [Finset.mem_sdiff] at hwdiff
        have hwc : w.val ∈ bagC :=
          (mem_bagVerts_iff n _ w.val).mpr ⟨w.isLt, mem_bagFinset_iff.mp hwdiff.1⟩
        have hwnp : w.val ∉ bagP := fun hwp ↦ hwdiff.2 (by
          obtain ⟨u, hu, hub⟩ := mem_bagVerts_iff_bagFinset.mp hwp; exact Fin.ext hu ▸ hub)
        obtain ⟨rc, hrc, hgrc⟩ := List.mem_iff_getElem.mp hwc
        have hgrcD : bagC.getD rc 0 = w.val := by
          simpa [List.getD_eq_getElem?_getD, hrc] using hgrc
        have hdeg0 := degIn_eq_cnt_add_bag G adj hadj allowed caps k nodes[c].1 FC
          hFC_disj_bagC hC hrc
        have hweq : (⟨bagC.getD rc 0, mem_bagVerts_lt hrc⟩ : Fin n) = w := Fin.ext hgrcD
        change degIn G S₂ ⟨bagC.getD rc 0, mem_bagVerts_lt hrc⟩ = stC.2.getD rc 0 +
            ((List.range bagC.length).filter fun r2 ↦
              stC.1.2.getD r2 false && adjAt adj (bagC.getD rc 0) (bagC.getD r2 0)).length
          at hdeg0
        rw [hweq, hgrcD] at hdeg0
        have hth := (List.all_eq_true.mp hthresh_b) rc (List.mem_range.mpr hrc)
        change ((bagP.any fun u ↦ decide (u = bagC.getD rc 0)) ||
            decide (stC.2.getD rc 0 + ((List.range bagC.length).filter fun r2 ↦
              stC.1.2.getD r2 false && adjAt adj (bagC.getD rc 0) (bagC.getD r2 0)).length <
              capsList.getD (bagC.getD rc 0) 0)) = true at hth
        have hnot_any : (bagP.any fun u ↦ decide (u = bagC.getD rc 0)) = false := by
          simp only [List.any_eq_false, decide_eq_true_eq]
          intro u hu heq; exact hwnp (hgrcD ▸ heq ▸ hu)
        simp only [hnot_any, Bool.false_or, decide_eq_true_eq] at hth
        rw [hgrcD, hcaps w] at hth
        omega
  · exact hP.2.2.2.2.2.1
  · intro rp hrp
    rw [hP.2.2.2.2.2.2.1 rp hrp]
    constructor
    · rintro ⟨v, hveq, hv1⟩; exact ⟨v, hveq, Finset.mem_union_left _ hv1⟩
    · rintro ⟨v, hveq, hv12⟩
      refine ⟨v, hveq, ?_⟩
      rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · exact hv1
      · have hvP : v.val ∈ bagP := hveq ▸ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrp, Option.getD_some]
          exact List.getElem_mem hrp)
        exact ((hS2_bagP v hvP).mp hv2).1
  · simp
  · intro rp hrp
    conv_lhs =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hrp,
        Option.map_some, Option.getD_some]
    let u : Fin n := ⟨bagP.getD rp 0, mem_bagVerts_lt hrp⟩
    have hF1_part : stP.2.getD rp 0 =
        ((S₁ ∪ S₂).filter fun w ↦ w ∈ F1 ∧
          ∃ u' : Fin n, u'.val = bagP.getD rp 0 ∧ G.Adj u' w).card := by
      rw [hP.2.2.2.2.2.2.2.2 rp hrp]
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hw1, hwF1, hu⟩; exact ⟨Or.inl hw1, hwF1, hu⟩
      · rintro ⟨hw1 | hw2, hwF1, hu⟩
        · exact ⟨hw1, hwF1, hu⟩
        · exact absurd hwF1 (Finset.disjoint_left.mp hS2_disj_F1 hw2)
    have hNF_part : (if (bagC.any fun v ↦ decide (v = bagP.getD rp 0)) then
        cntInBag bagC stC.2 (bagP.getD rp 0) +
          ((List.range bagC.length).filter fun rc ↦
            !(bagP.any fun v ↦ decide (v = bagC.getD rc 0)) &&
              stC.1.2.getD rc false && adjAt adj (bagP.getD rp 0) (bagC.getD rc 0)).length
        else 0) =
        ((S₁ ∪ S₂).filter fun w ↦ w ∈ NF ∧
          ∃ u' : Fin n, u'.val = bagP.getD rp 0 ∧ G.Adj u' w).card := by
      by_cases huc : bagP.getD rp 0 ∈ bagC
      · have hany : (bagC.any fun v ↦ decide (v = bagP.getD rp 0)) = true :=
          List.any_eq_true.mpr ⟨bagP.getD rp 0, huc, decide_eq_true rfl⟩
        simp only [hany, ↓reduceIte]
        obtain ⟨rc, hrc, hgrc⟩ := List.mem_iff_getElem.mp huc
        have hgrcD : bagC.getD rc 0 = bagP.getD rp 0 := by
          simpa [List.getD_eq_getElem?_getD, hrc] using hgrc
        rw [← hgrcD, cntInBag_getD (bagVerts_nodup n nodes[c].1) stC.2 hrc,
          hC.2.2.2.2.2.2.2.2 rc hrc, hgrcD]
        have hbag_part : ((List.range bagC.length).filter fun rc' ↦
            !(bagP.any fun v ↦ decide (v = bagC.getD rc' 0)) &&
              stC.1.2.getD rc' false && adjAt adj (bagP.getD rp 0) (bagC.getD rc' 0)).length =
            (S₂.filter fun w : Fin n ↦
              w.val ∈ bagC ∧ w.val ∉ bagP ∧ G.Adj u w).card := by
          have hcomm : ((List.range bagC.length).filter fun rc' ↦
              !(bagP.any fun v ↦ decide (v = bagC.getD rc' 0)) &&
                stC.1.2.getD rc' false && adjAt adj (bagP.getD rp 0) (bagC.getD rc' 0)) =
              (List.range bagC.length).filter fun rc' ↦
              stC.1.2.getD rc' false &&
                (!(bagP.any fun v ↦ decide (v = bagC.getD rc' 0)) &&
                  adjAt adj (bagP.getD rp 0) (bagC.getD rc' 0)) := by
            refine List.filter_congr fun _ _ ↦ by
              simp only [Bool.and_assoc]; rw [Bool.and_left_comm]
          rw [hcomm, bag_filter_card_eq (bagVerts_nodup n nodes[c].1)
            (fun r' hr' ↦ mem_bagVerts_lt hr') hC.2.2.2.2.2.2.1
            (fun x ↦ !(bagP.any fun v ↦ decide (v = x)) && adjAt adj (bagP.getD rp 0) x)]
          congr 1; ext w
          have hadj_uw : adjAt adj (bagP.getD rp 0) w.val = decide (G.Adj u w) := hadj u w
          simp only [Finset.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
            List.any_eq_false, decide_eq_true_eq, hadj_uw]
          exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun hm ↦ h3 w.val hm rfl, h4⟩,
            fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun x hx heq ↦ h3 (heq ▸ hx), h4⟩⟩
        rw [hbag_part, ← Finset.card_union_of_disjoint]
        · congr 1; ext w
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hw2, hwFC, hu', hu'eq, hadj'⟩ | ⟨hw2, hwC, hwnP, hadj'⟩)
            · refine ⟨Or.inr hw2, Finset.mem_union_left _ hwFC, u, rfl, ?_⟩
              have : u = hu' := Fin.ext hu'eq.symm
              exact this ▸ hadj'
            · refine ⟨Or.inr hw2, Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨?_, fun hwbi ↦ hwnP ?_⟩), u, rfl, hadj'⟩
              · obtain ⟨w', hw', hwb⟩ := mem_bagVerts_iff_bagFinset.mp hwC; exact Fin.ext hw' ▸ hwb
              · exact (mem_bagVerts_iff n _ w.val).mpr ⟨w.isLt, mem_bagFinset_iff.mp hwbi⟩
          · rintro ⟨hw1 | hw2, hwNF, u', hu'eq, hadj'⟩
            · exact absurd hwNF (Finset.disjoint_left.mp hS1_disj_NF hw1)
            · have hu_eq : u' = u := Fin.ext hu'eq
              subst hu_eq
              rcases hNF_in_bagC w hw2 hwNF with hwFC | ⟨hwC, hwnP⟩
              · exact Or.inl ⟨hw2, hwFC, u, rfl, hadj'⟩
              · exact Or.inr ⟨hw2, hwC, hwnP, hadj'⟩
        · rw [Finset.disjoint_left]; intro w hw1 hw2
          rw [Finset.mem_filter] at hw1 hw2
          exact hFC_disj_bagC w hw1.2.1 hw2.2.1
      · have hany : (bagC.any fun v ↦ decide (v = bagP.getD rp 0)) = false := by
          simp only [List.any_eq_false, decide_eq_true_eq]
          intro v hv heq; exact huc (heq ▸ hv)
        simp only [hany, Bool.false_eq_true, ↓reduceIte]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro w _ ⟨hwNF, u', hu'eq, hadj'⟩
        have hu_bi : u' ∈ bagFinset n nodes i := by
          have : bagP.getD rp 0 ∈ bagP := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrp, Option.getD_some]
            exact List.getElem_mem hrp
          obtain ⟨v, hv, hvb⟩ := mem_bagVerts_iff_bagFinset.mp (hu'eq ▸ this)
          exact Fin.ext hv ▸ hvb
        have hu_bc : u' ∈ bagFinset n nodes c :=
          edge_bag_to_newForgotten nodes hroot hlt htd hc hadj' hu_bi hwNF
        exact huc (hu'eq ▸ (mem_bagVerts_iff n _ u'.val).mpr ⟨u'.isLt, mem_bagFinset_iff.mp hu_bc⟩)
    rw [hF1_part, hNF_part, ← Finset.card_union_of_disjoint]
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro (⟨hw12, hwF1, hu⟩ | ⟨hw12, hwNF, hu⟩)
        · exact ⟨hw12, Or.inl hwF1, hu⟩
        · exact ⟨hw12, Or.inr hwNF, hu⟩
      · rintro ⟨hw12, hwF1 | hwNF, hu⟩
        · exact Or.inl ⟨hw12, hwF1, hu⟩
        · exact Or.inr ⟨hw12, hwNF, hu⟩
    · rw [Finset.disjoint_left]; intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      exact Finset.disjoint_left.mp hF1_disj_NF hw1.2.1 hw2.2.1

private lemma tdMergePair_complete {n w_out : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (allowed : List Bool) (caps : Fin n → ℕ) (capsList : List ℕ)
    (hcaps : ∀ v : Fin n, capsList.getD v.val 0 = caps v) (k : ℕ)
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {i c : Fin nodes.length} (hc : 0 < c.val ∧ nodes[c].2 = i.val)
    (pkids : List ℕ) (hc_nmem : c.val ∉ pkids)
    {stP stC : DPState} {S₁ S₂ : Finset (Fin n)}
    (hP : RealizesBag G allowed caps k nodes[i].1 (PForgotten nodes htd i pkids) stP S₁)
    (hC : RealizesBag G allowed caps k nodes[c].1 (Forgotten nodes htd c) stC S₂)
    (hagree : ∀ v : Fin n, v.val ∈ bagVerts n nodes[i].1 → v.val ∈ bagVerts n nodes[c].1 →
      (v ∈ S₁ ↔ v ∈ S₂))
    (hthresh_diff : ∀ w ∈ NewForgotten nodes htd i c, degIn G S₂ w < caps w)
    (hcard : ((S₁ ∪ S₂) ∩ (PForgotten nodes htd i pkids ∪ NewForgotten nodes htd i c)).card ≤ k) :
    ∃ st', tdMergePair k adj capsList (bagVerts n nodes[i].1) (bagVerts n nodes[c].1) stP stC =
      some st' := by
  let F1 := PForgotten nodes htd i pkids
  let bagP := bagVerts n nodes[i].1
  let bagC := bagVerts n nodes[c].1
  let NF := NewForgotten nodes htd i c
  let FC := Forgotten nodes htd c
  have hF1_sub : F1 ⊆ Forgotten nodes htd i := by
    intro v hv
    rw [mem_PForgotten_iff] at hv
    obtain ⟨c', _, hc'p, hc'i, hvnf⟩ := hv
    exact newForgotten_sub_Forgotten nodes hroot hlt htd ⟨hc'p, hc'i⟩ hvnf
  have hFC_disj_bagC : ∀ v : Fin n, v ∈ FC → v.val ∉ bagC := fun v hvF hvb ↦
    Finset.disjoint_left.mp (bagFinset_disjoint_Forgotten nodes htd c)
      (by obtain ⟨u, hu, hub⟩ := mem_bagVerts_iff_bagFinset.mp hvb; exact Fin.ext hu ▸ hub)
      hvF
  have hF1_disj_NF : Disjoint F1 NF := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_PForgotten_iff] at hv1
    obtain ⟨c', hc'm, hc'p, hc'i, hvnf⟩ := hv1
    have hsub1 := mem_NewForgotten_inSubtree nodes hroot hlt htd ⟨hc'p, hc'i⟩ hvnf
    have hsub2 := mem_NewForgotten_inSubtree nodes hroot hlt htd hc hv2
    have heq := inSubtree_child_unique nodes hlt ⟨hc'p, hc'i⟩ hc hsub1 hsub2
    subst heq
    exact hc_nmem hc'm
  have hagree_b : ((List.range bagP.length).all fun rp ↦
      !(bagC.any fun v ↦ decide (v = bagP.getD rp 0)) ||
        (stP.1.2.getD rp false == selInBag bagC stC.1.2 (bagP.getD rp 0))) = true := by
    rw [List.all_eq_true]
    intro rp hrp
    rw [List.mem_range] at hrp
    by_cases hc_mem : bagP.getD rp 0 ∈ bagC
    · obtain ⟨rc, hrc, hgrc⟩ := List.mem_iff_getElem.mp hc_mem
      have hgrcD : bagC.getD rc 0 = bagP.getD rp 0 := by
        simpa [List.getD_eq_getElem?_getD, hrc] using hgrc
      rw [Bool.or_eq_true, beq_iff_eq]
      right
      rw [← hgrcD, selInBag_getD (bagVerts_nodup n nodes[c].1) stC.1.2 hrc]
      have hvC : bagP.getD rp 0 ∈ bagC := hc_mem
      have hvP : bagP.getD rp 0 ∈ bagP := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrp, Option.getD_some]
        exact List.getElem_mem hrp
      apply Bool.eq_iff_iff.mpr
      rw [hP.2.2.2.2.2.2.1 rp hrp, hC.2.2.2.2.2.2.1 rc hrc, hgrcD]
      constructor
      · rintro ⟨u, hu, hu1⟩; exact ⟨u, hu, (hagree u (hu ▸ hvP) (hu ▸ hvC)).mp hu1⟩
      · rintro ⟨u, hu, hu2⟩; exact ⟨u, hu, (hagree u (hu ▸ hvP) (hu ▸ hvC)).mpr hu2⟩
    · simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      left
      intro v hv heq
      exact hc_mem (heq ▸ hv)
  have hthresh_b : ((List.range bagC.length).all fun rc ↦
      (bagP.any fun u ↦ decide (u = bagC.getD rc 0)) ||
        decide (stC.2.getD rc 0 +
          ((List.range bagC.length).filter fun r2 ↦
            stC.1.2.getD r2 false && adjAt adj (bagC.getD rc 0) (bagC.getD r2 0)).length <
          capsList.getD (bagC.getD rc 0) 0)) = true := by
    rw [List.all_eq_true]
    intro rc hrc
    rw [List.mem_range] at hrc
    rw [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hp_mem : bagC.getD rc 0 ∈ bagP
    · left; exact List.any_eq_true.mpr ⟨bagC.getD rc 0, hp_mem, decide_eq_true rfl⟩
    · right
      let w : Fin n := ⟨bagC.getD rc 0, mem_bagVerts_lt hrc⟩
      have hwnp : w ∉ bagFinset n nodes i := fun hbi ↦ hp_mem
        ((mem_bagVerts_iff n _ w.val).mpr ⟨w.isLt, mem_bagFinset_iff.mp hbi⟩)
      have hwc : w ∈ bagFinset n nodes c := by
        have hmem : w.val ∈ bagC := by
          rw [show w.val = bagC.getD rc 0 from rfl, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hrc, Option.getD_some]
          exact List.getElem_mem hrc
        obtain ⟨u, hu, hub⟩ := mem_bagVerts_iff_bagFinset.mp hmem
        exact Fin.ext hu ▸ hub
      have hwNF : w ∈ NF := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwc, hwnp⟩)
      have hdeg := degIn_eq_cnt_add_bag G adj hadj allowed caps k nodes[c].1 FC
        hFC_disj_bagC hC hrc
      rw [← hdeg, hcaps w]
      exact hthresh_diff w hwNF
  have hfc_le : stP.1.1 + stC.1.1 + ((List.range bagC.length).filter fun rc ↦
      !(bagP.any fun u ↦ decide (u = bagC.getD rc 0)) && stC.1.2.getD rc false).length ≤ k := by
    have hfilt_bagC : ((List.range bagC.length).filter fun rc ↦
        !(bagP.any fun u ↦ decide (u = bagC.getD rc 0)) && stC.1.2.getD rc false).length =
        (S₂.filter fun v : Fin n ↦ v.val ∈ bagC ∧ v.val ∉ bagP).card := by
      have hcomm : ((List.range bagC.length).filter fun rc ↦
          !(bagP.any fun u ↦ decide (u = bagC.getD rc 0)) && stC.1.2.getD rc false) =
          (List.range bagC.length).filter fun rc ↦
          stC.1.2.getD rc false && !(bagP.any fun u ↦ decide (u = bagC.getD rc 0)) := by
        refine List.filter_congr fun _ _ ↦ Bool.and_comm _ _
      rw [hcomm, bag_filter_card_eq (bagVerts_nodup n nodes[c].1) (fun r hr ↦ mem_bagVerts_lt hr)
        hC.2.2.2.2.2.2.1 (fun x ↦ !(bagP.any fun u ↦ decide (u = x)))]
      congr 1; ext v
      dsimp only [bagC]
      simp only [Finset.mem_filter, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun hm ↦ h3 _ hm rfl⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x hx heq ↦ h3 (heq ▸ hx)⟩⟩
    rw [hfilt_bagC, hP.2.2.2.1, hC.2.2.2.1]
    have hsub : (S₁ ∩ F1) ∪ ((S₂ ∩ FC) ∪ (S₂.filter fun v : Fin n ↦ v.val ∈ bagC ∧ v.val ∉ bagP)) ⊆
        (S₁ ∪ S₂) ∩ (F1 ∪ NF) := by
      intro v hv
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter] at hv ⊢
      rcases hv with ⟨hv1, hvF1⟩ | (⟨hv2, hvFC⟩ | ⟨hv2, hvC, hvnP⟩)
      · exact ⟨Or.inl hv1, Or.inl hvF1⟩
      · exact ⟨Or.inr hv2, Or.inr (Finset.mem_union_left _ hvFC)⟩
      · refine ⟨Or.inr hv2, Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_,
        fun hbi ↦ hvnP ?_⟩))⟩
        · obtain ⟨u, hu, hub⟩ := mem_bagVerts_iff_bagFinset.mp hvC; exact Fin.ext hu ▸ hub
        · exact (mem_bagVerts_iff n _ v.val).mpr ⟨v.isLt, mem_bagFinset_iff.mp hbi⟩
    have hd1 : Disjoint (S₂ ∩ FC) (S₂.filter fun v : Fin n ↦ v.val ∈ bagC ∧ v.val ∉ bagP) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rw [Finset.mem_inter] at h1; rw [Finset.mem_filter] at h2
      exact hFC_disj_bagC v h1.2 h2.2.1
    have hd2 : Disjoint (S₁ ∩ F1)
        ((S₂ ∩ FC) ∪ (S₂.filter fun v : Fin n ↦ v.val ∈ bagC ∧ v.val ∉ bagP)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rw [Finset.mem_inter] at h1
      rcases Finset.mem_union.mp h2 with h2 | h2
      · rw [Finset.mem_inter] at h2
        exact Finset.disjoint_left.mp hF1_disj_NF h1.2 (Finset.mem_union_left _ h2.2)
      · rw [Finset.mem_filter] at h2
        have hvC : v.val ∈ bagC := h2.2.1
        obtain ⟨u, hu, hub⟩ := mem_bagVerts_iff_bagFinset.mp hvC
        have hvNF : v ∈ NF := Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Fin.ext hu ▸ hub, fun hbi ↦ h2.2.2
            ((mem_bagVerts_iff n _ v.val).mpr ⟨v.isLt, mem_bagFinset_iff.mp hbi⟩)⟩)
        exact Finset.disjoint_left.mp hF1_disj_NF h1.2 hvNF
    have hcard_eq : (S₁ ∩ F1).card + ((S₂ ∩ FC).card +
        (S₂.filter fun v : Fin n ↦ v.val ∈ bagC ∧ v.val ∉ bagP).card) =
        ((S₁ ∩ F1) ∪ ((S₂ ∩ FC) ∪
          (S₂.filter fun v : Fin n ↦ v.val ∈ bagC ∧ v.val ∉ bagP))).card := by
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    dsimp only [F1, FC, NF] at hcard_eq hsub
    have hle := Finset.card_le_card hsub
    omega
  rw [tdMergePair_def]
  dsimp only
  split_ifs with hcnd
  · exact ⟨_, rfl⟩
  · exact absurd (Bool.and_eq_true _ _ |>.mpr
      ⟨Bool.and_eq_true _ _ |>.mpr ⟨hagree_b, hthresh_b⟩, decide_eq_true hfc_le⟩) hcnd

private lemma tdMergeChild_spec {n w_out : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (allowed : List Bool) (caps : Fin n → ℕ) (capsList : List ℕ)
    (hcaps : ∀ v : Fin n, capsList.getD v.val 0 = caps v) (k dpBudget : ℕ)
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    (hbd : 2 ^ dpBudgetExp k w_out ≤ dpBudget)
    {i c : Fin nodes.length} (hc : 0 < c.val ∧ nodes[c].2 = i.val)
    (pkids : List ℕ) (hc_nmem : c.val ∉ pkids)
    {tblP tblC : List DPState}
    (hP : TableRealizes G allowed caps k nodes[i].1 (PForgotten nodes htd i pkids) tblP)
    (hC : TableRealizes G allowed caps k nodes[c].1 (Forgotten nodes htd c) tblC) :
    TableRealizes G allowed caps k nodes[i].1 (PForgotten nodes htd i (pkids ++ [c.val]))
      (tdMergeChild k adj capsList (bagVerts n nodes[i].1) (bagVerts n nodes[c].1) dpBudget
        tblP tblC) := by
  let bagP := bagVerts n nodes[i].1
  let bagC := bagVerts n nodes[c].1
  let F1 := PForgotten nodes htd i pkids
  let FC := Forgotten nodes htd c
  let NF := NewForgotten nodes htd i c
  have hF12 : PForgotten nodes htd i (pkids ++ [c.val]) = F1 ∪ NF := by
    ext v
    rw [Finset.mem_union, mem_PForgotten_iff, mem_PForgotten_iff]
    constructor
    · rintro ⟨c', hc'm, hc'p, hc'i, hvnf⟩
      rcases List.mem_append.mp hc'm with hc'm1 | hc'm2
      · exact Or.inl ⟨c', hc'm1, hc'p, hc'i, hvnf⟩
      · have hc'c : c' = c := Fin.ext (List.mem_singleton.mp hc'm2)
        subst hc'c
        exact Or.inr hvnf
    · rintro (⟨c', hc'm, hc'p, hc'i, hvnf⟩ | hvnf)
      · exact ⟨c', List.mem_append_left _ hc'm, hc'p, hc'i, hvnf⟩
      · exact ⟨c, List.mem_append_right _ (List.mem_singleton.mpr rfl), hc.1, hc.2, hvnf⟩
  rw [hF12]
  let raw := tblP.flatMap fun stP ↦ tblC.flatMap fun stC ↦
    match tdMergePair k adj capsList bagP bagC stP stC with
    | none => []
    | some st => [st]
  have hraw_real : ∀ st ∈ raw, ∃ S : Finset (Fin n),
      RealizesBag G allowed caps k nodes[i].1 (F1 ∪ NF) st S := by
    intro st hst
    rw [List.mem_flatMap] at hst
    obtain ⟨stP, hstP, hst2⟩ := hst
    rw [List.mem_flatMap] at hst2
    obtain ⟨stC, hstC, hst3⟩ := hst2
    cases hm : tdMergePair k adj capsList bagP bagC stP stC with
    | none => simp [hm] at hst3
    | some st₀ =>
      simp only [hm, List.mem_singleton] at hst3
      subst hst3
      obtain ⟨S₁, hS1⟩ := hP.2.1 stP hstP
      obtain ⟨S₂, hS2⟩ := hC.2.1 stC hstC
      exact ⟨S₁ ∪ S₂, tdMergePair_sound G adj hadj allowed caps capsList hcaps k nodes
        hroot hlt htd hc pkids hc_nmem hS1 hS2 hm⟩
  let dedup := raw.eraseDupsBy fun a b ↦ decide (a = b)
  have hdedup_nd : dedup.Nodup := List.nodup_eraseDupsBy_eq _
  have hdedup_val : ∀ st ∈ dedup, ValidDPState k bagP.length st := by
    intro st hst
    have hmem := (List.eraseDupsBy_sublist _).subset hst
    obtain ⟨S, hS⟩ := hraw_real st hmem
    exact validDPState_of_realizes hS
  have hdedup_len : dedup.length ≤ dpBudget :=
    (dpState_nodup_length_le (bagVerts_length_le_of_td nodes htd i) hdedup_nd hdedup_val).trans hbd
  have htake : (dedup.take dpBudget) = dedup := List.take_of_length_le hdedup_len
  change TableRealizes G allowed caps k nodes[i].1 (F1 ∪ NF) (dedup.take dpBudget)
  rw [htake]
  refine ⟨hdedup_nd, fun st hst ↦ hraw_real st ((List.eraseDupsBy_sublist _).subset hst), ?_⟩
  intro S hsub hall hdeg hcard
  let S₁ := S.filter fun v : Fin n ↦ v ∈ F1 ∨ v.val ∈ bagP
  let S₂ := S.filter fun v : Fin n ↦ v ∈ FC ∨ v.val ∈ bagC
  have hS1_mem : ∀ v ∈ S₁, v ∈ F1 ∨ v.val ∈ bagP := fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hS2_mem : ∀ v ∈ S₂, v ∈ FC ∨ v.val ∈ bagC := fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hS1_deg : ∀ w ∈ F1, degIn G S₁ w < caps w := by
    intro w hw
    have hs_eq : (S₁.filter (G.Adj w)) = (S.filter (G.Adj w)) := by
      ext u; simp only [S₁, Finset.mem_filter]
      constructor
      · rintro ⟨⟨huS, _⟩, hadju⟩; exact ⟨huS, hadju⟩
      · rintro ⟨huS, hadju⟩
        refine ⟨⟨huS, ?_⟩, hadju⟩
        rcases hsub u huS with huF12 | huP
        · rcases Finset.mem_union.mp huF12 with huF1 | huNF
          · exact Or.inl huF1
          · exfalso
            rw [mem_PForgotten_iff] at hw
            obtain ⟨c', hc'm, hc'p, hc'i, hwnf⟩ := hw
            have heq := edge_between_newForgotten_eq nodes hroot hlt htd ⟨hc'p, hc'i⟩ hc
              hadju hwnf huNF
            exact hc_nmem (heq ▸ hc'm)
        · exact Or.inr huP
    rw [degIn_eq_card_filter, hs_eq, ← degIn_eq_card_filter]
    exact hdeg w (Finset.mem_union_left _ hw)
  have hS2_deg : ∀ w ∈ FC, degIn G S₂ w < caps w := by
    intro w hw
    have hs_eq : (S₂.filter (G.Adj w)) = (S.filter (G.Adj w)) := by
      ext u; simp only [S₂, Finset.mem_filter]
      constructor
      · rintro ⟨⟨huS, _⟩, hadju⟩; exact ⟨huS, hadju⟩
      · rintro ⟨huS, hadju⟩
        refine ⟨⟨huS, ?_⟩, hadju⟩
        rcases Finset.mem_union.mp (edge_from_Forgotten nodes hroot hlt htd hadju.symm hw) with
            hu_bc | hu_fc
        · exact Or.inr ((mem_bagVerts_iff n _ u.val).mpr ⟨u.isLt, mem_bagFinset_iff.mp hu_bc⟩)
        · exact Or.inl hu_fc
    rw [degIn_eq_card_filter, hs_eq, ← degIn_eq_card_filter]
    exact hdeg w (Finset.mem_union_right _ (Finset.mem_union_left _ hw))
  have hS1_card : (S₁ ∩ F1).card ≤ k :=
    (Finset.card_le_card (Finset.inter_subset_inter (Finset.filter_subset _ _)
      Finset.subset_union_left)).trans hcard
  have hS2_card : (S₂ ∩ FC).card ≤ k :=
    (Finset.card_le_card (Finset.inter_subset_inter (Finset.filter_subset _ _)
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right))).trans hcard
  obtain ⟨stP, hstP, hrealP⟩ := hP.2.2 S₁ hS1_mem (fun v hv ↦ hall v (Finset.filter_subset _ _ hv))
    hS1_deg hS1_card
  obtain ⟨stC, hstC, hrealC⟩ := hC.2.2 S₂ hS2_mem (fun v hv ↦ hall v (Finset.filter_subset _ _ hv))
    hS2_deg hS2_card
  have hS12_eq : S₁ ∪ S₂ = S := by
    ext v; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hvS, _⟩ | ⟨hvS, _⟩) <;> exact hvS
    · intro hvS
      rcases hsub v hvS with hvF12 | hvP
      · rcases Finset.mem_union.mp hvF12 with hvF1 | hvNF
        · exact Or.inl ⟨hvS, Or.inl hvF1⟩
        · rcases Finset.mem_union.mp hvNF with hvFC | hvsd
          · exact Or.inr ⟨hvS, Or.inl hvFC⟩
          · exact Or.inr ⟨hvS, Or.inr ((mem_bagVerts_iff n _ v.val).mpr
              ⟨v.isLt, mem_bagFinset_iff.mp (Finset.mem_sdiff.mp hvsd).1⟩)⟩
      · exact Or.inl ⟨hvS, Or.inr hvP⟩
  have hS2_diff_deg : ∀ w ∈ NF, degIn G S₂ w < caps w := by
    intro w hwNF
    have hle : degIn G S₂ w ≤ degIn G S w := by
      rw [degIn_eq_card_filter, degIn_eq_card_filter]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    exact lt_of_le_of_lt hle (hdeg w (Finset.mem_union_right _ hwNF))
  have hagree_12 : ∀ v : Fin n, v.val ∈ bagP → v.val ∈ bagC → (v ∈ S₁ ↔ v ∈ S₂) := by
    intro v hvP hvC; simp [S₁, S₂, hvP, hvC]
  obtain ⟨st', hm'⟩ := tdMergePair_complete G adj hadj allowed caps capsList hcaps k nodes
    hroot hlt htd hc pkids hc_nmem hrealP hrealC hagree_12 hS2_diff_deg
    (hS12_eq.symm ▸ hcard)
  have hreal' := tdMergePair_sound G adj hadj allowed caps capsList hcaps k nodes
    hroot hlt htd hc pkids hc_nmem hrealP hrealC hm'
  rw [hS12_eq] at hreal'
  refine ⟨st', List.mem_eraseDupsBy_eq.mpr ?_, hreal'⟩
  rw [List.mem_flatMap]
  refine ⟨stP, hstP, List.mem_flatMap.mpr ⟨stC, hstC, ?_⟩⟩
  rw [hm']
  exact List.mem_singleton_self _

private lemma tdProcessNode_spec {n w_out : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (allowed : List Bool) (caps : Fin n → ℕ) (capsList : List ℕ)
    (hcaps : ∀ v : Fin n, capsList.getD v.val 0 = caps v) (k dpBudget : ℕ)
    (nodes : List (List Bool × ℕ))
    (hroot : ∀ hne : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ j : Fin nodes.length, 0 < j.val → nodes[j].2 < j.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    (hbd : 2 ^ dpBudgetExp k w_out ≤ dpBudget)
    (tables : List (List DPState)) (hlen_t : tables.length = nodes.length)
    (i : Fin nodes.length)
    (hchildren : ∀ c : Fin nodes.length, 0 < c.val → nodes[c].2 = i.val →
      TableRealizes G allowed caps k nodes[c].1 (Forgotten nodes htd c) (tables.getD c.val [])) :
    let tables' := tdProcessNode n k adj allowed capsList nodes dpBudget tables i.val
    tables'.length = nodes.length ∧
    TableRealizes G allowed caps k nodes[i].1 (Forgotten nodes htd i)
      (tables'.getD i.val []) ∧
    ∀ j : Fin nodes.length, j ≠ i → tables'.getD j.val [] = tables.getD j.val [] := by
  rw [tdProcessNode_def]
  dsimp only
  have hlen' : ((List.range tables.length).map fun j ↦
      if j = i.val then
        ((List.range nodes.length).filter fun c ↦
          0 < c && decide ((nodes.getD c ([], 0)).2 = i.val)).foldl
          (fun cur c ↦ tdMergeChild k adj capsList (bagVerts n (nodes.getD i.val ([], 0)).1)
            (bagVerts n (nodes.getD c ([], 0)).1) dpBudget cur (tables.getD c []))
          (tdDPInit allowed (bagVerts n (nodes.getD i.val ([], 0)).1) dpBudget)
      else tables.getD j []).length = nodes.length := by
    simp [hlen_t]
  let kids := (List.range nodes.length).filter fun c ↦
    0 < c && decide ((nodes.getD c ([], 0)).2 = i.val)
  have hkids_nd : kids.Nodup := List.nodup_range.filter _
  have hkids_sub : ∀ c0 ∈ kids, ∃ c' : Fin nodes.length, c'.val = c0 ∧ 0 < c'.val ∧
      nodes[c'].2 = i.val := by
    intro c0 hc0
    simp only [kids, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hc0
    refine ⟨⟨c0, hc0.1⟩, rfl, hc0.2.1, ?_⟩
    simpa [List.getD_eq_getElem?_getD, hc0.1] using hc0.2.2
  have hkids_all : ∀ c' : Fin nodes.length, 0 < c'.val → nodes[c'].2 = i.val → c'.val ∈ kids := by
    intro c' hc'p hc'i
    simp only [kids, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨c'.isLt, hc'p, by simpa [List.getD_eq_getElem?_getD, c'.isLt] using hc'i⟩
  let step : List DPState → ℕ → List DPState := fun cur c ↦
    tdMergeChild k adj capsList (bagVerts n (nodes.getD i.val ([], 0)).1)
      (bagVerts n (nodes.getD c ([], 0)).1) dpBudget cur (tables.getD c [])
  have hfold : ∀ (rem pkids : List ℕ) (cur : List DPState),
      pkids ++ rem = kids →
      TableRealizes G allowed caps k nodes[i].1 (PForgotten nodes htd i pkids) cur →
      TableRealizes G allowed caps k nodes[i].1 (PForgotten nodes htd i kids)
        (rem.foldl step cur) := by
    intro rem
    induction rem with
    | nil => intro pkids cur heq hcur; rw [List.append_nil] at heq; subst heq; exact hcur
    | cons c0 tail ih =>
      intro pkids cur heq hcur
      rw [List.foldl_cons]
      have hc0_mem : c0 ∈ kids := by rw [← heq]; simp
      obtain ⟨c, rfl, hc_pos, hc_par⟩ := hkids_sub c0 hc0_mem
      have hc_nmem : c.val ∉ pkids := by
        intro hmem
        have hnd := hkids_nd
        rw [← heq, List.nodup_append] at hnd
        exact hnd.2.2 c.val hmem c.val List.mem_cons_self rfl
      have hcur' : TableRealizes G allowed caps k nodes[i].1
          (PForgotten nodes htd i (pkids ++ [c.val])) (step cur c.val) := by
        have hget_i : (nodes.getD i.val ([], 0)).1 = nodes[i].1 := by
          simp [List.getD_eq_getElem?_getD, i.isLt]
        have hget_c : (nodes.getD c.val ([], 0)).1 = nodes[c].1 := by
          simp [List.getD_eq_getElem?_getD, c.isLt]
        dsimp only [step]
        rw [hget_i, hget_c]
        exact tdMergeChild_spec G adj hadj allowed caps capsList hcaps k dpBudget nodes
          hroot hlt htd hbd ⟨hc_pos, hc_par⟩ pkids hc_nmem hcur
          (hchildren c hc_pos hc_par)
      exact ih (pkids ++ [c.val]) (step cur c.val) (by simpa [List.append_assoc] using heq) hcur'
  have hF_full : PForgotten nodes htd i kids = Forgotten nodes htd i := by
    rw [forgotten_eq_biUnion_newForgotten nodes hroot hlt htd i]
    ext v
    rw [mem_PForgotten_iff, Finset.mem_biUnion]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, _, hc_pos, hc_par, hv⟩
      exact ⟨c, ⟨hc_pos, hc_par⟩, hv⟩
    · rintro ⟨c, ⟨hc_pos, hc_par⟩, hv⟩
      exact ⟨c, hkids_all c hc_pos hc_par, hc_pos, hc_par, hv⟩
  have hF_nil : PForgotten nodes htd i [] = ∅ := by
    ext v; rw [mem_PForgotten_iff]; simp
  have hinit_spec : TableRealizes G allowed caps k nodes[i].1 (PForgotten nodes htd i [])
      (tdDPInit allowed (bagVerts n (nodes.getD i.val ([], 0)).1) dpBudget) := by
    rw [hF_nil, show (nodes.getD i.val ([], 0)).1 = nodes[i].1 by
      simp [List.getD_eq_getElem?_getD, i.isLt]]
    exact tdDPInit_spec G allowed caps k dpBudget nodes[i].1
      (bagVerts_length_le_of_td nodes htd i) hbd
  have htbl := hfold kids [] _ rfl hinit_spec
  rw [hF_full] at htbl
  refine ⟨hlen', ?_, ?_⟩
  · have hi_lt : i.val < tables.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi_lt,
      Option.map_some, Option.getD_some]
    split_ifs with heq
    · exact htbl
    · exact absurd rfl heq
  · intro j hji
    have hj_ne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
    have hj_lt : j.val < tables.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj_lt,
      Option.map_some, Option.getD_some]
    split_ifs with heq
    · exact absurd heq hj_ne
    · rfl

/-- Exact correctness of `solveTDHarmless` when `nodes` is a valid parent-indexed tree
decomposition of width `w_out` and `2 ^ dpBudgetExp k w_out ≤ dpBudget`. -/
theorem solveTDHarmless_iff {n w_out : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (allowed : List Bool) (caps : Fin n → ℕ) (capsList : List ℕ)
    (hcaps : ∀ v : Fin n, capsList.getD v.val 0 = caps v) (k : ℕ)
    (nodes : List (List Bool × ℕ)) (hne : 0 < nodes.length)
    (hroot : ∀ hne' : 0 < nodes.length, nodes[0].2 = 0)
    (hlt : ∀ i : Fin nodes.length, 0 < i.val → nodes[i].2 < i.val)
    (htd : G.IsTreeDecompositionOfWidthLe (ParentTree.toSimpleGraph nodes)
      (fun i ↦ {v : Fin n | nodes[i].1.getD v.val false = true}) w_out)
    {dpBudget : ℕ} (hbd : 2 ^ dpBudgetExp k w_out ≤ dpBudget) :
    solveTDHarmless n adj allowed capsList k nodes dpBudget = true ↔
      HasAllowedHarmlessSet G allowed (List.replicate n true) caps k := by
  have hne_false : nodes.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by
    intro h; rw [h, List.length_nil] at hne; omega)
  let step := tdProcessNode n k adj allowed capsList nodes dpBudget
  let Inv (r : ℕ) (tables : List (List DPState)) : Prop :=
    tables.length = nodes.length ∧
    ∀ i : Fin nodes.length, r ≤ i.val →
      TableRealizes G allowed caps k nodes[i].1 (Forgotten nodes htd i) (tables.getD i.val [])
  have hfold_rev : ∀ (r : ℕ), r ≤ nodes.length →
      Inv r (((List.range nodes.length).reverse.take (nodes.length - r)).foldl
        step (List.replicate nodes.length [])) := by
    intro r hr
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr
    induction m generalizing r with
    | zero =>
      have rfl_r : r = nodes.length := by omega
      subst rfl_r
      simp only [Nat.sub_self, List.take_zero, List.foldl_nil]
      exact ⟨List.length_replicate, fun i hi ↦
        absurd (hi.trans_lt i.isLt) (Nat.lt_irrefl _)⟩
    | succ m ih =>
      have hr1 : r + 1 ≤ nodes.length := by omega
      have ih1 := ih (r + 1) hr1 (by omega)
      have hlen_rev : (List.range nodes.length).reverse.length = nodes.length := by simp
      have hlt_sub : nodes.length - (r + 1) < (List.range nodes.length).reverse.length := by
        rw [hlen_rev]; omega
      have hsplit : (List.range nodes.length).reverse.take (nodes.length - r) =
          (List.range nodes.length).reverse.take (nodes.length - (r + 1)) ++ [r] := by
        rw [show nodes.length - r = nodes.length - (r + 1) + 1 by omega,
          List.take_succ_eq_append_getElem hlt_sub]
        congr 1; congr 1
        rw [List.getElem_reverse]
        simp only [List.length_range, List.getElem_range]
        omega
      rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let rFin : Fin nodes.length := ⟨r, by omega⟩
      have hchildren : ∀ c : Fin nodes.length, 0 < c.val → nodes[c].2 = rFin.val →
          TableRealizes G allowed caps k nodes[c].1 (Forgotten nodes htd c)
            ((((List.range nodes.length).reverse.take (nodes.length - (r + 1))).foldl
              step (List.replicate nodes.length [])).getD c.val []) := by
        intro c hcp hcp_eq
        have hlt_c := hlt c hcp
        have hrc : rFin.val < c.val := hcp_eq ▸ hlt_c
        exact ih1.2 c (by dsimp [rFin] at hrc; omega)
      obtain ⟨hlen', hreal_r, hpres⟩ := tdProcessNode_spec G adj hadj allowed caps capsList
        hcaps k dpBudget nodes hroot hlt htd hbd _ ih1.1 rFin hchildren
      refine ⟨hlen', fun i hi ↦ ?_⟩
      by_cases hir : i = rFin
      · subst hir; exact hreal_r
      · rw [hpres i hir]
        exact ih1.2 i (by
          have hne_val : i.val ≠ r := fun h ↦ hir (Fin.ext h)
          omega)
  have hfinal := hfold_rev 0 (Nat.zero_le _)
  simp only [Nat.sub_zero,
    List.take_of_length_le (by simp : (List.range nodes.length).reverse.length ≤
    nodes.length)] at hfinal
  let root : Fin nodes.length := ⟨0, hne⟩
  have hroot_tbl := hfinal.2 root (Nat.zero_le _)
  let finalTables := (List.range nodes.length).reverse.foldl step (List.replicate nodes.length [])
  let bag0 := bagVerts n (nodes.getD 0 ([], 0)).1
  have hbag0_eq : bag0 = bagVerts n nodes[root].1 := by
    simp [bag0, root, List.getD_eq_getElem?_getD, hne]
  have hF0_disj_bag0 : ∀ v : Fin n, v ∈ Forgotten nodes htd root → v.val ∉ bag0 := fun v hvF hvb ↦
    Finset.disjoint_left.mp (bagFinset_disjoint_Forgotten nodes htd root)
      (by
        rw [hbag0_eq] at hvb
        obtain ⟨u, hu, hub⟩ := mem_bagVerts_iff_bagFinset.mp hvb
        exact Fin.ext hu ▸ hub)
      hvF
  have huniv_cov : ∀ v : Fin n, v ∈ Forgotten nodes htd root ∨ v.val ∈ bag0 := by
    intro v
    have hu := Finset.mem_union.mp ((univ_eq_root_union_Forgotten nodes hne hlt htd) ▸
      Finset.mem_univ v)
    rcases hu with hb | hf
    · right; rw [hbag0_eq]; exact (mem_bagVerts_iff n _ v.val).mpr ⟨v.isLt, mem_bagFinset_iff.mp hb⟩
    · exact Or.inl hf
  have hsolve_eq : solveTDHarmless n adj allowed capsList k nodes dpBudget =
      ((finalTables.getD 0 []).any fun st ↦
        decide (st.1.1 +
          ((List.range bag0.length).filter fun r ↦ st.1.2.getD r false).length = k) &&
        (List.range bag0.length).all fun r ↦
          decide (st.2.getD r 0 +
            ((List.range bag0.length).filter fun r2 ↦
              st.1.2.getD r2 false && adjAt adj (bag0.getD r 0) (bag0.getD r2 0)).length <
            capsList.getD (bag0.getD r 0) 0)) := by
    simp [solveTDHarmless_def, hne_false, finalTables, step, bag0]
  rw [hsolve_eq, List.any_eq_true]
  constructor
  · rintro ⟨st, hst, hchk⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
    obtain ⟨hcard_k, hbag_deg⟩ := hchk
    obtain ⟨S, hreal⟩ := hroot_tbl.2.1 st hst
    have hcard_S : S.card = k := by
      have hbag_len : ((List.range bag0.length).filter fun r ↦ st.1.2.getD r false).length =
          (S.filter fun v : Fin n ↦ v.val ∈ bag0).card := by
        have hfl := bag_filter_card_eq (hbag0_eq ▸ bagVerts_nodup n nodes[root].1)
          (fun r hr ↦ hbag0_eq ▸ mem_bagVerts_lt (hbag0_eq ▸ hr))
          (fun r hr ↦ by simpa [hbag0_eq] using hreal.2.2.2.2.2.2.1 r (hbag0_eq ▸ hr))
          (fun _ ↦ true)
        simpa using hfl
      rw [hbag_len, hreal.2.2.2.1] at hcard_k
      have hpart : S =
        (S ∩ Forgotten nodes htd root) ∪ (S.filter fun v : Fin n ↦ v.val ∈ bag0) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
        constructor
        · intro hvS
          rcases huniv_cov v with hf | hb
          · exact Or.inl ⟨hvS, hf⟩
          · exact Or.inr ⟨hvS, hb⟩
        · rintro (⟨hvS, _⟩ | ⟨hvS, _⟩) <;> exact hvS
      have hdisj : Disjoint (S ∩ Forgotten nodes htd root)
          (S.filter fun v : Fin n ↦ v.val ∈ bag0) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        rw [Finset.mem_inter] at h1; rw [Finset.mem_filter] at h2
        exact hF0_disj_bag0 v h1.2 h2.2
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      exact hcard_k
    refine ⟨S, fun v hv ↦ ⟨by simp [List.getD_eq_getElem?_getD, v.isLt], hreal.2.1 v hv⟩,
      fun v _ ↦ ?_, hcard_S.ge⟩
    rcases huniv_cov v with hvF | hvB
    · exact hreal.2.2.1 v hvF
    · obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hvB
      have hgetD : bag0.getD r 0 = v.val := by simpa [List.getD_eq_getElem?_getD, hr] using hget
      have hr' : r < (bagVerts n nodes[root].1).length := hbag0_eq ▸ hr
      have hdeg := degIn_eq_cnt_add_bag G adj hadj allowed caps k nodes[root].1
        (Forgotten nodes htd root) (fun u huF huB ↦ hF0_disj_bag0 u huF (hbag0_eq ▸ huB))
        hreal hr'
      dsimp only at hdeg
      have hgetD' : (bagVerts n nodes[root].1).getD r 0 = v.val := by
        rw [← hbag0_eq]; exact hgetD
      have hveq : (⟨(bagVerts n nodes[root].1).getD r 0, mem_bagVerts_lt hr'⟩ : Fin n) = v :=
        Fin.ext hgetD'
      have hb_deg := hbag_deg r (List.mem_range.mpr hr)
      rw [decide_eq_true_eq, hgetD, hcaps v] at hb_deg
      have hdeg_v : degIn G S v = st.2.getD r 0 +
          ((List.range bag0.length).filter fun r2 ↦
            st.1.2.getD r2 false && adjAt adj v.val (bag0.getD r2 0)).length := by
        rw [← hveq, hdeg, hbag0_eq]
      omega
  · rintro ⟨S₀, hS0_all, hS0_deg, hS0_card⟩
    obtain ⟨S, hSS0, hS_card⟩ := Finset.exists_subset_card_eq hS0_card
    have hS_deg : ∀ v : Fin n, degIn G S v < caps v := fun v ↦ by
      have hle : degIn G S v ≤ degIn G S₀ v := by
        rw [degIn_eq_card_filter, degIn_eq_card_filter]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hSS0)
      exact lt_of_le_of_lt hle (hS0_deg v (by simp [List.getD_eq_getElem?_getD, v.isLt]))
    have hS_all : ∀ v ∈ S, allowed.getD v.val false = true :=
      fun v hv ↦ (hS0_all v (hSS0 hv)).2
    have hS_fcard : (S ∩ Forgotten nodes htd root).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans hS_card.le
    have huniv_cov' : ∀ v : Fin n, v ∈ Forgotten nodes htd root ∨
        v.val ∈ bagVerts n nodes[root].1 := fun v ↦ by
      rw [← hbag0_eq]; exact huniv_cov v
    obtain ⟨st, hst, hreal⟩ := hroot_tbl.2.2 S (fun v _ ↦ huniv_cov' v)
      hS_all (fun w _ ↦ hS_deg w) hS_fcard
    refine ⟨st, hst, Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true ?_, List.all_eq_true.mpr ?_⟩⟩
    · have hbag_len : ((List.range bag0.length).filter fun r ↦ st.1.2.getD r false).length =
          (S.filter fun v : Fin n ↦ v.val ∈ bag0).card := by
        have hfl := bag_filter_card_eq (hbag0_eq ▸ bagVerts_nodup n nodes[root].1)
          (fun r hr ↦ hbag0_eq ▸ mem_bagVerts_lt (hbag0_eq ▸ hr))
          (fun r hr ↦ by simpa [hbag0_eq] using hreal.2.2.2.2.2.2.1 r (hbag0_eq ▸ hr))
          (fun _ ↦ true)
        simpa using hfl
      rw [hbag_len, hreal.2.2.2.1]
      have hpart : S =
        (S ∩ Forgotten nodes htd root) ∪ (S.filter fun v : Fin n ↦ v.val ∈ bag0) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
        constructor
        · intro hvS
          rcases huniv_cov v with hf | hb
          · exact Or.inl ⟨hvS, hf⟩
          · exact Or.inr ⟨hvS, hb⟩
        · rintro (⟨hvS, _⟩ | ⟨hvS, _⟩) <;> exact hvS
      have hdisj : Disjoint (S ∩ Forgotten nodes htd root)
          (S.filter fun v : Fin n ↦ v.val ∈ bag0) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        rw [Finset.mem_inter] at h1; rw [Finset.mem_filter] at h2
        exact hF0_disj_bag0 v h1.2 h2.2
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
      exact hS_card
    · intro r hr
      rw [List.mem_range] at hr
      rw [decide_eq_true_eq]
      have hr' : r < (bagVerts n nodes[root].1).length := hbag0_eq ▸ hr
      let w : Fin n := ⟨(bagVerts n nodes[root].1).getD r 0, mem_bagVerts_lt hr'⟩
      have hdeg := degIn_eq_cnt_add_bag G adj hadj allowed caps k nodes[root].1
        (Forgotten nodes htd root) (fun u huF huB ↦ hF0_disj_bag0 u huF (hbag0_eq ▸ huB))
        hreal hr'
      dsimp only at hdeg
      have hw_val : w.val = bag0.getD r 0 := by
        simp [w, hbag0_eq]
      have hdeg0 : degIn G S w = st.2.getD r 0 +
          ((List.range bag0.length).filter fun r2 ↦
            st.1.2.getD r2 false && adjAt adj (bag0.getD r 0) (bag0.getD r2 0)).length := by
        rw [hdeg]
        simp only [← hbag0_eq]
      rw [← hdeg0, ← hw_val, hcaps w]
      exact hS_deg w

end PlanarDPProof

end Papers.arxiv_2111_06267

