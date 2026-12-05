module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Anil Maheshwari,
   Michiel Smid, "Exact and Approximation Algorithms for Many-To-Many Point Matching in the
   Plane", arXiv:2109.07524, https://arxiv.org/abs/2109.07524. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07524.HungarianSearchDSBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hungarian Search Updates and Global Closest-Pair Query (`arXiv:2109.07524`, §6.2)

Implements `HSHeaps.addLeft`, `HSHeaps.removeRight`, `HSHeaps.updateClosestPair`
(`UPDATE_CLOSEST_PAIR(u, v)`, `main.tex:816`), and `HSHeaps.queryMin` over `HSHeaps`, proving
exact invariant preservation, global bichromatic closest-pair optimality, and
`O((|I(·)| + 1) log n)` `AVLTree` visit bounds.
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.DataStructure

section DynamicUpdatesAndQuery

variable {nS nT : ℕ}

/-- Add `u ∈ R \ R'` with frozen weight `σR'` into `HSHeaps` (`main.tex:816`). -/
def HSHeaps.addLeft (inst : BicliqueInstance nS nT) (B' : Finset (RightV nS nT))
    (σR' : LeftV nS nT → ℤ) (σB : RightV nS nT → ℤ) (u : LeftV nS nT)
    (h : HSHeaps inst) : HSHeaps inst × ℕ :=
  match u with
  | Sum.inl u₀ =>
    let r1 := insertRIntoCliques inst σR' u₀ (initIdxR inst u₀) h
    if Sum.inr u₀ ∈ B' then
      let key := hsKeyE2 inst σR' σB u₀
      let vIns := AVLTree.searchVisits key r1.1.h23 + 1
      let h23' := AVLTree.insert key r1.1.h23
      let vMin := AVLTree.minimumVisits h23' + 1
      let sg := syncGlobalTag r1.1.hGlobal r1.1.cachedTag 1 (e23CompVal h23')
      ({ r1.1 with h23 := h23', hGlobal := sg.1, cachedTag := sg.2.1 },
        r1.2 + vIns + vMin + sg.2.2)
    else
      (r1.1, r1.2 + 1)
  | Sum.inr v₀ =>
    let key1 := hsKeyR1 σR' v₀
    let vIns1 := AVLTree.searchVisits key1 h.h1R + 1
    let h1R' := AVLTree.insert key1 h.h1R
    let vMin1 := AVLTree.minimumVisits h1R' + 1 + AVLTree.minimumVisits h.h1B + 1
    let sg1 := syncGlobalTag h.hGlobal h.cachedTag 0 (pairCompVal inst.wE1 h1R' h.h1B)
    let h1 : HSHeaps inst := { h with h1R := h1R', hGlobal := sg1.1, cachedTag := sg1.2.1 }
    if Sum.inl v₀ ∈ B' then
      let key23 := hsKeyE3 inst σR' σB v₀
      let vIns23 := AVLTree.searchVisits key23 h1.h23 + 1
      let h23' := AVLTree.insert key23 h1.h23
      let vMin23 := AVLTree.minimumVisits h23' + 1
      let sg2 := syncGlobalTag h1.hGlobal h1.cachedTag 1 (e23CompVal h23')
      ({ h1 with h23 := h23', hGlobal := sg2.1, cachedTag := sg2.2.1 },
        vIns1 + vMin1 + sg1.2.2 + vIns23 + vMin23 + sg2.2.2)
    else
      (h1, vIns1 + vMin1 + sg1.2.2 + 1)

/-- Remove `v ∈ B'` from `HSHeaps` (`main.tex:816`). -/
def HSHeaps.removeRight (inst : BicliqueInstance nS nT) (R' : Finset (LeftV nS nT))
    (σR : LeftV nS nT → ℤ) (σB : RightV nS nT → ℤ) (v : RightV nS nT)
    (h : HSHeaps inst) : HSHeaps inst × ℕ :=
  match v with
  | Sum.inl v₀ =>
    let r1 := eraseBFromCliques inst σB v₀ (initIdxB inst v₀) h
    if Sum.inr v₀ ∈ R' then
      let key := hsKeyE3 inst σR σB v₀
      let vEr := AVLTree.eraseVisits key r1.1.h23 + 1
      let h23' := AVLTree.erase key r1.1.h23
      let vMin := AVLTree.minimumVisits h23' + 1
      let sg := syncGlobalTag r1.1.hGlobal r1.1.cachedTag 1 (e23CompVal h23')
      ({ r1.1 with h23 := h23', hGlobal := sg.1, cachedTag := sg.2.1 },
        r1.2 + vEr + vMin + sg.2.2)
    else
      (r1.1, r1.2 + 1)
  | Sum.inr u₀ =>
    let key1 := hsKeyB1 σB u₀
    let vEr1 := AVLTree.eraseVisits key1 h.h1B + 1
    let h1B' := AVLTree.erase key1 h.h1B
    let vMin1 := AVLTree.minimumVisits h.h1R + 1 + AVLTree.minimumVisits h1B' + 1
    let sg1 := syncGlobalTag h.hGlobal h.cachedTag 0 (pairCompVal inst.wE1 h.h1R h1B')
    let h1 : HSHeaps inst := { h with h1B := h1B', hGlobal := sg1.1, cachedTag := sg1.2.1 }
    if Sum.inl u₀ ∈ R' then
      let key23 := hsKeyE2 inst σR σB u₀
      let vEr23 := AVLTree.eraseVisits key23 h1.h23 + 1
      let h23' := AVLTree.erase key23 h1.h23
      let vMin23 := AVLTree.minimumVisits h23' + 1
      let sg2 := syncGlobalTag h1.hGlobal h1.cachedTag 1 (e23CompVal h23')
      ({ h1 with h23 := h23', hGlobal := sg2.1, cachedTag := sg2.2.1 },
        vEr1 + vMin1 + sg1.2.2 + vEr23 + vMin23 + sg2.2.2)
    else
      (h1, vEr1 + vMin1 + sg1.2.2 + 1)

/-- Procedure `UPDATE_CLOSEST_PAIR(u, v)` (`main.tex:816`): removes `v` from `B'` and adds `u`
(with updated weight `σR'`) to `R'`. -/
def HSHeaps.updateClosestPair (inst : BicliqueInstance nS nT)
    (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT))
    (σR σR' : LeftV nS nT → ℤ) (σB : RightV nS nT → ℤ)
    (u : LeftV nS nT) (v : RightV nS nT) (h : HSHeaps inst) : HSHeaps inst × ℕ :=
  let r1 := h.removeRight inst R' σR σB v
  let r2 := r1.1.addLeft inst (B'.erase v) σR' σB u
  (r2.1, r1.2 + r2.2)

/-- Query the global bichromatic closest pair `(u*, v*) ∈ E ∩ (R' × B')` and its distance
`c(u*, v*) - σ_R(u*) - σ_B(v*)` from `hGlobal` (`main.tex:806`). -/
def HSHeaps.queryMin (inst : BicliqueInstance nS nT) (h : HSHeaps inst) :
    Option (LeftV nS nT × RightV nS nT × ℤ) × ℕ :=
  let vG := AVLTree.minimumVisits h.hGlobal + 1
  match AVLTree.minimum h.hGlobal with
  | none => (none, vG)
  | some gKey =>
    let val := (ofLex gKey).1
    let tag := (ofLex gKey).2
    if tag = 0 then
      let v1 := AVLTree.minimumVisits h.h1R + 1 + AVLTree.minimumVisits h.h1B + 1
      match AVLTree.minimum h.h1R, AVLTree.minimum h.h1B with
      | some rKey, some bKey =>
        if hr : (ofLex rKey).2 - 1 < nT then
          if hb : (ofLex bKey).2 - 1 < nS then
            (some (Sum.inr ⟨(ofLex rKey).2 - 1, hr⟩, Sum.inr ⟨(ofLex bKey).2 - 1, hb⟩, val),
              vG + v1)
          else (none, vG + v1)
        else (none, vG + v1)
      | _, _ => (none, vG + v1)
    else if tag = 1 then
      let v23 := AVLTree.minimumVisits h.h23 + 1
      match AVLTree.minimum h.h23 with
      | some eKey =>
        let m := (ofLex eKey).2
        if m % 2 = 0 then
          if hm : m / 2 < nS then
            let u₀ : Fin nS := ⟨m / 2, hm⟩
            (some (Sum.inl u₀, Sum.inr u₀, val), vG + v23)
          else (none, vG + v23)
        else
          if hm : m / 2 < nT then
            let v₀ : Fin nT := ⟨m / 2, hm⟩
            (some (Sum.inr v₀, Sum.inl v₀, val), vG + v23)
          else (none, vG + v23)
      | none => (none, vG + v23)
    else if hk : tag - 2 < inst.cliques.length then
      let k : Fin inst.cliques.length := ⟨tag - 2, hk⟩
      let vk := AVLTree.minimumVisits (h.hR k) + 1 + AVLTree.minimumVisits (h.hB k) + 1
      match AVLTree.minimum (h.hR k), AVLTree.minimum (h.hB k) with
      | some rKey, some bKey =>
        if hr : (ofLex rKey).2 - 1 < nS then
          if hb : (ofLex bKey).2 - 1 < nT then
            (some (Sum.inl ⟨(ofLex rKey).2 - 1, hr⟩, Sum.inl ⟨(ofLex bKey).2 - 1, hb⟩, val),
              vG + vk)
          else (none, vG + vk)
        else (none, vG + vk)
      | _, _ => (none, vG + vk)
    else
      (none, vG)

/-- Per-vertex update charge of `addLeft u`. -/
def addLeftCharge (inst : BicliqueInstance nS nT) : LeftV nS nT → ℕ
  | Sum.inl u₀ => (5 * (initIdxR inst u₀).length + 4) * hsTreeBound inst
  | Sum.inr _ => 9 * hsTreeBound inst

/-- Per-vertex update charge of `removeRight v`. -/
def removeRightCharge (inst : BicliqueInstance nS nT) : RightV nS nT → ℕ
  | Sum.inl v₀ => (5 * (initIdxB inst v₀).length + 4) * hsTreeBound inst
  | Sum.inr _ => 9 * hsTreeBound inst

theorem sum_addLeftCharge_le (inst : BicliqueInstance nS nT) :
    ∑ u : LeftV nS nT, addLeftCharge inst u ≤
      (5 * inst.coverSize + 9 * (nS + nT)) * hsTreeBound inst := by
  rw [Fintype.sum_sum_type]
  simp only [addLeftCharge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := sum_initIdx_eq_coverSize inst
  have hle : ∑ u : Fin nS, (initIdxR inst u).length ≤ inst.coverSize := by omega
  have hsub : 5 * (∑ u : Fin nS, (initIdxR inst u).length) + nS * 4 + nT * 9 ≤
      5 * inst.coverSize + 9 * (nS + nT) := by omega
  calc (5 * (∑ u : Fin nS, (initIdxR inst u).length) + nS * 4) * hsTreeBound inst +
        nT * (9 * hsTreeBound inst)
      = (5 * (∑ u : Fin nS, (initIdxR inst u).length) + nS * 4 + nT * 9) * hsTreeBound inst := by
        ring
    _ ≤ (5 * inst.coverSize + 9 * (nS + nT)) * hsTreeBound inst :=
        Nat.mul_le_mul_right _ hsub

theorem sum_removeRightCharge_le (inst : BicliqueInstance nS nT) :
    ∑ v : RightV nS nT, removeRightCharge inst v ≤
      (5 * inst.coverSize + 9 * (nS + nT)) * hsTreeBound inst := by
  rw [Fintype.sum_sum_type]
  simp only [removeRightCharge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := sum_initIdx_eq_coverSize inst
  have hle : ∑ v : Fin nT, (initIdxB inst v).length ≤ inst.coverSize := by omega
  have hsub : 5 * (∑ v : Fin nT, (initIdxB inst v).length) + nT * 4 + nS * 9 ≤
      5 * inst.coverSize + 9 * (nS + nT) := by omega
  calc (5 * (∑ v : Fin nT, (initIdxB inst v).length) + nT * 4) * hsTreeBound inst +
        nS * (9 * hsTreeBound inst)
      = (5 * (∑ v : Fin nT, (initIdxB inst v).length) + nT * 4 + nS * 9) * hsTreeBound inst := by
        ring
    _ ≤ (5 * inst.coverSize + 9 * (nS + nT)) * hsTreeBound inst :=
        Nat.mul_le_mul_right _ hsub

/-- `HSHeaps.addLeft` preserves `HSHeapsInv` (when `σR'` agrees with `σR` on `R'`) and uses at
most `addLeftCharge inst u` tree-node visits. -/
theorem HSHeapsInv.addLeft_spec {inst : BicliqueInstance nS nT}
    {R' : Finset (LeftV nS nT)} {B' : Finset (RightV nS nT)}
    {σR σR' : LeftV nS nT → ℤ} {σB : RightV nS nT → ℤ} {h : HSHeaps inst}
    (hinv : HSHeapsInv inst R' B' σR σB h)
    {u : LeftV nS nT}
    (hagree : ∀ x ∈ R', σR' x = σR x) :
    let res := h.addLeft inst B' σR' σB u
    HSHeapsInv inst (insert u R') B' σR' σB res.1 ∧
      res.2 ≤ addLeftCharge inst u := by
  intro res
  have hcards := hinv.card_bounds
  have hH_pos : 1 ≤ hsTreeBound inst := by rw [hsTreeBound_eq]; omega
  have hR_spec' : ∀ k : Fin inst.cliques.length,
      (h.hR k).elements =
        ((inst.cliques.get k).P.filter fun a => Sum.inl a ∈ R').image (hsKeyR0 σR') := fun k => by
    rw [hinv.hR_spec k]
    refine Finset.image_congr fun a ha => hsKeyR0_congr (hagree _ (Finset.mem_filter.mp ha).2).symm
  have h1R_spec' : h.h1R.elements =
      ((Finset.univ : Finset (Fin nT)).filter fun b => Sum.inr b ∈ R').image (hsKeyR1 σR') := by
    rw [hinv.h1R_spec]
    refine Finset.image_congr fun b hb => hsKeyR1_congr (hagree _ (Finset.mem_filter.mp hb).2).symm
  have h23_spec' : h.h23.elements =
      (((Finset.univ : Finset (Fin nS)).filter fun a =>
          Sum.inl a ∈ R' ∧ Sum.inr a ∈ B').image (hsKeyE2 inst σR' σB)) ∪
      (((Finset.univ : Finset (Fin nT)).filter fun b =>
          Sum.inr b ∈ R' ∧ Sum.inl b ∈ B').image (hsKeyE3 inst σR' σB)) := by
    rw [hinv.h23_spec]
    congr 1
    · refine Finset.image_congr fun a ha =>
        hsKeyE2_congr (hagree _ (Finset.mem_filter.mp ha).2.1).symm
    · refine Finset.image_congr fun b hb =>
        hsKeyE3_congr (hagree _ (Finset.mem_filter.mp hb).2.1).symm
  cases u with
  | inl u₀ =>
    have hRsub : ∀ k, (h.hR k).elements ⊆ (inst.cliques.get k).P.image (hsKeyR0 σR') := fun k => by
      rw [hR_spec' k]
      exact Finset.image_subset_image (Finset.filter_subset _ _)
    have hcl := insertRIntoCliques_spec (σR := σR') u₀ (initIdxR inst u₀)
      (fun k hk => mem_initIdxR.mp hk)
      hinv.hR_valid hRsub hinv.hB_valid hcards.2.1 hinv.hGlobal_valid hinv.hGlobal_spec
      hinv.cached_0 hinv.cached_1 hinv.cached_clique hinv.cached_gt
    set r1 := insertRIntoCliques inst σR' u₀ (initIdxR inst u₀) h
    have h1_Rspec : ∀ k : Fin inst.cliques.length,
        (r1.1.hR k).elements =
          ((inst.cliques.get k).P.filter fun a => Sum.inl a ∈ insert (Sum.inl u₀) R').image
            (hsKeyR0 σR') := fun k => by
      rw [hcl.2.1 k, hR_spec' k]
      simp only [mem_initIdxR]
      ext x
      by_cases huP : u₀ ∈ (inst.cliques.get k).P
      · simp only [huP, ↓reduceIte, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Sum.inl.injEq]
        constructor
        · rintro (rfl | ⟨a, ⟨haP, haR⟩, rfl⟩)
          · exact ⟨u₀, ⟨huP, Or.inl rfl⟩, rfl⟩
          · exact ⟨a, ⟨haP, Or.inr haR⟩, rfl⟩
        · rintro ⟨a, ⟨haP, rfl | haR⟩, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨a, ⟨haP, haR⟩, rfl⟩
      · simp only [huP, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
          Sum.inl.injEq]
        constructor
        · rintro ⟨a, ⟨haP, haR⟩, rfl⟩
          exact ⟨a, ⟨haP, Or.inr haR⟩, rfl⟩
        · rintro ⟨a, ⟨haP, rfl | haR⟩, rfl⟩
          · exact absurd haP huP
          · exact ⟨a, ⟨haP, haR⟩, rfl⟩
    have h1_Rne : ∀ k, (r1.1.hR k).elements.Nonempty → (inst.cliques.get k).P.Nonempty :=
      fun k ⟨x, hx⟩ => by
        rw [h1_Rspec k] at hx
        obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hx
        exact ⟨a, (Finset.mem_filter.mp ha).1⟩
    have h1_Gcard : r1.1.hGlobal.elements.card ≤ inst.coverSize + 2 :=
      card_hGlobal_le_of_spec hcl.1 h1_Rne hcl.2.2.2.2.2.2.2.1
        hcl.2.2.2.2.2.2.2.2.2.2.1 hcl.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases hB : Sum.inr u₀ ∈ B'
    · set key := hsKeyE2 inst σR' σB u₀
      set h23' := AVLTree.insert key r1.1.h23
      have hh23'_v : h23'.Valid :=
        AVLTree.valid_insert (by rw [hcl.2.2.2.2.2.1]; exact hinv.h23_valid) key
      have hsync := syncGlobalTag_spec hcl.2.2.2.2.2.2.1 hcl.2.2.2.2.2.2.2.1 1 (e23CompVal h23')
      set sg := syncGlobalTag r1.1.hGlobal r1.1.cachedTag 1 (e23CompVal h23')
      have hres_eq : res = ({ r1.1 with h23 := h23', hGlobal := sg.1, cachedTag := sg.2.1 },
          r1.2 + (AVLTree.searchVisits key r1.1.h23 + 1) +
            (AVLTree.minimumVisits h23' + 1) + sg.2.2) := by
        simp [res, HSHeaps.addLeft, hB, r1, key, h23', sg]
      rw [hres_eq]
      refine ⟨?_, ?_⟩
      · refine
          { hR_valid := hcl.1
            hR_spec := h1_Rspec
            hB_valid := by rw [hcl.2.2.1]; exact hinv.hB_valid
            hB_spec := by rw [hcl.2.2.1]; exact hinv.hB_spec
            h1R_valid := by rw [hcl.2.2.2.1]; exact hinv.h1R_valid
            h1R_spec := by
              rw [hcl.2.2.2.1, h1R_spec']
              congr 1; ext b; simp
            h1B_valid := by rw [hcl.2.2.2.2.1]; exact hinv.h1B_valid
            h1B_spec := by rw [hcl.2.2.2.2.1]; exact hinv.h1B_spec
            h23_valid := hh23'_v
            h23_spec := by
              dsimp only [h23']
              rw [AVLTree.elements_insert, hcl.2.2.2.2.2.1, h23_spec']
              ext x
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, Sum.inl.injEq, reduceCtorEq, false_or]
              constructor
              · rintro (rfl | ⟨a, ⟨haR, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hbB⟩, rfl⟩)
                · exact Or.inl ⟨u₀, ⟨Or.inl rfl, hB⟩, rfl⟩
                · exact Or.inl ⟨a, ⟨Or.inr haR, haB⟩, rfl⟩
                · exact Or.inr ⟨b, ⟨hbR, hbB⟩, rfl⟩
              · rintro (⟨a, ⟨rfl | haR, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hbB⟩, rfl⟩)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl ⟨a, ⟨haR, haB⟩, rfl⟩)
                · exact Or.inr (Or.inr ⟨b, ⟨hbR, hbB⟩, rfl⟩)
            hGlobal_valid := hsync.1
            hGlobal_spec := hsync.2.1
            cached_0 := by
              simp only [sg, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega)]
              exact hcl.2.2.2.2.2.2.2.2.1
            cached_1 := by
              simp only [sg, syncGlobalTag_cachedTag, Function.update_self]
            cached_clique := fun k => by
              simp only [sg, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega)]
              exact hcl.2.2.2.2.2.2.2.2.2.2.1 k
            cached_gt := fun tag htag => by
              simp only [sg, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega)]
              exact hcl.2.2.2.2.2.2.2.2.2.2.2.1 tag htag }
      · have hh23_card : r1.1.h23.elements.card ≤ nS + nT := by
          rw [hcl.2.2.2.2.2.1]; exact hcards.2.2.2.2.1
        have hh23'_card : h23'.elements.card ≤ nS + nT + 1 := by
          dsimp only [h23']
          rw [AVLTree.elements_insert]
          exact (Finset.card_insert_le _ _).trans (by omega)
        have hvIns : AVLTree.searchVisits key r1.1.h23 + 1 ≤ hsTreeBound inst := by
          have hv : r1.1.h23.Valid := by rw [hcl.2.2.2.2.2.1]; exact hinv.h23_valid
          exact (Nat.add_le_add_right
            (AVLTree.searchVisits_le_cachedHeight hv.heightConsistent key) 1).trans
            (height_le_hsTreeBound hv (by omega))
        have hvMin : AVLTree.minimumVisits h23' + 1 ≤ hsTreeBound inst :=
          (Nat.add_le_add_right
            (AVLTree.minimumVisits_le_cachedHeight hh23'_v.heightConsistent) 1).trans
            (height_le_hsTreeBound hh23'_v (by omega))
        have hvSync : sg.2.2 ≤ 2 * hsTreeBound inst := by
          have hlog : Nat.log 2 (r1.1.hGlobal.elements.card + 1) ≤
              Nat.log 2 (inst.coverSize + nS + nT + 3) :=
            Nat.log_mono_right (by omega)
          rw [hsTreeBound_eq]
          have h2 := hsync.2.2
          omega
        have hr1_le := hcl.2.2.2.2.2.2.2.2.2.2.2.2
        dsimp only [addLeftCharge]
        nlinarith
    · have hres_eq : res = (r1.1, r1.2 + 1) := by simp [res, HSHeaps.addLeft, hB, r1]
      rw [hres_eq]
      refine ⟨?_, ?_⟩
      · refine
          { hR_valid := hcl.1
            hR_spec := h1_Rspec
            hB_valid := by rw [hcl.2.2.1]; exact hinv.hB_valid
            hB_spec := by rw [hcl.2.2.1]; exact hinv.hB_spec
            h1R_valid := by rw [hcl.2.2.2.1]; exact hinv.h1R_valid
            h1R_spec := by
              rw [hcl.2.2.2.1, h1R_spec']
              congr 1; ext b; simp
            h1B_valid := by rw [hcl.2.2.2.2.1]; exact hinv.h1B_valid
            h1B_spec := by rw [hcl.2.2.2.2.1]; exact hinv.h1B_spec
            h23_valid := by rw [hcl.2.2.2.2.2.1]; exact hinv.h23_valid
            h23_spec := by
              rw [hcl.2.2.2.2.2.1, h23_spec']
              ext x
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, Sum.inl.injEq, reduceCtorEq, false_or]
              constructor
              · rintro (⟨a, ⟨haR, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hbB⟩, rfl⟩)
                · exact Or.inl ⟨a, ⟨Or.inr haR, haB⟩, rfl⟩
                · exact Or.inr ⟨b, ⟨hbR, hbB⟩, rfl⟩
              · rintro (⟨a, ⟨rfl | haR, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hbB⟩, rfl⟩)
                · exact absurd haB hB
                · exact Or.inl ⟨a, ⟨haR, haB⟩, rfl⟩
                · exact Or.inr ⟨b, ⟨hbR, hbB⟩, rfl⟩
            hGlobal_valid := hcl.2.2.2.2.2.2.1
            hGlobal_spec := hcl.2.2.2.2.2.2.2.1
            cached_0 := hcl.2.2.2.2.2.2.2.2.1
            cached_1 := hcl.2.2.2.2.2.2.2.2.2.1
            cached_clique := hcl.2.2.2.2.2.2.2.2.2.2.1
            cached_gt := hcl.2.2.2.2.2.2.2.2.2.2.2.1 }
      · have hr1_le := hcl.2.2.2.2.2.2.2.2.2.2.2.2
        dsimp only [addLeftCharge]
        nlinarith
  | inr v₀ =>
    set key1 := hsKeyR1 σR' v₀
    set h1R' := AVLTree.insert key1 h.h1R
    have hh1R'_v : h1R'.Valid := AVLTree.valid_insert hinv.h1R_valid key1
    have hh1R'_spec : h1R'.elements =
        ((Finset.univ : Finset (Fin nT)).filter fun b => Sum.inr b ∈ insert (Sum.inr v₀) R').image
          (hsKeyR1 σR') := by
      dsimp only [h1R']
      rw [AVLTree.elements_insert, h1R_spec']
      ext x
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Sum.inr.injEq]
      constructor
      · rintro (rfl | ⟨b, hbR, rfl⟩)
        · exact ⟨v₀, Or.inl rfl, rfl⟩
        · exact ⟨b, Or.inr hbR, rfl⟩
      · rintro ⟨b, rfl | hbR, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b, hbR, rfl⟩
    have hh1R'_card : h1R'.elements.card ≤ nT := by
      rw [hh1R'_spec]
      calc (((Finset.univ : Finset (Fin nT)).filter _).image _).card
          ≤ ((Finset.univ : Finset (Fin nT)).filter _).card := Finset.card_image_le
        _ ≤ nT := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin nT)) _
    have hsync1 := syncGlobalTag_spec hinv.hGlobal_valid hinv.hGlobal_spec 0
      (pairCompVal inst.wE1 h1R' h.h1B)
    set sg1 := syncGlobalTag h.hGlobal h.cachedTag 0 (pairCompVal inst.wE1 h1R' h.h1B)
    set h1 : HSHeaps inst := { h with h1R := h1R', hGlobal := sg1.1, cachedTag := sg1.2.1 }
    have hvIns1 : AVLTree.searchVisits key1 h.h1R + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right
        (AVLTree.searchVisits_le_cachedHeight hinv.h1R_valid.heightConsistent key1) 1).trans
        (height_le_hsTreeBound hinv.h1R_valid (by have := hcards.2.2.1; omega))
    have hvMin1R : AVLTree.minimumVisits h1R' + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right
        (AVLTree.minimumVisits_le_cachedHeight hh1R'_v.heightConsistent) 1).trans
        (height_le_hsTreeBound hh1R'_v (by omega))
    have hvMin1B : AVLTree.minimumVisits h.h1B + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right
        (AVLTree.minimumVisits_le_cachedHeight hinv.h1B_valid.heightConsistent) 1).trans
        (height_le_hsTreeBound hinv.h1B_valid (by have := hcards.2.2.2.1; omega))
    have hvSync1 : sg1.2.2 ≤ 2 * hsTreeBound inst := by
      have hlog : Nat.log 2 (h.hGlobal.elements.card + 1) ≤
          Nat.log 2 (inst.coverSize + nS + nT + 3) :=
        Nat.log_mono_right (by have := hcards.2.2.2.2.2; omega)
      rw [hsTreeBound_eq]
      have h2 := hsync1.2.2
      omega
    have hRne : ∀ k, (h.hR k).elements.Nonempty → (inst.cliques.get k).P.Nonempty :=
      fun k ⟨x, hx⟩ => by
        rw [hinv.hR_spec k] at hx
        obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hx
        exact ⟨a, (Finset.mem_filter.mp ha).1⟩
    have h1_ck : ∀ k : Fin inst.cliques.length,
        sg1.2.1 (k.val + 2) = pairCompVal (inst.cliques.get k).weight (h.hR k) (h.hB k) :=
      fun k => by
        simp only [sg1, syncGlobalTag_cachedTag]
        rw [Function.update_of_ne (by omega)]
        exact hinv.cached_clique k
    have h1_cgt : ∀ tag, inst.cliques.length + 2 ≤ tag → sg1.2.1 tag = none := fun tag htag => by
      simp only [sg1, syncGlobalTag_cachedTag]
      rw [Function.update_of_ne (by omega)]
      exact hinv.cached_gt tag htag
    have h1_Gcard : sg1.1.elements.card ≤ inst.coverSize + 2 :=
      card_hGlobal_le_of_spec hinv.hR_valid hRne hsync1.2.1 h1_ck h1_cgt
    by_cases hB : Sum.inl v₀ ∈ B'
    · set key23 := hsKeyE3 inst σR' σB v₀
      set h23' := AVLTree.insert key23 h1.h23
      have hh23'_v : h23'.Valid := AVLTree.valid_insert hinv.h23_valid key23
      have hsync2 := syncGlobalTag_spec hsync1.1 hsync1.2.1 1 (e23CompVal h23')
      set sg2 := syncGlobalTag h1.hGlobal h1.cachedTag 1 (e23CompVal h23')
      have hres_eq : res = ({ h1 with h23 := h23', hGlobal := sg2.1, cachedTag := sg2.2.1 },
          (AVLTree.searchVisits key1 h.h1R + 1) +
            (AVLTree.minimumVisits h1R' + 1 + AVLTree.minimumVisits h.h1B + 1) +
            sg1.2.2 + (AVLTree.searchVisits key23 h1.h23 + 1) +
            (AVLTree.minimumVisits h23' + 1) + sg2.2.2) := by
        simp [res, HSHeaps.addLeft, hB, key1, h1R', sg1, h1, key23, h23', sg2]
      rw [hres_eq]
      refine ⟨?_, ?_⟩
      · refine
          { hR_valid := hinv.hR_valid
            hR_spec := fun k => by rw [hR_spec' k]; congr 1; ext a; simp
            hB_valid := hinv.hB_valid
            hB_spec := hinv.hB_spec
            h1R_valid := hh1R'_v
            h1R_spec := hh1R'_spec
            h1B_valid := hinv.h1B_valid
            h1B_spec := hinv.h1B_spec
            h23_valid := hh23'_v
            h23_spec := by
              dsimp only [h23', h1]
              rw [AVLTree.elements_insert, h23_spec']
              ext x
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, Sum.inr.injEq, reduceCtorEq, false_or]
              constructor
              · rintro (rfl | ⟨a, ⟨haR, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hbB⟩, rfl⟩)
                · exact Or.inr ⟨v₀, ⟨Or.inl rfl, hB⟩, rfl⟩
                · exact Or.inl ⟨a, ⟨haR, haB⟩, rfl⟩
                · exact Or.inr ⟨b, ⟨Or.inr hbR, hbB⟩, rfl⟩
              · rintro (⟨a, ⟨haR, haB⟩, rfl⟩ | ⟨b, ⟨rfl | hbR, hbB⟩, rfl⟩)
                · exact Or.inr (Or.inl ⟨a, ⟨haR, haB⟩, rfl⟩)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨b, ⟨hbR, hbB⟩, rfl⟩)
            hGlobal_valid := hsync2.1
            hGlobal_spec := hsync2.2.1
            cached_0 := by
              simp only [sg2, h1, sg1, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega), Function.update_self]
            cached_1 := by
              simp only [sg2, syncGlobalTag_cachedTag, Function.update_self]
            cached_clique := fun k => by
              simp only [sg2, h1, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega)]
              exact h1_ck k
            cached_gt := fun tag htag => by
              simp only [sg2, h1, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega)]
              exact h1_cgt tag htag }
      · have hh23'_card : h23'.elements.card ≤ nS + nT + 1 := by
          dsimp only [h23', h1]
          rw [AVLTree.elements_insert]
          exact (Finset.card_insert_le _ _).trans (by have := hcards.2.2.2.2.1; omega)
        have hvIns23 : AVLTree.searchVisits key23 h1.h23 + 1 ≤ hsTreeBound inst :=
          (Nat.add_le_add_right
            (AVLTree.searchVisits_le_cachedHeight hinv.h23_valid.heightConsistent key23) 1).trans
            (height_le_hsTreeBound hinv.h23_valid (by have := hcards.2.2.2.2.1; omega))
        have hvMin23 : AVLTree.minimumVisits h23' + 1 ≤ hsTreeBound inst :=
          (Nat.add_le_add_right
            (AVLTree.minimumVisits_le_cachedHeight hh23'_v.heightConsistent) 1).trans
            (height_le_hsTreeBound hh23'_v (by omega))
        have hvSync2 : sg2.2.2 ≤ 2 * hsTreeBound inst := by
          have hlog : Nat.log 2 (sg1.1.elements.card + 1) ≤
              Nat.log 2 (inst.coverSize + nS + nT + 3) :=
            Nat.log_mono_right (by omega)
          rw [hsTreeBound_eq]
          have h2 := hsync2.2.2
          omega
        dsimp only [addLeftCharge]
        nlinarith
    · have hres_eq : res = (h1, (AVLTree.searchVisits key1 h.h1R + 1) +
          (AVLTree.minimumVisits h1R' + 1 + AVLTree.minimumVisits h.h1B + 1) + sg1.2.2 + 1) := by
        simp [res, HSHeaps.addLeft, hB, key1, h1R', sg1, h1]
      rw [hres_eq]
      refine ⟨?_, ?_⟩
      · refine
          { hR_valid := hinv.hR_valid
            hR_spec := fun k => by rw [hR_spec' k]; congr 1; ext a; simp
            hB_valid := hinv.hB_valid
            hB_spec := hinv.hB_spec
            h1R_valid := hh1R'_v
            h1R_spec := hh1R'_spec
            h1B_valid := hinv.h1B_valid
            h1B_spec := hinv.h1B_spec
            h23_valid := hinv.h23_valid
            h23_spec := by
              dsimp only [h1]
              rw [h23_spec']
              ext x
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, Sum.inr.injEq, reduceCtorEq, false_or]
              constructor
              · rintro (⟨a, ⟨haR, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hbB⟩, rfl⟩)
                · exact Or.inl ⟨a, ⟨haR, haB⟩, rfl⟩
                · exact Or.inr ⟨b, ⟨Or.inr hbR, hbB⟩, rfl⟩
              · rintro (⟨a, ⟨haR, haB⟩, rfl⟩ | ⟨b, ⟨rfl | hbR, hbB⟩, rfl⟩)
                · exact Or.inl ⟨a, ⟨haR, haB⟩, rfl⟩
                · exact absurd hbB hB
                · exact Or.inr ⟨b, ⟨hbR, hbB⟩, rfl⟩
            hGlobal_valid := hsync1.1
            hGlobal_spec := hsync1.2.1
            cached_0 := by
              simp only [h1, sg1, syncGlobalTag_cachedTag, Function.update_self]
            cached_1 := by
              simp only [h1, sg1, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega)]
              exact hinv.cached_1
            cached_clique := h1_ck
            cached_gt := h1_cgt }
      · dsimp only [addLeftCharge]
        nlinarith

/-- `HSHeaps.removeRight` preserves `HSHeapsInv` and uses at most `removeRightCharge inst v`
tree-node visits. -/
theorem HSHeapsInv.removeRight_spec {inst : BicliqueInstance nS nT}
    {R' : Finset (LeftV nS nT)} {B' : Finset (RightV nS nT)}
    {σR : LeftV nS nT → ℤ} {σB : RightV nS nT → ℤ} {h : HSHeaps inst}
    (hinv : HSHeapsInv inst R' B' σR σB h) (v : RightV nS nT) :
    let res := h.removeRight inst R' σR σB v
    HSHeapsInv inst R' (B'.erase v) σR σB res.1 ∧
      res.2 ≤ removeRightCharge inst v := by
  intro res
  have hcards := hinv.card_bounds
  have hH_pos : 1 ≤ hsTreeBound inst := by rw [hsTreeBound_eq]; omega
  have hRne : ∀ k, (h.hR k).elements.Nonempty → (inst.cliques.get k).P.Nonempty :=
    fun k ⟨x, hx⟩ => by
      rw [hinv.hR_spec k] at hx
      obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hx
      exact ⟨a, (Finset.mem_filter.mp ha).1⟩
  cases v with
  | inl v₀ =>
    have hcl := eraseBFromCliques_spec (σB := σB) v₀ (initIdxB inst v₀)
      hinv.hR_valid hcards.1 hRne hinv.hB_valid hcards.2.1 hinv.hGlobal_valid hinv.hGlobal_spec
      hinv.cached_0 hinv.cached_1 hinv.cached_clique hinv.cached_gt
    set r1 := eraseBFromCliques inst σB v₀ (initIdxB inst v₀) h
    have h1_Bspec : ∀ k : Fin inst.cliques.length,
        (r1.1.hB k).elements =
          ((inst.cliques.get k).Q.filter fun b => Sum.inl b ∈ B'.erase (Sum.inl v₀)).image
            (hsKeyB0 σB) := fun k => by
      rw [hcl.2.2.1 k, hinv.hB_spec k]
      simp only [mem_initIdxB]
      ext x
      by_cases hvQ : v₀ ∈ (inst.cliques.get k).Q
      · simp only [hvQ, ↓reduceIte, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
          ne_eq, Sum.inl.injEq]
        constructor
        · rintro ⟨hne, b, ⟨hbQ, hbB⟩, rfl⟩
          exact ⟨b, ⟨hbQ, fun heq => hne (by rw [heq]), hbB⟩, rfl⟩
        · rintro ⟨b, ⟨hbQ, hne, hbB⟩, rfl⟩
          exact ⟨fun heq => hne (hsKeyB0_inj σB heq), b, ⟨hbQ, hbB⟩, rfl⟩
      · simp only [hvQ, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_erase,
          ne_eq, Sum.inl.injEq]
        constructor
        · rintro ⟨b, ⟨hbQ, hbB⟩, rfl⟩
          exact ⟨b, ⟨hbQ, fun heq => hvQ (heq ▸ hbQ), hbB⟩, rfl⟩
        · rintro ⟨b, ⟨hbQ, _, hbB⟩, rfl⟩
          exact ⟨b, ⟨hbQ, hbB⟩, rfl⟩
    have h1_Gcard : r1.1.hGlobal.elements.card ≤ inst.coverSize + 2 :=
      card_hGlobal_le_of_spec (by rw [hcl.1]; exact hinv.hR_valid)
        (by rw [hcl.1]; exact hRne) hcl.2.2.2.2.2.2.2.1
        hcl.2.2.2.2.2.2.2.2.2.2.1 hcl.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases hR : Sum.inr v₀ ∈ R'
    · set key := hsKeyE3 inst σR σB v₀
      set h23' := AVLTree.erase key r1.1.h23
      have hh23_v : r1.1.h23.Valid := by rw [hcl.2.2.2.2.2.1]; exact hinv.h23_valid
      have hh23'_v : h23'.Valid := AVLTree.valid_erase hh23_v key
      have hsync := syncGlobalTag_spec hcl.2.2.2.2.2.2.1 hcl.2.2.2.2.2.2.2.1 1 (e23CompVal h23')
      set sg := syncGlobalTag r1.1.hGlobal r1.1.cachedTag 1 (e23CompVal h23')
      have hres_eq : res = ({ r1.1 with h23 := h23', hGlobal := sg.1, cachedTag := sg.2.1 },
          r1.2 + (AVLTree.eraseVisits key r1.1.h23 + 1) +
            (AVLTree.minimumVisits h23' + 1) + sg.2.2) := by
        simp [res, HSHeaps.removeRight, hR, r1, key, h23', sg]
      rw [hres_eq]
      refine ⟨?_, ?_⟩
      · refine
          { hR_valid := by rw [hcl.1]; exact hinv.hR_valid
            hR_spec := by rw [hcl.1]; exact hinv.hR_spec
            hB_valid := hcl.2.1
            hB_spec := h1_Bspec
            h1R_valid := by rw [hcl.2.2.2.1]; exact hinv.h1R_valid
            h1R_spec := by rw [hcl.2.2.2.1]; exact hinv.h1R_spec
            h1B_valid := by rw [hcl.2.2.2.2.1]; exact hinv.h1B_valid
            h1B_spec := by
              rw [hcl.2.2.2.2.1, hinv.h1B_spec]
              congr 1; ext a; simp
            h23_valid := hh23'_v
            h23_spec := by
              dsimp only [h23']
              rw [AVLTree.elements_erase hh23_v.ordered, hcl.2.2.2.2.2.1, hinv.h23_spec]
              ext x
              simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true]
              constructor
              · rintro ⟨hne, ⟨a, ⟨haR, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hbB⟩, rfl⟩⟩
                · exact Or.inl ⟨a, ⟨haR, haB⟩, rfl⟩
                · exact Or.inr ⟨b, ⟨hbR, fun heq => hne (by rw [heq]), hbB⟩, rfl⟩
              · rintro (⟨a, ⟨haR, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hne, hbB⟩, rfl⟩)
                · exact ⟨hsKeyE2_ne_hsKeyE3 inst σR σB a v₀, Or.inl ⟨a, ⟨haR, haB⟩, rfl⟩⟩
                · exact ⟨fun heq => hne (hsKeyE3_inj inst σR σB heq), Or.inr ⟨b, ⟨hbR, hbB⟩, rfl⟩⟩
            hGlobal_valid := hsync.1
            hGlobal_spec := hsync.2.1
            cached_0 := by
              simp only [sg, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega)]
              exact hcl.2.2.2.2.2.2.2.2.1
            cached_1 := by
              simp only [sg, syncGlobalTag_cachedTag, Function.update_self]
            cached_clique := fun k => by
              simp only [sg, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega)]
              exact hcl.2.2.2.2.2.2.2.2.2.2.1 k
            cached_gt := fun tag htag => by
              simp only [sg, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega)]
              exact hcl.2.2.2.2.2.2.2.2.2.2.2.1 tag htag }
      · have hh23_card : r1.1.h23.elements.card ≤ nS + nT := by
          rw [hcl.2.2.2.2.2.1]; exact hcards.2.2.2.2.1
        have hh23'_card : h23'.elements.card ≤ nS + nT := by
          dsimp only [h23']
          rw [AVLTree.elements_erase hh23_v.ordered]
          exact Finset.card_erase_le.trans hh23_card
        have hvEr : AVLTree.eraseVisits key r1.1.h23 + 1 ≤ hsTreeBound inst :=
          (Nat.add_le_add_right
            (AVLTree.eraseVisits_le_cachedHeight hh23_v.heightConsistent key) 1).trans
            (height_le_hsTreeBound hh23_v (by omega))
        have hvMin : AVLTree.minimumVisits h23' + 1 ≤ hsTreeBound inst :=
          (Nat.add_le_add_right
            (AVLTree.minimumVisits_le_cachedHeight hh23'_v.heightConsistent) 1).trans
            (height_le_hsTreeBound hh23'_v (by omega))
        have hvSync : sg.2.2 ≤ 2 * hsTreeBound inst := by
          have hlog : Nat.log 2 (r1.1.hGlobal.elements.card + 1) ≤
              Nat.log 2 (inst.coverSize + nS + nT + 3) :=
            Nat.log_mono_right (by omega)
          rw [hsTreeBound_eq]
          have h2 := hsync.2.2
          omega
        have hr1_le := hcl.2.2.2.2.2.2.2.2.2.2.2.2
        dsimp only [removeRightCharge]
        nlinarith
    · have hres_eq : res = (r1.1, r1.2 + 1) := by simp [res, HSHeaps.removeRight, hR, r1]
      rw [hres_eq]
      refine ⟨?_, ?_⟩
      · refine
          { hR_valid := by rw [hcl.1]; exact hinv.hR_valid
            hR_spec := by rw [hcl.1]; exact hinv.hR_spec
            hB_valid := hcl.2.1
            hB_spec := h1_Bspec
            h1R_valid := by rw [hcl.2.2.2.1]; exact hinv.h1R_valid
            h1R_spec := by rw [hcl.2.2.2.1]; exact hinv.h1R_spec
            h1B_valid := by rw [hcl.2.2.2.2.1]; exact hinv.h1B_valid
            h1B_spec := by
              rw [hcl.2.2.2.2.1, hinv.h1B_spec]
              congr 1; ext a; simp
            h23_valid := by rw [hcl.2.2.2.2.2.1]; exact hinv.h23_valid
            h23_spec := by
              rw [hcl.2.2.2.2.2.1, hinv.h23_spec]
              ext x
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_erase, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true]
              constructor
              · rintro (⟨a, ⟨haR, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hbB⟩, rfl⟩)
                · exact Or.inl ⟨a, ⟨haR, haB⟩, rfl⟩
                · exact Or.inr ⟨b, ⟨hbR, fun heq => hR (heq ▸ hbR), hbB⟩, rfl⟩
              · rintro (⟨a, ⟨haR, haB⟩, rfl⟩ | ⟨b, ⟨hbR, _, hbB⟩, rfl⟩)
                · exact Or.inl ⟨a, ⟨haR, haB⟩, rfl⟩
                · exact Or.inr ⟨b, ⟨hbR, hbB⟩, rfl⟩
            hGlobal_valid := hcl.2.2.2.2.2.2.1
            hGlobal_spec := hcl.2.2.2.2.2.2.2.1
            cached_0 := hcl.2.2.2.2.2.2.2.2.1
            cached_1 := hcl.2.2.2.2.2.2.2.2.2.1
            cached_clique := hcl.2.2.2.2.2.2.2.2.2.2.1
            cached_gt := hcl.2.2.2.2.2.2.2.2.2.2.2.1 }
      · have hr1_le := hcl.2.2.2.2.2.2.2.2.2.2.2.2
        dsimp only [removeRightCharge]
        nlinarith
  | inr u₀ =>
    set key1 := hsKeyB1 σB u₀
    set h1B' := AVLTree.erase key1 h.h1B
    have hh1B'_v : h1B'.Valid := AVLTree.valid_erase hinv.h1B_valid key1
    have hh1B'_spec : h1B'.elements =
        ((Finset.univ : Finset (Fin nS)).filter fun a => Sum.inr a ∈ B'.erase (Sum.inr u₀)).image
          (hsKeyB1 σB) := by
      dsimp only [h1B']
      rw [AVLTree.elements_erase hinv.h1B_valid.ordered, hinv.h1B_spec]
      ext x
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, ne_eq, Sum.inr.injEq]
      constructor
      · rintro ⟨hne, a, haB, rfl⟩
        exact ⟨a, ⟨fun heq => hne (by rw [heq]), haB⟩, rfl⟩
      · rintro ⟨a, ⟨hne, haB⟩, rfl⟩
        exact ⟨fun heq => hne (hsKeyB1_inj σB heq), a, haB, rfl⟩
    have hh1B'_card : h1B'.elements.card ≤ nS := by
      dsimp only [h1B']
      rw [AVLTree.elements_erase hinv.h1B_valid.ordered]
      exact Finset.card_erase_le.trans hcards.2.2.2.1
    have hsync1 := syncGlobalTag_spec hinv.hGlobal_valid hinv.hGlobal_spec 0
      (pairCompVal inst.wE1 h.h1R h1B')
    set sg1 := syncGlobalTag h.hGlobal h.cachedTag 0 (pairCompVal inst.wE1 h.h1R h1B')
    set h1 : HSHeaps inst := { h with h1B := h1B', hGlobal := sg1.1, cachedTag := sg1.2.1 }
    have hvEr1 : AVLTree.eraseVisits key1 h.h1B + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right
        (AVLTree.eraseVisits_le_cachedHeight hinv.h1B_valid.heightConsistent key1) 1).trans
        (height_le_hsTreeBound hinv.h1B_valid (by have := hcards.2.2.2.1; omega))
    have hvMin1R : AVLTree.minimumVisits h.h1R + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right
        (AVLTree.minimumVisits_le_cachedHeight hinv.h1R_valid.heightConsistent) 1).trans
        (height_le_hsTreeBound hinv.h1R_valid (by have := hcards.2.2.1; omega))
    have hvMin1B : AVLTree.minimumVisits h1B' + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right
        (AVLTree.minimumVisits_le_cachedHeight hh1B'_v.heightConsistent) 1).trans
        (height_le_hsTreeBound hh1B'_v (by omega))
    have hvSync1 : sg1.2.2 ≤ 2 * hsTreeBound inst := by
      have hlog : Nat.log 2 (h.hGlobal.elements.card + 1) ≤
          Nat.log 2 (inst.coverSize + nS + nT + 3) :=
        Nat.log_mono_right (by have := hcards.2.2.2.2.2; omega)
      rw [hsTreeBound_eq]
      have h2 := hsync1.2.2
      omega
    have h1_ck : ∀ k : Fin inst.cliques.length,
        sg1.2.1 (k.val + 2) = pairCompVal (inst.cliques.get k).weight (h.hR k) (h.hB k) :=
      fun k => by
        simp only [sg1, syncGlobalTag_cachedTag]
        rw [Function.update_of_ne (by omega)]
        exact hinv.cached_clique k
    have h1_cgt : ∀ tag, inst.cliques.length + 2 ≤ tag → sg1.2.1 tag = none := fun tag htag => by
      simp only [sg1, syncGlobalTag_cachedTag]
      rw [Function.update_of_ne (by omega)]
      exact hinv.cached_gt tag htag
    have h1_Gcard : sg1.1.elements.card ≤ inst.coverSize + 2 :=
      card_hGlobal_le_of_spec hinv.hR_valid hRne hsync1.2.1 h1_ck h1_cgt
    by_cases hR : Sum.inl u₀ ∈ R'
    · set key23 := hsKeyE2 inst σR σB u₀
      set h23' := AVLTree.erase key23 h1.h23
      have hh23'_v : h23'.Valid := AVLTree.valid_erase hinv.h23_valid key23
      have hsync2 := syncGlobalTag_spec hsync1.1 hsync1.2.1 1 (e23CompVal h23')
      set sg2 := syncGlobalTag h1.hGlobal h1.cachedTag 1 (e23CompVal h23')
      have hres_eq : res = ({ h1 with h23 := h23', hGlobal := sg2.1, cachedTag := sg2.2.1 },
          (AVLTree.eraseVisits key1 h.h1B + 1) +
            (AVLTree.minimumVisits h.h1R + 1 + AVLTree.minimumVisits h1B' + 1) +
            sg1.2.2 + (AVLTree.eraseVisits key23 h1.h23 + 1) +
            (AVLTree.minimumVisits h23' + 1) + sg2.2.2) := by
        simp [res, HSHeaps.removeRight, hR, key1, h1B', sg1, h1, key23, h23', sg2]
      rw [hres_eq]
      refine ⟨?_, ?_⟩
      · refine
          { hR_valid := hinv.hR_valid
            hR_spec := hinv.hR_spec
            hB_valid := hinv.hB_valid
            hB_spec := fun k => by rw [hinv.hB_spec k]; congr 1; ext b; simp
            h1R_valid := hinv.h1R_valid
            h1R_spec := hinv.h1R_spec
            h1B_valid := hh1B'_v
            h1B_spec := hh1B'_spec
            h23_valid := hh23'_v
            h23_spec := by
              dsimp only [h23', h1]
              rw [AVLTree.elements_erase hinv.h23_valid.ordered, hinv.h23_spec]
              ext x
              simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, ne_eq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true]
              constructor
              · rintro ⟨hne, ⟨a, ⟨haR, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hbB⟩, rfl⟩⟩
                · exact Or.inl ⟨a, ⟨haR, fun heq => hne (by rw [heq]), haB⟩, rfl⟩
                · exact Or.inr ⟨b, ⟨hbR, hbB⟩, rfl⟩
              · rintro (⟨a, ⟨haR, hne, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hbB⟩, rfl⟩)
                · exact ⟨fun heq => hne (hsKeyE2_inj inst σR σB heq), Or.inl ⟨a, ⟨haR, haB⟩, rfl⟩⟩
                · exact ⟨(hsKeyE2_ne_hsKeyE3 inst σR σB u₀ b).symm, Or.inr ⟨b, ⟨hbR, hbB⟩, rfl⟩⟩
            hGlobal_valid := hsync2.1
            hGlobal_spec := hsync2.2.1
            cached_0 := by
              simp only [sg2, h1, sg1, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega), Function.update_self]
            cached_1 := by
              simp only [sg2, syncGlobalTag_cachedTag, Function.update_self]
            cached_clique := fun k => by
              simp only [sg2, h1, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega)]
              exact h1_ck k
            cached_gt := fun tag htag => by
              simp only [sg2, h1, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega)]
              exact h1_cgt tag htag }
      · have hh23'_card : h23'.elements.card ≤ nS + nT := by
          dsimp only [h23', h1]
          rw [AVLTree.elements_erase hinv.h23_valid.ordered]
          exact Finset.card_erase_le.trans hcards.2.2.2.2.1
        have hvEr23 : AVLTree.eraseVisits key23 h1.h23 + 1 ≤ hsTreeBound inst :=
          (Nat.add_le_add_right
            (AVLTree.eraseVisits_le_cachedHeight hinv.h23_valid.heightConsistent key23) 1).trans
            (height_le_hsTreeBound hinv.h23_valid (by have := hcards.2.2.2.2.1; omega))
        have hvMin23 : AVLTree.minimumVisits h23' + 1 ≤ hsTreeBound inst :=
          (Nat.add_le_add_right
            (AVLTree.minimumVisits_le_cachedHeight hh23'_v.heightConsistent) 1).trans
            (height_le_hsTreeBound hh23'_v (by omega))
        have hvSync2 : sg2.2.2 ≤ 2 * hsTreeBound inst := by
          have hlog : Nat.log 2 (sg1.1.elements.card + 1) ≤
              Nat.log 2 (inst.coverSize + nS + nT + 3) :=
            Nat.log_mono_right (by omega)
          rw [hsTreeBound_eq]
          have h2 := hsync2.2.2
          omega
        dsimp only [removeRightCharge]
        nlinarith
    · have hres_eq : res = (h1, (AVLTree.eraseVisits key1 h.h1B + 1) +
          (AVLTree.minimumVisits h.h1R + 1 + AVLTree.minimumVisits h1B' + 1) + sg1.2.2 + 1) := by
        simp [res, HSHeaps.removeRight, hR, key1, h1B', sg1, h1]
      rw [hres_eq]
      refine ⟨?_, ?_⟩
      · refine
          { hR_valid := hinv.hR_valid
            hR_spec := hinv.hR_spec
            hB_valid := hinv.hB_valid
            hB_spec := fun k => by rw [hinv.hB_spec k]; congr 1; ext b; simp
            h1R_valid := hinv.h1R_valid
            h1R_spec := hinv.h1R_spec
            h1B_valid := hh1B'_v
            h1B_spec := hh1B'_spec
            h23_valid := hinv.h23_valid
            h23_spec := by
              dsimp only [h1]
              rw [hinv.h23_spec]
              ext x
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_erase, ne_eq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true]
              constructor
              · rintro (⟨a, ⟨haR, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hbB⟩, rfl⟩)
                · exact Or.inl ⟨a, ⟨haR, fun heq => hR (heq ▸ haR), haB⟩, rfl⟩
                · exact Or.inr ⟨b, ⟨hbR, hbB⟩, rfl⟩
              · rintro (⟨a, ⟨haR, _, haB⟩, rfl⟩ | ⟨b, ⟨hbR, hbB⟩, rfl⟩)
                · exact Or.inl ⟨a, ⟨haR, haB⟩, rfl⟩
                · exact Or.inr ⟨b, ⟨hbR, hbB⟩, rfl⟩
            hGlobal_valid := hsync1.1
            hGlobal_spec := hsync1.2.1
            cached_0 := by
              simp only [h1, sg1, syncGlobalTag_cachedTag, Function.update_self]
            cached_1 := by
              simp only [h1, sg1, syncGlobalTag_cachedTag]
              rw [Function.update_of_ne (by omega)]
              exact hinv.cached_1
            cached_clique := h1_ck
            cached_gt := h1_cgt }
      · dsimp only [removeRightCharge]
        nlinarith

/-- `UPDATE_CLOSEST_PAIR(u, v)` preserves `HSHeapsInv` and visits at most
`removeRightCharge inst v + addLeftCharge inst u` nodes (`main.tex:816`). -/
theorem HSHeapsInv.updateClosestPair_spec {inst : BicliqueInstance nS nT}
    {R' : Finset (LeftV nS nT)} {B' : Finset (RightV nS nT)}
    {σR σR' : LeftV nS nT → ℤ} {σB : RightV nS nT → ℤ} {h : HSHeaps inst}
    (hinv : HSHeapsInv inst R' B' σR σB h)
    (u : LeftV nS nT) (v : RightV nS nT)
    (hagree : ∀ x ∈ R', σR' x = σR x) :
    let res := h.updateClosestPair inst R' B' σR σR' σB u v
    HSHeapsInv inst (insert u R') (B'.erase v) σR' σB res.1 ∧
      res.2 ≤ removeRightCharge inst v + addLeftCharge inst u := by
  intro res
  have h1 := hinv.removeRight_spec v
  have h2 := h1.1.addLeft_spec (u := u) hagree
  exact ⟨h2.1, Nat.add_le_add h1.2 h2.2⟩

/-- Exact specification of `HSHeaps.queryMin`: whenever `E ∩ (R' × B')` is nonempty, `queryMin`
returns `some (u*, v*, val)` achieving the exact global minimum of `c(u, v) - σ_R(u) - σ_B(v)`
over all edges `(u, v) ∈ E ∩ (R' × B')`, in at most `3 * hsTreeBound inst` tree-node visits. -/
theorem HSHeapsInv.queryMin_spec {inst : BicliqueInstance nS nT}
    {R' : Finset (LeftV nS nT)} {B' : Finset (RightV nS nT)}
    {σR : LeftV nS nT → ℤ} {σB : RightV nS nT → ℤ} {h : HSHeaps inst}
    (hinv : HSHeapsInv inst R' B' σR σB h)
    (hne : ∃ u ∈ R', ∃ v ∈ B', inst.graph (u, v) = true) :
    ∃ uStar vStar val,
      (h.queryMin inst).1 = some (uStar, vStar, val) ∧
      uStar ∈ R' ∧ vStar ∈ B' ∧ inst.graph (uStar, vStar) = true ∧
      val = inst.cost (uStar, vStar) - σR uStar - σB vStar ∧
      (∀ u ∈ R', ∀ v ∈ B', inst.graph (u, v) = true →
        val ≤ inst.cost (u, v) - σR u - σB v) ∧
      (h.queryMin inst).2 ≤ 3 * hsTreeBound inst := by
  have hcards := hinv.card_bounds
  have hedge_in_global : ∀ u ∈ R', ∀ v ∈ B', inst.graph (u, v) = true →
      ∃ x ∈ h.hGlobal.elements, (ofLex x).1 ≤ inst.cost (u, v) - σR u - σB v := by
    intro u hu v hv hG
    cases u with
    | inl u₀ =>
      cases v with
      | inl v₀ =>
        obtain ⟨b, hb_mem, huP, hvQ, hcost⟩ := inst.exists_biclique_eq_natCost hG
        obtain ⟨k, hk_eq⟩ := List.mem_iff_get.mp hb_mem
        have huPk : u₀ ∈ (inst.cliques.get k).P := hk_eq.symm ▸ huP
        have hvQk : v₀ ∈ (inst.cliques.get k).Q := hk_eq.symm ▸ hvQ
        have hmemR : hsKeyR0 σR u₀ ∈ (h.hR k).elements := by
          rw [hinv.hR_spec k]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨huPk, hu⟩)
        have hmemB : hsKeyB0 σB v₀ ∈ (h.hB k).elements := by
          rw [hinv.hB_spec k]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hvQk, hv⟩)
        have hspecR := AVLTree.minimum_spec (hinv.hR_valid k).ordered
        have hspecB := AVLTree.minimum_spec (hinv.hB_valid k).ordered
        cases hmr : AVLTree.minimum (h.hR k) with
        | none =>
          rw [hmr] at hspecR; dsimp only [OrderedSet.LeastResult] at hspecR
          rw [hspecR] at hmemR; exact absurd hmemR (Finset.notMem_empty _)
        | some rKey =>
          cases hmb : AVLTree.minimum (h.hB k) with
          | none =>
            rw [hmb] at hspecB; dsimp only [OrderedSet.LeastResult] at hspecB
            rw [hspecB] at hmemB; exact absurd hmemB (Finset.notMem_empty _)
          | some bKey =>
            rw [hmr] at hspecR; rw [hmb] at hspecB
            have hr_le : (ofLex rKey).1 ≤ -σR (Sum.inl u₀) := by
              have hle := hspecR.2 _ hmemR
              rw [Prod.Lex.le_iff] at hle
              simp only [hsKeyR0_fst] at hle
              rcases hle with h1 | ⟨h1, _⟩ <;> omega
            have hb_le : (ofLex bKey).1 ≤ -σB (Sum.inl v₀) := by
              have hle := hspecB.2 _ hmemB
              rw [Prod.Lex.le_iff] at hle
              simp only [hsKeyB0_fst] at hle
              rcases hle with h1 | ⟨h1, _⟩ <;> omega
            let val := ((inst.cliques.get k).weight : ℤ) + (ofLex rKey).1 + (ofLex bKey).1
            have hct : h.cachedTag (k.val + 2) = some val := by
              rw [hinv.cached_clique k, pairCompVal_eq]
              simp [hmr, hmb, val]
            refine ⟨toLex (val, k.val + 2), (hinv.hGlobal_spec _).mpr (by simpa using hct), ?_⟩
            have hc : inst.cost (Sum.inl u₀, Sum.inl v₀) = ((inst.cliques.get k).weight : ℤ) := by
              rw [BicliqueInstance.cost_eq_natCost, hcost, hk_eq]
            simp only [ofLex_toLex, val]; omega
      | inr u₁ =>
        have hu1 : u₀ = u₁ := (inst.graph_inl_inr u₀ u₁).mp hG
        subst hu1
        have hmem23 : hsKeyE2 inst σR σB u₀ ∈ h.h23.elements := by
          rw [hinv.h23_spec]
          exact Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩))
        have hspec23 := AVLTree.minimum_spec hinv.h23_valid.ordered
        cases hm23 : AVLTree.minimum h.h23 with
        | none =>
          rw [hm23] at hspec23; dsimp only [OrderedSet.LeastResult] at hspec23
          rw [hspec23] at hmem23; exact absurd hmem23 (Finset.notMem_empty _)
        | some eKey =>
          rw [hm23] at hspec23
          have he_le : (ofLex eKey).1 ≤ (inst.wE2 u₀ : ℤ) - σR (Sum.inl u₀) - σB (Sum.inr u₀) := by
            have hle := hspec23.2 _ hmem23
            rw [Prod.Lex.le_iff] at hle
            simp only [hsKeyE2_fst] at hle
            rcases hle with h1 | ⟨h1, _⟩ <;> omega
          have hct : h.cachedTag 1 = some (ofLex eKey).1 := by
            rw [hinv.cached_1, e23CompVal_eq]; simp [hm23]
          refine ⟨toLex ((ofLex eKey).1, 1), (hinv.hGlobal_spec _).mpr (by simpa using hct), ?_⟩
          rw [BicliqueInstance.cost_inl_inr]; simpa using he_le
    | inr v₀ =>
      cases v with
      | inl v₁ =>
        have hv1 : v₀ = v₁ := (inst.graph_inr_inl v₀ v₁).mp hG
        subst hv1
        have hmem23 : hsKeyE3 inst σR σB v₀ ∈ h.h23.elements := by
          rw [hinv.h23_spec]
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩))
        have hspec23 := AVLTree.minimum_spec hinv.h23_valid.ordered
        cases hm23 : AVLTree.minimum h.h23 with
        | none =>
          rw [hm23] at hspec23; dsimp only [OrderedSet.LeastResult] at hspec23
          rw [hspec23] at hmem23; exact absurd hmem23 (Finset.notMem_empty _)
        | some eKey =>
          rw [hm23] at hspec23
          have he_le : (ofLex eKey).1 ≤ (inst.wE3 v₀ : ℤ) - σR (Sum.inr v₀) - σB (Sum.inl v₀) := by
            have hle := hspec23.2 _ hmem23
            rw [Prod.Lex.le_iff] at hle
            simp only [hsKeyE3_fst] at hle
            rcases hle with h1 | ⟨h1, _⟩ <;> omega
          have hct : h.cachedTag 1 = some (ofLex eKey).1 := by
            rw [hinv.cached_1, e23CompVal_eq]; simp [hm23]
          refine ⟨toLex ((ofLex eKey).1, 1), (hinv.hGlobal_spec _).mpr (by simpa using hct), ?_⟩
          rw [BicliqueInstance.cost_inr_inl]; simpa using he_le
      | inr u₀ =>
        have hmemR : hsKeyR1 σR v₀ ∈ h.h1R.elements := by
          rw [hinv.h1R_spec]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
        have hmemB : hsKeyB1 σB u₀ ∈ h.h1B.elements := by
          rw [hinv.h1B_spec]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        have hspecR := AVLTree.minimum_spec hinv.h1R_valid.ordered
        have hspecB := AVLTree.minimum_spec hinv.h1B_valid.ordered
        cases hmr : AVLTree.minimum h.h1R with
        | none =>
          rw [hmr] at hspecR; dsimp only [OrderedSet.LeastResult] at hspecR
          rw [hspecR] at hmemR; exact absurd hmemR (Finset.notMem_empty _)
        | some rKey =>
          cases hmb : AVLTree.minimum h.h1B with
          | none =>
            rw [hmb] at hspecB; dsimp only [OrderedSet.LeastResult] at hspecB
            rw [hspecB] at hmemB; exact absurd hmemB (Finset.notMem_empty _)
          | some bKey =>
            rw [hmr] at hspecR; rw [hmb] at hspecB
            have hr_le : (ofLex rKey).1 ≤ -σR (Sum.inr v₀) := by
              have hle := hspecR.2 _ hmemR
              rw [Prod.Lex.le_iff] at hle; simp only [hsKeyR1_fst] at hle
              rcases hle with h1 | ⟨h1, _⟩ <;> omega
            have hb_le : (ofLex bKey).1 ≤ -σB (Sum.inr u₀) := by
              have hle := hspecB.2 _ hmemB
              rw [Prod.Lex.le_iff] at hle; simp only [hsKeyB1_fst] at hle
              rcases hle with h1 | ⟨h1, _⟩ <;> omega
            let val := (inst.wE1 : ℤ) + (ofLex rKey).1 + (ofLex bKey).1
            have hct : h.cachedTag 0 = some val := by
              rw [hinv.cached_0, pairCompVal_eq]; simp [hmr, hmb, val]
            refine ⟨toLex (val, 0), (hinv.hGlobal_spec _).mpr (by simpa using hct), ?_⟩
            rw [BicliqueInstance.cost_inr_inr]; simp only [ofLex_toLex, val]; omega
  have hspecG := AVLTree.minimum_spec hinv.hGlobal_valid.ordered
  cases hmG : AVLTree.minimum h.hGlobal with
  | none =>
    obtain ⟨u₀, hu₀, v₀, hv₀, hG₀⟩ := hne
    obtain ⟨x, hx, _⟩ := hedge_in_global u₀ hu₀ v₀ hv₀ hG₀
    rw [hmG] at hspecG; dsimp only [OrderedSet.LeastResult] at hspecG
    rw [hspecG] at hx; exact absurd hx (Finset.notMem_empty _)
  | some gKey =>
    rw [hmG] at hspecG
    have hgMin : ∀ u ∈ R', ∀ v ∈ B', inst.graph (u, v) = true →
        (ofLex gKey).1 ≤ inst.cost (u, v) - σR u - σB v := fun u hu v hv hG => by
      obtain ⟨x, hx, hle_x⟩ := hedge_in_global u hu v hv hG
      have hle_g := hspecG.2 x hx
      rw [Prod.Lex.le_iff] at hle_g
      rcases hle_g with h1 | ⟨h1, _⟩ <;> omega
    have hctG : h.cachedTag (ofLex gKey).2 = some (ofLex gKey).1 :=
      (hinv.hGlobal_spec gKey).mp hspecG.1
    have hvG : AVLTree.minimumVisits h.hGlobal + 1 ≤ hsTreeBound inst :=
      (Nat.add_le_add_right
        (AVLTree.minimumVisits_le_cachedHeight hinv.hGlobal_valid.heightConsistent) 1).trans
        (height_le_hsTreeBound hinv.hGlobal_valid (by have := hcards.2.2.2.2.2; omega))
    by_cases h0 : (ofLex gKey).2 = 0
    · rw [h0, hinv.cached_0, pairCompVal_eq] at hctG
      cases hmr : AVLTree.minimum h.h1R with
      | none => simp [hmr] at hctG
      | some rKey =>
        cases hmb : AVLTree.minimum h.h1B with
        | none => simp [hmr, hmb] at hctG
        | some bKey =>
          simp only [hmr, hmb, Option.some.injEq] at hctG
          have hr_spec := AVLTree.minimum_spec hinv.h1R_valid.ordered
          have hb_spec := AVLTree.minimum_spec hinv.h1B_valid.ordered
          rw [hmr] at hr_spec; rw [hmb] at hb_spec
          have hr_mem := hr_spec.1; rw [hinv.h1R_spec, Finset.mem_image] at hr_mem
          obtain ⟨v₀, hv₀_f, hv₀_eq⟩ := hr_mem
          have hb_mem := hb_spec.1; rw [hinv.h1B_spec, Finset.mem_image] at hb_mem
          obtain ⟨u₀, hu₀_f, hu₀_eq⟩ := hb_mem
          have hr_snd : (ofLex rKey).2 = v₀.val + 1 := by
            have := congrArg (fun z => (ofLex z).2) hv₀_eq; simpa using this.symm
          have hb_snd : (ofLex bKey).2 = u₀.val + 1 := by
            have := congrArg (fun z => (ofLex z).2) hu₀_eq; simpa using this.symm
          have hr_fst : (ofLex rKey).1 = -σR (Sum.inr v₀) := by
            have := congrArg (fun z => (ofLex z).1) hv₀_eq; simpa using this.symm
          have hb_fst : (ofLex bKey).1 = -σB (Sum.inr u₀) := by
            have := congrArg (fun z => (ofLex z).1) hu₀_eq; simpa using this.symm
          have hr_lt : (ofLex rKey).2 - 1 < nT := by omega
          have hb_lt : (ofLex bKey).2 - 1 < nS := by omega
          have hv₀_mk : (⟨(ofLex rKey).2 - 1, hr_lt⟩ : Fin nT) = v₀ :=
            Fin.ext (by dsimp only; omega)
          have hu₀_mk : (⟨(ofLex bKey).2 - 1, hb_lt⟩ : Fin nS) = u₀ :=
            Fin.ext (by dsimp only; omega)
          have hv1R : AVLTree.minimumVisits h.h1R + 1 ≤ hsTreeBound inst :=
            (Nat.add_le_add_right
              (AVLTree.minimumVisits_le_cachedHeight hinv.h1R_valid.heightConsistent) 1).trans
              (height_le_hsTreeBound hinv.h1R_valid (by have := hcards.2.2.1; omega))
          have hv1B : AVLTree.minimumVisits h.h1B + 1 ≤ hsTreeBound inst :=
            (Nat.add_le_add_right
              (AVLTree.minimumVisits_le_cachedHeight hinv.h1B_valid.heightConsistent) 1).trans
              (height_le_hsTreeBound hinv.h1B_valid (by have := hcards.2.2.2.1; omega))
          refine ⟨Sum.inr v₀, Sum.inr u₀, (ofLex gKey).1, ?_,
            (Finset.mem_filter.mp hv₀_f).2, (Finset.mem_filter.mp hu₀_f).2,
            inst.graph_inr_inr v₀ u₀, ?_, hgMin, ?_⟩
          · simp [HSHeaps.queryMin, hmG, h0, hmr, hmb, hr_lt, hb_lt, hv₀_mk, hu₀_mk]
          · rw [BicliqueInstance.cost_inr_inr]; omega
          · simp only [HSHeaps.queryMin, hmG, h0, ↓reduceIte, hmr, hmb, hr_lt, hb_lt, ↓reduceDIte]
            omega
    · by_cases h1 : (ofLex gKey).2 = 1
      · rw [h1, hinv.cached_1, e23CompVal_eq] at hctG
        cases hm23 : AVLTree.minimum h.h23 with
        | none => simp [hm23] at hctG
        | some eKey =>
          simp only [hm23, Option.map_some, Option.some.injEq] at hctG
          have he_spec := AVLTree.minimum_spec hinv.h23_valid.ordered
          rw [hm23] at he_spec
          have he_mem := he_spec.1
          rw [hinv.h23_spec, Finset.mem_union] at he_mem
          have hv23 : AVLTree.minimumVisits h.h23 + 1 ≤ hsTreeBound inst :=
            (Nat.add_le_add_right
              (AVLTree.minimumVisits_le_cachedHeight hinv.h23_valid.heightConsistent) 1).trans
              (height_le_hsTreeBound hinv.h23_valid (by have := hcards.2.2.2.2.1; omega))
          rcases he_mem with hE2 | hE3
          · obtain ⟨u₀, hu₀_f, hu₀_eq⟩ := Finset.mem_image.mp hE2
            have h2 := congrArg (fun z => (ofLex z).2) hu₀_eq
            have h1' := congrArg (fun z => (ofLex z).1) hu₀_eq
            simp only [hsKeyE2_snd] at h2
            simp only [hsKeyE2_fst] at h1'
            have hmod : (ofLex eKey).2 % 2 = 0 := by omega
            have hdiv_lt : (ofLex eKey).2 / 2 < nS := by omega
            have hu₀_mk : (⟨(ofLex eKey).2 / 2, hdiv_lt⟩ : Fin nS) = u₀ :=
              Fin.ext (by dsimp only; omega)
            have hf := (Finset.mem_filter.mp hu₀_f).2
            refine ⟨Sum.inl u₀, Sum.inr u₀, (ofLex gKey).1, ?_, hf.1, hf.2, by simp, ?_, hgMin, ?_⟩
            · simp [HSHeaps.queryMin, hmG, h1, hm23, hmod, hdiv_lt, hu₀_mk]
            · rw [BicliqueInstance.cost_inl_inr]; omega
            · simp only [HSHeaps.queryMin, hmG, h1, Nat.one_ne_zero, ↓reduceIte, hm23, hmod,
                hdiv_lt, ↓reduceDIte]
              omega
          · obtain ⟨v₀, hv₀_f, hv₀_eq⟩ := Finset.mem_image.mp hE3
            have h2 := congrArg (fun z => (ofLex z).2) hv₀_eq
            have h1' := congrArg (fun z => (ofLex z).1) hv₀_eq
            simp only [hsKeyE3_snd] at h2
            simp only [hsKeyE3_fst] at h1'
            have hmod : (ofLex eKey).2 % 2 ≠ 0 := by omega
            have hdiv_lt : (ofLex eKey).2 / 2 < nT := by omega
            have hv₀_mk : (⟨(ofLex eKey).2 / 2, hdiv_lt⟩ : Fin nT) = v₀ :=
              Fin.ext (by dsimp only; omega)
            have hf := (Finset.mem_filter.mp hv₀_f).2
            refine ⟨Sum.inr v₀, Sum.inl v₀, (ofLex gKey).1, ?_, hf.1, hf.2, by simp, ?_, hgMin, ?_⟩
            · simp [HSHeaps.queryMin, hmG, h1, hm23, hmod, hdiv_lt, hv₀_mk]
            · rw [BicliqueInstance.cost_inr_inl]; omega
            · simp only [HSHeaps.queryMin, hmG, h1, Nat.one_ne_zero, ↓reduceIte, hm23, hmod,
                hdiv_lt, ↓reduceDIte]
              omega
      · have hlt : (ofLex gKey).2 < inst.cliques.length + 2 := by
          by_contra hge
          push Not at hge
          rw [hinv.cached_gt _ hge] at hctG
          cases hctG
        have hk_lt : (ofLex gKey).2 - 2 < inst.cliques.length := by omega
        let k : Fin inst.cliques.length := ⟨(ofLex gKey).2 - 2, hk_lt⟩
        have hk_eq : k.val + 2 = (ofLex gKey).2 := by dsimp only [k]; omega
        rw [← hk_eq, hinv.cached_clique k, pairCompVal_eq] at hctG
        cases hmr : AVLTree.minimum (h.hR k) with
        | none => simp [hmr] at hctG
        | some rKey =>
          cases hmb : AVLTree.minimum (h.hB k) with
          | none => simp [hmr, hmb] at hctG
          | some bKey =>
            simp only [hmr, hmb, Option.some.injEq] at hctG
            have hr_spec := AVLTree.minimum_spec (hinv.hR_valid k).ordered
            have hb_spec := AVLTree.minimum_spec (hinv.hB_valid k).ordered
            rw [hmr] at hr_spec; rw [hmb] at hb_spec
            have hr_mem := hr_spec.1; rw [hinv.hR_spec k, Finset.mem_image] at hr_mem
            obtain ⟨u₀, hu₀_f, hu₀_eq⟩ := hr_mem
            have hb_mem := hb_spec.1; rw [hinv.hB_spec k, Finset.mem_image] at hb_mem
            obtain ⟨v₀, hv₀_f, hv₀_eq⟩ := hb_mem
            have hr_snd : (ofLex rKey).2 = u₀.val + 1 := by
              have := congrArg (fun z => (ofLex z).2) hu₀_eq; simpa using this.symm
            have hb_snd : (ofLex bKey).2 = v₀.val + 1 := by
              have := congrArg (fun z => (ofLex z).2) hv₀_eq; simpa using this.symm
            have hr_fst : (ofLex rKey).1 = -σR (Sum.inl u₀) := by
              have := congrArg (fun z => (ofLex z).1) hu₀_eq; simpa using this.symm
            have hb_fst : (ofLex bKey).1 = -σB (Sum.inl v₀) := by
              have := congrArg (fun z => (ofLex z).1) hv₀_eq; simpa using this.symm
            have hr_lt : (ofLex rKey).2 - 1 < nS := by omega
            have hb_lt : (ofLex bKey).2 - 1 < nT := by omega
            have hu₀_mk : (⟨(ofLex rKey).2 - 1, hr_lt⟩ : Fin nS) = u₀ :=
              Fin.ext (by dsimp only; omega)
            have hv₀_mk : (⟨(ofLex bKey).2 - 1, hb_lt⟩ : Fin nT) = v₀ :=
              Fin.ext (by dsimp only; omega)
            have huP : u₀ ∈ (inst.cliques.get k).P := (Finset.mem_filter.mp hu₀_f).1
            have huR : Sum.inl u₀ ∈ R' := (Finset.mem_filter.mp hu₀_f).2
            have hvQ : v₀ ∈ (inst.cliques.get k).Q := (Finset.mem_filter.mp hv₀_f).1
            have hvB : Sum.inl v₀ ∈ B' := (Finset.mem_filter.mp hv₀_f).2
            have hGuv : inst.graph (Sum.inl u₀, Sum.inl v₀) = true :=
              (inst.graph_inl_inl u₀ v₀).mpr ⟨inst.cliques.get k, List.get_mem _ _, huP, hvQ⟩
            have hcost_le : inst.cost (Sum.inl u₀, Sum.inl v₀) ≤
                ((inst.cliques.get k).weight : ℤ) := by
              rw [BicliqueInstance.cost_eq_natCost]
              exact_mod_cast inst.natCost_inl_inl_le (List.get_mem _ _) huP hvQ
            have hmin_uv := hgMin (Sum.inl u₀) huR (Sum.inl v₀) hvB hGuv
            have hvR : AVLTree.minimumVisits (h.hR k) + 1 ≤ hsTreeBound inst :=
              (Nat.add_le_add_right
                (AVLTree.minimumVisits_le_cachedHeight (hinv.hR_valid k).heightConsistent) 1).trans
                (height_le_hsTreeBound (hinv.hR_valid k) (by have := hcards.1 k; omega))
            have hvB' : AVLTree.minimumVisits (h.hB k) + 1 ≤ hsTreeBound inst :=
              (Nat.add_le_add_right
                (AVLTree.minimumVisits_le_cachedHeight (hinv.hB_valid k).heightConsistent) 1).trans
                (height_le_hsTreeBound (hinv.hB_valid k) (by have := hcards.2.1 k; omega))
            refine ⟨Sum.inl u₀, Sum.inl v₀, (ofLex gKey).1, ?_, huR, hvB, hGuv, ?_, hgMin, ?_⟩
            · simp [HSHeaps.queryMin, hmG, h0, h1, hk_lt, k, hmr, hmb, hr_lt, hb_lt, hu₀_mk, hv₀_mk]
            · omega
            · simp only [HSHeaps.queryMin, hmG, h0, h1, ↓reduceIte, hk_lt, ↓reduceDIte]
              dsimp only [k] at hmr hmb hvR hvB' ⊢
              simp only [hmr, hmb, hr_lt, hb_lt, ↓reduceDIte]
              omega

end DynamicUpdatesAndQuery

end Papers.arxiv_2109_07524
