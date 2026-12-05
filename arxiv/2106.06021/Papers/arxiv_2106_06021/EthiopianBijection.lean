/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Zachary Hamaker,
   "Involutions under Bruhat order and labeled Motzkin paths", arXiv:2106.06021v1,
   https://arxiv.org/abs/2106.06021v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06021.EthiopianCount

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import all Papers.arxiv_2106_06021.EthiopianCount

/-!
# Fair Permutations Bijection, Enumeration, and Section 4.2 Errata Witnesses

Formalizes the explicit bijection `fairPermEquivPairLabeledDyck` between fair permutations of
length `2 * n` and pairs of labeled Dyck paths of length `2 * n`, `card_fairPerm_eq`
(Corollary `c:ethiopian_count`), the worked example `tau_example` (`τ = 9 4 3 2 8 10 7 5 1 6`),
and the counterexample witnesses for the Section 4.2 source discrepancies (`literal_823_not_dyck`,
`literal_828_oob`, `literal_835_refutes_prop_ethiopian`, `literal_917_false_claim`).
-/

public section

namespace Papers.arxiv_2106_06021

open Combinatorics

/-! ### Explicit bijection onto pairs of labeled Dyck paths and Corollary `c:ethiopian_count` -/

private lemma stepHeight_downStepPos_le {n : ℕ} (δ : DyckPath (2 * n) 0 0) (r : Fin n) :
    stepHeight δ.1 (downStepPos δ r) ≤ n - r.val := by
  have hs := stepHeight_downStepPos δ r
  have hmono : ∀ k (hk : r.val + k < n),
      (downStepPos δ r).val + k ≤ (downStepPos δ ⟨r.val + k, hk⟩).val := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := (downStepPos δ).lt_iff_lt.mpr
        (Fin.mk_lt_mk.mpr (by omega : r.val + k < r.val + (k + 1)) :
          (⟨r.val + k, by omega⟩ : Fin n) < ⟨r.val + (k + 1), hk⟩)
      omega
  have hlast := hmono (n - 1 - r.val) (by omega)
  have hlt := (downStepPos δ ⟨r.val + (n - 1 - r.val), by omega⟩).isLt
  omega

private def dyckMatchState {n : ℕ} (p : LabeledDyckPath n) : ℕ → Finset (Fin n) × List (Fin n)
  | 0 => (Finset.univ, [])
  | k + 1 =>
    let st := dyckMatchState p k
    if hk : k < n then
      let ℓ := (p.label (downStepPos p.path ⟨k, hk⟩) (step_downStepPos p.path ⟨k, hk⟩)).val
      if hℓ : ℓ < st.1.card then
        let x := st.1.orderEmbOfFin rfl ⟨ℓ, hℓ⟩
        (st.1.erase x, st.2 ++ [x])
      else st
    else st

private lemma dyckMatchState_inv {n : ℕ} (p : LabeledDyckPath n) : ∀ k ≤ n,
    (dyckMatchState p k).2.length = k ∧ (dyckMatchState p k).2.Nodup ∧
    (∀ s : Fin n, s ∈ (dyckMatchState p k).1 ↔ s ∉ (dyckMatchState p k).2) ∧
    (dyckMatchState p k).1.card = n - k ∧
    ∀ (j : Fin n) (_hj : j.val < k), ∃ hjlen : j.val < (dyckMatchState p k).2.length,
      let x := (dyckMatchState p k).2[j.val]'hjlen
      x ∈ (dyckMatchState p j.val).1 ∧
      ((dyckMatchState p j.val).1.filter (· < x)).card =
        (p.label (downStepPos p.path j) (step_downStepPos p.path j)).val := by
  intro k; induction k with
  | zero =>
    intro _; refine ⟨rfl, List.nodup_nil, fun s ↦ by simp [dyckMatchState],
      by simp [dyckMatchState], fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk1
    have hkn : k < n := hk1
    obtain ⟨hlen, hnd, hmem, hcard, hprev⟩ := ih (Nat.le_of_lt hk1)
    let st := dyckMatchState p k
    let jf : Fin n := ⟨k, hkn⟩
    let ℓ := (p.label (downStepPos p.path jf) (step_downStepPos p.path jf)).val
    have hℓ : ℓ < st.1.card := by
      rw [hcard]; exact lt_of_lt_of_le (p.label _ _).isLt (stepHeight_downStepPos_le p.path jf)
    have hstep : dyckMatchState p (k + 1) =
        (st.1.erase (st.1.orderEmbOfFin rfl ⟨ℓ, hℓ⟩),
          st.2 ++ [st.1.orderEmbOfFin rfl ⟨ℓ, hℓ⟩]) := by
      dsimp only [dyckMatchState]
      split_ifs; rfl
    let x := st.1.orderEmbOfFin rfl ⟨ℓ, hℓ⟩
    have hx_mem : x ∈ st.1 := Finset.orderEmbOfFin_mem st.1 rfl ⟨ℓ, hℓ⟩
    have hx_not : x ∉ st.2 := fun h ↦ (hmem x).mp hx_mem h
    have hrk : (st.1.filter (· < x)).card = ℓ := by
      have hsub : st.1.filter (· < x) =
          (Finset.univ.filter (· < (⟨ℓ, hℓ⟩ : Fin st.1.card))).image (st.1.orderEmbOfFin rfl) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hs, hslt⟩
          have hs' : s ∈ (st.1 : Set (Fin n)) := hs
          rw [← Finset.range_orderEmbOfFin st.1 rfl] at hs'
          obtain ⟨j, rfl⟩ := hs'
          exact ⟨j, (st.1.orderEmbOfFin rfl).lt_iff_lt.mp hslt, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨Finset.orderEmbOfFin_mem st.1 rfl j, (st.1.orderEmbOfFin rfl).lt_iff_lt.mpr hj⟩
      rw [hsub, Finset.card_image_of_injective _ (st.1.orderEmbOfFin rfl).injective,
        card_lt_fin ⟨ℓ, hℓ⟩]
    rw [hstep]
    have hlen' : (st.2 ++ [x]).length = k + 1 := by
      change ((dyckMatchState p k).2 ++ [x]).length = k + 1; simp [hlen]
    have hnd' : (st.2 ++ [x]).Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton x,
      fun a ha b hb heq ↦ hx_not (by rw [List.mem_singleton] at hb; rw [hb] at heq; exact heq ▸ ha)⟩
    have hmem' : ∀ s : Fin n, s ∈ st.1.erase x ↔ s ∉ st.2 ++ [x] := fun s ↦ by
      have hm := hmem s
      simp only [Finset.mem_erase, List.mem_append, List.mem_singleton, not_or]
      change s ≠ x ∧ s ∈ (dyckMatchState p k).1 ↔ s ∉ (dyckMatchState p k).2 ∧ ¬s = x; tauto
    refine ⟨hlen', hnd', hmem', by rw [Finset.card_erase_of_mem hx_mem, hcard]; omega,
      fun j hj ↦ ?_⟩
    have hjlen : j.val < (st.2 ++ [x]).length := by rw [hlen']; omega
    refine ⟨hjlen, ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
    · obtain ⟨hjlen0, hx0, hcard0⟩ := hprev j hjk
      have heq : (st.2 ++ [x])[j.val]'hjlen = st.2[j.val]'hjlen0 :=
        List.getElem_append_left hjlen0
      rw [heq]; exact ⟨hx0, hcard0⟩
    · rcases j with ⟨j_val, hj_lt⟩
      have hlen_st : st.2.length = j_val := hlen
      have heq : (st.2 ++ [x])[j_val]'hjlen = x := by
        rw [List.getElem_append_right (by omega)]
        simp [show j_val - st.2.length = 0 by omega]
      rw [heq]; exact ⟨hx_mem, hrk⟩

/-- Matching permutation `dyckMatch p : Equiv.Perm (Fin n)` pairing down step `k` with the
`λ_k`-th leftmost unmatched up step (`arXiv1.tex:940-942`). -/
noncomputable def dyckMatch {n : ℕ} (p : LabeledDyckPath n) : Equiv.Perm (Fin n) :=
  let hinv := dyckMatchState_inv p n le_rfl
  let f : Fin n → Fin n := fun k ↦ (dyckMatchState p n).2[k.val]'(by rw [hinv.1]; exact k.isLt)
  have hinj : Function.Injective f := fun j₁ j₂ heq ↦ Fin.ext
    ((List.Nodup.getElem_inj_iff hinv.2.1).mp heq)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)

private lemma dyckMatch_eq_getElem {n : ℕ} (p : LabeledDyckPath n) (k : Fin n) :
    dyckMatch p k = (dyckMatchState p n).2[k.val]'(by
      rw [(dyckMatchState_inv p n le_rfl).1]; exact k.isLt) := rfl

private lemma list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂) {j : ℕ}
    (h₁ : j < l₁.length) (h₂ : j < l₂.length) : l₁[j]'h₁ = l₂[j]'h₂ := by
  subst hl; rfl

private lemma dyckMatchState_getElem_le {n : ℕ} (p : LabeledDyckPath n) :
    ∀ {m k : ℕ}, m ≤ k → k ≤ n → ∀ (j : ℕ)
      (hjm : j < (dyckMatchState p m).2.length) (hjk : j < (dyckMatchState p k).2.length),
      (dyckMatchState p m).2[j]'hjm = (dyckMatchState p k).2[j]'hjk := by
  intro m k hmk hk j hjm hjk
  induction k with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmk; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · rfl
    · have hinv := dyckMatchState_inv p k (Nat.le_of_lt hk)
      have hℓ : (p.label (downStepPos p.path ⟨k, hk⟩) (step_downStepPos p.path ⟨k, hk⟩)).val <
          (dyckMatchState p k).1.card := by
        rw [hinv.2.2.2.1]; exact lt_of_lt_of_le (p.label _ _).isLt
          (stepHeight_downStepPos_le p.path ⟨k, hk⟩)
      let x := (dyckMatchState p k).1.orderEmbOfFin rfl ⟨_, hℓ⟩
      have hstep : (dyckMatchState p (k + 1)).2 = (dyckMatchState p k).2 ++ [x] := by
        have hkn : k < n := hk
        dsimp only [dyckMatchState]
        split_ifs; rfl
      have hjlen : j < (dyckMatchState p k).2.length := by
        rw [hinv.1]; have hjm' := (dyckMatchState_inv p m (by omega)).1; omega
      have hleft : (dyckMatchState p (k + 1)).2[j]'hjk = (dyckMatchState p k).2[j]'hjlen :=
        (list_getElem_of_eq hstep hjk (by rw [List.length_append]; omega)).trans
          (List.getElem_append_left hjlen)
      rw [hleft]; exact ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_lt hk) hjlen

private lemma dyckMatch_label_eq {n : ℕ} (p : LabeledDyckPath n) (k : Fin n) :
    (p.label (downStepPos p.path k) (step_downStepPos p.path k)).val =
      (Finset.univ.filter fun j : Fin n ↦ k < j ∧ dyckMatch p j < dyckMatch p k).card := by
  have hinv_n := dyckMatchState_inv p n le_rfl
  have hinv_k := dyckMatchState_inv p k.val (Nat.le_of_lt k.isLt)
  obtain ⟨_, hxmem, hcard⟩ := hinv_n.2.2.2.2 k k.isLt
  have hmem_st : ∀ s : Fin n, s ∈ (dyckMatchState p k.val).1 ↔ k ≤ (dyckMatch p).symm s :=
    fun s ↦ by
    rw [hinv_k.2.2.1 s]; constructor
    · intro hnot; by_contra hlt
      let j := (dyckMatch p).symm s
      have hjk : j.val < k.val := not_le.mp hlt
      have hjn : j.val < (dyckMatchState p n).2.length := by rw [hinv_n.1]; exact j.isLt
      have hjk' : j.val < (dyckMatchState p k.val).2.length := by rw [hinv_k.1]; exact hjk
      have heq := dyckMatchState_getElem_le p (Nat.le_of_lt k.isLt) le_rfl j.val hjk' hjn
      have hs' : (dyckMatchState p n).2[j.val]'hjn = s := by
        rw [← dyckMatch_eq_getElem p j]; exact (dyckMatch p).apply_symm_apply s
      rw [← hs', ← heq] at hnot; exact hnot (List.getElem_mem hjk')
    · intro hle hmem
      obtain ⟨j_val, hjlen, hjs⟩ := List.mem_iff_getElem.mp hmem
      have hjk : j_val < k.val := by rw [← hinv_k.1]; exact hjlen
      let j : Fin n := ⟨j_val, lt_trans hjk k.isLt⟩
      have hjn : j.val < (dyckMatchState p n).2.length := by rw [hinv_n.1]; exact j.isLt
      have heq := dyckMatchState_getElem_le p (Nat.le_of_lt k.isLt) le_rfl j.val hjlen hjn
      have hdyck : dyckMatch p j = s := by rw [dyckMatch_eq_getElem, ← heq]; exact hjs
      have hjeq : j = (dyckMatch p).symm s := (Equiv.eq_symm_apply _).mpr hdyck
      exact not_lt_of_ge hle (hjeq ▸ hjk)
  rw [← hcard]
  refine Finset.card_bij (fun s _ ↦ (dyckMatch p).symm s) ?_
    (fun _ _ _ _ heq ↦ (dyckMatch p).symm.injective heq) ?_
  · intro s hs; obtain ⟨hav, hslt⟩ := Finset.mem_filter.mp hs
    have hle := (hmem_st s).mp hav
    have hslt' : s < dyckMatch p k := by rw [dyckMatch_eq_getElem]; exact hslt
    have hne : (dyckMatch p).symm s ≠ k := fun heq ↦
      lt_irrefl (dyckMatch p k) (by rwa [(Equiv.symm_apply_eq _).mp heq] at hslt')
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hle hne.symm,
      by rwa [(dyckMatch p).apply_symm_apply]⟩
  · intro j hj; obtain ⟨hkj, hjlt⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨dyckMatch p j, Finset.mem_filter.mpr ⟨(hmem_st _).mpr
      (by rw [(dyckMatch p).symm_apply_apply]; exact hkj.le), hjlt⟩,
      (dyckMatch p).symm_apply_apply j⟩

private lemma upStepPos_lt_downStepPos_dyckMatch {n : ℕ} (p : LabeledDyckPath n) (k : Fin n) :
    upStepPos p.path (dyckMatch p k) < downStepPos p.path k := by
  let U := Finset.univ.filter fun r : Fin n ↦ upStepPos p.path r < downStepPos p.path k
  let D := Finset.univ.filter fun q : Fin (2 * n) ↦
    q < downStepPos p.path k ∧ p.path.1.step q = .down
  let Up := Finset.univ.filter fun q : Fin (2 * n) ↦
    q < downStepPos p.path k ∧ p.path.1.step q = .up
  have hU_bij : U.card = Up.card := Finset.card_bij (fun r _ ↦ upStepPos p.path r)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2,
      step_upStepPos p.path r⟩) (fun _ _ _ _ h ↦ (upStepPos p.path).injective h)
    fun q hq ↦ by
      obtain ⟨hqlt, hqup⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨r, rfl⟩ := exists_upStepPos_eq p.path hqup
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqlt⟩, rfl⟩
  have hD_card : D.card = k.val := by
    rw [← card_lt_fin k]
    refine (Finset.card_bij (fun j _ ↦ downStepPos p.path j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (downStepPos p.path).lt_iff_lt.mpr (Finset.mem_filter.mp hj).2, step_downStepPos p.path j⟩)
      (fun _ _ _ _ h ↦ (downStepPos p.path).injective h) fun q hq ↦ by
        obtain ⟨hqlt, hqdn⟩ := (Finset.mem_filter.mp hq).2
        obtain ⟨j, rfl⟩ := exists_downStepPos_eq p.path hqdn
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (downStepPos p.path).lt_iff_lt.mp hqlt⟩, rfl⟩).symm
  have hUD_disj : Disjoint Up D := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have ha := (Finset.mem_filter.mp h1).2.2; have hb := (Finset.mem_filter.mp h2).2.2
    rw [ha] at hb; cases hb
  have hUD_un : Up ∪ D = Finset.univ.filter (· < downStepPos p.path k) := by
    ext q; simp only [Up, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne := (MotzkinPath.isDyck_iff p.path.1).mp p.path.2 q
    cases h : p.path.1.step q <;> simp_all
  have hsum : U.card + k.val = (downStepPos p.path k).val := by
    rw [hU_bij, ← hD_card, ← Finset.card_union_of_disjoint hUD_disj, hUD_un,
      card_lt_fin (downStepPos p.path k)]
  have hsh := (stepHeight_downStepPos p.path k).1
  have hℓ := (p.label (downStepPos p.path k) (step_downStepPos p.path k)).isLt
  let s₀ := dyckMatch p k
  have hinv_n := dyckMatchState_inv p n le_rfl
  have hinv_k := dyckMatchState_inv p k.val (Nat.le_of_lt k.isLt)
  obtain ⟨_, hxmem, hcard⟩ := hinv_n.2.2.2.2 k k.isLt
  have hs₀_card : (Finset.univ.filter (· ≤ s₀)).card = s₀.val + 1 := by
    rw [← Finset.card_range (s₀.val + 1)]
    refine Finset.card_bij (fun v _ ↦ v.val) (fun v hv ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2)) (fun _ _ _ _ h ↦ Fin.ext h) fun a ha ↦ by
      have ha' := Finset.mem_range.mp ha
      exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp ha')⟩, rfl⟩
  have hsplit_le : Finset.univ.filter (· ≤ s₀) ⊆
      (dyckMatchState p k.val).2.toFinset ∪
        insert s₀ ((dyckMatchState p k.val).1.filter (· < s₀)) :=
    fun s hs ↦ by
      by_cases hmem : s ∈ (dyckMatchState p k.val).1
      · refine Finset.mem_union_right _ ?_
        rcases eq_or_lt_of_le (Finset.mem_filter.mp hs).2 with rfl | hlt
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hmem, hlt⟩)
      · exact Finset.mem_union_left _
          (List.mem_toFinset.mpr (not_not.mp ((hinv_k.2.2.1 s).not.mp hmem)))
  have hle1 := (Finset.card_le_card hsplit_le).trans (Finset.card_union_le _ _)
  have hle2 : (dyckMatchState p k.val).2.toFinset.card ≤ k.val :=
    (List.toFinset_card_le _).trans_eq hinv_k.1
  have hle3 : (insert s₀ ((dyckMatchState p k.val).1.filter (· < s₀))).card ≤
      1 + (p.label (downStepPos p.path k) (step_downStepPos p.path k)).val := by
    have hs₀_eq : (dyckMatchState p n).2[k.val]'(by rw [hinv_n.1]; exact k.isLt) = s₀ := rfl
    rw [hs₀_eq] at hcard
    have := Finset.card_insert_le s₀ ((dyckMatchState p k.val).1.filter (· < s₀))
    change _ ≤ 1 + (p.label _ _).val; rw [← hcard]; omega
  have hs₀_lt_U : s₀.val < U.card := by dsimp only [s₀] at *; omega
  by_contra hnot
  have hne : upStepPos p.path s₀ ≠ downStepPos p.path k := fun heq ↦ by
    have h1 := step_upStepPos p.path s₀; rw [heq, step_downStepPos] at h1; cases h1
  have hgt : downStepPos p.path k < upStepPos p.path s₀ := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  have hUsub : U ⊆ Finset.univ.filter (· < s₀) := fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (upStepPos p.path).lt_iff_lt.mp ((Finset.mem_filter.mp hr).2.trans hgt)⟩
  have hUle := (Finset.card_le_card hUsub).trans_eq (card_lt_fin s₀); omega

private noncomputable def upDownEquiv {n : ℕ} (δ : DyckPath (2 * n) 0 0) :
    Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  Equiv.ofBijective (Sum.elim (upStepPos δ) (downStepPos δ))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ by
      rcases x with r1 | k1 <;> rcases y with r2 | k2 <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      · exact congrArg Sum.inl ((upStepPos δ).injective hxy)
      · have h := step_upStepPos δ r1; rw [hxy, step_downStepPos] at h; cases h
      · have h := step_upStepPos δ r2; rw [← hxy, step_downStepPos] at h; cases h
      · exact congrArg Sum.inr ((downStepPos δ).injective hxy),
      by simp only [Fintype.card_sum, Fintype.card_fin, two_mul]⟩)

private noncomputable def downUpEquiv {n : ℕ} (δ : DyckPath (2 * n) 0 0) :
    Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  Equiv.ofBijective (Sum.elim (downStepPos δ) (upStepPos δ))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ by
      rcases x with k1 | r1 <;> rcases y with k2 | r2 <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      · exact congrArg Sum.inl ((downStepPos δ).injective hxy)
      · have h := step_upStepPos δ r2; rw [← hxy, step_downStepPos] at h; cases h
      · have h := step_upStepPos δ r1; rw [hxy, step_downStepPos] at h; cases h
      · exact congrArg Sum.inr ((upStepPos δ).injective hxy),
      by simp only [Fintype.card_sum, Fintype.card_fin, two_mul]⟩)

private noncomputable def permOfPair {n : ℕ} (pA pB : LabeledDyckPath n) :
    Equiv.Perm (Fin (2 * n)) :=
  (upDownEquiv pB.path).symm.trans
    ((Equiv.sumCongr (dyckMatch pA).symm (dyckMatch pB)).trans (downUpEquiv pA.path))

private lemma permOfPair_apply_up {n : ℕ} (pA pB : LabeledDyckPath n) (s : Fin n) :
    permOfPair pA pB (upStepPos pB.path s) = downStepPos pA.path ((dyckMatch pA).symm s) := by
  have h1 : (upDownEquiv pB.path) (Sum.inl s) = upStepPos pB.path s := rfl
  change (downUpEquiv pA.path) ((Equiv.sumCongr (dyckMatch pA).symm (dyckMatch pB))
    ((upDownEquiv pB.path).symm (upStepPos pB.path s))) = _
  rw [← h1, Equiv.symm_apply_apply]; rfl

private lemma permOfPair_apply_down {n : ℕ} (pA pB : LabeledDyckPath n) (s : Fin n) :
    permOfPair pA pB (downStepPos pB.path ((dyckMatch pB).symm s)) = upStepPos pA.path s := by
  have h1 : (upDownEquiv pB.path) (Sum.inr ((dyckMatch pB).symm s)) =
      downStepPos pB.path ((dyckMatch pB).symm s) := rfl
  change (downUpEquiv pA.path) ((Equiv.sumCongr (dyckMatch pA).symm (dyckMatch pB))
    ((upDownEquiv pB.path).symm (downStepPos pB.path ((dyckMatch pB).symm s)))) = _
  rw [← h1, Equiv.symm_apply_apply]; simp [downUpEquiv]

private lemma permOfPair_rev {n : ℕ} (pA pB : LabeledDyckPath n) :
    ∀ r ≤ n, aliceFirstRem (permOfPair pA pB) r =
        (Finset.univ.filter fun s : Fin n ↦ r ≤ s.val).image (upStepPos pB.path) ∪
        (Finset.univ.filter fun s : Fin n ↦ r ≤ s.val).image
          (fun s ↦ downStepPos pB.path ((dyckMatch pB).symm s)) ∧
      ∀ rf : Fin n, rf.val < r →
        aliceFirstRevAlicePos (permOfPair pA pB) rf = upStepPos pB.path rf ∧
        aliceFirstRevBobPos (permOfPair pA pB) rf =
          downStepPos pB.path ((dyckMatch pB).symm rf) := by
  let π := permOfPair pA pB
  intro r; induction r with
  | zero =>
    intro _; refine ⟨?_, fun rf h ↦ absurd h (Nat.not_lt_zero _)⟩
    rw [aliceFirstRem_zero]; ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, true_and, Nat.zero_le, true_iff]
    have hne := (MotzkinPath.isDyck_iff pB.path.1).mp pB.path.2 x
    cases h : pB.path.1.step x
    · exact Or.inl (exists_upStepPos_eq pB.path h)
    · exact absurd h hne
    · obtain ⟨k, hk⟩ := exists_downStepPos_eq pB.path h
      exact Or.inr ⟨dyckMatch pB k, by rw [Equiv.symm_apply_apply, hk]⟩
  | succ r ih =>
    intro hr; obtain ⟨hrem, hprev⟩ := ih (Nat.le_of_succ_le hr)
    let rf : Fin n := ⟨r, hr⟩
    let b := downStepPos pB.path ((dyckMatch pB).symm rf); let a := upStepPos pB.path rf
    have hb_mem : b ∈ aliceFirstRem π r := by
      rw [hrem]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
    have hb_min : ∀ q ∈ aliceFirstRem π r, π b ≤ π q := fun q hq ↦ by
      rw [hrem] at hq; rcases Finset.mem_union.mp hq with hqA | hqB
      · rcases Finset.mem_image.mp hqA with ⟨s, hs, rfl⟩
        rw [show π b = upStepPos pA.path rf from permOfPair_apply_down pA pB rf,
          show π (upStepPos pB.path s) = downStepPos pA.path ((dyckMatch pA).symm s) from
            permOfPair_apply_up pA pB s]
        have hlt := upStepPos_lt_downStepPos_dyckMatch pA ((dyckMatch pA).symm s)
        rw [Equiv.apply_symm_apply] at hlt
        exact le_of_lt (((upStepPos pA.path).monotone (Finset.mem_filter.mp hs).2).trans_lt hlt)
      · rcases Finset.mem_image.mp hqB with ⟨s, hs, rfl⟩
        rw [show π b = upStepPos pA.path rf from permOfPair_apply_down pA pB rf,
          show π (downStepPos pB.path ((dyckMatch pB).symm s)) = upStepPos pA.path s from
            permOfPair_apply_down pA pB s]
        exact (upStepPos pA.path).monotone (Finset.mem_filter.mp hs).2
    have hne_ab : a ≠ b := fun heq ↦ by
      have h1 := step_upStepPos pB.path rf; change pB.path.1.step a = .up at h1
      rw [heq, step_downStepPos] at h1; cases h1
    have ha_mem : a ∈ (aliceFirstRem π r).erase b := by
      rw [Finset.mem_erase]; refine ⟨hne_ab, ?_⟩
      rw [hrem]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
    have ha_min : ∀ q ∈ (aliceFirstRem π r).erase b, a ≤ q := fun q hq ↦ by
      have hne_qb := Finset.ne_of_mem_erase hq
      have hqr := Finset.mem_of_mem_erase hq; rw [hrem] at hqr
      rcases Finset.mem_union.mp hqr with hqA | hqB
      · rcases Finset.mem_image.mp hqA with ⟨s, hs, rfl⟩
        exact (upStepPos pB.path).monotone (Finset.mem_filter.mp hs).2
      · rcases Finset.mem_image.mp hqB with ⟨s, hs, rfl⟩
        have hrs : rf < s := lt_of_le_of_ne (Finset.mem_filter.mp hs).2
          fun heq ↦ hne_qb (by dsimp only [b]; rw [heq])
        have hlt := upStepPos_lt_downStepPos_dyckMatch pB ((dyckMatch pB).symm s)
        rw [Equiv.apply_symm_apply] at hlt
        exact le_of_lt (((upStepPos pB.path).lt_iff_lt.mpr hrs).trans hlt)
    have hstep := aliceFirstReverseStep_eq_of_spec π (aliceFirstRem_card_ge_two π rf)
      hb_mem hb_min ha_mem ha_min
    have ha' : aliceFirstRevAlicePos π rf = a := by
      rw [aliceFirstRevAlicePos_def]; exact congrArg Prod.fst hstep
    have hb' : aliceFirstRevBobPos π rf = b := by
      rw [aliceFirstRevBobPos_def]; exact congrArg (fun x ↦ x.2.1) hstep
    refine ⟨?_, fun rf' hlt' ↦ ?_⟩
    · change aliceFirstRem π (rf.val + 1) = _
      rw [aliceFirstRem_succ_eq, hrem, ha', hb']; ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxa, hxb, h1 | h2⟩
        · obtain ⟨s, hs, rfl⟩ := h1
          exact Or.inl ⟨s, lt_of_le_of_ne hs (fun heq ↦
            hxa (congrArg (upStepPos pB.path) (Fin.ext heq.symm))), rfl⟩
        · obtain ⟨s, hs, rfl⟩ := h2
          exact Or.inr ⟨s, lt_of_le_of_ne hs (fun heq ↦
            hxb (congrArg (fun t ↦ downStepPos pB.path ((dyckMatch pB).symm t))
              (Fin.ext heq.symm))), rfl⟩
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, Or.inl ⟨s, Nat.le_of_succ_le hs, rfl⟩⟩
          · have h1 := (upStepPos pB.path).injective heq; rw [h1] at hs; exact Nat.lt_irrefl r hs
          · have h1 := step_upStepPos pB.path s; rw [heq] at h1
            change pB.path.1.step b = .up at h1; rw [step_downStepPos] at h1; cases h1
        · refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, Or.inr ⟨s, Nat.le_of_succ_le hs, rfl⟩⟩
          · have h1 := step_upStepPos pB.path rf; change pB.path.1.step a = .up at h1
            rw [← heq, step_downStepPos] at h1; cases h1
          · have h1 := (dyckMatch pB).symm.injective ((downStepPos pB.path).injective heq)
            rw [h1] at hs; exact Nat.lt_irrefl r hs
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt') with h' | heq
      · exact hprev rf' h'
      · have hrf : rf' = rf := Fin.ext heq; subst hrf; exact ⟨ha', hb'⟩

/-- Explicit bijection between fair permutations of length `2 * n` and pairs of labeled Dyck paths
of length `2 * n` (`arXiv1.tex:933, 967`), given by `π ↦ ((δ^A(π), λ^A), (δ̂^B(π), λ^B))`. -/
noncomputable def fairPermEquivPairLabeledDyck (n : ℕ) :
    {π : Equiv.Perm (Fin (2 * n)) // IsFair π} ≃ LabeledDyckPath n × LabeledDyckPath n where
  toFun p := (labeledDeltaA p.1, toLabeledDyckPathHatB ((prop_ethiopian_order p.1).mp p.2))
  invFun q := ⟨permOfPair q.1 q.2, (isFair_iff_rev_alice_lt_bob _).mpr fun r ↦ by
    have h := (permOfPair_rev q.1 q.2 n le_rfl).2 r r.isLt
    rw [h.1, h.2]
    have hlt := upStepPos_lt_downStepPos_dyckMatch q.2 ((dyckMatch q.2).symm r)
    rwa [Equiv.apply_symm_apply] at hlt⟩
  left_inv := fun ⟨π, hfair⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by
    dsimp only
    let pA := labeledDeltaA π; let pB := toLabeledDyckPathHatB ((prop_ethiopian_order π).mp hfair)
    have hpB_u : ∀ r, upStepPos pB.path r = aliceFirstRevAlicePos π r := fun r ↦ by
      have h : Set.range (upStepPos pB.path) = Set.range (aliceFirstRevAlicePos π) := by
        ext p; simp only [Set.mem_range]; constructor
        · rintro ⟨s, rfl⟩
          have hp : hatDeltaBStep π (upStepPos pB.path s) = .up := by
            simpa [pB, toLabeledDyckPathHatB_path, hatDeltaBPath_step] using
              step_upStepPos pB.path s
          rwa [hatDeltaBStep_eq_up_iff, ethiopianAlloc_eq_alice_iff,
            mem_range_aliceFirstAlicePos_iff] at hp
        · rintro ⟨r, rfl⟩
          exact exists_upStepPos_eq pB.path (by
            simp only [pB, toLabeledDyckPathHatB_path, hatDeltaBPath_step, hatDeltaBStep_eq_up_iff,
              ethiopianAlloc_eq_alice_iff, mem_range_aliceFirstAlicePos_iff]; exact ⟨r, rfl⟩)
      exact congrFun (strictMono_eq_of_range_eq (fun _ _ ↦ (upStepPos pB.path).lt_iff_lt.mpr)
        (aliceFirstRevAlicePos_strictMono π) h) r
    have hpA_u : ∀ r, upStepPos pA.path r = π (aliceFirstRevBobPos π r) := fun r ↦ by
      have h : Set.range (upStepPos pA.path) = Set.range (fun r ↦ π (aliceFirstRevBobPos π r)) := by
        ext i; simp only [Set.mem_range]; constructor
        · rintro ⟨s, rfl⟩
          have hi : deltaAStep π (upStepPos pA.path s) = .up := by
            simpa [pA, labeledDeltaA_path, deltaAPath_step] using step_upStepPos pA.path s
          rw [deltaAStep_eq_up_iff, ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff] at hi
          obtain ⟨r, hr⟩ := hi; exact ⟨r, by rw [hr, Equiv.apply_symm_apply]⟩
        · rintro ⟨r, rfl⟩
          exact exists_upStepPos_eq pA.path (by
            simp only [pA, labeledDeltaA_path, deltaAPath_step, deltaAStep_eq_up_iff,
              Equiv.symm_apply_apply, ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff]
            exact ⟨r, rfl⟩)
      exact congrFun (strictMono_eq_of_range_eq (fun _ _ ↦ (upStepPos pA.path).lt_iff_lt.mpr)
        (pi_aliceFirstRevBobPos_strictMono π) h) r
    have hrB : Set.range (downStepPos pB.path) = Set.range (aliceFirstRevBobPos π) := by
      ext p; simp only [Set.mem_range]; constructor
      · rintro ⟨k, rfl⟩
        have hp : hatDeltaBStep π (downStepPos pB.path k) = .down := by
          simpa [pB, toLabeledDyckPathHatB_path, hatDeltaBPath_step] using
            step_downStepPos pB.path k
        rwa [hatDeltaBStep_eq_down_iff, ethiopianAlloc_eq_bob_iff,
          mem_range_aliceFirstBobPos_iff] at hp
      · rintro ⟨r, rfl⟩
        exact exists_downStepPos_eq pB.path (by
          simp only [pB, toLabeledDyckPathHatB_path, hatDeltaBPath_step, hatDeltaBStep_eq_down_iff,
            ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff]; exact ⟨r, rfl⟩)
    let σB := permOfInjMaps (downStepPos pB.path) (aliceFirstRevBobPos π)
      (downStepPos pB.path).injective (aliceFirstRevBobPos_injective π) hrB
    have hσB : ∀ k, aliceFirstRevBobPos π (σB k) = downStepPos pB.path k :=
      permOfInjMaps_apply _ _ _ _ hrB
    have hσB_eq : σB = dyckMatch pB := perm_eq_of_rightInv_eq σB (dyckMatch pB) fun k ↦ by
      rw [← dyckMatch_label_eq pB k]
      have hlab : (pB.label (downStepPos pB.path k) (step_downStepPos pB.path k)).val =
          hatDeltaBLabel π (downStepPos pB.path k) := rfl
      rw [hlab, ← hσB k, hatDeltaBLabel_eq_card_rev]
      refine Finset.card_bij (fun j _ ↦ σB j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ σB.injective h) fun t ht ↦ ?_
      · obtain ⟨hkj, hjk⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hjk⟩
        rw [hσB j, hσB k]; exact (downStepPos pB.path).lt_iff_lt.mpr hkj
      · obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp ht).2
        refine ⟨σB.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, σB.apply_symm_apply t⟩
        · rw [← (downStepPos pB.path).lt_iff_lt, ← hσB, ← hσB, σB.apply_symm_apply]; exact ht1
        · rwa [σB.apply_symm_apply]
    have hpB_d : ∀ r, downStepPos pB.path ((dyckMatch pB).symm r) = aliceFirstRevBobPos π r :=
      fun r ↦ by rw [← hσB_eq, ← hσB, σB.apply_symm_apply]
    have hrA : Set.range (downStepPos pA.path) =
        Set.range (fun r ↦ π (aliceFirstRevAlicePos π r)) := by
      ext i; simp only [Set.mem_range]; constructor
      · rintro ⟨k, rfl⟩
        have hi : deltaAStep π (downStepPos pA.path k) = .down := by
          simpa [pA, labeledDeltaA_path, deltaAPath_step] using step_downStepPos pA.path k
        rw [deltaAStep_eq_down_iff, ethiopianAlloc_eq_alice_iff, mem_range_aliceFirstAlicePos_iff]
          at hi
        obtain ⟨r, hr⟩ := hi; exact ⟨r, by rw [hr, Equiv.apply_symm_apply]⟩
      · rintro ⟨r, rfl⟩
        exact exists_downStepPos_eq pA.path (by
          simp only [pA, labeledDeltaA_path, deltaAPath_step, deltaAStep_eq_down_iff,
            Equiv.symm_apply_apply, ethiopianAlloc_eq_alice_iff, mem_range_aliceFirstAlicePos_iff]
          exact ⟨r, rfl⟩)
    let σA := permOfInjMaps (downStepPos pA.path) (fun r ↦ π (aliceFirstRevAlicePos π r))
      (downStepPos pA.path).injective
      (π.injective.comp (aliceFirstRevAlicePos_strictMono π).injective) hrA
    have hσA : ∀ k, π (aliceFirstRevAlicePos π (σA k)) = downStepPos pA.path k :=
      permOfInjMaps_apply _ _ _ _ hrA
    have hσA_eq : σA = dyckMatch pA := perm_eq_of_rightInv_eq σA (dyckMatch pA) fun k ↦ by
      rw [← dyckMatch_label_eq pA k]
      have hlab : (pA.label (downStepPos pA.path k) (step_downStepPos pA.path k)).val =
          deltaALabel0 π (downStepPos pA.path k) := rfl
      rw [hlab, deltaALabel0_def]
      refine Finset.card_bij (fun j _ ↦ downStepPos pA.path j) ?_
        (fun _ _ _ _ h ↦ (downStepPos pA.path).injective h) ?_
      · intro j hj; obtain ⟨hkj, hsj⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (downStepPos pA.path).lt_iff_lt.mpr hkj,
          by simpa [pA, labeledDeltaA_path, deltaAPath_step] using step_downStepPos pA.path j, ?_⟩
        rw [← hσA j, ← hσA k, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact aliceFirstRevAlicePos_strictMono π hsj
      · intro ℓ hℓ; obtain ⟨hkℓ, hℓd, hℓk⟩ := (Finset.mem_filter.mp hℓ).2
        have hℓd' : pA.path.1.step ℓ = .down := by
          simpa [pA, labeledDeltaA_path, deltaAPath_step] using hℓd
        obtain ⟨j, rfl⟩ := exists_downStepPos_eq pA.path hℓd'
        rw [← hσA j, ← hσA k, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hℓk
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (downStepPos pA.path).lt_iff_lt.mp hkℓ,
          (aliceFirstRevAlicePos_strictMono π).lt_iff_lt.mp hℓk⟩, rfl⟩
    have hpA_d : ∀ r, downStepPos pA.path ((dyckMatch pA).symm r) =
        π (aliceFirstRevAlicePos π r) := fun r ↦ by rw [← hσA_eq, ← hσA, σA.apply_symm_apply]
    rcases aliceFirstRev_cover π x with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · conv_lhs => rw [← hpB_u r, permOfPair_apply_up, hpA_d]
    · conv_lhs => rw [← hpB_d r, permOfPair_apply_down, hpA_u])
  right_inv := fun ⟨pA, pB⟩ ↦ by
    dsimp only
    let π := permOfPair pA pB
    have hrev := (permOfPair_rev pA pB n le_rfl).2
    have hstepA : ∀ i, deltaAStep π i = pA.path.1.step i := fun i ↦ by
      have hne := (MotzkinPath.isDyck_iff pA.path.1).mp pA.path.2 i
      have hiff : deltaAStep π i = .down ↔ pA.path.1.step i = .down := by
        rw [deltaAStep_eq_down_iff, ethiopianAlloc_eq_alice_iff, mem_range_aliceFirstAlicePos_iff]
        constructor
        · rintro ⟨r, hr⟩
          have hr' := congrArg π hr; rw [Equiv.apply_symm_apply, (hrev r r.isLt).1] at hr'
          rw [← hr', permOfPair_apply_up]; exact step_downStepPos pA.path _
        · intro hi; obtain ⟨k, rfl⟩ := exists_downStepPos_eq pA.path hi
          refine ⟨dyckMatch pA k, ?_⟩
          rw [(hrev (dyckMatch pA k) (dyckMatch pA k).isLt).1]
          apply π.injective
          rw [Equiv.apply_symm_apply, permOfPair_apply_up, Equiv.symm_apply_apply]
      cases h1 : deltaAStep π i <;> cases h2 : pA.path.1.step i <;>
        simp_all [deltaAStep_ne_level π i]
    have hstepB : ∀ p, hatDeltaBStep π p = pB.path.1.step p := fun p ↦ by
      have hne := (MotzkinPath.isDyck_iff pB.path.1).mp pB.path.2 p
      have hiff : hatDeltaBStep π p = .down ↔ pB.path.1.step p = .down := by
        rw [hatDeltaBStep_eq_down_iff, ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff]
        constructor
        · rintro ⟨r, rfl⟩; rw [(hrev r r.isLt).2]; exact step_downStepPos pB.path _
        · intro hp; obtain ⟨k, rfl⟩ := exists_downStepPos_eq pB.path hp
          exact ⟨dyckMatch pB k, by rw [(hrev _ (dyckMatch pB k).isLt).2, Equiv.symm_apply_apply]⟩
      cases h1 : hatDeltaBStep π p <;> cases h2 : pB.path.1.step p <;>
        simp_all [hatDeltaBStep_ne_level π p]
    refine Prod.ext
      (labeledDyckPath_ext (by simpa [labeledDeltaA_path] using funext hstepA) fun i _ hi ↦ ?_)
      (labeledDyckPath_ext (by simpa [toLabeledDyckPathHatB_path] using funext hstepB)
        fun p _ hp ↦ ?_)
    · obtain ⟨k, rfl⟩ := exists_downStepPos_eq pA.path hi
      have hpi : (pA.label (downStepPos pA.path k) hi).val =
          (pA.label (downStepPos pA.path k) (step_downStepPos pA.path k)).val := rfl
      dsimp only; rw [hpi, dyckMatch_label_eq pA k]
      change deltaALabel0 π (downStepPos pA.path k) = _
      rw [deltaALabel0_def]
      have hsym : ∀ j : Fin n, π.symm (downStepPos pA.path j) =
          upStepPos pB.path (dyckMatch pA j) := fun j ↦ by
        apply π.injective; rw [Equiv.apply_symm_apply, permOfPair_apply_up, Equiv.symm_apply_apply]
      refine (Finset.card_bij (fun j _ ↦ downStepPos pA.path j) ?_
        (fun _ _ _ _ h ↦ (downStepPos pA.path).injective h) ?_).symm
      · intro j hj; obtain ⟨hkj, hdj⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (downStepPos pA.path).lt_iff_lt.mpr hkj,
          (hstepA _).trans (step_downStepPos pA.path j), ?_⟩
        rw [hsym j, hsym k]; exact (upStepPos pB.path).lt_iff_lt.mpr hdj
      · intro ℓ hℓ; obtain ⟨hkℓ, hℓd, hℓk⟩ := (Finset.mem_filter.mp hℓ).2
        obtain ⟨j, rfl⟩ := exists_downStepPos_eq pA.path ((hstepA ℓ).symm.trans hℓd)
        rw [hsym j, hsym k] at hℓk
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (downStepPos pA.path).lt_iff_lt.mp hkℓ, (upStepPos pB.path).lt_iff_lt.mp hℓk⟩, rfl⟩
    · obtain ⟨k, rfl⟩ := exists_downStepPos_eq pB.path hp
      have hpi : (pB.label (downStepPos pB.path k) hp).val =
          (pB.label (downStepPos pB.path k) (step_downStepPos pB.path k)).val := rfl
      dsimp only; rw [hpi, dyckMatch_label_eq pB k]
      change hatDeltaBLabel π (downStepPos pB.path k) = _
      have hb : ∀ j : Fin n, aliceFirstRevBobPos π (dyckMatch pB j) = downStepPos pB.path j :=
        fun j ↦ by rw [(hrev _ (dyckMatch pB j).isLt).2, Equiv.symm_apply_apply]
      rw [← hb k, hatDeltaBLabel_eq_card_rev]
      refine (Finset.card_bij (fun j _ ↦ dyckMatch pB j) ?_
        (fun _ _ _ _ h ↦ (dyckMatch pB).injective h) ?_).symm
      · intro j hj; obtain ⟨hkj, hdj⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hdj⟩
        rw [hb j, hb k]; exact (downStepPos pB.path).lt_iff_lt.mpr hkj
      · intro t ht; obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp ht).2
        let j := (dyckMatch pB).symm t
        have htj : dyckMatch pB j = t := (dyckMatch pB).apply_symm_apply t
        rw [← htj, hb j, hb k] at ht1
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (downStepPos pB.path).lt_iff_lt.mp ht1, htj ▸ ht2⟩, htj⟩

/-- Corollary `c:ethiopian_count` (`arXiv1.tex:962`): the number of fair permutations of length
`2 * n` equals `(Fintype.card (LabeledDyckPath n)) ^ 2`. -/
theorem card_fairPerm_eq (n : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin (2 * n)) // IsFair π} =
      (Fintype.card (LabeledDyckPath n)) ^ 2 := by
  rw [Fintype.card_congr (fairPermEquivPairLabeledDyck n), Fintype.card_prod, sq]

/-! ### Section 4.2 Example `τ = 9 4 3 2 8 10 7 5 1 6` and Source Discrepancy Witnesses -/

private lemma revStep_eval {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n)
    {R : Finset (Fin (2 * n))} (hR : aliceFirstRem π r.val = R) {a b : Fin (2 * n)}
    (hb : b ∈ R) (hbmin : ∀ q ∈ R, π b ≤ π q)
    (ha : a ∈ R.erase b) (hamin : ∀ q ∈ R.erase b, a ≤ q) :
    aliceFirstRevAlicePos π r = a ∧ aliceFirstRevBobPos π r = b ∧
      aliceFirstRem π (r.val + 1) = (R.erase b).erase a := by
  have h2 : 2 ≤ R.card := hR ▸ aliceFirstRem_card_ge_two π r
  have hst := aliceFirstReverseStep_eq_of_spec π h2 hb hbmin ha hamin
  have heq : aliceFirstReverseStep π (aliceFirstRem π r.val) (aliceFirstRem_card_ge_two π r) =
      aliceFirstReverseStep π R h2 := by subst hR; rfl
  have ha' : aliceFirstRevAlicePos π r = a := by rw [aliceFirstRevAlicePos_def, heq, hst]
  have hb' : aliceFirstRevBobPos π r = b := by rw [aliceFirstRevBobPos_def, heq, hst]
  refine ⟨ha', hb', ?_⟩; rw [aliceFirstRem_succ_eq, hR, ha', hb']

/-- The example permutation `τ = 9 4 3 2 8 10 7 5 1 6` (`arXiv1.tex:837`), encoded in `Fin 10`. -/
def tauExample : Equiv.Perm (Fin (2 * 5)) :=
  Equiv.swap 0 8 * Equiv.swap 1 3 * Equiv.swap 4 7 * Equiv.swap 5 9

private lemma tauExample_alloc (i : Fin (2 * 5)) :
    ethiopianAlloc tauExample i =
      if i.val ∈ ({0, 1, 4, 5, 6} : Finset ℕ) then .alice else .bob := by
  have h0 := revStep_eval tauExample 0 (aliceFirstRem_zero tauExample)
    (a := 0) (b := 8) (by decide) (by decide) (by decide) (by decide)
  have h1 := revStep_eval tauExample 1 h0.2.2 (a := 1) (b := 3)
    (by decide) (by decide) (by decide) (by decide)
  have h2 := revStep_eval tauExample 2 h1.2.2 (a := 4) (b := 2)
    (by decide) (by decide) (by decide) (by decide)
  have h3 := revStep_eval tauExample 3 h2.2.2 (a := 5) (b := 7)
    (by decide) (by decide) (by decide) (by decide)
  have h4 := revStep_eval tauExample 4 h3.2.2 (a := 6) (b := 9)
    (by decide) (by decide) (by decide) (by decide)
  have ha : i ∈ Set.range (aliceFirstRevAlicePos tauExample) ↔
      i.val ∈ ({0, 1, 4, 5, 6} : Finset ℕ) := by
    simp only [Set.mem_range]; constructor
    · rintro ⟨r, rfl⟩; fin_cases r <;> simp [h0.1, h1.1, h2.1, h3.1, h4.1]
    · intro hi; fin_cases i <;> simp at hi <;>
        first | exact ⟨0, h0.1⟩ | exact ⟨1, h1.1⟩ | exact ⟨2, h2.1⟩ |
          exact ⟨3, h3.1⟩ | exact ⟨4, h4.1⟩
  rw [← mem_range_aliceFirstAlicePos_iff, ← ethiopianAlloc_eq_alice_iff] at ha
  split_ifs with h <;>
    [exact ha.mpr h; exact (ethiopianAlloc_ne_alice_iff tauExample i).mp (fun h' ↦ h (ha.mp h'))]

/-- Concrete witness for the Section 4.2 example (`arXiv1.tex:837-902`): verifies `w`, `δ^A`,
`δ̂^B`, and proves that the `1`-based label `λ^A` at `1`-based step `7` (`0`-based `6`) is `4`
(whereas TikZ `arXiv1.tex:856` prints `3`). -/
theorem tau_example :
    (∀ i : Fin 10, ethiopianAlloc tauExample i =
      if i.val ∈ ({0, 1, 4, 5, 6} : Finset ℕ) then .alice else .bob) ∧
    (∀ i : Fin 10, deltaAStep tauExample i =
      if i.val ∈ ({3, 6, 7, 8, 9} : Finset ℕ) then .down else .up) ∧
    (∀ p : Fin 10, hatDeltaBStep tauExample p =
      if p.val ∈ ({2, 3, 7, 8, 9} : Finset ℕ) then .down else .up) ∧
    deltaALabel0 tauExample ⟨6, by decide⟩ + 1 = 4 ∧ (4 : ℕ) ≠ 3 := by
  refine ⟨tauExample_alloc, fun i ↦ ?_, fun p ↦ ?_, ?_, by decide⟩
  · rw [deltaAStep_def, tauExample_alloc]; fin_cases i <;> decide
  · rw [hatDeltaBStep_def, tauExample_alloc]; fin_cases p <;> decide
  · rw [deltaALabel0_def]
    have hcongr : (Finset.univ.filter fun k : Fin (2 * 5) ↦
        (⟨6, by decide⟩ : Fin 10) < k ∧ deltaAStep tauExample k = .down ∧
          tauExample.symm k < tauExample.symm ⟨6, by decide⟩) =
        Finset.univ.filter fun k : Fin (2 * 5) ↦
          (⟨6, by decide⟩ : Fin 10) < k ∧
            (ethiopianAlloc tauExample (tauExample.symm k) = .alice) ∧
            tauExample.symm k < tauExample.symm ⟨6, by decide⟩ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, deltaAStep_eq_down_iff]
    rw [hcongr]; simp_rw [tauExample_alloc]; decide

/-- Source erratum witness (`arXiv1.tex:823`): literally setting `δ_i^A = D` iff `w(π_i) = A`
starts with `.down` at `i = 0` for `π = [1, 3, 0, 2]`, violating Dyck-path validity. -/
theorem literal_823_not_dyck :
    let π : Equiv.Perm (Fin (2 * 2)) := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2
    let litStep : Fin (2 * 2) → MotzkinStep := fun i ↦
      if ethiopianAlloc π (π i) = .alice then .down else .up
    litStep 0 = .down ∧ ¬ ∃ δ : DyckPath (2 * 2) 0 0, δ.1.step = litStep := by
  intro π litStep
  have h0 := revStep_eval π 0 (aliceFirstRem_zero π) (a := 0) (b := 2)
    (by decide) (by decide) (by decide) (by decide)
  have h1 := revStep_eval π 1 h0.2.2 (a := 1) (b := 3)
    (by decide) (by decide) (by decide) (by decide)
  have halloc : ∀ p : Fin (2 * 2), ethiopianAlloc π p =
      if p.val ∈ ({0, 1} : Finset ℕ) then .alice else .bob := fun p ↦ by
    have ha : p ∈ Set.range (aliceFirstRevAlicePos π) ↔ p.val ∈ ({0, 1} : Finset ℕ) := by
      simp only [Set.mem_range]; constructor
      · rintro ⟨r, rfl⟩; fin_cases r <;> simp [h0.1, h1.1]
      · intro hp; fin_cases p <;> simp at hp <;> [exact ⟨0, h0.1⟩; exact ⟨1, h1.1⟩]
    rw [← mem_range_aliceFirstAlicePos_iff, ← ethiopianAlloc_eq_alice_iff] at ha
    split_ifs with h <;>
      [exact ha.mpr h; exact (ethiopianAlloc_ne_alice_iff π p).mp (fun c ↦ h (ha.mp c))]
  have hl0 : litStep 0 = .down := by dsimp [litStep]; rw [halloc]; decide
  refine ⟨hl0, fun ⟨δ, hδ⟩ ↦ ?_⟩
  have hdn : δ.1.step 0 = .down := by rw [hδ, hl0]
  have hsh := (stepHeight_of_down hdn).2
  have hz := δ.1.height_zero; rw [Fin.castSucc_zero, hz] at hsh; omega

/-- Source erratum witness (`arXiv1.tex:828`): for every `n`, the non-terminal `1`-based step
`j = 2 * n + 1 ≠ 2 * n + 2` sends `j + 1 = 2 * n + 2` out of bounds of `{1, ..., 2 * n}`. -/
theorem literal_828_oob (n : ℕ) :
    let j := 2 * n + 1
    j ∈ Set.Icc 1 (2 * n + 2) ∧ j ≠ 2 * n + 2 ∧ (j + 1) ∉ Set.Icc 1 (2 * n) := by
  intro j; refine ⟨⟨by omega, by omega⟩, by omega, fun ⟨_, h⟩ ↦ by omega⟩

private lemma rev4_anti_alloc :
    let π : Equiv.Perm (Fin (2 * 2)) := Equiv.swap 0 3 * Equiv.swap 1 2
    ∀ p : Fin (2 * 2), ethiopianAlloc π p =
      if p.val ∈ ({0, 1} : Finset ℕ) then .alice else .bob := by
  intro π p
  have h0 := revStep_eval π 0 (aliceFirstRem_zero π) (a := 0) (b := 3)
    (by decide) (by decide) (by decide) (by decide)
  have h1 := revStep_eval π 1 h0.2.2 (a := 1) (b := 2)
    (by decide) (by decide) (by decide) (by decide)
  have ha : p ∈ Set.range (aliceFirstRevAlicePos π) ↔ p.val ∈ ({0, 1} : Finset ℕ) := by
    simp only [Set.mem_range]; constructor
    · rintro ⟨r, rfl⟩; fin_cases r <;> simp [h0.1, h1.1]
    · intro hp; fin_cases p <;> simp at hp <;> [exact ⟨0, h0.1⟩; exact ⟨1, h1.1⟩]
  rw [← mem_range_aliceFirstAlicePos_iff, ← ethiopianAlloc_eq_alice_iff] at ha
  split_ifs with h <;>
    [exact ha.mpr h; exact (ethiopianAlloc_ne_alice_iff π p).mp (fun c ↦ h (ha.mp c))]

/-- Source erratum witness (`arXiv1.tex:835`): for `π = [3, 2, 1, 0] ∈ FPF_4`, the literal
`λ^A` formula counting `k < i` with `π⁻¹ k > π⁻¹ i` yields `2` at `i = 3`, exceeding
`stepHeight (deltaAPath π).1 3 = 1` and disagreeing with `hatDeltaBLabel π 3 + 1 = 1`, refuting
literal Proposition `p:ethiopian`. -/
theorem literal_835_refutes_prop_ethiopian :
    let π : Equiv.Perm (Fin (2 * 2)) := Equiv.swap 0 3 * Equiv.swap 1 2
    let litLabelA : Fin (2 * 2) → ℕ := fun i ↦
      1 + (Finset.univ.filter fun k : Fin (2 * 2) ↦
        k < i ∧ deltaAStep π k = .down ∧ π.symm i < π.symm k).card
    TauCeti.IsPerfectMatching π ∧ deltaAStep π ⟨3, by decide⟩ = .down ∧
      stepHeight (deltaAPath π).1 ⟨3, by decide⟩ = 1 ∧
      litLabelA ⟨3, by decide⟩ = 2 ∧ hatDeltaBLabel π ⟨3, by decide⟩ + 1 = 1 := by
  intro π litLabelA
  have halloc : ∀ p, ethiopianAlloc π p = if p.val ∈ ({0, 1} : Finset ℕ) then .alice else .bob :=
    rev4_anti_alloc
  have hd3 : deltaAStep π ⟨3, by decide⟩ = .down := by
    rw [deltaAStep_eq_down_iff, halloc]; decide
  have hsh : stepHeight (deltaAPath π).1 ⟨3, by decide⟩ = 1 := by
    rw [dyck_stepHeight_of_down (deltaAPath π) (by simpa [deltaAPath_step] using hd3)]
    simp only [deltaAPath_step]
    have hc : ∀ c, (Finset.univ.filter fun q : Fin (2 * 2) ↦
        q < ⟨3, by decide⟩ ∧ deltaAStep π q = c) =
        Finset.univ.filter fun q : Fin (2 * 2) ↦ q < ⟨3, by decide⟩ ∧
          (if ethiopianAlloc π (π.symm q) = .alice then .down else .up) = c := by
      intro c; ext q; simp [deltaAStep_def]
    rw [hc .up, hc .down]; simp_rw [halloc]; decide
  refine ⟨TauCeti.isPerfectMatching_iff.mpr ⟨by decide, by decide⟩, hd3, hsh, ?_, ?_⟩
  · dsimp [litLabelA]
    have hf : (Finset.univ.filter fun k : Fin (2 * 2) ↦
        k < 3 ∧ deltaAStep π k = .down ∧ π.symm 3 < π.symm k) =
        Finset.univ.filter fun k : Fin (2 * 2) ↦ k < 3 ∧
          ethiopianAlloc π (π.symm k) = .alice ∧ π.symm 3 < π.symm k := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, deltaAStep_eq_down_iff]
    rw [hf]; simp_rw [halloc]; decide
  · rw [hatDeltaBLabel_def]; simp_rw [halloc]; decide

/-- Source erratum witness (`arXiv1.tex:917`): for `π = [3, 2, 1, 0] ∈ FPF_4`, Bob's sorted
positions `2 < 3` satisfy `π 3 = 0 < 1 = π 2`, refuting the proof claim `π(b_i) < π(b_j)`. -/
theorem literal_917_false_claim :
    let π : Equiv.Perm (Fin (2 * 2)) := Equiv.swap 0 3 * Equiv.swap 1 2
    TauCeti.IsPerfectMatching π ∧
      ethiopianAlloc π ⟨2, by decide⟩ = .bob ∧ ethiopianAlloc π ⟨3, by decide⟩ = .bob ∧
      (⟨2, by decide⟩ : Fin (2 * 2)) < ⟨3, by decide⟩ ∧ ¬ (π ⟨2, by decide⟩ < π ⟨3, by decide⟩) :=
  ⟨TauCeti.isPerfectMatching_iff.mpr ⟨by decide, by decide⟩,
    by rw [rev4_anti_alloc]; decide, by rw [rev4_anti_alloc]; decide, by decide, by decide⟩

end Papers.arxiv_2106_06021
