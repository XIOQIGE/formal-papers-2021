module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande, "Nash Social Welfare for 2-value
   Instances", arXiv:2106.14816, https://arxiv.org/abs/2106.14816. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14816.AltMates
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Edge-Disjoint Alternating Path Decomposition of `A ⊕ B`

Constructs maximal alternating path components (`MaxPathData`) in `A ⊕ B` when `A ⊕ B` is acyclic,
and proves the 4-way structural dichotomy `altDecomp_dichotomy` and same-goods specialization
`altDecomp_same_goods` (Section 2.2, `main.tex:334-341`), used across Observations 2–7, Theorem 1
(`heavysim`), and Theorem 8 (`binaryNSW`).

## Main results

* `altDecomp_dichotomy`: for any `A ≠ B` with `|A| = |B|`, `A ⊕ B` contains an alternating cycle,
  an even goods-to-goods alternating path, an even agents-to-agents alternating path, or a
  disjoint pair of `A`-odd and `B`-odd alternating paths, together with the toggled allocations.
* `altDecomp_same_goods`: specialization when `A.allocatedGoods = B.allocatedGoods` and `A ≠ B`
  (only cycles or even agent-to-agent paths can occur; used in Theorem `binaryNSW`).
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible

section Dichotomy

variable {n m : ℕ}

/-- Maximal trail component containing `e₀ ∈ symmDiffEdges A B` when `A ⊕ B` has no cycles. -/
private structure MaxPathData (A B : BundleAllocation n m) where
  b0 : Bool
  es : List (Fin n × Fin m)
  hne : es ≠ []
  nodup : es.Nodup
  mem_sd : ∀ e ∈ es, e ∈ symmDiffEdges A B
  linked : ∀ (k : ℕ) (hk : k + 1 < es.length),
    altNext A B (stepFlag b0 k) (es[k]'(by omega)) = some (es[k + 1]'hk)
  head_none : altNext A B (!b0) (es[0]'(List.length_pos_of_ne_nil hne)) = none
  last_none : altNext A B (stepFlag b0 (es.length - 1)) (es.getLast hne) = none

private theorem MaxPathData.closed_altNext {A B : BundleAllocation n m} (P : MaxPathData A B)
    (b : Bool) {e e' : Fin n × Fin m} (he : e ∈ P.es) (hstep : altNext A B b e = some e') :
    e' ∈ P.es := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  by_cases hfl : b = stepFlag P.b0 k
  · rw [hfl] at hstep
    by_cases hlast : k + 1 < P.es.length
    · have hl := P.linked k hlast
      rw [Option.some.inj (hstep.symm.trans hl)]
      exact List.getElem_mem _
    · have hkE : k = P.es.length - 1 := by omega
      subst hkE
      rw [← List.getLast_eq_getElem P.hne, P.last_none] at hstep
      cases hstep
  · have hb_opp : b = !(stepFlag P.b0 k) := by
      cases b <;> cases h : stepFlag P.b0 k <;> simp_all
    cases k with
    | zero =>
      rw [stepFlag_zero] at hb_opp
      rw [hb_opp, P.head_none] at hstep; cases hstep
    | succ k' =>
      have hfl' : b = stepFlag P.b0 k' := by
        rw [hb_opp, stepFlag_succ, Bool.not_not]
      rw [hfl'] at hstep
      have hl := altNext_symm.1 (P.linked k' hk)
      rw [Option.some.inj (hstep.symm.trans hl)]
      exact List.getElem_mem _

private theorem MaxPathData.mem_of_trail_inter {A B : BundleAllocation n m} (P : MaxPathData A B)
    {b0 : Bool} {es : List (Fin n × Fin m)}
    (hlink : ∀ (k : ℕ) (hk : k + 1 < es.length),
      altNext A B (stepFlag b0 k) (es[k]'(by omega)) = some (es[k + 1]'hk))
    {e₀ : Fin n × Fin m} (h0 : e₀ ∈ es) (hP : e₀ ∈ P.es) :
    ∀ e ∈ es, e ∈ P.es := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h0
  have hup : ∀ (d : ℕ) (hd : j + d < es.length), es[j + d]'hd ∈ P.es := by
    intro d
    induction d with
    | zero => intro _; simpa using hP
    | succ d' ih =>
      intro hd
      have hprev := ih (by omega)
      have hl := hlink (j + d') (by omega)
      exact P.closed_altNext (stepFlag b0 (j + d')) hprev (by simpa [Nat.add_assoc] using hl)
  have hdown : ∀ (d : ℕ) (hd : d ≤ j), es[j - d]'(by omega) ∈ P.es := by
    intro d
    induction d with
    | zero => intro _; simpa using hP
    | succ d' ih =>
      intro hd
      have hprev := ih (by omega)
      have hl := altNext_symm.1 (hlink (j - (d' + 1)) (by omega))
      have hidx : j - (d' + 1) + 1 = j - d' := by omega
      exact P.closed_altNext (stepFlag b0 (j - (d' + 1))) hprev (by simpa [hidx] using hl)
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  rcases le_or_gt j k with hle | hgt
  · convert hup (k - j) (by omega) using 2; omega
  · convert hdown (j - k) (by omega) using 2; omega

private theorem exists_maxPathData {A B : BundleAllocation n m}
    (hnocyc : ¬ ∃ cyc : List (Fin n ⊕ Fin m), IsTwoAllocAltCycle A B cyc)
    {e₀ : Fin n × Fin m} (he₀ : e₀ ∈ symmDiffEdges A B) :
    ∃ P : MaxPathData A B, e₀ ∈ P.es := by
  let fuel := (symmDiffEdges A B).card + 1
  let r1 := traceTrail A B true fuel [e₀]
  obtain ⟨r1_ne, r1_nd, r1_sd, _, r1_mem, r1_link, r1_stop⟩ :=
    traceTrail_spec (A := A) (B := B) true fuel [e₀] (by simp) (List.nodup_singleton _)
      (fun e he => by simp only [List.mem_singleton] at he; rwa [he]) (fun k hk => by simp at hk)
  have r1_len_lt : r1.length < [e₀].length + fuel := by
    have hcard : r1.length ≤ (symmDiffEdges A B).card := by
      rw [← List.toFinset_card_of_nodup r1_nd]
      exact Finset.card_le_card fun e he => r1_sd e (List.mem_toFinset.1 he)
    simp only [List.length_singleton, fuel]; omega
  let eR := r1.getLast r1_ne
  have hr1_none : altNext A B (stepFlag true (r1.length - 1)) eR = none := by
    have hs := r1_stop r1_len_lt eR (List.getLast?_eq_some_getLast r1_ne)
    cases h : altNext A B (stepFlag true (r1.length - 1)) eR with
    | none => rfl
    | some nxt =>
      rw [h] at hs
      exact False.elim (hnocyc (exists_cycle_of_loop true r1 r1_ne r1_nd r1_sd r1_link hs h))
  let bStart := !(stepFlag true (r1.length - 1))
  have heR_sd : eR ∈ symmDiffEdges A B := r1_sd eR (List.getLast_mem r1_ne)
  let r2 := traceTrail A B bStart fuel [eR]
  obtain ⟨r2_ne, r2_nd, r2_sd, _, r2_mem, r2_link, r2_stop⟩ :=
    traceTrail_spec (A := A) (B := B) bStart fuel [eR] (by simp) (List.nodup_singleton _)
      (fun e he => by simp only [List.mem_singleton] at he; rwa [he]) (fun k hk => by simp at hk)
  have r2_len_lt : r2.length < [eR].length + fuel := by
    have hcard : r2.length ≤ (symmDiffEdges A B).card := by
      rw [← List.toFinset_card_of_nodup r2_nd]
      exact Finset.card_le_card fun e he => r2_sd e (List.mem_toFinset.1 he)
    simp only [List.length_singleton, fuel]; omega
  have hr2_head : r2[0]'(List.length_pos_of_ne_nil r2_ne) = eR := by
    have hh := traceTrail_head? (A := A) (B := B) bStart fuel [eR] (by simp)
    rw [List.head?_eq_some_head r2_ne, List.head_eq_getElem] at hh
    exact Option.some.inj hh
  have hr2_head_none :
      altNext A B (!bStart) (r2[0]'(List.length_pos_of_ne_nil r2_ne)) = none := by
    rw [hr2_head]
    simpa [bStart] using hr1_none
  have hr2_last_none :
      altNext A B (stepFlag bStart (r2.length - 1)) (r2.getLast r2_ne) = none := by
    have hs := r2_stop r2_len_lt (r2.getLast r2_ne) (List.getLast?_eq_some_getLast r2_ne)
    cases h : altNext A B (stepFlag bStart (r2.length - 1)) (r2.getLast r2_ne) with
    | none => rfl
    | some nxt =>
      rw [h] at hs
      exact False.elim (hnocyc (exists_cycle_of_loop bStart r2 r2_ne r2_nd r2_sd r2_link hs h))
  let P : MaxPathData A B :=
    ⟨bStart, r2, r2_ne, r2_nd, r2_sd, r2_link, hr2_head_none, hr2_last_none⟩
  exact ⟨P, P.mem_of_trail_inter r1_link (List.getLast_mem r1_ne) (r2_mem eR (by simp))
    e₀ (r1_mem e₀ (by simp))⟩

private theorem MaxPathData.toTwoAllocAltPath {A B : BundleAllocation n m}
    (hnocyc : ¬ ∃ cyc : List (Fin n ⊕ Fin m), IsTwoAllocAltCycle A B cyc)
    (P : MaxPathData A B) :
    IsTwoAllocAltPath A B (trailVertices P.b0 P.es P.hne) := by
  obtain ⟨hw, he, halt⟩ := trailVertices_walk P.b0 P.es P.hne P.linked
  have hnd : (trailVertices P.b0 P.es P.hne).Nodup := by
    by_contra hrep
    exact hnocyc (exists_cycle_of_not_nodup_vertices hw
      (by rw [he]; exact P.nodup) (by rw [he]; exact P.mem_sd) (by rw [he]; exact halt) hrep)
  have hlen : 2 ≤ (trailVertices P.b0 P.es P.hne).length := by
    have := List.length_pos_of_ne_nil P.hne
    rw [trailVertices_length]; omega
  exact isTwoAllocAltPath_iff.2 ⟨isBipartitePath_iff.2 ⟨hw, hnd, hlen⟩,
    by rw [he]; exact P.mem_sd, by rw [he]; exact halt⟩

/-- Exact edge-balance of `P.es` between `A \ B` and `B \ A`. -/
private theorem MaxPathData.parity_balance {A B : BundleAllocation n m} (P : MaxPathData A B) :
    let K := P.es.toFinset
    let cA := (K.filter fun e => e ∈ allocEdges A \ allocEdges B).card
    let cB := (K.filter fun e => e ∈ allocEdges B \ allocEdges A).card
    (P.es.length % 2 = 0 → cA = cB) ∧
    (P.es.length % 2 = 1 →
      (P.es[0]'(List.length_pos_of_ne_nil P.hne) ∈ allocEdges A \ allocEdges B → cA = cB + 1) ∧
      (P.es[0]'(List.length_pos_of_ne_nil P.hne) ∈ allocEdges B \ allocEdges A → cB = cA + 1)) := by
  have halt : EdgesAlternate (allocEdges A \ allocEdges B) P.es :=
    (trailVertices_walk P.b0 P.es P.hne P.linked).2.2
  have hpos : 0 < P.es.length := List.length_pos_of_ne_nil P.hne
  have hbij (S : Finset (Fin n × Fin m)) :
      (P.es.toFinset.filter fun e => e ∈ S).card =
        (Finset.univ.filter fun k : Fin P.es.length => P.es[k.1]'k.2 ∈ S).card := by
    refine Finset.card_bij (fun e he =>
      ⟨(List.mem_iff_getElem.1 (List.mem_toFinset.1 (Finset.mem_filter.1 he).1)).choose,
        (List.mem_iff_getElem.1
          (List.mem_toFinset.1 (Finset.mem_filter.1 he).1)).choose_spec.choose⟩)
      ?_ ?_ ?_
    · intro e he
      have hspec := (List.mem_iff_getElem.1
        (List.mem_toFinset.1 (Finset.mem_filter.1 he).1)).choose_spec.choose_spec
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hspec]
      exact (Finset.mem_filter.1 he).2
    · intro e₁ h1 e₂ h2 hEq
      have hs1 := (List.mem_iff_getElem.1
        (List.mem_toFinset.1 (Finset.mem_filter.1 h1).1)).choose_spec.choose_spec
      have hs2 := (List.mem_iff_getElem.1
        (List.mem_toFinset.1 (Finset.mem_filter.1 h2).1)).choose_spec.choose_spec
      have hidx : (List.mem_iff_getElem.1
          (List.mem_toFinset.1 (Finset.mem_filter.1 h1).1)).choose =
          (List.mem_iff_getElem.1
            (List.mem_toFinset.1 (Finset.mem_filter.1 h2).1)).choose := Fin.mk.inj hEq
      rw [← hs1, ← hs2]; congr 1
    · intro k hk
      have hmem : P.es[k.1]'k.2 ∈ P.es.toFinset.filter fun e => e ∈ S :=
        Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.getElem_mem _), (Finset.mem_filter.1 hk).2⟩
      refine ⟨P.es[k.1]'k.2, hmem, ?_⟩
      have hspec := (List.mem_iff_getElem.1
        (List.mem_toFinset.1 (Finset.mem_filter.1 hmem).1)).choose_spec.choose_spec
      exact List.nodup_iff_injective_getElem.1 P.nodup hspec
  have hcount_parity (L : ℕ) :
      (Finset.univ.filter fun k : Fin L => k.1 % 2 = 0).card = (L + 1) / 2 ∧
      (Finset.univ.filter fun k : Fin L => k.1 % 2 = 1).card = L / 2 := by
    induction L with
    | zero => simp
    | succ L ih =>
      have hsplit (r : ℕ) :
          (Finset.univ.filter fun k : Fin (L + 1) => k.1 % 2 = r).card =
            (Finset.univ.filter fun k : Fin L => k.1 % 2 = r).card +
              (if L % 2 = r then 1 else 0) := by
        have hunion : (Finset.univ.filter fun k : Fin (L + 1) => k.1 % 2 = r) =
            ((Finset.univ.filter fun k : Fin L => k.1 % 2 = r).map Fin.castSuccEmb) ∪
              (if _ : L % 2 = r then {Fin.last L} else ∅) := by
          ext k
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_map, Fin.castSuccEmb_apply]
          by_cases hk : k.1 < L
          · constructor
            · intro hr; left; exact ⟨⟨k.1, hk⟩, hr, Fin.ext rfl⟩
            · rintro (⟨j, hj, rfl⟩ | h2)
              · exact hj
              · split_ifs at h2 with hL
                · simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_last] at h2; omega
                · simp at h2
          · have hkL : k = Fin.last L := Fin.ext (by simp; omega)
            subst hkL
            constructor
            · intro hr; simp only [Fin.val_last] at hr; right; simp [hr]
            · rintro (⟨j, _, hj⟩ | h2)
              · have := congrArg Fin.val hj; simp at this; omega
              · split_ifs at h2 with hL
                · simpa using hL
                · simp at h2
        rw [hunion, Finset.card_union_of_disjoint, Finset.card_map]
        · split_ifs <;> simp
        · refine Finset.disjoint_left.2 fun k h1 h2 => ?_
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 h1
          split_ifs at h2 with hL
          · simp only [Finset.mem_singleton, Fin.ext_iff, Fin.castSuccEmb_apply, Fin.val_castSucc,
              Fin.val_last] at h2
            omega
          · simp at h2
      rw [hsplit 0, hsplit 1, ih.1, ih.2]
      have hpar : L % 2 = 0 ∨ L % 2 = 1 := by omega
      rcases hpar with hm | hm <;> simp [hm] <;> omega
  have heA_filter : (Finset.univ.filter fun k : Fin P.es.length =>
        P.es[k.1]'k.2 ∈ allocEdges A \ allocEdges B) =
      if P.es[0]'hpos ∈ allocEdges A \ allocEdges B then
        Finset.univ.filter fun k : Fin P.es.length => k.1 % 2 = 0
      else Finset.univ.filter fun k : Fin P.es.length => k.1 % 2 = 1 := by
    ext k
    have hp := edgesAlternate_parity halt k.2
    split_ifs with h0 <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · by_cases hm : k.1 % 2 = 0 <;> simp [hp, hm, h0]
    · by_cases hm : k.1 % 2 = 0
      · simp [hp, hm, h0]
      · simp [hp, hm, h0]; omega
  have heB_filter : (Finset.univ.filter fun k : Fin P.es.length =>
        P.es[k.1]'k.2 ∈ allocEdges B \ allocEdges A) =
      if P.es[0]'hpos ∈ allocEdges A \ allocEdges B then
        Finset.univ.filter fun k : Fin P.es.length => k.1 % 2 = 1
      else Finset.univ.filter fun k : Fin P.es.length => k.1 % 2 = 0 := by
    ext k
    have hsd := P.mem_sd (P.es[k.1]'k.2) (List.getElem_mem _)
    have hnot : P.es[k.1]'k.2 ∈ allocEdges B \ allocEdges A ↔
        P.es[k.1]'k.2 ∉ allocEdges A \ allocEdges B := by
      rcases mem_symmDiffEdges_sdiff.1 hsd with h | h
      · exact ⟨fun hB => absurd (Finset.mem_sdiff.1 hB).1 (Finset.mem_sdiff.1 h).2,
          fun hn => absurd h hn⟩
      · exact ⟨fun _ hA => (Finset.mem_sdiff.1 h).2 (Finset.mem_sdiff.1 hA).1, fun _ => h⟩
    have hp := edgesAlternate_parity halt k.2
    split_ifs with h0 <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnot]
    · by_cases hm : k.1 % 2 = 0
      · simp [hp, hm, h0]
      · simp [hp, hm, h0]; omega
    · by_cases hm : k.1 % 2 = 0 <;> simp [hp, hm, h0]
  dsimp only
  rw [hbij, hbij, heA_filter, heB_filter]
  have ⟨hc0, hc1⟩ := hcount_parity P.es.length
  refine ⟨fun hev => ?_, fun hodd => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · split_ifs <;> rw [hc0, hc1] <;> omega
  · rw [ite_eq_left h0, ite_eq_left h0, hc0, hc1]; omega
  · have hn0 : P.es[0]'hpos ∉ allocEdges A \ allocEdges B := fun h =>
      (Finset.mem_sdiff.1 h0).2 (Finset.mem_sdiff.1 h).1
    rw [ite_eq_right hn0, ite_eq_right hn0, hc0, hc1]; omega

/-- Extract the two unmatched endpoints of an odd-length maximal path `M`. -/
private theorem MaxPathData.odd_ends {A B : BundleAllocation n m} (M : MaxPathData A B)
    (hModd : M.es.length % 2 = 1) :
    ∃ eA_end ∈ M.es, ∃ eG_end ∈ M.es,
      agentMate A B eA_end = none ∧ goodMate A B eG_end = none ∧
      (∀ e ∈ M.es.toFinset \ {eA_end}, ∃ e' ∈ M.es.toFinset \ {eA_end},
        agentMate A B e = some e') ∧
      (∀ e ∈ M.es.toFinset \ {eG_end}, ∃ e' ∈ M.es.toFinset \ {eG_end},
        goodMate A B e = some e') ∧
      (eA_end ∈ allocEdges A \ allocEdges B ↔
        M.es[0]'(List.length_pos_of_ne_nil M.hne) ∈ allocEdges A \ allocEdges B) ∧
      (eG_end ∈ allocEdges A \ allocEdges B ↔
        M.es[0]'(List.length_pos_of_ne_nil M.hne) ∈ allocEdges A \ allocEdges B) := by
  have hMp := List.length_pos_of_ne_nil M.hne
  have hMw := trailVertices_walk M.b0 M.es M.hne M.linked
  have hlast_par : (M.es.getLast M.hne ∈ allocEdges A \ allocEdges B) ↔
      (M.es[0]'hMp ∈ allocEdges A \ allocEdges B) := by
    have hp := edgesAlternate_parity hMw.2.2 (k := M.es.length - 1) (by omega)
    have hev : (M.es.length - 1) % 2 = 0 := by omega
    rw [List.getLast_eq_getElem]; simpa [hev] using hp
  have hpair_except_last : ∀ e ∈ M.es.toFinset \ {M.es.getLast M.hne},
      ∃ e' ∈ M.es.toFinset \ {M.es.getLast M.hne}, altNext A B M.b0 e = some e' := by
    intro e he
    obtain ⟨heK, hneL⟩ := Finset.mem_sdiff.1 he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 heK)
    have hkL : k ≠ M.es.length - 1 := fun h => hneL (by simp [List.getLast_eq_getElem, h])
    by_cases hm : k % 2 = 0
    · have hkl : k + 1 < M.es.length := by omega
      have hl := M.linked k hkl
      rw [stepFlag_of_even _ hm] at hl
      refine ⟨M.es[k + 1]'hkl, Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 (List.getElem_mem _),
        fun hmem => ?_⟩, hl⟩
      simp only [Finset.mem_singleton, List.getLast_eq_getElem] at hmem
      have := Fin.mk.inj (List.nodup_iff_injective_getElem.1 M.nodup
        (a₁ := ⟨k + 1, hkl⟩) (a₂ := ⟨M.es.length - 1, by omega⟩) hmem)
      omega
    · have hkpos : 0 < k := by omega
      have hl := altNext_symm.1 (M.linked (k - 1) (by omega))
      have hm' : (k - 1) % 2 = 0 := by omega
      have hidx : k - 1 + 1 = k := by omega
      rw [stepFlag_of_even _ hm'] at hl
      simp only [hidx] at hl
      refine ⟨M.es[k - 1]'(by omega), Finset.mem_sdiff.2
        ⟨List.mem_toFinset.2 (List.getElem_mem _), fun hmem => ?_⟩, hl⟩
      simp only [Finset.mem_singleton, List.getLast_eq_getElem] at hmem
      have := Fin.mk.inj (List.nodup_iff_injective_getElem.1 M.nodup
        (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨M.es.length - 1, by omega⟩) hmem)
      omega
  have hpair_except_first : ∀ e ∈ M.es.toFinset \ {M.es[0]'hMp},
      ∃ e' ∈ M.es.toFinset \ {M.es[0]'hMp}, altNext A B (!M.b0) e = some e' := by
    intro e he
    obtain ⟨heK, hne0⟩ := Finset.mem_sdiff.1 he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 heK)
    have hk0 : k ≠ 0 := fun h => hne0 (by subst h; simp)
    by_cases hm : k % 2 = 0
    · have hkpos : 0 < k := by omega
      have hl := altNext_symm.1 (M.linked (k - 1) (by omega))
      have hm' : (k - 1) % 2 ≠ 0 := by omega
      have hidx : k - 1 + 1 = k := by omega
      rw [stepFlag_of_odd _ hm'] at hl
      simp only [hidx] at hl
      refine ⟨M.es[k - 1]'(by omega), Finset.mem_sdiff.2
        ⟨List.mem_toFinset.2 (List.getElem_mem _), fun hmem => ?_⟩, hl⟩
      simp only [Finset.mem_singleton] at hmem
      have := Fin.mk.inj (List.nodup_iff_injective_getElem.1 M.nodup
        (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨0, hMp⟩) hmem)
      omega
    · have hkl : k + 1 < M.es.length := by omega
      have hl := M.linked k hkl
      rw [stepFlag_of_odd _ hm] at hl
      refine ⟨M.es[k + 1]'hkl, Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 (List.getElem_mem _),
        fun hmem => ?_⟩, hl⟩
      simp only [Finset.mem_singleton] at hmem
      have := Fin.mk.inj (List.nodup_iff_injective_getElem.1 M.nodup
        (a₁ := ⟨k + 1, hkl⟩) (a₂ := ⟨0, hMp⟩) hmem)
      omega
  have hev : (M.es.length - 1) % 2 = 0 := by omega
  have hlast := M.last_none
  rw [stepFlag_of_even _ hev] at hlast
  cases hMb : M.b0
  · simp only [hMb, altNext_false] at hlast hpair_except_last
    simp only [hMb, Bool.not_false, altNext_true] at hpair_except_first
    exact ⟨M.es.getLast M.hne, List.getLast_mem M.hne, M.es[0]'hMp, List.getElem_mem _,
      hlast, by simpa [hMb] using M.head_none, hpair_except_last, hpair_except_first,
      hlast_par, Iff.rfl⟩
  · simp only [hMb, altNext_true] at hlast hpair_except_last
    simp only [hMb, Bool.not_true, altNext_false] at hpair_except_first
    exact ⟨M.es[0]'hMp, List.getElem_mem _, M.es.getLast M.hne, List.getLast_mem M.hne,
      by simpa [hMb] using M.head_none, hlast, hpair_except_first, hpair_except_last,
      Iff.rfl, hlast_par⟩

/-- Toggle both `A` and `B` along a `goodMate`-closed subset `K ⊆ A ⊕ B` whose `agentMate`-unmatched
edges are precisely `eA ∈ A \ B` and `eB ∈ B \ A`. -/
private theorem toggle_two_agent_ends {R : Type*} [CommRing R] [LinearOrder R]
    {W : AdditiveValuation n m R} {p : R} {A B : BundleAllocation n m}
    (K : Finset (Fin n × Fin m)) (eA eB : Fin n × Fin m)
    (hKne : K.Nonempty) (hKsub : K ⊆ symmDiffEdges A B)
    (hgc : ∀ e ∈ K, ∀ e', goodMate A B e = some e' → e' ∈ K)
    (heAK : eA ∈ K) (heBK : eB ∈ K)
    (heAAB : eA ∈ allocEdges A \ allocEdges B) (heBBA : eB ∈ allocEdges B \ allocEdges A)
    (heAnone : agentMate A B eA = none) (heBnone : agentMate A B eB = none)
    (hag : ∀ e ∈ K \ {eA, eB}, ∃ e' ∈ K \ {eA, eB}, agentMate A B e = some e') :
    eA.1 ≠ eB.1 ∧ (B.bundle eA.1).card < (A.bundle eA.1).card ∧
      (A.bundle eB.1).card < (B.bundle eB.1).card ∧
      ∃ (huniqA : ∀ x y g, (x, g) ∈ symmDiff (allocEdges A) K →
          (y, g) ∈ symmDiff (allocEdges A) K → x = y)
        (huniqB : ∀ x y g, (x, g) ∈ symmDiff (allocEdges B) K →
          (y, g) ∈ symmDiff (allocEdges B) K → x = y),
        let A' := toggleEdges A K huniqA
        let B' := toggleEdges B K huniqB
        (IsHeavyOnly W p A → IsHeavyOnly W p B → IsHeavyOnly W p A' ∧ IsHeavyOnly W p B') ∧
        (A'.bundle eA.1).card + 1 = (A.bundle eA.1).card ∧
        (A'.bundle eB.1).card = (A.bundle eB.1).card + 1 ∧
        (∀ k, k ≠ eA.1 → k ≠ eB.1 → (A'.bundle k).card = (A.bundle k).card) ∧
        (B'.bundle eA.1).card = (B.bundle eA.1).card + 1 ∧
        (B'.bundle eB.1).card + 1 = (B.bundle eB.1).card ∧
        (∀ k, k ≠ eA.1 → k ≠ eB.1 → (B'.bundle k).card = (B.bundle k).card) ∧
        allocDist A' B < allocDist A B ∧ allocDist A B' < allocDist A B := by
  have hlt_i := card_lt_of_agentMate_none_A heAAB heAnone
  have hlt_j := card_lt_of_agentMate_none_B heBBA heBnone
  have hij : eA.1 ≠ eB.1 := fun hEq => by rw [hEq] at hlt_i; omega
  have huniqA := toggle_pair_good_uniq_left K hKsub hgc
  have huniqB := toggle_pair_good_uniq K hKsub hgc
  have hbal (k : Fin n) :
      (K.filter fun e => e.1 = k ∧ e ∈ allocEdges A \ allocEdges B).card =
        ((K \ {eA, eB}).filter fun e => e.1 = k ∧ e ∈ allocEdges A \ allocEdges B).card +
          (if eA.1 = k then 1 else 0) ∧
      (K.filter fun e => e.1 = k ∧ e ∈ allocEdges B \ allocEdges A).card =
        ((K \ {eA, eB}).filter fun e => e.1 = k ∧ e ∈ allocEdges B \ allocEdges A).card +
          (if eB.1 = k then 1 else 0) := by
    have hsub2 : ({eA, eB} : Finset (Fin n × Fin m)) ⊆ K := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpart := Finset.sdiff_union_of_subset hsub2
    have hdisj : Disjoint (K \ {eA, eB}) {eA, eB} := Finset.sdiff_disjoint
    have heA_notB : eA ∉ allocEdges B \ allocEdges A := fun h =>
      (Finset.mem_sdiff.1 h).2 (Finset.mem_sdiff.1 heAAB).1
    have heB_notA : eB ∉ allocEdges A \ allocEdges B := fun h =>
      (Finset.mem_sdiff.1 h).2 (Finset.mem_sdiff.1 heBBA).1
    constructor
    · conv_lhs => rw [← hpart, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      congr 1
      by_cases hk : eA.1 = k
      · rw [ite_eq_left hk]
        have : ({eA, eB} : Finset _).filter
            (fun e => e.1 = k ∧ e ∈ allocEdges A \ allocEdges B) = {eA} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx, _, hAB⟩ => hx.elim id fun h => absurd (h ▸ hAB) heB_notA,
            fun h => by subst h; exact ⟨Or.inl rfl, hk, heAAB⟩⟩
        rw [this, Finset.card_singleton]
      · rw [ite_eq_right hk]
        have : ({eA, eB} : Finset _).filter
            (fun e => e.1 = k ∧ e ∈ allocEdges A \ allocEdges B) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx ⟨hx1, hxAB⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hk hx1
          · exact heB_notA hxAB
        rw [this, Finset.card_empty]
    · conv_lhs => rw [← hpart, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      congr 1
      by_cases hk : eB.1 = k
      · rw [ite_eq_left hk]
        have : ({eA, eB} : Finset _).filter
            (fun e => e.1 = k ∧ e ∈ allocEdges B \ allocEdges A) = {eB} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx, _, hBA⟩ => hx.elim (fun h => absurd (h ▸ hBA) heA_notB) id,
            fun h => by subst h; exact ⟨Or.inr rfl, hk, heBBA⟩⟩
        rw [this, Finset.card_singleton]
      · rw [ite_eq_right hk]
        have : ({eA, eB} : Finset _).filter
            (fun e => e.1 = k ∧ e ∈ allocEdges B \ allocEdges A) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx ⟨hx1, hxBA⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact heA_notB hxBA
          · exact hk hx1
        rw [this, Finset.card_empty]
  have hmid (k : Fin n) := agent_balance_of_agentMate_closed (K \ {eA, eB}) hag k
  have hbalA (k : Fin n) := toggle_card_balance (A := B) (B := A) K
    (symmDiffEdges_comm A B ▸ hKsub) huniqA k
  have hbalB (k : Fin n) := toggle_card_balance K hKsub huniqB k
  refine ⟨hij, hlt_i, hlt_j, huniqA, huniqB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hHA hHB
    exact ⟨toggle_isHeavyOnly (A := B) (B := A) K
        (symmDiffEdges_comm A B ▸ hKsub) huniqA hHB hHA,
      toggle_isHeavyOnly K hKsub huniqB hHA hHB⟩
  · have ⟨ha, hb⟩ := hbal eA.1; have hm := hmid eA.1; have hA := hbalA eA.1
    rw [ite_eq_left rfl] at ha; rw [ite_eq_right hij.symm] at hb; omega
  · have ⟨ha, hb⟩ := hbal eB.1; have hm := hmid eB.1; have hA := hbalA eB.1
    rw [ite_eq_right hij] at ha; rw [ite_eq_left rfl] at hb; omega
  · intro k hki hkj
    have ⟨ha, hb⟩ := hbal k; have hm := hmid k; have hA := hbalA k
    rw [ite_eq_right (Ne.symm hki)] at ha; rw [ite_eq_right (Ne.symm hkj)] at hb; omega
  · have ⟨ha, hb⟩ := hbal eA.1; have hm := hmid eA.1; have hB := hbalB eA.1
    rw [ite_eq_left rfl] at ha; rw [ite_eq_right hij.symm] at hb; omega
  · have ⟨ha, hb⟩ := hbal eB.1; have hm := hmid eB.1; have hB := hbalB eB.1
    rw [ite_eq_right hij] at ha; rw [ite_eq_left rfl] at hb; omega
  · intro k hki hkj
    have ⟨ha, hb⟩ := hbal k; have hm := hmid k; have hB := hbalB k
    rw [ite_eq_right (Ne.symm hki)] at ha; rw [ite_eq_right (Ne.symm hkj)] at hb; omega
  · rw [allocDist_toggleEdges_subset A B K hKsub huniqA]
    have hpos : 0 < K.card := Finset.card_pos.2 hKne
    have hle : K.card ≤ allocDist A B := by
      rw [allocDist_eq_card]; exact Finset.card_le_card hKsub
    omega
  · rw [allocDist_comm A (toggleEdges B K huniqB), allocDist_comm A B,
      allocDist_toggleEdges_subset B A K (symmDiffEdges_comm A B ▸ hKsub) huniqB]
    have hpos : 0 < K.card := Finset.card_pos.2 hKne
    have hle : K.card ≤ allocDist B A := by
      rw [allocDist_eq_card]; exact Finset.card_le_card (symmDiffEdges_comm A B ▸ hKsub)
    omega

/-- The 4-way structural dichotomy for two allocations `A ≠ B` with `|A| = |B|`
(Section 2.2 & Section 3 Observations 2–7, `main.tex:431-544`):
1. An alternating cycle `cyc` in `A ⊕ B` (with `B'` preserving degrees/goods and reducing distance);
2. An even goods-to-goods alternating path `vs` in `A ⊕ B` starting at a degree-1 good `g₁`
   (with `B'` preserving degrees and `allocatedGoods.card`, and reducing distance);
3. An even agents-to-agents alternating path `vs` in `A ⊕ B` connecting `i` (`|B_i| < |A_i|`) and
   `j` (`|A_j| < |B_j|`) with BOTH toggled allocations `A'` (`deg i - 1, deg j + 1`) and `B'`
   (`deg i + 1, deg j - 1`) preserving `allocatedGoods` and strictly reducing distance;
4. A disjoint pair of odd alternating paths `P` (agent `i` with `|B_i| < |A_i|`, good `gP ∈ A \ B`)
   and `Q` (agent `j` with `|A_j| < |B_j|`, good `gQ ∈ B \ A`), with BOTH toggled allocations `A'`
   and `B'` adjusting degrees only at `i, j` by `∓1`/`±1`, swapping `gP`/`gQ`, and reducing dist.
-/
theorem altDecomp_dichotomy {R : Type*} [CommRing R] [LinearOrder R]
    {W : AdditiveValuation n m R} {p : R}
    {A B : BundleAllocation n m} (hne : A ≠ B)
    (hcard : A.allocatedGoods.card = B.allocatedGoods.card) :
    (∃ cyc : List (Fin n ⊕ Fin m), IsTwoAllocAltCycle A B cyc ∧
      ∃ B' : BundleAllocation n m,
        (IsHeavyOnly W p A → IsHeavyOnly W p B → IsHeavyOnly W p B') ∧
        B'.allocatedGoods = B.allocatedGoods ∧
        (∀ i : Fin n, (B'.bundle i).card = (B.bundle i).card) ∧
        allocDist A B' < allocDist A B) ∨
    (∃ vs : List (Fin n ⊕ Fin m), IsTwoAllocAltPath A B vs ∧
      (walkEdges vs).length % 2 = 0 ∧
      (∃ g₁, vs.head? = some (Sum.inr g₁) ∧
        ((g₁ ∈ A.allocatedGoods ∧ g₁ ∉ B.allocatedGoods) ∨
          (g₁ ∈ B.allocatedGoods ∧ g₁ ∉ A.allocatedGoods))) ∧
      (∃ g₂, vs.getLast? = some (Sum.inr g₂)) ∧
      ∃ B' : BundleAllocation n m,
        (IsHeavyOnly W p A → IsHeavyOnly W p B → IsHeavyOnly W p B') ∧
        B'.allocatedGoods.card = B.allocatedGoods.card ∧
        (∀ i : Fin n, (B'.bundle i).card = (B.bundle i).card) ∧
        allocDist A B' < allocDist A B) ∨
    (∃ vs : List (Fin n ⊕ Fin m), ∃ i j : Fin n,
      IsTwoAllocAltPath A B vs ∧
      (walkEdges vs).length % 2 = 0 ∧
      vs.head? = some (Sum.inl i) ∧ vs.getLast? = some (Sum.inl j) ∧
      (∃ e, (walkEdges vs).head? = some e ∧ e ∈ allocEdges A \ allocEdges B) ∧
      i ≠ j ∧ (B.bundle i).card < (A.bundle i).card ∧ (A.bundle j).card < (B.bundle j).card ∧
      (∃ A' B' : BundleAllocation n m,
        (IsHeavyOnly W p A → IsHeavyOnly W p B → IsHeavyOnly W p A' ∧ IsHeavyOnly W p B') ∧
        A'.allocatedGoods = A.allocatedGoods ∧ B'.allocatedGoods = B.allocatedGoods ∧
        (A'.bundle i).card + 1 = (A.bundle i).card ∧
        (A'.bundle j).card = (A.bundle j).card + 1 ∧
        (∀ k, k ≠ i → k ≠ j → (A'.bundle k).card = (A.bundle k).card) ∧
        (B'.bundle i).card = (B.bundle i).card + 1 ∧
        (B'.bundle j).card + 1 = (B.bundle j).card ∧
        (∀ k, k ≠ i → k ≠ j → (B'.bundle k).card = (B.bundle k).card) ∧
        allocDist A' B < allocDist A B ∧ allocDist A B' < allocDist A B)) ∨
    (∃ P Q : List (Fin n ⊕ Fin m), ∃ i j : Fin n, ∃ gP gQ : Fin m,
      IsTwoAllocAltPath A B P ∧ IsTwoAllocAltPath A B Q ∧
      (walkEdges P).length % 2 = 1 ∧ (walkEdges Q).length % 2 = 1 ∧
      Disjoint (walkEdges P).toFinset (walkEdges Q).toFinset ∧
      i ≠ j ∧ gP ≠ gQ ∧
      (B.bundle i).card < (A.bundle i).card ∧ (A.bundle j).card < (B.bundle j).card ∧
      gP ∈ A.allocatedGoods ∧ gP ∉ B.allocatedGoods ∧
      gQ ∈ B.allocatedGoods ∧ gQ ∉ A.allocatedGoods ∧
      (∃ A' B' : BundleAllocation n m,
        (IsHeavyOnly W p A → IsHeavyOnly W p B → IsHeavyOnly W p A' ∧ IsHeavyOnly W p B') ∧
        A'.allocatedGoods = insert gQ (A.allocatedGoods \ {gP}) ∧
        B'.allocatedGoods = insert gP (B.allocatedGoods \ {gQ}) ∧
        A'.allocatedGoods.card = A.allocatedGoods.card ∧
        B'.allocatedGoods.card = B.allocatedGoods.card ∧
        (A'.bundle i).card + 1 = (A.bundle i).card ∧
        (A'.bundle j).card = (A.bundle j).card + 1 ∧
        (∀ k, k ≠ i → k ≠ j → (A'.bundle k).card = (A.bundle k).card) ∧
        (B'.bundle i).card = (B.bundle i).card + 1 ∧
        (B'.bundle j).card + 1 = (B.bundle j).card ∧
        (∀ k, k ≠ i → k ≠ j → (B'.bundle k).card = (B.bundle k).card) ∧
        allocDist A' B < allocDist A B ∧ allocDist A B' < allocDist A B)) := by
  classical
  by_cases hcyc : ∃ cyc : List (Fin n ⊕ Fin m), IsTwoAllocAltCycle A B cyc
  · left
    obtain ⟨cyc, hc⟩ := hcyc
    exact ⟨cyc, hc, toggle_altCycle (W := W) (p := p) hc⟩
  have hsd_ne : (symmDiffEdges A B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hne (allocDist_eq_zero_iff.1 (by rw [allocDist_eq_card, hemp, Finset.card_empty]))
  have hcomp_exists (e : Fin n × Fin m) (he : e ∈ symmDiffEdges A B) :
      ∃ P : MaxPathData A B, e ∈ P.es := exists_maxPathData hcyc he
  by_cases heven_ex : ∃ P : MaxPathData A B, P.es.length % 2 = 0
  · obtain ⟨P, hPeven⟩ := heven_ex
    have hpos : 0 < P.es.length := List.length_pos_of_ne_nil P.hne
    have hge2 : 2 ≤ P.es.length := by omega
    let K := P.es.toFinset
    have hKne : K.Nonempty := ⟨P.es[0]'hpos, List.mem_toFinset.2 (List.getElem_mem _)⟩
    have hKsub : K ⊆ symmDiffEdges A B := fun e he => P.mem_sd e (List.mem_toFinset.1 he)
    have hgc : ∀ e ∈ K, ∀ e', goodMate A B e = some e' → e' ∈ K := fun e he e' hm =>
      List.mem_toFinset.2 (P.closed_altNext true (List.mem_toFinset.1 he) (by rwa [altNext_true]))
    have hvs := P.toTwoAllocAltPath hcyc
    have hwalk := trailVertices_walk P.b0 P.es P.hne P.linked
    cases hb0 : P.b0
    · -- Even goods-to-goods path!
      right; left
      let vs := trailVertices P.b0 P.es P.hne
      have huniqB := toggle_pair_good_uniq K hKsub hgc
      let B' := toggleEdges B K huniqB
      have hag : ∀ e ∈ K, ∃ e' ∈ K, agentMate A B e = some e' := by
        intro e he
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 he)
        by_cases hm : k % 2 = 0
        · have hkl : k + 1 < P.es.length := by omega
          have hl := P.linked k hkl
          rw [stepFlag_of_even _ hm, hb0, altNext_false] at hl
          exact ⟨P.es[k + 1]'hkl, List.mem_toFinset.2 (List.getElem_mem _), hl⟩
        · have hkpos : 0 < k := by omega
          have hl := altNext_symm.1 (P.linked (k - 1) (by omega))
          have hidx : k - 1 + 1 = k := by omega
          have hm' : (k - 1) % 2 = 0 := by omega
          rw [stepFlag_of_even _ hm', hb0, altNext_false] at hl
          simp only [hidx] at hl
          exact ⟨P.es[k - 1]'(by omega), List.mem_toFinset.2 (List.getElem_mem _), hl⟩
      have hcard_i (i : Fin n) : (B'.bundle i).card = (B.bundle i).card := by
        have h1 := toggle_card_balance K hKsub huniqB i
        have h2 := agent_balance_of_agentMate_closed K hag i
        dsimp only [B']
        omega
      have hg1_deg1 :
          ((P.es[0]'hpos).2 ∈ A.allocatedGoods ∧ (P.es[0]'hpos).2 ∉ B.allocatedGoods) ∨
          ((P.es[0]'hpos).2 ∈ B.allocatedGoods ∧ (P.es[0]'hpos).2 ∉ A.allocatedGoods) := by
        have hgn : goodMate A B (P.es[0]'hpos) = none := by
          simpa [hb0] using P.head_none
        rcases mem_symmDiffEdges_sdiff.1 (P.mem_sd _ (List.getElem_mem _)) with h | h
        · exact Or.inl (goodMate_none_of_mem_A h hgn)
        · exact Or.inr (goodMate_none_of_mem_B h hgn)
      refine ⟨vs, hvs, by rw [hwalk.2.1]; exact hPeven,
        ⟨(P.es[0]'hpos).2, by simp [vs, trailVertices_head?, hb0], hg1_deg1⟩,
        ⟨(P.es.getLast P.hne).2, ?_⟩, B',
        fun hHA hHB => toggle_isHeavyOnly K hKsub huniqB hHA hHB, ?_, hcard_i, ?_⟩
      · have hodd : (P.es.length - 1) % 2 ≠ 0 := by omega
        simp [vs, trailVertices_getLast?, stepFlag_of_odd _ hodd, hb0]
      · rw [card_allocatedGoods_eq_sum_card, card_allocatedGoods_eq_sum_card]
        exact Finset.sum_congr rfl fun i _ => hcard_i i
      · rw [allocDist_comm A B', allocDist_comm A B,
          allocDist_toggleEdges_subset B A K (symmDiffEdges_comm A B ▸ hKsub) huniqB]
        have hposK : 0 < K.card := Finset.card_pos.2 hKne
        have hle : K.card ≤ allocDist B A := by
          rw [allocDist_eq_card]; exact Finset.card_le_card (symmDiffEdges_comm A B ▸ hKsub)
        omega
    · -- Even agents-to-agents path!
      right; right; left
      let e0 := P.es[0]'hpos
      let eL := P.es.getLast P.hne
      have he0_an : agentMate A B e0 = none := by simpa [hb0] using P.head_none
      have heL_an : agentMate A B eL = none := by
        have hodd : (P.es.length - 1) % 2 ≠ 0 := by omega
        simpa [stepFlag_of_odd _ hodd, hb0] using P.last_none
      have he0_L_opp : (e0 ∈ allocEdges A \ allocEdges B) ↔ (eL ∉ allocEdges A \ allocEdges B) := by
        have hp := edgesAlternate_parity hwalk.2.2 (k := P.es.length - 1) (by omega)
        have hodd : (P.es.length - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ite_false] at hp
        dsimp only [e0, eL]; rw [List.getLast_eq_getElem]; tauto
      have hag_mid : ∀ e ∈ K \ {e0, eL}, ∃ e' ∈ K \ {e0, eL}, agentMate A B e = some e' := by
        intro e he
        obtain ⟨heK, hnot2⟩ := Finset.mem_sdiff.1 he
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 heK)
        have hk0 : k ≠ 0 := fun h => hnot2 (by subst h; simp [e0])
        have hkL : k ≠ P.es.length - 1 := fun h =>
          hnot2 (by simp [eL, List.getLast_eq_getElem, h])
        have hpartner : ∃ (k' : ℕ) (hk' : k' < P.es.length),
            0 < k' ∧ k' < P.es.length - 1 ∧
              agentMate A B (P.es[k]'hk) = some (P.es[k']'hk') := by
          by_cases hm : k % 2 = 0
          · have hkpos : 0 < k := by omega
            have hl := altNext_symm.1 (P.linked (k - 1) (by omega))
            have hm' : (k - 1) % 2 ≠ 0 := by omega
            have hidx : k - 1 + 1 = k := by omega
            rw [stepFlag_of_odd _ hm', hb0, Bool.not_true, altNext_false] at hl
            simp only [hidx] at hl
            exact ⟨k - 1, by omega, by omega, by omega, hl⟩
          · have hkl : k + 1 < P.es.length := by omega
            have hl := P.linked k hkl
            rw [stepFlag_of_odd _ hm, hb0, Bool.not_true, altNext_false] at hl
            exact ⟨k + 1, hkl, by omega, by omega, hl⟩
        obtain ⟨k', hk', hk'0, hk'L, hm'⟩ := hpartner
        refine ⟨P.es[k']'hk',
          Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 (List.getElem_mem _), ?_⟩, hm'⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h1 | h2)
        · have := Fin.mk.inj (List.nodup_iff_injective_getElem.1 P.nodup
            (a₁ := ⟨k', hk'⟩) (a₂ := ⟨0, hpos⟩) h1)
          omega
        · dsimp only [eL] at h2; rw [List.getLast_eq_getElem] at h2
          have := Fin.mk.inj (List.nodup_iff_injective_getElem.1 P.nodup
            (a₁ := ⟨k', hk'⟩) (a₂ := ⟨P.es.length - 1, by omega⟩) h2)
          omega
      have hgm_all : ∀ e ∈ K, ∃ e' ∈ K, goodMate A B e = some e' := by
        intro e he
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 he)
        by_cases hm : k % 2 = 0
        · have hkl : k + 1 < P.es.length := by omega
          have hl := P.linked k hkl
          rw [stepFlag_of_even _ hm, hb0, altNext_true] at hl
          exact ⟨P.es[k + 1]'hkl, List.mem_toFinset.2 (List.getElem_mem _), hl⟩
        · have hkpos : 0 < k := by omega
          have hl := altNext_symm.1 (P.linked (k - 1) (by omega))
          have hm' : (k - 1) % 2 = 0 := by omega
          have hidx : k - 1 + 1 = k := by omega
          rw [stepFlag_of_even _ hm', hb0, altNext_true] at hl
          simp only [hidx] at hl
          exact ⟨P.es[k - 1]'(by omega), List.mem_toFinset.2 (List.getElem_mem _), hl⟩
      have halloc_eq (C D : BundleAllocation n m)
          (hgmCD : ∀ e ∈ K, ∃ e' ∈ K,
            (e ∈ allocEdges C \ allocEdges D ∧ e' ∈ allocEdges D \ allocEdges C ∨
              e ∈ allocEdges D \ allocEdges C ∧ e' ∈ allocEdges C \ allocEdges D) ∧
            e'.2 = e.2)
          (huniqD : ∀ x y g, (x, g) ∈ symmDiff (allocEdges D) K →
            (y, g) ∈ symmDiff (allocEdges D) K → x = y) :
          (toggleEdges D K huniqD).allocatedGoods = D.allocatedGoods := by
        ext g
        simp only [BundleAllocation.mem_allocatedGoods, ← mem_allocEdges, allocEdges_toggleEdges,
          Finset.mem_symmDiff]
        by_cases hgK : ∃ a, (a, g) ∈ K
        · obtain ⟨a, ha⟩ := hgK
          obtain ⟨e', he'K, hpar, he'g⟩ := hgmCD (a, g) ha
          have he'p : (e'.1, g) = e' := Prod.ext rfl he'g.symm
          rcases hpar with ⟨hC, hD⟩ | ⟨hD, hC⟩
          · exact ⟨fun _ => ⟨e'.1, he'p.symm ▸ (Finset.mem_sdiff.1 hD).1⟩,
              fun _ => ⟨a, Or.inr ⟨ha, (Finset.mem_sdiff.1 hC).2⟩⟩⟩
          · exact ⟨fun _ => ⟨a, (Finset.mem_sdiff.1 hD).1⟩,
              fun _ => ⟨e'.1, Or.inr ⟨he'p.symm ▸ he'K, he'p.symm ▸ (Finset.mem_sdiff.1 hC).2⟩⟩⟩
        · push Not at hgK
          exact ⟨fun ⟨a, h⟩ => h.elim (fun h1 => ⟨a, h1.1⟩) (fun h2 => absurd h2.1 (hgK a)),
            fun ⟨a, ha⟩ => ⟨a, Or.inl ⟨ha, hgK a⟩⟩⟩
      have hgm_AB : ∀ e ∈ K, ∃ e' ∈ K,
          ((e ∈ allocEdges A \ allocEdges B ∧ e' ∈ allocEdges B \ allocEdges A) ∨
            (e ∈ allocEdges B \ allocEdges A ∧ e' ∈ allocEdges A \ allocEdges B)) ∧
          e'.2 = e.2 := by
        intro e he
        obtain ⟨e', he'K, hm⟩ := hgm_all e he
        obtain ⟨_, _, hg, _, hpar⟩ := goodMate_mem_symmDiff hm
        exact ⟨e', he'K, hpar, hg⟩
      have hgm_BA : ∀ e ∈ K, ∃ e' ∈ K,
          ((e ∈ allocEdges B \ allocEdges A ∧ e' ∈ allocEdges A \ allocEdges B) ∨
            (e ∈ allocEdges A \ allocEdges B ∧ e' ∈ allocEdges B \ allocEdges A)) ∧
          e'.2 = e.2 := by
        intro e he; obtain ⟨e', he'K, hpar, hg⟩ := hgm_AB e he; exact ⟨e', he'K, hpar.symm, hg⟩
      have hvs_head : (trailVertices P.b0 P.es P.hne).head? = some (Sum.inl e0.1) := by
        simp [trailVertices_head?, hb0, e0]
      have hvs_last : (trailVertices P.b0 P.es P.hne).getLast? = some (Sum.inl eL.1) := by
        have hodd : (P.es.length - 1) % 2 ≠ 0 := by omega
        simp [trailVertices_getLast?, stepFlag_of_odd _ hodd, hb0, eL]
      by_cases he0_AB : e0 ∈ allocEdges A \ allocEdges B
      · have heL_BA : eL ∈ allocEdges B \ allocEdges A := by
          rcases mem_symmDiffEdges_sdiff.1 (P.mem_sd eL (List.getLast_mem P.hne)) with h | h
          · exact absurd h (he0_L_opp.1 he0_AB)
          · exact h
        obtain ⟨hij, hlt_i, hlt_j, huniqA, huniqB, hH, hAi, hAj, hAk, hBi, hBj, hBk, hdA, hdB⟩ :=
          toggle_two_agent_ends (W := W) (p := p) K e0 eL hKne hKsub hgc
            (List.mem_toFinset.2 (List.getElem_mem _))
            (List.mem_toFinset.2 (List.getLast_mem P.hne)) he0_AB heL_BA he0_an heL_an hag_mid
        refine ⟨trailVertices P.b0 P.es P.hne, e0.1, eL.1, hvs, by rw [hwalk.2.1]; exact hPeven,
          hvs_head, hvs_last, ⟨e0, by rw [hwalk.2.1, List.head?_eq_some_head P.hne,
            List.head_eq_getElem], he0_AB⟩, hij, hlt_i, hlt_j,
          toggleEdges A K huniqA, toggleEdges B K huniqB, hH,
          halloc_eq B A hgm_BA huniqA, halloc_eq A B hgm_AB huniqB,
          hAi, hAj, hAk, hBi, hBj, hBk, hdA, hdB⟩
      · have he0_BA : e0 ∈ allocEdges B \ allocEdges A := by
          rcases mem_symmDiffEdges_sdiff.1 (P.mem_sd e0 (List.getElem_mem _)) with h | h
          · exact absurd h he0_AB
          · exact h
        have heL_AB : eL ∈ allocEdges A \ allocEdges B := by
          by_contra h; exact he0_AB (he0_L_opp.2 h)
        have hag_mid' : ∀ e ∈ K \ {eL, e0}, ∃ e' ∈ K \ {eL, e0}, agentMate A B e = some e' := by
          simpa [Finset.pair_comm eL e0] using hag_mid
        obtain ⟨hij, hlt_i, hlt_j, huniqA, huniqB, hH, hAi, hAj, hAk, hBi, hBj, hBk, hdA, hdB⟩ :=
          toggle_two_agent_ends (W := W) (p := p) K eL e0 hKne hKsub hgc
            (List.mem_toFinset.2 (List.getLast_mem P.hne))
            (List.mem_toFinset.2 (List.getElem_mem _)) heL_AB he0_BA heL_an he0_an hag_mid'
        let P_rev : MaxPathData A B := {
          b0 := true
          es := P.es.reverse
          hne := by simp [P.hne]
          nodup := List.nodup_reverse.2 P.nodup
          mem_sd := fun e he => P.mem_sd e (List.mem_reverse.1 he)
          linked := fun k hk => by
            simp only [List.length_reverse] at hk
            have hr1 : P.es.reverse[k]'(by simp; omega) =
                P.es[P.es.length - 1 - k]'(by omega) := List.getElem_reverse _
            have hr2 : P.es.reverse[k + 1]'(by simp; omega) =
                P.es[P.es.length - 1 - (k + 1)]'(by omega) := List.getElem_reverse _
            rw [hr1, hr2]
            have hidx : P.es.length - 1 - (k + 1) + 1 = P.es.length - 1 - k := by omega
            have hl := altNext_symm.1 (P.linked (P.es.length - 1 - (k + 1)) (by omega))
            have hfl : stepFlag true k = stepFlag P.b0 (P.es.length - 1 - (k + 1)) := by
              by_cases hm : k % 2 = 0
              · rw [stepFlag_of_even _ hm, stepFlag_of_even _ (by omega), hb0]
              · rw [stepFlag_of_odd _ hm, stepFlag_of_odd _ (by omega), hb0]
            rw [hfl]; simpa [hidx] using hl
          head_none := by
            have hr0 : P.es.reverse[0]'(by simp; omega) = eL := by
              rw [List.getElem_reverse]; dsimp only [eL]; rw [List.getLast_eq_getElem]; congr 1
            rw [hr0]; simpa using heL_an
          last_none := by
            have hrl : P.es.reverse.getLast (by simp [P.hne]) = e0 := by
              rw [List.getLast_reverse, List.head_eq_getElem]
            rw [hrl]
            have hodd : (P.es.reverse.length - 1) % 2 ≠ 0 := by simp; omega
            rw [stepFlag_of_odd _ hodd, Bool.not_true, altNext_false]
            exact he0_an
        }
        have hvs_rev := P_rev.toTwoAllocAltPath hcyc
        have hwalk_rev := trailVertices_walk P_rev.b0 P_rev.es P_rev.hne P_rev.linked
        have hr0 : P_rev.es[0]'(List.length_pos_of_ne_nil P_rev.hne) = eL := by
          simp only [P_rev]; rw [List.getElem_reverse]
          dsimp only [eL]; rw [List.getLast_eq_getElem]; congr 1
        have hrl : P_rev.es.getLast P_rev.hne = e0 := by
          simp only [P_rev]; rw [List.getLast_reverse, List.head_eq_getElem]
        have hrev_head :
            (trailVertices P_rev.b0 P_rev.es P_rev.hne).head? = some (Sum.inl eL.1) := by
          simp [trailVertices_head?, P_rev, hr0]
        have hrev_last :
            (trailVertices P_rev.b0 P_rev.es P_rev.hne).getLast? = some (Sum.inl e0.1) := by
          have hodd : (P_rev.es.length - 1) % 2 ≠ 0 := by simp [P_rev]; omega
          rw [trailVertices_getLast?, stepFlag_of_odd _ hodd, hrl]; rfl
        refine ⟨trailVertices P_rev.b0 P_rev.es P_rev.hne, eL.1, e0.1, hvs_rev,
          by rw [hwalk_rev.2.1]; simp [P_rev, hPeven], hrev_head, hrev_last,
          ⟨eL, by rw [hwalk_rev.2.1, List.head?_eq_some_head P_rev.hne,
            List.head_eq_getElem, hr0], heL_AB⟩, hij, hlt_i, hlt_j,
          toggleEdges A K huniqA, toggleEdges B K huniqB, hH,
          halloc_eq B A hgm_BA huniqA, halloc_eq A B hgm_AB huniqB,
          hAi, hAj, hAk, hBi, hBj, hBk, hdA, hdB⟩
  -- Step 3: No cycles and no even maximal paths → every component is odd!
  · right; right; right
    push Not at heven_ex
    choose fP hfP using fun e (he : e ∈ symmDiffEdges A B) => hcomp_exists e he
    let compOf : Fin n × Fin m → Finset (Fin n × Fin m) := fun e =>
      if he : e ∈ symmDiffEdges A B then (fP e he).es.toFinset else ∅
    have hcomp_eq_or_disj : ∀ e₁ ∈ symmDiffEdges A B, ∀ e₂ ∈ symmDiffEdges A B,
        compOf e₁ = compOf e₂ ∨ Disjoint (compOf e₁) (compOf e₂) := by
      intro e₁ h1 e₂ h2
      by_cases hdisj : Disjoint (compOf e₁) (compOf e₂)
      · exact Or.inr hdisj
      · left
        rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨x, hx1, hx2⟩ := hdisj
        simp only [compOf, dite_eq_left h1, dite_eq_left h2, List.mem_toFinset] at hx1 hx2 ⊢
        ext y; simp only [List.mem_toFinset]
        exact ⟨fun hy => (fP e₂ h2).mem_of_trail_inter (fP e₁ h1).linked hx1 hx2 y hy,
          fun hy => (fP e₁ h1).mem_of_trail_inter (fP e₂ h2).linked hx2 hx1 y hy⟩
    let Comps := (symmDiffEdges A B).image compOf
    have hComps_disj : (Comps : Set (Finset (Fin n × Fin m))).PairwiseDisjoint id := by
      intro K₁ hK1 K₂ hK2 hneK
      obtain ⟨e₁, he1, rfl⟩ := Finset.mem_image.1 hK1
      obtain ⟨e₂, he2, rfl⟩ := Finset.mem_image.1 hK2
      exact (hcomp_eq_or_disj e₁ he1 e₂ he2).resolve_left hneK
    have hbiUnion : Comps.biUnion id = symmDiffEdges A B := by
      ext e
      simp only [Finset.mem_biUnion, id_eq, Comps, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e₁, he1, rfl⟩, heK⟩
        simp only [compOf, dite_eq_left he1, List.mem_toFinset] at heK
        exact (fP e₁ he1).mem_sd e heK
      · intro he
        exact ⟨compOf e, ⟨e, he, rfl⟩, by simp [compOf, dite_eq_left he, hfP e he]⟩
    have htot_bal : (allocEdges A \ allocEdges B).card = (allocEdges B \ allocEdges A).card := by
      have hA_card : (allocEdges A).card =
          (allocEdges A \ allocEdges B).card + (allocEdges A ∩ allocEdges B).card :=
        (Finset.card_sdiff_add_card_inter _ _).symm
      have hB_card : (allocEdges B).card =
          (allocEdges B \ allocEdges A).card + (allocEdges B ∩ allocEdges A).card :=
        (Finset.card_sdiff_add_card_inter _ _).symm
      rw [allocEdges_card_eq_allocatedGoods, hcard] at hA_card
      rw [allocEdges_card_eq_allocatedGoods, Finset.inter_comm] at hB_card
      omega
    have hsum_A : (allocEdges A \ allocEdges B).card =
        ∑ K ∈ Comps, (K.filter fun e => e ∈ allocEdges A \ allocEdges B).card := by
      have hsub : allocEdges A \ allocEdges B =
          (Comps.biUnion id).filter fun e => e ∈ allocEdges A \ allocEdges B := by
        rw [hbiUnion]; ext e
        simp only [Finset.mem_filter, mem_symmDiffEdges_sdiff]; tauto
      conv_lhs => rw [hsub, Finset.filter_biUnion]
      rw [Finset.card_biUnion]
      · rfl
      · intro K₁ h1 K₂ h2 hneK
        exact (hComps_disj h1 h2 hneK).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_B : (allocEdges B \ allocEdges A).card =
        ∑ K ∈ Comps, (K.filter fun e => e ∈ allocEdges B \ allocEdges A).card := by
      have hsub : allocEdges B \ allocEdges A =
          (Comps.biUnion id).filter fun e => e ∈ allocEdges B \ allocEdges A := by
        rw [hbiUnion]; ext e
        simp only [Finset.mem_filter, mem_symmDiffEdges_sdiff]; tauto
      conv_lhs => rw [hsub, Finset.filter_biUnion]
      rw [Finset.card_biUnion]
      · rfl
      · intro K₁ h1 K₂ h2 hneK
        exact (hComps_disj h1 h2 hneK).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hComps_ne : Comps.Nonempty := hsd_ne.image compOf
    have hK_dich : ∀ K ∈ Comps,
        ((K.filter fun e => e ∈ allocEdges A \ allocEdges B).card =
          (K.filter fun e => e ∈ allocEdges B \ allocEdges A).card + 1) ∨
        ((K.filter fun e => e ∈ allocEdges B \ allocEdges A).card =
          (K.filter fun e => e ∈ allocEdges A \ allocEdges B).card + 1) := by
      intro K hK
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hK
      simp only [compOf, dite_eq_left he]
      have hodd : (fP e he).es.length % 2 = 1 := by have := heven_ex (fP e he); omega
      have hpb := (fP e he).parity_balance.2 hodd
      have hsd0 := (fP e he).mem_sd ((fP e he).es[0]'(List.length_pos_of_ne_nil (fP e he).hne))
        (List.getElem_mem _)
      rcases mem_symmDiffEdges_sdiff.1 hsd0 with h | h
      · exact Or.inl (hpb.1 h)
      · exact Or.inr (hpb.2 h)
    have hex_A : ∃ K ∈ Comps,
        (K.filter fun e => e ∈ allocEdges A \ allocEdges B).card =
          (K.filter fun e => e ∈ allocEdges B \ allocEdges A).card + 1 := by
      by_contra hnone; push Not at hnone
      have hallB : ∀ K ∈ Comps,
          (K.filter fun e => e ∈ allocEdges B \ allocEdges A).card =
            (K.filter fun e => e ∈ allocEdges A \ allocEdges B).card + 1 := fun K hK =>
        (hK_dich K hK).resolve_left (hnone K hK)
      obtain ⟨K₀, hK0⟩ := hComps_ne
      have hlt : ∑ K ∈ Comps, (K.filter fun e => e ∈ allocEdges A \ allocEdges B).card <
          ∑ K ∈ Comps, (K.filter fun e => e ∈ allocEdges B \ allocEdges A).card :=
        Finset.sum_lt_sum (fun K hK => by have := hallB K hK; omega)
          ⟨K₀, hK0, by have := hallB K₀ hK0; omega⟩
      omega
    have hex_B : ∃ K ∈ Comps,
        (K.filter fun e => e ∈ allocEdges B \ allocEdges A).card =
          (K.filter fun e => e ∈ allocEdges A \ allocEdges B).card + 1 := by
      by_contra hnone; push Not at hnone
      have hallA : ∀ K ∈ Comps,
          (K.filter fun e => e ∈ allocEdges A \ allocEdges B).card =
            (K.filter fun e => e ∈ allocEdges B \ allocEdges A).card + 1 := fun K hK =>
        (hK_dich K hK).resolve_right (hnone K hK)
      obtain ⟨K₀, hK0⟩ := hComps_ne
      have hlt : ∑ K ∈ Comps, (K.filter fun e => e ∈ allocEdges B \ allocEdges A).card <
          ∑ K ∈ Comps, (K.filter fun e => e ∈ allocEdges A \ allocEdges B).card :=
        Finset.sum_lt_sum (fun K hK => by have := hallA K hK; omega)
          ⟨K₀, hK0, by have := hallA K₀ hK0; omega⟩
      omega
    obtain ⟨KP, hKP_mem, hKP_bal⟩ := hex_A
    obtain ⟨KQ, hKQ_mem, hKQ_bal⟩ := hex_B
    have hKPQ_ne : KP ≠ KQ := fun hEq => by rw [hEq] at hKP_bal; omega
    have hKPQ_disj : Disjoint KP KQ := hComps_disj hKP_mem hKQ_mem hKPQ_ne
    obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 hKP_mem
    obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.1 hKQ_mem
    let P := fP e1 he1
    let Q := fP e2 he2
    have hP_odd : P.es.length % 2 = 1 := by have := heven_ex P; omega
    have hQ_odd : Q.es.length % 2 = 1 := by have := heven_ex Q; omega
    have hP_pos : 0 < P.es.length := List.length_pos_of_ne_nil P.hne
    have hQ_pos : 0 < Q.es.length := List.length_pos_of_ne_nil Q.hne
    obtain ⟨eP_a, hePa_mem, eP_g, hePg_mem, hPa_none, hPg_none, hP_ag, hP_gm, hPa_par, hPg_par⟩ :=
      P.odd_ends hP_odd
    obtain ⟨eQ_a, heQa_mem, eQ_g, heQg_mem, hQa_none, hQg_none, hQ_ag, hQ_gm, hQa_par, hQg_par⟩ :=
      Q.odd_ends hQ_odd
    have hP0_AB : P.es[0]'hP_pos ∈ allocEdges A \ allocEdges B := by
      rcases mem_symmDiffEdges_sdiff.1 (P.mem_sd _ (List.getElem_mem _)) with h | h
      · exact h
      · exfalso
        have hpb := (P.parity_balance.2 hP_odd).2 h
        simp only [compOf, dite_eq_left he1] at hKP_bal
        dsimp only [P] at hpb; omega
    have hQ0_BA : Q.es[0]'hQ_pos ∈ allocEdges B \ allocEdges A := by
      rcases mem_symmDiffEdges_sdiff.1 (Q.mem_sd _ (List.getElem_mem _)) with h | h
      · exfalso
        have hpb := (Q.parity_balance.2 hQ_odd).1 h
        simp only [compOf, dite_eq_left he2] at hKQ_bal
        dsimp only [Q] at hpb; omega
      · exact h
    have hQ0_nAB : Q.es[0]'hQ_pos ∉ allocEdges A \ allocEdges B := fun h =>
      (Finset.mem_sdiff.1 hQ0_BA).2 (Finset.mem_sdiff.1 h).1
    have hePa_AB : eP_a ∈ allocEdges A \ allocEdges B := hPa_par.2 hP0_AB
    have hePg_AB : eP_g ∈ allocEdges A \ allocEdges B := hPg_par.2 hP0_AB
    have heQa_BA : eQ_a ∈ allocEdges B \ allocEdges A := by
      rcases mem_symmDiffEdges_sdiff.1 (Q.mem_sd eQ_a heQa_mem) with h | h
      · exact absurd (hQa_par.1 h) hQ0_nAB
      · exact h
    have heQg_BA : eQ_g ∈ allocEdges B \ allocEdges A := by
      rcases mem_symmDiffEdges_sdiff.1 (Q.mem_sd eQ_g heQg_mem) with h | h
      · exact absurd (hQg_par.1 h) hQ0_nAB
      · exact h
    have ⟨hgP_A, hgP_nB⟩ := goodMate_none_of_mem_A hePg_AB hPg_none
    have ⟨hgQ_B, hgQ_nA⟩ := goodMate_none_of_mem_B heQg_BA hQg_none
    have hgPQ_ne : eP_g.2 ≠ eQ_g.2 := fun hEq => hgQ_nA (hEq ▸ hgP_A)
    have hdisj_PQ : Disjoint P.es.toFinset Q.es.toFinset := by
      simpa [compOf, dite_eq_left he1, dite_eq_left he2] using hKPQ_disj
    let K := P.es.toFinset ∪ Q.es.toFinset
    have hKne : K.Nonempty := ⟨eP_a, Finset.mem_union_left _ (List.mem_toFinset.2 hePa_mem)⟩
    have hKsub : K ⊆ symmDiffEdges A B := Finset.union_subset
      (fun e he => P.mem_sd e (List.mem_toFinset.1 he))
      (fun e he => Q.mem_sd e (List.mem_toFinset.1 he))
    have hgc : ∀ e ∈ K, ∀ e', goodMate A B e = some e' → e' ∈ K := by
      intro e he e' hm
      rcases Finset.mem_union.1 he with hP | hQ
      · exact Finset.mem_union_left _ (List.mem_toFinset.2
          (P.closed_altNext true (List.mem_toFinset.1 hP) (by rwa [altNext_true])))
      · exact Finset.mem_union_right _ (List.mem_toFinset.2
          (Q.closed_altNext true (List.mem_toFinset.1 hQ) (by rwa [altNext_true])))
    have hag_union :
        ∀ e ∈ K \ {eP_a, eQ_a}, ∃ e' ∈ K \ {eP_a, eQ_a}, agentMate A B e = some e' := by
      intro e he
      obtain ⟨heK, hnot2⟩ := Finset.mem_sdiff.1 he
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot2
      rcases Finset.mem_union.1 heK with hP | hQ
      · obtain ⟨e', he'P, hm⟩ := hP_ag e (Finset.mem_sdiff.2 ⟨hP, by simp [hnot2.1]⟩)
        obtain ⟨he'Pm, he'ne⟩ := Finset.mem_sdiff.1 he'P
        refine ⟨e', Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ he'Pm, ?_⟩, hm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by simpa using he'ne, fun hEq =>
          Finset.disjoint_left.1 hdisj_PQ he'Pm (hEq ▸ List.mem_toFinset.2 heQa_mem)⟩
      · obtain ⟨e', he'Q, hm⟩ := hQ_ag e (Finset.mem_sdiff.2 ⟨hQ, by simp [hnot2.2]⟩)
        obtain ⟨he'Qm, he'ne⟩ := Finset.mem_sdiff.1 he'Q
        refine ⟨e', Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ he'Qm, ?_⟩, hm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun hEq =>
          Finset.disjoint_right.1 hdisj_PQ he'Qm (hEq ▸ List.mem_toFinset.2 hePa_mem),
          by simpa using he'ne⟩
    obtain ⟨hij, hlt_i, hlt_j, huniqA, huniqB, hH, hAi, hAj, hAk, hBi, hBj, hBk, hdA, hdB⟩ :=
      toggle_two_agent_ends (W := W) (p := p) K eP_a eQ_a hKne hKsub hgc
        (Finset.mem_union_left _ (List.mem_toFinset.2 hePa_mem))
        (Finset.mem_union_right _ (List.mem_toFinset.2 heQa_mem))
        hePa_AB heQa_BA hPa_none hQa_none hag_union
    let A' := toggleEdges A K huniqA
    let B' := toggleEdges B K huniqB
    have hgm_mid : ∀ e ∈ K \ {eP_g, eQ_g}, ∃ e' ∈ K, goodMate A B e = some e' := by
      intro e he
      obtain ⟨heK, hnot2⟩ := Finset.mem_sdiff.1 he
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot2
      rcases Finset.mem_union.1 heK with hP | hQ
      · obtain ⟨e', he'P, hm⟩ := hP_gm e (Finset.mem_sdiff.2 ⟨hP, by simp [hnot2.1]⟩)
        exact ⟨e', Finset.mem_union_left _ (Finset.mem_sdiff.1 he'P).1, hm⟩
      · obtain ⟨e', he'Q, hm⟩ := hQ_gm e (Finset.mem_sdiff.2 ⟨hQ, by simp [hnot2.2]⟩)
        exact ⟨e', Finset.mem_union_right _ (Finset.mem_sdiff.1 he'Q).1, hm⟩
    have hA'_goods : A'.allocatedGoods = insert eQ_g.2 (A.allocatedGoods \ {eP_g.2}) := by
      ext g
      simp only [BundleAllocation.mem_allocatedGoods, ← mem_allocEdges, A', allocEdges_toggleEdges,
        Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hgQ : g = eQ_g.2
      · subst hgQ
        exact ⟨fun _ => Or.inl rfl, fun _ =>
          ⟨eQ_g.1, Or.inr ⟨Finset.mem_union_right _ (List.mem_toFinset.2 heQg_mem),
            (Finset.mem_sdiff.1 heQg_BA).2⟩⟩⟩
      · by_cases hgP : g = eP_g.2
        · subst hgP
          constructor
          · rintro ⟨a, ⟨haA, hanK⟩ | ⟨haK, hanA⟩⟩
            · have haEq : a = eP_g.1 := A.eq_of_mem_bundle (mem_allocEdges.1 haA)
                (mem_allocEdges.1 (Finset.mem_sdiff.1 hePg_AB).1)
              have hpair : (a, eP_g.2) = eP_g := Prod.ext haEq rfl
              rw [hpair] at hanK
              exact absurd (Finset.mem_union_left _ (List.mem_toFinset.2 hePg_mem)) hanK
            · rcases mem_symmDiffEdges_sdiff.1 (hKsub haK) with hA | hB
              · exact absurd (Finset.mem_sdiff.1 hA).1 hanA
              · exact absurd (BundleAllocation.mem_allocatedGoods.2
                  ⟨a, mem_allocEdges.1 (Finset.mem_sdiff.1 hB).1⟩) hgP_nB
          · rintro (hEq | ⟨_, hne⟩)
            · exact absurd hEq hgQ
            · exact absurd rfl hne
        · simp only [hgQ, hgP, false_or, not_false_eq_true, and_true]
          by_cases hgK : ∃ a, (a, g) ∈ K
          · obtain ⟨a, ha⟩ := hgK
            have ha_mid : (a, g) ∈ K \ {eP_g, eQ_g} := Finset.mem_sdiff.2 ⟨ha, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hgP (congrArg Prod.snd h), fun h => hgQ (congrArg Prod.snd h)⟩⟩
            obtain ⟨e', he'K, hm⟩ := hgm_mid (a, g) ha_mid
            obtain ⟨_, _, he'g, _, hpar⟩ := goodMate_mem_symmDiff hm
            have he'p : (e'.1, g) = e' := Prod.ext rfl he'g.symm
            rcases hpar with ⟨hA, hB⟩ | ⟨hB, hA⟩
            · exact ⟨fun _ => ⟨a, (Finset.mem_sdiff.1 hA).1⟩,
                fun _ => ⟨e'.1, Or.inr ⟨he'p.symm ▸ he'K, he'p.symm ▸ (Finset.mem_sdiff.1 hB).2⟩⟩⟩
            · exact ⟨fun _ => ⟨e'.1, he'p.symm ▸ (Finset.mem_sdiff.1 hA).1⟩,
                fun _ => ⟨a, Or.inr ⟨ha, (Finset.mem_sdiff.1 hB).2⟩⟩⟩
          · push Not at hgK
            exact ⟨fun ⟨a, h⟩ => h.elim (fun h1 => ⟨a, h1.1⟩) (fun h2 => absurd h2.1 (hgK a)),
              fun ⟨a, ha⟩ => ⟨a, Or.inl ⟨ha, hgK a⟩⟩⟩
    have hB'_goods : B'.allocatedGoods = insert eP_g.2 (B.allocatedGoods \ {eQ_g.2}) := by
      ext g
      simp only [BundleAllocation.mem_allocatedGoods, ← mem_allocEdges, B', allocEdges_toggleEdges,
        Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hgP : g = eP_g.2
      · subst hgP
        exact ⟨fun _ => Or.inl rfl, fun _ =>
          ⟨eP_g.1, Or.inr ⟨Finset.mem_union_left _ (List.mem_toFinset.2 hePg_mem),
            (Finset.mem_sdiff.1 hePg_AB).2⟩⟩⟩
      · by_cases hgQ : g = eQ_g.2
        · subst hgQ
          constructor
          · rintro ⟨a, ⟨haB, hanK⟩ | ⟨haK, hanB⟩⟩
            · have haEq : a = eQ_g.1 := B.eq_of_mem_bundle (mem_allocEdges.1 haB)
                (mem_allocEdges.1 (Finset.mem_sdiff.1 heQg_BA).1)
              have hpair : (a, eQ_g.2) = eQ_g := Prod.ext haEq rfl
              rw [hpair] at hanK
              exact absurd (Finset.mem_union_right _ (List.mem_toFinset.2 heQg_mem)) hanK
            · rcases mem_symmDiffEdges_sdiff.1 (hKsub haK) with hA | hB
              · exact absurd (BundleAllocation.mem_allocatedGoods.2
                  ⟨a, mem_allocEdges.1 (Finset.mem_sdiff.1 hA).1⟩) hgQ_nA
              · exact absurd (Finset.mem_sdiff.1 hB).1 hanB
          · rintro (hEq | ⟨_, hne⟩)
            · exact absurd hEq hgP
            · exact absurd rfl hne
        · simp only [hgP, hgQ, false_or, not_false_eq_true, and_true]
          by_cases hgK : ∃ a, (a, g) ∈ K
          · obtain ⟨a, ha⟩ := hgK
            have ha_mid : (a, g) ∈ K \ {eP_g, eQ_g} := Finset.mem_sdiff.2 ⟨ha, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hgP (congrArg Prod.snd h), fun h => hgQ (congrArg Prod.snd h)⟩⟩
            obtain ⟨e', he'K, hm⟩ := hgm_mid (a, g) ha_mid
            obtain ⟨_, _, he'g, _, hpar⟩ := goodMate_mem_symmDiff hm
            have he'p : (e'.1, g) = e' := Prod.ext rfl he'g.symm
            rcases hpar with ⟨hA, hB⟩ | ⟨hB, hA⟩
            · exact ⟨fun _ => ⟨e'.1, he'p.symm ▸ (Finset.mem_sdiff.1 hB).1⟩,
                fun _ => ⟨a, Or.inr ⟨ha, (Finset.mem_sdiff.1 hA).2⟩⟩⟩
            · exact ⟨fun _ => ⟨a, (Finset.mem_sdiff.1 hB).1⟩,
                fun _ => ⟨e'.1, Or.inr ⟨he'p.symm ▸ he'K, he'p.symm ▸ (Finset.mem_sdiff.1 hA).2⟩⟩⟩
          · push Not at hgK
            exact ⟨fun ⟨a, h⟩ => h.elim (fun h1 => ⟨a, h1.1⟩) (fun h2 => absurd h2.1 (hgK a)),
              fun ⟨a, ha⟩ => ⟨a, Or.inl ⟨ha, hgK a⟩⟩⟩
    have hA'_card : A'.allocatedGoods.card = A.allocatedGoods.card := by
      rw [hA'_goods, Finset.card_insert_of_notMem (fun h => hgQ_nA (Finset.mem_sdiff.1 h).1),
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hgP_A), Finset.card_singleton]
      have := Finset.card_pos.2 ⟨eP_g.2, hgP_A⟩; omega
    have hB'_card : B'.allocatedGoods.card = B.allocatedGoods.card := by
      rw [hB'_goods, Finset.card_insert_of_notMem (fun h => hgP_nB (Finset.mem_sdiff.1 h).1),
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hgQ_B), Finset.card_singleton]
      have := Finset.card_pos.2 ⟨eQ_g.2, hgQ_B⟩; omega
    have hPw := trailVertices_walk P.b0 P.es P.hne P.linked
    have hQw := trailVertices_walk Q.b0 Q.es Q.hne Q.linked
    exact ⟨trailVertices P.b0 P.es P.hne, trailVertices Q.b0 Q.es Q.hne,
      eP_a.1, eQ_a.1, eP_g.2, eQ_g.2, P.toTwoAllocAltPath hcyc, Q.toTwoAllocAltPath hcyc,
      by rw [hPw.2.1]; exact hP_odd, by rw [hQw.2.1]; exact hQ_odd,
      by rw [hPw.2.1, hQw.2.1]; exact hdisj_PQ, hij, hgPQ_ne, hlt_i, hlt_j,
      hgP_A, hgP_nB, hgQ_B, hgQ_nA,
      A', B', hH, hA'_goods, hB'_goods, hA'_card, hB'_card,
      hAi, hAj, hAk, hBi, hBj, hBk, hdA, hdB⟩

/-- Specialization of `altDecomp_dichotomy` when `A` and `B` allocate the exact same set of goods
(`A.allocatedGoods = B.allocatedGoods`, used in Theorem 8 `binaryNSW`): every good in `A ⊕ B` has
degree `0` or `2`, so only an alternating cycle or an even agent-to-agent alternating path can
occur. -/
theorem altDecomp_same_goods {R : Type*} [CommRing R] [LinearOrder R]
    {W : AdditiveValuation n m R} {p : R}
    {A B : BundleAllocation n m} (hne : A ≠ B)
    (hgoods : A.allocatedGoods = B.allocatedGoods) :
    (∃ cyc : List (Fin n ⊕ Fin m), IsTwoAllocAltCycle A B cyc ∧
      ∃ B' : BundleAllocation n m,
        (IsHeavyOnly W p A → IsHeavyOnly W p B → IsHeavyOnly W p B') ∧
        B'.allocatedGoods = B.allocatedGoods ∧
        (∀ i : Fin n, (B'.bundle i).card = (B.bundle i).card) ∧
        allocDist A B' < allocDist A B) ∨
    (∃ vs : List (Fin n ⊕ Fin m), ∃ i j : Fin n,
      IsTwoAllocAltPath A B vs ∧
      (walkEdges vs).length % 2 = 0 ∧
      vs.head? = some (Sum.inl i) ∧ vs.getLast? = some (Sum.inl j) ∧
      (∃ e, (walkEdges vs).head? = some e ∧ e ∈ allocEdges A \ allocEdges B) ∧
      i ≠ j ∧ (B.bundle i).card < (A.bundle i).card ∧ (A.bundle j).card < (B.bundle j).card ∧
      (∃ A' B' : BundleAllocation n m,
        (IsHeavyOnly W p A → IsHeavyOnly W p B → IsHeavyOnly W p A' ∧ IsHeavyOnly W p B') ∧
        A'.allocatedGoods = A.allocatedGoods ∧ B'.allocatedGoods = B.allocatedGoods ∧
        (A'.bundle i).card + 1 = (A.bundle i).card ∧
        (A'.bundle j).card = (A.bundle j).card + 1 ∧
        (∀ k, k ≠ i → k ≠ j → (A'.bundle k).card = (A.bundle k).card) ∧
        (B'.bundle i).card = (B.bundle i).card + 1 ∧
        (B'.bundle j).card + 1 = (B.bundle j).card ∧
        (∀ k, k ≠ i → k ≠ j → (B'.bundle k).card = (B.bundle k).card) ∧
        allocDist A' B < allocDist A B ∧ allocDist A B' < allocDist A B)) := by
  have hcard : A.allocatedGoods.card = B.allocatedGoods.card := congrArg Finset.card hgoods
  rcases altDecomp_dichotomy (W := W) (p := p) hne hcard with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exfalso
    obtain ⟨_, _, _, ⟨_, _, ⟨hgA, hgB⟩ | ⟨hgB, hgA⟩⟩, _⟩ := h2
    · exact hgB (hgoods ▸ hgA)
    · exact hgA (hgoods.symm ▸ hgB)
  · exact Or.inr h3
  · exfalso
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgPA, hgPnB, _⟩ := h4
    exact hgPnB (hgoods ▸ hgPA)

end Dichotomy

end Papers.arxiv_2106_14816
