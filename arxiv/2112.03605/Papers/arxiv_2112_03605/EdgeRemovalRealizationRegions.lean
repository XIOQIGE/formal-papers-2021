module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Devillers, Ronny Tredup, "Some
   Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues",
   arXiv:2112.03605, https://arxiv.org/abs/2112.03605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03605.EdgeRemovalRealizationCore

/-!
# Section 3.1 Forward Regions: `lem:edge_removal_hs_implies_essp_and_ssp`

Constructs the explicit family of regions (`R_0`–`R_5`, gadget indicators, and event-gadget
regions) proving that any sub-LTS of `erDetLTS` deleting `{f(r, 0) --var(r)--> f(r, 1) | r ∈ Z}`
for a hitting set `Z` satisfies both SSP and ESSP, yielding **Lemma 4
(`lem:edge_removal_hs_implies_essp_and_ssp`)** and reused directly in Section 5.1.

## Main results

* `er_subLTS_hasSSP_and_hasESSP`: unified forward SSP + ESSP separation for Sections 3.1 and 5.1.
* `edge_removal_hs_implies_essp_and_ssp`: **Lemma `lem:edge_removal_hs_implies_essp_and_ssp`**.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Finset
/-- Helper handling the intra-gadget ESSA `(var r, t(i, j, k))` when `r ∈ Ps[i]` via explicit
regions `R_1`–`R_5`. -/
private lemma er_essp_var_in_T {H : HittingSetSystem} (hH : H.Hittable)
    (hbd : ∀ P ∈ paddedHSSets H, 2 ≤ P.length ∧ ∀ x ∈ P, x < H.numElements + 1)
    {Z : Finset ℕ} (hZ : H.IsHittingSet Z)
    {B : SubLTS (erDetLTS H.numElements (paddedHSSets H) hbd)}
    (hsub : ∀ s e s', B.HasEdge s e s' →
      (erDetLTS H.numElements (paddedHSSets H) hbd).HasEdge s e s')
    (hNoFx : ∀ r : Fin H.numElements, r.1 ∈ Z → ¬ B.HasEdge (.f r 0) (.var r) (.f r 1))
    (hHasT : ∀ (i : Fin (paddedHSSets H).length) (j : Fin (H.numElements + 1)) (k : ℕ)
      (hk : k < (paddedHSSets H)[i.1].length + 1),
      B.HasEdge (.t i j ⟨k, by omega⟩) (erStepEvent hbd i k hk) (.t i j ⟨k + 1, by omega⟩))
    (r : Fin H.numElements) (he : EREvent.var r ∈ B.events)
    (i : Fin (paddedHSSets H).length) (j : Fin (H.numElements + 1))
    (k : Fin ((paddedHSSets H)[i.1].length + 2)) (hs : ERState.t i j k ∈ B.states)
    (hno : B.delta (.t i j k) (.var r) = none) (hr_in : r.1 ∈ (paddedHSSets H)[i.1]) :
    ∃ R : Region B.toDetLTS, R.sup ⟨.t i j k, hs⟩ < R.con ⟨.var r, he⟩ := by
  classical
  let n := H.numElements
  let Ps := paddedHSSets H
-- `r` occurs in `T_{i,j}`! Find its unique index `ℓ < m_i` in `Ps[i.1]`.
  obtain ⟨l, hl, hl_eq⟩ := List.getElem_of_mem hr_in
  have hPprops := paddedHSSets_props hH (List.getElem_mem i.2)
  have hmi : 2 ≤ Ps[i.1].length := hPprops.1
  let mi := Ps[i.1].length
  have hstep_l : erStepEvent hbd i l (by omega) = .var r := by
    simp only [erStepEvent_eq_dite, erElemEvent_eq_dite, hl, ↓reduceDIte, hl_eq, r.2]
  by_cases hl0 : l = 0
  · -- **Subcase B**: `r = X_{i_0}` (occurs at `k = 0` and `k = mi`).
    subst hl0
    have hstep_mi : erStepEvent hbd i mi (by dsimp only [mi, Ps]; omega) = .var r := by
      dsimp only [n, Ps, mi] at hl hl_eq ⊢
      simp only [erStepEvent_eq_dite, erElemEvent_eq_dite, lt_irrefl, ↓reduceDIte, hl_eq, r.2]
    have hk_ne0 : k.1 ≠ 0 := by
      intro hk0
      have htr := hHasT i j 0 (by dsimp only [Ps] at hmi; omega)
      rw [hstep_l] at htr
      have hkeq : (⟨0, by dsimp only [Ps] at hmi; omega⟩ : Fin (Ps[i.1].length + 2)) = k :=
        Fin.ext hk0.symm
      rw [hkeq] at htr
      simp [SubLTS.hasEdge_iff, hno] at htr
    have hk_nemi : k.1 ≠ mi := by
      intro hkm
      have htr := hHasT i j mi (by dsimp only [mi, Ps]; omega)
      rw [hstep_mi] at htr
      have hkeq : (⟨mi, by dsimp only [mi, Ps]; omega⟩ : Fin (Ps[i.1].length + 2)) = k :=
        Fin.ext hkm.symm
      rw [hkeq] at htr
      simp [SubLTS.hasEdge_iff, hno] at htr
    have hstep_iff : ∀ (k' : ℕ) (hk' : k' < mi + 1),
        erStepEvent hbd i k' hk' = .var r ↔ k' = 0 ∨ k' = mi := by
      intro k' hk'
      constructor
      · intro heq
        by_cases hlt : k' < mi
        · left
          dsimp only [n, Ps, mi] at hlt hl hl_eq heq ⊢
          simp only [erStepEvent_eq_dite, erElemEvent_eq_dite, hlt, ↓reduceDIte] at heq
          by_cases hlt_n : (paddedHSSets H)[i.1][k']'hlt < H.numElements
          · simp only [hlt_n, ↓reduceDIte] at heq
            have heq' : (paddedHSSets H)[i.1][k']'hlt = r.1 :=
              congrArg Fin.val (EREvent.var.inj heq)
            exact (List.Nodup.getElem_inj_iff hPprops.2.1).mp (heq'.trans hl_eq.symm)
          · simp only [hlt_n, ↓reduceDIte] at heq; cases heq
        · right; omega
      · rintro (rfl | rfl)
        · exact hstep_l
        · exact hstep_mi
    by_cases hrZ : r.1 ∈ Z
    · -- **Case B1 (`X_{i_0} ∈ Z`)**: Region `R_5`!
      let con5 : EREvent n Ps → ℕ := fun ev => if ev = .var r then mi - 1 else 0
      let pro5 : EREvent n Ps → ℕ := fun ev => if ev = .var r then 0 else 1
      let Big5 : ℕ := (n + 2) * mi + mi
      let R5 : Region B.toDetLTS := mkERRegion hsub 0
        (fun i' j' k' =>
          if i' = i ∧ j' = j then
            if k' = 0 then mi - 1 else if k' ≤ mi then k' - 1 else 0
          else walkSup hbd con5 pro5 i' Big5 k')
        (fun _ b => b.1) (fun _ b => b.1) con5 pro5
        (fun i' j' k' hk' _ => by
          by_cases hij : i' = i ∧ j' = j
          · obtain ⟨rfl, rfl⟩ := And.imp Eq.symm Eq.symm hij
            simp only [and_self, ↓reduceIte]
            by_cases hk0 : k' = 0
            · subst hk0; simp [hstep_l, con5, pro5, show 1 ≤ mi by omega]
            · by_cases hkm : k' = mi
              · subst hkm; simp [hstep_mi, con5, pro5, hk0]
              · have hne : erStepEvent hbd i k' hk' ≠ .var r := fun h =>
                  (hstep_iff k' hk').mp h |>.elim hk0 hkm
                simp only [con5, pro5, hne, ↓reduceIte]
                have hlt : k' < mi := by dsimp only [mi, Ps] at *; omega
                have hle1 : k' ≤ mi := by omega
                have hle2 : k' + 1 ≤ mi := by omega
                simp only [hk0, ↓reduceIte, hle1, hle2, Nat.add_eq_zero_iff, one_ne_zero,
                  and_false]
                omega
          · simp only [hij, ↓reduceIte, walkSup_succ, hk', ↓reduceDIte, and_true]
            have hle : Big5 - k' * mi ≤ walkSup hbd con5 pro5 i' Big5 k' :=
              walkSup_ge_sub (C := mi) (fun ev => by
                simp only [con5]; split_ifs <;> omega) i' Big5 k'
            have hPs'_le : Ps[i'.1].length ≤ n + 1 := by
              have hsub' : Ps[i'.1].toFinset ⊆ Finset.range (n + 1) := fun x hx =>
                Finset.mem_range.mpr
                  ((hbd _ (List.getElem_mem i'.2)).2 x (List.mem_toFinset.mp hx))
              have hnd' := (paddedHSSets_props hH (List.getElem_mem i'.2)).2.1
              rw [← List.toFinset_card_of_nodup hnd']
              simpa using Finset.card_le_card hsub'
            have hkmul : k' * mi ≤ (n + 2) * mi :=
              Nat.mul_le_mul_right mi (by dsimp only [n, Ps] at *; omega)
            have hcon_le : con5 (erStepEvent hbd i' k' hk') ≤ mi := by
              simp only [con5]; split_ifs <;> omega
            omega)
        (fun r' htr => by
          dsimp only [con5, pro5]
          split_ifs with h
          · exact absurd (EREvent.var.inj h ▸ htr) (hNoFx r hrZ)
          · simp)
        (fun _ _ _ => ⟨by simp [con5], by simp [con5, pro5]⟩)
        (fun _ _ => ⟨by simp [con5], by simp [con5, pro5]⟩)
        (fun _ _ _ => ⟨by simp [con5], by simp [con5, pro5]⟩)
      refine ⟨R5, ?_⟩
      simp only [R5, mkERRegion_sup, mkERRegion_con, and_self, ↓reduceIte, con5, hk_ne0]
      split_ifs with hkle
      · omega
      · omega
    · -- **Case B2 (`X_{i_0} ∉ Z`)**: find `1 ≤ q < mi` with `Ps[i.1][q] ∈ Z`!
      have hex_q : ∃ q : ℕ, ∃ hq : q < mi, 1 ≤ q ∧ Ps[i.1][q]'hq ∈ Z := by
        have hi_len : i.1 < H.sets.length := by
          have := i.2; simpa [Ps, paddedHSSets_eq_map, cleanHSSets_eq_map] using this
        obtain ⟨x, hxZ, hxM⟩ := hZ.2 H.sets[i.1] (List.getElem_mem hi_len)
        have hxlt : x < n := hZ.1 x hxZ
        have hx_clean : x ∈ ((List.range n).filter fun y => H.sets[i.1].contains y) :=
          (mem_cleanHSSets_iff H _ x).mpr ⟨hxlt, hxM⟩
        have hx_P : x ∈ Ps[i.1] := by
          have hPs_eq : Ps[i.1] = padSingletonSet n
              ((List.range n).filter fun y => H.sets[i.1].contains y) := by
            simp only [Ps, paddedHSSets_eq_map, cleanHSSets_eq_map, List.getElem_map, n]
          rw [hPs_eq, padSingletonSet_eq_ite]
          split_ifs
          · exact List.mem_append_left _ hx_clean
          · exact hx_clean
        obtain ⟨q, hq, hq_eq⟩ := List.getElem_of_mem hx_P
        have hq_ne0 : q ≠ 0 := by
          rintro rfl
          rw [hl_eq] at hq_eq
          exact hrZ (hq_eq ▸ hxZ)
        exact ⟨q, hq, by omega, hq_eq.symm ▸ hxZ⟩
      obtain ⟨q, hq, hq1, hqZ⟩ := hex_q
      have hq_lt_n : Ps[i.1][q]'hq < n := hZ.1 _ hqZ
      let rq : Fin n := ⟨Ps[i.1][q]'hq, hq_lt_n⟩
      have hstep_q : erStepEvent hbd i q (by dsimp only [mi, Ps] at hq; omega) = .var rq := by
        dsimp only [n, Ps, mi, rq] at hq hq_lt_n ⊢
        simp only [erStepEvent_eq_dite, erElemEvent_eq_dite, hq, hq_lt_n, ↓reduceDIte]
      have hrq_ne_r : rq ≠ r := fun h => hrZ (h ▸ hqZ)
      have hstep_q_iff : ∀ (k' : ℕ) (hk' : k' < mi + 1),
          erStepEvent hbd i k' hk' = .var rq ↔ k' = q := by
        intro k' hk'
        constructor
        · intro heq
          by_cases hlt : k' < mi
          · dsimp only [n, Ps, mi] at hlt hq heq ⊢
            simp only [erStepEvent_eq_dite, erElemEvent_eq_dite, hlt, ↓reduceDIte] at heq
            by_cases hlt_n : (paddedHSSets H)[i.1][k']'hlt < H.numElements
            · simp only [hlt_n, ↓reduceDIte] at heq
              have heq' : (paddedHSSets H)[i.1][k']'hlt = (paddedHSSets H)[i.1][q]'hq :=
                congrArg Fin.val (EREvent.var.inj heq)
              exact (List.Nodup.getElem_inj_iff hPprops.2.1).mp heq'
            · simp only [hlt_n, ↓reduceDIte] at heq; cases heq
          · dsimp only [n, Ps, mi] at hlt hl hl_eq heq ⊢
            simp only [erStepEvent_eq_dite, erElemEvent_eq_dite, hlt, ↓reduceDIte] at heq
            have h0n := hPprops.2.2.2.1 (by omega)
            simp only [h0n, ↓reduceDIte] at heq
            have heq' : (paddedHSSets H)[i.1][0]'(by omega) = rq.1 :=
              congrArg Fin.val (EREvent.var.inj heq)
            exact absurd (Fin.ext (hl_eq.symm.trans heq')) hrq_ne_r.symm
        · rintro rfl; exact hstep_q
      by_cases hk_case : k.1 ≤ q ∨ k.1 = mi + 1
      · -- **Region `R_1`**: solves `(X_{i_0}, t_k)` for `1 ≤ k ≤ q` and `k = mi + 1`!
        let con1 : EREvent n Ps → ℕ := fun ev =>
          if ev = .var r then q else if ev = .var rq then 0 else 1
        let pro1 : EREvent n Ps → ℕ := fun ev =>
          if ev = .var r then q - 1 else if ev = .var rq then mi - 1 else 0
        let Big1 : ℕ := (n + 2) * q + q
        let R1 : Region B.toDetLTS := mkERRegion hsub 0
          (fun i' j' k' =>
            if i' = i ∧ j' = j then
              if k' ≤ q then q - k' else mi + q - k'
            else walkSup hbd con1 pro1 i' Big1 k')
          (fun _ b => q - b.1) (fun _ b => q - b.1) con1 pro1
          (fun i' j' k' hk' _ => by
            by_cases hij : i' = i ∧ j' = j
            · obtain ⟨rfl, rfl⟩ := And.imp Eq.symm Eq.symm hij
              simp only [and_self, ↓reduceIte]
              by_cases hk0 : k' = 0
              · subst hk0; simp [hstep_l, con1, pro1, show 1 ≤ q by omega]
              · by_cases hkm : k' = mi
                · subst hkm
                  simp only [hstep_mi, con1, pro1, ↓reduceIte,
                    show ¬ mi ≤ q by omega, show ¬ mi + 1 ≤ q by omega]
                  omega
                · by_cases hkq : k' = q
                  · rcases hkq.symm with rfl
                    have hne_r : (EREvent.var rq : EREvent n Ps) ≠ EREvent.var r := by
                      intro h; exact hrq_ne_r (EREvent.var.inj h)
                    simp only [hstep_q, con1, pro1, hne_r, ↓reduceIte, le_refl,
                      show ¬ q + 1 ≤ q by omega]
                    omega
                  · have hne_r : erStepEvent hbd i k' hk' ≠ .var r := fun h =>
                      (hstep_iff k' hk').mp h |>.elim hk0 hkm
                    have hne_q : erStepEvent hbd i k' hk' ≠ .var rq := fun h =>
                      hkq ((hstep_q_iff k' hk').mp h)
                    simp only [con1, pro1, hne_r, hne_q, ↓reduceIte]
                    by_cases hkle : k' ≤ q
                    · have hltq : k' + 1 ≤ q := by omega
                      simp only [hkle, hltq, ↓reduceIte]; omega
                    · have hgtq : ¬ k' + 1 ≤ q := by omega
                      simp only [hkle, hgtq, ↓reduceIte]; dsimp only [mi, Ps] at *; omega
            · simp only [hij, ↓reduceIte, walkSup_succ, hk', ↓reduceDIte, and_true]
              have hle : Big1 - k' * q ≤ walkSup hbd con1 pro1 i' Big1 k' :=
                walkSup_ge_sub (C := q) (fun ev => by
                  simp only [con1]; split_ifs <;> omega) i' Big1 k'
              have hPs'_le : Ps[i'.1].length ≤ n + 1 := by
                have hsub' : Ps[i'.1].toFinset ⊆ Finset.range (n + 1) := fun x hx =>
                  Finset.mem_range.mpr
                    ((hbd _ (List.getElem_mem i'.2)).2 x (List.mem_toFinset.mp hx))
                have hnd' := (paddedHSSets_props hH (List.getElem_mem i'.2)).2.1
                rw [← List.toFinset_card_of_nodup hnd']
                simpa using Finset.card_le_card hsub'
              have hkmul : k' * q ≤ (n + 2) * q :=
                Nat.mul_le_mul_right q (by dsimp only [n, Ps] at *; omega)
              have hcon_le : con1 (erStepEvent hbd i' k' hk') ≤ q := by
                simp only [con1]; split_ifs <;> omega
              omega)
          (fun r' htr => by
            dsimp only [con1, pro1]
            split_ifs with h1 h2
            · simp
            · exact absurd (EREvent.var.inj h2 ▸ htr) (hNoFx rq hqZ)
            · simp; omega)
          (fun _ _ _ => by simp [con1, pro1]; omega)
          (fun _ _ => by simp [con1, pro1]; omega)
          (fun _ _ _ => by simp [con1, pro1]; omega)
        refine ⟨R1, ?_⟩
        simp only [R1, mkERRegion_sup, mkERRegion_con, and_self, ↓reduceIte, con1]
        rcases hk_case with hle | heq
        · simp only [hle, ↓reduceIte]; omega
        · simp only [heq, show ¬ mi + 1 ≤ q by omega, ↓reduceIte]; omega
      · -- **Region `R_2`**: solves `(X_{i_0}, t_k)` for `q + 1 ≤ k ≤ mi - 1`!
        have hk_lo : q + 1 ≤ k.1 := by omega
        have hk_hi : k.1 ≤ mi - 1 := by dsimp only [mi, Ps] at *; omega
        let d2 : ℕ := mi - q - 1
        have hd2_pos : 1 ≤ d2 := by omega
        let con2 : EREvent n Ps → ℕ := fun ev =>
          if ev = .var r then d2 else if ev = .var rq then mi - 1 else 0
        let pro2 : EREvent n Ps → ℕ := fun ev =>
          if ev = .var r then d2 + 1 else if ev = .var rq then 0 else 1
        let Big2 : ℕ := (n + 2) * mi + mi
        let R2 : Region B.toDetLTS := mkERRegion hsub 0
          (fun i' j' k' =>
            if i' = i ∧ j' = j then
              if k' ≤ q then d2 + k' else k' - (q + 1)
            else walkSup hbd con2 pro2 i' Big2 k')
          (fun _ b => d2 + b.1) (fun _ b => d2 + b.1) con2 pro2
          (fun i' j' k' hk' _ => by
            by_cases hij : i' = i ∧ j' = j
            · obtain ⟨rfl, rfl⟩ := And.imp Eq.symm Eq.symm hij
              simp only [and_self, ↓reduceIte]
              by_cases hk0 : k' = 0
              · subst hk0; simp [hstep_l, con2, pro2, show 1 ≤ q by omega]
              · by_cases hkm : k' = mi
                · subst hkm
                  simp only [hstep_mi, con2, pro2, ↓reduceIte,
                    show ¬ mi ≤ q by omega, show ¬ mi + 1 ≤ q by omega]
                  omega
                · by_cases hkq : k' = q
                  · rcases hkq.symm with rfl
                    have hne_r : (EREvent.var rq : EREvent n Ps) ≠ EREvent.var r := fun h =>
                      hrq_ne_r (EREvent.var.inj h)
                    simp only [hstep_q, con2, pro2, hne_r, ↓reduceIte, le_refl,
                      show ¬ q + 1 ≤ q by omega]
                    omega
                  · have hne_r : erStepEvent hbd i k' hk' ≠ .var r := fun h =>
                      (hstep_iff k' hk').mp h |>.elim hk0 hkm
                    have hne_q : erStepEvent hbd i k' hk' ≠ .var rq := fun h =>
                      hkq ((hstep_q_iff k' hk').mp h)
                    simp only [con2, pro2, hne_r, hne_q, ↓reduceIte]
                    by_cases hkle : k' ≤ q
                    · have hltq : k' + 1 ≤ q := by omega
                      simp only [hkle, hltq, ↓reduceIte]; omega
                    · have hgtq : ¬ k' + 1 ≤ q := by omega
                      simp only [hkle, hgtq, ↓reduceIte]; dsimp only [mi, Ps] at *; omega
            · simp only [hij, ↓reduceIte, walkSup_succ, hk', ↓reduceDIte, and_true]
              have hle : Big2 - k' * mi ≤ walkSup hbd con2 pro2 i' Big2 k' :=
                walkSup_ge_sub (C := mi) (fun ev => by
                  simp only [con2]; split_ifs <;> omega) i' Big2 k'
              have hPs'_le : Ps[i'.1].length ≤ n + 1 := by
                have hsub' : Ps[i'.1].toFinset ⊆ Finset.range (n + 1) := fun x hx =>
                  Finset.mem_range.mpr
                    ((hbd _ (List.getElem_mem i'.2)).2 x (List.mem_toFinset.mp hx))
                have hnd' := (paddedHSSets_props hH (List.getElem_mem i'.2)).2.1
                rw [← List.toFinset_card_of_nodup hnd']
                simpa using Finset.card_le_card hsub'
              have hkmul : k' * mi ≤ (n + 2) * mi :=
                Nat.mul_le_mul_right mi (by dsimp only [n, Ps] at *; omega)
              have hcon_le : con2 (erStepEvent hbd i' k' hk') ≤ mi := by
                simp only [con2]; split_ifs <;> omega
              omega)
          (fun r' htr => by
            dsimp only [con2, pro2]
            split_ifs with h1 h2
            · simp
            · exact absurd (EREvent.var.inj h2 ▸ htr) (hNoFx rq hqZ)
            · simp)
          (fun _ _ _ => by simp [con2, pro2])
          (fun _ _ => by simp [con2, pro2])
          (fun _ _ _ => by simp [con2, pro2])
        refine ⟨R2, ?_⟩
        simp only [R2, mkERRegion_sup, mkERRegion_con, and_self, ↓reduceIte, con2,
          show ¬ k.1 ≤ q by omega]
        omega
  · -- **Subcase A**: `1 ≤ l < mi`, so `var r` occurs ONLY at `k = l` in `T_{i,j}`!
    have hl1 : 1 ≤ l := by omega
    have hk_nel : k.1 ≠ l := by
      intro hkl
      have htr := hHasT i j l (by omega)
      rw [hstep_l] at htr
      have hkeq : (⟨l, by dsimp only [Ps]; omega⟩ : Fin (Ps[i.1].length + 2)) = k :=
        Fin.ext hkl.symm
      rw [hkeq] at htr
      simp [SubLTS.hasEdge_iff, hno] at htr
    have hstep_l_iff : ∀ (k' : ℕ) (hk' : k' < mi + 1),
        erStepEvent hbd i k' hk' = .var r ↔ k' = l := by
      intro k' hk'
      constructor
      · intro heq
        by_cases hlt : k' < mi
        · dsimp only [n, Ps, mi] at hlt hl hl_eq heq ⊢
          simp only [erStepEvent_eq_dite, erElemEvent_eq_dite, hlt, ↓reduceDIte] at heq
          by_cases hlt_n : (paddedHSSets H)[i.1][k']'hlt < H.numElements
          · simp only [hlt_n, ↓reduceDIte] at heq
            have heq' : (paddedHSSets H)[i.1][k']'hlt = r.1 :=
              congrArg Fin.val (EREvent.var.inj heq)
            exact (List.Nodup.getElem_inj_iff hPprops.2.1).mp (heq'.trans hl_eq.symm)
          · simp only [hlt_n, ↓reduceDIte] at heq; cases heq
        · dsimp only [n, Ps, mi] at hlt hl hl_eq heq ⊢
          simp only [erStepEvent_eq_dite, erElemEvent_eq_dite, hlt, ↓reduceDIte] at heq
          have h0n := hPprops.2.2.2.1 (by omega)
          simp only [h0n, ↓reduceDIte] at heq
          have heq' : (paddedHSSets H)[i.1][0]'(by omega) = r.1 :=
            congrArg Fin.val (EREvent.var.inj heq)
          have h0l := (List.Nodup.getElem_inj_iff hPprops.2.1).mp (heq'.trans hl_eq.symm)
          omega
      · rintro rfl; exact hstep_l
    by_cases hkl : k.1 < l
    · -- **Region `R_3`**: solves `(X_{i_l}, t_k)` for `k < l`!
      let R3 : Region B.toDetLTS := mkERRegion hsub 0
        (fun i' j' k' => if i' = i ∧ j' = j then k' else l + k')
        (fun _ b => l + b.1) (fun _ b => l + b.1)
        (fun ev => if ev = .var r then l else 0)
        (fun ev => if ev = .var r then l + 1 else 1)
        (fun i' j' k' hk' _ => by
          by_cases hij : i' = i ∧ j' = j
          · obtain ⟨rfl, rfl⟩ := And.imp Eq.symm Eq.symm hij
            by_cases hev : erStepEvent hbd i k' hk' = .var r
            · have hk'l := (hstep_l_iff k' hk').mp hev
              subst hk'l; simp [hev]
            · simp [hev]
          · by_cases hev : erStepEvent hbd i' k' hk' = .var r <;> simp [hij, hev] <;> omega)
        (fun _ _ => by split_ifs <;> simp)
        (fun _ _ _ => ⟨by simp, by simp⟩)
        (fun _ _ => ⟨by simp, by simp⟩)
        (fun _ _ _ => ⟨by simp, by simp⟩)
      refine ⟨R3, ?_⟩
      simp only [R3, mkERRegion_sup, mkERRegion_con, and_self, ↓reduceIte]; exact hkl
    · -- **Region `R_4`**: solves `(X_{i_l}, t_k)` for `k > l`!
      let R4 : Region B.toDetLTS := mkERRegion hsub 0
        (fun i' j' k' =>
          if i' = i ∧ j' = j then mi + 1 - k' else (mi + 1) + (Ps[i'.1].length + 1) - k')
        (fun _ b => mi + 1 - b.1) (fun _ b => mi + 1 - b.1)
        (fun ev => if ev = .var r then mi + 1 - l else 1)
        (fun ev => if ev = .var r then mi - l else 0)
        (fun i' j' k' hk' _ => by
          by_cases hij : i' = i ∧ j' = j
          · obtain ⟨rfl, rfl⟩ := And.imp Eq.symm Eq.symm hij
            by_cases hev : erStepEvent hbd i k' hk' = .var r
            · have hk'l := (hstep_l_iff k' hk').mp hev
              subst hk'l; simp only [and_self, ↓reduceIte, hev]; dsimp only [mi, Ps] at *; omega
            · simp only [and_self, ↓reduceIte, hev]; dsimp only [mi, Ps] at *; omega
          · by_cases hev : erStepEvent hbd i' k' hk' = .var r <;>
              simp only [hij, ↓reduceIte, hev] <;> dsimp only [mi, Ps] at * <;> omega)
        (fun _ _ => by split_ifs <;> simp; dsimp only [mi, Ps] at *; omega)
        (fun _ _ _ => by simp)
        (fun _ _ => by simp)
        (fun _ _ _ => by simp)
      refine ⟨R4, ?_⟩
      simp only [R4, mkERRegion_sup, mkERRegion_con, and_self, ↓reduceIte]
      dsimp only [mi, Ps] at *; omega

/-- Unified forward separation proof for Section 3.1 (edge removal) AND Section 5.1 (state
removal): ANY sub-LTS `B` of `erDetLTS` such that:
1. every edge of `B` is an edge of `erDetLTS`,
2. every `T_{i,j}` and `Fy_c` edge is intact in `B`,
3. for every `r ∈ Z`, `f(r, 0) --var(r)--> f(r, 1)` is NOT in `B`,
4. for every `r ∉ Z`, `f(r, 0) --var(r)--> f(r, 1)` and all `f(r, 0) --a(h)--> f(r, 1)` ARE in `B`,
5. every `u(i,j)`, `v(r)`, `vy(c)` edge from `init` is in `B`,
has BOTH the SSP and the ESSP! -/
theorem er_subLTS_hasSSP_and_hasESSP {H : HittingSetSystem} (hH : H.Hittable)
    (hbd : ∀ P ∈ paddedHSSets H, 2 ≤ P.length ∧ ∀ x ∈ P, x < H.numElements + 1)
    {Z : Finset ℕ} (hZ : H.IsHittingSet Z)
    {B : SubLTS (erDetLTS H.numElements (paddedHSSets H) hbd)}
    (hsub : ∀ s e s', B.HasEdge s e s' →
      (erDetLTS H.numElements (paddedHSSets H) hbd).HasEdge s e s')
    (hNoFx : ∀ r : Fin H.numElements, r.1 ∈ Z → ¬ B.HasEdge (.f r 0) (.var r) (.f r 1))
    (hHasFx : ∀ r : Fin H.numElements, r.1 ∉ Z → B.HasEdge (.f r 0) (.var r) (.f r 1))
    (hHasT : ∀ (i : Fin (paddedHSSets H).length) (j : Fin (H.numElements + 1)) (k : ℕ)
      (hk : k < (paddedHSSets H)[i.1].length + 1),
      B.HasEdge (.t i j ⟨k, by omega⟩) (erStepEvent hbd i k hk) (.t i j ⟨k + 1, by omega⟩))
    (hHasFy : ∀ c : Fin (H.numElements + 1), B.HasEdge (.fy c 0) .dummyY (.fy c 1))
    (hHasFya : ∀ c h : Fin (H.numElements + 1), B.HasEdge (.fy c 0) (.a h) (.fy c 1))
    (hHasInitU : ∀ i j, B.HasEdge .init (.u i j) (.t i j ⟨0, by omega⟩))
    (hHasInitV : ∀ r, B.HasEdge .init (.v r) (.f r 0))
    (hHasInitVy : ∀ c, B.HasEdge .init (.vy c) (.fy c 0))
    (hHasFa_of_f1 : ∀ (r : Fin H.numElements) (h : Fin (H.numElements + 1)),
      ERState.f r 1 ∈ B.states → B.HasEdge (.f r 0) (.a h) (.f r 1)) :
    B.toDetLTS.HasSSP ∧ B.toDetLTS.HasESSP := by
  classical
  let n := H.numElements
  let Ps := paddedHSSets H
  -- Helper: check `erStepEvent` is never `.u`/`.v`/`.vy`/`.a`.
  have hstep_ne_a : ∀ i k hk h, erStepEvent hbd i k hk ≠ EREvent.a h := by
    intro i k hk h; simp only [erStepEvent_eq_dite, erElemEvent_eq_dite]; split_ifs <;> simp
  -- Region `R_0`: decreases by `1` on every internal edge; separates all states within each gadget
  -- and solves all ESSAs at `f(r, 1)` and `fy(c, 1)`.
  let R0 : Region B.toDetLTS := mkERRegion hsub 0
    (fun i _ k => (paddedHSSets H)[i.1].length + 1 - k)
    (fun _ b => 1 - b.1)
    (fun _ b => 1 - b.1)
    (fun _ => 1) (fun _ => 0)
    (fun i _ k hk _ => ⟨by omega, by omega⟩)
    (fun _ _ => ⟨by simp, by simp⟩)
    (fun _ _ _ => ⟨by simp, by simp⟩)
    (fun _ _ => ⟨by simp, by simp⟩)
    (fun _ _ _ => ⟨by simp, by simp⟩)
  -- Region `R_init`: `sup(init) = 1`, `0` elsewhere; separates `init` from every other state
  -- and solves `(u/v/vy, s)` for every `s ≠ init`.
  let Rinit : Region B.toDetLTS := mkERRegion hsub 1
    (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => 0) (fun _ => 0)
    (fun _ _ _ _ _ => ⟨le_rfl, rfl⟩)
    (fun _ _ => ⟨le_rfl, rfl⟩) (fun _ _ _ => ⟨le_rfl, rfl⟩)
    (fun _ _ => ⟨le_rfl, rfl⟩) (fun _ _ _ => ⟨le_rfl, rfl⟩)
  -- Gadget indicator regions for separating distinct gadgets.
  let RgadT (i0 : Fin Ps.length) (j0 : Fin (n + 1)) : Region B.toDetLTS := mkERRegion hsub 0
    (fun i j _ => if i = i0 ∧ j = j0 then 1 else 0)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ _ _ _ => ⟨Nat.zero_le _, by simp⟩)
    (fun _ _ => ⟨le_rfl, rfl⟩) (fun _ _ _ => ⟨le_rfl, rfl⟩)
    (fun _ _ => ⟨le_rfl, rfl⟩) (fun _ _ _ => ⟨le_rfl, rfl⟩)
  let RgadF (r0 : Fin n) : Region B.toDetLTS := mkERRegion hsub 0
    (fun _ _ _ => 0)
    (fun r _ => if r = r0 then 1 else 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ _ _ _ => ⟨le_rfl, rfl⟩)
    (fun _ _ => ⟨Nat.zero_le _, by simp⟩) (fun _ _ _ => ⟨Nat.zero_le _, by simp⟩)
    (fun _ _ => ⟨le_rfl, rfl⟩) (fun _ _ _ => ⟨le_rfl, rfl⟩)
  let RgadFy (c0 : Fin (n + 1)) : Region B.toDetLTS := mkERRegion hsub 0
    (fun _ _ _ => 0) (fun _ _ => 0)
    (fun c _ => if c = c0 then 1 else 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ _ _ _ => ⟨le_rfl, rfl⟩)
    (fun _ _ => ⟨le_rfl, rfl⟩) (fun _ _ _ => ⟨le_rfl, rfl⟩)
    (fun _ _ => ⟨Nat.zero_le _, by simp⟩) (fun _ _ _ => ⟨Nat.zero_le _, by simp⟩)
  -- Proof of **SSP**:
  have hSSP : B.toDetLTS.HasSSP := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hne
    have hne' : s₁ ≠ s₂ := fun h => hne (Subtype.ext h)
    cases s₁ with
    | init =>
      refine ⟨Rinit, ?_⟩
      cases s₂ <;> simp [Rinit, mkERRegion_sup] at hne' ⊢
    | t i₁ j₁ k₁ =>
      cases s₂ with
      | init => exact ⟨Rinit, by simp [Rinit, mkERRegion_sup]⟩
      | t i₂ j₂ k₂ =>
        by_cases hij : i₁ = i₂ ∧ j₁ = j₂
        · obtain ⟨rfl, rfl⟩ := And.imp Eq.symm Eq.symm hij
          have hk : k₁.1 ≠ k₂.1 := fun h => hne' (by congr 1; exact Fin.ext h)
          have hk1 := k₁.2; have hk2 := k₂.2
          refine ⟨R0, ?_⟩
          simp only [R0, mkERRegion_sup]; omega
        · refine ⟨RgadT i₁ j₁, ?_⟩
          have hij' : ¬ (i₂ = i₁ ∧ j₂ = j₁) := fun ⟨h1, h2⟩ => hij ⟨h1.symm, h2.symm⟩
          simp [RgadT, mkERRegion_sup, hij']
      | _ => exact ⟨RgadT i₁ j₁, by simp [RgadT, mkERRegion_sup]⟩
    | f r₁ b₁ =>
      cases s₂ with
      | init => exact ⟨Rinit, by simp [Rinit, mkERRegion_sup]⟩
      | f r₂ b₂ =>
        by_cases hr : r₁ = r₂
        · subst hr
          have hb : b₁.1 ≠ b₂.1 := fun h => hne' (by congr 1; exact Fin.ext h)
          refine ⟨R0, ?_⟩
          simp only [R0, mkERRegion_sup]; omega
        · exact ⟨RgadF r₁, by simp [RgadF, mkERRegion_sup, Ne.symm hr]⟩
      | _ => exact ⟨RgadF r₁, by simp [RgadF, mkERRegion_sup]⟩
    | fy c₁ b₁ =>
      cases s₂ with
      | init => exact ⟨Rinit, by simp [Rinit, mkERRegion_sup]⟩
      | fy c₂ b₂ =>
        by_cases hc : c₁ = c₂
        · subst hc
          have hb : b₁.1 ≠ b₂.1 := fun h => hne' (by congr 1; exact Fin.ext h)
          refine ⟨R0, ?_⟩
          simp only [R0, mkERRegion_sup]; omega
        · exact ⟨RgadFy c₁, by simp [RgadFy, mkERRegion_sup, Ne.symm hc]⟩
      | _ => exact ⟨RgadFy c₁, by simp [RgadFy, mkERRegion_sup]⟩
  -- Proof of **ESSP**:
  refine ⟨hSSP, ?_⟩
  rintro ⟨e, he⟩ ⟨s, hs⟩ hno
  rw [SubLTS.toDetLTS_notOccurs_iff] at hno
  -- Helper: event-gadget region `R_ev` with `sup = 1` on every gadget where `e` can occur in `B`,
  -- `0` elsewhere, and `(con, pro) = (1, 1)` on `e`, `(0, 0)` on other internal events.
  have solve_ev_cross : ∀ (e0 : EREvent n Ps) (he0 : e0 ∈ B.events)
      (hT_ind : Fin Ps.length → Bool) (hF_ind : Fin n → Bool) (hFy_ind : Fin (n + 1) → Bool),
      (∀ i (_ : Fin (n + 1)) k hk, erStepEvent hbd i k hk = e0 → hT_ind i = true) →
      (∀ r, B.HasEdge (.f r 0) e0 (.f r 1) → hF_ind r = true) →
      (∀ c, B.HasEdge (.fy c 0) e0 (.fy c 1) → hFy_ind c = true) →
      (match e0 with | .u _ _ | .v _ | .vy _ => False | _ => True) →
      (match s with
        | .init => True
        | .t i _ _ => hT_ind i = false
        | .f r _ => hF_ind r = false
        | .fy c _ => hFy_ind c = false) →
      ∃ R : Region B.toDetLTS, R.sup ⟨s, hs⟩ < R.con ⟨e0, he0⟩ := by
    intro e0 he0 hTi hFi hFyi hT_ok hF_ok hFy_ok hnot_root hs_zero
    let R : Region B.toDetLTS := mkERRegion hsub 0
      (fun i _ _ => if hTi i then 1 else 0)
      (fun r _ => if hFi r then 1 else 0)
      (fun c _ => if hFyi c then 1 else 0)
      (fun ev => if ev = e0 then 1 else 0) (fun ev => if ev = e0 then 1 else 0)
      (fun i j k hk _ => by
        by_cases h : erStepEvent hbd i k hk = e0
        · simp [h, hT_ok i j k hk h]
        · simp [h])
      (fun r htr => by
        by_cases h : EREvent.var r = e0
        · subst h; simp [hF_ok r htr]
        · simp [h])
      (fun r h htr => by
        by_cases heq : EREvent.a h = e0
        · subst heq; simp [hF_ok r htr]
        · simp [heq])
      (fun c htr => by
        by_cases h : EREvent.dummyY = e0
        · subst h; simp [hFy_ok c htr]
        · simp [h])
      (fun c h htr => by
        by_cases heq : EREvent.a h = e0
        · subst heq; simp [hFy_ok c htr]
        · simp [heq])
    refine ⟨R, ?_⟩
    have hcon : R.con ⟨e0, he0⟩ = 1 := by
      cases e0 <;> simp [R, mkERRegion_con] at hnot_root ⊢
    rw [hcon]
    cases s with
    | init => simp [R, mkERRegion_sup]
    | t i _ _ => simp [R, mkERRegion_sup, hs_zero]
    | f r _ => simp [R, mkERRegion_sup, hs_zero]
    | fy c _ => simp [R, mkERRegion_sup, hs_zero]
  cases e with
  | u i j =>
    cases s with
    | init => exact absurd (hHasInitU i j) (by simp [SubLTS.hasEdge_iff, hno])
    | _ => exact ⟨Rinit, by simp [Rinit, mkERRegion_sup, mkERRegion_con]⟩
  | v r =>
    cases s with
    | init => exact absurd (hHasInitV r) (by simp [SubLTS.hasEdge_iff, hno])
    | _ => exact ⟨Rinit, by simp [Rinit, mkERRegion_sup, mkERRegion_con]⟩
  | vy c =>
    cases s with
    | init => exact absurd (hHasInitVy c) (by simp [SubLTS.hasEdge_iff, hno])
    | _ => exact ⟨Rinit, by simp [Rinit, mkERRegion_sup, mkERRegion_con]⟩
  | a h =>
    cases s with
    | init =>
      exact solve_ev_cross (.a h) he (fun _ => false) (fun _ => true) (fun _ => true)
        (fun i _ k hk heq => absurd heq (hstep_ne_a i k hk h))
        (fun _ _ => rfl) (fun _ _ => rfl) trivial trivial
    | t i j k =>
      exact solve_ev_cross (.a h) he (fun _ => false) (fun _ => true) (fun _ => true)
        (fun i' _ k' hk' heq => absurd heq (hstep_ne_a i' k' hk' h))
        (fun _ _ => rfl) (fun _ _ => rfl) trivial rfl
    | f r b =>
      rcases b with ⟨b, hb⟩; interval_cases b
      · -- `a h` doesn't occur at `f r 0` → `f r 1 ∉ B.states`, so no edge leaves `f r 0`!
        have hnot_f1 : ERState.f r 1 ∉ B.states := fun hf1 => by
          have htr : B.delta (.f r ⟨0, hb⟩) (.a h) = some (.f r 1) := hHasFa_of_f1 r h hf1
          rw [hno] at htr; cases htr
        exact solve_ev_cross (.a h) he (fun _ => false)
          (fun r' => decide (r' ≠ r)) (fun _ => true)
          (fun i' _ k' hk' heq => absurd heq (hstep_ne_a i' k' hk' h))
          (fun r' htr => by
            simp only [decide_eq_true_eq]
            rintro rfl
            exact hnot_f1 (B.delta_mem _ _ _ htr).2.2)
          (fun _ _ => rfl) trivial (by simp)
      · exact ⟨R0, by simp [R0, mkERRegion_sup, mkERRegion_con]⟩
    | fy c b =>
      rcases b with ⟨b, hb⟩; interval_cases b
      · have htr : B.delta (.fy c ⟨0, hb⟩) (.a h) = some (.fy c 1) := hHasFya c h
        rw [hno] at htr; cases htr
      · exact ⟨R0, by simp [R0, mkERRegion_sup, mkERRegion_con]⟩
  | dummyY =>
    have hdy_T_ok : ∀ i' (_ : Fin (n + 1)) k' hk',
        erStepEvent hbd i' k' hk' = .dummyY → decide (n ∈ Ps[i'.1]) = true := by
      intro i' _ k' hk' heq
      rw [erStepEvent_eq_dite] at heq
      simp only [erElemEvent_eq_dite] at heq
      by_cases h1 : k' < (paddedHSSets H)[i'.1].length
      · simp only [h1, ↓reduceDIte] at heq
        by_cases h2 : (paddedHSSets H)[i'.1][k']'h1 < H.numElements
        · simp only [h2, ↓reduceDIte] at heq; cases heq
        · have hlt := (hbd _ (List.getElem_mem i'.2)).2 _ (List.getElem_mem h1)
          have heqn : (paddedHSSets H)[i'.1][k']'h1 = H.numElements := by omega
          exact decide_eq_true (by dsimp only [n, Ps]; rw [← heqn]; exact List.getElem_mem h1)
      · simp only [h1, ↓reduceDIte] at heq
        have h0lt := (paddedHSSets_props hH (List.getElem_mem i'.2)).2.2.2.1
          (by have := (hbd _ (List.getElem_mem i'.2)).1; omega)
        simp only [h0lt, ↓reduceDIte] at heq; cases heq
    cases s with
    | init =>
      exact solve_ev_cross .dummyY he (fun i => decide (n ∈ Ps[i.1])) (fun _ => false)
        (fun _ => true) hdy_T_ok
        (fun r htr => by
          have := hsub _ _ _ htr; simp [DetLTS.hasEdge_iff, erDetLTS_delta_f] at this)
        (fun _ _ => rfl) trivial trivial
    | f r b =>
      exact solve_ev_cross .dummyY he (fun i => decide (n ∈ Ps[i.1])) (fun _ => false)
        (fun _ => true) hdy_T_ok
        (fun r' htr => by
          have := hsub _ _ _ htr; simp [DetLTS.hasEdge_iff, erDetLTS_delta_f] at this)
        (fun _ _ => rfl) trivial rfl
    | fy c b =>
      rcases b with ⟨b, hb⟩; interval_cases b
      · have htr : B.delta (.fy c ⟨0, hb⟩) .dummyY = some (.fy c 1) := hHasFy c
        rw [hno] at htr; cases htr
      · exact ⟨R0, by simp [R0, mkERRegion_sup, mkERRegion_con]⟩
    | t i j k =>
      by_cases hn_in : n ∈ Ps[i.1]
      · -- `n ∈ Ps[i.1]` means `Ps[i.1] = [x0, n]`, so `dummyY` occurs at `k = 1`!
        obtain ⟨l, hl, hl_eq⟩ := List.getElem_of_mem hn_in
        have hPprops := paddedHSSets_props hH (List.getElem_mem i.2)
        have ⟨hl1, hlen2⟩ := hPprops.2.2.2.2 l hl hl_eq
        subst hl1
        have hstep1 : erStepEvent hbd i 1 (by omega) = .dummyY := by
          dsimp only [n, Ps] at hl hl_eq ⊢
          simp only [erStepEvent_eq_dite, erElemEvent_eq_dite, hl, ↓reduceDIte, hl_eq, lt_irrefl]
        have hk_ne1 : k.1 ≠ 1 := by
          intro hk1
          have htr := hHasT i j 1 (by omega)
          rw [hstep1] at htr
          have hkeq : (⟨1, by dsimp only [Ps]; omega⟩ : Fin (Ps[i.1].length + 2)) = k :=
            Fin.ext hk1.symm
          rw [hkeq] at htr
          simp [SubLTS.hasEdge_iff, hno] at htr
        have hdy_eq1 : ∀ (k' : ℕ) (hk' : k' < (paddedHSSets H)[i.1].length + 1),
            erStepEvent hbd i k' hk' = .dummyY → k' = 1 := by
          intro k' hk' hdy
          rw [erStepEvent_eq_dite] at hdy
          simp only [erElemEvent_eq_dite] at hdy
          by_cases h1 : k' < (paddedHSSets H)[i.1].length
          · simp only [h1, ↓reduceDIte] at hdy
            by_cases h2 : (paddedHSSets H)[i.1][k']'h1 < H.numElements
            · simp only [h2, ↓reduceDIte] at hdy; cases hdy
            · have hlt := hPprops.2.2.1 _ (List.getElem_mem h1)
              exact (hPprops.2.2.2.2 k' h1 (by omega)).1
          · simp only [h1, ↓reduceDIte] at hdy
            have h0lt := hPprops.2.2.2.1 (by omega)
            simp only [h0lt, ↓reduceDIte] at hdy; cases hdy
        by_cases hk0 : k.1 < 1
        · -- `k = 0`: use Region `R_3` with `ℓ = 1`!
          let R3 : Region B.toDetLTS := mkERRegion hsub 0
            (fun i' j' k' => if i' = i ∧ j' = j then k' else 1 + k')
            (fun _ b => 1 + b.1) (fun _ b => 1 + b.1)
            (fun ev => if ev = .dummyY then 1 else 0)
            (fun ev => if ev = .dummyY then 2 else 1)
            (fun i' j' k' hk' _ => by
              by_cases hij : i' = i ∧ j' = j
              · obtain ⟨rfl, rfl⟩ := And.imp Eq.symm Eq.symm hij
                by_cases hdy : erStepEvent hbd i k' hk' = .dummyY
                · have hk'1 := hdy_eq1 k' hk' hdy
                  subst hk'1; simp [hdy]
                · simp [hdy]
              · by_cases hdy : erStepEvent hbd i' k' hk' = .dummyY <;> simp [hij, hdy] <;> omega)
            (fun _ _ => ⟨by simp, by simp⟩)
            (fun _ _ _ => ⟨by simp, by simp⟩)
            (fun _ _ => ⟨by simp, by simp⟩)
            (fun _ _ _ => ⟨by simp, by simp⟩)
          refine ⟨R3, ?_⟩
          simp only [R3, mkERRegion_sup, mkERRegion_con, and_self, ↓reduceIte]; omega
        · -- `k > 1`: use Region `R_4` with `ℓ = 1`, `m_i = 2` (`con = 2, pro = 1`)!
          let R4 : Region B.toDetLTS := mkERRegion hsub 0
            (fun i' j' k' => if i' = i ∧ j' = j then 3 - k' else 3 + (Ps[i'.1].length + 1) - k')
            (fun _ b => 3 - b.1) (fun _ b => 3 - b.1)
            (fun ev => if ev = .dummyY then 2 else 1)
            (fun ev => if ev = .dummyY then 1 else 0)
            (fun i' j' k' hk' _ => by
              by_cases hij : i' = i ∧ j' = j
              · obtain ⟨rfl, rfl⟩ := And.imp Eq.symm Eq.symm hij
                by_cases hdy : erStepEvent hbd i k' hk' = .dummyY
                · have hk'1 := hdy_eq1 k' hk' hdy
                  subst hk'1; simp [hdy]
                · simp only [and_self, ↓reduceIte, hdy]; omega
              · by_cases hdy : erStepEvent hbd i' k' hk' = .dummyY <;>
                  simp only [hij, ↓reduceIte, hdy] <;> dsimp only [Ps] at * <;> omega)
            (fun _ _ => ⟨by simp, by simp⟩)
            (fun _ _ _ => ⟨by simp, by simp⟩)
            (fun _ _ => ⟨by simp, by simp⟩)
            (fun _ _ _ => ⟨by simp, by simp⟩)
          refine ⟨R4, ?_⟩
          simp only [R4, mkERRegion_sup, mkERRegion_con, and_self, ↓reduceIte]; omega
      · exact solve_ev_cross .dummyY he (fun i' => decide (n ∈ Ps[i'.1])) (fun _ => false)
          (fun _ => true) hdy_T_ok
          (fun r' htr => by
            have := hsub _ _ _ htr; simp [DetLTS.hasEdge_iff, erDetLTS_delta_f] at this)
          (fun _ _ => rfl) trivial (by simp [hn_in])
  | var r =>
    have hvar_T_ok : ∀ i' (_ : Fin (n + 1)) k' hk',
        erStepEvent hbd i' k' hk' = .var r → decide (r.1 ∈ Ps[i'.1]) = true := by
      intro i' _ k' hk' heq
      rw [erStepEvent_eq_dite] at heq
      simp only [erElemEvent_eq_dite] at heq
      by_cases h1 : k' < (paddedHSSets H)[i'.1].length
      · simp only [h1, ↓reduceDIte] at heq
        by_cases h2 : (paddedHSSets H)[i'.1][k']'h1 < H.numElements
        · simp only [h2, ↓reduceDIte, EREvent.var.injEq] at heq
          exact decide_eq_true (by
            dsimp only [Ps]; rw [← congrArg Fin.val heq]; exact List.getElem_mem h1)
        · simp only [h2, ↓reduceDIte] at heq; cases heq
      · simp only [h1, ↓reduceDIte] at heq
        have h0lt := (paddedHSSets_props hH (List.getElem_mem i'.2)).2.2.2.1
          (by have := (hbd _ (List.getElem_mem i'.2)).1; omega)
        simp only [h0lt, ↓reduceDIte, EREvent.var.injEq] at heq
        exact decide_eq_true (by
          dsimp only [Ps]; rw [← congrArg Fin.val heq]
          exact List.getElem_mem (by have := (hbd _ (List.getElem_mem i'.2)).1; omega))
    cases s with
    | init =>
      exact solve_ev_cross (.var r) he (fun i' => decide (r.1 ∈ Ps[i'.1]))
        (fun r' => decide (r' = r ∧ r.1 ∉ Z)) (fun _ => false) hvar_T_ok
        (fun r' htr => by
          have hA := hsub _ _ _ htr
          simp only [DetLTS.hasEdge_iff, erDetLTS_delta_f, Fin.val_zero, ↓reduceIte] at hA
          split_ifs at hA with hr'
          subst hr'
          exact decide_eq_true ⟨rfl, fun hrZ => hNoFx r hrZ htr⟩)
        (fun c htr => by
          have := hsub _ _ _ htr; simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy] at this)
        trivial trivial
    | fy c b =>
      exact solve_ev_cross (.var r) he (fun i' => decide (r.1 ∈ Ps[i'.1]))
        (fun r' => decide (r' = r ∧ r.1 ∉ Z)) (fun _ => false) hvar_T_ok
        (fun r' htr => by
          have hA := hsub _ _ _ htr
          simp only [DetLTS.hasEdge_iff, erDetLTS_delta_f, Fin.val_zero, ↓reduceIte] at hA
          split_ifs at hA with hr'
          subst hr'
          exact decide_eq_true ⟨rfl, fun hrZ => hNoFx r hrZ htr⟩)
        (fun c' htr => by
          have := hsub _ _ _ htr; simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy] at this)
        trivial rfl
    | f r' b =>
      rcases b with ⟨b, hb⟩; interval_cases b
      · by_cases hrr : r' = r ∧ r.1 ∉ Z
        · obtain ⟨hr', hr_notZ⟩ := hrr; rcases hr'.symm with rfl
          have htr : B.delta (.f r ⟨0, hb⟩) (.var r) = some (.f r 1) := hHasFx r hr_notZ
          rw [hno] at htr; cases htr
        · exact solve_ev_cross (.var r) he (fun i' => decide (r.1 ∈ Ps[i'.1]))
            (fun r'' => decide (r'' = r ∧ r.1 ∉ Z)) (fun _ => false) hvar_T_ok
            (fun r'' htr => by
              have hA := hsub _ _ _ htr
              simp only [DetLTS.hasEdge_iff, erDetLTS_delta_f, Fin.val_zero, ↓reduceIte] at hA
              split_ifs at hA with hr''
              subst hr''
              exact decide_eq_true ⟨rfl, fun hrZ => hNoFx r hrZ htr⟩)
            (fun c' htr => by
              have := hsub _ _ _ htr; simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy] at this)
            trivial (by simp [hrr])
      · exact ⟨R0, by simp [R0, mkERRegion_sup, mkERRegion_con]⟩
    | t i j k =>
      by_cases hr_in : r.1 ∈ Ps[i.1]
      · exact er_essp_var_in_T hH hbd hZ hsub hNoFx hHasT r he i j k hs hno hr_in
      · exact solve_ev_cross (.var r) he (fun i' => decide (r.1 ∈ Ps[i'.1]))
          (fun r' => decide (r' = r ∧ r.1 ∉ Z)) (fun _ => false) hvar_T_ok
          (fun r' htr => by
            have hA := hsub _ _ _ htr
            simp only [DetLTS.hasEdge_iff, erDetLTS_delta_f, Fin.val_zero, ↓reduceIte] at hA
            split_ifs at hA with hr'
            subst hr'
            exact decide_eq_true ⟨rfl, fun hrZ => hNoFx r hrZ htr⟩)
          (fun c' htr => by
            have := hsub _ _ _ htr; simp [DetLTS.hasEdge_iff, erDetLTS_delta_fy] at this)
          trivial (by simp [hr_in])

/-- **Lemma 4 (`lem:edge_removal_hs_implies_essp_and_ssp`)**: From any hitting set `Z` of `H`,
removing the `|Z|` edges `{f_{r,0} -X_r-> f_{r,1} | r ∈ Z}` yields a reachable edge removal of
`erDetLTS` with both the SSP and the ESSP. -/
theorem edge_removal_hs_implies_essp_and_ssp {H : HittingSetSystem} (hH : H.Hittable)
    (hbd : ∀ P ∈ paddedHSSets H, 2 ≤ P.length ∧ ∀ x ∈ P, x < H.numElements + 1)
    {Z : Finset ℕ} (hZ : H.IsHittingSet Z) :
    ∃ B : SubLTS (erDetLTS H.numElements (paddedHSSets H) hbd),
      B.IsEdgeRemoval ∧ B.removedEdges.ncard = Z.card ∧
      B.toDetLTS.HasSSP ∧ B.toDetLTS.HasESSP := by
  classical
  let n := H.numElements
  let Ps := paddedHSSets H
  let B : SubLTS (erDetLTS n Ps hbd) :=
    { states := Set.univ
      events := Set.univ
      init_mem := trivial
      delta := fun s e =>
        match s, e with
        | .f r b, .var r' =>
          if b.1 = 0 ∧ r' = r ∧ r.1 ∈ Z then none else (erDetLTS n Ps hbd).delta s e
        | _, _ => (erDetLTS n Ps hbd).delta s e
      delta_mem := fun _ _ _ _ => ⟨trivial, trivial, trivial⟩ }
  have hsub : ∀ s e s', B.HasEdge s e s' → (erDetLTS n Ps hbd).HasEdge s e s' := by
    intro s e s' h
    simp only [SubLTS.hasEdge_iff, B] at h
    cases s <;> cases e <;> dsimp only at h
    all_goals try exact h
    split_ifs at h
    exact h
  have hreach : B.IsReachable := by
    rintro ⟨s, _⟩
    cases s with
    | init => exact ⟨[], B.toDetLTS.path_refl _⟩
    | f r b =>
      rcases b with ⟨b, hb⟩; interval_cases b
      · have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.v r, trivial⟩ ⟨.f r 0, trivial⟩ :=
          (SubLTS.toDetLTS_hasEdge_iff B ..).mpr (by simp [SubLTS.hasEdge_iff, B,
            erDetLTS_delta_init])
        exact ⟨[⟨.v r, trivial⟩], B.toDetLTS.path_single h1⟩
      · have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.v r, trivial⟩ ⟨.f r 0, trivial⟩ :=
          (SubLTS.toDetLTS_hasEdge_iff B ..).mpr (by simp [SubLTS.hasEdge_iff, B,
            erDetLTS_delta_init])
        have h2 : B.toDetLTS.HasEdge ⟨.f r 0, trivial⟩ ⟨.a 0, trivial⟩ ⟨.f r 1, trivial⟩ :=
          (SubLTS.toDetLTS_hasEdge_iff B ..).mpr (by simp [SubLTS.hasEdge_iff, B, erDetLTS_delta_f])
        exact ⟨[⟨.v r, trivial⟩, ⟨.a 0, trivial⟩],
          B.toDetLTS.path_cons h1 (B.toDetLTS.path_single h2)⟩
    | fy c b =>
      rcases b with ⟨b, hb⟩; interval_cases b
      · have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.vy c, trivial⟩ ⟨.fy c 0, trivial⟩ :=
          (SubLTS.toDetLTS_hasEdge_iff B ..).mpr (by simp [SubLTS.hasEdge_iff, B,
            erDetLTS_delta_init])
        exact ⟨[⟨.vy c, trivial⟩], B.toDetLTS.path_single h1⟩
      · have h1 : B.toDetLTS.HasEdge ⟨.init, trivial⟩ ⟨.vy c, trivial⟩ ⟨.fy c 0, trivial⟩ :=
          (SubLTS.toDetLTS_hasEdge_iff B ..).mpr (by simp [SubLTS.hasEdge_iff, B,
            erDetLTS_delta_init])
        have h2 : B.toDetLTS.HasEdge ⟨.fy c 0, trivial⟩ ⟨.a 0, trivial⟩ ⟨.fy c 1, trivial⟩ :=
          (SubLTS.toDetLTS_hasEdge_iff B ..).mpr (by simp [SubLTS.hasEdge_iff, B,
            erDetLTS_delta_fy])
        exact ⟨[⟨.vy c, trivial⟩, ⟨.a 0, trivial⟩],
          B.toDetLTS.path_cons h1 (B.toDetLTS.path_single h2)⟩
    | t i j k =>
      suffices ∀ (k : ℕ) (hk : k < Ps[i.1].length + 2),
          ∃ w, B.toDetLTS.Path B.toDetLTS.init w ⟨.t i j ⟨k, hk⟩, trivial⟩ from this k.1 k.2
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨[⟨.u i j, trivial⟩], B.toDetLTS.path_single (by
          rw [SubLTS.toDetLTS_init, SubLTS.toDetLTS_hasEdge_iff]
          change B.HasEdge .init (.u i j) (.t i j ⟨0, by omega⟩)
          simp [SubLTS.hasEdge_iff, B, erDetLTS_delta_init])⟩
      | succ k ih =>
        intro hk
        obtain ⟨w, hw⟩ := ih (by omega)
        have hk' : k < Ps[i.1].length + 1 := by omega
        have hstep : B.toDetLTS.HasEdge ⟨.t i j ⟨k, by omega⟩, trivial⟩
            ⟨erStepEvent hbd i k hk', trivial⟩ ⟨.t i j ⟨k + 1, hk⟩, trivial⟩ := by
          rw [SubLTS.toDetLTS_hasEdge_iff]
          simp only [SubLTS.hasEdge_iff, B, erDetLTS_delta_t, hk', ↓reduceDIte, ↓reduceIte]
        exact ⟨w ++ [⟨erStepEvent hbd i k hk', trivial⟩],
          B.toDetLTS.path_comp hw (B.toDetLTS.path_single hstep)⟩
  have hrem_eq : B.removedEdges.ncard = Z.card := by
    let g : ℕ → ERState n Ps × EREvent n Ps × ERState n Ps := fun r =>
      if hr : r < n then (.f ⟨r, hr⟩ 0, .var ⟨r, hr⟩, .f ⟨r, hr⟩ 1)
      else (.init, .dummyY, .init)
    have himg : g '' (Z : Set ℕ) = B.removedEdges := by
      ext ⟨s, e, s'⟩
      simp only [Set.mem_image, Finset.mem_coe, SubLTS.mem_removedEdges_iff]
      constructor
      · rintro ⟨r, hrZ, heq⟩
        have hr : r < n := hZ.1 r hrZ
        simp only [g, hr, ↓reduceDIte, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [DetLTS.hasEdge_iff, erDetLTS_delta_f],
          by simp [SubLTS.hasEdge_iff, B, hrZ]⟩
      · rintro ⟨hA, hnotB⟩
        cases s with
        | f r b =>
          cases e with
          | var r' =>
            simp only [SubLTS.hasEdge_iff, B] at hnotB
            split_ifs at hnotB with hc
            · rcases hc with ⟨hb0, hr', hrZ⟩; rcases hr'.symm with rfl
              have hb : b = 0 := Fin.ext hb0
              subst hb
              simp only [DetLTS.hasEdge_iff, erDetLTS_delta_f, Fin.val_zero, ↓reduceIte,
                Option.some.injEq] at hA
              subst hA
              exact ⟨r.1, hrZ, by simp [g, r.2]⟩
            · exact absurd hA hnotB
          | _ => exact absurd hA hnotB
        | _ => exact absurd hA hnotB
    have hinj : Set.InjOn g (Z : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < n := hZ.1 r₁ (Finset.mem_coe.mp hr₁)
      have h2 : r₂ < n := hZ.1 r₂ (Finset.mem_coe.mp hr₂)
      simp only [g, h1, h2, ↓reduceDIte, Prod.mk.injEq, ERState.f.injEq, Fin.mk.injEq] at heq
      exact heq.1.1
    rw [← himg, hinj.ncard_image, Set.ncard_coe_finset]
  have hsep := er_subLTS_hasSSP_and_hasESSP hH hbd hZ hsub
    (fun r hrZ => by simp [SubLTS.hasEdge_iff, B, hrZ])
    (fun r hrnZ => by simp [SubLTS.hasEdge_iff, B, erDetLTS_delta_f, hrnZ])
    (fun i j k hk => by
      have hk' : k < Ps[i.1].length + 1 := hk
      simp only [SubLTS.hasEdge_iff, B, erDetLTS_delta_t, hk', ↓reduceDIte, ↓reduceIte])
    (fun c => by simp [SubLTS.hasEdge_iff, B, erDetLTS_delta_fy])
    (fun c h => by simp [SubLTS.hasEdge_iff, B, erDetLTS_delta_fy])
    (fun i j => by simp [SubLTS.hasEdge_iff, B, erDetLTS_delta_init])
    (fun r => by simp [SubLTS.hasEdge_iff, B, erDetLTS_delta_init])
    (fun c => by simp [SubLTS.hasEdge_iff, B, erDetLTS_delta_init])
    (fun r h _ => by simp [SubLTS.hasEdge_iff, B, erDetLTS_delta_f])
  exact ⟨B, ⟨hreach, hsub⟩, hrem_eq, hsep.1, hsep.2⟩


end Papers.arxiv_2112_03605
