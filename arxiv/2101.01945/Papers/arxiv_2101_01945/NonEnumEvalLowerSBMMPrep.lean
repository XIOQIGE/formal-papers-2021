module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.NonEnumEvalLowerSBMMPrepPasses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Passes 4–5 and Full Verification of `sbmmPrep`)

Completes the 5-pass linear-time Word-RAM verification of `sbmmPrep`, proving `sbmmPrep_pass4_spec`,
`sbmmPrep_pass5_spec`, and `sbmmPrep_spec` via `csrLists_eq_of_blocks`.
-/

namespace Papers.arxiv_2101_01945

public section

/-- Specification of Pass 4 (`forRange 4 (.reg 1) sbmmBody4` scattering `listA` edges). -/
private theorem sbmmPrep_pass4_spec (I : SBMMInst) (st3b : RAMState)
    (h3r0 : st3b.regs 0 = I.n) (h3r1 : st3b.regs 1 = I.listA.length)
    (h3r2 : st3b.regs 2 = I.listB.length) (h3r3 : st3b.regs 3 = (sbmmMap I).numV)
    (h3r10 : st3b.regs 10 = I.listA.length + I.listB.length)
    (h3r20 : ∀ r ≥ 20, st3b.regs r = 0)
    (h3m20 : ∀ x, st3b.mem 20 x = (sbmmMap I).id0 x)
    (h3m21 : ∀ x, st3b.mem 21 x = (sbmmMap I).id1 x)
    (h3m25 : ∀ u < (sbmmMap I).numV, st3b.mem 25 u = sbmmOffFn I u)
    (h3m12 : ∀ a, st3b.mem 12 a = 0) :
    let inp₁ := encodeSBMM I
    let mF := sbmmMap I
    let E := I.listA.length + I.listB.length
    let WB := max (I.n + 2) (4 * E + 30)
    ∃ st4 s4 m4,
      RAMProg.execFor 4 (sbmmBody4.exec inp₁) I.listA.length 0 st3b = (st4, s4, m4) ∧
      st4.regs 0 = I.n ∧ st4.regs 1 = I.listA.length ∧ st4.regs 2 = I.listB.length ∧
      st4.regs 3 = mF.numV ∧ st4.regs 10 = E ∧ (∀ r ≥ 20, st4.regs r = 0) ∧
      (∀ b, b ≠ 12 → b ≠ 25 → ∀ a, st4.mem b a = st3b.mem b a) ∧
      (∀ u < mF.numV,
        if mF.layer u = 0 then
          st4.mem 25 u = sbmmOffFn I u + (sbmmAdjNat I u).length ∧
          ∀ idx (hidx : idx < (sbmmAdjNat I u).length), st4.mem 12 (sbmmOffFn I u + idx) =
            (sbmmAdjNat I u)[idx]
        else st4.mem 25 u = sbmmOffFn I u) ∧
      (∀ a, (∀ u < mF.numV, ¬ (sbmmOffFn I u ≤ a ∧ a < st4.mem 25 u)) → st4.mem 12 a = 0) ∧
      s4 ≤ 23 * I.listA.length ∧ m4 ≤ max I.listA.length WB := by
  set inp₁ := encodeSBMM I; set mF := sbmmMap I; set n := I.n
  set lenA := I.listA.length; set lenB := I.listB.length; set E := lenA + lenB
  set WB := max (n + 2) (4 * E + 30)
  have hWB_n : n + 2 ≤ WB := le_max_left _ _
  have hWB_E : 4 * E + 30 ≤ WB := le_max_right _ _
  have hreads := encodeSBMM_reads I
  obtain ⟨hmF_wf, hmF_num, hmF_A, _⟩ := sbmmMap_spec I
  change mF.Wf n at hmF_wf; change mF.numV ≤ 2 * E at hmF_num
  change ∀ p ∈ I.listA, mF.id0 p.1.val ≠ 0 ∧ mF.id1 p.2.val ≠ 0 at hmF_A
  let offFn := sbmmOffFn I
  have hoff_le : ∀ u ≤ mF.numV, offFn u ≤ E := fun u hu ↦ sbmmOffFn_le I hu
  let prefA : ℕ → ℕ → List ℕ := fun t u ↦
    ((I.listA.take t).filter (fun p ↦ p.1.val = mF.orig u)).map (fun p ↦ mF.id1 p.2.val - 1)
  let Inv4 : ℕ → RAMState → Prop := fun t s ↦
    s.regs 0 = n ∧ s.regs 1 = lenA ∧ s.regs 2 = lenB ∧ s.regs 3 = mF.numV ∧ s.regs 10 = E ∧
    (∀ r ≥ 20, s.regs r = 0) ∧
    (∀ b, b ≠ 12 → b ≠ 25 → ∀ a, s.mem b a = st3b.mem b a) ∧
    (∀ u < mF.numV,
      if mF.layer u = 0 then
        s.mem 25 u = offFn u + (prefA t u).length ∧
        ∀ idx (hidx : idx < (prefA t u).length), s.mem 12 (offFn u + idx) = (prefA t u)[idx]
      else s.mem 25 u = offFn u) ∧
    (∀ a, (∀ u < mF.numV, ¬ (offFn u ≤ a ∧ a < s.mem 25 u)) → s.mem 12 a = 0)
  have hP4 := RAMProg.execFor_inv 4 (sbmmBody4.exec inp₁) lenA Inv4 (fun _ ↦ 22) WB
    (fun t ht s hs ↦ by
      rcases hs with ⟨r0, r1, r2, r3, r10, r20, hoth, hcur, hz12⟩
      set p := I.listA[t]
      have hread : inp₁.read 1 t = p.1.val ∧ inp₁.read 2 t = p.2.val := hreads.2.2.2.1 t ht
      have hpA : p ∈ I.listA := List.getElem_mem ht
      have h0ne : mF.id0 p.1.val ≠ 0 := (hmF_A p hpA).1
      have h1ne : mF.id1 p.2.val ≠ 0 := (hmF_A p hpA).2
      set u0 := mF.id0 p.1.val - 1; set w0 := mF.id1 p.2.val - 1
      have hu0_lt : u0 < mF.numV := by
        have hle : mF.id0 p.1.val ≤ mF.numV := hmF_wf.1 p.1.val; omega
      have hw0_lt : w0 < mF.numV := by
        have hle : mF.id1 p.2.val ≤ mF.numV := hmF_wf.2.1 p.2.val; omega
      have hu0_inv : mF.orig u0 = p.1.val ∧ mF.layer u0 = 0 := hmF_wf.2.2.2.2.2.1 p.1.val h0ne
      have hm20_p : s.mem 20 p.1.val = mF.id0 p.1.val := by
        rw [hoth 20 (by decide) (by decide) p.1.val, h3m20]
      have hm21_p : s.mem 21 p.2.val = mF.id1 p.2.val := by
        rw [hoth 21 (by decide) (by decide) p.2.val, h3m21]
      have hcu0 := hcur u0 hu0_lt; simp only [hu0_inv.2, ↓reduceIte] at hcu0
      have hlen_lt : (prefA t u0).length < (sbmmAdjNat I u0).length := by
        have htake : I.listA.take (t + 1) <+: I.listA := List.take_prefix _ _
        rcases htake with ⟨rest, hrest⟩
        have hadj : sbmmAdjNat I u0 =
            (I.listA.filter (fun q ↦ q.1.val = mF.orig u0)).map (fun q ↦ mF.id1 q.2.val - 1) := by
          dsimp only [sbmmAdjNat_eq]; rw [show sbmmMap I = mF from rfl]
          simp only [hu0_inv.2, ↓reduceIte]
        rw [hadj, ← hrest, List.take_succ_eq_append_getElem ht]
        simp only [prefA, hu0_inv.1, List.filter_append, List.filter_cons, List.filter_nil,
          List.map_append, List.length_append, List.length_map, show I.listA[t] = p from rfl,
          decide_true, ↓reduceIte, List.length_singleton]; omega
      have hpos_lt : offFn u0 + (prefA t u0).length < offFn (u0 + 1) := by
        simp only [offFn, sbmmOffFn_eq, Finset.sum_range_succ]; omega
      have hpos_E : offFn u0 + (prefA t u0).length < E :=
        lt_of_lt_of_le hpos_lt (hoff_le (u0 + 1) hu0_lt)
      dsimp [-ne_eq, sbmmBody4_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5),
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 7),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 8),
        RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 7),
        RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 9),
        RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
        hread.1, hread.2, hm20_p, hm21_p,
        show mF.id0 p.1.val - 1 = u0 from rfl, hcu0.1]
      refine ⟨⟨by simp [r0], by simp [r1], by simp [r2], by simp [r3], by simp [r10],
        fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 11 by omega, show r ≠ 9 by omega,
          show r ≠ 8 by omega, show r ≠ 7 by omega, show r ≠ 6 by omega,
          show r ≠ 5 by omega, show r ≠ 4 by omega, r20 r hr],
        fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hb2, hoth b hb1 hb2 a],
        fun u hu ↦ ?_, fun a ha ↦ ?_⟩, by omega, ?_⟩
      · have hpref_succ : ∀ u < mF.numV, mF.layer u = 0 →
            prefA (t + 1) u = if u = u0 then prefA t u ++ [w0] else prefA t u := by
          intro u hu hl0; dsimp only [prefA]
          rw [List.take_succ_eq_append_getElem ht, List.filter_append, List.filter_cons,
            List.filter_nil]
          by_cases hue : u = u0
          · subst hue; simp [hu0_inv.1, p, w0]
          · have hne : p.1.val ≠ mF.orig u := by
              intro ho
              rcases hmF_wf.2.2.2.2.2.2.2.2 u hu with ⟨_, hid⟩ | ⟨hl, _⟩ | ⟨hl, _⟩
              · rw [← ho] at hid; exact hue (by dsimp only [u0]; omega)
              · omega
              · omega
            simp [hue, p, hne]
        by_cases hl0 : mF.layer u = 0
        · simp only [hl0, ↓reduceIte]; rw [hpref_succ u hu hl0]
          have hcu := hcur u hu; simp only [hl0, ↓reduceIte] at hcu
          by_cases hue : u = u0
          · subst hue
            simp only [↓reduceIte, List.length_append, List.length_singleton,
              RAMState.setMem_eq, eq_self, true_and, show ((12 : ℕ) = 25) = False by decide,
              false_and]
            refine ⟨by omega, fun idx hidx ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
            · rw [List.getElem_append_left hlt]
              simp only [show offFn u0 + idx ≠ offFn u0 + (prefA t u0).length by omega, ↓reduceIte]
              exact hcu.2 idx hlt
            · simp [w0]
          · simp only [hue, ↓reduceIte, RAMState.setMem_eq,
              show ((25 : ℕ) = 12) = False by decide, show ((12 : ℕ) = 25) = False by decide,
              false_and, eq_self, true_and]
            refine ⟨hcu.1, fun idx hidx ↦ ?_⟩
            have hdisj : offFn u + idx ≠ offFn u0 + (prefA t u0).length := by
              have hlt_u : offFn u + idx < offFn (u + 1) := by
                have : idx < (sbmmAdjNat I u).length := by
                  have htake : I.listA.take t <+: I.listA := List.take_prefix _ _
                  rcases htake with ⟨rest, hrest⟩
                  have hadj : sbmmAdjNat I u =
                      (I.listA.filter (fun q ↦ q.1.val = mF.orig u)).map
                        (fun q ↦ mF.id1 q.2.val - 1) := by
                    dsimp only [sbmmAdjNat_eq]; rw [show sbmmMap I = mF from rfl]
                    simp only [hl0, ↓reduceIte]
                  rw [hadj, ← hrest, List.filter_append, List.map_append, List.length_append]
                  dsimp only [prefA] at hidx; omega
                simp only [offFn, sbmmOffFn_eq, Finset.sum_range_succ]; omega
              have hmono_off : ∀ a b, a ≤ b → offFn a ≤ offFn b := fun a b hab ↦
                Finset.sum_le_sum_of_subset (Finset.range_mono hab)
              rcases lt_or_gt_of_ne hue with hlt | hgt
              · have := hmono_off (u + 1) u0 (by omega); omega
              · have := hmono_off (u0 + 1) u (by omega); omega
            simp only [hdisj, ↓reduceIte]; exact hcu.2 idx hidx
        · simp only [hl0, ↓reduceIte]
          have hne : u ≠ u0 := fun heq ↦ hl0 (heq ▸ hu0_inv.2)
          have hcu := hcur u hu; simp only [hl0, ↓reduceIte] at hcu
          simp [RAMState.setMem_eq, hne, hcu]
      · simp only [RAMState.setMem_eq, show ((12 : ℕ) = 25) = False by decide, false_and,
          ↓reduceIte, eq_self, true_and]
        have hne : a ≠ offFn u0 + (prefA t u0).length := by
          intro heq
          have := ha u0 hu0_lt
          simp only [RAMState.setMem_eq, eq_self, true_and, ↓reduceIte] at this
          exact this ⟨by omega, by omega⟩
        simp only [hne, ↓reduceIte]
        refine hz12 a fun u hu ⟨h1, h2⟩ ↦ ha u hu ⟨h1, ?_⟩
        by_cases hue : u = u0
        · subst hue; simp only [RAMState.setMem_eq, eq_self, true_and, ↓reduceIte]; omega
        · simp only [RAMState.setMem_eq, eq_self, true_and, hue, ↓reduceIte]; exact h2
      · have hle0 : mF.id0 p.1.val ≤ mF.numV := hmF_wf.1 p.1.val
        have hle1 : mF.id1 p.2.val ≤ mF.numV := hmF_wf.2.1 p.2.val
        have : p.1.val < n := p.1.isLt; have : p.2.val < n := p.2.isLt
        repeat' first | apply max_le | omega)
    st3b ⟨h3r0, h3r1, h3r2, h3r3, h3r10, h3r20, fun _ _ _ _ ↦ rfl,
      fun u hu ↦ by
        split_ifs
        · exact ⟨by simp [prefA, List.take_zero, h3m25 u hu, offFn],
            fun _ h ↦ by simp [prefA] at h⟩
        · exact h3m25 u hu,
      fun a _ ↦ h3m12 a⟩
  rcases hp4 : RAMProg.execFor 4 (sbmmBody4.exec inp₁) lenA 0 st3b with ⟨st4, s4, m4⟩
  rw [hp4] at hP4; dsimp only at hP4
  rcases hP4 with ⟨⟨h4r0, h4r1, h4r2, h4r3, h4r10, h4r20, h4oth, h4cur, h4z12⟩, hs4, hm4⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs4
  refine ⟨st4, s4, m4, hp4, h4r0, h4r1, h4r2, h4r3, h4r10, h4r20, h4oth, fun u hu ↦ ?_, h4z12,
    by omega, hm4⟩
  have hcu := h4cur u hu
  by_cases hl0 : mF.layer u = 0
  · simp only [hl0, ↓reduceIte] at hcu ⊢
    have hEq : prefA lenA u = sbmmAdjNat I u := by
      dsimp only [prefA, sbmmAdjNat_eq]; rw [show sbmmMap I = mF from rfl]
      rw [show List.take lenA I.listA = I.listA from List.take_of_length_le le_rfl]
      simp only [hl0, ↓reduceIte]
    simpa [hEq] using hcu
  · simp only [hl0, ↓reduceIte] at hcu ⊢; exact hcu

/-- Specification of Pass 5 (`forRange 4 (.reg 2) sbmmBody5` scattering `listB` edges). -/
private theorem sbmmPrep_pass5_spec (I : SBMMInst) (st4 : RAMState)
    (h4r0 : st4.regs 0 = I.n) (h4r1 : st4.regs 1 = I.listA.length)
    (h4r2 : st4.regs 2 = I.listB.length) (h4r3 : st4.regs 3 = (sbmmMap I).numV)
    (h4r10 : st4.regs 10 = I.listA.length + I.listB.length)
    (h4r20 : ∀ r ≥ 20, st4.regs r = 0)
    (h4m21 : ∀ x, st4.mem 21 x = (sbmmMap I).id1 x)
    (h4m22 : ∀ x, st4.mem 22 x = (sbmmMap I).id2 x)
    (h4cur : ∀ u < (sbmmMap I).numV,
      if (sbmmMap I).layer u = 0 then
        st4.mem 25 u = sbmmOffFn I u + (sbmmAdjNat I u).length ∧
        ∀ idx (hidx : idx < (sbmmAdjNat I u).length), st4.mem 12 (sbmmOffFn I u + idx) =
          (sbmmAdjNat I u)[idx]
      else st4.mem 25 u = sbmmOffFn I u)
    (h4z12 : ∀ a, (∀ u < (sbmmMap I).numV, ¬ (sbmmOffFn I u ≤ a ∧ a < st4.mem 25 u)) →
      st4.mem 12 a = 0) :
    let inp₁ := encodeSBMM I
    let mF := sbmmMap I
    let E := I.listA.length + I.listB.length
    let WB := max (I.n + 2) (4 * E + 30)
    ∃ st5 s5 m5,
      RAMProg.execFor 4 (sbmmBody5.exec inp₁) I.listB.length 0 st4 = (st5, s5, m5) ∧
      st5.regs 0 = I.n ∧ st5.regs 1 = I.listA.length ∧ st5.regs 2 = I.listB.length ∧
      st5.regs 3 = mF.numV ∧ st5.regs 10 = E ∧ (∀ r ≥ 20, st5.regs r = 0) ∧
      (∀ b, b ≠ 12 → b ≠ 25 → ∀ a, st5.mem b a = st4.mem b a) ∧
      (∀ u < mF.numV, ∀ idx (hidx : idx < (sbmmAdjNat I u).length),
        st5.mem 12 (sbmmOffFn I u + idx) = (sbmmAdjNat I u)[idx]) ∧
      (∀ a ≥ E, st5.mem 12 a = 0) ∧
      s5 ≤ 23 * I.listB.length ∧ m5 ≤ max I.listB.length WB := by
  set inp₁ := encodeSBMM I; set mF := sbmmMap I; set n := I.n
  set lenA := I.listA.length; set lenB := I.listB.length; set E := lenA + lenB
  set WB := max (n + 2) (4 * E + 30)
  have hWB_n : n + 2 ≤ WB := le_max_left _ _
  have hWB_E : 4 * E + 30 ≤ WB := le_max_right _ _
  have hreads := encodeSBMM_reads I
  obtain ⟨hmF_wf, hmF_num, _, hmF_B⟩ := sbmmMap_spec I
  change mF.Wf n at hmF_wf; change mF.numV ≤ 2 * E at hmF_num
  change ∀ p ∈ I.listB, mF.id1 p.1.val ≠ 0 ∧ mF.id2 p.2.val ≠ 0 at hmF_B
  let offFn := sbmmOffFn I
  have hoff_le : ∀ u ≤ mF.numV, offFn u ≤ E := fun u hu ↦ sbmmOffFn_le I hu
  let prefB : ℕ → ℕ → List ℕ := fun t u ↦
    ((I.listB.take t).filter (fun p ↦ p.1.val = mF.orig u)).map (fun p ↦ mF.id2 p.2.val - 1)
  let Inv5 : ℕ → RAMState → Prop := fun t s ↦
    s.regs 0 = n ∧ s.regs 1 = lenA ∧ s.regs 2 = lenB ∧ s.regs 3 = mF.numV ∧ s.regs 10 = E ∧
    (∀ r ≥ 20, s.regs r = 0) ∧
    (∀ b, b ≠ 12 → b ≠ 25 → ∀ a, s.mem b a = st4.mem b a) ∧
    (∀ u < mF.numV,
      if mF.layer u = 0 then
        s.mem 25 u = offFn u + (sbmmAdjNat I u).length ∧
        ∀ idx (hidx : idx < (sbmmAdjNat I u).length), s.mem 12 (offFn u + idx) =
          (sbmmAdjNat I u)[idx]
      else if mF.layer u = 1 then
        s.mem 25 u = offFn u + (prefB t u).length ∧
        ∀ idx (hidx : idx < (prefB t u).length), s.mem 12 (offFn u + idx) = (prefB t u)[idx]
      else s.mem 25 u = offFn u) ∧
    (∀ a, (∀ u < mF.numV, ¬ (offFn u ≤ a ∧ a < s.mem 25 u)) → s.mem 12 a = 0)
  have hP5 := RAMProg.execFor_inv 4 (sbmmBody5.exec inp₁) lenB Inv5 (fun _ ↦ 22) WB
    (fun t ht s hs ↦ by
      rcases hs with ⟨r0, r1, r2, r3, r10, r20, hoth, hcur, hz12⟩
      set p := I.listB[t]
      have hread : inp₁.read 3 t = p.1.val ∧ inp₁.read 4 t = p.2.val := hreads.2.2.2.2 t ht
      have hpB : p ∈ I.listB := List.getElem_mem ht
      have h1ne : mF.id1 p.1.val ≠ 0 := (hmF_B p hpB).1
      have h2ne : mF.id2 p.2.val ≠ 0 := (hmF_B p hpB).2
      set u1 := mF.id1 p.1.val - 1; set w1 := mF.id2 p.2.val - 1
      have hu1_lt : u1 < mF.numV := by
        have hle : mF.id1 p.1.val ≤ mF.numV := hmF_wf.2.1 p.1.val; omega
      have hw1_lt : w1 < mF.numV := by
        have hle : mF.id2 p.2.val ≤ mF.numV := hmF_wf.2.2.1 p.2.val; omega
      have hu1_inv : mF.orig u1 = p.1.val ∧ mF.layer u1 = 1 := hmF_wf.2.2.2.2.2.2.1 p.1.val h1ne
      have hm21_p : s.mem 21 p.1.val = mF.id1 p.1.val := by
        rw [hoth 21 (by decide) (by decide) p.1.val, h4m21]
      have hm22_p : s.mem 22 p.2.val = mF.id2 p.2.val := by
        rw [hoth 22 (by decide) (by decide) p.2.val, h4m22]
      have hcu1 := hcur u1 hu1_lt; simp only [hu1_inv.2, one_ne_zero, ↓reduceIte] at hcu1
      have hlen_lt : (prefB t u1).length < (sbmmAdjNat I u1).length := by
        have htake : I.listB.take (t + 1) <+: I.listB := List.take_prefix _ _
        rcases htake with ⟨rest, hrest⟩
        have hadj : sbmmAdjNat I u1 =
            (I.listB.filter (fun q ↦ q.1.val = mF.orig u1)).map (fun q ↦ mF.id2 q.2.val - 1) := by
          dsimp only [sbmmAdjNat_eq]; rw [show sbmmMap I = mF from rfl]
          simp only [hu1_inv.2, one_ne_zero, ↓reduceIte]
        rw [hadj, ← hrest, List.take_succ_eq_append_getElem ht]
        simp only [prefB, hu1_inv.1, List.filter_append, List.filter_cons, List.filter_nil,
          List.map_append, List.length_append, List.length_map, show I.listB[t] = p from rfl,
          decide_true, ↓reduceIte, List.length_singleton]; omega
      have hpos_lt : offFn u1 + (prefB t u1).length < offFn (u1 + 1) := by
        simp only [offFn, sbmmOffFn_eq, Finset.sum_range_succ]; omega
      have hpos_E : offFn u1 + (prefB t u1).length < E :=
        lt_of_lt_of_le hpos_lt (hoff_le (u1 + 1) hu1_lt)
      dsimp [-ne_eq, sbmmBody5_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 5),
        RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 7),
        RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 8),
        RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 7),
        RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 9),
        RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 11),
        RAMState.setReg_regs_ne _ (by decide : (9 : ℕ) ≠ 11),
        hread.1, hread.2, hm21_p, hm22_p,
        show mF.id1 p.1.val - 1 = u1 from rfl, hcu1.1]
      have hmono_off : ∀ a b, a ≤ b → offFn a ≤ offFn b := fun a b hab ↦
        Finset.sum_le_sum_of_subset (Finset.range_mono hab)
      refine ⟨⟨by simp [r0], by simp [r1], by simp [r2], by simp [r3], by simp [r10],
        fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 11 by omega, show r ≠ 9 by omega,
          show r ≠ 8 by omega, show r ≠ 7 by omega, show r ≠ 6 by omega,
          show r ≠ 5 by omega, show r ≠ 4 by omega, r20 r hr],
        fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hb2, hoth b hb1 hb2 a],
        fun u hu ↦ ?_, fun a ha ↦ ?_⟩, by omega, ?_⟩
      · have hdisj_of_ne : ∀ u < mF.numV, u ≠ u1 → ∀ idx < (sbmmAdjNat I u).length,
            offFn u + idx ≠ offFn u1 + (prefB t u1).length := by
          intro u hu hue idx hidx
          have hlt_u : offFn u + idx < offFn (u + 1) := by
            simp only [offFn, sbmmOffFn_eq, Finset.sum_range_succ]; omega
          rcases lt_or_gt_of_ne hue with hlt | hgt
          · have := hmono_off (u + 1) u1 (by omega); omega
          · have := hmono_off (u1 + 1) u (by omega); omega
        by_cases hl0 : mF.layer u = 0
        · simp only [hl0, ↓reduceIte]
          have hne : u ≠ u1 := fun heq ↦ by rw [heq] at hl0; omega
          have hcu := hcur u hu; simp only [hl0, ↓reduceIte] at hcu
          refine ⟨by simp [RAMState.setMem_eq, hne, hcu.1], fun idx hidx ↦ ?_⟩
          have hd := hdisj_of_ne u hu hne idx hidx
          simp [RAMState.setMem_eq, hd, hcu.2 idx hidx]
        · by_cases hl1 : mF.layer u = 1
          · simp only [hl1, one_ne_zero, ↓reduceIte]
            have hcu := hcur u hu; simp only [hl1, one_ne_zero, ↓reduceIte] at hcu
            have hpref_succ : prefB (t + 1) u =
                if u = u1 then prefB t u ++ [w1] else prefB t u := by
              dsimp only [prefB]
              rw [List.take_succ_eq_append_getElem ht, List.filter_append, List.filter_cons,
                List.filter_nil]
              by_cases hue : u = u1
              · subst hue; simp [hu1_inv.1, p, w1]
              · have hne : p.1.val ≠ mF.orig u := by
                  intro ho
                  rcases hmF_wf.2.2.2.2.2.2.2.2 u hu with ⟨hl, _⟩ | ⟨_, hid⟩ | ⟨hl, _⟩
                  · omega
                  · rw [← ho] at hid; exact hue (by dsimp only [u1]; omega)
                  · omega
                simp [hue, p, hne]
            rw [hpref_succ]
            by_cases hue : u = u1
            · subst hue
              simp only [↓reduceIte, List.length_append, List.length_singleton,
                RAMState.setMem_eq, eq_self, true_and, show ((12 : ℕ) = 25) = False by decide,
                false_and]
              refine ⟨by omega, fun idx hidx ↦ ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
              · rw [List.getElem_append_left hlt]
                simp only [show offFn u1 + idx ≠ offFn u1 + (prefB t u1).length by omega,
                  ↓reduceIte]
                exact hcu.2 idx hlt
              · simp [w1]
            · simp only [hue, ↓reduceIte, RAMState.setMem_eq,
                show ((25 : ℕ) = 12) = False by decide, show ((12 : ℕ) = 25) = False by decide,
                false_and, eq_self, true_and]
              refine ⟨hcu.1, fun idx hidx ↦ ?_⟩
              have hidx_adj : idx < (sbmmAdjNat I u).length := by
                have htake : I.listB.take t <+: I.listB := List.take_prefix _ _
                rcases htake with ⟨rest, hrest⟩
                have hadj : sbmmAdjNat I u =
                    (I.listB.filter (fun q ↦ q.1.val = mF.orig u)).map
                      (fun q ↦ mF.id2 q.2.val - 1) := by
                  dsimp only [sbmmAdjNat_eq]; rw [show sbmmMap I = mF from rfl]
                  simp only [hl1, one_ne_zero, ↓reduceIte]
                rw [hadj, ← hrest, List.filter_append, List.map_append, List.length_append]
                dsimp only [prefB] at hidx; omega
              have hd := hdisj_of_ne u hu hue idx hidx_adj
              simp only [hd, ↓reduceIte]; exact hcu.2 idx hidx
          · simp only [hl0, hl1, ↓reduceIte]
            have hne : u ≠ u1 := fun heq ↦ hl1 (heq ▸ hu1_inv.2)
            have hcu := hcur u hu; simp only [hl0, hl1, ↓reduceIte] at hcu
            simp [RAMState.setMem_eq, hne, hcu]
      · simp only [RAMState.setMem_eq, show ((12 : ℕ) = 25) = False by decide, false_and,
          ↓reduceIte, eq_self, true_and]
        have hne : a ≠ offFn u1 + (prefB t u1).length := by
          intro heq
          have := ha u1 hu1_lt
          simp only [RAMState.setMem_eq, eq_self, true_and, ↓reduceIte] at this
          exact this ⟨by omega, by omega⟩
        simp only [hne, ↓reduceIte]
        refine hz12 a fun u hu ⟨h1, h2⟩ ↦ ha u hu ⟨h1, ?_⟩
        by_cases hue : u = u1
        · subst hue; simp only [RAMState.setMem_eq, eq_self, true_and, ↓reduceIte]; omega
        · simp only [RAMState.setMem_eq, eq_self, true_and, hue, ↓reduceIte]; exact h2
      · have hle1 : mF.id1 p.1.val ≤ mF.numV := hmF_wf.2.1 p.1.val
        have hle2 : mF.id2 p.2.val ≤ mF.numV := hmF_wf.2.2.1 p.2.val
        have : p.1.val < n := p.1.isLt; have : p.2.val < n := p.2.isLt
        repeat' first | apply max_le | omega)
    st4 ⟨h4r0, h4r1, h4r2, h4r3, h4r10, h4r20, fun _ _ _ _ ↦ rfl,
      fun u hu ↦ by
        have hcu := h4cur u hu
        by_cases hl0 : mF.layer u = 0
        · simp only [hl0, ↓reduceIte] at hcu ⊢; exact hcu
        · simp only [hl0, ↓reduceIte] at hcu ⊢
          by_cases hl1 : mF.layer u = 1
          · simp only [hl1, ↓reduceIte]
            exact ⟨by simp [prefB, List.take_zero, hcu, offFn],
              fun _ h ↦ by simp [prefB] at h⟩
          · simp only [hl1, ↓reduceIte]; exact hcu,
      h4z12⟩
  rcases hp5 : RAMProg.execFor 4 (sbmmBody5.exec inp₁) lenB 0 st4 with ⟨st5, s5, m5⟩
  rw [hp5] at hP5; dsimp only at hP5
  rcases hP5 with ⟨⟨h5r0, h5r1, h5r2, h5r3, h5r10, h5r20, h5oth, h5cur, h5z12⟩, hs5, hm5⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs5
  refine ⟨st5, s5, m5, hp5, h5r0, h5r1, h5r2, h5r3, h5r10, h5r20, h5oth, fun u hu idx hidx ↦ ?_,
    fun a ha ↦ ?_, by omega, hm5⟩
  · have hcu := h5cur u hu
    by_cases hl0 : mF.layer u = 0
    · simp only [hl0, ↓reduceIte] at hcu; exact hcu.2 idx hidx
    · by_cases hl1 : mF.layer u = 1
      · simp only [hl1, one_ne_zero, ↓reduceIte] at hcu
        have hEq : prefB lenB u = sbmmAdjNat I u := by
          dsimp only [prefB, sbmmAdjNat_eq]; rw [show sbmmMap I = mF from rfl]
          rw [show List.take lenB I.listB = I.listB from List.take_of_length_le le_rfl]
          simp only [hl1, one_ne_zero, ↓reduceIte]
        rw [hEq] at hcu; exact hcu.2 idx hidx
      · exfalso; dsimp only [sbmmAdjNat_eq] at hidx; rw [show sbmmMap I = mF from rfl] at hidx
        simp only [hl0, hl1, ↓reduceIte] at hidx; simp at hidx
  · refine h5z12 a fun u hu ⟨_, hlt⟩ ↦ ?_
    have hcu := h5cur u hu
    have hle : st5.mem 25 u ≤ offFn (u + 1) := by
      simp only [offFn, sbmmOffFn_eq, Finset.sum_range_succ]
      by_cases hl0 : mF.layer u = 0
      · simp only [hl0, ↓reduceIte] at hcu; dsimp only [offFn, sbmmOffFn_eq] at hcu; omega
      · by_cases hl1 : mF.layer u = 1
        · simp only [hl1, one_ne_zero, ↓reduceIte] at hcu
          have hEq : prefB lenB u = sbmmAdjNat I u := by
            dsimp only [prefB, sbmmAdjNat_eq]; rw [show sbmmMap I = mF from rfl]
            rw [show List.take lenB I.listB = I.listB from List.take_of_length_le le_rfl]
            simp only [hl1, one_ne_zero, ↓reduceIte]
          rw [hEq] at hcu; dsimp only [offFn, sbmmOffFn_eq] at hcu; omega
        · simp only [hl0, hl1, ↓reduceIte] at hcu; dsimp only [offFn, sbmmOffFn_eq] at hcu; omega
    have := hoff_le (u + 1) hu; omega

/-- Final header and register setup for `sbmmPrep`, keeping `stF` opaque in `sbmmPrep_spec`. -/
private theorem sbmmFinProg_spec (I : SBMMInst) (st5 : RAMState)
    (h5r3 : st5.regs 3 = (sbmmMap I).numV)
    (h5r10 : st5.regs 10 = I.listA.length + I.listB.length)
    (h5r20 : ∀ r ≥ 20, st5.regs r = 0) :
    let inp₁ := encodeSBMM I
    let mF := sbmmMap I
    let E := I.listA.length + I.listB.length
    let WB := max (I.n + 2) (4 * E + 30)
    ∃ stF sF mF_w,
      sbmmFinProg.exec inp₁ st5 = (stF, sF, mF_w) ∧
      sF ≤ 25 ∧ 16 ≤ sF ∧ mF_w ≤ WB ∧
      (∀ r, stF.regs (40 + r) = 0) ∧
      stF.regs 30 = 3 ∧ stF.regs 31 = 2 * mF.numV + 1 ∧ stF.regs 32 = E ∧
      stF.regs 33 = 3 ∧ stF.regs 38 = 0 ∧
      stF.regs 34 = 10 ∧ stF.regs 35 = 11 ∧ stF.regs 36 = 12 ∧
      stF.regs 37 = 13 ∧ stF.regs 39 = 14 ∧
      (∀ b, b ≠ 10 → b ≠ 13 → ∀ a, stF.mem b a = st5.mem b a) ∧
      stF.mem 10 0 = mF.numV ∧ stF.mem 10 1 = 2 ∧ stF.mem 10 2 = E ∧
      (∀ a ≥ 3, stF.mem 10 a = st5.mem 10 a) ∧
      stF.mem 13 0 = 3 ∧ stF.mem 13 1 = 1 ∧ stF.mem 13 2 = 1 ∧
      (∀ a ≥ 3, stF.mem 13 a = st5.mem 13 a) := by
  set inp₁ := encodeSBMM I; set mF := sbmmMap I
  set E := I.listA.length + I.listB.length; set WB := max (I.n + 2) (4 * E + 30)
  have hWB_E : 4 * E + 30 ≤ WB := le_max_right _ _
  have hmF_num : mF.numV ≤ 2 * E := (sbmmMap_spec I).2.1
  set stF : RAMState :=
    (((((((((((((((st5.setMem 10 0 mF.numV).setMem 10 1 2).setMem 10 2 E).setMem
      13 0 3).setMem 13 1 1).setMem 13 2 1).setReg 30 3).setReg 31 (2 * mF.numV + 1)).setReg
      32 E).setReg 33 3).setReg 38 0).setReg 34 10).setReg 35 11).setReg 36 12).setReg
      37 13).setReg 39 14
  have hfin : ∃ sF mF_w, sbmmFinProg.exec inp₁ st5 = (stF, sF, mF_w) ∧ sF ≤ 25 ∧ 16 ≤ sF ∧
      mF_w ≤ WB := by
    dsimp [-ne_eq, sbmmFinProg_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 30),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 31),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 30), h5r3, h5r10]
    have hWB_le : ∀ x, x ≤ 4 * E + 30 → x ≤ WB := fun x hx ↦ hx.trans hWB_E
    refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, by omega, ?_⟩
    clear * - hmF_num hWB_le
    repeat' first | apply max_le | exact hWB_le _ (by omega)
  rcases hfin with ⟨sF, mF_w, hpF, hsF, hsF_ge, hmF_w⟩
  refine ⟨stF, sF, mF_w, hpF, hsF, hsF_ge, hmF_w,
    fun r ↦ by
      simp [stF, RAMState.setReg_eq, show 40 + r ≠ 39 by omega, show 40 + r ≠ 37 by omega,
        show 40 + r ≠ 36 by omega, show 40 + r ≠ 35 by omega, show 40 + r ≠ 34 by omega,
        show 40 + r ≠ 38 by omega, show 40 + r ≠ 33 by omega, show 40 + r ≠ 32 by omega,
        show 40 + r ≠ 31 by omega, show 40 + r ≠ 30 by omega, h5r20 (40 + r) (by omega)],
    by simp [stF], by simp [stF], by simp [stF], by simp [stF], by simp [stF],
    by simp [stF], by simp [stF], by simp [stF], by simp [stF], by simp [stF],
    fun b h10 h13 a ↦ by simp [stF, RAMState.setMem_eq, h10, h13],
    by simp [stF, RAMState.setMem_eq], by simp [stF, RAMState.setMem_eq], by simp [stF,
      RAMState.setMem_eq],
    fun a ha ↦ by
      simp [stF, RAMState.setMem_eq, show a ≠ 2 by omega, show a ≠ 1 by omega, show a ≠ 0 by omega],
    by simp [stF, RAMState.setMem_eq], by simp [stF, RAMState.setMem_eq], by simp [stF,
      RAMState.setMem_eq],
    fun a ha ↦ by
      simp [stF, RAMState.setMem_eq, show a ≠ 2 by omega, show a ≠ 1 by omega, show a ≠ 0 by omega]⟩

private theorem sbmmPrep_csr_eq (I : SBMMInst) (st5 stF : RAMState)
    (h5_off : ∀ i ≤ 2 * (sbmmMap I).numV,
      st5.mem 11 i = if i = 2 * (sbmmMap I).numV then I.listA.length + I.listB.length
        else sbmmOffFn I (i / 2))
    (h5dst : ∀ u < (sbmmMap I).numV, ∀ (idx : ℕ) (hidx : idx < (sbmmAdjNat I u).length),
      st5.mem 12 (sbmmOffFn I u + idx) = (sbmmAdjNat I u)[idx]'hidx)
    (hFoth : ∀ b, b ≠ 10 → b ≠ 13 → ∀ a, stF.mem b a = st5.mem b a) :
    let D := sbmmDB I
    let mF := sbmmMap I
    let E := I.listA.length + I.listB.length
    (∀ i ≤ 2 * mF.numV, stF.mem 11 i = (encodeAdjGraph D.toAdjSigmaGraph).read 1 i) ∧
    (∀ p < E, stF.mem 12 p = (encodeAdjGraph D.toAdjSigmaGraph).read 2 p) := by
  set D := sbmmDB I; set mF := sbmmMap I; set E := I.listA.length + I.listB.length
  have hK : Fintype.card (Fin 1) + 1 = 2 := by decide
  have hD_E : D.toSigmaGraph.edges.card = E := sbmmDB_card_edges I
  have h11_eq : ∀ i, stF.mem 11 i = st5.mem 11 i := fun i ↦ hFoth 11 (by decide) (by decide) i
  have h12_eq : ∀ p, stF.mem 12 p = st5.mem 12 p := fun p ↦ hFoth 12 (by decide) (by decide) p
  have hres := csrLists_eq_of_blocks D.toAdjSigmaGraph (stF.mem 11) (stF.mem 12)
    (by
      rw [h11_eq 0, h5_off 0 (Nat.zero_le _)]
      split_ifs with h0
      · have hN0 : mF.numV = 0 := by omega
        have htot : sbmmOffFn I (sbmmMap I).numV = E := sbmmOffFn_total I
        rw [← htot, show (sbmmMap I).numV = 0 from hN0]; simp [sbmmOffFn_eq]
      · simp [sbmmOffFn_eq])
    (fun u c ↦ by
      dsimp only; rw [sbmm_csr_step_aux I u c]
      have hu : u.val < mF.numV := u.isLt
      have hc_lt : c.val < 2 := by simpa [hK] using c.isLt
      rcases (by omega : c.val = 0 ∨ c.val = 1) with hc0 | hc1
      · simp only [hK, hc0, Nat.add_zero, ↓reduceIte, List.length_nil]
        rw [h11_eq (u.val * 2 + 1), h11_eq (u.val * 2), h5_off _ (by omega), h5_off _ (by omega)]
        simp only [show u.val * 2 + 1 ≠ 2 * mF.numV by omega, show u.val * 2 ≠ 2 * mF.numV by
          omega, ↓reduceIte, show (u.val * 2 + 1) / 2 = u.val by omega,
          show u.val * 2 / 2 = u.val by omega]
        exact ⟨trivial, fun _ h ↦ by omega⟩
      · simp only [hK, hc1, one_ne_zero, ↓reduceIte]
        rw [h11_eq (u.val * 2 + 1 + 1), h11_eq (u.val * 2 + 1), h5_off _ (by omega),
          h5_off _ (by omega)]
        simp only [show u.val * 2 + 1 ≠ 2 * mF.numV by omega, ↓reduceIte,
          show (u.val * 2 + 1) / 2 = u.val by omega]
        have hsucc : sbmmOffFn I (u.val + 1) = sbmmOffFn I u.val + (sbmmAdjNat I u.val).length :=
          by simp [sbmmOffFn_eq, Finset.sum_range_succ]
        by_cases hlast : u.val * 2 + 1 + 1 = 2 * mF.numV
        · simp only [hlast, ↓reduceIte]
          have hE_eq : E = sbmmOffFn I (u.val + 1) := by
            have : u.val + 1 = (sbmmMap I).numV := by dsimp only [mF] at hlast; omega
            rw [this]; exact (sbmmOffFn_total I).symm
          exact ⟨by omega, fun idx hidx ↦ by rw [h12_eq]; exact h5dst u.val hu idx hidx⟩
        · simp only [hlast, ↓reduceIte, show (u.val * 2 + 1 + 1) / 2 = u.val + 1 by omega]
          exact ⟨hsucc, fun idx hidx ↦ by rw [h12_eq]; exact h5dst u.val hu idx hidx⟩)
  have hDN : D.numVerts = mF.numV := rfl
  exact ⟨fun i hi ↦ hres.1 i (by rw [hDN, hK]; omega),
    fun p hp ↦ hres.2 p (by rw [hD_E]; exact hp)⟩

/-- Core 5-pass execution, CSR correctness, and step/word bounds for `sbmmPrep`, keeping `stF`
opaque when checking the encoded input banks in `sbmmPrep_spec`. -/
private theorem sbmmPrep_core (I : SBMMInst) :
    let inp₁ := encodeSBMM I
    let D := sbmmDB I
    let inp₂ := encodeDBQuery (D, qTwoA)
    let mF := sbmmMap I
    let E := I.listA.length + I.listB.length
    ∃ (stF : RAMState) (sTot mTot : ℕ),
      sbmmPrep.exec inp₁ .init = (stF, sTot, mTot) ∧
      (∀ v, stF.mem 23 v = mF.orig v) ∧
      (∀ r, stF.regs (40 + r) = 0) ∧
      stF.regs 30 = 3 ∧ stF.regs 31 = 2 * mF.numV + 1 ∧ stF.regs 32 = E ∧
      stF.regs 33 = 3 ∧ stF.regs 38 = 0 ∧ stF.regs 34 = 10 ∧ stF.regs 35 = 11 ∧
      stF.regs 36 = 12 ∧ stF.regs 37 = 13 ∧ stF.regs 39 = 14 ∧
      stF.mem 10 0 = mF.numV ∧ stF.mem 10 1 = 2 ∧ stF.mem 10 2 = E ∧
      (∀ a ≥ 3, stF.mem 10 a = 0) ∧
      (∀ i ≤ 2 * mF.numV, stF.mem 11 i = (encodeAdjGraph D.toAdjSigmaGraph).read 1 i) ∧
      (∀ a > 2 * mF.numV, stF.mem 11 a = 0) ∧
      (∀ p < E, stF.mem 12 p = (encodeAdjGraph D.toAdjSigmaGraph).read 2 p) ∧
      (∀ a ≥ E, stF.mem 12 a = 0) ∧
      stF.mem 13 0 = 3 ∧ stF.mem 13 1 = 1 ∧ stF.mem 13 2 = 1 ∧
      (∀ a ≥ 3, stF.mem 13 a = 0) ∧
      (∀ b, b ≠ 10 → b ≠ 11 → b ≠ 12 → b ≠ 13 → b ≠ 20 → b ≠ 21 → b ≠ 22 →
        b ≠ 23 → b ≠ 24 → b ≠ 25 → ∀ a, stF.mem b a = 0) ∧
      sTot ≤ 140 * E + 80 ∧
      mTot ≤ (inp₁.baseBound + sTot + 2) ^ 2 ∧
      inp₂.baseBound + 2 ≤ (inp₁.baseBound + sTot + 2) ^ 2 := by
  let inp₁ := encodeSBMM I; let D := sbmmDB I; let inp₂ := encodeDBQuery (D, qTwoA)
  let mF := sbmmMap I; let n := I.n; let lenA := I.listA.length; let lenB := I.listB.length
  let E := lenA + lenB; let WB := max (n + 2) (4 * E + 30)
  have hreads := encodeSBMM_reads I
  have hmF_num : mF.numV ≤ 2 * E := (sbmmMap_spec I).2.1
  let st0 : RAMState := (((RAMState.init.setReg 0 n).setReg 1 lenA).setReg 2 lenB).setReg 3 0
  obtain ⟨s0, m0, st1, s1, m1, hp0, hs0, hm0, hp1, h1r0, h1r1, h1r2, h1r3, h1r20, h1oth, h1m20,
    h1m21, h1m22, h1m23, h1m24, hs1, hm1⟩ := sbmmPrep_pass1_spec I
  obtain ⟨st2, s2, m2, hp2, h2r0, h2r1, h2r2, h2r3, h2r20, h2oth, h2m20, h2m21, h2m22, h2m23,
    h2deg, hs2, hm2⟩ := sbmmPrep_pass2_spec I st1 h1r0 h1r1 h1r2 h1r3 h1r20 h1oth h1m20 h1m21
      h1m22 h1m23 h1m24
  obtain ⟨st3, s3, m3, hp3, h3r0, h3r1, h3r2, h3r3, h3r10, h3r20, h3oth, h3done, h3z11, hs3,
    hm3⟩ := sbmmPrep_pass3_spec I st2 h2r0 h2r1 h2r2 h2r3 h2r20 h2oth h2deg
  let st3b : RAMState := st3.setMem 11 (2 * mF.numV) E
  obtain ⟨st4, s4, m4, hp4, h4r0, h4r1, h4r2, h4r3, h4r10, h4r20, h4oth, h4cur, h4z12, hs4,
    hm4⟩ := sbmmPrep_pass4_spec I st3b (by simp [st3b, h3r0]) (by simp [st3b, h3r1])
      (by simp [st3b, h3r2]) (by simp [st3b, h3r3]) (by simp [st3b, h3r10])
      (fun r hr ↦ by simp [st3b, h3r20 r hr])
      (fun x ↦ by simp [st3b, RAMState.setMem_eq, h3oth 20 (by decide) (by decide) x, h2m20])
      (fun x ↦ by simp [st3b, RAMState.setMem_eq, h3oth 21 (by decide) (by decide) x, h2m21])
      (fun u hu ↦ by simp [st3b, RAMState.setMem_eq, (h3done u hu).2.2])
      (fun a ↦ by simp [st3b, RAMState.setMem_eq, h3oth 12 (by decide) (by decide),
        h2oth 12 (by decide) (by decide) (by decide) (by decide) (by decide)])
  obtain ⟨st5, s5, m5, hp5, h5r0, h5r1, h5r2, h5r3, h5r10, h5r20, h5oth, h5dst, h5dst_z, hs5,
    hm5⟩ := sbmmPrep_pass5_spec I st4 h4r0 h4r1 h4r2 h4r3 h4r10 h4r20
      (fun x ↦ by rw [h4oth 21 (by decide) (by decide) x]
                  simp [st3b, RAMState.setMem_eq, h3oth 21 (by decide) (by decide) x, h2m21])
      (fun x ↦ by rw [h4oth 22 (by decide) (by decide) x]
                  simp [st3b, RAMState.setMem_eq, h3oth 22 (by decide) (by decide) x, h2m22])
      h4cur h4z12
  obtain ⟨stF, sF, mF_w, hpF, hsF, hsF_ge, hmF_w, hFr40, hFr30, hFr31, hFr32, hFr33, hFr38,
    hFr34, hFr35, hFr36, hFr37, hFr39, hFoth, hFm10_0, hFm10_1, hFm10_2, hFm10_ge,
    hFm13_0, hFm13_1, hFm13_2, hFm13_ge⟩ := sbmmFinProg_spec I st5 h5r3 h5r10 h5r20
  have hrun : sbmmPrep.exec inp₁ .init =
      (stF, s0 + (1 + s1) + (1 + s2) + 1 + (1 + s3) + 2 + (1 + s4) + (1 + s5) + sF,
        max m0 (max (max lenA m1) (max (max lenB m2) (max 0 (max (max mF.numV m3)
          (max (max 11 (max (max (2 * mF.numV) (max 2 mF.numV)) E))
            (max (max lenA m4) (max (max lenB m5) mF_w)))))))) := by
    have hfor : ∀ r e b s, (RAMProg.forRange r e b).exec inp₁ s =
        let res := RAMProg.execFor r (b.exec inp₁) (e.eval inp₁ s.regs) 0 s
        (res.1, 1 + e.ops + res.2.1, max (e.maxVal inp₁ s.regs) res.2.2) := fun _ _ _ _ ↦ rfl
    have hdef : sbmmPrep =
        RAMProg.seqList ([.readIn 0 0 (.lit 0), .readIn 1 0 (.lit 1), .readIn 2 0 (.lit 2),
          .assign 3 (.lit 0)] ++
          ([.forRange 4 (.reg 1) sbmmBody1] ++
           ([.forRange 4 (.reg 2) sbmmBody2] ++
            ([.assign 10 (.lit 0)] ++
             ([.forRange 4 (.reg 3) sbmmBody3] ++
              ([.store (.lit 11) (.binOp .mul (.lit 2) (.reg 3)) (.reg 10)] ++
               ([.forRange 4 (.reg 1) sbmmBody4] ++
                ([.forRange 4 (.reg 2) sbmmBody5] ++
                 [.store (.lit 10) (.lit 0) (.reg 3), .store (.lit 10) (.lit 1) (.lit 2),
                  .store (.lit 10) (.lit 2) (.reg 10), .store (.lit 13) (.lit 0) (.lit 3),
                  .store (.lit 13) (.lit 1) (.lit 1), .store (.lit 13) (.lit 2) (.lit 1),
                  .assign 30 (.lit 3),
                  .assign 31 (.binOp .add (.binOp .mul (.lit 2) (.reg 3)) (.lit 1)),
                  .assign 32 (.reg 10), .assign 33 (.lit 3), .assign 38 (.lit 0),
                  .assign 34 (.lit 10), .assign 35 (.lit 11), .assign 36 (.lit 12),
                  .assign 37 (.lit 13), .assign 39 (.lit 14)])))))))) := rfl
    rw [hdef, sbmmPrep_seqList_append _ _ _ (by simp),
      show (RAMProg.seqList _).exec inp₁ .init = (st0, s0, m0) from hp0]; dsimp only
    rw [sbmmPrep_seqList_append _ _ _ (by simp)]; dsimp only [RAMProg.seqList_singleton]
    rw [hfor]; dsimp only [RAMExpr.eval_reg, RAMExpr.ops_reg, RAMExpr.maxVal_reg]
    rw [show st0.regs 1 = lenA from by simp [st0], hp1]; dsimp only
    rw [sbmmPrep_seqList_append _ _ _ (by simp)]; dsimp only [RAMProg.seqList_singleton]
    rw [hfor]; dsimp only [RAMExpr.eval_reg, RAMExpr.ops_reg, RAMExpr.maxVal_reg]
    rw [h1r2, hp2]; dsimp only
    rw [sbmmPrep_seqList_append _ _ _ (by simp)]
    dsimp only [RAMProg.seqList_singleton, RAMProg.exec_assign, RAMExpr.eval_lit, RAMExpr.ops_lit,
      RAMExpr.maxVal_lit]
    rw [sbmmPrep_seqList_append _ _ _ (by simp)]; dsimp only [RAMProg.seqList_singleton]
    rw [hfor]; dsimp only [RAMExpr.eval_reg, RAMExpr.ops_reg, RAMExpr.maxVal_reg]
    rw [show (st2.setReg 10 0).regs 3 = mF.numV from by simp [h2r3, mF], hp3]; dsimp only
    rw [sbmmPrep_seqList_append _ _ _ (by simp)]
    dsimp only [RAMProg.seqList_singleton, RAMProg.exec_store, RAMExpr.eval_lit, RAMExpr.eval_reg,
      RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg, RAMExpr.ops_binOp,
      RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp, RAMBinOp.eval_def]
    rw [h3r3, h3r10, show st3.setMem 11 (2 * mF.numV) E = st3b from rfl]
    rw [sbmmPrep_seqList_append _ _ _ (by simp)]; dsimp only [RAMProg.seqList_singleton]
    rw [hfor]; dsimp only [RAMExpr.eval_reg, RAMExpr.ops_reg, RAMExpr.maxVal_reg]
    rw [show st3b.regs 1 = lenA from by simp [st3b, h3r1, lenA], hp4]; dsimp only
    rw [sbmmPrep_seqList_append _ _ _ (by simp)]
    rw [show (RAMProg.seqList [.forRange 4 (.reg 2) sbmmBody5]).exec inp₁ st4 =
        (RAMProg.forRange 4 (.reg 2) sbmmBody5).exec inp₁ st4 from rfl]
    rw [hfor]; dsimp only [RAMExpr.eval_reg, RAMExpr.ops_reg, RAMExpr.maxVal_reg]
    rw [h4r2, hp5]; dsimp only
    rw [show (RAMProg.seqList _).exec inp₁ st5 = (stF, sF, mF_w) from hpF]; dsimp only
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only; omega
  have h5_off : ∀ i ≤ 2 * mF.numV,
      st5.mem 11 i = if i = 2 * mF.numV then E else sbmmOffFn I (i / 2) := by
    intro i hi
    rw [h5oth 11 (by decide) (by decide) i, h4oth 11 (by decide) (by decide) i]
    dsimp only [st3b]; simp only [RAMState.setMem_eq, true_and]
    by_cases he : i = 2 * mF.numV
    · simp [he]
    · simp only [he, ↓reduceIte]
      have hd := h3done (i / 2) (by dsimp only [mF] at hi he; omega)
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · have : 2 * k / 2 = k := by omega
        rw [this] at hd ⊢; exact hd.1
      · have : (2 * k + 1) / 2 = k := by omega
        rw [this] at hd ⊢; exact hd.2.1
  have hcsr := sbmmPrep_csr_eq I st5 stF h5_off h5dst hFoth
  have hsteps_le : s0 + (1 + s1) + (1 + s2) + 1 + (1 + s3) + 2 + (1 + s4) + (1 + s5) + sF ≤
      140 * E + 80 := by
    dsimp only [E, lenA, lenB, mF] at hmF_num ⊢
    clear * - hs0 hs1 hs2 hs3 hs4 hs5 hsF hmF_num; omega
  let sTot := s0 + (1 + s1) + (1 + s2) + 1 + (1 + s3) + 2 + (1 + s4) + (1 + s5) + sF
  let Z := inp₁.baseBound + sTot + 2
  have hn_bd : n ≤ inp₁.baseBound := by
    dsimp only [n, inp₁]; rw [← hreads.1]; exact (encodeSBMM I).read_le_baseBound 0 0
  have hlA_bd : lenA ≤ inp₁.baseBound := by
    dsimp only [lenA, inp₁]; rw [← hreads.2.1]; exact (encodeSBMM I).read_le_baseBound 0 1
  have hlB_bd : lenB ≤ inp₁.baseBound := by
    dsimp only [lenB, inp₁]; rw [← hreads.2.2.1]; exact (encodeSBMM I).read_le_baseBound 0 2
  have hZ20 : 20 ≤ Z := by have := inp₁.two_le_baseBound; omega
  have hZ2_ge : 20 * Z ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right Z hZ20
  have hWB_Z2 : WB ≤ Z ^ 2 := by
    have : n + 2 ≤ Z ^ 2 := by clear * - hn_bd hZ20 hZ2_ge; omega
    have : 4 * E + 30 ≤ Z ^ 2 := by clear * - hlA_bd hlB_bd hZ20 hZ2_ge; omega
    exact max_le (by omega) (by omega)
  have hstF_oth : ∀ b, b ≠ 10 → b ≠ 11 → b ≠ 12 → b ≠ 13 → b ≠ 20 → b ≠ 21 → b ≠ 22 →
      b ≠ 23 → b ≠ 24 → b ≠ 25 → ∀ a, stF.mem b a = 0 := by
    intro b h10 h11 h12 h13 h20 h21 h22 h23 h24 h25 a
    rw [hFoth b h10 h13 a, h5oth b h12 h25 a, h4oth b h12 h25 a]
    simp only [st3b, RAMState.setMem_eq, h11, false_and, ↓reduceIte]
    rw [h3oth b h11 h25 a]; exact h2oth b h20 h21 h22 h23 h24 a
  refine ⟨stF, sTot, _, hrun, fun v ↦ ?_, hFr40, hFr30, hFr31, hFr32, hFr33, hFr38,
    hFr34, hFr35, hFr36, hFr37, hFr39, hFm10_0, hFm10_1, hFm10_2, fun a ha ↦ ?_,
    hcsr.1, fun a ha ↦ ?_, hcsr.2, fun a ha ↦ ?_, hFm13_0, hFm13_1, hFm13_2, fun a ha ↦ ?_,
    hstF_oth, hsteps_le, ?_, ?_⟩
  · rw [hFoth 23 (by decide) (by decide) v, h5oth 23 (by decide) (by decide) v,
      h4oth 23 (by decide) (by decide) v]
    simp only [st3b, RAMState.setMem_eq, show (23 : ℕ) ≠ 11 by decide, false_and, ↓reduceIte]
    rw [h3oth 23 (by decide) (by decide) v, h2m23]
  · rw [hFm10_ge a ha, h5oth 10 (by decide) (by decide), h4oth 10 (by decide) (by decide)]
    simp only [st3b, RAMState.setMem_eq, show (10 : ℕ) ≠ 11 by decide, false_and, ↓reduceIte]
    rw [h3oth 10 (by decide) (by decide)]
    exact h2oth 10 (by decide) (by decide) (by decide) (by decide) (by decide) a
  · have ha' : a > 2 * mF.numV := ha
    rw [hFoth 11 (by decide) (by decide) a, h5oth 11 (by decide) (by decide) a,
      h4oth 11 (by decide) (by decide) a]
    simp only [st3b, RAMState.setMem_eq, show a ≠ 2 * mF.numV by omega, and_false, ↓reduceIte]
    exact h3z11 a (by dsimp only [mF] at ha'; omega)
  · rw [hFoth 12 (by decide) (by decide) a]; exact h5dst_z a ha
  · rw [hFm13_ge a ha, h5oth 13 (by decide) (by decide), h4oth 13 (by decide) (by decide)]
    simp only [st3b, RAMState.setMem_eq, show (13 : ℕ) ≠ 11 by decide, false_and, ↓reduceIte]
    rw [h3oth 13 (by decide) (by decide)]
    exact h2oth 13 (by decide) (by decide) (by decide) (by decide) (by decide) a
  · have hlenA_Z2 : lenA ≤ Z ^ 2 := by clear * - hlA_bd hZ20 hZ2_ge; omega
    have hlenB_Z2 : lenB ≤ Z ^ 2 := by clear * - hlB_bd hZ20 hZ2_ge; omega
    have hnumV_Z2 : mF.numV ≤ Z ^ 2 := by clear * - hmF_num hlA_bd hlB_bd hZ20 hZ2_ge; omega
    have h2numV_Z2 : 2 * mF.numV ≤ Z ^ 2 := by clear * - hmF_num hlA_bd hlB_bd hZ20 hZ2_ge; omega
    have hE_Z2 : E ≤ Z ^ 2 := by clear * - hlA_bd hlB_bd hZ20 hZ2_ge; omega
    have hm0_Z2 : m0 ≤ Z ^ 2 := hm0.trans hWB_Z2
    have hm1_Z2 : m1 ≤ Z ^ 2 := hm1.trans (max_le hlenA_Z2 hWB_Z2)
    have hm2_Z2 : m2 ≤ Z ^ 2 := hm2.trans (max_le hlenB_Z2 hWB_Z2)
    have hm3_Z2 : m3 ≤ Z ^ 2 := hm3.trans (max_le hnumV_Z2 hWB_Z2)
    have hm4_Z2 : m4 ≤ Z ^ 2 := hm4.trans (max_le hlenA_Z2 hWB_Z2)
    have hm5_Z2 : m5 ≤ Z ^ 2 := hm5.trans (max_le hlenB_Z2 hWB_Z2)
    have hmF_Z2 : mF_w ≤ Z ^ 2 := hmF_w.trans hWB_Z2
    have hc_Z2 : ∀ c ≤ 20, c ≤ Z ^ 2 := fun _ hc ↦ by clear * - hc hZ20 hZ2_ge; omega
    clear * - hm0_Z2 hm1_Z2 hm2_Z2 hm3_Z2 hm4_Z2 hm5_Z2 hmF_Z2 hlenA_Z2 hlenB_Z2 hnumV_Z2
      h2numV_Z2 hE_Z2 hc_Z2
    repeat' first
      | apply max_le | exact hm0_Z2 | exact hm1_Z2 | exact hm2_Z2 | exact hm3_Z2
      | exact hm4_Z2 | exact hm5_Z2 | exact hmF_Z2 | exact hlenA_Z2 | exact hlenB_Z2
      | exact hnumV_Z2 | exact h2numV_Z2 | exact hE_Z2 | exact hc_Z2 _ (by decide)
  · have h1 := encodeDBQuery_qTwoA_baseBound_le D
    have hD_E' : D.toGraphDB.edges.card = E := sbmmDB_card_edges I
    have hD_N : D.numVerts = mF.numV := rfl
    rw [hD_E', hD_N] at h1
    have hbd2 : (encodeDBQuery (sbmmDB I, qTwoA)).baseBound ≤ 3 * mF.numV + 2 * E + 12 := h1
    have hZ2_ge' : 20 * (inp₁.baseBound + sTot + 2) ≤ (inp₁.baseBound + sTot + 2) ^ 2 := hZ2_ge
    dsimp only [inp₁, E, lenA, lenB, mF] at hbd2 hmF_num hlA_bd hlB_bd hZ2_ge' ⊢
    clear * - hbd2 hmF_num hlA_bd hlB_bd hZ2_ge'; omega

/-- Full 5-pass linear-time Word-RAM specification of `sbmmPrep`, verifying exact CSR equality via
`csrLists_eq_of_blocks`. -/
theorem sbmmPrep_spec (I : SBMMInst) :
    let inp₁ := encodeSBMM I
    let D := sbmmDB I
    let inp₂ := encodeDBQuery (D, qTwoA)
    let res := sbmmPrep.exec inp₁ .init
    (∀ v < (sbmmMap I).numV, res.1.mem 23 v = (sbmmMap I).orig v) ∧
    (∀ r, res.1.regs (40 + r) = 0) ∧
    (∀ a, res.1.mem 0 a = 0) ∧
    (∀ a, res.1.mem 1 a = 0) ∧
    (∀ b a, 400 ≤ b → res.1.mem b a = 0) ∧
    (∀ b, res.1.regs (tlLenReg b) = inp₂.bankLen b) ∧
    (∀ b a, res.1.mem (res.1.regs (tlBankReg b)) a = inp₂.read b a) ∧
    (∀ b, res.1.regs (tlBankReg b) < 400) ∧
    (∀ b, res.1.regs (tlBankReg b) ≤ 20 + inp₂.baseBound) ∧
    res.2.1 ≤ 140 * (I.listA.length + I.listB.length) + 80 ∧
    res.2.2 ≤ (inp₁.baseBound + res.2.1 + 2) ^ 2 ∧
    inp₂.baseBound + 2 ≤ (inp₁.baseBound + res.2.1 + 2) ^ 2 := by
  let inp₁ := encodeSBMM I; let D := sbmmDB I; let inp₂ := encodeDBQuery (D, qTwoA)
  let mF := sbmmMap I; let E := I.listA.length + I.listB.length
  obtain ⟨stF, sTot, mTot, hrun, hFm23, hFr40, hFr30, hFr31, hFr32, hFr33, hFr38,
    hFr34, hFr35, hFr36, hFr37, hFr39, hFm10_0, hFm10_1, hFm10_2, hFm10_ge,
    hcsr1, hFm11_gt, hcsr2, hFm12_ge, hFm13_0, hFm13_1, hFm13_2, hFm13_ge,
    hstF_oth, hsteps_le, hmTot_le, hbd2_le⟩ := sbmmPrep_core I
  have hK : Fintype.card (Fin 1) + 1 = 2 := by decide
  have hspecD := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hD_E : D.toSigmaGraph.edges.card = E := sbmmDB_card_edges I
  have hD_N : D.numVerts = mF.numV := rfl
  have hread_lt3 : ∀ b < 3, ∀ a,
      inp₂.read b a = (encodeAdjGraph D.toAdjSigmaGraph).read b a := fun b hb a ↦ by
    have hb4 : b < 4 := by omega
    simp [inp₂, encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq, hb, hb4]
  have hbl_lt3 : ∀ b < 3,
      inp₂.bankLen b = (encodeAdjGraph D.toAdjSigmaGraph).bankLen b := fun b hb ↦ by
    have hb4 : b < 4 := by omega
    simp [inp₂, encodeDBQuery_eq, encodeAdjGraph_eq, hb, hb4]
  have hlen_eq : ∀ b < 3,
      (encodeAdjGraph D.toAdjSigmaGraph).len b =
        (encodeAdjGraph D.toAdjSigmaGraph).bankLen b := fun b hb ↦ by
    simp [encodeAdjGraph_eq, hb]
  dsimp only; rw [hrun]; dsimp only
  refine ⟨fun v _ ↦ hFm23 v, hFr40,
    fun a ↦ hstF_oth 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) a,
    fun a ↦ hstF_oth 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) a,
    fun b a hb ↦ hstF_oth b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) a,
    fun b ↦ ?_, fun b a ↦ ?_, fun b ↦ ?_, fun b ↦ ?_, hsteps_le, hmTot_le, hbd2_le⟩
  · dsimp only [tlLenReg_eq]
    by_cases hb0 : b = 0
    · subst hb0
      calc stF.regs 30 = 3 := hFr30
        _ = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 0 := hspecD.1.symm
        _ = inp₂.bankLen 0 := (hbl_lt3 0 (by omega)).symm
    · by_cases hb1 : b = 1
      · subst hb1
        calc stF.regs 31 = 2 * mF.numV + 1 := hFr31
          _ = D.numVerts * (Fintype.card (Fin 1) + 1) + 1 := by rw [hD_N, hK]; ring
          _ = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 := hspecD.2.1.symm
          _ = inp₂.bankLen 1 := (hbl_lt3 1 (by omega)).symm
      · by_cases hb2 : b = 2
        · subst hb2
          calc stF.regs 32 = E := hFr32
            _ = D.toSigmaGraph.edges.card := hD_E.symm
            _ = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 := hspecD.2.2.1.symm
            _ = inp₂.bankLen 2 := (hbl_lt3 2 (by omega)).symm
        · by_cases hb3 : b = 3
          · subst hb3; simp [hFr33, encodeDBQuery_eq, qTwoA_toPrefixTokens]
          · simp [hFr38, encodeDBQuery_eq, RAMInput.bankLen_eq, hb0, hb1, hb2, hb3,
              show ¬ b < 4 by omega]
  · dsimp only [tlBankReg_eq]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [↓reduceIte, hFr34]
      rw [show (encodeDBQuery (D, qTwoA)).read 0 a = _ from hread_lt3 0 (by omega) a]
      by_cases ha0 : a = 0
      · subst ha0; rw [hFm10_0, hspecD.2.2.2.1]; exact hD_N.symm
      · by_cases ha1 : a = 1
        · subst ha1; rw [hFm10_1, hspecD.2.2.2.2.1, hK]
        · by_cases ha2 : a = 2
          · subst ha2; rw [hFm10_2, hspecD.2.2.2.2.2.1, hD_E]
          · have hge3 : ¬ a < (encodeAdjGraph D.toAdjSigmaGraph).len 0 := by
              rw [hlen_eq 0 (by omega), hspecD.1]; omega
            rw [hFm10_ge a (by omega)]; simp [RAMInput.read_eq, hge3]
    · by_cases hb1 : b = 1
      · subst hb1
        simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hFr35]
        rw [show (encodeDBQuery (D, qTwoA)).read 1 a = _ from hread_lt3 1 (by omega) a]
        by_cases ha : a ≤ 2 * mF.numV
        · exact hcsr1 a ha
        · have hge : ¬ a < (encodeAdjGraph D.toAdjSigmaGraph).len 1 := by
            rw [hlen_eq 1 (by omega), hspecD.2.1, hD_N, hK]; omega
          rw [hFm11_gt a (by dsimp only [mF] at ha; omega)]; simp [RAMInput.read_eq, hge]
      · by_cases hb2 : b = 2
        · subst hb2
          simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, hFr36]
          rw [show (encodeDBQuery (D, qTwoA)).read 2 a = _ from hread_lt3 2 (by omega) a]
          by_cases ha : a < E
          · exact hcsr2 a ha
          · have hge : ¬ a < (encodeAdjGraph D.toAdjSigmaGraph).len 2 := by
              rw [hlen_eq 2 (by omega), hspecD.2.2.1, hD_E]; omega
            rw [hFm12_ge a (by dsimp only [E] at ha; omega)]; simp [RAMInput.read_eq, hge]
        · by_cases hb3 : b = 3
          · subst hb3
            simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, hFr37]
            by_cases ha0 : a = 0
            · subst ha0; simp [hFm13_0, encodeDBQuery_eq, qTwoA_toPrefixTokens]
            · by_cases ha1 : a = 1
              · subst ha1; simp [hFm13_1, encodeDBQuery_eq, qTwoA_toPrefixTokens]
              · by_cases ha2 : a = 2
                · subst ha2
                  simp [hFm13_2, encodeDBQuery_eq, qTwoA_toPrefixTokens]
                · rw [hFm13_ge a (by omega)]
                  simp [encodeDBQuery_eq, RAMInput.read_eq, qTwoA_toPrefixTokens,
                    show ¬ a < 3 by omega]
          · simp only [hb0, hb1, hb2, hb3, ↓reduceIte, hFr39]
            rw [hstF_oth 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) a]
            simp [encodeDBQuery_eq, RAMInput.read_eq, show ¬ b < 4 by omega]
  · dsimp only [tlBankReg_eq]; split_ifs <;> simp [hFr34, hFr35, hFr36, hFr37, hFr39]
  · dsimp only [tlBankReg_eq]; split_ifs <;>
      (simp only [hFr34, hFr35, hFr36, hFr37, hFr39]; have := inp₂.two_le_baseBound; omega)

end

end Papers.arxiv_2101_01945
