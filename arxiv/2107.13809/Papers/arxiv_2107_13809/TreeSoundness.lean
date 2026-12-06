module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Barsukov, Mamadou Moustapha Kanté,
   "Generalisations of Matrix Partitions : Complexity and Obstructions", arXiv:2107.13809,
   https://arxiv.org/abs/2107.13809, DOI: https://doi.org/10.1016/j.tcs.2024.114652. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13809.TreeRootLemma

import Mathlib.Tactic.FinCases

/-!
# Satisfiability Equivalence of the Section 7 `3`-SAT Tree Gadget

This module proves `threeSAT_satisfiable_iff_mem_mpGraph` (`mpartition_arxiv.tex:1186-1253`) for
Section 7 of Barsukov and Kanté (`arXiv:2107.13809`): a `3`-CNF clause list `cls` over `n`
variables is satisfiable if and only if `(threeSATTree n cls, threeSATTarget n cls)` belongs to
`MPGraph`.
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib PaperLib.Digraph Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

private theorem exists_pickA_of_sat {n : ℕ} {cls : List (Clause3 n)} {α : Fin n → Bool}
    (hα : ∀ c ∈ cls, c.eval α = true) :
    ∃ pickA : Fin cls.length → Fin 7,
      ∀ (c : Fin cls.length) (s : Fin 3)
        (hlt : (pickA c).1 < (validTriples cls[c.1].forbid).length),
        boolTripleAt ((validTriples cls[c.1].forbid)[(pickA c).1]'hlt) s =
          α (cls[c.1].varAt s) := by
  refine ⟨fun c ↦ ⟨(validTriples cls[c].forbid).idxOf (α cls[c].x0, α cls[c].x1, α cls[c].x2), ?_⟩,
    fun c s hlt ↦ ?_⟩
  · rw [← length_validTriples cls[c].forbid]
    exact List.idxOf_lt_length_iff.mpr
      ((mem_validTriples_iff _ _).mpr (of_decide_eq_true (hα cls[c] (List.getElem_mem c.2))))
  · have htr : (validTriples cls[c.1].forbid)[
        (validTriples cls[c].forbid).idxOf (α cls[c].x0, α cls[c].x1, α cls[c].x2)]'hlt =
        (α cls[c].x0, α cls[c].x1, α cls[c].x2) := List.getElem_idxOf _
    rw [htr]; fin_cases s <;> rfl

private theorem threeSAT_mpGraph_of_satisfiable (n : ℕ) (cls : List (Clause3 n))
    (hsat : ∃ α : Fin n → Bool, ∀ c ∈ cls, c.eval α = true) :
    threeSATTree n cls ∈ MPGraph (threeSATTarget n cls) := by
  let blkT := treeBlockSize n
  let blkH := targetBlockSize n
  let subH := targetSubBlock n
  have hblkT : 0 < blkT := by simp only [blkT, treeBlockSize_eq]; omega
  have hblkH : 0 < blkH := by simp only [blkH, targetBlockSize_eq, targetSubBlock_eq]; omega
  have hsubH : 0 < subH := by simp only [subH, targetSubBlock_eq]; omega
  · rcases hsat with ⟨α, hα⟩
    obtain ⟨pickA, hpick_lbl⟩ := exists_pickA_of_sat hα
    have hblkT_eq : blkT = 13 + 3 * (n + 4) := treeBlockSize_eq n
    have hblkH_eq : blkH = 12 + 7 * subH := targetBlockSize_eq n
    have hsubH_eq : subH = 1 + 3 * (n + 4) := targetSubBlock_eq n
    have hblkT_d : treeBlockSize n = blkT := rfl
    have hblkH_d : targetBlockSize n = blkH := rfl
    have hsubH_d : targetSubBlock n = subH := rfl
    have hboundH (a0 : ℕ) (ha0 : a0 < 7) (r0 : ℕ) (hr0 : r0 < subH) :
        12 + a0 * subH + r0 < blkH := by
      have : a0 * subH + subH ≤ 7 * subH := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right subH ha0
      omega
    have hcT_lt (w : ℕ) (hw0 : w ≠ 0) (hw : w < (threeSATTree n cls).numVerts) :
        (w - 1) / blkT < cls.length :=
      Nat.div_lt_of_lt_mul (by
        rw [threeSATTree_numVerts, hblkT_d] at hw
        rw [mul_comm]; exact Nat.sub_lt_left_of_lt_add (by omega) hw)
    let f (u : Fin (threeSATTree n cls).numVerts) : Fin (threeSATTarget n cls).numVerts :=
      if hu0 : u.1 = 0 then ⟨0, by rw [threeSATTarget_numVerts]; omega⟩
      else
        let c : Fin cls.length := ⟨(u.1 - 1) / blkT, hcT_lt u.1 hu0 u.2⟩
        let loc := (u.1 - 1) % blkT
        if h12 : loc < 12 then targetNegEmb cls c ⟨loc + 1, by omega⟩
        else if loc = 12 then targetJunc cls c (pickA c)
        else
          let s : Fin 3 := ⟨(loc - 13) / (n + 4), Nat.div_lt_of_lt_mul (by
            have : loc < blkT := Nat.mod_lt (u.1 - 1) hblkT; omega)⟩
          let p := (loc - 13) % (n + 4)
          targetVarEmb cls c (pickA c) s
            ⟨p + 1, by have : p < n + 4 := Nat.mod_lt (loc - 13) (by omega); omega⟩
    have hf_inj : Injective f := by
      intro u₁ u₂ heq
      have hval := congrArg Fin.val heq
      have hpos : ∀ u : Fin (threeSATTree n cls).numVerts, u.1 ≠ 0 → 0 < (f u).1 := by
        intro u hu
        dsimp only [f]; rw [dite_eq_right hu]
        split_ifs
        · rw [targetNegEmb_val]; simp only [Nat.succ_ne_zero, ↓reduceIte]; omega
        · rw [targetJunc_val]; omega
        · rw [targetVarEmb_val]; split_ifs <;> omega
      by_cases h1 : u₁.1 = 0 <;> by_cases h2 : u₂.1 = 0
      · exact Fin.ext (by omega)
      · have hp2 := hpos u₂ h2
        have hv1 : (f u₁).1 = 0 := by dsimp only [f]; rw [dite_eq_left h1]
        omega
      · have hp1 := hpos u₁ h1
        have hv2 : (f u₂).1 = 0 := by dsimp only [f]; rw [dite_eq_left h2]
        omega
      · have hclause : ∀ u : Fin (threeSATTree n cls).numVerts, (hu : u.1 ≠ 0) →
            ((f u).1 - 1) / blkH = (u.1 - 1) / blkT ∧
            (let loc := (u.1 - 1) % blkT
             let locH := ((f u).1 - 1) % blkH
             if loc < 12 then locH = loc
             else if loc = 12 then locH = 12 + (pickA ⟨(u.1 - 1) / blkT,
               hcT_lt u.1 hu u.2⟩).1 * subH
             else locH = 12 + (pickA ⟨(u.1 - 1) / blkT,
               hcT_lt u.1 hu u.2⟩).1 * subH + 1 + (loc - 13)) := by
          intro u hu
          let c : Fin cls.length := ⟨(u.1 - 1) / blkT, hcT_lt u.1 hu u.2⟩
          let loc := (u.1 - 1) % blkT
          have hloc : loc < blkT := Nat.mod_lt _ hblkT
          by_cases g1 : loc < 12
          · have hfu : (f u).1 - 1 = c.1 * blkH + loc := by
              dsimp only [f]; rw [dite_eq_right hu, dite_eq_left g1, targetNegEmb_val]
              rw [ite_eq_right (Nat.succ_ne_zero _), hblkH_d]
              change 1 + c.1 * blkH + (loc + 1 - 1) - 1 = _; omega
            have h12lt : loc < blkH := by
              have hb0 := hboundH 0 (by decide) 0 hsubH; omega
            have dm := div_mod_block blkH c.1 loc h12lt
            dsimp only; rw [hfu, dm.1, dm.2, ite_eq_left g1]; exact ⟨rfl, rfl⟩
          · by_cases g2 : loc = 12
            · have hfu : (f u).1 - 1 = c.1 * blkH + (12 + (pickA c).1 * subH) := by
                dsimp only [f]
                rw [dite_eq_right hu, dite_eq_right g1, ite_eq_left g2, targetJunc_val,
                  hblkH_d, hsubH_d]
                change 1 + c.1 * blkH + 12 + (pickA c).1 * subH - 1 = _; omega
              have dm := div_mod_block blkH c.1 _ (by
                simpa using hboundH (pickA c).1 (pickA c).2 0 hsubH)
              dsimp only
              rw [hfu, dm.1, dm.2, ite_eq_right g1, ite_eq_left g2]; exact ⟨rfl, rfl⟩
            · have hd3 := Nat.div_add_mod (loc - 13) (n + 4); rw [mul_comm] at hd3
              have hfu : (f u).1 - 1 =
                c.1 * blkH + (12 + (pickA c).1 * subH + (1 + (loc - 13))) := by
                dsimp only [f]
                rw [dite_eq_right hu, dite_eq_right g1, ite_eq_right g2, targetVarEmb_val]
                have hpnz : (⟨(loc - 13) % (n + 4) + 1,
                    Nat.succ_lt_succ (Nat.mod_lt (loc - 13) (by omega))⟩ :
                    Fin (n + 5)).1 ≠ 0 := Nat.succ_ne_zero _
                rw [ite_eq_right hpnz, hblkH_d, hsubH_d]
                change 1 + c.1 * blkH + 12 + (pickA c).1 * subH + 1 +
                  (loc - 13) / (n + 4) * (n + 4) + ((loc - 13) % (n + 4) + 1 - 1) - 1 = _
                omega
              have hsub_lt : 1 + (loc - 13) < subH := by
                have hl : loc < 13 + 3 * (n + 4) := hblkT_eq ▸ hloc
                rw [hsubH_eq]; omega
              have dm := div_mod_block blkH c.1 _
                (hboundH (pickA c).1 (pickA c).2 (1 + (loc - 13)) hsub_lt)
              dsimp only [c, loc] at dm ⊢
              rw [hfu, dm.1, dm.2, ite_eq_right g1, ite_eq_right g2]; exact ⟨rfl, by omega⟩
        obtain ⟨hc1, hl1⟩ := hclause u₁ h1
        obtain ⟨hc2, hl2⟩ := hclause u₂ h2
        rw [hval] at hc1 hl1
        have hceq : (u₁.1 - 1) / blkT = (u₂.1 - 1) / blkT := hc1.symm.trans hc2
        have hleq : (u₁.1 - 1) % blkT = (u₂.1 - 1) % blkT := by
          dsimp only at hl1 hl2; simp only [hceq] at hl1; split_ifs at hl1 hl2 <;> omega
        have d1 := Nat.div_add_mod (u₁.1 - 1) blkT
        have d2 := Nat.div_add_mod (u₂.1 - 1) blkT
        rw [hceq, hleq] at d1
        exact Fin.ext (by omega)
    have hf_par : ∀ (u : Fin (threeSATTree n cls).numVerts), (hu : 0 < u.1) →
        let pd := treeParentDir n cls u.1
        ∃ hp : pd.1 < (threeSATTree n cls).numVerts,
          targetParentDir n cls (f u).1 = ((f ⟨pd.1, hp⟩).1, pd.2) := by
      intro u hu
      have hunz : u.1 ≠ 0 := by omega
      let c : Fin cls.length := ⟨(u.1 - 1) / blkT,
        Nat.div_lt_of_lt_mul (by
          rw [mul_comm]; exact Nat.sub_lt_left_of_lt_add (by omega) u.2)⟩
      let loc := (u.1 - 1) % blkT
      have hc_d : (u.1 - 1) / blkT = c.1 := rfl
      have hloc_d : (u.1 - 1) % blkT = loc := rfl
      have hloc : loc < blkT := Nat.mod_lt _ hblkT
      have hueq : u.1 = 1 + c.1 * blkT + loc := by
        have hd0 := Nat.div_add_mod (u.1 - 1) blkT; rw [mul_comm, hc_d, hloc_d] at hd0; omega
      by_cases g0 : loc = 0
      · have hpd : treeParentDir n cls u.1 = (0, true) := by
          rw [treeParentDir_eq]; simp [hblkT_d, hloc_d, g0]
        refine ⟨by rw [hpd]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) u.2, ?_⟩
        have hfu : (f u).1 = 1 + c.1 * blkH + 0 := by
          have g12 : loc < 12 := by omega
          dsimp only [f]; rw [dite_eq_right hunz, dite_eq_left g12, targetNegEmb_val]
          simp [hblkH_d, hc_d, hloc_d, g0]
        have dm := div_mod_block blkH c.1 0 hblkH
        have hsub : 1 + c.1 * blkH + 0 - 1 = c.1 * blkH + 0 := by omega
        have hfp : (f ⟨(treeParentDir n cls u.1).1,
            by rw [hpd]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) u.2⟩).1 = 0 := by
          simp [f, hpd]
        rw [hfp, hpd, hfu, targetParentDir_eq]
        simp [hblkH_d]
      · have g0b : (loc == 0) = false := beq_false_of_ne g0
        by_cases g12 : loc < 12
        · have hpd : treeParentDir n cls u.1 = (u.1 - 1, decide (loc ≠ cls[c].negCode.1 + 2)) := by
            rw [treeParentDir_eq]; simp [hblkT_d, hc_d, hloc_d, g0b, g12, c.2]
          have hplt : (treeParentDir n cls u.1).1 < (threeSATTree n cls).numVerts := by
            rw [hpd]; exact Nat.lt_of_lt_of_le (by omega) u.2.le
          refine ⟨hplt, ?_⟩
          have hfu : (f u).1 = 1 + c.1 * blkH + loc := by
            dsimp only [f]; rw [dite_eq_right hunz, dite_eq_left g12, targetNegEmb_val]
            simp [hblkH_d, hc_d, hloc_d]
          have hfp : (f ⟨(treeParentDir n cls u.1).1, hplt⟩).1 = 1 + c.1 * blkH + (loc - 1) := by
            have hpnz : (treeParentDir n cls u.1).1 ≠ 0 := by rw [hpd]; omega
            have dm := div_mod_block blkT c.1 (loc - 1) (by omega)
            have hsub : (treeParentDir n cls u.1).1 - 1 = c.1 * blkT + (loc - 1) := by
              rw [hpd]; omega
            have hl1 : ((treeParentDir n cls u.1).1 - 1) % blkT < 12 := by rw [hsub, dm.2]; omega
            dsimp only [f]; rw [dite_eq_right hpnz, dite_eq_left hl1, targetNegEmb_val]
            simp only [Nat.succ_ne_zero, ↓reduceIte, hsub, dm.1, dm.2, hblkH_d, Nat.add_sub_cancel]
          have dmH := div_mod_block blkH c.1 loc (by omega)
          have hsubH' : 1 + c.1 * blkH + loc - 1 = c.1 * blkH + loc := by omega
          rw [hfp, hpd, hfu, targetParentDir_eq]
          simp only [hblkH_d, hsubH', dmH.1, dmH.2, g0b, Bool.false_eq_true, ↓reduceIte, g12,
            c.2, ↓reduceDIte]
          exact Prod.ext (by omega) rfl
        · by_cases ge12 : loc = 12
          · have hpd : treeParentDir n cls u.1 = (u.1 - 1, true) := by
              rw [treeParentDir_eq]; simp [hblkT_d, hloc_d, ge12]
            have hplt : (treeParentDir n cls u.1).1 < (threeSATTree n cls).numVerts := by
              rw [hpd]; exact Nat.lt_of_lt_of_le (by omega) u.2.le
            refine ⟨hplt, ?_⟩
            have hfu : (f u).1 = 1 + c.1 * blkH + 12 + (pickA c).1 * subH := by
              dsimp only [f]
              rw [dite_eq_right hunz, dite_eq_right g12, ite_eq_left ge12, targetJunc_val]
            have hfp : (f ⟨(treeParentDir n cls u.1).1, hplt⟩).1 = 1 + c.1 * blkH + 11 := by
              have hpnz : (treeParentDir n cls u.1).1 ≠ 0 := by rw [hpd]; omega
              have dm := div_mod_block blkT c.1 11 (by omega)
              have hsub : (treeParentDir n cls u.1).1 - 1 = c.1 * blkT + 11 := by rw [hpd]; omega
              have hl1 : ((treeParentDir n cls u.1).1 - 1) % blkT < 12 := by rw [hsub, dm.2]; omega
              dsimp only [f]; rw [dite_eq_right hpnz, dite_eq_left hl1, targetNegEmb_val]
              simp only [Nat.succ_ne_zero, ↓reduceIte, hsub, dm.1, dm.2, hblkH_d,
                Nat.add_sub_cancel]
            have dmH := div_mod_block blkH c.1 (12 + (pickA c).1 * subH)
              (by simpa using hboundH (pickA c).1 (pickA c).2 0 hsubH)
            have dmS := div_mod_block subH (pickA c).1 0 hsubH
            have hsubH' : 1 + c.1 * blkH + 12 + (pickA c).1 * subH - 1 =
                c.1 * blkH + (12 + (pickA c).1 * subH) := by omega
            have hnzH : (12 + (pickA c).1 * subH == 0) = false := beq_false_of_ne (by omega)
            have hn12H : ¬ 12 + (pickA c).1 * subH < 12 := by omega
            have hs12 : 12 + (pickA c).1 * subH - 12 = (pickA c).1 * subH + 0 := by omega
            rw [hfp, hpd, hfu, targetParentDir_eq]
            simp [hblkH_d, hsubH_d, hsubH', dmH.1, dmH.2, hnzH, hn12H, hs12]
          · have ge12b : (loc == 12) = false := beq_false_of_ne ge12
            let s : Fin 3 := ⟨(loc - 13) / (n + 4), Nat.div_lt_of_lt_mul (by omega)⟩
            let p := (loc - 13) % (n + 4)
            have hs_d : (loc - 13) / (n + 4) = s.1 := rfl
            have hp_d : (loc - 13) % (n + 4) = p := rfl
            have hp4 : p < n + 4 := Nat.mod_lt _ (by omega)
            have hs2 : s.1 * (n + 4) ≤ 2 * (n + 4) := Nat.mul_le_mul_right _ (by omega)
            have hloc_eq : loc = 13 + s.1 * (n + 4) + p := by
              have hd3 := Nat.div_add_mod (loc - 13) (n + 4); rw [mul_comm, hs_d, hp_d] at hd3
              omega
            have hfu : (f u).1 =
                1 + c.1 * blkH + 12 + (pickA c).1 * subH + 1 + s.1 * (n + 4) + p := by
              dsimp only [f]
              rw [dite_eq_right hunz, dite_eq_right g12, ite_eq_right ge12, targetVarEmb_val]
              simp only [Nat.add_sub_cancel]; rfl
            let remH := 1 + s.1 * (n + 4) + p
            let locH := 12 + (pickA c).1 * subH + remH
            have hremH : remH < subH := by dsimp only [remH]; omega
            have dmH := div_mod_block blkH c.1 locH (hboundH (pickA c).1 (pickA c).2 remH hremH)
            have dmS := div_mod_block subH (pickA c).1 remH hremH
            have dmV := div_mod_block (n + 4) s.1 p hp4
            have hsubH' : 1 + c.1 * blkH + 12 + (pickA c).1 * subH + 1 + s.1 * (n + 4) + p - 1 =
                c.1 * blkH + locH := by dsimp [locH, remH]; omega
            have hnzH : (locH == 0) = false := beq_false_of_ne (by dsimp [locH]; omega)
            have hn12H : ¬ locH < 12 := by dsimp [locH]; omega
            have hs12 : locH - 12 = (pickA c).1 * subH + remH := by dsimp [locH]; omega
            have hrzH : (remH == 0) = false := beq_false_of_ne (by dsimp [remH]; omega)
            have hr1H : remH - 1 = s.1 * (n + 4) + p := by dsimp [remH]; omega
            have hce_of : ∀ (w : ℕ) (hw0 : w ≠ 0) (hw : w < (threeSATTree n cls).numVerts),
                (w - 1) / blkT = c.1 →
                (⟨(w - 1) / blkT, hcT_lt w hw0 hw⟩ : Fin cls.length) = c :=
              fun _ _ _ hdiv ↦ Fin.ext hdiv
            by_cases gp0 : p = 0
            · have hpd : treeParentDir n cls u.1 = (1 + c.1 * blkT + 12, true) := by
                rw [treeParentDir_eq]; simp [hblkT_d, hc_d, hloc_d, hp_d, g0b, g12, ge12b, gp0]
              have hplt : (treeParentDir n cls u.1).1 < (threeSATTree n cls).numVerts := by
                rw [hpd]; exact Nat.lt_of_lt_of_le (by omega) u.2.le
              refine ⟨hplt, ?_⟩
              have hfp : (f ⟨(treeParentDir n cls u.1).1, hplt⟩).1 =
                  1 + c.1 * blkH + 12 + (pickA c).1 * subH := by
                have hpnz : (treeParentDir n cls u.1).1 ≠ 0 := by rw [hpd]; omega
                have dm := div_mod_block blkT c.1 12 (by omega)
                have hsub : (treeParentDir n cls u.1).1 - 1 = c.1 * blkT + 12 := by
                  rw [hpd]; omega
                have hn12' : ¬ ((treeParentDir n cls u.1).1 - 1) % blkT < 12 := by
                  rw [hsub, dm.2]; omega
                have he12' : ((treeParentDir n cls u.1).1 - 1) % blkT = 12 := by rw [hsub, dm.2]
                have hce := hce_of _ hpnz hplt (hsub ▸ dm.1)
                dsimp only [f]
                rw [dite_eq_right hpnz, dite_eq_right hn12', ite_eq_left he12', targetJunc_val,
                  hce]
              rw [hfp, hpd, hfu, targetParentDir_eq]
              simp only [hblkH_d, hsubH_d, hsubH', dmH.1, dmH.2, hnzH, Bool.false_eq_true,
                ↓reduceIte, hn12H, hs12, dmS.1, dmS.2, hrzH, hr1H, dmV.2]
              simp [gp0]
            · have gp0b : (p == 0) = false := beq_false_of_ne gp0
              have hpd : treeParentDir n cls u.1 =
                  (u.1 - 1, decide (p ≠ (cls[c].varAt s).1 + 2)) := by
                rw [treeParentDir_eq]
                simp [hblkT_d, hc_d, hloc_d, hs_d, hp_d, g0b, g12, ge12b, gp0b, c.2, s.2]
              have hplt : (treeParentDir n cls u.1).1 < (threeSATTree n cls).numVerts := by
                rw [hpd]; exact Nat.lt_of_lt_of_le (by omega) u.2.le
              refine ⟨hplt, ?_⟩
              have hfp : (f ⟨(treeParentDir n cls u.1).1, hplt⟩).1 = (f u).1 - 1 := by
                have hpnz : (treeParentDir n cls u.1).1 ≠ 0 := by rw [hpd]; omega
                have hloc1 : loc - 1 < blkT := by omega
                have dm := div_mod_block blkT c.1 (loc - 1) hloc1
                have dmv := div_mod_block (n + 4) s.1 (p - 1) (by omega)
                have hsub : (treeParentDir n cls u.1).1 - 1 = c.1 * blkT + (loc - 1) := by
                  rw [hpd]; omega
                have hn12' : ¬ ((treeParentDir n cls u.1).1 - 1) % blkT < 12 := by
                  rw [hsub, dm.2]; omega
                have hne12' : ((treeParentDir n cls u.1).1 - 1) % blkT ≠ 12 := by
                  rw [hsub, dm.2]; omega
                have hs13 : loc - 1 - 13 = s.1 * (n + 4) + (p - 1) := by omega
                have hce := hce_of _ hpnz hplt (hsub ▸ dm.1)
                dsimp only [f]
                rw [dite_eq_right hpnz, dite_eq_right hn12', ite_eq_right hne12', targetVarEmb_val,
                  hce, hfu]
                have hp1_nz : (((treeParentDir n cls u.1).1 - 1) % blkT - 13) % (n + 4) + 1 ≠ 0 :=
                  Nat.succ_ne_zero _
                dsimp only; rw [ite_eq_right hp1_nz]
                simp only [hblkH_d, hsubH_d, hsub, dm.2, hs13, dmv.1, dmv.2, Nat.add_sub_cancel]
                omega
              rw [hfp, hpd, hfu, targetParentDir_eq]
              simp only [hblkH_d, hsubH_d, hsubH', dmH.1, dmH.2, hnzH, Bool.false_eq_true,
                ↓reduceIte, hn12H, hs12, dmS.2, hrzH, hr1H, dmV.1, dmV.2, gp0b, c.2, s.2,
                and_self, ↓reduceDIte, Prod.mk.injEq]
              exact ⟨trivial, rfl⟩
    have hf_leaf : ∀ (u : Fin (threeSATTree n cls).numVerts) (vx : ℕ) (b : Bool),
        targetLeafInfo n cls (f u).1 = some (vx, b) →
        ∃ hlt : vx < n, b = α ⟨vx, hlt⟩ := by
      intro u vx b hlf; clear hf_inj hf_par
      by_cases hu0 : u.1 = 0
      · have hfu0 : (f u).1 = 0 := by dsimp only [f]; rw [dite_eq_left hu0]
        rw [hfu0, targetLeafInfo_eq] at hlf; simp at hlf
      let c : Fin cls.length := ⟨(u.1 - 1) / blkT, hcT_lt u.1 hu0 u.2⟩
      let loc := (u.1 - 1) % blkT
      have hloc : loc < blkT := Nat.mod_lt _ hblkT
      by_cases g12 : loc < 12
      · have hfu : (f u).1 = 1 + c.1 * blkH + loc := by
          dsimp only [f]; rw [dite_eq_right hu0, dite_eq_left g12, targetNegEmb_val,
            ite_eq_right (Nat.succ_ne_zero _), hblkH_d]; rfl
        have dm := div_mod_block blkH c.1 loc
          (by have := hboundH 0 (by decide) 0 hsubH; omega)
        have hnz : (f u).1 ≠ 0 := by omega
        have hsub : (f u).1 - 1 = c.1 * blkH + loc := by omega
        rw [targetLeafInfo_eq] at hlf
        simp [hblkH_d, hnz, hsub, dm.1, dm.2, c.2, g12] at hlf
      by_cases ge12 : loc = 12
      · have hfu : (f u).1 = 1 + c.1 * blkH + 12 + (pickA c).1 * subH := by
          dsimp only [f]
          rw [dite_eq_right hu0, dite_eq_right g12, ite_eq_left ge12, targetJunc_val]
        have dm := div_mod_block blkH c.1 (12 + (pickA c).1 * subH)
          (by simpa using hboundH (pickA c).1 (pickA c).2 0 hsubH)
        have hnz : (f u).1 ≠ 0 := by omega
        have hsub : (f u).1 - 1 = c.1 * blkH + (12 + (pickA c).1 * subH) := by omega
        have hn12 : ¬ 12 + (pickA c).1 * subH < 12 := by omega
        have hs12 : 12 + (pickA c).1 * subH - 12 = (pickA c).1 * subH := by omega
        rw [targetLeafInfo_eq] at hlf
        simp [hblkH_d, hsubH_d, hnz, hsub, dm.1, dm.2, c.2, hn12, hs12] at hlf
      let s : Fin 3 := ⟨(loc - 13) / (n + 4), Nat.div_lt_of_lt_mul (by omega)⟩
      let p := (loc - 13) % (n + 4)
      have hp4 : p < n + 4 := Nat.mod_lt _ (by omega)
      have hs2 : s.1 * (n + 4) ≤ 2 * (n + 4) := Nat.mul_le_mul_right _ (by omega)
      have hfu : (f u).1 = 1 + c.1 * blkH + 12 + (pickA c).1 * subH + 1 + s.1 * (n + 4) + p := by
        dsimp only [f]; rw [dite_eq_right hu0, dite_eq_right g12, ite_eq_right ge12,
          targetVarEmb_val]
        simp only [Nat.add_sub_cancel]; rfl
      let remH := 1 + s.1 * (n + 4) + p
      let locH := 12 + (pickA c).1 * subH + remH
      have hremH : remH < subH := by dsimp [remH]; omega
      have dmH := div_mod_block blkH c.1 locH (hboundH (pickA c).1 (pickA c).2 remH hremH)
      have dmS := div_mod_block subH (pickA c).1 remH hremH
      have dmV := div_mod_block (n + 4) s.1 p hp4
      have hnz : (f u).1 ≠ 0 := by omega
      have hsub : (f u).1 - 1 = c.1 * blkH + locH := by dsimp [locH, remH]; omega
      have hn12 : ¬ locH < 12 := by dsimp [locH]; omega
      have hs12 : locH - 12 = (pickA c).1 * subH + remH := by dsimp [locH]; omega
      have hrz : remH ≠ 0 := by dsimp [remH]; omega
      have hr1 : remH - 1 = s.1 * (n + 4) + p := by dsimp [remH]; omega
      rw [targetLeafInfo_eq] at hlf
      simp only [hblkH_d, hsubH_d, hnz, ↓reduceIte, hsub, dmH.1, dmH.2, c.2, hn12, ↓reduceDIte,
        hs12, dmS.1, dmS.2, (pickA c).2, hrz, hr1, dmV.1, dmV.2, s.2] at hlf
      by_cases hpn3 : p = n + 3
      · simp only [hpn3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlf
        rcases hlf with ⟨hvx, hb⟩
        exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq hvx.symm) (cls[c.1].varAt _).2,
          hb.symm.trans ((hpick_lbl c _ _).trans (congrArg α (Fin.ext hvx)))⟩
      · simp only [hpn3, ↓reduceIte] at hlf; cases hlf
    refine ⟨⟨f, fun r t ↦ ?_⟩⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    let zeroT : Fin (threeSATTree n cls).numVerts := ⟨0, by rw [threeSATTree_numVerts]; omega⟩
    let t0 : Fin (threeSATTree n cls).numVerts := t 0
    let t1 : Fin (threeSATTree n cls).numVerts := t 1
    have hno_cross : ¬ targetCrossAdj n cls (f t0).1 (f t1).1 := by
      intro hcr
      obtain ⟨v, htr, hfl⟩ := targetCrossAdj_ends hcr
      obtain ⟨_, h1'⟩ := hf_leaf t0 v true htr
      obtain ⟨_, h2'⟩ := hf_leaf t1 v false hfl
      exact Bool.false_ne_true (h2'.trans h1'.symm)
    have hf0 : (f zeroT).1 = 0 := by dsimp only [f, zeroT]; rfl
    generalize f = f0 at hf_inj hf_par hf_leaf hno_cross hf0 ⊢; clear f
    let f := f0
    have htree_iff : (threeSATTree n cls).struct.interp 0 ![t0, t1] = .one ↔
        targetTreeAdj n cls (f t0).1 (f t1).1 := by
      rw [threeSATTree_interp, targetTreeAdj_eq]
      constructor
      · intro hone
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hone
        have hcond :
            0 < t1.1 ∧ t0.1 = (treeParentDir n cls t1.1).1 ∧
              (treeParentDir n cls t1.1).2 = true ∨
            0 < t0.1 ∧ t1.1 = (treeParentDir n cls t0.1).1 ∧
              (treeParentDir n cls t0.1).2 = false := by
          by_contra hnc; simp only [hnc, ↓reduceIte] at hone; exact Poset01.noConfusion hone
        rcases hcond with ⟨hy, hx, hd⟩ | ⟨hx, hy, hd⟩
        · obtain ⟨hp, hpd⟩ := hf_par t1 hy
          have hfeq : f t0 = f ⟨_, hp⟩ := congrArg f (Fin.ext hx)
          have hpos : 0 < (f t1).1 := by
            by_contra h0; dsimp only [f] at h0
            have he := hf_inj (a₁ := t1) (a₂ := zeroT) (Fin.ext (by rw [hf0]; omega))
            exact absurd (congrArg Fin.val he) (by dsimp only [zeroT]; omega)
          exact Or.inl ⟨hpos, by rw [hpd, hfeq], by rw [hpd]; exact hd⟩
        · obtain ⟨hp, hpd⟩ := hf_par t0 hx
          have hfeq : f t1 = f ⟨_, hp⟩ := congrArg f (Fin.ext hy)
          have hpos : 0 < (f t0).1 := by
            by_contra h0; dsimp only [f] at h0
            have he := hf_inj (a₁ := t0) (a₂ := zeroT) (Fin.ext (by rw [hf0]; omega))
            exact absurd (congrArg Fin.val he) (by dsimp only [zeroT]; omega)
          exact Or.inr ⟨hpos, by rw [hpd, hfeq], by rw [hpd]; exact hd⟩
      · intro ht
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        apply ite_eq_left
        rcases ht with ⟨hy, hx, hd⟩ | ⟨hx, hy, hd⟩
        · have ht1_pos : 0 < t1.1 := by
            by_contra h0
            have he : t1 = zeroT := Fin.ext (by dsimp only [zeroT]; omega)
            rw [he, hf0] at hy; omega
          obtain ⟨_, hpd⟩ := hf_par t1 ht1_pos
          rw [hpd] at hx hd
          exact Or.inl ⟨ht1_pos, congrArg Fin.val (hf_inj (Fin.ext hx)), hd⟩
        · have ht0_pos : 0 < t0.1 := by
            by_contra h0
            have he : t0 = zeroT := Fin.ext (by dsimp only [zeroT]; omega)
            rw [he, hf0] at hx; omega
          obtain ⟨_, hpd⟩ := hf_par t0 ht0_pos
          rw [hpd] at hy hd
          exact Or.inr ⟨ht0_pos, congrArg Fin.val (hf_inj (Fin.ext hy)), hd⟩
    have hH01 : (threeSATTarget n cls).struct.interp 0 ![f t0, f t1] = .zero ∨
        (threeSATTarget n cls).struct.interp 0 ![f t0, f t1] = .one := by
      rw [threeSATTarget_interp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases Classical.em _ with hc | hc <;>
        [exact Or.inr (ite_eq_left hc); exact Or.inl (ite_eq_right hc)]
    have ht_eq : t = ![t0, t1] := by ext i; fin_cases i <;> rfl
    have hft_eq : f ∘ ![t0, t1] = ![f t0, f t1] := by ext i; fin_cases i <;> rfl
    change poset01EmbedStar ((threeSATTree n cls).struct.interp 0 t) ≤
      (threeSATTarget n cls).struct.interp 0 (f ∘ t)
    rw [ht_eq, hft_eq]
    cases hT : (threeSATTree n cls).struct.interp 0 ![t0, t1]
    · have hn1 : (threeSATTarget n cls).struct.interp 0 ![f t0, f t1] ≠ .one := by
        intro h1
        rcases (target_edge_iff (f t0) (f t1)).mp h1 with ht | hc
        · have := htree_iff.mpr ht; rw [hT] at this; cases this
        · exact hno_cross hc
      rcases hH01 with hH | hH
      · rw [hH]; rfl
      · exact (hn1 hH).elim
    · have hH : (threeSATTarget n cls).struct.interp 0 ![f t0, f t1] = .one :=
        (target_edge_iff _ _).mpr (Or.inl (htree_iff.mp hT))
      rw [hH]; rfl

private def targetTreeDigraph (n : ℕ) (cls : List (Clause3 n)) :
    _root_.Digraph (Fin (threeSATTarget n cls).numVerts) :=
  ⟨fun u v ↦ targetTreeAdj n cls u.1 v.1⟩

private theorem targetSub_lt {n s p : ℕ} (hs : s < 3) (hp : p < n + 4) :
    1 + s * (n + 4) + p < targetSubBlock n := by
  have hm : s * (n + 4) ≤ 2 * (n + 4) := Nat.mul_le_mul_right (n + 4) (by omega)
  rw [targetSubBlock_eq]; omega

private theorem targetBlk_lt {n a r : ℕ} (ha : a < 7) (hr : r < targetSubBlock n) :
    12 + a * targetSubBlock n + r < targetBlockSize n := by
  have hm : a * targetSubBlock n ≤ 6 * targetSubBlock n :=
    Nat.mul_le_mul_right (targetSubBlock n) (by omega)
  rw [targetBlockSize_eq]; omega

private theorem targetClause_lt {n : ℕ} {cls : List (Clause3 n)}
    (y : Fin (threeSATTarget n cls).numVerts) (hy : y.1 ≠ 0) :
    (y.1 - 1) / targetBlockSize n < cls.length :=
  Nat.div_lt_of_lt_mul (by
    have h2 : y.1 < 1 + cls.length * targetBlockSize n := threeSATTarget_numVerts n cls ▸ y.2
    rw [mul_comm]; exact Nat.sub_lt_left_of_lt_add (by omega) h2)

private theorem targetJunc_level {n : ℕ} {cls : List (Clause3 n)}
    (c' : Fin cls.length) (a : Fin 7) :
    targetLevel n cls (targetJunc cls c' a) = 11 := by
  have hsub : 0 < targetSubBlock n := by rw [targetSubBlock_eq]; omega
  have dm1 := div_mod_block (targetBlockSize n) c'.1 (12 + a.1 * targetSubBlock n)
    (by simpa using targetBlk_lt a.2 hsub)
  have dm2 := div_mod_block (targetSubBlock n) a.1 0 hsub
  rw [targetLevel_eq, targetJunc_val]
  have hnz : 1 + c'.1 * targetBlockSize n + 12 + a.1 * targetSubBlock n ≠ 0 := by omega
  have hs1 : 1 + c'.1 * targetBlockSize n + 12 + a.1 * targetSubBlock n - 1 =
      c'.1 * targetBlockSize n + (12 + a.1 * targetSubBlock n) := by omega
  have hn12 : ¬ 12 + a.1 * targetSubBlock n < 12 := by omega
  simp [hs1, dm1.1, dm1.2, c'.2, hn12]

/-- Steps A--B of `threeSAT_satisfiable_of_mpGraph`: each clause's negation path and junction map
to `targetJunc cls c' a` for some clause `c'` with matching `negCode` and some `a : Fin 7`. -/
private theorem threeSAT_clause_junc (n : ℕ) (cls : List (Clause3 n))
    (h : (lift01ToStar (threeSATTree n cls)).struct.Hom (threeSATTarget n cls).struct)
    (c : Fin cls.length) :
    ∃ (c' : Fin cls.length) (a : Fin 7),
      cls[c'].negCode = cls[c].negCode ∧ h (treeJunc cls c) = targetJunc cls c' a := by
  let blkH := targetBlockSize n; let subH := targetSubBlock n
  have hblkH : 0 < blkH := by simp only [blkH, targetBlockSize_eq, targetSubBlock_eq]; omega
  have hsubH : 0 < subH := by simp only [subH, targetSubBlock_eq]; omega
  have hroot := lem_root2root n cls h
  have h1 : ∀ x y, (threeSATTree n cls).struct.interp 0 ![x, y] = .one →
      (threeSATTarget n cls).struct.interp 0 ![h x, h y] = .one :=
    fun x y hxy ↦ (threeSAT_hom_adj_iff h x y).mp hxy
  have hneg_tree : ∀ j k : Fin 13, (negPath cls[c].negCode).Adj j k →
      targetTreeAdj n cls (h (treeNegEmb cls c j)).1 (h (treeNegEmb cls c k)).1 :=
    (srp_maps_to_treeAdj (by omega) (by have := cls[c].negCode.2; omega)
      (fun k ↦ h (treeNegEmb cls c k))
      (fun j k hadj ↦ h1 _ _ (treeNegEmb_hom cls c hadj))).2
      ⟨h (treeJunc cls c), h1 _ _ (treeJunc_arc cls c)⟩
  have hneg_lvl : ∀ k : Fin 13,
      targetLevel n cls (h (treeNegEmb cls c k)) =
        singleReversedLevel 12 (cls[c].negCode.1 + 2) k := by
    intro k
    let nh : PaperLib.Digraph.Hom (singleReversedPath 12 (cls[c].negCode.1 + 2))
        (targetTreeDigraph n cls) :=
      ⟨fun p ↦ h (treeNegEmb cls c p),
        fun {a b} hab ↦ hneg_tree a b ((negPath_eq cls[c].negCode).symm ▸ hab)⟩
    have hd := potential_sub_eq_singleReversedLevel_sub nh (targetLevel n cls)
      (fun {u v} ht ↦ by have := targetLevel_treeAdj (n := n) (cls := cls) u v ht; omega) 0 k
    have h0r : h (treeNegEmb cls c 0) =
      ⟨0, by simp only [threeSATTarget_numVerts]; omega⟩ := hroot
    change targetLevel n cls (h (treeNegEmb cls c k)) -
      targetLevel n cls (h (treeNegEmb cls c 0)) = _ at hd
    have h0_lvl : targetLevel n cls ⟨0, by simp only [threeSATTarget_numVerts]; omega⟩ = 0 := by
      rw [targetLevel_eq]; rfl
    rw [h0r, h0_lvl, singleReversedLevel_zero] at hd; omega
  have h01_t := hneg_tree 0 1 ((srpAdjNat_iff _ _).mp (by
    rw [srpAdjNat_eq, decide_eq_true_eq]; exact Or.inl ⟨rfl, by dsimp; omega⟩))
  have h1_nz : (h (treeNegEmb cls c 1)).1 ≠ 0 := fun e ↦ by
    have h1l := hneg_lvl 1; rw [targetLevel_eq, ite_eq_left e] at h1l
    simp only [srl_eq_ite, Fin.val_one] at h1l; split_ifs at h1l <;> omega
  let c' : Fin cls.length :=
    ⟨((h (treeNegEmb cls c 1)).1 - 1) / blkH, targetClause_lt (h (treeNegEmb cls c 1)) h1_nz⟩
  have hneg_in : ∀ k : Fin 13, ∃ q : Fin 13, h (treeNegEmb cls c k) =
    targetNegEmb cls c' q := by
    suffices hind : ∀ m : ℕ, (hm : m ≤ 12) →
        ∃ q : Fin 13, h (treeNegEmb cls c ⟨m, by omega⟩) = targetNegEmb cls c' q from
      fun k ↦ hind k.1 (by omega)
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨0, hroot⟩
    | succ m ih =>
      intro hm
      by_cases hm0' : m = 0
      · subst hm0'
        refine ⟨1, Fin.ext ?_⟩
        have hl1 : ((h (treeNegEmb cls c 1)).1 - 1) % blkH = 0 := by
          have hr0v : (h (treeNegEmb cls c 0)).1 = 0 := congrArg Fin.val hroot
          rcases h01_t with ⟨_, hx, _⟩ | ⟨hx, _, _⟩
          · rw [hr0v, targetParentDir_eq] at hx
            dsimp only at hx
            by_cases g1 : (((h (treeNegEmb cls c 1)).1 - 1) % targetBlockSize n == 0) = true
            · exact beq_iff_eq.mp g1
            · rw [ite_eq_right g1] at hx
              have hloc_pos : 0 < ((h (treeNegEmb cls c 1)).1 - 1) % blkH := by
                by_contra hz; exact g1 (beq_iff_eq.mpr (by dsimp [blkH] at hz; omega))
              have d1 := Nat.div_add_mod ((h (treeNegEmb cls c 1)).1 - 1) blkH
              rw [mul_comm] at d1
              by_cases g2 : ((h (treeNegEmb cls c 1)).1 - 1) % targetBlockSize n < 12
              · rw [ite_eq_left g2] at hx; dsimp [blkH] at *; omega
              · rw [ite_eq_right g2] at hx
                split_ifs at hx <;> dsimp [blkH, subH] at * <;> omega
          · rw [hr0v] at hx; omega
        have d1 := Nat.div_add_mod ((h (treeNegEmb cls c 1)).1 - 1) blkH
        rw [mul_comm] at d1; rw [targetNegEmb_val, ite_eq_right (by decide)]
        dsimp [c', blkH] at *; omega
      · obtain ⟨qm, hqm⟩ := ih (by omega)
        have hqm_pos : 1 ≤ qm.1 := by
          by_contra h0; have hq0 : qm = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          have hl := hneg_lvl ⟨m, by omega⟩
          rw [hqm, hq0, targetLevel_eq, targetNegEmb_val] at hl
          simp only [srl_eq_ite, Fin.val_zero, ↓reduceIte] at hl
          split_ifs at hl <;> omega
        have hlu := hneg_lvl ⟨m + 1, by omega⟩
        have hlu_bd : 1 ≤ targetLevel n cls (h (treeNegEmb cls c ⟨m + 1, by omega⟩)) ∧
            targetLevel n cls (h (treeNegEmb cls c ⟨m + 1, by omega⟩)) ≤ 10 := by
          rw [hlu]; have := cls[c].negCode.2; simp only [srl_eq_ite]; split_ifs <;> omega
        have hunz : (h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 ≠ 0 := fun e ↦ by
          rw [targetLevel_eq, ite_eq_left e] at hlu_bd; omega
        have hul12 : ((h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 - 1) % blkH < 12 := by
          by_contra hge
          have hcu := targetClause_lt (h (treeNegEmb cls c ⟨m + 1, by omega⟩)) hunz
          rw [targetLevel_eq, ite_eq_right hunz] at hlu_bd
          dsimp only [blkH] at hge
          simp only [hcu, hge, ↓reduceDIte] at hlu_bd
          split_ifs at hlu_bd with r1 r2
          · omega
          · have hv2 :=
              (cls[((h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 - 1) / targetBlockSize n].varAt
                ⟨_, r2⟩).2
            simp only [srl_eq_ite] at hlu_bd; split_ifs at hlu_bd <;> omega
          · omega
        have hlink : targetTreeAdj n cls (h (treeNegEmb cls c ⟨m, by omega⟩)).1
            (h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 ∨
          targetTreeAdj n cls (h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1
            (h (treeNegEmb cls c ⟨m, by omega⟩)).1 := by
          by_cases hmr : m = cls[c].negCode.1 + 2
          · exact Or.inr (hneg_tree ⟨m + 1, by omega⟩ ⟨m, by omega⟩
              ((srpAdjNat_iff _ _).mp (by
                rw [srpAdjNat_eq, decide_eq_true_eq]
                exact Or.inr ⟨congrArg Nat.succ hmr, hmr⟩)))
          · exact Or.inl (hneg_tree ⟨m, by omega⟩ ⟨m + 1, by omega⟩
              ((srpAdjNat_iff _ _).mp (by
                rw [srpAdjNat_eq, decide_eq_true_eq]; exact Or.inl ⟨rfl, hmr⟩)))
        have hpar12 : ∀ z : ℕ, z ≠ 0 → 0 < (z - 1) % blkH → (z - 1) % blkH < 12 →
            (targetParentDir n cls z).1 = z - 1 := fun z _ hp hl ↦ by
          have hnzb : ((z - 1) % blkH == 0) = false := beq_false_of_ne (by omega)
          simp [targetParentDir_eq, blkH, hnzb, hl]
        have hpar0 : ∀ z : ℕ, z ≠ 0 → (z - 1) % blkH = 0 →
            (targetParentDir n cls z).1 = 0 := fun z _ hz ↦ by
          simp [targetParentDir_eq, blkH, hz]
        have hqm_val : (h (treeNegEmb cls c ⟨m, by omega⟩)).1 =
            1 + c'.1 * blkH + (qm.1 - 1) := by
          rw [hqm, targetNegEmb_val, ite_eq_right (show qm.1 ≠ 0 by omega)]
        have hdiff1 : (h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 =
            (h (treeNegEmb cls c ⟨m, by omega⟩)).1 + 1 ∨
          (h (treeNegEmb cls c ⟨m, by omega⟩)).1 =
            (h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 + 1 := by
          let v1 := (h (treeNegEmb cls c ⟨m, by omega⟩)).1
          let v2 := (h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1
          have hv1_mod : (v1 - 1) % blkH = qm.1 - 1 := by
            have dm := div_mod_block blkH c'.1 (qm.1 - 1)
              (by simp only [blkH, targetBlockSize_eq, targetSubBlock_eq]; omega)
            have hs : v1 - 1 = c'.1 * blkH + (qm.1 - 1) := by dsimp [v1]; omega
            rw [hs, dm.2]
          rcases hlink with (⟨_, hx, _⟩ | ⟨_, hy, _⟩) | (⟨_, hy, _⟩ | ⟨_, hx, _⟩)
          · by_cases hv2z : (v2 - 1) % blkH = 0
            · have := hpar0 v2 hunz hv2z; dsimp [v1, v2] at *; omega
            · have := hpar12 v2 hunz (by omega) hul12; dsimp [v1, v2] at *; omega
          · by_cases hv1z : qm.1 - 1 = 0
            · have := hpar0 v1 (by dsimp [v1]; omega) (by omega); dsimp [v1, v2] at *; omega
            · have := hpar12 v1 (by dsimp [v1]; omega) (by omega) (by omega)
              dsimp [v1, v2] at *; omega
          · by_cases hv1z : qm.1 - 1 = 0
            · have := hpar0 v1 (by dsimp [v1]; omega) (by omega); dsimp [v1, v2] at *; omega
            · have := hpar12 v1 (by dsimp [v1]; omega) (by omega) (by omega)
              dsimp [v1, v2] at *; omega
          · by_cases hv2z : (v2 - 1) % blkH = 0
            · have := hpar0 v2 hunz hv2z; dsimp [v1, v2] at *; omega
            · have := hpar12 v2 hunz (by omega) hul12; dsimp [v1, v2] at *; omega
        have huc : ((h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 - 1) / blkH = c'.1 := by
          rcases hdiff1 with hd | hd
          · have hlt : qm.1 < 12 := by
              by_contra hge
              have dm := div_mod_block blkH c'.1 12
                (by simp only [blkH, targetBlockSize_eq, targetSubBlock_eq]; omega)
              have hs : (h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 - 1 = c'.1 * blkH + 12 := by
                omega
              rw [hs, dm.2] at hul12; omega
            have dm := div_mod_block blkH c'.1 qm.1
              (by simp only [blkH, targetBlockSize_eq, targetSubBlock_eq]; omega)
            have hs : (h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 - 1 = c'.1 * blkH + qm.1 := by
              omega
            rw [hs, dm.1]
          · have hpos' : 1 ≤ qm.1 - 1 := by
              by_contra h0
              have hq1 : qm.1 = 1 := by omega
              by_cases hc0' : c'.1 = 0
              · simp only [hc0', zero_mul, hq1, tsub_self, add_zero] at hqm_val; omega
              · have dm := div_mod_block blkH (c'.1 - 1) (blkH - 1) (by omega)
                have hs : (h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 - 1 =
                    (c'.1 - 1) * blkH + (blkH - 1) := by
                  have : c'.1 * blkH = (c'.1 - 1) * blkH + blkH := by
                    cases hc' : c'.1 <;> [omega; simp [Nat.succ_mul]]
                  omega
                rw [hs, dm.2] at hul12
                have h12b : 12 < blkH := by
                  have hb := targetBlockSize_eq n; change 12 < targetBlockSize n; omega
                omega
            have h12b : 12 < blkH := by
              have hb := targetBlockSize_eq n; change 12 < targetBlockSize n; omega
            have hqm2 : qm.1 - 2 < blkH := by have := qm.2; omega
            have dm := div_mod_block blkH c'.1 (qm.1 - 2) hqm2
            have hs : (h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 - 1 =
                c'.1 * blkH + (qm.1 - 2) := by omega
            rw [hs, dm.1]
        let locu := ((h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 - 1) % blkH
        refine ⟨⟨locu + 1, by omega⟩, Fin.ext ?_⟩
        have d1 := Nat.div_add_mod ((h (treeNegEmb cls c ⟨m + 1, by omega⟩)).1 - 1) blkH
        rw [mul_comm] at d1
        rw [targetNegEmb_val, ite_eq_right (Nat.succ_ne_zero _)]
        change _ = 1 + c'.1 * blkH + (locu + 1 - 1)
        rw [← huc]; dsimp only [locu]; omega
  choose qn hqn using hneg_in
  have hneg_adj : ∀ a b : Fin 13,
      targetTreeAdj n cls (targetNegEmb cls c' a).1 (targetNegEmb cls c' b).1 →
      (negPath cls[c'].negCode).Adj a b := by
    intro a b ht
    rw [negPath_eq, ← srpAdjNat_iff]
    simp only [srpAdjNat_eq, decide_eq_true_eq]
    have hpd_n : ∀ x : Fin 13, x.1 ≠ 0 →
        targetParentDir n cls (targetNegEmb cls c' x).1 =
          ((targetNegEmb cls c' ⟨x.1 - 1, by omega⟩).1,
           decide (x.1 - 1 ≠ cls[c'].negCode.1 + 2)) := by
      intro x hx
      have h12b : 12 < blkH := by dsimp [blkH]; rw [targetBlockSize_eq]; omega
      simp only [targetNegEmb_val, hx, ↓reduceIte]
      have dm := div_mod_block blkH c'.1 (x.1 - 1) (by omega)
      have hs : 1 + c'.1 * targetBlockSize n + (x.1 - 1) - 1 = c'.1 * blkH + (x.1 - 1) := by
        dsimp [blkH]; omega
      rw [targetParentDir_eq]; simp only [blkH] at dm hs ⊢; rw [hs, dm.1, dm.2]
      by_cases hx1 : x.1 = 1
      · have : x.1 - 1 = 0 := by omega
        simp [this]
      · have hnz : (x.1 - 1 == 0) = false := beq_false_of_ne (by omega)
        have hl : x.1 - 1 < 12 := by omega
        have hpx : x.1 - 1 ≠ 0 := by omega
        simp [hnz, hl, hpx, c'.2]; omega
    have hinj_n : Injective (targetNegEmb cls c') := by
      intro x y he
      have hv := congrArg Fin.val he
      simp only [targetNegEmb_val] at hv; split_ifs at hv <;> exact Fin.ext (by omega)
    rcases ht with ⟨hb0, hae, hd⟩ | ⟨ha0, hbe, hd⟩
    · have hbnz : b.1 ≠ 0 := fun e ↦ by simp [targetNegEmb_val, e] at hb0
      rw [hpd_n b hbnz] at hae hd
      have hab : a = ⟨b.1 - 1, by omega⟩ := hinj_n (Fin.ext hae)
      simp only [decide_eq_true_eq] at hd
      exact Or.inl ⟨by rw [hab]; dsimp; omega, by rw [hab]; exact hd⟩
    · have hanz : a.1 ≠ 0 := fun e ↦ by simp [targetNegEmb_val, e] at ha0
      rw [hpd_n a hanz] at hbe hd
      have hba : b = ⟨a.1 - 1, by omega⟩ := hinj_n (Fin.ext hbe)
      simp only [decide_eq_false_iff_not, not_not] at hd
      exact Or.inr ⟨by omega, by rw [hba]; exact hd⟩
  let qnHom : PaperLib.Digraph.Hom (negPath cls[c].negCode) (negPath cls[c'].negCode) :=
    ⟨qn, fun {a b} hab ↦ hneg_adj (qn a) (qn b)
      (by rw [← hqn a, ← hqn b]; exact hneg_tree a b hab)⟩
  have hqn0 : qn 0 = 0 := by
    have h0 := hqn 0
    have hv := congrArg Fin.val h0
    have hr0 : (h (treeNegEmb cls c 0)).1 = 0 := congrArg Fin.val hroot
    rw [hr0, targetNegEmb_val] at hv
    split_ifs at hv with hq0 <;> [exact Fin.ext hq0; omega]
  obtain ⟨hcode_eq, hqn_id⟩ := singleReversedPath_eq_of_zero
    (by have := cls[c].negCode.2; omega) (by have := cls[c'].negCode.2; omega) qnHom hqn0
  have hnc : cls[c'].negCode = cls[c].negCode := Fin.ext (by omega)
  have h12_eq : h (treeNegEmb cls c 12) = targetNegEmb cls c' 12 :=
    (hqn 12).trans (congrArg (targetNegEmb cls c') (hqn_id 12))
  have hjunc_t : targetTreeAdj n cls (targetNegEmb cls c' 12).1 (h (treeJunc cls c)).1 := by
    rw [← h12_eq]
    rcases (target_edge_iff _ _).mp (h1 _ _ (treeJunc_arc cls c)) with ht | hcr
    · exact ht
    · obtain ⟨v, _, hfj⟩ := targetCrossAdj_ends hcr
      have htj : treeVarEmb cls c 0 0 = treeJunc cls c :=
        Fin.ext (by simp only [treeVarEmb_val, Fin.val_zero, ↓reduceIte, treeJunc_val])
      have hout := h1 _ _ (treeVarEmb_hom cls c 0 (j := 0) (k := 1)
        ((srpAdjNat_iff _ _).mp (by
          rw [srpAdjNat_eq, decide_eq_true_eq]; exact Or.inl ⟨rfl, by dsimp; omega⟩)))
      rw [htj] at hout
      exact (targetFalseLeaf_out_zero _ _ hfj hout).elim
  have h12b : 12 < blkH := by dsimp [blkH]; rw [targetBlockSize_eq]; omega
  have hex_a : ∃ a : Fin 7, h (treeJunc cls c) = targetJunc cls c' a := by
    have h12v : (targetNegEmb cls c' 12).1 = 1 + c'.1 * blkH + 11 := by
      rw [targetNegEmb_val]; rfl
    have hpd12 : (targetParentDir n cls (1 + c'.1 * blkH + 11)).2 = true := by
      have dm := div_mod_block blkH c'.1 11 (by omega)
      have hs : 1 + c'.1 * blkH + 11 - 1 = c'.1 * blkH + 11 := by omega
      have := cls[c'].negCode.2
      rw [targetParentDir_eq]; simp only [blkH] at hs dm ⊢
      rw [hs, dm.1, dm.2]; simp [c'.2]; omega
    rcases hjunc_t with ⟨hy0, hxe, hd⟩ | ⟨_, _, hd⟩
    · let y := h (treeJunc cls c)
      have hynz : y.1 ≠ 0 := by omega
      let cy := (y.1 - 1) / blkH; let locy := (y.1 - 1) % blkH
      have hlocy : locy < blkH := Nat.mod_lt _ hblkH
      have hyeq : y.1 = 1 + cy * blkH + locy := by
        have d1 := Nat.div_add_mod (y.1 - 1) blkH; rw [mul_comm] at d1; dsimp [cy, locy]; omega
      rw [h12v] at hxe
      change 1 + c'.1 * blkH + 11 = (targetParentDir n cls y.1).1 at hxe
      have hn12y : ¬ locy < 12 := by
        intro hlt
        by_cases hz : locy = 0
        · rw [targetParentDir_eq] at hxe; simp [locy, blkH, hz] at hxe
        · have hzb : (locy == 0) = false := beq_false_of_ne hz
          rw [targetParentDir_eq] at hxe
          simp only [blkH, locy, hzb, Bool.false_eq_true, ↓reduceIte, hlt] at hxe
          have hy12 : y.1 = 1 + c'.1 * blkH + 12 := by dsimp [blkH] at *; omega
          have dm := div_mod_block blkH c'.1 12 h12b
          have hs : y.1 - 1 = c'.1 * blkH + 12 := by omega
          have : locy = 12 := by dsimp [locy]; rw [hs, dm.2]
          omega
      let ay := (locy - 12) / subH; let remy := (locy - 12) % subH
      have hay : ay < 7 := Nat.div_lt_of_lt_mul (by
        have hbe := targetBlockSize_eq n; dsimp [blkH, subH] at hlocy ⊢; rw [mul_comm]; omega)
      have hzb : (locy == 0) = false := beq_false_of_ne (by omega)
      have hry0 : remy = 0 := by
        by_contra hrnz
        have hrzb : (remy == 0) = false := beq_false_of_ne hrnz
        rw [targetParentDir_eq] at hxe
        simp only [blkH, subH, locy, remy, hzb, Bool.false_eq_true, ↓reduceIte, hn12y,
          hrzb] at hxe
        by_cases gp0 : (((locy - 12) % subH - 1) % (n + 4) == 0) = true
        · simp only [blkH, subH, locy] at gp0; simp only [gp0, ↓reduceIte] at hxe
          have dm1 := div_mod_block blkH c'.1 11 (by omega)
          have dm2 := div_mod_block blkH cy (12 + ay * subH)
            (by simpa [blkH, subH] using targetBlk_lt hay hsubH)
          have heq1 : c'.1 * blkH + 11 = cy * blkH + (12 + ay * subH) := by
            dsimp [cy, ay, locy, blkH, subH] at *; omega
          have := dm1.2.symm.trans ((congrArg (· % blkH) heq1).trans dm2.2); omega
        · simp only [blkH, subH, locy] at gp0; simp only [gp0, Bool.false_eq_true,
            ↓reduceIte] at hxe
          have hy12 : y.1 = 1 + c'.1 * blkH + 12 := by
            change 0 < y.1 at hy0; dsimp [blkH] at *; omega
          have dm := div_mod_block blkH c'.1 12 h12b
          have hs : y.1 - 1 = c'.1 * blkH + 12 := by omega
          have hl12 : locy = 12 := by dsimp [locy]; rw [hs, dm.2]
          dsimp [remy] at hrnz; simp [hl12] at hrnz
      rw [targetParentDir_eq] at hxe
      simp only [blkH, subH, locy, remy, hzb, Bool.false_eq_true, ↓reduceIte, hn12y, hry0,
        beq_self_eq_true] at hxe
      have hcy_eq : cy = c'.1 := by
        have dm1 := div_mod_block blkH c'.1 11 (by omega)
        have dm2 := div_mod_block blkH cy 11 (by omega)
        have hs : c'.1 * blkH + 11 = cy * blkH + 11 := by dsimp [cy, blkH] at *; omega
        rw [← dm2.1, ← hs, dm1.1]
      refine ⟨⟨ay, hay⟩, Fin.ext ?_⟩
      have d2 : ay * subH + remy = locy - 12 := by
        simpa only [mul_comm] using Nat.div_add_mod (locy - 12) subH
      rw [targetJunc_val]; change y.1 = 1 + c'.1 * blkH + 12 + ay * subH
      rw [hyeq, ← hcy_eq]; omega
    · rw [h12v, hpd12] at hd; cases hd
  obtain ⟨a, ha_junc⟩ := hex_a
  exact ⟨c', a, hnc, ha_junc⟩

/-- Step C of `threeSAT_satisfiable_of_mpGraph`: each variable branch `s : Fin 3` starting at
`h (treeJunc cls c) = targetJunc cls c' a` maps to some variable branch `t' : Fin 3` of `(c', a)`
with `cls[c'].varAt t' = cls[c].varAt s`. -/
private theorem threeSAT_clause_var (n : ℕ) (cls : List (Clause3 n))
    (h : (lift01ToStar (threeSATTree n cls)).struct.Hom (threeSATTarget n cls).struct)
    (c c' : Fin cls.length) (a : Fin 7) (ha_junc : h (treeJunc cls c) = targetJunc cls c' a)
    (s : Fin 3) :
    ∃ t' : Fin 3, cls[c'].varAt t' = cls[c].varAt s ∧
      h (treeVarEmb cls c s (Fin.last (n + 4))) = targetVarEmb cls c' a t' (Fin.last (n + 4)) := by
  let blkH := targetBlockSize n; let subH := targetSubBlock n
  have hblkH : 0 < blkH := by simp only [blkH, targetBlockSize_eq, targetSubBlock_eq]; omega
  have hsubH : 0 < subH := by simp only [subH, targetSubBlock_eq]; omega
  have h1 : ∀ x y, (threeSATTree n cls).struct.interp 0 ![x, y] = .one →
      (threeSATTarget n cls).struct.interp 0 ![h x, h y] = .one :=
    fun x y hxy ↦ (threeSAT_hom_adj_iff h x y).mp hxy
  have hjunc11 : targetLevel n cls (targetJunc cls c' a) = 11 := targetJunc_level c' a
  have h0_eq : treeVarEmb cls c s 0 = treeJunc cls c :=
    Fin.ext (by simp only [treeVarEmb_val, Fin.val_zero, ↓reduceIte, treeJunc_val])
  have hpref : ∀ j k : Fin (n + 5), (varPath n (cls[c].varAt s)).Adj j k →
      ¬ (j.1 = n + 3 ∧ k.1 = n + 4) →
      targetTreeAdj n cls (h (treeVarEmb cls c s j)).1 (h (treeVarEmb cls c s k)).1 :=
    (srp_maps_to_treeAdj (by omega) (by have := (cls[c].varAt s).2; omega)
      (fun p ↦ h (treeVarEmb cls c s p))
      (fun p q hpq ↦ h1 _ _ (treeVarEmb_hom cls c s hpq))).1
  have hlvl_pref : ∀ k : Fin (n + 4),
      targetLevel n cls (h (treeVarEmb cls c s k.castSucc)) =
        11 + singleReversedLevel (n + 3) ((cls[c].varAt s).1 + 2) k := by
    intro k
    let vh : PaperLib.Digraph.Hom (singleReversedPath (n + 3) ((cls[c].varAt s).1 + 2))
        (targetTreeDigraph n cls) :=
      ⟨fun p ↦ h (treeVarEmb cls c s p.castSucc), fun {p q} hpq ↦
        hpref p.castSucc q.castSucc
          ((srpAdjNat_iff _ _).mp (by
            have h' := (srpAdjNat_iff p q).mpr hpq
            rw [srpAdjNat_eq] at h' ⊢; exact h'))
          (by have := q.2; simp; omega)⟩
    have hd := potential_sub_eq_singleReversedLevel_sub vh (targetLevel n cls)
      (fun {u v} ht ↦ by have := targetLevel_treeAdj (n := n) (cls := cls) u v ht; omega) 0 k
    have h0j : h (treeVarEmb cls c s (0 : Fin (n + 4)).castSucc) = targetJunc cls c' a := by
      change h (treeVarEmb cls c s 0) = _; rw [h0_eq]; exact ha_junc
    change targetLevel n cls (h (treeVarEmb cls c s k.castSucc)) -
      targetLevel n cls (h (treeVarEmb cls c s (0 : Fin (n + 4)).castSucc)) = _ at hd
    rw [h0j, hjunc11] at hd; simp [srl_eq_ite] at hd ⊢; omega
  have hall_tree : ∀ j k : Fin (n + 5), (varPath n (cls[c].varAt s)).Adj j k →
      targetTreeAdj n cls (h (treeVarEmb cls c s j)).1 (h (treeVarEmb cls c s k)).1 := by
    intro j k hadj
    by_cases hlast : j.1 = n + 3 ∧ k.1 = n + 4
    · rcases (target_edge_iff _ _).mp (h1 _ _ (treeVarEmb_hom cls c s hadj)) with ht | hcr
      · exact ht
      · obtain ⟨vx, htr, _⟩ := targetCrossAdj_ends hcr
        have hjeq : j = (Fin.last (n + 3)).castSucc := Fin.ext hlast.1
        have hlj := hlvl_pref (Fin.last (n + 3))
        have hls : singleReversedLevel (n + 3) ((cls[c].varAt s).1 + 2) (Fin.last (n + 3)) =
            (n : ℤ) + 1 := by
          have hv := (cls[c].varAt s).2
          rw [srl_eq_ite]; simp only [Fin.last]; split_ifs <;> omega
        rw [← hjeq, hls] at hlj
        rw [targetLeafInfo_eq] at htr; rw [targetLevel_eq] at hlj
        dsimp only at htr hlj
        split_ifs at htr with g0 gc g12 ga gr0 gs gp
        simp only [g0, ↓reduceIte, gc, g12, ↓reduceDIte, gr0, gs] at hlj
        have hv2 := (cls[((h (treeVarEmb cls c s j)).1 - 1) / targetBlockSize n].varAt
          ⟨_, gs⟩).2
        simp only [srl_eq_ite] at hlj; split_ifs at hlj <;> omega
    · exact hpref j k hadj hlast
  have hlvl_all : ∀ k : Fin (n + 5),
      targetLevel n cls (h (treeVarEmb cls c s k)) =
        11 + singleReversedLevel (n + 4) ((cls[c].varAt s).1 + 2) k := by
    intro k
    let vh : PaperLib.Digraph.Hom (singleReversedPath (n + 4) ((cls[c].varAt s).1 + 2))
        (targetTreeDigraph n cls) :=
      ⟨fun p ↦ h (treeVarEmb cls c s p),
        fun {p q} hpq ↦ hall_tree p q ((varPath_eq n (cls[c].varAt s)).symm ▸ hpq)⟩
    have hd := potential_sub_eq_singleReversedLevel_sub vh (targetLevel n cls)
      (fun {u v} ht ↦ by have := targetLevel_treeAdj (n := n) (cls := cls) u v ht; omega) 0 k
    have h0j : h (treeVarEmb cls c s 0) = targetJunc cls c' a := h0_eq.symm ▸ ha_junc
    change targetLevel n cls (h (treeVarEmb cls c s k)) -
      targetLevel n cls (h (treeVarEmb cls c s 0)) = _ at hd
    rw [h0j, hjunc11] at hd; simp [srl_eq_ite] at hd ⊢; omega
  have h01v : targetTreeAdj n cls (targetJunc cls c' a).1 (h (treeVarEmb cls c s 1)).1 := by
    rw [← ha_junc, ← h0_eq]
    exact hall_tree 0 1 ((srpAdjNat_iff _ _).mp (by
      rw [srpAdjNat_eq, decide_eq_true_eq]; exact Or.inl ⟨rfl, by dsimp; omega⟩))
  have hex_t' : ∃ t' : Fin 3, h (treeVarEmb cls c s 1) = targetVarEmb cls c' a t' 1 := by
    have hjpd : (targetParentDir n cls (targetJunc cls c' a).1).2 = true := by
      have dm1 := div_mod_block blkH c'.1 (12 + a.1 * subH)
        (by simpa [blkH, subH] using targetBlk_lt a.2 hsubH)
      have hs : (targetJunc cls c' a).1 - 1 = c'.1 * blkH + (12 + a.1 * subH) := by
        rw [targetJunc_val]; dsimp [blkH, subH]; omega
      have hnz : (12 + a.1 * subH == 0) = false := beq_false_of_ne (by omega)
      have hn12 : ¬ 12 + a.1 * subH < 12 := by omega
      rw [targetParentDir_eq]; simp only [blkH, subH] at hs dm1 hnz hn12 ⊢
      rw [hs, dm1.1, dm1.2]; simp [hnz, hn12]
    rcases h01v with ⟨hy0, hxe, _⟩ | ⟨_, _, hd⟩
    · let y := h (treeVarEmb cls c s 1)
      have hly : targetLevel n cls y = 12 := by
        have h1l := hlvl_all 1
        have h1v : (1 : Fin (n + 5)).1 = 1 := rfl
        have := (cls[c].varAt s).2
        dsimp only [y]; rw [srl_eq_ite, h1v] at h1l; split_ifs at h1l <;> omega
      have hynz : y.1 ≠ 0 := by omega
      let cy := (y.1 - 1) / blkH; let locy := (y.1 - 1) % blkH
      have hcy : cy < cls.length := targetClause_lt y hynz
      have hlocy : locy < blkH := Nat.mod_lt _ hblkH
      have hn12 : ¬ locy < 12 := fun hl ↦ by
        rw [targetLevel_eq, ite_eq_right hynz] at hly
        have hcy' : (y.1 - 1) / targetBlockSize n < cls.length := hcy
        have hl' : (y.1 - 1) % targetBlockSize n < 12 := hl
        simp only [hcy', hl', ↓reduceDIte, srl_eq_ite] at hly
        have := cls[cy].negCode.2; split_ifs at hly <;> omega
      let ay := (locy - 12) / subH; let remy := (locy - 12) % subH
      have hry : remy ≠ 0 := fun e ↦ by
        rw [targetLevel_eq, ite_eq_right hynz] at hly
        simp [hcy, hn12, blkH, subH, cy, locy, remy, e] at hly
      let sy := (remy - 1) / (n + 4); let py := (remy - 1) % (n + 4)
      have hsy : sy < 3 := Nat.div_lt_of_lt_mul (by
        have hm := Nat.mod_lt (locy - 12) hsubH
        have hse := targetSubBlock_eq n; dsimp [subH, remy] at hm ⊢; rw [mul_comm]; omega)
      have hzb : (locy == 0) = false := beq_false_of_ne (by omega)
      have hrzb : (remy == 0) = false := beq_false_of_ne hry
      change (targetJunc cls c' a).1 = (targetParentDir n cls y.1).1 at hxe
      have hpy0 : py = 0 := by
        by_contra hpnz
        have hpzb : (py == 0) = false := beq_false_of_ne hpnz
        rw [targetParentDir_eq] at hxe
        simp only [blkH, subH, locy, remy, py, hzb, Bool.false_eq_true, ↓reduceIte, hn12,
          hrzb, hpzb] at hxe
        have hy1 : y.1 = 1 + c'.1 * blkH + (12 + a.1 * subH + 1) := by
          rw [targetJunc_val] at hxe; dsimp [blkH, subH] at *; omega
        have h1sub : 1 < subH := by dsimp [subH]; rw [targetSubBlock_eq]; omega
        have dm1 := div_mod_block blkH c'.1 (12 + a.1 * subH + 1)
          (targetBlk_lt a.2 h1sub)
        have dm2 := div_mod_block subH a.1 1 h1sub
        have hs1 : y.1 - 1 = c'.1 * blkH + (12 + a.1 * subH + 1) := by omega
        have hly_eq : locy = 12 + a.1 * subH + 1 := by dsimp [locy]; rw [hs1, dm1.2]
        have hry_eq : remy = 1 := by
          dsimp [remy]; rw [hly_eq]
          have : 12 + a.1 * subH + 1 - 12 = a.1 * subH + 1 := by omega
          rw [this, dm2.2]
        dsimp [py] at hpnz; simp [hry_eq] at hpnz
      rw [targetParentDir_eq, targetJunc_val] at hxe
      simp only [blkH, subH, locy, remy, py, hzb, Bool.false_eq_true, ↓reduceIte,
        hn12, hrzb, hpy0, beq_self_eq_true] at hxe
      have hay7 : ay < 7 := Nat.div_lt_of_lt_mul (by
        have hbe := targetBlockSize_eq n; dsimp [blkH, subH] at hlocy ⊢; rw [mul_comm]; omega)
      have dm1 := div_mod_block blkH c'.1 (12 + a.1 * subH)
        (by simpa [blkH, subH] using targetBlk_lt a.2 hsubH)
      have dm2 := div_mod_block blkH cy (12 + ay * subH)
        (by simpa [blkH, subH] using targetBlk_lt hay7 hsubH)
      have heq1 : c'.1 * blkH + (12 + a.1 * subH) = cy * blkH + (12 + ay * subH) := by
        dsimp [cy, ay, locy, blkH, subH] at *; omega
      have hcy_eq : cy = c'.1 := by rw [← dm2.1, ← heq1, dm1.1]
      have hay_eq : ay = a.1 := by
        have hm := dm1.2.symm.trans ((congrArg (· % blkH) heq1).trans dm2.2)
        exact Nat.eq_of_mul_eq_mul_right hsubH (by omega)
      refine ⟨⟨sy, hsy⟩, Fin.ext ?_⟩
      have d1 := Nat.div_add_mod (y.1 - 1) blkH; rw [mul_comm] at d1
      have d2 := Nat.div_add_mod (locy - 12) subH; rw [mul_comm] at d2
      have d3 := Nat.div_add_mod (remy - 1) (n + 4); rw [mul_comm] at d3
      simp only [targetVarEmb_val, Fin.val_one, one_ne_zero, ↓reduceIte, tsub_self, add_zero]
      change y.1 = 1 + c'.1 * blkH + 12 + a.1 * subH + 1 + sy * (n + 4)
      rw [← hcy_eq, ← hay_eq]
      have : y.1 - 1 = cy * blkH + locy := d1.symm
      have : locy - 12 = ay * subH + remy := d2.symm
      have : remy - 1 = sy * (n + 4) + py := d3.symm
      omega
    · rw [hjpd] at hd; cases hd
  obtain ⟨t', ht'1⟩ := hex_t'
  have hj0 : targetVarEmb cls c' a t' 0 = targetJunc cls c' a :=
    Fin.ext (by simp only [targetVarEmb_val, Fin.val_zero, ↓reduceIte, targetJunc_val])
  -- All `1 ≤ k ≤ n + 4` have `targetLevel ≥ 12`, so they stay in `targetVarEmb c' a t'`!
  have hall_in : ∀ k : Fin (n + 5),
      ∃ q : Fin (n + 5), h (treeVarEmb cls c s k) = targetVarEmb cls c' a t' q := by
    suffices hind : ∀ m : ℕ, (hm : m ≤ n + 4) →
        ∃ q : Fin (n + 5),
          h (treeVarEmb cls c s ⟨m, by omega⟩) = targetVarEmb cls c' a t' q from
      fun k ↦ hind k.1 (by omega)
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨0, (h0_eq.symm ▸ ha_junc).trans hj0.symm⟩
    | succ m ih =>
      intro hm
      by_cases hm0' : m = 0
      · subst hm0'; exact ⟨1, ht'1⟩
      obtain ⟨qm, hqm⟩ := ih (by omega)
      have hqm_pos : 1 ≤ qm.1 := by
        by_contra h0; have hq0 : qm = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        have hl := hlvl_all ⟨m, by omega⟩
        rw [hqm, hq0, hj0, hjunc11, srl_eq_ite] at hl
        have hmv : (⟨m, by omega⟩ : Fin (n + 5)).1 = m := rfl
        have := (cls[c].varAt s).2
        rw [hmv] at hl; split_ifs at hl <;> omega
      have hlu : 12 ≤ targetLevel n cls (h (treeVarEmb cls c s ⟨m + 1, by omega⟩)) := by
        rw [hlvl_all]; simp only [srl_eq_ite]; split_ifs <;> omega
      let v1 := h (treeVarEmb cls c s ⟨m, by omega⟩)
      let v2 := h (treeVarEmb cls c s ⟨m + 1, by omega⟩)
      have hv1_eq : v1.1 =
          1 + c'.1 * blkH + 12 + a.1 * subH + 1 + t'.1 * (n + 4) + (qm.1 - 1) := by
        change (h (treeVarEmb cls c s ⟨m, by omega⟩)).1 = _
        rw [hqm, targetVarEmb_val, ite_eq_right (show qm.1 ≠ 0 by omega)]
      have hlink : targetTreeAdj n cls v1.1 v2.1 ∨ targetTreeAdj n cls v2.1 v1.1 := by
        by_cases hmr : m = (cls[c].varAt s).1 + 2
        · exact Or.inr (hall_tree ⟨m + 1, by omega⟩ ⟨m, by omega⟩
            ((srpAdjNat_iff _ _).mp (by
              rw [srpAdjNat_eq, decide_eq_true_eq]
              exact Or.inr ⟨congrArg Nat.succ hmr, hmr⟩)))
        · exact Or.inl (hall_tree ⟨m, by omega⟩ ⟨m + 1, by omega⟩
            ((srpAdjNat_iff _ _).mp (by
              rw [srpAdjNat_eq, decide_eq_true_eq]; exact Or.inl ⟨rfl, hmr⟩)))
      have hpar_m1 : ∀ z : Fin (threeSATTarget n cls).numVerts,
          12 ≤ targetLevel n cls z →
          (targetParentDir n cls z.1).1 = z.1 - 1 ∨
          ∃ (cz : Fin cls.length) (az : Fin 7),
            (targetParentDir n cls z.1).1 = (targetJunc cls cz az).1 := by
        intro z hlz
        have hznz : z.1 ≠ 0 := fun e ↦ by
          rw [targetLevel_eq, ite_eq_left e] at hlz; omega
        let cz := (z.1 - 1) / blkH; let locz := (z.1 - 1) % blkH
        have hcz : cz < cls.length := targetClause_lt z hznz
        have hn12z : ¬ locz < 12 := fun hl ↦ by
          rw [targetLevel_eq, ite_eq_right hznz] at hlz
          have hcz' : (z.1 - 1) / targetBlockSize n < cls.length := hcz
          have hl' : (z.1 - 1) % targetBlockSize n < 12 := hl
          simp only [hcz', hl', ↓reduceDIte, srl_eq_ite] at hlz
          have := cls[cz].negCode.2; split_ifs at hlz <;> omega
        let az := (locz - 12) / subH; let remz := (locz - 12) % subH
        have hrz : remz ≠ 0 := fun e ↦ by
          rw [targetLevel_eq, ite_eq_right hznz] at hlz
          simp [hcz, hn12z, blkH, subH, cz, locz, remz, e] at hlz
        let pz := (remz - 1) % (n + 4)
        have hzb : (locz == 0) = false := beq_false_of_ne (by omega)
        have hrzb : (remz == 0) = false := beq_false_of_ne hrz
        by_cases hpz : pz = 0
        · right
          have hltz : locz < blkH := Nat.mod_lt (z.1 - 1) hblkH
          have hay7 : az < 7 := Nat.div_lt_of_lt_mul (by
            have hbe := targetBlockSize_eq n
            rw [mul_comm]; change locz - 12 < 7 * subH; dsimp [blkH, subH] at hltz ⊢; omega)
          refine ⟨⟨cz, hcz⟩, ⟨az, hay7⟩, ?_⟩
          rw [targetParentDir_eq, targetJunc_val]
          simp [blkH, subH, cz, locz, az, remz, pz, hzb, hn12z, hrzb, hpz]
        · left
          have hpzb : (pz == 0) = false := beq_false_of_ne hpz
          rw [targetParentDir_eq]
          simp [blkH, subH, locz, remz, pz, hzb, hn12z, hrzb, hpzb]
      have hlv1 : 12 ≤ targetLevel n cls v1 := by
        change 12 ≤ targetLevel n cls (h (treeVarEmb cls c s ⟨m, by omega⟩))
        rw [hlvl_all]; simp only [srl_eq_ite]; split_ifs <;> omega
      have hno_p0 (w : ℕ) (t0 : Fin 3)
          (hw : w - 1 = c'.1 * blkH + (12 + a.1 * subH + (1 + t0.1 * (n + 4)))) :
          (targetParentDir n cls w).1 = (targetJunc cls c' a).1 := by
        let rem := 1 + t0.1 * (n + 4); let loc := 12 + a.1 * subH + rem
        have hrem : rem < subH := by
          have := targetSub_lt (n := n) (p := 0) t0.2 (by omega)
          dsimp [rem, subH]; omega
        have dm1 := div_mod_block blkH c'.1 loc (targetBlk_lt a.2 hrem)
        have dm2 := div_mod_block subH a.1 rem hrem
        have dm3 := div_mod_block (n + 4) t0.1 0 (by omega)
        have hnz : (loc == 0) = false := beq_false_of_ne (by dsimp [loc]; omega)
        have hn12 : ¬ loc < 12 := by dsimp [loc]; omega
        have hs12 : loc - 12 = a.1 * subH + rem := by dsimp [loc]; omega
        have hrz : (rem == 0) = false := beq_false_of_ne (by dsimp [rem]; omega)
        have hr1 : rem - 1 = t0.1 * (n + 4) + 0 := by dsimp [rem]; omega
        have hw' : w - 1 = c'.1 * blkH + loc := by dsimp [loc, rem]; omega
        rw [targetParentDir_eq, targetJunc_val]; dsimp only
        simp only [blkH, subH] at hw' hs12 dm1 dm2
        rw [hw', dm1.1, dm1.2]
        simp only [hnz, Bool.false_eq_true, ↓reduceIte, hn12, hs12, dm2.1, dm2.2, hrz,
          hr1, dm3.2, beq_self_eq_true]
      rcases hlink with (⟨hy0, hxe, hd⟩ | ⟨_, hye, _⟩) | (⟨_, hye, _⟩ | ⟨_, hxe, _⟩)
      · rcases hpar_m1 v2 hlu with hp2 | ⟨cz, az, hj⟩
        · have hv2_eq : v2.1 = v1.1 + 1 := by omega
          have hlt : qm.1 < n + 4 := by
            by_contra hge
            have hlf : (targetLeafInfo n cls v1.1).isSome := by
              let rem := 1 + t'.1 * (n + 4) + (n + 3); let loc := 12 + a.1 * subH + rem
              have hrem : rem < subH := targetSub_lt t'.2 (by omega)
              have dm1 := div_mod_block blkH c'.1 loc (targetBlk_lt a.2 hrem)
              have dm2 := div_mod_block subH a.1 rem hrem
              have dm3 := div_mod_block (n + 4) t'.1 (n + 3) (by omega)
              have hnz : v1.1 ≠ 0 := by omega
              have hs1 : v1.1 - 1 = c'.1 * blkH + loc := by dsimp [loc, rem]; omega
              have hn12 : ¬ loc < 12 := by dsimp [loc]; omega
              have hs12 : loc - 12 = a.1 * subH + rem := by dsimp [loc]; omega
              have hrz : rem ≠ 0 := by dsimp [rem]; omega
              have hr1 : rem - 1 = t'.1 * (n + 4) + (n + 3) := by dsimp [rem]; omega
              rw [targetLeafInfo_eq]; simp only [blkH, subH] at hs1 hs12 dm1 dm2
              simp only [hnz, ↓reduceIte, hs1, dm1.1, dm1.2, c'.2, hn12, ↓reduceDIte,
                hs12, dm2.1, dm2.2, a.2, hrz, hr1, dm3.1, dm3.2, t'.2, Option.isSome_some]
            exact targetLeaf_no_tree_out v1 v2 hlf (Or.inl ⟨hy0, hxe, hd⟩)
          exact ⟨⟨qm.1 + 1, by omega⟩, Fin.ext (by
            rw [targetVarEmb_val, ite_eq_right (Nat.succ_ne_zero _)]
            change v2.1 = 1 + c'.1 * blkH + 12 + a.1 * subH + 1 +
              t'.1 * (n + 4) + (qm.1 + 1 - 1)
            omega)⟩
        · have hv1j : v1 = targetJunc cls cz az := Fin.ext (hxe.trans hj)
          rw [hv1j, targetJunc_level] at hlv1; omega
      · rcases hpar_m1 v1 hlv1 with hp1 | ⟨cz, az, hj⟩
        · have hq2 : 2 ≤ qm.1 := by
            by_contra h1'
            have hv2j : v2 = targetJunc cls c' a :=
              Fin.ext (hye.trans (hno_p0 v1.1 t' (by omega)))
            change 12 ≤ targetLevel n cls v2 at hlu; rw [hv2j, targetJunc_level] at hlu; omega
          exact ⟨⟨qm.1 - 1, by omega⟩, Fin.ext (by
            have hne0 : (⟨qm.1 - 1, by omega⟩ : Fin (n + 5)).1 ≠ 0 := by dsimp; omega
            rw [targetVarEmb_val, ite_eq_right hne0]
            change v2.1 = 1 + c'.1 * blkH + 12 + a.1 * subH + 1 +
              t'.1 * (n + 4) + (qm.1 - 1 - 1)
            omega)⟩
        · have hv2j : v2 = targetJunc cls cz az := Fin.ext (hye.trans hj)
          change 12 ≤ targetLevel n cls v2 at hlu; rw [hv2j, targetJunc_level] at hlu; omega
      · rcases hpar_m1 v1 hlv1 with hp1 | ⟨cz, az, hj⟩
        · have hq2 : 2 ≤ qm.1 := by
            by_contra h1'
            have hv2j : v2 = targetJunc cls c' a :=
              Fin.ext (hye.trans (hno_p0 v1.1 t' (by omega)))
            change 12 ≤ targetLevel n cls v2 at hlu; rw [hv2j, targetJunc_level] at hlu; omega
          exact ⟨⟨qm.1 - 1, by omega⟩, Fin.ext (by
            have hne0 : (⟨qm.1 - 1, by omega⟩ : Fin (n + 5)).1 ≠ 0 := by dsimp; omega
            rw [targetVarEmb_val, ite_eq_right hne0]
            change v2.1 = 1 + c'.1 * blkH + 12 + a.1 * subH + 1 +
              t'.1 * (n + 4) + (qm.1 - 1 - 1)
            omega)⟩
        · have hv2j : v2 = targetJunc cls cz az := Fin.ext (hye.trans hj)
          change 12 ≤ targetLevel n cls v2 at hlu; rw [hv2j, targetJunc_level] at hlu; omega
      · rcases hpar_m1 v2 hlu with hp2 | ⟨cz, az, hj⟩
        · have hlt : qm.1 < n + 4 := by
            by_contra hge
            have hv2_eq : v2.1 =
                1 + c'.1 * blkH + 12 + a.1 * subH + 1 + (t'.1 + 1) * (n + 4) := by
              have : t'.1 * (n + 4) + (n + 3) + 1 = (t'.1 + 1) * (n + 4) := by ring
              omega
            by_cases ht2 : t'.1 + 1 < 3
            · have hj_eq := (hno_p0 v2.1 ⟨t'.1 + 1, ht2⟩ (by dsimp; omega)).symm.trans hp2
              rw [targetJunc_val] at hj_eq
              have hm4 : n + 4 ≤ (t'.1 + 1) * (n + 4) := by
                have h1m := Nat.mul_le_mul_right (n + 4) (show 1 ≤ t'.1 + 1 by omega)
                rwa [one_mul] at h1m
              dsimp only [blkH, subH] at hv2_eq; omega
            · have ht'2 : t'.1 = 2 := by omega
              have hse : subH = 1 + 3 * (n + 4) := targetSubBlock_eq n
              by_cases ha6 : a.1 + 1 < 7
              · have hv2j : v2 = targetJunc cls c' ⟨a.1 + 1, ha6⟩ := Fin.ext (by
                  rw [targetJunc_val]
                  change v2.1 = 1 + c'.1 * blkH + 12 + (a.1 + 1) * subH
                  rw [Nat.add_mul, one_mul, hv2_eq, ht'2]; omega)
                change 12 ≤ targetLevel n cls v2 at hlu
                rw [hv2j, targetJunc_level] at hlu; omega
              · have ha_eq6 : a.1 = 6 := by omega
                have hbe : blkH = 12 + 7 * subH := targetBlockSize_eq n
                have hv2c : v2.1 = 1 + (c'.1 + 1) * blkH := by
                  have h7 : 6 * subH + subH = 7 * subH := by ring
                  rw [Nat.add_mul, one_mul, hv2_eq, ht'2, ha_eq6]; omega
                have hc1_lt : c'.1 + 1 < cls.length := by
                  have hlt2 := targetClause_lt v2 (by omega)
                  have dm0 := div_mod_block blkH (c'.1 + 1) 0 hblkH
                  have hs : v2.1 - 1 = (c'.1 + 1) * blkH + 0 := by omega
                  dsimp [blkH] at hs dm0; rwa [hs, dm0.1] at hlt2
                have dm1 := div_mod_block blkH (c'.1 + 1) 0 hblkH
                change 12 ≤ targetLevel n cls v2 at hlu
                rw [targetLevel_eq, ite_eq_right (show v2.1 ≠ 0 by omega)] at hlu
                have hs1 : v2.1 - 1 = (c'.1 + 1) * blkH + 0 := by omega
                simp only [blkH] at hs1 dm1
                simp only [hs1, dm1.1, dm1.2, hc1_lt, show (0 : ℕ) < 12 by decide,
                  ↓reduceDIte, srl_eq_ite] at hlu
                split_ifs at hlu <;> omega
          exact ⟨⟨qm.1 + 1, by omega⟩, Fin.ext (by
            rw [targetVarEmb_val, ite_eq_right (Nat.succ_ne_zero _)]
            change v2.1 = 1 + c'.1 * blkH + 12 + a.1 * subH + 1 +
              t'.1 * (n + 4) + (qm.1 + 1 - 1)
            omega)⟩
        · have hv1j : v1 = targetJunc cls cz az := Fin.ext (hxe.trans hj)
          rw [hv1j, targetJunc_level] at hlv1; omega
  choose qv hqv using hall_in
  have hinj_v : Injective (targetVarEmb cls c' a t') := by
    intro x y he
    have hv := congrArg Fin.val he
    simp only [targetVarEmb_val] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hpd_v : ∀ x : Fin (n + 5), x.1 ≠ 0 →
      targetParentDir n cls (targetVarEmb cls c' a t' x).1 =
        ((targetVarEmb cls c' a t' ⟨x.1 - 1, by omega⟩).1,
         decide (x.1 - 1 ≠ (cls[c'].varAt t').1 + 2)) := by
    intro x hx
    rw [targetVarEmb_val, ite_eq_right hx]
    let rem := 1 + t'.1 * (n + 4) + (x.1 - 1); let loc := 12 + a.1 * subH + rem
    have hrem : rem < subH := targetSub_lt t'.2 (by omega)
    have dm1 := div_mod_block blkH c'.1 loc (targetBlk_lt a.2 hrem)
    have dm2 := div_mod_block subH a.1 rem hrem
    have dm3 := div_mod_block (n + 4) t'.1 (x.1 - 1) (by omega)
    have hs1 : 1 + c'.1 * targetBlockSize n + 12 + a.1 * targetSubBlock n + 1 +
        t'.1 * (n + 4) + (x.1 - 1) - 1 = c'.1 * blkH + loc := by
      dsimp [loc, rem, blkH, subH]; omega
    have hnz : (loc == 0) = false := beq_false_of_ne (by dsimp [loc]; omega)
    have hn12 : ¬ loc < 12 := by dsimp [loc]; omega
    have hs12 : loc - 12 = a.1 * subH + rem := by dsimp [loc]; omega
    have hrz : (rem == 0) = false := beq_false_of_ne (by dsimp [rem]; omega)
    have hr1 : rem - 1 = t'.1 * (n + 4) + (x.1 - 1) := by dsimp [rem]; omega
    rw [targetParentDir_eq]; simp only [blkH, subH] at hs1 hs12 dm1 dm2 ⊢
    rw [hs1, dm1.1, dm1.2]; simp only [hnz, Bool.false_eq_true, ↓reduceIte, hn12, hs12,
      dm2.1, dm2.2, hrz, hr1, dm3.1, dm3.2]
    by_cases hx1 : x.1 = 1
    · have hx0 : x.1 - 1 = 0 := by omega
      simp [hx0, targetVarEmb_val]
    · have hxz : (x.1 - 1 == 0) = false := beq_false_of_ne (by omega)
      have hpx : x.1 - 1 ≠ 0 := by omega
      rw [targetVarEmb_val, ite_eq_right (show (⟨x.1 - 1, _⟩ : Fin _).1 ≠ 0 from hpx)]
      simp only [hxz, Bool.false_eq_true, ↓reduceIte, c'.2, t'.2, and_self, Prod.mk.injEq]
      exact ⟨by omega, rfl⟩
  let qvHom : PaperLib.Digraph.Hom (singleReversedPath (n + 4) ((cls[c].varAt s).1 + 2))
      (singleReversedPath (n + 4) ((cls[c'].varAt t').1 + 2)) :=
    ⟨qv, fun {x y} hxy ↦ by
      have ht : targetTreeAdj n cls (targetVarEmb cls c' a t' (qv x)).1
          (targetVarEmb cls c' a t' (qv y)).1 := by
        rw [← hqv x, ← hqv y]
        exact hall_tree x y ((varPath_eq n (cls[c].varAt s)).symm ▸ hxy)
      rw [← srpAdjNat_iff]; simp only [srpAdjNat_eq, decide_eq_true_eq]
      rcases ht with ⟨hy0, hxe, hd⟩ | ⟨hx0, hye, hd⟩
      · by_cases hyz : (qv y).1 = 0
        · exfalso
          have hy0' : qv y = 0 := Fin.ext hyz
          have hl := targetLevel_treeAdj _ _ (Or.inl ⟨hy0, hxe, hd⟩)
          rw [hy0', hj0, hjunc11] at hl
          have : 11 ≤ targetLevel n cls (targetVarEmb cls c' a t' (qv x)) := by
            rw [← hqv x, hlvl_all]; simp only [srl_eq_ite]; split_ifs <;> omega
          omega
        · rw [hpd_v (qv y) hyz] at hxe hd
          have hxy' : qv x = ⟨(qv y).1 - 1, by omega⟩ := hinj_v (Fin.ext hxe)
          simp only [decide_eq_true_eq] at hd
          exact Or.inl ⟨by rw [hxy']; dsimp; omega, by rw [hxy']; exact hd⟩
      · by_cases hxz : (qv x).1 = 0
        · exfalso
          have hx0' : qv x = 0 := Fin.ext hxz
          have hjpd : (targetParentDir n cls (targetJunc cls c' a).1).2 = true := by
            have dm1 := div_mod_block blkH c'.1 (12 + a.1 * subH)
              (by simpa [blkH, subH] using targetBlk_lt a.2 hsubH)
            have hs : (targetJunc cls c' a).1 - 1 = c'.1 * blkH + (12 + a.1 * subH) := by
              rw [targetJunc_val]; dsimp [blkH, subH]; omega
            have hnz : (12 + a.1 * subH == 0) = false := beq_false_of_ne (by omega)
            have hn12 : ¬ 12 + a.1 * subH < 12 := by omega
            rw [targetParentDir_eq]; simp only [blkH, subH] at hs dm1 hnz hn12 ⊢
            rw [hs, dm1.1, dm1.2]; simp [hnz, hn12]
          rw [hx0', hj0, hjpd] at hd; cases hd
        · rw [hpd_v (qv x) hxz] at hye hd
          have hyx' : qv y = ⟨(qv x).1 - 1, by omega⟩ := hinj_v (Fin.ext hye)
          have hd' : (qv x).1 - 1 = (cls[c'].varAt t').1 + 2 := by
            simpa only [decide_eq_false_iff_not, not_not] using hd
          have hqxp : 1 ≤ (qv x).1 := Nat.pos_of_ne_zero hxz
          exact Or.inr ⟨by rw [← hd']; exact (Nat.sub_add_cancel hqxp).symm,
            by rw [hyx']; exact hd'⟩⟩
  have hqv0 : qv 0 = 0 := hinj_v ((hqv 0).symm.trans ((h0_eq.symm ▸ ha_junc).trans hj0.symm))
  obtain ⟨hveq, hqv_id⟩ := singleReversedPath_eq_of_zero
    (by have := (cls[c].varAt s).2; omega)
    (by have := (cls[c'].varAt t').2; omega) qvHom hqv0
  exact ⟨t', Fin.ext (by omega),
    (hqv (Fin.last (n + 4))).trans
      (congrArg (targetVarEmb cls c' a t') (hqv_id (Fin.last (n + 4))))⟩

private theorem threeSAT_satisfiable_of_mpGraph (n : ℕ) (cls : List (Clause3 n))
    (hmp : threeSATTree n cls ∈ MPGraph (threeSATTarget n cls)) :
    ∃ α : Fin n → Bool, ∀ c ∈ cls, c.eval α = true := by
  let blkT := treeBlockSize n; let blkH := targetBlockSize n; let subH := targetSubBlock n
  · rcases hmp with ⟨h⟩
    have hclause_map : ∀ c : Fin cls.length,
        ∃ (c' : Fin cls.length) (a : Fin 7),
          cls[c'].negCode = cls[c].negCode ∧
          (∀ s : Fin 3, cls[c'].varAt s = cls[c].varAt s ∧
            targetLeafInfo n cls (h (treeVarEmb cls c s (Fin.last (n + 4)))).1 =
              some ((cls[c].varAt s).1,
                boolTripleAt ((validTriples cls[c'].forbid)[a]'(by simp [a.2])) s)) := by
      intro c
      obtain ⟨c', a, hnc, ha_junc⟩ := threeSAT_clause_junc n cls h c
      refine ⟨c', a, hnc, ?_⟩
      choose tf htf_var htf_end using threeSAT_clause_var n cls h c c' a ha_junc
      -- `tf : Fin 3 → Fin 3` satisfies `cls[c'].varAt (tf s) = cls[c].varAt s`; strict monotonicity
      -- of both `varAt`s forces `tf s = s`!
      have hmono_var : ∀ cl : Clause3 n, StrictMono cl.varAt := fun cl i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Clause3.varAt_zero, Clause3.varAt_one, Clause3.varAt_two] at hij ⊢
        · exact absurd hij (by decide)
        · exact cl.h01
        · exact cl.h01.trans cl.h12
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact cl.h12
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
      have htf_mono : StrictMono tf := fun i j hij ↦ by
        by_contra hge; push Not at hge
        have hle := (hmono_var cls[c']).monotone hge
        rw [htf_var i, htf_var j] at hle
        exact not_lt_of_ge hle (hmono_var cls[c] hij)
      have htf_id : ∀ s : Fin 3, tf s = s := by
        have h01' := htf_mono (show (0 : Fin 3) < 1 by decide)
        have h12' := htf_mono (show (1 : Fin 3) < 2 by decide)
        intro s; fin_cases s <;>
          (ext; have := (tf 0).2; have := (tf 1).2; have := (tf 2).2; dsimp at *; omega)
      intro s
      have hts := htf_id s
      have hve := hts ▸ htf_var s
      have hee := hts ▸ htf_end s
      refine ⟨hve, ?_⟩
      rw [hee]
      let rem := 1 + s.1 * (n + 4) + (n + 3); let loc := 12 + a.1 * subH + rem
      have hrem : rem < subH := targetSub_lt s.2 (by omega)
      have dm1 := div_mod_block blkH c'.1 loc (targetBlk_lt a.2 hrem)
      have dm2 := div_mod_block subH a.1 rem hrem
      have dm3 := div_mod_block (n + 4) s.1 (n + 3) (by omega)
      rw [targetLeafInfo_eq, targetVarEmb_val]
      rw [ite_eq_right (show (Fin.last (n + 4)).1 ≠ 0 from Nat.add_pos_right n (by decide) |>.ne')]
      have hfl : (Fin.last (n + 4)).1 - 1 = n + 3 := by simp [Fin.last]
      rw [hfl]
      have hunz : 1 + c'.1 * targetBlockSize n + 12 + a.1 * targetSubBlock n + 1 +
          s.1 * (n + 4) + (n + 3) ≠ 0 := by omega
      have hs1 : 1 + c'.1 * targetBlockSize n + 12 + a.1 * targetSubBlock n + 1 +
          s.1 * (n + 4) + (n + 3) - 1 = c'.1 * blkH + loc := by dsimp [loc, rem, blkH, subH]; omega
      have hn12 : ¬ loc < 12 := by dsimp [loc]; omega
      have hs12 : loc - 12 = a.1 * subH + rem := by dsimp [loc]; omega
      have hrz : rem ≠ 0 := by dsimp [rem]; omega
      have hr1 : rem - 1 = s.1 * (n + 4) + (n + 3) := by dsimp [rem]; omega
      simp only [blkH, subH] at hs1 hs12 dm1 dm2
      simp only [hunz, ↓reduceIte, hs1, dm1.1, dm1.2, c'.2, hn12, ↓reduceDIte, hs12, dm2.1,
        dm2.2, a.2, hrz, hr1, dm3.1, dm3.2, s.2, Option.some.injEq, Prod.mk.injEq]
      exact ⟨congrArg Fin.val hve, rfl⟩
    -- Define `α x = true` iff some clause occurrence `(c, s)` with `varAt s = x` has leaf label
    -- `true`; consistency cross-edges guarantee NO occurrence of `x` has label `false` when `α x`!
    choose cf af hncf hleaf using hclause_map
    let α (x : Fin n) : Bool :=
      decide (∃ (c : Fin cls.length) (s : Fin 3),
        cls[c].varAt s = x ∧
        boolTripleAt ((validTriples cls[cf c].forbid)[af c]'(by simp [(af c).2])) s = true)
    have hconsistent : ∀ (c : Fin cls.length) (s : Fin 3),
        α (cls[c].varAt s) =
          boolTripleAt ((validTriples cls[cf c].forbid)[af c]'(by simp [(af c).2])) s := by
      intro c s
      by_cases hlblt :
          boolTripleAt ((validTriples cls[cf c].forbid)[af c]'(by simp [(af c).2])) s = true
      · rw [hlblt]; simp only [α, decide_eq_true_eq]; exact ⟨c, s, rfl, hlblt⟩
      · have hlbl :
            boolTripleAt ((validTriples cls[cf c].forbid)[af c]'(by simp [(af c).2])) s = false :=
          Bool.eq_false_iff.mpr hlblt
        rw [hlbl]; apply Bool.eq_false_iff.mpr
        intro hαt
        obtain ⟨c₁, s₁, hv_eq, hlbl₁⟩ := of_decide_eq_true hαt
        -- Cross-edge from leaf `(c₁, s₁)` (true) to leaf `(c, s)` (false)!
        let u₁ := treeVarEmb cls c₁ s₁ (Fin.last (n + 4))
        let u₂ := treeVarEmb cls c s (Fin.last (n + 4))
        have hcr : targetCrossAdj n cls (h u₁).1 (h u₂).1 := by
          have hl1 := (hleaf c₁ s₁).2
          have hl2 := (hleaf c s).2
          rw [hlbl₁] at hl1; rw [hlbl] at hl2
          simp only [targetCrossAdj_eq, u₁, u₂]; rw [hl1, hl2]; exact congrArg Fin.val hv_eq
        have hH_one : (threeSATTarget n cls).struct.interp 0 ![h u₁, h u₂] = .one :=
          (target_edge_iff _ _).mpr (Or.inr hcr)
        have hT_one : (threeSATTree n cls).struct.interp 0 ![u₁, u₂] = .one :=
          (threeSAT_hom_adj_iff h u₁ u₂).mpr hH_one
        -- Contradiction: two leaves `u₁, u₂` of `T` are never adjacent!
        have htreeBlk_lt (s0 p0 : ℕ) (hs0 : s0 < 3) (hp0 : p0 < n + 4) :
            13 + s0 * (n + 4) + p0 < blkT := by
          have hm := Nat.mul_le_mul_right (n + 4) (show s0 ≤ 2 by omega)
          dsimp [blkT]; rw [treeBlockSize_eq]; omega
        have hleaf_T : ∀ (cc : Fin cls.length) (ss : Fin 3),
            let u := treeVarEmb cls cc ss (Fin.last (n + 4))
            (treeParentDir n cls u.1 = (u.1 - 1, true)) ∧
            (∀ (cc' : Fin cls.length) (ss' : Fin 3),
              u.1 - 1 ≠ (treeVarEmb cls cc' ss' (Fin.last (n + 4))).1) := by
          intro cc ss
          refine ⟨?_, fun cc' ss' heq ↦ ?_⟩
          · let loc := 13 + ss.1 * (n + 4) + (n + 3)
            have dm1 := div_mod_block blkT cc.1 loc (htreeBlk_lt ss.1 (n + 3) ss.2 (by omega))
            have dm2 := div_mod_block (n + 4) ss.1 (n + 3) (by omega)
            rw [treeVarEmb_val]
            have hn4 : n + 4 - 1 = n + 3 := by omega
            simp only [Fin.last, show n + 4 ≠ 0 by omega, ↓reduceIte, hn4]
            have hs1 : 1 + cc.1 * blkT + 13 + ss.1 * (n + 4) + (n + 3) - 1 = cc.1 * blkT + loc := by
              dsimp [loc]; omega
            have hlnz : (loc == 0) = false := beq_false_of_ne (by dsimp [loc]; omega)
            have hn12 : ¬ loc < 12 := by dsimp [loc]; omega
            have hne12 : (loc == 12) = false := beq_false_of_ne (by dsimp [loc]; omega)
            have hr13 : loc - 13 = ss.1 * (n + 4) + (n + 3) := by dsimp [loc]; omega
            have hpz : (n + 3 == 0) = false := beq_false_of_ne (by omega)
            have := (cls[cc].varAt ss).2
            rw [treeParentDir_eq]; dsimp only; simp only [blkT] at dm1 hs1
            rw [hs1, dm1.1, dm1.2]
            simp [hlnz, hn12, hne12, hr13, dm2.1, dm2.2, hpz, cc.2, ss.2]; omega
          · simp only [treeVarEmb_val, Fin.last, show n + 4 ≠ 0 by omega, ↓reduceIte] at heq
            let loc1 := 13 + ss.1 * (n + 4) + (n + 2)
            let loc2 := 13 + ss'.1 * (n + 4) + (n + 3)
            have dm1 := div_mod_block blkT cc.1 loc1 (htreeBlk_lt ss.1 (n + 2) ss.2 (by omega))
            have dm2 := div_mod_block blkT cc'.1 loc2 (htreeBlk_lt ss'.1 (n + 3) ss'.2 (by omega))
            have hbe : cc.1 * blkT + loc1 = cc'.1 * blkT + loc2 := by
              dsimp [loc1, loc2, blkT] at *; omega
            have hle := dm1.2.symm.trans ((congrArg (· % blkT) hbe).trans dm2.2)
            have dv1 := div_mod_block (n + 4) ss.1 (n + 2) (by omega)
            have dv2 := div_mod_block (n + 4) ss'.1 (n + 3) (by omega)
            have hve : ss.1 * (n + 4) + (n + 2) = ss'.1 * (n + 4) + (n + 3) := by
              dsimp [loc1, loc2] at hle; omega
            have := dv1.2.symm.trans ((congrArg (· % (n + 4)) hve).trans dv2.2); omega
        obtain ⟨hp2, hne2⟩ := hleaf_T c s
        obtain ⟨hp1, _⟩ := hleaf_T c₁ s₁
        rw [threeSATTree_interp] at hT_one
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hT_one
        have hcond :
            0 < u₂.1 ∧ u₁.1 = (treeParentDir n cls u₂.1).1 ∧ (treeParentDir n cls u₂.1).2 = true ∨
            0 < u₁.1 ∧ u₂.1 = (treeParentDir n cls u₁.1).1 ∧
              (treeParentDir n cls u₁.1).2 = false := by
          by_contra hnc; simp only [hnc, ↓reduceIte] at hT_one; exact Poset01.noConfusion hT_one
        rcases hcond with ⟨_, hx, _⟩ | ⟨_, _, hd⟩
        · dsimp [u₁, u₂] at hx hp2; rw [hp2] at hx; exact hne2 c₁ s₁ hx.symm
        · dsimp [u₁] at hd hp1; rw [hp1] at hd; cases hd
    refine ⟨α, fun cl hcl ↦ ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hcl
    let c : Fin cls.length := ⟨idx, hidx⟩
    have hfb_eq : cls[cf c].forbid = cls[c].forbid := by
      have hnc := congrArg Fin.val (hncf c)
      rw [Clause3.negCode_val, Clause3.negCode_val] at hnc
      rw [Clause3.forbid_eq, Clause3.forbid_eq]
      generalize cls[cf c].b0 = a0, cls[cf c].b1 = a1, cls[cf c].b2 = a2,
        cls[c].b0 = d0, cls[c].b1 = d1, cls[c].b2 = d2 at hnc ⊢
      cases a0 <;> cases a1 <;> cases a2 <;> cases d0 <;> cases d1 <;> cases d2 <;>
        first | rfl | exact absurd hnc (by decide)
    have h0 := hconsistent c 0; rw [Clause3.varAt_zero] at h0
    have h1' := hconsistent c 1; rw [Clause3.varAt_one] at h1'
    have h2 := hconsistent c 2; rw [Clause3.varAt_two] at h2
    let tr := (validTriples cls[cf c].forbid)[af c]'(by simp [(af c).2])
    have htr_mem : tr ∈ validTriples cls[cf c].forbid := List.getElem_mem _
    have htr_ne : tr ≠ cls[c].forbid := hfb_eq ▸ (mem_validTriples_iff _ _).mp htr_mem
    have htr_eq : (α cls[c].x0, α cls[c].x1, α cls[c].x2) = tr := by
      rcases htr : tr with ⟨b0, b1, b2⟩
      change _ = tr.1 at h0; change _ = tr.2.1 at h1'; change _ = tr.2.2 at h2
      rw [htr] at h0 h1' h2
      exact Prod.ext h0 (Prod.ext h1' h2)
    simp only [c, Fin.getElem_fin] at htr_eq htr_ne
    rw [Clause3.eval_eq, htr_eq]; exact decide_eq_true htr_ne


/-- Exact correctness of the `3`-SAT gadget pair (`mpartition_arxiv.tex:1247-1253`):
`cls` is satisfiable if and only if `threeSATTree n cls ∈ MPGraph (threeSATTarget n cls)`. -/
theorem threeSAT_satisfiable_iff_mem_mpGraph (n : ℕ) (cls : List (Clause3 n)) :
    (∃ α : Fin n → Bool, ∀ c ∈ cls, c.eval α = true) ↔
      threeSATTree n cls ∈ MPGraph (threeSATTarget n cls) :=
  ⟨threeSAT_mpGraph_of_satisfiable n cls, threeSAT_satisfiable_of_mpGraph n cls⟩

end Papers.arxiv_2107_13809
