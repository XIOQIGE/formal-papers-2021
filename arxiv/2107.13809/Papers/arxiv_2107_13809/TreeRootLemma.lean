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

public import Papers.arxiv_2107_13809.TreeGadget

import Mathlib.Tactic.FinCases

/-!
# Root-Preservation Lemma for the Section 7 `3`-SAT Tree Gadget (`lem:root2root`)

This module proves Lemma 7.4 (`lem:root2root`, `mpartition_arxiv.tex:1235-1253`) of Barsukov and
Kanté (`arXiv:2107.13809`): every homomorphism `h` from `threeSATTree n cls` to
`threeSATTarget n cls` preserves the root vertex (`h 0 = 0`).
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib PaperLib.Digraph Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

theorem srl_eq_ite {L r : ℕ} (x : Fin (L + 1)) :
    singleReversedLevel L r x = if x.1 ≤ r then (x.1 : ℤ) else (x.1 : ℤ) - 2 := by
  by_cases hx : x.1 ≤ r
  · simp [hx]
  · simp [hx, singleReversedLevel_of_gt (lt_of_not_ge hx)]

private theorem targetLevel_bounds {n : ℕ} {cls : List (Clause3 n)}
    (u : Fin (threeSATTarget n cls).numVerts) :
    0 ≤ targetLevel n cls u ∧ targetLevel n cls u ≤ (n : ℤ) + 13 ∧
    (targetLevel n cls u = 0 ↔ u.1 = 0) := by
  have hblk_pos : 0 < targetBlockSize n := by
    simp only [targetBlockSize_eq, targetSubBlock_eq]; omega
  have hsub_pos : 0 < targetSubBlock n := by simp only [targetSubBlock_eq]; omega
  by_cases hu0 : u.1 = 0
  · simp [targetLevel_eq, hu0]; omega
  · have hc : (u.1 - 1) / targetBlockSize n < cls.length :=
      Nat.div_lt_of_lt_mul (by
        rw [mul_comm]; exact Nat.sub_lt_left_of_lt_add (by omega) u.2)
    let c : Fin cls.length := ⟨(u.1 - 1) / targetBlockSize n, hc⟩
    have hcf : cls[(u.1 - 1) / targetBlockSize n]'hc = cls[c] := rfl
    let loc := (u.1 - 1) % targetBlockSize n
    have hloc_d : (u.1 - 1) % targetBlockSize n = loc := rfl
    rw [targetLevel_eq]
    simp only [hu0, ↓reduceIte, hc, ↓reduceDIte, hcf, hloc_d, iff_false]
    by_cases h12 : loc < 12
    · simp only [h12, ↓reduceDIte]
      have hlo : 1 ≤ singleReversedLevel 12 (cls[c].negCode.1 + 2) ⟨loc + 1, by omega⟩ := by
        simp only [srl_eq_ite]; split_ifs <;> omega
      have hhi : singleReversedLevel 12 (cls[c].negCode.1 + 2) ⟨loc + 1, by omega⟩ ≤ 10 := by
        have := cls[c].negCode.2; simp only [srl_eq_ite]; split_ifs <;> omega
      exact ⟨by omega, by omega, by omega⟩
    · simp only [h12, ↓reduceDIte]
      let rem := (loc - 12) % targetSubBlock n
      have hrem_d : (loc - 12) % targetSubBlock n = rem := rfl
      have hrem_lt : rem < targetSubBlock n := Nat.mod_lt _ hsub_pos
      by_cases hr0 : rem = 0
      · simp only [hrem_d, hr0, ↓reduceIte]; omega
      · have hs : (rem - 1) / (n + 4) < 3 :=
          Nat.div_lt_of_lt_mul (by rw [targetSubBlock_eq] at hrem_lt; omega)
        simp only [hrem_d, hr0, ↓reduceIte, hs, ↓reduceDIte]
        have hp_lt : (rem - 1) % (n + 4) < n + 4 := Nat.mod_lt _ (by omega)
        have hvar := (cls[c].varAt ⟨(rem - 1) / (n + 4), hs⟩).2
        have hlo : 1 ≤ singleReversedLevel (n + 4)
            ((cls[c].varAt ⟨(rem - 1) / (n + 4), hs⟩).1 + 2)
            ⟨(rem - 1) % (n + 4) + 1, by omega⟩ := by
          simp only [srl_eq_ite]; split_ifs <;> omega
        have hhi : singleReversedLevel (n + 4)
            ((cls[c].varAt ⟨(rem - 1) / (n + 4), hs⟩).1 + 2)
            ⟨(rem - 1) % (n + 4) + 1, by omega⟩ ≤ (n : ℤ) + 2 := by
          simp only [srl_eq_ite]; split_ifs <;> omega
        exact ⟨by omega, by omega, by omega⟩

theorem targetLevel_treeAdj {n : ℕ} {cls : List (Clause3 n)}
    (x y : Fin (threeSATTarget n cls).numVerts) (ht : targetTreeAdj n cls x.1 y.1) :
    targetLevel n cls y = targetLevel n cls x + 1 := by
  have hstep : ∀ (u : Fin (threeSATTarget n cls).numVerts), (hu : 0 < u.1) →
      let pd := targetParentDir n cls u.1
      ∃ hp : pd.1 < (threeSATTarget n cls).numVerts,
        targetLevel n cls u - targetLevel n cls ⟨pd.1, hp⟩ = if pd.2 then 1 else -1 := by
    intro u hu
    let blk := targetBlockSize n
    let sub := targetSubBlock n
    have hblk_d : targetBlockSize n = blk := rfl
    have hsub_d : targetSubBlock n = sub := rfl
    have hblk_eq : blk = 12 + 7 * sub := targetBlockSize_eq n
    have hsub_eq : sub = 1 + 3 * (n + 4) := targetSubBlock_eq n
    have hblk_pos : 0 < blk := by omega
    have hsub_pos : 0 < sub := by omega
    let c := (u.1 - 1) / blk
    let loc := (u.1 - 1) % blk
    have hc_d : (u.1 - 1) / blk = c := rfl
    have hloc_d : (u.1 - 1) % blk = loc := rfl
    have hloc_lt : loc < blk := Nat.mod_lt _ hblk_pos
    have hu_eq : u.1 = 1 + c * blk + loc := by
      have hd := Nat.div_add_mod (u.1 - 1) blk; rw [mul_comm, hc_d, hloc_d] at hd; omega
    have hu2 : u.1 < 1 + cls.length * blk := u.2
    have hc : c < cls.length :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.sub_lt_left_of_lt_add hu hu2)
    have hunz : u.1 ≠ 0 := by omega
    by_cases h0 : loc = 0
    · have hpd : targetParentDir n cls u.1 = (0, true) := by
        rw [targetParentDir_eq]; simp [hblk_d, hloc_d, h0]
      refine ⟨by rw [hpd]; exact Nat.zero_lt_of_lt u.2, ?_⟩
      have h12 : loc < 12 := by omega
      simp only [hpd, targetLevel_eq, hblk_d, hc_d, hloc_d, hunz, ↓reduceIte, hc, h12, ↓reduceDIte]
      simp [h0]
    · by_cases h12 : loc < 12
      · have hnzb : (loc == 0) = false := beq_false_of_ne h0
        have hpd : targetParentDir n cls u.1 =
            (u.1 - 1, decide (loc ≠ cls[c].negCode.1 + 2)) := by
          rw [targetParentDir_eq]; simp [hblk_d, hc_d, hloc_d, hnzb, h12, hc]
        refine ⟨by rw [hpd]; exact (show u.1 - 1 < u.1 by omega).trans u.2, ?_⟩
        have hdm_p := div_mod_block blk c (loc - 1) (by omega)
        have hp_nz : u.1 - 1 ≠ 0 := by omega
        have hp_sub : u.1 - 1 - 1 = c * blk + (loc - 1) := by omega
        have hp12 : loc - 1 < 12 := by omega
        simp only [hpd, targetLevel_eq, hblk_d, hunz, hp_nz, ↓reduceIte, hc_d, hloc_d,
          hp_sub, hdm_p.1, hdm_p.2, hc, h12, hp12, ↓reduceDIte, srl_eq_ite]
        have : loc - 1 + 1 = loc := by omega
        split_ifs <;> simp_all <;> omega
      · let a := (loc - 12) / sub
        let rem := (loc - 12) % sub
        have ha_d : (loc - 12) / sub = a := rfl
        have hrem_d : (loc - 12) % sub = rem := rfl
        have hrem_lt : rem < sub := Nat.mod_lt _ hsub_pos
        have ha : a < 7 := Nat.div_lt_of_lt_mul (by omega)
        have hloc_eq : loc = 12 + a * sub + rem := by
          have hd := Nat.div_add_mod (loc - 12) sub; rw [mul_comm, ha_d, hrem_d] at hd; omega
        have hnzb : (loc == 0) = false := beq_false_of_ne h0
        by_cases hr0 : rem = 0
        · have hpd : targetParentDir n cls u.1 = (1 + c * blk + 11, true) := by
            rw [targetParentDir_eq]; simp [hblk_d, hsub_d, hc_d, hloc_d, hrem_d, hnzb, h12, hr0]
          have hp_lt : 1 + c * blk + 11 < (threeSATTarget n cls).numVerts := by
            rw [threeSATTarget_numVerts, hblk_d]
            have : c * blk + blk ≤ cls.length * blk := by
              simpa [Nat.succ_mul] using Nat.mul_le_mul_right blk hc
            omega
          refine ⟨by rw [hpd]; exact hp_lt, ?_⟩
          have hdm_p := div_mod_block blk c 11 (by omega)
          have hp_nz : 1 + c * blk + 11 ≠ 0 := by omega
          have hp_sub : 1 + c * blk + 11 - 1 = c * blk + 11 := by omega
          have h11 : singleReversedLevel 12 (cls[c].negCode.1 + 2) ⟨12, by omega⟩ = 10 := by
            have := cls[c].negCode.2; simp only [srl_eq_ite]; split_ifs <;> omega
          have h11lt : (11 : ℕ) < 12 := by decide
          simp only [hpd, ↓reduceIte, targetLevel_eq, hblk_d, hsub_d, hunz, hp_nz, hc_d, hloc_d,
            hrem_d, hp_sub, hdm_p.1, hdm_p.2, hc, h12, h11lt, ↓reduceDIte, h11, hr0]
          norm_num
        · have hrzb : (rem == 0) = false := beq_false_of_ne hr0
          let s := (rem - 1) / (n + 4)
          let p := (rem - 1) % (n + 4)
          have hs_d : (rem - 1) / (n + 4) = s := rfl
          have hp_d : (rem - 1) % (n + 4) = p := rfl
          have hp_lt4 : p < n + 4 := Nat.mod_lt _ (by omega)
          have hs : s < 3 := Nat.div_lt_of_lt_mul (by omega)
          have hcs : c < cls.length ∧ s < 3 := ⟨hc, hs⟩
          have hrem_eq : rem = 1 + s * (n + 4) + p := by
            have hd := Nat.div_add_mod (rem - 1) (n + 4); rw [mul_comm, hs_d, hp_d] at hd; omega
          by_cases hp0 : p = 0
          · have hpd : targetParentDir n cls u.1 = (1 + c * blk + 12 + a * sub, true) := by
              rw [targetParentDir_eq]
              simp [hblk_d, hsub_d, hc_d, hloc_d, ha_d, hrem_d, hp_d, hnzb, h12, hrzb, hp0]
            have hpar_lt : 1 + c * blk + 12 + a * sub < (threeSATTarget n cls).numVerts := by
              rw [threeSATTarget_numVerts, hblk_d]
              have : c * blk + blk ≤ cls.length * blk := by
                simpa [Nat.succ_mul] using Nat.mul_le_mul_right blk hc
              have : a * sub + sub ≤ 7 * sub := by
                simpa [Nat.succ_mul] using Nat.mul_le_mul_right sub ha
              omega
            refine ⟨by rw [hpd]; exact hpar_lt, ?_⟩
            have hdm_p := div_mod_block blk c (12 + a * sub) (by omega)
            have hdms_p := div_mod_block sub a 0 hsub_pos
            have hp_nz : 1 + c * blk + 12 + a * sub ≠ 0 := by omega
            have hp_sub : 1 + c * blk + 12 + a * sub - 1 = c * blk + (12 + a * sub) := by omega
            have hpn12 : ¬ 12 + a * sub < 12 := by omega
            have hpsub12 : 12 + a * sub - 12 = a * sub + 0 := by omega
            have h1lvl : singleReversedLevel (n + 4) ((cls[c].varAt ⟨s, hs⟩).1 + 2)
                ⟨1, by omega⟩ = 1 := by simp only [srl_eq_ite]; split_ifs <;> omega
            simp only [hpd, ↓reduceIte, targetLevel_eq, hblk_d, hsub_d, hunz, hp_nz, hc_d, hloc_d,
              hrem_d, hs_d, hp_d, hp_sub, hdm_p.1, hdm_p.2, hc, h12, hpn12, ↓reduceDIte, hpsub12,
              hdms_p.2, hr0, hs, hp0, h1lvl]
            norm_num
          · have hpzb : (p == 0) = false := beq_false_of_ne hp0
            have hpd : targetParentDir n cls u.1 =
                (u.1 - 1, decide (p ≠ (cls[c].varAt ⟨s, hs⟩).1 + 2)) := by
              rw [targetParentDir_eq]
              simp [hblk_d, hsub_d, hc_d, hloc_d, hrem_d, hs_d, hp_d, hnzb, h12, hrzb, hpzb, hcs]
            refine ⟨by rw [hpd]; exact (show u.1 - 1 < u.1 by omega).trans u.2, ?_⟩
            have hdm_p := div_mod_block blk c (loc - 1) (by omega)
            have hdms_p := div_mod_block sub a (rem - 1) (by omega)
            have hdmv_p := div_mod_block (n + 4) s (p - 1) (by omega)
            have hp_nz : u.1 - 1 ≠ 0 := by omega
            have hp_sub : u.1 - 1 - 1 = c * blk + (loc - 1) := by omega
            have hpn12 : ¬ loc - 1 < 12 := by omega
            have hpl12 : loc - 1 - 12 = a * sub + (rem - 1) := by omega
            have hprnz : rem - 1 ≠ 0 := by omega
            have hpr1 : rem - 1 - 1 = s * (n + 4) + (p - 1) := by omega
            simp only [hpd, targetLevel_eq, hblk_d, hsub_d, hunz, hp_nz, ↓reduceIte, hc_d, hloc_d,
              hrem_d, hs_d, hp_d, hp_sub, hdm_p.1, hdm_p.2, hc, h12, hpn12, ↓reduceDIte, hpl12,
              hdms_p.2, hprnz, hpr1, hdmv_p.1, hdmv_p.2, hr0, hs, srl_eq_ite]
            have : p - 1 + 1 = p := by omega
            split_ifs <;> simp_all <;> omega
  rcases ht with ⟨hy, hx, hd⟩ | ⟨hx, hy, hd⟩
  · obtain ⟨hp, hdiff⟩ := hstep y hy
    have hxeq : (⟨(targetParentDir n cls y.1).1, hp⟩ : Fin _) = x := Fin.ext hx.symm
    rw [hxeq, ite_eq_left hd] at hdiff; omega
  · obtain ⟨hp, hdiff⟩ := hstep x hx
    have hyeq : (⟨(targetParentDir n cls x.1).1, hp⟩ : Fin _) = y := Fin.ext hy.symm
    rw [hyeq, ite_eq_right (by simp [hd])] at hdiff; omega

theorem targetLeaf_no_tree_out {n : ℕ} {cls : List (Clause3 n)}
    (x y : Fin (threeSATTarget n cls).numVerts) (hlf : (targetLeafInfo n cls x.1).isSome) :
    ¬ targetTreeAdj n cls x.1 y.1 := by
  intro ht
  have hlvl := targetLevel_treeAdj x y ht
  have hy_hi := (targetLevel_bounds y).2.1
  -- Every leaf has `targetLevel = n + 13`!
  have hx_eq : targetLevel n cls x = (n : ℤ) + 13 := by
    have hne := Option.isSome_iff_ne_none.mp hlf
    rw [targetLeafInfo_eq] at hne
    split_ifs at hne with h0 hc h12 ha hr0 hs hp <;> try exact (hne rfl).elim
    rw [targetLevel_eq]
    simp only [h0, ↓reduceIte, hc, h12, ↓reduceDIte, hr0, hs]
    have hvar := (cls[(x.1 - 1) / targetBlockSize n].varAt ⟨_, hs⟩).2
    have hpeq : (((x.1 - 1) % targetBlockSize n - 12) % targetSubBlock n - 1) % (n + 4) =
        n + 3 := hp
    simp only [srl_eq_ite]; split_ifs <;> omega
  omega

theorem targetFalseLeaf_out_zero {n : ℕ} {cls : List (Clause3 n)}
    (x y : Fin (threeSATTarget n cls).numVerts) {vx : ℕ}
    (hlf : targetLeafInfo n cls x.1 = some (vx, false)) :
    (threeSATTarget n cls).struct.interp 0 ![x, y] ≠ .one := by
  intro h1
  rcases (target_edge_iff x y).mp h1 with ht | hc
  · exact targetLeaf_no_tree_out x y (by simp [hlf]) ht
  · rw [targetCrossAdj_eq, hlf] at hc; exact hc

theorem targetCrossAdj_ends {n : ℕ} {cls : List (Clause3 n)}
    {x y : Fin (threeSATTarget n cls).numVerts} (hc : targetCrossAdj n cls x.1 y.1) :
    ∃ v : ℕ, targetLeafInfo n cls x.1 = some (v, true) ∧
      targetLeafInfo n cls y.1 = some (v, false) := by
  simp only [targetCrossAdj_eq] at hc
  cases hx : targetLeafInfo n cls x.1 with
  | none => rw [hx] at hc; exact hc.elim
  | some px =>
    rcases px with ⟨vx, _ | _⟩
    · rw [hx] at hc; exact hc.elim
    · cases hy : targetLeafInfo n cls y.1 with
      | none => rw [hx, hy] at hc; exact hc.elim
      | some py =>
        rcases py with ⟨vy, _ | _⟩
        · rw [hx, hy] at hc; subst hc; exact ⟨vx, rfl, rfl⟩
        · rw [hx, hy] at hc; exact hc.elim

/-- Unique tree out-neighbor of a vertex at level `n + 22` entering a leaf `y` is `y` itself:
if `targetTreeAdj w y` and `targetTreeAdj w y'` with `y` a leaf, then `y' = y`! -/
private theorem targetLeaf_parent_unique_out {n : ℕ} {cls : List (Clause3 n)}
    {w y y' : Fin (threeSATTarget n cls).numVerts}
    (hlf : (targetLeafInfo n cls y.1).isSome)
    (hwy : targetTreeAdj n cls w.1 y.1) (hwy' : targetTreeAdj n cls w.1 y'.1) : y' = y := by
  -- Extract `y`'s coordinates (`p = n + 3`), so `w = y - 1` (`p = n + 2`).
  have hy_info := Option.isSome_iff_ne_none.mp hlf
  rw [targetLeafInfo_eq] at hy_info
  split_ifs at hy_info with hy0 hc h12 ha hr0 hs hp <;> try exact (hy_info rfl).elim
  let blk := targetBlockSize n
  let sub := targetSubBlock n
  have hblk_pos : 0 < blk := by simp only [blk, targetBlockSize_eq, targetSubBlock_eq]; omega
  have hsub_pos : 0 < sub := by simp only [sub, targetSubBlock_eq]; omega
  let c := (y.1 - 1) / blk
  let loc := (y.1 - 1) % blk
  let a := (loc - 12) / sub
  let rem := (loc - 12) % sub
  let s := (rem - 1) / (n + 4)
  have hblk_d : targetBlockSize n = blk := rfl
  have hsub_d : targetSubBlock n = sub := rfl
  have hblk_eq : blk = 12 + 7 * sub := targetBlockSize_eq n
  have hsub_eq : sub = 1 + 3 * (n + 4) := targetSubBlock_eq n
  have hc_d : (y.1 - 1) / blk = c := rfl
  have hloc_d : (y.1 - 1) % blk = loc := rfl
  have ha_d : (loc - 12) / sub = a := rfl
  have hrem_d : (loc - 12) % sub = rem := rfl
  have hs_d : (rem - 1) / (n + 4) = s := rfl
  have hpeq : (rem - 1) % (n + 4) = n + 3 := hp
  have hn12 : ¬ loc < 12 := h12
  have hrnz : rem ≠ 0 := hr0
  have hloc_lt : loc < blk := Nat.mod_lt _ hblk_pos
  have hrem_lt : rem < sub := Nat.mod_lt _ hsub_pos
  have hrem_ge : n + 4 ≤ rem := by
    have hd := Nat.div_add_mod (rem - 1) (n + 4); omega
  have hvar := (cls[c].varAt ⟨s, hs⟩).2
  have hp_ne : n + 3 ≠ (cls[c].varAt ⟨s, hs⟩).1 + 2 := by omega
  have hp2_ne : n + 2 ≠ (cls[c].varAt ⟨s, hs⟩).1 + 2 := by omega
  have hcs : c < cls.length ∧ s < 3 := ⟨hc, hs⟩
  have hpd_y : targetParentDir n cls y.1 = (y.1 - 1, true) := by
    have hnz : (loc == 0) = false := beq_false_of_ne (by omega)
    have hrz : (rem == 0) = false := beq_false_of_ne hrnz
    have hpz : (n + 3 == 0) = false := beq_false_of_ne (by omega)
    rw [targetParentDir_eq]
    simp [hblk_d, hsub_d, hc_d, hloc_d, hrem_d, hs_d, hpeq, hnz, hn12, hrz, hpz, hcs, hp_ne]
  have hwsub : y.1 - 1 - 1 = c * blk + (loc - 1) := by
    have hd := Nat.div_add_mod (y.1 - 1) blk; rw [mul_comm] at hd; dsimp [c, loc]; omega
  have hl12 : loc - 1 - 12 = a * sub + (rem - 1) := by
    have hd := Nat.div_add_mod (loc - 12) sub; rw [mul_comm] at hd; dsimp [a, rem]; omega
  have hr1 : rem - 1 - 1 = s * (n + 4) + (n + 2) := by
    have hd := Nat.div_add_mod (rem - 1) (n + 4); rw [mul_comm] at hd; dsimp [s]; omega
  have hpd_ym1 : (targetParentDir n cls (y.1 - 1)).2 = true := by
    have hdm := div_mod_block blk c (loc - 1) (by omega)
    have hdms := div_mod_block sub a (rem - 1) (by omega)
    have hdmv := div_mod_block (n + 4) s (n + 2) (by omega)
    have hnz : (loc - 1 == 0) = false := beq_false_of_ne (by omega)
    have hn12' : ¬ loc - 1 < 12 := by omega
    have hrz : (rem - 1 == 0) = false := beq_false_of_ne (by omega)
    have hpz : (n + 2 == 0) = false := beq_false_of_ne (by omega)
    rw [targetParentDir_eq]
    simp only [hblk_d, hsub_d, hwsub, hdm.1, hdm.2, hnz, Bool.false_eq_true, ↓reduceIte, hn12',
      hl12, hdms.2, hrz, hr1, hdmv.1, hdmv.2, hpz, hcs, decide_eq_true_eq]
    exact hp2_ne
  have hw_eq : w.1 = y.1 - 1 := by
    rcases hwy with ⟨_, hx, _⟩ | ⟨_, hy_eq, hd⟩
    · rw [hpd_y] at hx; exact hx
    · exfalso
      have hw0 : 0 < w.1 := by
        by_contra h0; have hwz : w.1 = 0 := by omega
        have : y.1 = (targetParentDir n cls 0).1 := hwz ▸ hy_eq
        exact hy0 (by simpa [targetParentDir_eq] using this)
      have hweq : y.1 = w.1 - 1 := by
        have hpd2 : (targetParentDir n cls w.1).2 = false := hd
        rw [targetParentDir_eq] at hy_eq hpd2
        dsimp +zeta only at hy_eq hpd2
        split_ifs at hy_eq hpd2 <;> simp_all
      have hwy1 : w.1 = y.1 + 1 := by omega
      have hdm2 := div_mod_block blk c (loc + 1) (by
        by_contra hge
        have hle1 : loc + 1 = blk := by omega
        have hsub12 : loc - 12 = 7 * sub - 1 := by omega
        have hrm : (7 * sub - 1) % sub = sub - 1 := by
          have : 7 * sub - 1 = 6 * sub + (sub - 1) := by omega
          rw [this, (div_mod_block sub 6 (sub - 1) (by omega)).2]
        have hrm2 : rem = 3 * (n + 4) := by rw [← hrem_d, hsub12, hrm]; omega
        have h3 : (rem - 1) / (n + 4) = 2 ∧ (rem - 1) % (n + 4) = n + 3 :=
          by rw [show rem - 1 = 2 * (n + 4) + (n + 3) by omega]
             exact div_mod_block (n + 4) 2 (n + 3) (by omega)
        have hsubw : w.1 - 1 = (c + 1) * blk + 0 := by
          have hd0 := Nat.div_add_mod (y.1 - 1) blk; rw [mul_comm, hc_d, hloc_d] at hd0
          rw [hwy1, Nat.succ_mul]; omega
        have hpdw0 : (targetParentDir n cls w.1).2 = true := by
          rw [targetParentDir_eq]; simp [hblk_d, hsubw]
        rw [hpdw0] at hd; cases hd)
      have hsubw : w.1 - 1 = c * blk + (loc + 1) := by
        have hd0 := Nat.div_add_mod (y.1 - 1) blk; rw [mul_comm, hc_d, hloc_d] at hd0; omega
      have hpdw_t : (targetParentDir n cls w.1).2 = true := by
        have hnz' : (loc + 1 == 0) = false := beq_false_of_ne (by omega)
        have hn12'' : ¬ loc + 1 < 12 := by omega
        by_cases hrm0 : (loc + 1 - 12) % sub = 0
        · rw [targetParentDir_eq]; dsimp only
          simp only [hblk_d, hsub_d, hsubw, hdm2.2, hnz', Bool.false_eq_true, ↓reduceIte, hn12'',
            hrm0, beq_self_eq_true]
        · have hrm_eq : (loc + 1 - 12) % sub = rem + 1 := by
            have hd0 := Nat.div_add_mod (loc - 12) sub; rw [mul_comm, ha_d, hrem_d] at hd0
            have hlt' : rem + 1 < sub := by
              by_contra hge; have : loc + 1 - 12 = (a + 1) * sub := by rw [Nat.succ_mul]; omega
              exact hrm0 (by rw [this, Nat.mul_mod_left])
            have : loc + 1 - 12 = a * sub + (rem + 1) := by omega
            rw [this, (div_mod_block sub a (rem + 1) hlt').2]
          have hp0' : (rem + 1 - 1) % (n + 4) = 0 := by
            have hd0 := Nat.div_add_mod (rem - 1) (n + 4); rw [mul_comm, hs_d, hpeq] at hd0
            have : rem + 1 - 1 = (s + 1) * (n + 4) := by rw [Nat.succ_mul]; omega
            rw [this, Nat.mul_mod_left]
          have hrz' : (rem + 1 == 0) = false := beq_false_of_ne (by omega)
          rw [targetParentDir_eq]; dsimp only
          simp only [hblk_d, hsub_d, hsubw, hdm2.2, hnz', Bool.false_eq_true, ↓reduceIte, hn12'',
            hrm_eq, hrz', hp0', beq_self_eq_true]
      rw [hpdw_t] at hd; cases hd
  have hpd_w2 : (targetParentDir n cls w.1).2 = true := hw_eq ▸ hpd_ym1
  rcases hwy' with ⟨hy'0, hpar_eq, _⟩ | ⟨_, _, hd⟩
  · ext
    rw [targetParentDir_eq] at hpar_eq; simp only [hblk_d, hsub_d] at hpar_eq
    have hw_ne0 : y.1 - 1 ≠ 0 := by omega
    have hw_mod : (y.1 - 1 - 1) % blk = loc - 1 := by
      rw [hwsub, (div_mod_block blk c (loc - 1) (by omega)).2]
    have hw_rem : (loc - 1 - 12) % sub = rem - 1 := by
      rw [hl12, (div_mod_block sub a (rem - 1) (by omega)).2]
    have hrem1_pos : 0 < rem - 1 := by omega
    rw [hw_eq] at hpar_eq
    by_cases g1 : ((y'.1 - 1) % blk == 0) = true
    · rw [ite_eq_left g1] at hpar_eq; exact absurd hpar_eq hw_ne0
    rw [ite_eq_right g1] at hpar_eq
    by_cases g2 : (y'.1 - 1) % blk < 12
    · rw [ite_eq_left g2] at hpar_eq; exact (by change y.1 - 1 = y'.1 - 1 at hpar_eq; omega)
    rw [ite_eq_right g2] at hpar_eq
    by_cases g3 : (((y'.1 - 1) % blk - 12) % sub == 0) = true
    · rw [ite_eq_left g3] at hpar_eq
      change y.1 - 1 = 1 + (y'.1 - 1) / blk * blk + 11 at hpar_eq
      have hm := (div_mod_block blk ((y'.1 - 1) / blk) 11 (by omega)).2
      have : (y.1 - 1 - 1) % blk = 11 := by
        rw [show y.1 - 1 - 1 = (y'.1 - 1) / blk * blk + 11 by omega, hm]
      rw [hw_mod] at this; omega
    rw [ite_eq_right g3] at hpar_eq
    by_cases g4 : ((((y'.1 - 1) % blk - 12) % sub - 1) % (n + 4) == 0) = true
    · rw [ite_eq_left g4] at hpar_eq
      change y.1 - 1 = 1 + (y'.1 - 1) / blk * blk + 12 +
        ((y'.1 - 1) % blk - 12) / sub * sub at hpar_eq
      have hl' : 12 + ((y'.1 - 1) % blk - 12) / sub * sub < blk := by
        have := Nat.mod_lt (y'.1 - 1) hblk_pos
        have := Nat.div_mul_le_self ((y'.1 - 1) % blk - 12) sub; omega
      have hm := (div_mod_block blk ((y'.1 - 1) / blk) _ hl').2
      have h1 : loc - 1 = 12 + ((y'.1 - 1) % blk - 12) / sub * sub := by
        rw [← hw_mod, show y.1 - 1 - 1 = (y'.1 - 1) / blk * blk +
          (12 + ((y'.1 - 1) % blk - 12) / sub * sub) by omega, hm]
      have h2 : (loc - 1 - 12) % sub = 0 := by
        rw [show loc - 1 - 12 = ((y'.1 - 1) % blk - 12) / sub * sub by omega, Nat.mul_mod_left]
      rw [hw_rem] at h2; omega
    · rw [ite_eq_right g4] at hpar_eq
      change y.1 - 1 = y'.1 - 1 at hpar_eq; omega
  · rw [hpd_w2] at hd; cases hd

/-- Along any embedded `singleReversedPath L r` (`2 ≤ r`, `r + 3 ≤ L`) mapped into `H` via edges,
every non-last arc (and even the last arc when vertex `L` has an out-neighbor in `H`) must map to a
tree arc of `H` (never a cross-arc)! -/
theorem srp_maps_to_treeAdj {n L r : ℕ} {cls : List (Clause3 n)}
    (hr_lo : 2 ≤ r) (hr_hi : r + 3 ≤ L)
    (g : Fin (L + 1) → Fin (threeSATTarget n cls).numVerts)
    (hg : ∀ j k : Fin (L + 1), (singleReversedPath L r).Adj j k →
      (threeSATTarget n cls).struct.interp 0 ![g j, g k] = .one) :
    (∀ j k : Fin (L + 1), (singleReversedPath L r).Adj j k →
      ¬ (j.1 = L - 1 ∧ k.1 = L) → targetTreeAdj n cls (g j).1 (g k).1) ∧
    ((∃ z, (threeSATTarget n cls).struct.interp 0 ![g (Fin.last L), z] = .one) →
      ∀ j k : Fin (L + 1), (singleReversedPath L r).Adj j k →
        targetTreeAdj n cls (g j).1 (g k).1) := by
  have hfarc : ∀ i : ℕ, (hi : i + 1 ≤ L) → i ≠ r →
      (singleReversedPath L r).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := fun i hi hne ↦
    (srpAdjNat_iff _ _).mp (by simp [srpAdjNat_eq, hne])
  have hbarc : (singleReversedPath L r).Adj ⟨r + 1, by omega⟩ ⟨r, by omega⟩ :=
    (srpAdjNat_iff _ _).mp (by simp [srpAdjNat_eq])
  have hnot_cross_if_out : ∀ a b c : Fin (L + 1),
      (singleReversedPath L r).Adj a b → (singleReversedPath L r).Adj b c →
      targetTreeAdj n cls (g a).1 (g b).1 := by
    intro a b c hab hbc
    rcases (target_edge_iff (g a) (g b)).mp (hg a b hab) with ht | hcr
    · exact ht
    · obtain ⟨v, _, hfb⟩ := targetCrossAdj_ends hcr
      exact (targetFalseLeaf_out_zero (g b) (g c) hfb (hg b c hbc)).elim
  have hnot_cross_r1 : targetTreeAdj n cls (g ⟨r + 1, by omega⟩).1 (g ⟨r, by omega⟩).1 := by
    rcases (target_edge_iff _ _).mp (hg _ _ hbarc) with ht | hcr
    · exact ht
    · obtain ⟨v, htrue, _⟩ := targetCrossAdj_ends hcr
      have h12 := hg _ _ (hfarc (r + 1) (by omega) (by omega))
      rcases (target_edge_iff _ _).mp h12 with ht12 | hcr12
      · exact (targetLeaf_no_tree_out _ _ (by simp [htrue]) ht12).elim
      · obtain ⟨v2, _, hfalse2⟩ := targetCrossAdj_ends hcr12
        exact (targetFalseLeaf_out_zero _ _ hfalse2
          (hg _ _ (hfarc (r + 2) (by omega) (by omega)))).elim
  have hnot_cross_rm1 : targetTreeAdj n cls (g ⟨r - 1, by omega⟩).1 (g ⟨r, by omega⟩).1 := by
    have harm : (singleReversedPath L r).Adj ⟨r - 1, by omega⟩ ⟨r, by omega⟩ := by
      have := hfarc (r - 1) (by omega) (by omega)
      have heq : (⟨r - 1 + 1, by omega⟩ : Fin (L + 1)) = ⟨r, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [heq] at this
    rcases (target_edge_iff _ _).mp (hg _ _ harm) with ht | hcr
    · exact ht
    · obtain ⟨v, _, hfr⟩ := targetCrossAdj_ends hcr
      have h12 : targetTreeAdj n cls (g ⟨r + 1, by omega⟩).1 (g ⟨r + 2, by omega⟩).1 :=
        hnot_cross_if_out _ _ ⟨r + 3, by omega⟩
          (hfarc (r + 1) (by omega) (by omega)) (hfarc (r + 2) (by omega) (by omega))
      have heq := targetLeaf_parent_unique_out (by rw [hfr]; rfl) hnot_cross_r1 h12
      have hfr2 : targetLeafInfo n cls (g ⟨r + 2, by omega⟩).1 = some (v, false) := by
        rw [heq]; exact hfr
      exact (targetFalseLeaf_out_zero _ _ hfr2
        (hg _ _ (hfarc (r + 2) (by omega) (by omega)))).elim
  have hmain : ∀ j k : Fin (L + 1), (singleReversedPath L r).Adj j k →
      ¬ (j.1 = L - 1 ∧ k.1 = L) → targetTreeAdj n cls (g j).1 (g k).1 := by
    intro j k hadj hnotlast
    have hs := (srpAdjNat_iff j k).mpr hadj
    simp only [srpAdjNat_eq, decide_eq_true_eq] at hs
    rcases hs with ⟨hjk, hjne⟩ | ⟨hjr, hkr⟩
    · by_cases hkr : k.1 = r
      · have hjv : (g j).1 = (g ⟨r - 1, by omega⟩).1 := congrArg (fun x ↦ (g x).1)
          (Fin.ext (by dsimp only; omega))
        have hkv : (g k).1 = (g ⟨r, by omega⟩).1 := congrArg (fun x ↦ (g x).1) (Fin.ext hkr)
        rwa [hjv, hkv]
      · have hklt : k.1 < L := by omega
        exact hnot_cross_if_out j k ⟨k.1 + 1, by omega⟩ hadj (hfarc k.1 (by omega) hkr)
    · have hjv : (g j).1 = (g ⟨r + 1, by omega⟩).1 := congrArg (fun x ↦ (g x).1) (Fin.ext hjr)
      have hkv : (g k).1 = (g ⟨r, by omega⟩).1 := congrArg (fun x ↦ (g x).1) (Fin.ext hkr)
      rwa [hjv, hkv]
  refine ⟨hmain, fun ⟨z, hz⟩ j k hadj ↦ ?_⟩
  by_cases hlast : j.1 = L - 1 ∧ k.1 = L
  · rcases (target_edge_iff (g j) (g k)).mp (hg j k hadj) with ht | hcr
    · exact ht
    · obtain ⟨v, _, hfk⟩ := targetCrossAdj_ends hcr
      have hkeq : k = Fin.last L := Fin.ext hlast.2
      exact (targetFalseLeaf_out_zero (g (Fin.last L)) z (hkeq ▸ hfk) hz).elim
  · exact hmain j k hadj hlast

/-- Auxiliary contradiction for Lemma 7.4: if a homomorphism `h : threeSATTree n cls →
threeSATTarget n cls` puts the junction of clause `c0` at level `12`, then all variable paths from
that junction fall into one target variable branch and force `cls[c0].varAt 0 = cls[c0].varAt 1`. -/
private theorem lem_root2root_no_level_twelve {n : ℕ} {cls : List (Clause3 n)} (c0 : Fin cls.length)
    (h : (lift01ToStar (threeSATTree n cls)).struct.Hom (threeSATTarget n cls).struct)
    (h1 : ∀ x y : Fin (threeSATTree n cls).numVerts,
      (threeSATTree n cls).struct.interp 0 ![x, y] = .one →
      (threeSATTarget n cls).struct.interp 0 ![h x, h y] = .one)
    (hj12 : targetLevel n cls (h (treeJunc cls c0)) = 12)
    (hvar_prefix : ∀ (s : Fin 3) (j k : Fin (n + 4)),
      (singleReversedPath (n + 3) ((cls[c0].varAt s).1 + 2)).Adj j k →
      targetTreeAdj n cls (h (treeVarEmb cls c0 s j.castSucc)).1
        (h (treeVarEmb cls c0 s k.castSucc)).1)
    (hvar_lvl : ∀ (s : Fin 3) (k : Fin (n + 4)),
      targetLevel n cls (h (treeVarEmb cls c0 s k.castSucc)) =
        targetLevel n cls (h (treeJunc cls c0)) +
          singleReversedLevel (n + 3) ((cls[c0].varAt s).1 + 2) k) : False := by
  let blk := targetBlockSize n
  let sub := targetSubBlock n
  have hblk_d : targetBlockSize n = blk := rfl
  have hsub_d : targetSubBlock n = sub := rfl
  have hblk_eq : blk = 12 + 7 * sub := targetBlockSize_eq n
  have hsub_eq : sub = 1 + 3 * (n + 4) := targetSubBlock_eq n
  have hblk_pos : 0 < blk := by omega
  have hsub_pos : 0 < sub := by omega
  have hbound_loc (a0 s0 q0 : ℕ) (ha0 : a0 < 7) (hs0 : s0 < 3) (hq0 : q0 < n + 4) :
      1 + s0 * (n + 4) + q0 < sub ∧ 12 + a0 * sub + (1 + s0 * (n + 4) + q0) < blk := by
    have h1' : s0 * (n + 4) ≤ 2 * (n + 4) := Nat.mul_le_mul_right _ (by omega)
    have h2' : a0 * sub + sub ≤ 7 * sub := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right sub ha0
    exact ⟨by omega, by omega⟩
  have hpar_lt : ∀ z : Fin (threeSATTarget n cls).numVerts,
      12 ≤ targetLevel n cls z →
        (targetParentDir n cls z.1).1 < (threeSATTarget n cls).numVerts := by
    intro z hlz
    have hz0 : 0 < z.1 := by
      by_contra h0; have hze : z.1 = 0 := by omega
      rw [targetLevel_eq, ite_eq_left hze] at hlz; omega
    have hd1 := Nat.div_add_mod (z.1 - 1) blk; rw [mul_comm] at hd1
    have hd2 := Nat.div_add_mod ((z.1 - 1) % blk - 12) sub; rw [mul_comm] at hd2
    have hltz : (targetParentDir n cls z.1).1 < z.1 := by
      rw [targetParentDir_eq]; simp only [hblk_d, hsub_d]
      by_cases g1 : ((z.1 - 1) % blk == 0) = true
      · rw [ite_eq_left g1]; exact hz0
      rw [ite_eq_right g1]
      by_cases g2 : (z.1 - 1) % blk < 12
      · rw [ite_eq_left g2]; omega
      rw [ite_eq_right g2]
      by_cases g3 : (((z.1 - 1) % blk - 12) % sub == 0) = true
      · rw [ite_eq_left g3]; omega
      rw [ite_eq_right g3]; simp only [beq_iff_eq] at g3
      by_cases g4 : ((((z.1 - 1) % blk - 12) % sub - 1) % (n + 4) == 0) = true
      · rw [ite_eq_left g4]; omega
      · rw [ite_eq_right g4]; omega
    exact hltz.trans z.2
  have hcoord_of_ge12 : ∀ z : Fin (threeSATTarget n cls).numVerts,
      12 ≤ targetLevel n cls z →
      ∃ (cz : Fin cls.length) (az : Fin 7) (sz : Fin 3) (pz : Fin (n + 4)),
        z.1 = 1 + cz.1 * blk + 12 + az.1 * sub + 1 + sz.1 * (n + 4) + pz.1 := by
    intro z hlz
    have hz0 : z.1 ≠ 0 := fun e ↦ by rw [targetLevel_eq, ite_eq_left e] at hlz; omega
    have hcz : (z.1 - 1) / blk < cls.length :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.sub_lt_left_of_lt_add (by omega) z.2)
    have hloc_lt : (z.1 - 1) % blk < blk := Nat.mod_lt _ hblk_pos
    have hnl12 : ¬ (z.1 - 1) % blk < 12 := fun hlt ↦ by
      rw [targetLevel_eq] at hlz
      simp only [hblk_d, hz0, ↓reduceIte, hcz, hlt, ↓reduceDIte, srl_eq_ite] at hlz
      have := cls[(z.1 - 1) / blk].negCode.2; split_ifs at hlz <;> omega
    let loc := (z.1 - 1) % blk
    have hloc_d : (z.1 - 1) % blk = loc := rfl
    have hnl12' : ¬ loc < 12 := hnl12
    have ha : (loc - 12) / sub < 7 := Nat.div_lt_of_lt_mul (by omega)
    have hrem_lt : (loc - 12) % sub < sub := Nat.mod_lt _ hsub_pos
    have hrz : (loc - 12) % sub ≠ 0 := fun e ↦ by
      rw [targetLevel_eq] at hlz
      simp only [hblk_d, hsub_d, hloc_d, hz0, ↓reduceIte, hcz, hnl12', ↓reduceDIte, e] at hlz
      omega
    have hs : ((loc - 12) % sub - 1) / (n + 4) < 3 := Nat.div_lt_of_lt_mul (by omega)
    refine ⟨⟨(z.1 - 1) / blk, hcz⟩, ⟨(loc - 12) / sub, ha⟩,
      ⟨((loc - 12) % sub - 1) / (n + 4), hs⟩,
      ⟨((loc - 12) % sub - 1) % (n + 4), Nat.mod_lt _ (by omega)⟩, ?_⟩
    have d1 := Nat.div_add_mod (z.1 - 1) blk; rw [mul_comm, hloc_d] at d1
    have d2 := Nat.div_add_mod (loc - 12) sub; rw [mul_comm] at d2
    have d3 := Nat.div_add_mod ((loc - 12) % sub - 1) (n + 4); rw [mul_comm] at d3
    dsimp only; omega
  let inBranch (c' a' t' : ℕ) (u : Fin (threeSATTarget n cls).numVerts) : Prop :=
    ∃ p : Fin (n + 4), u.1 = 1 + c' * blk + 12 + a' * sub + 1 + t' * (n + 4) + p.1
  obtain ⟨c', a', t', pw0, hpw0⟩ := hcoord_of_ge12 (h (treeJunc cls c0)) (by omega)
  have hw0_in : inBranch c'.1 a'.1 t'.1 (h (treeJunc cls c0)) := ⟨pw0, hpw0⟩
  let r' := (cls[c'].varAt t').1 + 1
  have hbranch_step : ∀ u v : Fin (threeSATTarget n cls).numVerts,
      12 ≤ targetLevel n cls u → 12 ≤ targetLevel n cls v →
      (targetTreeAdj n cls u.1 v.1 ∨ targetTreeAdj n cls v.1 u.1) →
      inBranch c'.1 a'.1 t'.1 u → inBranch c'.1 a'.1 t'.1 v := by
    intro u v hlu hlv htv ⟨pu, hpu⟩
    have hpar_branch : ∀ (z : Fin (threeSATTarget n cls).numVerts) (hlz : 12 ≤ targetLevel n cls z),
        12 ≤ targetLevel n cls ⟨(targetParentDir n cls z.1).1, hpar_lt z hlz⟩ →
        (inBranch c'.1 a'.1 t'.1 z ↔
          inBranch c'.1 a'.1 t'.1 ⟨(targetParentDir n cls z.1).1, hpar_lt z hlz⟩) := by
      intro z hlz hlp
      obtain ⟨cz, az, sz, pz, hz_eq⟩ := hcoord_of_ge12 z hlz
      obtain ⟨hrem_lt, hloc_lt⟩ := hbound_loc az.1 sz.1 pz.1 az.2 sz.2 pz.2
      have dm1 := div_mod_block blk cz.1 _ hloc_lt
      have dm2 := div_mod_block sub az.1 _ hrem_lt
      have dm3 := div_mod_block (n + 4) sz.1 pz.1 pz.2
      have hzs1 : z.1 - 1 = cz.1 * blk + (12 + az.1 * sub + (1 + sz.1 * (n + 4) + pz.1)) := by
        omega
      have hs12 : 12 + az.1 * sub + (1 + sz.1 * (n + 4) + pz.1) - 12 =
          az.1 * sub + (1 + sz.1 * (n + 4) + pz.1) := by omega
      have hs1 : 1 + sz.1 * (n + 4) + pz.1 - 1 = sz.1 * (n + 4) + pz.1 := by omega
      have hnzb : (12 + az.1 * sub + (1 + sz.1 * (n + 4) + pz.1) == 0) = false :=
        beq_false_of_ne (by omega)
      have hnl12 : ¬ 12 + az.1 * sub + (1 + sz.1 * (n + 4) + pz.1) < 12 := by omega
      have hrzb : (1 + sz.1 * (n + 4) + pz.1 == 0) = false := beq_false_of_ne (by omega)
      have hpz_nz : pz.1 ≠ 0 := by
        intro hp0
        have hpd : (targetParentDir n cls z.1).1 = 1 + cz.1 * blk + 12 + az.1 * sub := by
          rw [targetParentDir_eq]
          simp only [hblk_d, hsub_d, hzs1, dm1.1, dm1.2, hnzb, Bool.false_eq_true, ↓reduceIte,
            hnl12, hs12, dm2.1, dm2.2, hrzb, hs1, dm3.2]
          simp [hp0]
        have hdm := div_mod_block blk cz.1 (12 + az.1 * sub) (by omega)
        have hdms := div_mod_block sub az.1 0 hsub_pos
        have hpnz : 1 + cz.1 * blk + 12 + az.1 * sub ≠ 0 := by omega
        have hpsub : 1 + cz.1 * blk + 12 + az.1 * sub - 1 = cz.1 * blk + (12 + az.1 * sub) := by
          omega
        have hpn12 : ¬ 12 + az.1 * sub < 12 := by omega
        have hps12 : 12 + az.1 * sub - 12 = az.1 * sub + 0 := by omega
        rw [targetLevel_eq] at hlp
        simp only [hblk_d, hsub_d, hpd, hpnz, ↓reduceIte, hpsub, hdm.1, hdm.2, cz.2, hpn12,
          ↓reduceDIte, hps12, hdms.2] at hlp
        omega
      have hpzb : (pz.1 == 0) = false := beq_false_of_ne hpz_nz
      have hpd : (targetParentDir n cls z.1).1 = z.1 - 1 := by
        rw [targetParentDir_eq]
        simp only [hblk_d, hsub_d, hzs1, dm1.2, hnzb, Bool.false_eq_true, ↓reduceIte, hnl12,
          hs12, dm2.2, hrzb, hs1, dm3.2, hpzb]
      have hin_iff : ∀ (q : ℕ) (hq : q < n + 4) (w : Fin (threeSATTarget n cls).numVerts),
          w.1 = 1 + cz.1 * blk + 12 + az.1 * sub + 1 + sz.1 * (n + 4) + q →
          (inBranch c'.1 a'.1 t'.1 w ↔ cz.1 = c'.1 ∧ az.1 = a'.1 ∧ sz.1 = t'.1) := by
        intro q hq w hw
        refine ⟨?_, fun ⟨e1, e2, e3⟩ ↦ ⟨⟨q, hq⟩, by rw [← e1, ← e2, ← e3]; exact hw⟩⟩
        rintro ⟨p', hp'⟩
        have heq : cz.1 * blk + (12 + az.1 * sub + (1 + sz.1 * (n + 4) + q)) =
            c'.1 * blk + (12 + a'.1 * sub + (1 + t'.1 * (n + 4) + p'.1)) := by omega
        obtain ⟨hr1, hl1⟩ := hbound_loc az.1 sz.1 q az.2 sz.2 hq
        obtain ⟨hr2, hl2⟩ := hbound_loc a'.1 t'.1 p'.1 a'.2 t'.2 p'.2
        have d1 := div_mod_block blk cz.1 _ hl1
        have d2 := div_mod_block blk c'.1 _ hl2
        have hceq : cz.1 = c'.1 := by rw [← d1.1, heq, d2.1]
        have hmeq : az.1 * sub + (1 + sz.1 * (n + 4) + q) =
            a'.1 * sub + (1 + t'.1 * (n + 4) + p'.1) := by
          have := d1.2.symm.trans ((congrArg (· % blk) heq).trans d2.2); omega
        have hs1' := div_mod_block sub az.1 _ hr1
        have hs2' := div_mod_block sub a'.1 _ hr2
        have haeq : az.1 = a'.1 := by rw [← hs1'.1, hmeq, hs2'.1]
        have hreq : sz.1 * (n + 4) + q = t'.1 * (n + 4) + p'.1 := by
          have := hs1'.2.symm.trans ((congrArg (· % sub) hmeq).trans hs2'.2); omega
        exact ⟨hceq, haeq, by
          rw [← (div_mod_block (n + 4) sz.1 q hq).1, hreq,
            (div_mod_block (n + 4) t'.1 p'.1 p'.2).1]⟩
      rw [hin_iff pz.1 pz.2 z hz_eq, hin_iff (pz.1 - 1) (by omega) _ (by dsimp; rw [hpd]; omega)]
    rcases htv with (⟨_, hux, _⟩ | ⟨_, hvy, _⟩) | (⟨_, hvy, _⟩ | ⟨_, hux, _⟩)
    · have he : (⟨(targetParentDir n cls v.1).1, hpar_lt v hlv⟩ :
          Fin (threeSATTarget n cls).numVerts) = u := Fin.ext hux.symm
      exact (hpar_branch v hlv (by rw [he]; exact hlu)).mpr (by rw [he]; exact ⟨pu, hpu⟩)
    · have he : (⟨(targetParentDir n cls u.1).1, hpar_lt u hlu⟩ :
          Fin (threeSATTarget n cls).numVerts) = v := Fin.ext hvy.symm
      rw [← he]; exact (hpar_branch u hlu (by rw [he]; exact hlv)).mp ⟨pu, hpu⟩
    · have he : (⟨(targetParentDir n cls u.1).1, hpar_lt u hlu⟩ :
          Fin (threeSATTarget n cls).numVerts) = v := Fin.ext hvy.symm
      rw [← he]; exact (hpar_branch u hlu (by rw [he]; exact hlv)).mp ⟨pu, hpu⟩
    · have he : (⟨(targetParentDir n cls v.1).1, hpar_lt v hlv⟩ :
          Fin (threeSATTarget n cls).numVerts) = u := Fin.ext hux.symm
      exact (hpar_branch v hlv (by rw [he]; exact hlu)).mpr (by rw [he]; exact ⟨pu, hpu⟩)
  have hbranch_adj : ∀ (p q : Fin (n + 4)) (u v : Fin (threeSATTarget n cls).numVerts),
      u.1 = 1 + c'.1 * blk + 12 + a'.1 * sub + 1 + t'.1 * (n + 4) + p.1 →
      v.1 = 1 + c'.1 * blk + 12 + a'.1 * sub + 1 + t'.1 * (n + 4) + q.1 →
      targetTreeAdj n cls u.1 v.1 →
      (singleReversedPath (n + 3) r').Adj p q := by
    intro p q u v hu hv htv
    rw [← srpAdjNat_iff]; simp only [srpAdjNat_eq, decide_eq_true_eq]
    have hpd_at : ∀ (x : Fin (n + 4)) (hx : x.1 ≠ 0) (z : ℕ),
        z = 1 + c'.1 * blk + 12 + a'.1 * sub + 1 + t'.1 * (n + 4) + x.1 →
        targetParentDir n cls z = (z - 1, decide (x.1 ≠ r' + 1)) := by
      intro x hx z hz
      obtain ⟨hr_lt, hl_lt⟩ := hbound_loc a'.1 t'.1 x.1 a'.2 t'.2 x.2
      let loc := 12 + a'.1 * sub + (1 + t'.1 * (n + 4) + x.1)
      let rem := 1 + t'.1 * (n + 4) + x.1
      have dm1 := div_mod_block blk c'.1 loc hl_lt
      have dm2 := div_mod_block sub a'.1 rem hr_lt
      have dm3 := div_mod_block (n + 4) t'.1 x.1 x.2
      have hsub1 : z - 1 = c'.1 * blk + loc := by dsimp [loc]; omega
      have hsub2 : loc - 12 = a'.1 * sub + rem := by dsimp [loc, rem]; omega
      have hsub3 : rem - 1 = t'.1 * (n + 4) + x.1 := by dsimp [rem]; omega
      have hnz : (loc == 0) = false := beq_false_of_ne (by dsimp [loc]; omega)
      have hn12 : ¬ loc < 12 := by dsimp [loc]; omega
      have hrz : (rem == 0) = false := beq_false_of_ne (by dsimp [rem]; omega)
      have hxz : (x.1 == 0) = false := beq_false_of_ne hx
      have hcs : c'.1 < cls.length ∧ t'.1 < 3 := ⟨c'.2, t'.2⟩
      rw [targetParentDir_eq]
      simp [hblk_d, hsub_d, hsub1, dm1.1, dm1.2, hnz, hn12, hsub2, dm2.2, hrz, hsub3, dm3.1,
        dm3.2, hxz, hcs, r', add_assoc]
    have hpd_zero : ∀ z : ℕ,
        z = 1 + c'.1 * blk + 12 + a'.1 * sub + 1 + t'.1 * (n + 4) + 0 →
        (targetParentDir n cls z).1 = 1 + c'.1 * blk + 12 + a'.1 * sub := by
      intro z hz
      obtain ⟨hr_lt, hl_lt⟩ := hbound_loc a'.1 t'.1 0 a'.2 t'.2 (by omega)
      let loc := 12 + a'.1 * sub + (1 + t'.1 * (n + 4) + 0)
      let rem := 1 + t'.1 * (n + 4) + 0
      have dm1 := div_mod_block blk c'.1 loc hl_lt
      have dm2 := div_mod_block sub a'.1 rem hr_lt
      have hsub1 : z - 1 = c'.1 * blk + loc := by dsimp [loc]; omega
      have hsub2 : loc - 12 = a'.1 * sub + rem := by dsimp [loc, rem]; omega
      have hsub3 : rem - 1 = t'.1 * (n + 4) := by dsimp [rem]; omega
      have hnz : (loc == 0) = false := beq_false_of_ne (by dsimp [loc]; omega)
      have hn12 : ¬ loc < 12 := by dsimp [loc]; omega
      have hrz : (rem == 0) = false := beq_false_of_ne (by dsimp [rem]; omega)
      rw [targetParentDir_eq]
      simp [hblk_d, hsub_d, hsub1, dm1.1, dm1.2, hnz, hn12, hsub2, dm2.1, dm2.2, hrz, hsub3]
    rcases htv with ⟨_, hux, hd⟩ | ⟨_, hvy, hd⟩
    · by_cases hq0 : q.1 = 0
      · have := hpd_zero v.1 (by omega); omega
      · have hpd := hpd_at q hq0 v.1 hv
        rw [hpd] at hux hd; simp only [decide_eq_true_eq] at hd
        exact Or.inl ⟨by omega, by omega⟩
    · by_cases hp0 : p.1 = 0
      · have := hpd_zero u.1 (by omega); omega
      · have hpd := hpd_at p hp0 u.1 hu
        rw [hpd] at hvy hd; simp only [decide_eq_false_iff_not, not_not] at hd
        exact Or.inr ⟨by omega, by omega⟩
  have hvar_eq : ∀ s : Fin 3, (cls[c0].varAt s).1 + 2 = r' := by
    intro s
    let rs := (cls[c0].varAt s).1 + 2
    have hrs_lo : 2 ≤ rs := by dsimp [rs]; omega
    have hrs_hi : rs + 2 ≤ n + 3 := by have := (cls[c0].varAt s).2; dsimp [rs]; omega
    have hall_in : ∀ k : Fin (n + 4),
        inBranch c'.1 a'.1 t'.1 (h (treeVarEmb cls c0 s k.castSucc)) := by
      suffices hind : ∀ m : ℕ, (hm : m ≤ n + 3) →
          inBranch c'.1 a'.1 t'.1
            (h (treeVarEmb cls c0 s (⟨m, by omega⟩ : Fin (n + 4)).castSucc)) from
        fun k ↦ hind k.1 (by omega)
      intro m; induction m with
      | zero => exact fun _ ↦ hw0_in
      | succ m ih =>
        intro hm
        have hlm : 12 ≤ targetLevel n cls
            (h (treeVarEmb cls c0 s (⟨m, by omega⟩ : Fin (n + 4)).castSucc)) := by
          rw [hvar_lvl s ⟨m, by omega⟩, hj12]; simp only [srl_eq_ite]; split_ifs <;> omega
        have hlm1 : 12 ≤ targetLevel n cls
            (h (treeVarEmb cls c0 s (⟨m + 1, by omega⟩ : Fin (n + 4)).castSucc)) := by
          rw [hvar_lvl s ⟨m + 1, by omega⟩, hj12]; simp only [srl_eq_ite]; split_ifs <;> omega
        have hlink : targetTreeAdj n cls
            (h (treeVarEmb cls c0 s (⟨m, by omega⟩ : Fin (n + 4)).castSucc)).1
            (h (treeVarEmb cls c0 s (⟨m + 1, by omega⟩ : Fin (n + 4)).castSucc)).1 ∨
          targetTreeAdj n cls
            (h (treeVarEmb cls c0 s (⟨m + 1, by omega⟩ : Fin (n + 4)).castSucc)).1
            (h (treeVarEmb cls c0 s (⟨m, by omega⟩ : Fin (n + 4)).castSucc)).1 := by
          by_cases hmr : m = rs
          · exact Or.inr (hvar_prefix s ⟨m + 1, by omega⟩ ⟨m, by omega⟩
              ((srpAdjNat_iff _ _).mp
                (by simp only [srpAdjNat_eq, decide_eq_true_eq]
                    exact Or.inr ⟨congrArg (· + 1) hmr, hmr⟩)))
          · exact Or.inl (hvar_prefix s ⟨m, by omega⟩ ⟨m + 1, by omega⟩
              ((srpAdjNat_iff _ _).mp
                (by simp only [srpAdjNat_eq, decide_eq_true_eq]; exact Or.inl ⟨trivial, hmr⟩)))
        exact hbranch_step _ _ hlm hlm1 hlink (ih (by omega))
    choose g hg using hall_in
    let gh : PaperLib.Digraph.Hom (singleReversedPath (n + 3) rs)
        (singleReversedPath (n + 3) r') :=
      ⟨g, fun {a b} hab ↦ hbranch_adj (g a) (g b) _ _ (hg a) (hg b) (hvar_prefix s a b hab)⟩
    let km2 : Fin (n + 4) := ⟨rs - 2, by omega⟩
    let km1 : Fin (n + 4) := ⟨rs - 1, by omega⟩
    let kr : Fin (n + 4) := ⟨rs, by omega⟩
    let kp1 : Fin (n + 4) := ⟨rs + 1, by omega⟩
    have hne_in : g km1 ≠ g kp1 := by
      intro heq
      have hu_eq : h (treeVarEmb cls c0 s km1.castSucc) = h (treeVarEmb cls c0 s kp1.castSucc) :=
        Fin.ext (by rw [hg km1, hg kp1, heq])
      have hadj_m2 : (threeSATTree n cls).struct.interp 0
          ![treeVarEmb cls c0 s km2.castSucc, treeVarEmb cls c0 s km1.castSucc] = .one :=
        treeVarEmb_hom cls c0 s ((srpAdjNat_iff _ _).mp
          (by simp only [srpAdjNat_eq, decide_eq_true_eq, Fin.val_castSucc, km2, km1]; left; omega))
      have hH_one := h1 _ _ hadj_m2
      rw [hu_eq] at hH_one
      have hT_one := (threeSAT_hom_adj_iff h _ _).mpr hH_one
      have hpar_lt_T : ∀ u : ℕ, 0 < u → (treeParentDir n cls u).1 < u := by
        intro u hu; rw [treeParentDir_eq]
        have := Nat.div_add_mod (u - 1) (treeBlockSize n); rw [mul_comm] at this
        by_cases g1 : ((u - 1) % treeBlockSize n == 0) = true
        · rw [ite_eq_left g1]; exact hu
        rw [ite_eq_right g1]
        by_cases g2 : (u - 1) % treeBlockSize n < 12
        · rw [ite_eq_left g2]; omega
        rw [ite_eq_right g2]
        by_cases g3 : ((u - 1) % treeBlockSize n == 12) = true
        · rw [ite_eq_left g3]; omega
        rw [ite_eq_right g3]; simp only [beq_iff_eq] at g3
        by_cases g4 : (((u - 1) % treeBlockSize n - 13) % (n + 4) == 0) = true
        · rw [ite_eq_left g4]; omega
        · rw [ite_eq_right g4]; omega
      have hkp1_val : (treeVarEmb cls c0 s kp1.castSucc).1 =
          1 + c0.1 * treeBlockSize n + 13 + s.1 * (n + 4) + rs := by
        simp [treeVarEmb_val, kp1]
      have hkp1_par : (treeParentDir n cls (treeVarEmb cls c0 s kp1.castSucc).1).1 =
          (treeVarEmb cls c0 s kp1.castSucc).1 - 1 := by
        rw [hkp1_val]
        let loc := 13 + s.1 * (n + 4) + rs
        have hs2 : s.1 * (n + 4) ≤ 2 * (n + 4) := Nat.mul_le_mul_right _ (by omega)
        have dm1 := div_mod_block (treeBlockSize n) c0.1 loc
          (by rw [treeBlockSize_eq]; dsimp only [loc]; omega)
        have dm2 := div_mod_block (n + 4) s.1 rs (by omega)
        have hsub : 1 + c0.1 * treeBlockSize n + 13 + s.1 * (n + 4) + rs - 1 =
            c0.1 * treeBlockSize n + loc := by dsimp [loc]; omega
        have hnz : (loc == 0) = false := beq_false_of_ne (by dsimp [loc]; omega)
        have hn12 : ¬ loc < 12 := by dsimp [loc]; omega
        have hne12 : (loc == 12) = false := beq_false_of_ne (by dsimp [loc]; omega)
        have hr13 : loc - 13 = s.1 * (n + 4) + rs := by dsimp [loc]; omega
        have hrsz : (rs == 0) = false := beq_false_of_ne (by omega)
        rw [treeParentDir_eq]
        simp [hsub, dm1.2, hnz, hn12, hne12, hr13, dm2.2, hrsz]
      have hkm2_lt : (treeVarEmb cls c0 s km2.castSucc).1 + 2 ≤
          (treeVarEmb cls c0 s kp1.castSucc).1 := by
        have hkm2_v : km2.castSucc.1 = rs - 2 := rfl
        rw [hkp1_val, treeVarEmb_val]; split_ifs <;> omega
      rw [threeSATTree_interp] at hT_one
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hT_one
      by_cases hcond :
          0 < (treeVarEmb cls c0 s kp1.castSucc).1 ∧
            (treeVarEmb cls c0 s km2.castSucc).1 =
              (treeParentDir n cls (treeVarEmb cls c0 s kp1.castSucc).1).1 ∧
            (treeParentDir n cls (treeVarEmb cls c0 s kp1.castSucc).1).2 = true ∨
          0 < (treeVarEmb cls c0 s km2.castSucc).1 ∧
            (treeVarEmb cls c0 s kp1.castSucc).1 =
              (treeParentDir n cls (treeVarEmb cls c0 s km2.castSucc).1).1 ∧
            (treeParentDir n cls (treeVarEmb cls c0 s km2.castSucc).1).2 = false
      · rcases hcond with ⟨_, hx, _⟩ | ⟨hx, _, _⟩
        · rw [hkp1_par] at hx; omega
        · have := hpar_lt_T _ hx; omega
      · simp only [hcond, ↓reduceIte] at hT_one; cases hT_one
    have ha1 := (srpAdjNat_iff (g km1) (g kr)).mpr
      (gh.map_rel ((srpAdjNat_iff km1 kr).mp
        (by simp only [srpAdjNat_eq, decide_eq_true_eq, km1, kr]; left; omega)))
    have ha2 := (srpAdjNat_iff (g kp1) (g kr)).mpr
      (gh.map_rel ((srpAdjNat_iff kp1 kr).mp (by simp [srpAdjNat_eq, kp1, kr])))
    simp only [srpAdjNat_eq, decide_eq_true_eq] at ha1 ha2
    have hgkr : (g kr).1 = r' := by
      rcases ha1 with ⟨_, _⟩ | ⟨_, h1'⟩ <;> rcases ha2 with ⟨_, _⟩ | ⟨_, h2'⟩
      · exact (hne_in (Fin.ext (by omega))).elim
      · exact h2'
      · exact h1'
      · exact h1'
    have hglast : (g (Fin.last (n + 3))).1 = n + 3 := by
      have hl := hvar_lvl s (Fin.last (n + 3))
      have hls : singleReversedLevel (n + 3) rs (Fin.last (n + 3)) = (n : ℤ) + 1 := by
        simp only [srl_eq_ite, Fin.val_last]; split_ifs <;> omega
      rw [hj12, hls] at hl
      let p := g (Fin.last (n + 3))
      let u := h (treeVarEmb cls c0 s (Fin.last (n + 3)).castSucc)
      have hu : u.1 = 1 + c'.1 * blk + 12 + a'.1 * sub + 1 + t'.1 * (n + 4) + p.1 :=
        hg (Fin.last (n + 3))
      obtain ⟨hr_lt, hl_lt⟩ := hbound_loc a'.1 t'.1 p.1 a'.2 t'.2 p.2
      let loc := 12 + a'.1 * sub + (1 + t'.1 * (n + 4) + p.1)
      let rem := 1 + t'.1 * (n + 4) + p.1
      have dm1 := div_mod_block blk c'.1 loc hl_lt
      have dm2 := div_mod_block sub a'.1 rem hr_lt
      have dm3 := div_mod_block (n + 4) t'.1 p.1 p.2
      have hunz : u.1 ≠ 0 := by omega
      have hsub1 : u.1 - 1 = c'.1 * blk + loc := by dsimp [loc]; omega
      have hn12 : ¬ loc < 12 := by dsimp [loc]; omega
      have hsub2 : loc - 12 = a'.1 * sub + rem := by dsimp [loc, rem]; omega
      have hrz : rem ≠ 0 := by dsimp [rem]; omega
      have hsub3 : rem - 1 = t'.1 * (n + 4) + p.1 := by dsimp [rem]; omega
      change targetLevel n cls u = 12 + ((n : ℤ) + 1) at hl
      rw [targetLevel_eq] at hl
      simp only [hblk_d, hsub_d, hunz, ↓reduceIte, hsub1, dm1.1, dm1.2, c'.2, hn12, ↓reduceDIte,
        hsub2, dm2.2, hrz, hsub3, dm3.1, dm3.2, t'.2] at hl
      have hvar' := (cls[c'].varAt t').2
      simp only [srl_eq_ite] at hl; split_ifs at hl <;> omega
    have hpot := singleReversedLevel_sub_eq_of_hom gh kr (Fin.last (n + 3))
    have hvar' := (cls[c'].varAt t').2
    simp only [srl_eq_ite, Fin.val_last, kr, gh, RelHom.coeFn_mk, hgkr, hglast] at hpot
    split_ifs at hpot <;> omega
  exact cls[c0].varAt_ne_zero_one (Fin.ext (by have := hvar_eq 0; have := hvar_eq 1; omega))

/-- **Lemma 7.4 (`lem:root2root`, `mpartition_arxiv.tex:1235`)**: every homomorphism
`h : threeSATTree n cls → threeSATTarget n cls` maps the root `r_T = 0` to the root `r_H = 0`. -/
theorem lem_root2root (n : ℕ) (cls : List (Clause3 n))
    (h : (lift01ToStar (threeSATTree n cls)).struct.Hom (threeSATTarget n cls).struct) :
    h ⟨0, by change 0 < 1 + _; omega⟩ = ⟨0, by change 0 < 1 + _; omega⟩ := by
  let rT : Fin (threeSATTree n cls).numVerts := ⟨0, by change 0 < 1 + _; omega⟩
  by_cases hm0 : cls.length = 0
  · have hH1 : (threeSATTarget n cls).numVerts = 1 := by
      rw [threeSATTarget_numVerts, hm0]; simp
    exact Fin.ext (Nat.lt_one_iff.mp (hH1 ▸ (h rT).2))
  let c0 : Fin cls.length := ⟨0, Nat.pos_of_ne_zero hm0⟩
  have h1 : ∀ (x y : Fin (threeSATTree n cls).numVerts),
      (threeSATTree n cls).struct.interp 0 ![x, y] = .one →
      (threeSATTarget n cls).struct.interp 0 ![h x, h y] = .one :=
    fun x y hxy ↦ (threeSAT_hom_adj_iff h x y).mp hxy
  let Htree : _root_.Digraph (Fin (threeSATTarget n cls).numVerts) :=
    ⟨fun u v ↦ targetTreeAdj n cls u.1 v.1⟩
  have hneg_tree : ∀ j k : Fin 13, (negPath cls[c0].negCode).Adj j k →
      targetTreeAdj n cls (h (treeNegEmb cls c0 j)).1 (h (treeNegEmb cls c0 k)).1 :=
    (srp_maps_to_treeAdj (by omega) (by have := cls[c0].negCode.2; omega)
      (fun k ↦ h (treeNegEmb cls c0 k))
      (fun j k hadj ↦ h1 _ _ (treeNegEmb_hom cls c0 hadj))).2
      ⟨h (treeJunc cls c0), h1 _ _ (treeJunc_arc cls c0)⟩
  let negHom : PaperLib.Digraph.Hom (singleReversedPath 12 (cls[c0].negCode.1 + 2)) Htree :=
    ⟨fun k ↦ h (treeNegEmb cls c0 k), fun {j k} hadj ↦ hneg_tree j k hadj⟩
  have hneg_diff := potential_sub_eq_singleReversedLevel_sub negHom (targetLevel n cls)
    (fun {u v} ht ↦ by linarith [targetLevel_treeAdj u v ht]) 0 (Fin.last 12)
  have hneg10 : singleReversedLevel 12 (cls[c0].negCode.1 + 2) (Fin.last 12) -
      singleReversedLevel 12 (cls[c0].negCode.1 + 2) 0 = 10 := by
    have := cls[c0].negCode.2
    simp only [srl_eq_ite, Fin.val_last, Fin.val_zero]; split_ifs <;> omega
  rw [hneg10] at hneg_diff
  have hjunc_tree : targetTreeAdj n cls (h (treeNegEmb cls c0 12)).1 (h (treeJunc cls c0)).1 := by
    rcases (target_edge_iff _ _).mp (h1 _ _ (treeJunc_arc cls c0)) with ht | hcr
    · exact ht
    · obtain ⟨v, _, hfj⟩ := targetCrossAdj_ends hcr
      have hout : (varPath n (cls[c0].varAt 0)).Adj 0 1 :=
        (srpAdjNat_iff _ _).mp (by simp [srpAdjNat_eq])
      exact (targetFalseLeaf_out_zero _ _ hfj
        (h1 _ _ (treeVarEmb_hom cls c0 0 hout))).elim
  have hjunc_lvl : targetLevel n cls (h (treeJunc cls c0)) = targetLevel n cls (h rT) + 11 := by
    have hjt := targetLevel_treeAdj _ _ hjunc_tree
    change targetLevel n cls (h (treeNegEmb cls c0 12)) - targetLevel n cls (h rT) = 10
      at hneg_diff
    omega
  have hvar_prefix : ∀ (s : Fin 3) (j k : Fin (n + 4)),
      (singleReversedPath (n + 3) ((cls[c0].varAt s).1 + 2)).Adj j k →
      targetTreeAdj n cls (h (treeVarEmb cls c0 s j.castSucc)).1
        (h (treeVarEmb cls c0 s k.castSucc)).1 := by
    intro s j k hadj
    have hadj' : (varPath n (cls[c0].varAt s)).Adj j.castSucc k.castSucc := by
      rw [varPath_eq, ← srpAdjNat_iff]
      simpa using (srpAdjNat_iff j k).mpr hadj
    exact (srp_maps_to_treeAdj (by omega) (by have := (cls[c0].varAt s).2; omega)
      (fun p ↦ h (treeVarEmb cls c0 s p))
      (fun a b hab ↦ h1 _ _ (treeVarEmb_hom cls c0 s hab))).1
      j.castSucc k.castSucc hadj' (by have := k.2; simp; omega)
  have hvar_lvl : ∀ (s : Fin 3) (k : Fin (n + 4)),
      targetLevel n cls (h (treeVarEmb cls c0 s k.castSucc)) =
        targetLevel n cls (h (treeJunc cls c0)) +
          singleReversedLevel (n + 3) ((cls[c0].varAt s).1 + 2) k := by
    intro s k
    let vh : PaperLib.Digraph.Hom (singleReversedPath (n + 3) ((cls[c0].varAt s).1 + 2)) Htree :=
      ⟨fun p ↦ h (treeVarEmb cls c0 s p.castSucc), fun {a b} hab ↦ hvar_prefix s a b hab⟩
    have hd := potential_sub_eq_singleReversedLevel_sub vh (targetLevel n cls)
      (fun {u v} ht ↦ by linarith [targetLevel_treeAdj u v ht]) 0 k
    have hz : singleReversedLevel (n + 3) ((cls[c0].varAt s).1 + 2) 0 = 0 := by
      simp [srl_eq_ite]
    change targetLevel n cls (h (treeVarEmb cls c0 s k.castSucc)) -
        targetLevel n cls (h (treeJunc cls c0)) =
      singleReversedLevel (n + 3) ((cls[c0].varAt s).1 + 2) k -
        singleReversedLevel (n + 3) ((cls[c0].varAt s).1 + 2) 0 at hd
    rw [hz] at hd; omega
  have hroot_lo := (targetLevel_bounds (h rT)).1
  have hroot_le1 : targetLevel n cls (h rT) ≤ 1 := by
    have hhi := (targetLevel_bounds (h (treeVarEmb cls c0 0 (Fin.last (n + 3)).castSucc))).2.1
    have heq := hvar_lvl 0 (Fin.last (n + 3))
    have hlast : singleReversedLevel (n + 3) ((cls[c0].varAt 0).1 + 2) (Fin.last (n + 3)) =
        (n : ℤ) + 1 := by
      have := (cls[c0].varAt 0).2
      simp only [srl_eq_ite, Fin.val_last]; split_ifs <;> omega
    omega
  by_cases hr0 : targetLevel n cls (h rT) = 0
  · exact Fin.ext ((targetLevel_bounds _).2.2.mp hr0)
  exact (lem_root2root_no_level_twelve c0 h h1 (by omega) hvar_prefix hvar_lvl).elim

end Papers.arxiv_2107_13809
