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

public import Papers.arxiv_2111_06267.PlanarSepFlow

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 7 (Separators): Soundness and Completeness of `minVertexSep`

This module proves `minVertexSep_spec`, completing the correctness proof for the
vertex-capacitated augmenting-path separator algorithm defined in `PlanarSepFlow`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph

section MinVertexSepCorrectness

/-- Soundness and completeness of `minVertexSep` on `Fin n`. -/
theorem minVertexSep_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : List (List Bool)) (hadj : ∀ i j : Fin n, adjAt adj i.val j.val = decide (G.Adj i j))
    (wMask sMask s1 s2 : List Bool) (b : ℕ)
    (hs1_w : ∀ i < n, s1.getD i false = true → wMask.getD i false = true)
    (hs1_s2 : ∀ i < n, !(s1.getD i false && s2.getD i false)) :
    let res := minVertexSep n adj wMask sMask s1 s2 b
    (res.1 = true →
      res.2.length = n ∧
      (∀ i < n, res.2.getD i false = true →
        wMask.getD i false = true ∧ sMask.getD i false = false ∧
        s1.getD i false = false ∧ s2.getD i false = false) ∧
      ((Finset.range n).filter fun i ↦ res.2.getD i false).card ≤ b ∧
      (∀ (u v : Fin n) (hu : wMask.getD u.val false = true ∧ res.2.getD u.val false = false)
         (hv : wMask.getD v.val false = true ∧ res.2.getD v.val false = false),
        s1.getD u.val false = true → s2.getD v.val false = true →
        ¬ (G.induce {i : Fin n | wMask.getD i.val false = true ∧
          res.2.getD i.val false = false}).Reachable ⟨u, hu⟩ ⟨v, hv⟩)) ∧
    (∀ Y : Finset (Fin n), Y.card ≤ b →
      (∀ y ∈ Y, wMask.getD y.val false = true ∧ sMask.getD y.val false = false ∧
        s1.getD y.val false = false ∧ s2.getD y.val false = false) →
      (∀ (u v : Fin n) (hu : wMask.getD u.val false = true ∧ u ∉ Y)
         (hv : wMask.getD v.val false = true ∧ v ∉ Y),
        s1.getD u.val false = true → s2.getD v.val false = true →
        ¬ (G.induce {i : Fin n | wMask.getD i.val false = true ∧ i ∉ Y}).Reachable
          ⟨u, hu⟩ ⟨v, hv⟩) →
      res.1 = true) := by
  classical
  have hno_edge_of_sep : ∀ Y : Finset (Fin n),
      (∀ y ∈ Y, s1.getD y.val false = false ∧ s2.getD y.val false = false) →
      (∀ (u v : Fin n) (hu : wMask.getD u.val false = true ∧ u ∉ Y)
         (hv : wMask.getD v.val false = true ∧ v ∉ Y),
        s1.getD u.val false = true → s2.getD v.val false = true →
        ¬ (G.induce {i : Fin n | wMask.getD i.val false = true ∧ i ∉ Y}).Reachable
          ⟨u, hu⟩ ⟨v, hv⟩) →
      hasEdgeBetween n adj wMask s1 s2 = false := by
    intro Y hY_disj hY_sep
    rw [Bool.eq_false_iff]; intro hed
    simp only [hasEdgeBetween_def, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hed
    obtain ⟨u, hu_lt, ⟨hu_w, hu_s1⟩, v, hv_lt, ⟨hv_w, hv_s2⟩, huv⟩ := hed
    let u' : Fin n := ⟨u, hu_lt⟩; let v' : Fin n := ⟨v, hv_lt⟩
    have huY : u' ∉ Y := fun h ↦ by have := (hY_disj u' h).1; rw [hu_s1] at this; contradiction
    have hvY : v' ∉ Y := fun h ↦ by have := (hY_disj v' h).2; rw [hv_s2] at this; contradiction
    have hadj_uv : G.Adj u' v' := by
      have h := hadj u' v'
      change adjAt adj u v = decide (G.Adj u' v') at h
      rw [huv] at h
      exact of_decide_eq_true h.symm
    exact hY_sep u' v' ⟨hu_w, huY⟩ ⟨hv_w, hvY⟩ hu_s1 hv_s2
      (SimpleGraph.Adj.reachable (hadj_uv :
        (G.induce {i : Fin n | wMask.getD i.val false = true ∧ i ∉ Y}).Adj
          ⟨u', hu_w, huY⟩ ⟨v', hv_w, hvY⟩))
  by_cases he : hasEdgeBetween n adj wMask s1 s2 = true
  · refine ⟨fun h ↦ by simp [minVertexSep_def, he] at h, fun Y _ hY_disj hY_sep ↦ ?_⟩
    have hf := hno_edge_of_sep Y (fun y hy ↦ ⟨(hY_disj y hy).2.2.1, (hY_disj y hy).2.2.2⟩) hY_sep
    rw [hf] at he; contradiction
  · have hef : hasEdgeBetween n adj wMask s1 s2 = false := Bool.eq_false_of_not_eq_true he
    let flow0 := List.replicate (2 * n) (List.replicate (2 * n) 0)
    let step := sepAugStep n adj wMask sMask s1 s2
    let Inv : ℕ → (Bool × List Bool) × List (List ℕ) → Prop := fun m st ↦
      (st.1.1 = false ∧ ValidFlow n adj wMask sMask s1 s2 st.2 m) ∨
      (st.1.1 = true ∧ ∃ val ≤ b, ∃ fl, ValidFlow n adj wMask sMask s1 s2 fl val ∧
        st.1.2.length = n ∧
        (∀ i < n, st.1.2.getD i false = true →
          wMask.getD i false = true ∧ sMask.getD i false = false ∧
          s1.getD i false = false ∧ s2.getD i false = false) ∧
        ((Finset.range n).filter fun i ↦ st.1.2.getD i false).card ≤ b ∧
        (∀ (u v : Fin n) (hu : wMask.getD u.val false = true ∧ st.1.2.getD u.val false = false)
           (hv : wMask.getD v.val false = true ∧ st.1.2.getD v.val false = false),
          s1.getD u.val false = true → s2.getD v.val false = true →
          ¬ (G.induce {i : Fin n | wMask.getD i.val false = true ∧
            st.1.2.getD i.val false = false}).Reachable ⟨u, hu⟩ ⟨v, hv⟩))
    have hbase : Inv 0 ((false, List.replicate n false), flow0) := by
      left
      refine ⟨rfl, ?_⟩
      have hflow0 : ∀ a b, matAt flow0 a b = 0 := fun a b ↦ by
        simp only [flow0, matAt_def, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        by_cases ha : a < 2 * n <;> by_cases hb : b < 2 * n <;> simp [ha, hb]
      rw [ValidFlow_def]
      dsimp only
      refine ⟨List.length_replicate, fun r hr ↦ by
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp hr; exact List.length_replicate,
        fun x y h ↦ by rw [hflow0 x y] at h; omega,
        fun i _ _ ↦ by simp [hflow0],
        fun x y ↦ by simp [hflow0],
        fun x hx ↦ by simp [hflow0],
        by simp [hflow0]⟩
    have hpres : ∀ (m : ℕ) (st : (Bool × List Bool) × List (List ℕ)) (r : ℕ),
        m ≤ b → Inv m st → Inv (m + 1) (step st r) := by
      intro m st r hm hinv
      dsimp only [step]
      rw [sepAugStep_def]
      dsimp only
      rcases hinv with ⟨hf, hfl⟩ | ⟨ht, val, hvb, fl, hfl, hdata⟩
      · rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hfl' := hfl
        have hbfs := resBFS_spec n adj wMask sMask s1 s2 st.2
        have hsink := foldl_findParent_spec n
          (fun t ↦ s2.getD t false &&
            decide ((resBFS n adj wMask sMask s1 s2 st.2).1.getD (2 * t) (2 * n) < 2 * n))
        by_cases hs : (List.range n).foldl (fun acc t ↦
            if acc < n then acc
            else if s2.getD t false &&
                ((resBFS n adj wMask sMask s1 s2 st.2).1.getD (2 * t) (2 * n) < 2 * n)
              then t else acc) n < n
        · simp only [hs, ↓reduceIte]
          left
          have hcond := (Bool.and_eq_true _ _).mp (hsink.2.1 hs)
          exact ⟨rfl, augmentAlongParent_spec n adj wMask sMask s1 s2 st.2 m hfl' hs
            hcond.1 (of_decide_eq_true hcond.2)⟩
        · simp only [hs, ↓reduceIte]
          right
          let bfs := resBFS n adj wMask sMask s1 s2 st.2
          have hno_sink : ∀ t < n, s2.getD t false = true → bfs.1.getD (2 * t) (2 * n) = 2 * n := by
            intro t ht hs2t
            have hft := hsink.2.2 (by have := hsink.1; omega) t ht
            simp only [hs2t, Bool.true_and, decide_eq_false_iff_not, not_lt] at hft
            change 2 * n ≤ bfs.1.getD (2 * t) (2 * n) at hft
            have hle := hbfs.2.2.1 (2 * t) (by omega)
            change bfs.1.getD (2 * t) (2 * n) ≤ 2 * n at hle
            omega
          let sepMask := (List.range n).map fun i ↦
            wMask.getD i false && !sMask.getD i false &&
              decide (bfs.1.getD (2 * i) (2 * n) < 2 * n) &&
              decide (bfs.1.getD (2 * i + 1) (2 * n) = 2 * n)
          have hsep_get : ∀ i < n, sepMask.getD i false =
              (wMask.getD i false && !sMask.getD i false &&
                decide (bfs.1.getD (2 * i) (2 * n) < 2 * n) &&
                decide (bfs.1.getD (2 * i + 1) (2 * n) = 2 * n)) := fun i hi ↦ by
            simp [sepMask, List.getD_eq_getElem?_getD, hi]
          have hsep_props : ∀ i < n, sepMask.getD i false = true →
              wMask.getD i false = true ∧ sMask.getD i false = false ∧
              s1.getD i false = false ∧ s2.getD i false = false := fun i hi hsi ↦ by
            rw [hsep_get i hi] at hsi
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsi
            have hs1f : s1.getD i false = false := by
              by_contra hn
              have hst : s1.getD i false = true := Bool.eq_true_of_not_eq_false hn
              have h0 := resBFS_dist_s1_zero n adj wMask sMask s1 s2 st.2 hi hst
              change bfs.1.getD (2 * i + 1) (2 * n) = 0 at h0
              omega
            have hs2f : s2.getD i false = false := by
              by_contra hn
              have hst : s2.getD i false = true := Bool.eq_true_of_not_eq_false hn
              have h0 := hno_sink i hi hst
              omega
            exact ⟨hsi.1.1.1, hsi.1.1.2, hs1f, hs2f⟩
          let C : Finset ℕ := (Finset.range (2 * n)).filter fun x ↦ bfs.1.getD x (2 * n) < 2 * n
          have hC_sub : C ⊆ Finset.range (2 * n) := Finset.filter_subset _ _
          have hC_s1 : ∀ i < n, s1.getD i false = true → 2 * i + 1 ∈ C := fun i hi hsi ↦
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              by change (resBFS n adj wMask sMask s1 s2 st.2).1.getD (2 * i + 1) (2 * n) < 2 * n
                 rw [resBFS_dist_s1_zero n adj wMask sMask s1 s2 st.2 hi hsi]; omega⟩
          have hC_s2 : ∀ i < n, s2.getD i false = true → 2 * i ∉ C := fun i hi hsi hmem ↦ by
            have := (Finset.mem_filter.mp hmem).2
            rw [hno_sink i hi hsi] at this; exact lt_irrefl _ this
          have hbal := cut_flow_balance n adj wMask sMask s1 s2 st.2 m hfl' C hC_sub hC_s1 hC_s2
          have hno_res : ∀ x ∈ C, ∀ y ∈ Finset.range (2 * n) \ C,
              resAdjBool adj wMask sMask s1 s2 st.2 x y = false := by
            intro x hx y hy
            rw [Finset.mem_filter, Finset.mem_range] at hx
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter] at hy
            by_contra hn
            have htr : resAdjBool adj wMask sMask s1 s2 st.2 x y = true :=
              Bool.eq_true_of_not_eq_false hn
            exact hy.2 ⟨Finset.mem_range.mpr hy.1, hbfs.2.2.2.2 x y hx.1 hy.1 hx.2 htr⟩
          have hbwd_zero : ∀ y ∈ Finset.range (2 * n) \ C, ∀ x ∈ C,
              (matAt st.2 y x : ℤ) = 0 := by
            intro y hy x hx
            have hrf := hno_res x hx y hy
            by_contra hnz
            have hpos : 0 < matAt st.2 y x := by omega
            simp [resAdjBool_def, hpos] at hrf
          have hfwd_sep : ∀ x ∈ C, ∀ y ∈ Finset.range (2 * n) \ C,
              (matAt st.2 x y : ℤ) ≤ if (∃ i < n, sepMask.getD i false = true ∧
                x = 2 * i ∧ y = 2 * i + 1) then 1 else 0 := by
            intro x hx y hy
            by_cases hpos : 0 < matAt st.2 x y
            · obtain ⟨hx2n, hy2n, hfwd⟩ := hfl.2.2.1 x y hpos
              have hrf := hno_res x hx y hy
              rw [Finset.mem_filter, Finset.mem_range] at hx
              rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter] at hy
              have hdy_eq : bfs.1.getD y (2 * n) = 2 * n := by
                have hle := hbfs.2.2.1 y hy.1
                change bfs.1.getD y (2 * n) ≤ 2 * n at hle
                have hny : ¬ bfs.1.getD y (2 * n) < 2 * n :=
                  fun hlt ↦ hy.2 ⟨Finset.mem_range.mpr hy.1, hlt⟩
                omega
              rcases hfwd with ⟨i, hi, rfl, rfl, hwi, hs1i, hs2i⟩ |
                  ⟨u, v, hu, hv, hne, rfl, rfl, hwu, hwv, hs2u, hs1v, hadjuv⟩
              · have hsm_f : sMask.getD i false = false := by
                  by_contra hsmt
                  have hsm_t : sMask.getD i false = true := Bool.eq_true_of_not_eq_false hsmt
                  have hmx := natMod2_and_natDiv2 (2 * i)
                  have hmy := natMod2_and_natDiv2 (2 * i + 1)
                  have hres_t : resAdjBool adj wMask sMask s1 s2 st.2 (2 * i) (2 * i + 1) =
                      true := by
                    rw [resAdjBool_def]
                    dsimp only
                    rw [show natMod2 (2 * i) = 0 by omega,
                      show natMod2 (2 * i + 1) = 1 by omega, show natDiv2 (2 * i) = i by omega,
                      show natDiv2 (2 * i + 1) = i by omega, hwi, hs1i, hs2i, hsm_t]
                    simp
                  rw [hres_t] at hrf; contradiction
                have hsep_t : sepMask.getD i false = true := by
                  rw [hsep_get i hi, hwi, hsm_f]
                  simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨hx.2, hdy_eq⟩
                have hex : ∃ j < n, sepMask.getD j false = true ∧ 2 * i = 2 * j ∧
                    2 * i + 1 = 2 * j + 1 := ⟨i, hi, hsep_t, rfl, rfl⟩
                simp only [hex, ↓reduceIte]
                exact_mod_cast hfl.2.2.2.1 i hi hsm_f
              · have hmx := natMod2_and_natDiv2 (2 * u + 1)
                have hmy := natMod2_and_natDiv2 (2 * v)
                have hres_t : resAdjBool adj wMask sMask s1 s2 st.2 (2 * u + 1) (2 * v) = true := by
                  rw [resAdjBool_def]
                  dsimp only
                  rw [show natMod2 (2 * u + 1) = 1 by omega,
                    show natMod2 (2 * v) = 0 by omega, show natDiv2 (2 * u + 1) = u by omega,
                    show natDiv2 (2 * v) = v by omega, hwu, hwv, hs2u, hs1v, hadjuv,
                    decide_eq_false hne]
                  simp
                rw [hres_t] at hrf; contradiction
            · have h0 : matAt st.2 x y = 0 := Nat.eq_zero_of_not_pos hpos
              rw [h0]; split_ifs <;> simp
          have hsum_bwd : (∑ y ∈ Finset.range (2 * n) \ C, ∑ x ∈ C, (matAt st.2 y x : ℤ)) = 0 :=
            Finset.sum_eq_zero fun y hy ↦ Finset.sum_eq_zero fun x hx ↦ hbwd_zero y hy x hx
          have hcard_ge : (m : ℤ) ≤
            ((Finset.range n).filter fun i ↦ sepMask.getD i false).card := by
            have hsum_fwd : (∑ x ∈ C, ∑ y ∈ Finset.range (2 * n) \ C, (matAt st.2 x y : ℤ)) ≤
                ((Finset.range n).filter fun i ↦ sepMask.getD i false).card := by
              calc (∑ x ∈ C, ∑ y ∈ Finset.range (2 * n) \ C, (matAt st.2 x y : ℤ))
                  ≤ ∑ x ∈ C, ∑ y ∈ Finset.range (2 * n) \ C,
                      (if (∃ i < n, sepMask.getD i false = true ∧ x = 2 * i ∧ y = 2 * i + 1)
                        then (1 : ℤ) else 0) :=
                    Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hfwd_sep x hx y hy
                _ ≤ ∑ x ∈ Finset.range (2 * n), ∑ y ∈ Finset.range (2 * n),
                      (if (∃ i < n, sepMask.getD i false = true ∧ x = 2 * i ∧ y = 2 * i + 1)
                        then (1 : ℤ) else 0) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg hC_sub (fun _ _ _ ↦
                      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) |>.trans
                      (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                        (Finset.sdiff_subset) (fun _ _ _ ↦ by split_ifs <;> norm_num))
                _ = ((Finset.range n).filter fun i ↦ sepMask.getD i false).card := by
                    have hr : ∀ x ∈ Finset.range (2 * n),
                        (∑ y ∈ Finset.range (2 * n),
                          if (∃ i < n, sepMask.getD i false = true ∧ x = 2 * i ∧ y = 2 * i + 1)
                            then (1 : ℤ) else 0) =
                        (if (natMod2 x = 0 ∧ natDiv2 x < n ∧
                            sepMask.getD (natDiv2 x) false = true) then 1 else 0) := fun x hx ↦ by
                      by_cases hc : natMod2 x = 0 ∧ natDiv2 x < n ∧
                          sepMask.getD (natDiv2 x) false = true
                      · have hm := natMod2_and_natDiv2 x
                        have hxeq : x = 2 * natDiv2 x := by omega
                        have heq_y : ∀ y ∈ Finset.range (2 * n),
                            (if (∃ i < n, sepMask.getD i false = true ∧ x = 2 * i ∧
                              y = 2 * i + 1) then (1 : ℤ) else 0) =
                            (if y = 2 * natDiv2 x + 1 then (1 : ℤ) else 0) := fun y _ ↦
                          if_congr ⟨fun ⟨i, _, _, hx2, hy2⟩ ↦ by omega,
                            fun hy2 ↦ ⟨natDiv2 x, hc.2.1, hc.2.2, hxeq, hy2⟩⟩ rfl rfl
                        rw [Finset.sum_congr rfl heq_y, Finset.sum_ite_eq']
                        have hmem_rng : 2 * natDiv2 x + 1 ∈ Finset.range (2 * n) :=
                          Finset.mem_range.mpr (by omega)
                        simp only [hmem_rng, hc, ↓reduceIte, and_self]
                      · simp only [hc, ↓reduceIte]
                        refine Finset.sum_eq_zero fun y _ ↦ ?_
                        split_ifs with h
                        · exfalso; obtain ⟨i, hi, hsi, rfl, rfl⟩ := h
                          have hm := natMod2_and_natDiv2 (2 * i)
                          exact hc ⟨by omega, by omega, by rwa [show natDiv2 (2 * i) = i by omega]⟩
                        · rfl
                    rw [Finset.sum_congr rfl hr]
                    have hbi : ∑ x ∈ Finset.range (2 * n),
                        (if (natMod2 x = 0 ∧ natDiv2 x < n ∧
                            sepMask.getD (natDiv2 x) false = true) then (1 : ℤ) else 0) =
                        ∑ i ∈ (Finset.range n).filter (fun i ↦ sepMask.getD i false),
                          (1 : ℤ) := by
                      rw [← Finset.sum_filter]
                      refine Finset.sum_bij (fun x _ ↦ natDiv2 x)
                        (fun x hx ↦ by
                          rw [Finset.mem_filter] at hx ⊢
                          exact ⟨Finset.mem_range.mpr hx.2.2.1, hx.2.2.2⟩)
                        (fun a ha b hb hab ↦ by
                          rw [Finset.mem_filter] at ha hb
                          have hma := natMod2_and_natDiv2 a; have hmb := natMod2_and_natDiv2 b
                          omega)
                        (fun i hi ↦ by
                          rw [Finset.mem_filter, Finset.mem_range] at hi
                          have hm := natMod2_and_natDiv2 (2 * i)
                          refine ⟨2 * i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                            by omega, by omega,
                            by simpa [(by omega : natDiv2 (2 * i) = i)] using hi.2⟩,
                            by omega⟩)
                        (fun _ _ ↦ rfl)
                    simpa using hbi
            omega
          have hcard_eq : (m : ℤ) =
            ((Finset.range n).filter fun i ↦ sepMask.getD i false).card := by
            have hle_tot : ((Finset.range n).filter fun i ↦ sepMask.getD i false).card ≤ m := by
              suffices hsub : ∀ i ∈ (Finset.range n).filter (fun i ↦ sepMask.getD i false),
                  2 * i ∈ C ∧ 2 * i + 1 ∈ Finset.range (2 * n) \ C by
                calc ((Finset.range n).filter fun i ↦ sepMask.getD i false).card
                    = (∑ i ∈ (Finset.range n).filter fun i ↦ sepMask.getD i false, (1 : ℕ)) := by
                      simp
                  _ ≤ (∑ i ∈ (Finset.range n).filter fun i ↦ sepMask.getD i false,
                        matAt st.2 (2 * i) (2 * i + 1)) := by
                      refine Finset.sum_le_sum fun i hi ↦ ?_
                      have hsi : sepMask.getD i false = true := (Finset.mem_filter.mp hi).2
                      have hil : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
                      have hsp := hsep_props i hil hsi
                      rw [hsep_get i hil] at hsi
                      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsi
                      by_contra h0
                      have hze : matAt st.2 (2 * i) (2 * i + 1) = 0 := by omega
                      have hmx := natMod2_and_natDiv2 (2 * i)
                      have hmy := natMod2_and_natDiv2 (2 * i + 1)
                      have hres_t : resAdjBool adj wMask sMask s1 s2 st.2 (2 * i) (2 * i + 1) =
                          true := by
                        rw [resAdjBool_def]
                        dsimp only
                        rw [show natMod2 (2 * i) = 0 by omega,
                          show natMod2 (2 * i + 1) = 1 by omega,
                          show natDiv2 (2 * i) = i by omega,
                          show natDiv2 (2 * i + 1) = i by omega,
                          hsp.1, hsp.2.2.1, hsp.2.2.2, hze]
                        simp
                      have hr2 := hbfs.2.2.2.2 (2 * i) (2 * i + 1)
                        (by omega) (by omega) hsi.1.2 hres_t
                      change bfs.1.getD (2 * i + 1) (2 * n) < 2 * n at hr2
                      omega
                  _ ≤ m := by
                      have hsum_z : (∑ i ∈ (Finset.range n).filter fun i ↦ sepMask.getD i false,
                          (matAt st.2 (2 * i) (2 * i + 1) : ℤ)) ≤
                          ∑ x ∈ C, ∑ y ∈ Finset.range (2 * n) \ C, (matAt st.2 x y : ℤ) := by
                        have hmap : ∑ i ∈ (Finset.range n).filter fun i ↦ sepMask.getD i false,
                            (matAt st.2 (2 * i) (2 * i + 1) : ℤ) =
                            ∑ p ∈ ((Finset.range n).filter fun i ↦ sepMask.getD i false).image
                              (fun i ↦ (2 * i, 2 * i + 1)), (matAt st.2 p.1 p.2 : ℤ) := by
                          rw [Finset.sum_image
                            (fun a _ b _ h ↦ by simp only [Prod.mk.injEq] at h; omega)]
                        rw [hmap, ← Finset.sum_product']
                        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
                          (fun _ _ _ ↦ by positivity)
                        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
                        exact Finset.mem_product.mpr (hsub i hi)
                      have hcast : ((∑ i ∈ (Finset.range n).filter fun i ↦ sepMask.getD i false,
                          matAt st.2 (2 * i) (2 * i + 1) : ℕ) : ℤ) =
                          ∑ i ∈ (Finset.range n).filter fun i ↦ sepMask.getD i false,
                            (matAt st.2 (2 * i) (2 * i + 1) : ℤ) := by
                        push_cast; rfl
                      rw [← hcast] at hsum_z
                      omega
              intro i hi
              rw [Finset.mem_filter, Finset.mem_range] at hi
              have hsi := hi.2
              rw [hsep_get i hi.1] at hsi
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hsi
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsi.1.2⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), fun hm ↦ by
                  have := (Finset.mem_filter.mp hm).2; omega⟩⟩
            omega
          have hcard_le_b : ((Finset.range n).filter fun i ↦ sepMask.getD i false).card ≤ b := by
            have : ((Finset.range n).filter fun i ↦ sepMask.getD i false).card = m :=
              Int.ofNat.inj hcard_eq.symm
            omega
          have hsep_reach : ∀ (u v : Fin n)
              (hu : wMask.getD u.val false = true ∧ sepMask.getD u.val false = false)
              (hv : wMask.getD v.val false = true ∧ sepMask.getD v.val false = false),
              s1.getD u.val false = true → s2.getD v.val false = true →
              ¬ (G.induce {i : Fin n | wMask.getD i.val false = true ∧
                sepMask.getD i.val false = false}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
            intro u v hu hv hus1 hvs2 ⟨w⟩
            let Rset : Set {i : Fin n | wMask.getD i.val false = true ∧
                sepMask.getD i.val false = false} :=
              {x | bfs.1.getD (2 * x.1.val + 1) (2 * n) < 2 * n}
            have huR : ⟨u, hu⟩ ∈ Rset := by
              change (resBFS n adj wMask sMask s1 s2 st.2).1.getD (2 * u.val + 1) (2 * n) < 2 * n
              have := u.isLt
              rw [resBFS_dist_s1_zero n adj wMask sMask s1 s2 st.2 u.isLt hus1]; omega
            have hv_notR : ⟨v, hv⟩ ∉ Rset := by
              change ¬ bfs.1.getD (2 * v.val + 1) (2 * n) < 2 * n
              intro hlt
              rcases hbfs.2.2.2.1 (2 * v.val + 1) (by omega) hlt with
                  ⟨_, _, hs1v, _⟩ | ⟨_, hx_lt, _, hres_v⟩
              · have hdisj := hs1_s2 v.val v.isLt
                have hdv : natDiv2 (2 * v.val + 1) = v.val := by
                  have := natMod2_and_natDiv2 (2 * v.val + 1); omega
                rw [hdv] at hs1v; rw [hs1v, hvs2] at hdisj; simp at hdisj
              · rcases resAdjBool_forward_or_backward hx_lt (by omega) hres_v with
                    hpos | ⟨_, hfwd, _⟩
                · obtain ⟨_, _, hf⟩ := hfl.2.2.1 (2 * v.val + 1) _ hpos
                  rcases hf with ⟨i, _, h2v, _, _⟩ | ⟨u', _, _, _, _, h2v, _, _, _, hs2u', _, _⟩
                  · omega
                  · have : u' = v.val := by omega
                    rw [this, hvs2] at hs2u'; contradiction
                · rcases hfwd with ⟨i, hi, hx_eq, hy_eq, _, _, hs2i⟩ |
                      ⟨a, c, _, _, _, _, hy_eq, _, _, _, _, _⟩
                  · have : i = v.val := by omega
                    rw [this, hvs2] at hs2i; contradiction
                  · omega
            have hclosed : ∀ {a b : {i : Fin n | wMask.getD i.val false = true ∧
                sepMask.getD i.val false = false}},
                (G.induce {i : Fin n | wMask.getD i.val false = true ∧
                  sepMask.getD i.val false = false}).Adj a b → a ∈ Rset → b ∈ Rset := by
              intro a b hab haR
              change bfs.1.getD (2 * b.1.val + 1) (2 * n) < 2 * n
              by_cases hbs1 : s1.getD b.1.val false = true
              · change (resBFS n adj wMask sMask s1 s2 st.2).1.getD (2 * b.1.val +
                1) (2 * n) < 2 * n
                have := b.1.isLt
                rw [resBFS_dist_s1_zero n adj wMask sMask s1 s2 st.2 b.1.isLt hbs1]; omega
              · have hbs1f : s1.getD b.1.val false = false := Bool.eq_false_of_not_eq_true hbs1
                have has2f : s2.getD a.1.val false = false := by
                  by_contra hna
                  have has2t : s2.getD a.1.val false = true := Bool.eq_true_of_not_eq_false hna
                  have hlt := haR
                  change bfs.1.getD (2 * a.1.val + 1) (2 * n) < 2 * n at hlt
                  rcases hbfs.2.2.2.1 (2 * a.1.val + 1) (by omega) hlt with
                      ⟨_, _, hs1a, _⟩ | ⟨_, hx_lt, _, hres_a⟩
                  · have hda : natDiv2 (2 * a.1.val + 1) = a.1.val := by
                      have := natMod2_and_natDiv2 (2 * a.1.val + 1); omega
                    rw [hda] at hs1a; have hdisj := hs1_s2 a.1.val a.1.isLt
                    rw [hs1a, has2t] at hdisj; simp at hdisj
                  · rcases resAdjBool_forward_or_backward hx_lt (by omega) hres_a with
                        hpos | ⟨_, hfwd, _⟩
                    · obtain ⟨_, _, hf⟩ := hfl.2.2.1 (2 * a.1.val + 1) _ hpos
                      rcases hf with ⟨i, _, h2a, _, _⟩ | ⟨u', _, _, _, _, h2a, _, _, _, hs2u', _, _⟩
                      · omega
                      · have : u' = a.1.val := by omega
                        rw [this, has2t] at hs2u'; contradiction
                    · rcases hfwd with ⟨i, _, hx_eq, hy_eq, _, _, hs2i⟩ |
                          ⟨_, _, _, _, _, _, hy_eq, _, _, _, _, _⟩
                      · have : i = a.1.val := by omega
                        rw [this, has2t] at hs2i; contradiction
                      · omega
                have hne : a.1.val ≠ b.1.val := fun h ↦ hab.ne (Subtype.ext (Fin.ext h))
                have hadj_ab : adjAt adj a.1.val b.1.val = true := by
                  rw [hadj a.1 b.1]; exact decide_eq_true hab
                have hmx := natMod2_and_natDiv2 (2 * a.1.val + 1)
                have hmy := natMod2_and_natDiv2 (2 * b.1.val)
                have hres_ab : resAdjBool adj wMask sMask s1 s2 st.2 (2 * a.1.val + 1)
                    (2 * b.1.val) = true := by
                  rw [resAdjBool_def]
                  dsimp only
                  rw [show natMod2 (2 * a.1.val + 1) = 1 by omega,
                    show natMod2 (2 * b.1.val) = 0 by omega,
                    show natDiv2 (2 * a.1.val + 1) = a.1.val by omega,
                    show natDiv2 (2 * b.1.val) = b.1.val by omega,
                    a.2.1, b.2.1, has2f, hbs1f, hadj_ab]
                  simp [hne]
                have hb2_lt : bfs.1.getD (2 * b.1.val) (2 * n) < 2 * n :=
                  hbfs.2.2.2.2 (2 * a.1.val + 1) (2 * b.1.val) (by omega) (by omega) haR hres_ab
                have hbs2f : s2.getD b.1.val false = false := by
                  by_contra hnb
                  have hbt : s2.getD b.1.val false = true := Bool.eq_true_of_not_eq_false hnb
                  have hno := hno_sink b.1.val b.1.isLt hbt
                  omega
                by_cases hbsm : sMask.getD b.1.val false = true
                · have hm1 := natMod2_and_natDiv2 (2 * b.1.val + 1)
                  have hres_bb : resAdjBool adj wMask sMask s1 s2 st.2 (2 * b.1.val)
                      (2 * b.1.val + 1) = true := by
                    rw [resAdjBool_def]
                    dsimp only
                    rw [show natMod2 (2 * b.1.val) = 0 by omega,
                      show natMod2 (2 * b.1.val + 1) = 1 by omega,
                      show natDiv2 (2 * b.1.val) = b.1.val by omega,
                      show natDiv2 (2 * b.1.val + 1) = b.1.val by omega,
                      b.2.1, hbs1f, hbs2f, hbsm]
                    simp
                  exact hbfs.2.2.2.2 (2 * b.1.val) (2 * b.1.val + 1) (by omega) (by omega)
                    hb2_lt hres_bb
                · have hbsmf : sMask.getD b.1.val false = false := Bool.eq_false_of_not_eq_true hbsm
                  have hb_sep := b.2.2
                  rw [hsep_get b.1.val b.1.isLt] at hb_sep
                  simp only [b.2.1, hbsmf, Bool.not_false, Bool.and_true, Bool.true_and,
                    decide_eq_false_iff_not, Bool.and_eq_false_imp, decide_eq_true_eq] at hb_sep
                  have hne2n : bfs.1.getD (2 * b.1.val + 1) (2 * n) ≠ 2 * n := hb_sep hb2_lt
                  have hle2n := hbfs.2.2.1 (2 * b.1.val + 1) (by omega)
                  change bfs.1.getD (2 * b.1.val + 1) (2 * n) ≤ 2 * n at hle2n
                  omega
            have hwalk_closed : ∀ {x y : {i : Fin n | wMask.getD i.val false = true ∧
                sepMask.getD i.val false = false}} (q : (G.induce _).Walk x y),
                x ∈ Rset → y ∈ Rset := by
              intro x y q hx
              induction q with
              | nil => exact hx
              | cons hxy _ ih => exact ih (hclosed hxy hx)
            exact hv_notR (hwalk_closed w huR)
          exact ⟨rfl, m, hm, st.2, hfl', by simp, hsep_props, hcard_le_b, hsep_reach⟩
      · simp only [ht, ↓reduceIte]
        right
        exact ⟨ht, val, hvb, fl, hfl, hdata⟩
    have hfold : ∀ (l : List ℕ) (m : ℕ) (st : (Bool × List Bool) × List (List ℕ)),
        m + l.length ≤ b + 1 → Inv m st → Inv (m + l.length) (l.foldl step st) := by
      intro l
      induction l with
      | nil => intro m st _ hi; simpa using hi
      | cons a t ih =>
        intro m st hm hi
        simpa [List.foldl_cons, Nat.add_assoc, Nat.add_comm 1 t.length] using
          ih (m + 1) (step st a) (by simp at hm; omega) (hpres m st a (by simp at hm; omega) hi)
    have hfin := hfold (List.range (b +
      1)) 0 ((false, List.replicate n false), flow0) (by simp) hbase
    simp only [List.length_range, zero_add] at hfin
    refine ⟨fun ht ↦ ?_, fun Y hYb hY_props hY_sep ↦ ?_⟩
    · rcases hfin with ⟨hf, _⟩ | ⟨_, _, _, _, _, hlen, hprops, hcard, hreach⟩
      · simp only [minVertexSep_def, hef, Bool.false_eq_true, ↓reduceIte] at ht
        rw [ht] at hf; contradiction
      · have hres : minVertexSep n adj wMask sMask s1 s2 b =
            ((List.range (b + 1)).foldl step ((false, List.replicate n false), flow0)).1 := by
          simp only [minVertexSep_def, hef, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [hres]
        exact ⟨hlen, hprops, hcard, hreach⟩
    · by_contra hnot
      have hff : (minVertexSep n adj wMask sMask s1 s2 b).1 = false :=
        Bool.eq_false_of_not_eq_true hnot
      simp only [minVertexSep_def, hef, Bool.false_eq_true, ↓reduceIte] at hff
      rcases hfin with ⟨_, hfl⟩ | ⟨ht, _⟩
      · have hfl' := hfl
        let G_sub := G.induce {i : Fin n | wMask.getD i.val false = true ∧ i ∉ Y}
        let R0 : Set (Fin n) := {i : Fin n | ∃ hi : wMask.getD i.val false = true ∧ i ∉ Y,
          ∃ u : Fin n, ∃ hu : wMask.getD u.val false = true ∧ u ∉ Y,
            s1.getD u.val false = true ∧ G_sub.Reachable ⟨u, hu⟩ ⟨i, hi⟩}
        let C : Finset ℕ := (Finset.range (2 * n)).filter fun x ↦
          let d := natDiv2 x
          if hd : d < n then
            if natMod2 x = 1 then ⟨d, hd⟩ ∈ R0
            else (⟨d, hd⟩ ∈ R0 ∧ s1.getD d false = false) ∨
              (⟨d, hd⟩ ∈ Y ∧ ∃ u : Fin n, u ∈ R0 ∧ s2.getD u.val false = false ∧ G.Adj u ⟨d, hd⟩)
          else false
        have hC_sub : C ⊆ Finset.range (2 * n) := Finset.filter_subset _ _
        have hs1_R0 : ∀ i : Fin n, s1.getD i.val false = true → i ∈ R0 := fun i hi ↦ by
          have hiY : i ∉ Y := fun h ↦ by
            have h0 := (hY_props i h).2.2.1; rw [hi] at h0; contradiction
          have hiw : wMask.getD i.val false = true := hs1_w i.val i.isLt hi
          exact ⟨⟨hiw, hiY⟩, i, ⟨hiw, hiY⟩, hi, Reachable.refl _⟩
        have hs2_not_R0 : ∀ i : Fin n, s2.getD i.val false = true → i ∉ R0 := fun i hi hR0 ↦ by
          obtain ⟨hi_sub, u, hu_sub, hus1, hreach⟩ := hR0
          exact hY_sep u i hu_sub hi_sub hus1 hi hreach
        have hC_s1 : ∀ i < n, s1.getD i false = true → 2 * i + 1 ∈ C := fun i hi hsi ↦ by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          have hm := natMod2_and_natDiv2 (2 * i + 1)
          simp only [show natDiv2 (2 * i + 1) = i by omega, hi, ↓reduceDIte,
            show natMod2 (2 * i + 1) = 1 by omega, ↓reduceIte]
          exact hs1_R0 ⟨i, hi⟩ hsi
        have hC_s2 : ∀ i < n, s2.getD i false = true → 2 * i ∉ C := fun i hi hsi hmem ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hmem
          have hm := natMod2_and_natDiv2 (2 * i)
          have hmem2 := hmem.2
          simp only [show natDiv2 (2 * i) = i by omega, hi, ↓reduceDIte,
            show natMod2 (2 * i) = 0 by omega, eq_false (by omega : ¬ (0 : ℕ) = 1),
            ↓reduceIte] at hmem2
          rcases hmem2 with ⟨hR0, _⟩ | ⟨hiY, _⟩
          · exact hs2_not_R0 ⟨i, hi⟩ hsi hR0
          · have := (hY_props ⟨i, hi⟩ hiY).2.2.2; rw [hsi] at this; contradiction
        have hbal := cut_flow_balance n adj wMask sMask s1 s2 _ (b + 1) hfl' C hC_sub hC_s1 hC_s2
        have hfwd_Y : ∀ x ∈ C, ∀ y ∈ Finset.range (2 * n) \ C,
            (matAt ((List.range (b + 1)).foldl step ((false, List.replicate n false), flow0)).2
              x y : ℤ) ≤ if (∃ i : Fin n, i ∈ Y ∧ x = 2 * i.val ∧ y = 2 * i.val + 1)
                then 1 else 0 := by
          intro x hx y hy
          by_cases hpos : 0 < matAt ((List.range (b + 1)).foldl step
              ((false, List.replicate n false), flow0)).2 x y
          · obtain ⟨hx2n, hy2n, hfwd⟩ := hfl.2.2.1 x y hpos
            rw [Finset.mem_filter, Finset.mem_range] at hx
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter] at hy
            rcases hfwd with ⟨i, hi, rfl, rfl, hwi, hs1i, hs2i⟩ |
                ⟨u, v, hu, hv, hne, rfl, rfl, hwu, hwv, hs2u, hs1v, hadjuv⟩
            · have hi_mem : ⟨i, hi⟩ ∈ Y := by
                by_contra hni
                have hmx := natMod2_and_natDiv2 (2 * i)
                have hx2 := hx.2
                simp only [show natDiv2 (2 * i) = i by omega, hi, ↓reduceDIte,
                  show natMod2 (2 * i) = 0 by omega, eq_false (by omega : ¬ (0 : ℕ) = 1),
                  ↓reduceIte] at hx2
                have hiR0 : ⟨i, hi⟩ ∈ R0 := by
                  rcases hx2 with ⟨hr, _⟩ | ⟨hiY, _⟩
                  · exact hr
                  · exact absurd hiY hni
                apply hy.2
                refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
                have hmy := natMod2_and_natDiv2 (2 * i + 1)
                simpa [show natDiv2 (2 * i + 1) = i by omega, hi,
                  show natMod2 (2 * i + 1) = 1 by omega] using hiR0
              have hex : ∃ j : Fin n, j ∈ Y ∧ 2 * i = 2 * j.val ∧ 2 * i + 1 = 2 * j.val + 1 :=
                ⟨⟨i, hi⟩, hi_mem, rfl, rfl⟩
              simp only [hex, ↓reduceIte]
              exact_mod_cast hfl.2.2.2.1 i hi (hY_props ⟨i, hi⟩ hi_mem).2.1
            · exfalso
              have hmx := natMod2_and_natDiv2 (2 * u + 1)
              simp only [show natDiv2 (2 * u + 1) = u by omega, hu, ↓reduceDIte,
                show natMod2 (2 * u + 1) = 1 by omega, ↓reduceIte] at hx
              have huR0 : ⟨u, hu⟩ ∈ R0 := hx.2
              have hadjG : G.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by simpa [hadj ⟨u, hu⟩ ⟨v, hv⟩] using hadjuv
              apply hy.2
              refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
              have hmy := natMod2_and_natDiv2 (2 * v)
              simp only [show natDiv2 (2 * v) = v by omega, hv, ↓reduceDIte,
                show natMod2 (2 * v) = 0 by omega, eq_false (by omega : ¬ (0 : ℕ) = 1),
                ↓reduceIte]
              by_cases hvY : ⟨v, hv⟩ ∈ Y
              · right; exact ⟨hvY, ⟨u, hu⟩, huR0, hs2u, hadjG⟩
              · left
                obtain ⟨hu_sub, a, ha_sub, has1, hreach_a⟩ := huR0
                have hadj_sub : G_sub.Adj ⟨⟨u, hu⟩, hu_sub⟩ ⟨⟨v, hv⟩, ⟨hwv, hvY⟩⟩ := hadjG
                exact ⟨⟨⟨hwv, hvY⟩, a, ha_sub, has1,
                  hreach_a.trans hadj_sub.reachable⟩, hs1v⟩
          · have h0 := Nat.eq_zero_of_not_pos hpos; rw [h0]; split_ifs <;> simp
        have hsum_ub : ((b + 1 : ℕ) : ℤ) ≤ Y.card := by
          have hnn : (0 : ℤ) ≤ ∑ y ∈ Finset.range (2 * n) \ C, ∑ x ∈ C,
              (matAt ((List.range (b + 1)).foldl step ((false, List.replicate n false), flow0)).2
                y x : ℤ) :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
          have hsum_le : (∑ x ∈ C, ∑ y ∈ Finset.range (2 * n) \ C,
              (matAt ((List.range (b + 1)).foldl step ((false, List.replicate n false), flow0)).2
                x y : ℤ)) ≤ Y.card := by
            calc (∑ x ∈ C, ∑ y ∈ Finset.range (2 * n) \ C,
                  (matAt ((List.range (b + 1)).foldl step
                    ((false, List.replicate n false), flow0)).2 x y : ℤ))
                ≤ ∑ x ∈ C, ∑ y ∈ Finset.range (2 * n) \ C,
                    (if (∃ i : Fin n, i ∈ Y ∧ x = 2 * i.val ∧ y = 2 * i.val + 1)
                      then (1 : ℤ) else 0) :=
                  Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hfwd_Y x hx y hy
              _ ≤ ∑ x ∈ Finset.range (2 * n), ∑ y ∈ Finset.range (2 * n),
                    (if (∃ i : Fin n, i ∈ Y ∧ x = 2 * i.val ∧ y = 2 * i.val + 1)
                      then (1 : ℤ) else 0) :=
                  (Finset.sum_le_sum_of_subset_of_nonneg hC_sub fun _ _ _ ↦
                    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num).trans
                    (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                      Finset.sdiff_subset fun _ _ _ ↦ by split_ifs <;> norm_num)
              _ = Y.card := by
                  have hmap : ∑ x ∈ Finset.range (2 * n), ∑ y ∈ Finset.range (2 * n),
                        (if (∃ i : Fin n, i ∈ Y ∧ x = 2 * i.val ∧ y = 2 * i.val + 1)
                          then (1 : ℤ) else 0) =
                      ∑ p ∈ Finset.range (2 * n) ×ˢ Finset.range (2 * n),
                        (if (∃ i : Fin n, i ∈ Y ∧ p.1 = 2 * i.val ∧ p.2 = 2 * i.val + 1)
                          then (1 : ℤ) else 0) := (Finset.sum_product' _ _ _).symm
                  rw [hmap, ← Finset.sum_filter]
                  have heq_f : (Finset.range (2 * n) ×ˢ Finset.range (2 * n)).filter
                        (fun p ↦ ∃ i : Fin n, i ∈ Y ∧ p.1 = 2 * i.val ∧ p.2 = 2 * i.val + 1) =
                      Y.image (fun i : Fin n ↦ (2 * i.val, 2 * i.val + 1)) := by
                    ext ⟨a, b⟩
                    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
                      Finset.mem_image]
                    constructor
                    · rintro ⟨_, i, hi, rfl, rfl⟩; exact ⟨i, hi, rfl⟩
                    · rintro ⟨i, hi, heq⟩
                      simp only [Prod.mk.injEq] at heq
                      exact ⟨⟨by omega, by omega⟩, i, hi, heq.1.symm, heq.2.symm⟩
                  rw [heq_f]
                  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
                  exact_mod_cast Finset.card_image_of_injective Y
                    (fun i j h ↦ by simp only [Prod.mk.injEq] at h; exact Fin.ext (by omega))
          omega
        omega
      · rw [ht] at hff; contradiction

end MinVertexSepCorrectness


end Papers.arxiv_2111_06267
