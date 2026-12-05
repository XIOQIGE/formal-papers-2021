module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03999.OuterHomeoProps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Rationality and Discontinuity Disjointness of `hCompLift` (Lemma 13 `(v)–(viii)`)

Formalization of Lemma 13 items `(v)–(viii)` (`arXiv:2104.03999`, Section 3.2) for `hCompLift F`
when `F ∈ InTildeF0`: containment `nonDiffSet (hCompLift F) ⊆ nonDiffSet F ⊆ qPiSet`, rational
values on `nonDiffSet F` and `qPiSet`, and disjointness of `hCompLift F` and its circle
projection from their derivative-discontinuity sets, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_03999.InTildeF0.nonDiffSet_hCompLift_subset`: Lemma 13 `(v)`.
- `Papers.arxiv_2104_03999.InTildeF0.hCompLift_rat_of_mem_nonDiffSet`,
  `Papers.arxiv_2104_03999.InTildeF0.hCompLift_image_nonDiffSet_disjoint`: Lemma 13 `(vi)`.
- `Papers.arxiv_2104_03999.InTildeF0.circle_image_nonDiffSet_disjoint`: Lemma 13 `(vii)`.
- `Papers.arxiv_2104_03999.InTildeF0.hCompLift_rat_of_mem_qPiSet`: Lemma 13 `(viii)`.

## Source correspondence

- `main.tex`:
  - Section 3.2 (Lemma 13, items `(v)–(viii)`).
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter MeasureTheory Set
open scoped Topology

namespace InTildeF0Data

private lemma nonDiffSet_shift_eq_fract {G : ℝ → ℝ} (hGcont : Continuous G) {d : ℤ}
    (hdeg : ∀ t : ℝ, G (t + 1) = G t + d) (x : ℝ) :
    x ∈ nonDiffSet G ↔ Int.fract x ∈ nonDiffSet G := by
  let k : ℤ := ⌊x⌋
  let x₀ : ℝ := Int.fract x
  have hx_eq : x = x₀ + k := (Int.fract_add_floor x).symm
  have hshift : G = fun t ↦ G (t - k) + (k : ℝ) * d := funext fun t ↦ by
    have h := (isCircleMapLift_liftToCircle hGcont hdeg).map_add_int_eq_add_mul_degree (t - k) k
    rw [sub_add_cancel, ← eq_circleLiftDegree_of_map_add_one hdeg] at h
    exact h
  have hrew : G = fun t ↦ G (t + k) - (k : ℝ) * d := funext fun t ↦ by
    have h := congrFun hshift (t + k); simp only [add_sub_cancel_right] at h; linarith
  refine ⟨fun hxnd ↦ mem_nonDiffSet_iff.mpr fun hdiff ↦ (mem_nonDiffSet_iff.mp hxnd) ?_,
      fun hx₀nd ↦ mem_nonDiffSet_iff.mpr fun hdiff ↦ (mem_nonDiffSet_iff.mp hx₀nd) ?_⟩
  · rw [hshift]
    have hdiff' : DifferentiableAt ℝ G (x - (k : ℝ)) := by
      rwa [show x - (k : ℝ) = Int.fract x by dsimp only [x₀] at hx_eq; linarith]
    exact (hdiff'.comp x ((differentiableAt_id).sub_const (k : ℝ))).add_const ((k : ℝ) * d)
  · rw [hrew]
    have hdiff' : DifferentiableAt ℝ G (x₀ + (k : ℝ)) := by rwa [← hx_eq]
    exact (hdiff'.comp x₀ ((differentiableAt_id).add_const (k : ℝ))).sub_const ((k : ℝ) * d)

/-- Lemma 13 `(v)`: `nonDiffSet (hCompLift F) ⊆ nonDiffSet F` globally on `ℝ`. -/
theorem nonDiffSet_hCompLift_subset_of_data {F : ℝ → ℝ} (D : InTildeF0Data F) :
    nonDiffSet (hCompLift F) ⊆ nonDiffSet F := by
  have hIcc : nonDiffSet (hCompLift F) ∩ Set.Icc (0 : ℝ) 1 ⊆
      nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 := by
    intro x ⟨hxnd, hx01⟩
    refine ⟨?_, hx01⟩
    by_contra hdiffF
    rw [mem_nonDiffSet_iff, not_not] at hdiffF
    have hdiffG : DifferentiableAt ℝ (hCompLift F) x := by
      by_cases hx0 : x = 0
      · subst hx0
        have hy0 := D.hlr0_mem
        have hdiff_h := D.differentiableAt_outerHomeo_of_not_mem_S hy0.1
          (by rw [outerHomeoS_def]; exact hy0.2)
        have hnhds : F ⁻¹' Set.Ioo (D.n 0 : ℝ) ((D.n 0 : ℝ) + 1) ∈ 𝓝 (0 : ℝ) :=
          (isOpen_Ioo.preimage D.hcont).mem_nhds (by
            have h0 := hy0.1
            rw [← D.c_zero_eq_liftRep_zero, D.c_def, Fin.castSucc_zero,
              D.hp_sub.isIntervalSubdivision.apply_zero] at h0
            exact ⟨by linarith [h0.1], by linarith [h0.2]⟩)
        have hev : (fun t ↦ outerHomeo F (F t - D.n 0) + D.n 0) =ᶠ[𝓝 (0 : ℝ)] hCompLift F := by
          filter_upwards [hnhds] with t ht
          have hfl : ⌊F t⌋ = D.n 0 := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
          rw [hCompLift_eq, liftRep_def, Int.fract, hfl]
        have hsub_eq : F 0 - D.n 0 = liftRep F 0 := by
          rw [← D.c_zero_eq_liftRep_zero, D.c_def, Fin.castSucc_zero,
            D.hp_sub.isIntervalSubdivision.apply_zero]
        have hd := ((hsub_eq ▸ hdiff_h).comp (0 : ℝ) (D.hdiff_zero.1.sub_const
          (D.n 0 : ℝ))).add_const (D.n 0 : ℝ)
        exact hd.congr_of_eventuallyEq hev.symm
      · by_cases hx1 : x = 1
        · subst hx1
          have hy0 := D.hlr0_mem
          have hdiff_h := D.differentiableAt_outerHomeo_of_not_mem_S hy0.1
            (by rw [outerHomeoS_def]; exact hy0.2)
          have hF1 : F 1 - D.n (Fin.last D.K) = liftRep F 0 := by
            rw [← D.dv_last_eq_liftRep_zero, D.dv_def, Fin.succ_last,
              D.hp_sub.isIntervalSubdivision.apply_last]
          have hnhds : F ⁻¹' Set.Ioo (D.n (Fin.last D.K) : ℝ) ((D.n (Fin.last D.K) : ℝ) + 1) ∈
              𝓝 (1 : ℝ) :=
            (isOpen_Ioo.preimage D.hcont).mem_nhds
              ⟨by linarith [hy0.1.1, hF1], by linarith [hy0.1.2, hF1]⟩
          have hev : (fun t ↦ outerHomeo F (F t - D.n (Fin.last D.K)) + D.n (Fin.last D.K)) =ᶠ[
              𝓝 (1 : ℝ)] hCompLift F := by
            filter_upwards [hnhds] with t ht
            have hfl : ⌊F t⌋ = D.n (Fin.last D.K) := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
            rw [hCompLift_eq, liftRep_def, Int.fract, hfl]
          have hd := ((hF1 ▸ hdiff_h).comp (1 : ℝ) (D.hdiff_one.1.sub_const
            (D.n (Fin.last D.K) : ℝ))).add_const (D.n (Fin.last D.K) : ℝ)
          exact hd.congr_of_eventuallyEq hev.symm
        · have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx01.1, lt_of_le_of_ne hx01.2 hx1⟩
          obtain ⟨k, hkx, _⟩ := D.hp_sub.isIntervalSubdivision.existsUnique_mem_Ico hxIco
          have hxk : D.p k.castSucc ≠ x := fun heq ↦ by
            have hkpos : 0 < k.val := Fin.pos_of_ne_zero fun h0 ↦
              hx0 (by rw [← heq, h0, Fin.castSucc_zero,
                D.hp_sub.isIntervalSubdivision.apply_zero])
            let j : Fin D.K := ⟨k.val - 1, by omega⟩
            have hj : D.p j.succ.castSucc = x :=
              (congrArg D.p (Fin.ext (by simp [j]; omega))).trans heq
            exact (mem_nonDiffSet_iff.mp (hj ▸ (D.hnode_nd j).1)) hdiffF
          have hxIoo : x ∈ Set.Ioo (D.p k.castSucc) (D.p k.succ) :=
            ⟨lt_of_le_of_ne hkx.1 hxk, hkx.2⟩
          have hFx := D.hnoInt k ⟨x, hxIoo, rfl⟩
          have hfl : ⌊F x⌋ = D.n k := Int.floor_eq_iff.mpr ⟨hFx.1.le, hFx.2⟩
          have hlr : liftRep F x = F x - D.n k := by rw [liftRep_def, Int.fract, hfl]
          have hlr_Ioo : liftRep F x ∈ Set.Ioo (0 : ℝ) 1 := by
            rw [hlr]; exact ⟨by linarith [hFx.1], by linarith [hFx.2]⟩
          have hlr_notS : liftRep F x ∉ outerHomeoS F := fun hS ↦ by
            rw [outerHomeoS_def] at hS
            exact (mem_nonDiffSet_iff.mp ((D.hnd_S.symm.subset ⟨hxIco, hS⟩).1)) hdiffF
          have hdiff_h := D.differentiableAt_outerHomeo_of_not_mem_S hlr_Ioo hlr_notS
          have hnhds : F ⁻¹' Set.Ioo (D.n k : ℝ) ((D.n k : ℝ) + 1) ∈ 𝓝 x :=
            (isOpen_Ioo.preimage D.hcont).mem_nhds hFx
          have hev : (fun t ↦ outerHomeo F (F t - D.n k) + D.n k) =ᶠ[𝓝 x] hCompLift F := by
            filter_upwards [hnhds] with t ht
            have hflt : ⌊F t⌋ = D.n k := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
            rw [hCompLift_eq, liftRep_def, Int.fract, hflt]
          have hd := ((hlr ▸ hdiff_h).comp x (hdiffF.sub_const (D.n k : ℝ))).add_const (D.n k : ℝ)
          exact hd.congr_of_eventuallyEq hev.symm
    exact (mem_nonDiffSet_iff.mp hxnd) hdiffG
  intro x hxnd
  have hx₀_Icc : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hx₀_ndG : Int.fract x ∈ nonDiffSet (hCompLift F) ∩ Set.Icc (0 : ℝ) 1 :=
    ⟨(nonDiffSet_shift_eq_fract D.continuous_hCompLift_of_data
      (hCompLift_add_one F D.hdeg) x).mp hxnd, hx₀_Icc⟩
  exact (nonDiffSet_shift_eq_fract D.hcont D.hdeg x).mpr (hIcc hx₀_ndG).1

private lemma not_mem_Ioo_ab_of_mem_S {F : ℝ → ℝ} (D : InTildeF0Data F) {y : ℝ}
    (hy : y ∈ outerHomeoS F) (k : Fin (D.K + 1)) : y ∉ Set.Ioo (D.a k) (D.b k) := by
  intro hy_Ioo
  have hstep : D.dv k = D.c k + D.M k * (D.p k.succ - D.p k.castSucc) := by
    rw [D.dv_def, D.c_def, D.haff k (D.p k.succ) ⟨(D.hp_sub.apply_castSucc_lt_succ k).le, le_rfl⟩]
    ring
  let x : ℝ := D.p k.castSucc + (y - D.c k) / D.M k
  have hx_Ioo : x ∈ Set.Ioo (D.p k.castSucc) (D.p k.succ) := by
    rcases lt_or_gt_of_ne (D.hM_ne k) with hmneg | hmpos
    · have hlt : D.dv k < D.c k := by nlinarith [D.hp_sub.apply_castSucc_lt_succ k]
      rw [D.a_def, D.b_def, min_eq_right hlt.le, max_eq_left hlt.le] at hy_Ioo
      exact ⟨by dsimp [x]; linarith [div_pos_of_neg_of_neg (sub_neg.mpr hy_Ioo.2) hmneg],
        by dsimp [x]; linarith [(div_lt_iff_of_neg hmneg).mpr (by nlinarith [hy_Ioo.1] :
          (D.p k.succ - D.p k.castSucc) * D.M k < y - D.c k)]⟩
    · have hlt : D.c k < D.dv k := by nlinarith [D.hp_sub.apply_castSucc_lt_succ k]
      rw [D.a_def, D.b_def, min_eq_left hlt.le, max_eq_right hlt.le] at hy_Ioo
      exact ⟨by dsimp [x]; linarith [div_pos (sub_pos.mpr hy_Ioo.1) hmpos],
        by dsimp [x]; linarith [(div_lt_iff₀ hmpos).mpr (by nlinarith [hy_Ioo.2] :
          y - D.c k < (D.p k.succ - D.p k.castSucc) * D.M k)]⟩
  have hFx := D.hnoInt k ⟨x, hx_Ioo, rfl⟩
  have hfl : ⌊F x⌋ = D.n k := Int.floor_eq_iff.mpr ⟨hFx.1.le, hFx.2⟩
  have hlr : liftRep F x = y := by
    rw [liftRep_def, Int.fract, hfl, D.haff k x (Ioo_subset_Icc_self hx_Ioo)]
    dsimp [x]; rw [add_sub_cancel_left, mul_div_cancel₀ _ (D.hM_ne k), D.c_def]; ring
  have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(D.hp_sub.isIntervalSubdivision.mem_Icc k.castSucc).1.trans hx_Ioo.1.le,
     lt_of_lt_of_le hx_Ioo.2 (D.hp_sub.isIntervalSubdivision.mem_Icc k.succ).2⟩
  have hyS : y ∈ ({0} ∪ liftRep F '' (turningSet F ∩ Set.Icc (0 : ℝ) 1)) := by
    rwa [← outerHomeoS_def]
  have hx_nd : x ∈ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 := D.hnd_S.symm.subset ⟨hx_Ico, hlr ▸ hyS⟩
  obtain ⟨j, hj⟩ := D.hnd_range.subset hx_nd
  dsimp only at hj
  have h1 := D.hp_sub.strictMono.lt_iff_lt.mp (hj.symm ▸ hx_Ioo.1)
  have h2 := D.hp_sub.strictMono.lt_iff_lt.mp (hj.symm ▸ hx_Ioo.2)
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
  omega

/-- On `outerHomeoS F`, `outerHomeo F` takes rational values (`Eq. a:5`). -/
theorem outerHomeo_rat_of_mem_S {F : ℝ → ℝ} (D : InTildeF0Data F) {y : ℝ}
    (hy : y ∈ outerHomeoS F) : ∃ q : ℚ, outerHomeo F y = (q : ℝ) := by
  have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := by
    rcases (outerHomeoS_def F ▸ hy) with rfl | ⟨_, _, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact Ico_subset_Icc_self (liftRep_mem_Ico F _)
  have ho := D.a_b_wrap_order
  have hterm (k : Fin (D.K + 1)) :
      |D.M k|⁻¹ * max 0 (min y (D.b k) - D.a k) =
        if D.b k ≤ y then D.p k.succ - D.p k.castSucc else 0 := by
    have hnot := D.not_mem_Ioo_ab_of_mem_S hy k
    rcases le_or_gt y (D.a k) with hle | hgt
    · have hnb : ¬ D.b k ≤ y := not_le.mpr (hle.trans_lt (D.a_lt_b_and_mem_Icc k).2.1)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnb),
        max_eq_left (by linarith [min_le_left y (D.b k)]), mul_zero]
    · have hby : D.b k ≤ y := not_lt.mp fun hlt ↦ hnot ⟨hgt, hlt⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hby h), min_eq_right hby,
        max_eq_right (sub_nonneg.mpr (D.a_lt_b_and_mem_Icc k).2.1.le),
        (D.a_lt_b_and_mem_Icc k).2.2.2.2.2, ← mul_assoc,
        inv_mul_cancel₀ (abs_pos.mpr (D.hM_ne k)).ne', one_mul]
  rw [D.outerHomeo_formula_on_Icc hy01]
  simp_rw [hterm]
  have h2K := D.two_le_K
  have h0ne : (0 : Fin (D.K + 1)) ≠ Fin.last D.K := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  let intCells : Finset (Fin (D.K + 1)) :=
    Finset.univ.filter fun k : Fin (D.K + 1) ↦ k ≠ 0 ∧ k ≠ Fin.last D.K
  let f : Fin (D.K + 1) → ℝ := fun k ↦ if D.b k ≤ y then D.p k.succ - D.p k.castSucc else 0
  have hsplit : (∑ k : Fin (D.K + 1), f k) =
      (f 0 + f (Fin.last D.K)) + ∑ k ∈ intCells, f k := by
    have hunion : (Finset.univ : Finset (Fin (D.K + 1))) =
        insert 0 (insert (Fin.last D.K) intCells) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, intCells, Finset.mem_filter, true_and,
        true_iff]
      tauto
    have h0not : (0 : Fin (D.K + 1)) ∉ insert (Fin.last D.K) intCells := by
      simp [h0ne, intCells]
    have hKnot : Fin.last D.K ∉ intCells := by simp [intCells]
    rw [hunion, Finset.sum_insert h0not, Finset.sum_insert hKnot, add_assoc]
  rw [hsplit]
  have hp_qPi_interior : ∀ {k : Fin (D.K + 1)}, k ≠ 0 → k ≠ Fin.last D.K →
      D.p k.castSucc ∈ qPiSet ∧ D.p k.succ ∈ qPiSet := fun {k} hk0 hkK ↦ by
    have hkpos : 0 < k.val := Fin.pos_of_ne_zero hk0
    have hklt : k.val < D.K := Fin.val_lt_last hkK
    let j0 : Fin D.K := ⟨k.val - 1, by omega⟩
    let j1 : Fin D.K := ⟨k.val, hklt⟩
    have hj0 : D.p j0.succ.castSucc = D.p k.castSucc :=
      congrArg D.p (Fin.ext (by simp [j0]; omega))
    have hj1 : D.p j1.succ.castSucc = D.p k.succ := congrArg D.p (Fin.ext (by simp [j1]))
    exact ⟨hj0 ▸ D.hp_qPi j0, hj1 ▸ D.hp_qPi j1⟩
  have hrat_int : ∀ k ∈ intCells, ∃ q : ℚ, f k = (q : ℝ) := fun k hk ↦ by
    have hk' := Finset.mem_filter.mp hk
    obtain ⟨hq1, hq2⟩ := hp_qPi_interior hk'.2.1 hk'.2.2
    obtain ⟨r, hr⟩ := sub_mem_rat_of_mem_qPiSet hq2 hq1
    dsimp only [f]
    split_ifs
    · exact ⟨r, hr⟩
    · exact ⟨0, by simp⟩
  have hsum_rat : ∀ (s : Finset (Fin (D.K + 1))),
      (∀ k ∈ s, ∃ q : ℚ, f k = (q : ℝ)) → ∃ q : ℚ, (∑ k ∈ s, f k) = (q : ℝ) := by
    intro s hs
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨qa, hqa⟩ := hs a (Finset.mem_insert_self _ _)
      obtain ⟨qs, hqs⟩ := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
      exact ⟨qa + qs, by rw [Finset.sum_insert ha, hqa, hqs]; push_cast; ring⟩
  obtain ⟨q_int, hq_int⟩ := hsum_rat intCells hrat_int
  have hy_ne : y ≠ liftRep F 0 := fun heq ↦ D.hlr0_mem.2 (heq ▸ (outerHomeoS_def F ▸ hy))
  have hwrap_rat : ∃ q : ℚ, f 0 + f (Fin.last D.K) = (q : ℝ) := by
    have hp1_qPi : D.p (0 : Fin (D.K + 1)).succ ∈ qPiSet := by
      let j0 : Fin D.K := ⟨0, by omega⟩
      have h : D.p j0.succ.castSucc = D.p (0 : Fin (D.K + 1)).succ :=
        congrArg D.p (Fin.ext (by simp [j0]))
      exact h ▸ D.hp_qPi j0
    have hpK_qPi : D.p (Fin.last D.K).castSucc ∈ qPiSet := by
      let jK : Fin D.K := ⟨D.K - 1, by omega⟩
      have h : D.p jK.succ.castSucc = D.p (Fin.last D.K).castSucc :=
        congrArg D.p (Fin.ext (by simp [jK]; omega))
      exact h ▸ D.hp_qPi jK
    obtain ⟨r, hr⟩ := sub_mem_rat_of_mem_qPiSet hp1_qPi hpK_qPi
    have h0_eq : D.p (0 : Fin (D.K + 1)).castSucc = 0 := by
      rw [Fin.castSucc_zero, D.hp_sub.isIntervalSubdivision.apply_zero]
    have h1_eq : D.p (Fin.last D.K).succ = 1 := by
      rw [Fin.succ_last, D.hp_sub.isIntervalSubdivision.apply_last]
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · have hnb0 : ¬ D.b 0 ≤ y := not_le.mpr (by
        rcases ho.2.2.2.2.2.2 with ⟨_, _, _, _, h0b⟩ | ⟨_, _, h0b, _, _⟩
        · exact lt_trans hlt (h0b ▸ ho.2.2.1)
        · exact h0b ▸ hlt)
      have hnbK : ¬ D.b (Fin.last D.K) ≤ y := not_le.mpr (by
        rcases ho.2.2.2.2.2.2 with ⟨_, _, hKb, _, _⟩ | ⟨_, _, _, _, hKb⟩
        · exact hKb ▸ hlt
        · exact lt_trans hlt (hKb ▸ ho.2.2.1))
      exact ⟨0, by dsimp [f]; simp [hnb0, hnbK]⟩
    · have hb0 : D.b 0 ≤ y := by
        rcases ho.2.2.2.2.2.2 with ⟨_, _, _, h0a, _⟩ | ⟨_, _, h0b, _, _⟩
        · exact not_lt.mp fun h ↦ D.not_mem_Ioo_ab_of_mem_S hy 0 ⟨h0a ▸ hgt, h⟩
        · exact (h0b ▸ hgt).le
      have hbK : D.b (Fin.last D.K) ≤ y := by
        rcases ho.2.2.2.2.2.2 with ⟨_, _, hKb, _, _⟩ | ⟨_, _, _, hKa, _⟩
        · exact (hKb ▸ hgt).le
        · exact not_lt.mp fun h ↦ D.not_mem_Ioo_ab_of_mem_S hy (Fin.last D.K) ⟨hKa ▸ hgt, h⟩
      refine ⟨1 + r, ?_⟩
      dsimp only [f]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb0 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hbK h), h0_eq, h1_eq, sub_zero]
      push_cast
      linarith [hr]
  obtain ⟨qw, hqw⟩ := hwrap_rat
  exact ⟨qw + q_int, by rw [hqw, hq_int]; push_cast; ring⟩

/-- Lemma 13 `(vi)` (rationality): `hCompLift F` maps `nonDiffSet F` into `ℚ`. -/
theorem hCompLift_rat_of_mem_nonDiffSet {F : ℝ → ℝ} (D : InTildeF0Data F) {x : ℝ}
    (hx : x ∈ nonDiffSet F) : ∃ q : ℚ, hCompLift F x = (q : ℝ) := by
  let k : ℤ := ⌊x⌋
  let x₀ : ℝ := Int.fract x
  have hx_eq : x = x₀ + k := (Int.fract_add_floor x).symm
  have hx₀_nd : x₀ ∈ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 :=
    ⟨(nonDiffSet_shift_eq_fract D.hcont D.hdeg x).mp hx,
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩⟩
  rw [D.hnd_S] at hx₀_nd
  obtain ⟨q, hq⟩ := D.outerHomeo_rat_of_mem_S (outerHomeoS_def F ▸ hx₀_nd.2)
  have hperG := (isCircleMapLift_liftToCircle D.continuous_hCompLift_of_data
    (hCompLift_add_one F D.hdeg)).map_add_int_eq_add_mul_degree x₀ k
  rw [← eq_circleLiftDegree_of_map_add_one (hCompLift_add_one F D.hdeg), ← hx_eq] at hperG
  refine ⟨q + ⌊F x₀⌋ + k * D.d, ?_⟩
  rw [hperG, hCompLift_eq, hq]
  push_cast
  ring

/-- Global inclusion `nonDiffSet F ⊆ qPiSet` for `F ∈ InTildeF0`. -/
theorem nonDiffSet_subset_qPiSet {F : ℝ → ℝ} (D : InTildeF0Data F) : nonDiffSet F ⊆ qPiSet := by
  intro x hx
  let k : ℤ := ⌊x⌋
  let x₀ : ℝ := Int.fract x
  have hx_eq : x = x₀ + k := (Int.fract_add_floor x).symm
  have hx₀_nd : x₀ ∈ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 :=
    ⟨(nonDiffSet_shift_eq_fract D.hcont D.hdeg x).mp hx,
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩⟩
  obtain ⟨j, hj⟩ := D.hnd_range.subset hx₀_nd
  rw [hx_eq, ← hj]
  exact add_rat_mem_qPiSet (D.hp_qPi j) k

private lemma boundary_affine_rat_slope {F : ℝ → ℝ} (D : InTildeF0Data F)
    {N : ℕ} {s : Fin (N + 2) → ℝ} {m : Fin (N + 1) → ℝ}
    (hs_sub : Order.IsStrictIntervalSubdivision s 0 1)
    (hs_aff : ∀ k : Fin (N + 1), m k ≠ 0 ∧
      ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ),
        hCompLift F x = hCompLift F (s k.castSucc) + m k * (x - s k.castSucc)) :
    let p1 := D.p (0 : Fin (D.K + 1)).succ
    let pK := D.p (Fin.last D.K).castSucc
    ∃ mB : ℚ,
      (∀ x ∈ Set.Icc (0 : ℝ) p1, hCompLift F x = hCompLift F 0 + (mB : ℝ) * x) ∧
      (∀ x ∈ Set.Icc pK 1, hCompLift F x = hCompLift F pK + (mB : ℝ) * (x - pK)) := by
  intro p1 pK
  have h2K := D.two_le_K
  have hp1_gt : (0 : ℝ) < p1 :=
    D.hp_sub.isIntervalSubdivision.apply_zero ▸ D.hp_sub.apply_castSucc_lt_succ 0
  have hp1_lt : p1 < 1 := by
    dsimp only [p1]
    simpa [D.hp_sub.isIntervalSubdivision.apply_last] using
      D.hp_sub.strictMono (Fin.lt_def.mpr (by simp; omega) :
        (0 : Fin (D.K + 1)).succ < Fin.last (D.K + 1))
  have hpK_gt : 0 < pK := by
    dsimp only [pK]
    have := D.hp_sub.strictMono (Fin.lt_def.mpr (by simp; omega) :
      (0 : Fin (D.K + 2)) < (Fin.last D.K).castSucc)
    rwa [D.hp_sub.isIntervalSubdivision.apply_zero] at this
  have hpK_lt : pK < 1 := by
    dsimp only [pK]
    simpa [Fin.succ_last, D.hp_sub.isIntervalSubdivision.apply_last] using
      D.hp_sub.apply_castSucc_lt_succ (Fin.last D.K)
  have hopen_L : ∀ t ∈ Set.Ioo 0 p1, DifferentiableAt ℝ (hCompLift F) t := fun t ht ↦ by
    by_contra htnd
    have htndF := D.nonDiffSet_hCompLift_subset_of_data (mem_nonDiffSet_iff.mpr htnd)
    obtain ⟨r, hr⟩ := D.hnd_range.subset ⟨htndF, ht.1.le, ht.2.le.trans hp1_lt.le⟩
    change D.p r.succ.castSucc = t at hr
    have h1 := D.hp_sub.strictMono.lt_iff_lt.mp
      (show D.p 0 < D.p r.succ.castSucc by
        rw [D.hp_sub.isIntervalSubdivision.apply_zero, hr]; exact ht.1)
    have h2 := D.hp_sub.strictMono.lt_iff_lt.mp
      (show D.p r.succ.castSucc < D.p (0 : Fin (D.K + 1)).succ by rw [hr]; exact ht.2)
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  have hopen_R : ∀ t ∈ Set.Ioo pK 1, DifferentiableAt ℝ (hCompLift F) t := fun t ht ↦ by
    by_contra htnd
    have htndF := D.nonDiffSet_hCompLift_subset_of_data (mem_nonDiffSet_iff.mpr htnd)
    obtain ⟨r, hr⟩ := D.hnd_range.subset ⟨htndF, hpK_gt.le.trans ht.1.le, ht.2.le⟩
    change D.p r.succ.castSucc = t at hr
    have h1 := D.hp_sub.strictMono.lt_iff_lt.mp
      (show D.p (Fin.last D.K).castSucc < D.p r.succ.castSucc by rw [hr]; exact ht.1)
    have h2 := D.hp_sub.strictMono.lt_iff_lt.mp
      (show D.p r.succ.castSucc < D.p (Fin.last (D.K + 1)) by
        rw [hr, D.hp_sub.isIntervalSubdivision.apply_last]; exact ht.2)
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at h1 h2
    omega
  have h0_diff : DifferentiableAt ℝ (hCompLift F) 0 := by
    by_contra hnd0
    have hndF0 := D.nonDiffSet_hCompLift_subset_of_data (mem_nonDiffSet_iff.mpr hnd0)
    obtain ⟨r, hr⟩ := D.hnd_range.subset ⟨hndF0, le_rfl, zero_le_one⟩
    change D.p r.succ.castSucc = 0 at hr
    have h1 := D.hp_sub.strictMono (Fin.lt_def.mpr (by simp) :
      (0 : Fin (D.K + 2)) < r.succ.castSucc)
    rw [D.hp_sub.isIntervalSubdivision.apply_zero, hr] at h1
    exact lt_irrefl 0 h1
  have h1_diff : DifferentiableAt ℝ (hCompLift F) 1 := by
    by_contra hnd1
    have hndF1 := D.nonDiffSet_hCompLift_subset_of_data (mem_nonDiffSet_iff.mpr hnd1)
    obtain ⟨r, hr⟩ := D.hnd_range.subset ⟨hndF1, zero_le_one, le_rfl⟩
    change D.p r.succ.castSucc = 1 at hr
    have h1 := D.hp_sub.strictMono (Fin.lt_def.mpr (by simp) :
      r.succ.castSucc < Fin.last (D.K + 1))
    rw [D.hp_sub.isIntervalSubdivision.apply_last, hr] at h1
    exact lt_irrefl 1 h1
  obtain ⟨mL, _, hmL⟩ := affine_on_interval_of_pa_local D.continuous_hCompLift_of_data
    hs_sub hs_aff le_rfl hp1_gt hp1_lt.le hopen_L
  obtain ⟨mR, _, hmR⟩ := affine_on_interval_of_pa_local D.continuous_hCompLift_of_data
    hs_sub hs_aff hpK_gt.le hpK_lt le_rfl hopen_R
  have hd0 : deriv (hCompLift F) 0 = mL := by
    have hL : HasDerivWithinAt (hCompLift F) mL (Set.Icc 0 p1) 0 :=
      (hasDerivAt_affine_local (hCompLift F 0) mL 0 0).hasDerivWithinAt.congr hmL
        (hmL 0 ⟨le_rfl, hp1_gt.le⟩)
    exact (uniqueDiffOn_Icc hp1_gt 0 ⟨le_rfl, hp1_gt.le⟩).eq_deriv _
      h0_diff.hasDerivAt.hasDerivWithinAt hL
  have hd1 : deriv (hCompLift F) 1 = mR := by
    have hR : HasDerivWithinAt (hCompLift F) mR (Set.Icc pK 1) 1 :=
      (hasDerivAt_affine_local (hCompLift F pK) mR pK 1).hasDerivWithinAt.congr hmR
        (hmR 1 ⟨hpK_lt.le, le_rfl⟩)
    exact (uniqueDiffOn_Icc hpK_lt 1 ⟨hpK_lt.le, le_rfl⟩).eq_deriv _
      h1_diff.hasDerivAt.hasDerivWithinAt hR
  have hderiv_eq : deriv (hCompLift F) 0 = deriv (hCompLift F) 1 := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ hCompLift F (t + 1) - (D.d : ℝ))
        (deriv (hCompLift F) 1) 0 := by
      have h1' : HasDerivAt (fun t : ℝ ↦ t + 1) 1 0 := (hasDerivAt_id' 0).add_const 1
      have h2' : HasDerivAt (hCompLift F) (deriv (hCompLift F) (0 + 1)) (0 + 1) := by
        simpa using h1_diff.hasDerivAt
      simpa [mul_one] using ((h2'.comp 0 h1').sub_const (D.d : ℝ))
    have hG0 : HasDerivAt (hCompLift F) (deriv (hCompLift F) 1) 0 :=
      hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [hCompLift_add_one F D.hdeg t]; ring)
    exact hG0.deriv
  have hmLR : mL = mR := hd0.symm.trans (hderiv_eq.trans hd1)
  let r0 : Fin D.K := ⟨0, by omega⟩
  let rK : Fin D.K := ⟨D.K - 1, by omega⟩
  have hr0 : D.p r0.succ.castSucc = p1 := congrArg D.p (Fin.ext (by simp [r0]))
  have hrK : D.p rK.succ.castSucc = pK := congrArg D.p (Fin.ext (by simp [rK]; omega))
  obtain ⟨qp1, hqp1⟩ := D.hCompLift_rat_of_mem_nonDiffSet (hr0 ▸ (D.hnode_nd r0).1)
  obtain ⟨qpK, hqpK⟩ := D.hCompLift_rat_of_mem_nonDiffSet (hrK ▸ (D.hnode_nd rK).1)
  obtain ⟨rdiff, hrdiff⟩ :=
    sub_mem_rat_of_mem_qPiSet (add_rat_mem_qPiSet (hr0 ▸ D.hp_qPi r0) (1 : ℚ)) (hrK ▸ D.hp_qPi rK)
  have hrdiff_real : p1 + 1 - pK = (rdiff : ℝ) := by simpa using hrdiff
  have hp1_val := hmL p1 ⟨hp1_gt.le, le_rfl⟩
  have h1_val := hmR 1 ⟨hpK_lt.le, le_rfl⟩
  have hG1 : hCompLift F 1 = hCompLift F 0 + (D.d : ℝ) := by
    simpa using hCompLift_add_one F D.hdeg 0
  have hm_eq : (qp1 : ℝ) + (D.d : ℝ) - (qpK : ℝ) = mL * (rdiff : ℝ) := by
    have h1' : hCompLift F p1 + (D.d : ℝ) - hCompLift F pK = mL * (p1 + 1 - pK) := by
      calc hCompLift F p1 + (D.d : ℝ) - hCompLift F pK
          = (hCompLift F 0 + mL * (p1 - 0)) + (D.d : ℝ) - hCompLift F pK := by rw [hp1_val]
        _ = (hCompLift F 0 + (D.d : ℝ)) + mL * p1 - hCompLift F pK := by ring
        _ = hCompLift F 1 + mL * p1 - hCompLift F pK := by rw [← hG1]
        _ = (hCompLift F pK + mR * (1 - pK)) + mL * p1 - hCompLift F pK := by rw [h1_val]
        _ = mL * (p1 + 1 - pK) := by rw [hmLR]; ring
    rw [← hqp1, ← hqpK, ← hrdiff_real, h1']
  have hrdiff_ne : rdiff ≠ 0 := by
    intro hr0'
    rw [hr0', Rat.cast_zero] at hrdiff_real
    linarith [hp1_lt, hpK_lt, hp1_gt]
  let mB : ℚ := (qp1 + D.d - qpK) / rdiff
  have hm_rat : mL = (mB : ℝ) := by
    dsimp only [mB]
    push_cast
    exact (eq_div_iff (by exact_mod_cast hrdiff_ne)).mpr hm_eq.symm
  refine ⟨mB, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [hm_rat] using hmL x hx
  · simpa [← hmLR, hm_rat] using hmR x hx

/-- Lemma 13 `(viii)`: for every `x ∈ qPiSet`, `hCompLift F x ∈ ℚ`. -/
theorem hCompLift_rat_of_mem_qPiSet {F : ℝ → ℝ} (D : InTildeF0Data F) {x : ℝ} (hx : x ∈ qPiSet) :
    ∃ q : ℚ, hCompLift F x = (q : ℝ) := by
  let k : ℤ := ⌊x⌋
  let x₀ : ℝ := Int.fract x
  have hx_eq : x = x₀ + k := (Int.fract_add_floor x).symm
  have hx₀_qPi : x₀ ∈ qPiSet := by
    dsimp only [x₀]; rw [Int.fract]; exact sub_rat_mem_qPiSet hx k
  have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg x) fun h0 ↦
      not_mem_rat_of_mem_qPiSet hx₀_qPi (0 : ℚ) (by simpa using h0.symm), Int.fract_lt_one x⟩
  have hpa := D.isPiecewiseAffineLift_hCompLift_of_data
  rw [isPiecewiseAffineLift_iff] at hpa
  obtain ⟨_, _, N, s, m, hs_sub, hs_aff⟩ := hpa
  have hrat_x0 : ∃ q₀ : ℚ, hCompLift F x₀ = (q₀ : ℝ) := by
    by_cases hnd : x₀ ∈ nonDiffSet F
    · exact D.hCompLift_rat_of_mem_nonDiffSet hnd
    · obtain ⟨j, hj, _⟩ :=
        D.hp_sub.isIntervalSubdivision.existsUnique_mem_Ico (Ioo_subset_Ico_self hx₀_Ioo)
      have hj_Ioo : x₀ ∈ Set.Ioo (D.p j.castSucc) (D.p j.succ) := by
        refine ⟨lt_of_le_of_ne hj.1 fun heq ↦ ?_, hj.2⟩
        rcases eq_or_ne j.val 0 with h0 | hpos
        · have hz : D.p j.castSucc = 0 := by
            rw [show j = 0 from Fin.ext h0, Fin.castSucc_zero,
              D.hp_sub.isIntervalSubdivision.apply_zero]
          linarith [hx₀_Ioo.1]
        · let r : Fin D.K := ⟨j.val - 1, by omega⟩
          have hr : D.p r.succ.castSucc = x₀ :=
            (congrArg D.p (Fin.ext (by simp [r]; omega))).trans heq
          exact hnd (hr ▸ (D.hnode_nd r).1)
      have hopen_diff : ∀ t ∈ Set.Ioo (D.p j.castSucc) (D.p j.succ),
          DifferentiableAt ℝ (hCompLift F) t := fun t ht ↦ by
        by_contra htnd
        have htndF := D.nonDiffSet_hCompLift_subset_of_data (mem_nonDiffSet_iff.mpr htnd)
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(D.hp_sub.isIntervalSubdivision.mem_Icc j.castSucc).1.trans ht.1.le,
           ht.2.le.trans (D.hp_sub.isIntervalSubdivision.mem_Icc j.succ).2⟩
        obtain ⟨r, hr⟩ := D.hnd_range.subset ⟨htndF, htIcc⟩
        change D.p r.succ.castSucc = t at hr
        have h1 := D.hp_sub.strictMono.lt_iff_lt.mp
          (show D.p j.castSucc < D.p r.succ.castSucc by rw [hr]; exact ht.1)
        have h2 := D.hp_sub.strictMono.lt_iff_lt.mp
          (show D.p r.succ.castSucc < D.p j.succ by rw [hr]; exact ht.2)
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
        omega
      have h2K := D.two_le_K
      by_cases hj0 : j = 0
      · subst hj0
        obtain ⟨mB, hmL, _⟩ := D.boundary_affine_rat_slope hs_sub hs_aff
        let p1 : ℝ := D.p (0 : Fin (D.K + 1)).succ
        let r0 : Fin D.K := ⟨0, by omega⟩
        have hr0 : D.p r0.succ.castSucc = p1 := congrArg D.p (Fin.ext (by simp [r0]))
        obtain ⟨qp1, hqp1⟩ := D.hCompLift_rat_of_mem_nonDiffSet (hr0 ▸ (D.hnode_nd r0).1)
        obtain ⟨rx, hrx⟩ := sub_mem_rat_of_mem_qPiSet hx₀_qPi (hr0 ▸ D.hp_qPi r0)
        have hp1_lt0 : 0 < p1 :=
          D.hp_sub.isIntervalSubdivision.apply_zero ▸ D.hp_sub.apply_castSucc_lt_succ 0
        have hp1_val := hmL p1 ⟨hp1_lt0.le, le_rfl⟩
        have hx0_le : x₀ ≤ p1 := by dsimp only [p1]; exact hj_Ioo.2.le
        have hx0_val := hmL x₀ ⟨hx₀_Ioo.1.le, hx0_le⟩
        refine ⟨qp1 + mB * rx, ?_⟩
        have heq : hCompLift F x₀ = hCompLift F p1 + (mB : ℝ) * (x₀ - p1) := by linarith
        rw [heq, hqp1, hrx]
        push_cast; ring
      · by_cases hjK : j = Fin.last D.K
        · subst hjK
          obtain ⟨mB, _, hmR⟩ := D.boundary_affine_rat_slope hs_sub hs_aff
          let pK : ℝ := D.p (Fin.last D.K).castSucc
          let rK : Fin D.K := ⟨D.K - 1, by omega⟩
          have hrK : D.p rK.succ.castSucc = pK :=
            congrArg D.p (Fin.ext (by simp [rK]; omega))
          obtain ⟨qpK, hqpK⟩ := D.hCompLift_rat_of_mem_nonDiffSet (hrK ▸ (D.hnode_nd rK).1)
          obtain ⟨rx, hrx⟩ := sub_mem_rat_of_mem_qPiSet hx₀_qPi (hrK ▸ D.hp_qPi rK)
          have hx0_val := hmR x₀ ⟨hj_Ioo.1.le,
            (by simpa [Fin.succ_last, D.hp_sub.isIntervalSubdivision.apply_last] using hj_Ioo.2.le)⟩
          refine ⟨qpK + mB * rx, ?_⟩
          rw [hx0_val, hqpK, hrx]
          push_cast; ring
        · have hkpos : 0 < j.val := Fin.pos_of_ne_zero hj0
          have hklt : j.val < D.K := Fin.val_lt_last hjK
          let r0 : Fin D.K := ⟨j.val - 1, by omega⟩
          let r1 : Fin D.K := ⟨j.val, hklt⟩
          have hr0_eq : D.p r0.succ.castSucc = D.p j.castSucc :=
            congrArg D.p (Fin.ext (by simp [r0]; omega))
          have hr1_eq : D.p r1.succ.castSucc = D.p j.succ := congrArg D.p (Fin.ext (by simp [r1]))
          have hq1 := hr0_eq ▸ D.hp_qPi r0
          have hq2 := hr1_eq ▸ D.hp_qPi r1
          obtain ⟨qa, hqa⟩ := D.hCompLift_rat_of_mem_nonDiffSet (hr0_eq ▸ (D.hnode_nd r0).1)
          obtain ⟨qb, hqb⟩ := D.hCompLift_rat_of_mem_nonDiffSet (hr1_eq ▸ (D.hnode_nd r1).1)
          obtain ⟨rd, hrd⟩ := sub_mem_rat_of_mem_qPiSet hq2 hq1
          obtain ⟨rx, hrx⟩ := sub_mem_rat_of_mem_qPiSet hx₀_qPi hq1
          obtain ⟨mj, _, hmj⟩ := affine_on_interval_of_pa_local D.continuous_hCompLift_of_data
            hs_sub hs_aff (D.hp_sub.isIntervalSubdivision.mem_Icc j.castSucc).1
            (D.hp_sub.apply_castSucc_lt_succ j)
            (D.hp_sub.isIntervalSubdivision.mem_Icc j.succ).2 hopen_diff
          have hGb := hmj (D.p j.succ) ⟨(D.hp_sub.apply_castSucc_lt_succ j).le, le_rfl⟩
          have hm_eq : (qb : ℝ) - (qa : ℝ) = mj * (rd : ℝ) := by
            rw [← hqb, ← hqa, ← hrd, hGb]; ring
          have hrd_ne : rd ≠ 0 := by
            intro hr0; rw [hr0, Rat.cast_zero] at hrd
            linarith [D.hp_sub.apply_castSucc_lt_succ j]
          have hm_rat : mj = (((qb - qa) / rd : ℚ) : ℝ) := by
            push_cast
            exact (eq_div_iff (by exact_mod_cast hrd_ne)).mpr hm_eq.symm
          have hGx0 := hmj x₀ (Ioo_subset_Icc_self hj_Ioo)
          refine ⟨qa + ((qb - qa) / rd) * rx, ?_⟩
          rw [hGx0, hqa, hm_rat, hrx]
          push_cast; ring
  obtain ⟨q₀, hq₀⟩ := hrat_x0
  have hperG := (isCircleMapLift_liftToCircle D.continuous_hCompLift_of_data
    (hCompLift_add_one F D.hdeg)).map_add_int_eq_add_mul_degree x₀ k
  rw [← hx_eq, ← eq_circleLiftDegree_of_map_add_one (hCompLift_add_one F D.hdeg)] at hperG
  refine ⟨q₀ + k * D.d, ?_⟩
  rw [hperG, hq₀]
  push_cast; ring

/-- Lemma 13 `(vi)` (disjointness): `hCompLift F '' nonDiffSet (hCompLift F)` is disjoint
from `nonDiffSet (hCompLift F)`. -/
theorem hCompLift_image_nonDiffSet_disjoint_of_data {F : ℝ → ℝ} (D : InTildeF0Data F) :
    Disjoint (hCompLift F '' nonDiffSet (hCompLift F)) (nonDiffSet (hCompLift F)) := by
  rw [Set.disjoint_left]
  rintro y ⟨x, hx, rfl⟩ hy
  obtain ⟨q, hq⟩ := D.hCompLift_rat_of_mem_nonDiffSet (D.nonDiffSet_hCompLift_subset_of_data hx)
  exact not_mem_rat_of_mem_qPiSet
    (D.nonDiffSet_subset_qPiSet (D.nonDiffSet_hCompLift_subset_of_data hy)) q hq

/-- Lemma 13 `(vii)`: on `UnitAddCircle`, the circle map induced by `hCompLift F` maps
`((↑) '' nonDiffSet (hCompLift F))` disjointly from itself. -/
theorem circle_image_nonDiffSet_disjoint_of_data {F : ℝ → ℝ} (D : InTildeF0Data F) :
    Disjoint (liftToCircle (hCompLift F) '' (((↑) : ℝ → UnitAddCircle) '' nonDiffSet (hCompLift F)))
      (((↑) : ℝ → UnitAddCircle) '' nonDiffSet (hCompLift F)) := by
  rw [Set.disjoint_left]
  rintro z ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, hyz⟩
  obtain ⟨q, hq⟩ := D.hCompLift_rat_of_mem_nonDiffSet (D.nonDiffSet_hCompLift_subset_of_data hx)
  have hy_qPi := D.nonDiffSet_subset_qPiSet (D.nonDiffSet_hCompLift_subset_of_data hy)
  rw [liftToCircle_coe (hCompLift F) D.d (hCompLift_add_one F D.hdeg), hq] at hyz
  exact disjoint_coe_qPiSet_rat hy_qPi q hyz

end InTildeF0Data

section InTildeF0Lemma31Part2API

/-- Lemma 13 `(v)`: `nonDiffSet (hCompLift F) ⊆ nonDiffSet F` (and hence `⊆ qPiSet`). -/
theorem InTildeF0.nonDiffSet_hCompLift_subset {F : ℝ → ℝ} (hF : InTildeF0 F) :
    nonDiffSet (hCompLift F) ⊆ nonDiffSet F ∧ nonDiffSet F ⊆ qPiSet :=
  ⟨hF.data.nonDiffSet_hCompLift_subset_of_data, hF.data.nonDiffSet_subset_qPiSet⟩

/-- Lemma 13 `(vi)` (rationality): `hCompLift F` maps `nonDiffSet F` into `ℚ`. -/
theorem InTildeF0.hCompLift_rat_of_mem_nonDiffSet {F : ℝ → ℝ} (hF : InTildeF0 F) {x : ℝ}
    (hx : x ∈ nonDiffSet F) : ∃ q : ℚ, hCompLift F x = (q : ℝ) :=
  hF.data.hCompLift_rat_of_mem_nonDiffSet hx

/-- Lemma 13 `(vi)` (disjointness): `hCompLift F '' nonDiffSet (hCompLift F)` is disjoint
from `nonDiffSet (hCompLift F)`. -/
theorem InTildeF0.hCompLift_image_nonDiffSet_disjoint {F : ℝ → ℝ} (hF : InTildeF0 F) :
    Disjoint (hCompLift F '' nonDiffSet (hCompLift F)) (nonDiffSet (hCompLift F)) :=
  hF.data.hCompLift_image_nonDiffSet_disjoint_of_data

/-- Lemma 13 `(vii)`: the circle map induced by `hCompLift F` maps `((↑) '' nonDiffSet
(hCompLift F))` disjointly from itself. -/
theorem InTildeF0.circle_image_nonDiffSet_disjoint {F : ℝ → ℝ} (hF : InTildeF0 F) :
    Disjoint (liftToCircle (hCompLift F) '' (((↑) : ℝ → UnitAddCircle) '' nonDiffSet (hCompLift F)))
      (((↑) : ℝ → UnitAddCircle) '' nonDiffSet (hCompLift F)) :=
  hF.data.circle_image_nonDiffSet_disjoint_of_data

/-- Lemma 13 `(viii)`: for every `x ∈ qPiSet`, `hCompLift F x ∈ ℚ`. -/
theorem InTildeF0.hCompLift_rat_of_mem_qPiSet {F : ℝ → ℝ} (hF : InTildeF0 F) {x : ℝ}
    (hx : x ∈ qPiSet) : ∃ q : ℚ, hCompLift F x = (q : ℝ) :=
  hF.data.hCompLift_rat_of_mem_qPiSet hx

end InTildeF0Lemma31Part2API

end Papers.arxiv_2104_03999
