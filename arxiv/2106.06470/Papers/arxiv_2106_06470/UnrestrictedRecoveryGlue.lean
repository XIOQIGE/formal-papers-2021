module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.UnrestrictedRecoveryWindows

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partition-Glued Recovery Energy Estimate and Piecewise Helper (`arXiv:2106.06470v2`)

Global nonlocal cohesive energy upper bound across partition jump windows
(`global_nonlocal_cohesive_le`) and standalone piecewise evaluation of the glued target
function `gluedUTil` across good and escaped subintervals (`gluedUTil_eq`), isolated for
`Corollary 6.5` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».global_nonlocal_cohesive_le`: global nonlocal cohesive energy
  estimate across `P.subinterval i \ M_win` and `M_win`.
- `Papers.«arxiv-2106.06470».gluedG'`, `gluedGFun`, `gluedCVal`, `gluedSubJumpSum`,
  `gluedJumpInt`, `gluedJumpFn`, `gluedUTil`, `gluedG'_integrableOn`, `gluedUTil_eq`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:upper-limit`, Corollary 6.5 (`main.tex:1515–1549`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Global nonlocal cohesive energy estimate across partition windows -/

/-- Global nonlocal cohesive energy upper bound for the partition-glued ramp-smeared density
`g_ε` across good subintervals and jump smearing windows `M_win`. -/
theorem global_nonlocal_cohesive_le {a b c₀ ε : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    (P : IntervalPartition a b) (goodIdx : Finset (Fin P.m))
    (FSub : Fin P.m → Finset ℝ) (gHat : Fin P.m → ℝ → ℝ)
    (hgHat : ∀ i ∈ goodIdx, IntegrableOn (gHat i) (P.subinterval i) volume)
    (uTil : ℝ → ℝ) (φ : Fin P.m → ℝ → ℝ) (c : Fin P.m → ℝ → ℝ) (M : Fin P.m → ℝ)
    (J_all : Finset ℝ) (hsep : IsJumpSeparated J_all a b ε)
    (hJ_eq : J_all =
      ((Finset.univ.filter fun i : Fin P.m ↦ 0 < i.1).image fun i ↦ P.pts i.castSucc) ∪
        goodIdx.biUnion FSub)
    (hwin_sub : ∀ i ∈ goodIdx, ∀ y ∈ FSub i,
      P.pts i.castSucc < y - ε ^ 2 - 2 * ε ∧ y + ε ^ 2 + 2 * ε < P.pts i.succ)
    (hφ_c1 : ∀ i ∈ goodIdx, ContDiff ℝ 1 (φ i))
    (hM : ∀ i ∈ goodIdx, ∀ x ∈ Icc (P.pts i.castSucc) (P.pts i.succ), |deriv (φ i) x| ≤ M i)
    (huTil_eq : ∀ i ∈ goodIdx, ∀ x ∈ P.subinterval i, uTil x = φ i x + stepSum (FSub i) (c i) x) :
    let G_glob : ℝ → ℝ := fun x ↦ ∑ i ∈ goodIdx, (P.subinterval i).indicator (gHat i) x
    let g_ε : ℝ → ℝ := fun x ↦ (Ioo a b \ sbvJumpUnion J_all ε).indicator G_glob x +
      ∑ y ∈ J_all, (innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) x
    ε⁻¹ * (∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε g_ε x)) ≤
      (∑ i ∈ goodIdx, c₀ * ∫ x in P.subinterval i,
        nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) ε (gHat i) x) +
      (∑ i ∈ goodIdx, ∑ y ∈ FSub i, 2 * (ε + 1) *
        (cohesiveF c₀ (|c i y| / 2) + c₀ * M i * (ε ^ 2 + 2 * ε))) +
      2 * (ε + 1) * c₀ * ((P.m : ℝ) - 1) := by
  classical
  dsimp only
  let intIdx : Finset (Fin P.m) := Finset.univ.filter fun i : Fin P.m ↦ 0 < i.1
  let J_int : Finset ℝ := intIdx.image fun i ↦ P.pts i.castSucc
  let G_glob : ℝ → ℝ := fun x ↦ ∑ i ∈ goodIdx, (P.subinterval i).indicator (gHat i) x
  let g_ε : ℝ → ℝ := fun x ↦ (Ioo a b \ sbvJumpUnion J_all ε).indicator G_glob x +
    ∑ y ∈ J_all, (innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) x
  have hε : 0 < ε := hsep.1
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hG_int : Integrable G_glob volume := integrable_sum_finset goodIdx fun i hi ↦
    (integrable_indicator_iff measurableSet_Ioo).mpr (hgHat i hi)
  have hg_ε_int : IntegrableOn g_ε (Ioo a b) volume :=
    (((integrable_indicator_iff (measurableSet_Ioo.diff
      (Finset.measurableSet_biUnion J_all fun _ _ ↦ measurableSet_Ioo))).mpr
        hG_int.integrableOn).add
      (integrable_sum_finset J_all fun y _ ↦ (integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)))).integrableOn
  let M_win : Set ℝ := ⋃ y ∈ J_all, midWin ε y
  have hM_meas : MeasurableSet M_win :=
    Finset.measurableSet_biUnion J_all fun _ _ ↦ measurableSet_Ioo
  have hM_sub : M_win ⊆ Ioo a b := by
    intro x hx; obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact ⟨(hsep.2.1 y hy).1.trans (by linarith [hxy.1]),
      (by linarith [hxy.2] : x < _).trans (hsep.2.1 y hy).2⟩
  let hfun : ℝ → ℝ := fun x ↦ cohesiveF c₀ (ε * nonlocalAvg a b ε g_ε x)
  have hh_int : IntegrableOn hfun (Ioo a b) volume := by
    refine Integrable.mono'
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (C := c₀))
      ((continuous_cohesiveF c₀).measurable.comp
        (measurable_const.mul (measurable_nonlocalAvg hg_ε_int))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (cohesiveF_nonneg hc₀ (mul_nonneg hε.le (nonlocalAvg_nonneg a b ε g_ε x)))]
    exact cohesiveF_le_const hc₀ _
  have hsplit : ∫ x in Ioo a b, hfun x = (∫ x in Ioo a b \ M_win, hfun x) +
      ∫ x in M_win, hfun x := by
    rw [← setIntegral_union disjoint_sdiff_self_left hM_meas
      (hh_int.mono_set sdiff_subset) (hh_int.mono_set hM_sub), sdiff_union_of_subset hM_sub]
  have hJ_int_mem : ∀ i ∈ intIdx, P.pts i.castSucc ∈ J_all := fun i hi ↦
    hJ_eq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  have hout_bound : ∫ x in Ioo a b \ M_win, hfun x ≤
      ε * ∑ i ∈ goodIdx, c₀ * ∫ x in P.subinterval i,
        nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) ε (gHat i) x := by
    have hae_sdiff : Ioo a b \ M_win =ᵐ[volume]
        ⋃ i ∈ (Finset.univ : Finset (Fin P.m)), (P.subinterval i \ M_win) := by
      have hcov : ⋃ i ∈ (Finset.univ : Finset (Fin P.m)), (P.subinterval i \ M_win) =
          (Ioo a b \ P.interiorPts) \ M_win := by
        simp only [Finset.mem_univ, iUnion_true, ← iUnion_sdiff, ← P.sdiff_interiorPts_eq_iUnion]
      rw [hcov]
      refine eventuallyEqSet_iff.mpr (measure_mono_null (fun x hx ↦ by_contra fun hnP ↦
        hx ⟨fun h ↦ ⟨⟨h.1, hnP⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩) P.volume_interiorPts)
    have hdisj_sdiff : ((Finset.univ : Finset (Fin P.m)) : Set (Fin P.m)).PairwiseDisjoint
        (fun i ↦ P.subinterval i \ M_win) :=
      fun _ _ _ _ hne ↦ (P.pairwise_disjoint_subinterval hne).mono sdiff_subset sdiff_subset
    have hm_sdiff : ∀ i ∈ (Finset.univ : Finset (Fin P.m)),
        MeasurableSet (P.subinterval i \ M_win) := fun _ _ ↦ measurableSet_Ioo.diff hM_meas
    rw [setIntegral_congr_set hae_sdiff,
      integral_biUnion_finset Finset.univ hm_sdiff hdisj_sdiff
        (fun i _ ↦ hh_int.mono_set (sdiff_subset.trans (P.subinterval_props i).2)),
      Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ goodIdx)]
    have hw_sub_fn (i : Fin P.m) (x : ℝ) (hx : x ∈ P.subinterval i \ M_win) :
        nonlocalWindow a b ε x ⊆ P.subinterval i := fun t ht ↦ by
      obtain ⟨⟨htx1, htx2⟩, hta, htb⟩ := ht
      have hl : P.pts i.castSucc < t := by
        by_cases hi0 : i.1 = 0
        · rw [show i.castSucc = 0 from Fin.ext hi0, P.pts_zero]; exact hta
        · have hmem : P.pts i.castSucc ∈ J_all :=
            hJ_int_mem i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hi0⟩)
          have hnot : x ∉ midWin ε (P.pts i.castSucc) := fun hm ↦ hx.2 (mem_biUnion hmem hm)
          have hle : P.pts i.castSucc + ε ^ 2 + ε ≤ x :=
            by_contra fun hlt ↦ hnot ⟨by linarith [hx.1.1], not_le.mp hlt⟩
          linarith [hε2]
      have hr : t < P.pts i.succ := by
        by_cases him : i.1 + 1 = P.m
        · rw [show i.succ = Fin.last P.m from Fin.ext him, P.pts_last]; exact htb
        · have hlt_m : i.1 + 1 < P.m := lt_of_le_of_ne i.2 him
          let j : Fin P.m := ⟨i.1 + 1, hlt_m⟩
          have hmem : P.pts i.succ ∈ J_all := by
            rw [show P.pts i.succ = P.pts j.castSucc from congrArg P.pts (Fin.ext rfl)]
            exact hJ_int_mem j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩)
          have hnot : x ∉ midWin ε (P.pts i.succ) := fun hm ↦ hx.2 (mem_biUnion hmem hm)
          have hle : x ≤ P.pts i.succ - ε ^ 2 - ε :=
            by_contra fun hlt ↦ hnot ⟨not_le.mp hlt, by linarith [hx.1.2]⟩
          linarith [hε2]
      exact ⟨hl, hr⟩
    have hbad0 : ∑ i ∈ Finset.univ.filter (· ∉ goodIdx),
        ∫ x in P.subinterval i \ M_win, hfun x = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hi_not : i ∉ goodIdx := (Finset.mem_filter.mp hi).2
      have hnavg0 : nonlocalAvg a b ε g_ε x = 0 := by
        rw [nonlocalAvg_def]
        have hz : ∫ t in nonlocalWindow a b ε x, |g_ε t| = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
            have ht_sub := hw_sub_fn i x hx ht
            have htx : t ∈ Ioo (x - ε) (x + ε) := (nonlocalWindow_def a b ε x ▸ ht).1
            have hsum0 : ∑ y ∈ J_all, (innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) t = 0 :=
              Finset.sum_eq_zero fun y hy ↦ indicator_of_notMem (fun hm ↦ hx.2 (mem_biUnion hy
                ⟨by linarith [hm.1, htx.2], by linarith [hm.2, htx.1]⟩)) _
            have hG0 : G_glob t = 0 := Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem
              (fun htj ↦ Set.disjoint_left.mp (P.pairwise_disjoint_subinterval
                (fun heq ↦ hi_not (by subst heq; exact hj))) ht_sub htj) _
            dsimp only [g_ε]; rw [hsum0, add_zero, indicator_apply]
            split_ifs <;> simp [hG0]
        rw [hz, mul_zero]
      dsimp only [hfun]; rw [hnavg0, mul_zero, cohesiveF_zero]
    rw [hbad0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    let a_i := P.pts i.castSucc; let b_i := P.pts i.succ
    have hnavg_int : IntegrableOn (nonlocalAvg a_i b_i ε (gHat i)) (P.subinterval i) volume :=
      ((continuousOn_nonlocalAvg (P.subinterval_props i).1 hε (hgHat i hi)).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hpt_good : ∀ x ∈ P.subinterval i \ M_win,
        hfun x ≤ ε * (c₀ * nonlocalAvg a_i b_i ε (gHat i) x) := fun x hx ↦ by
      have hw_eq : nonlocalWindow a b ε x = nonlocalWindow a_i b_i ε x := by
        rw [nonlocalWindow_def, nonlocalWindow_def, ← P.subinterval_def i]
        ext t; exact ⟨fun ht ↦ ⟨ht.1, hw_sub_fn i x hx ht⟩,
          fun ht ↦ ⟨ht.1, (P.subinterval_props i).2 ht.2⟩⟩
      have havg_le : nonlocalAvg a b ε g_ε x ≤ nonlocalAvg a_i b_i ε (gHat i) x := by
        rw [nonlocalAvg_def, nonlocalAvg_def, hw_eq]
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
          (IntegrableOn.mono_set hg_ε_int.abs
            (hw_eq ▸ nonlocalWindow_def a b ε x ▸ inter_subset_right))
          (IntegrableOn.mono_set (hgHat i hi).abs
            (nonlocalWindow_def a_i b_i ε x ▸ inter_subset_right))
          (nonlocalWindow_eq_Ioo a_i b_i ε x ▸ measurableSet_Ioo) fun t ht ↦ ?_)
          (inv_nonneg.mpr measureReal_nonneg)
        have htx : t ∈ Ioo (x - ε) (x + ε) := (nonlocalWindow_def a_i b_i ε x ▸ ht).1
        have hti : t ∈ P.subinterval i := (nonlocalWindow_def a_i b_i ε x ▸ ht).2
        have hsum0 : ∑ y ∈ J_all, (innerWin ε y).indicator (fun _ ↦ rampSlope uTil ε y) t = 0 :=
          Finset.sum_eq_zero fun y hy ↦ indicator_of_notMem (fun hm ↦ hx.2 (mem_biUnion hy
            ⟨by linarith [hm.1, htx.2], by linarith [hm.2, htx.1]⟩)) _
        have hG_eq : G_glob t = gHat i t := by
          dsimp only [G_glob]
          rw [Finset.sum_eq_single i (fun j _ hne ↦ indicator_of_notMem
              (fun htj ↦ Set.disjoint_left.mp (P.pairwise_disjoint_subinterval hne) htj hti) _)
            (fun hm ↦ (hm hi).elim), indicator_of_mem hti]
        dsimp only [g_ε]; rw [hsum0, add_zero]
        by_cases htm : t ∈ Ioo a b \ sbvJumpUnion J_all ε
        · rw [indicator_of_mem htm, hG_eq]
        · rw [indicator_of_notMem htm, abs_zero]; exact abs_nonneg _
      exact ((monotone_cohesiveF hc₀ (mul_le_mul_of_nonneg_left havg_le hε.le)).trans
        (cohesiveF_le_mul hc₀ _)).trans_eq (by ring)
    have h1 := setIntegral_mono_on (hh_int.mono_set (sdiff_subset.trans (P.subinterval_props i).2))
      (IntegrableOn.mono_set ((hnavg_int.const_mul c₀).const_mul ε) sdiff_subset)
      (measurableSet_Ioo.diff hM_meas) hpt_good
    have h2 := setIntegral_mono_set ((hnavg_int.const_mul c₀).const_mul ε)
      (ae_of_all _ fun x ↦ mul_nonneg hε.le (mul_nonneg hc₀ (nonlocalAvg_nonneg a_i b_i ε _ x)))
      (Eventually.of_forall (sdiff_subset (s := P.subinterval i) (t := M_win)))
    exact (h1.trans h2).trans_eq (by
      rw [integral_const_mul, integral_const_mul, P.subinterval_def i])
  have hmid_bound : ∫ x in M_win, hfun x ≤
      ε * ((∑ i ∈ goodIdx, ∑ y ∈ FSub i, 2 * (ε + 1) *
          (cohesiveF c₀ (|c i y| / 2) + c₀ * M i * (ε ^ 2 + 2 * ε))) +
        2 * (ε + 1) * c₀ * ((P.m : ℝ) - 1)) := by
    rw [integral_biUnion_finset J_all (fun _ _ ↦ measurableSet_Ioo) hsep.pairwiseDisjoint_midWin
      (fun y hy ↦ hh_int.mono_set (fun z hz ↦ hM_sub (mem_biUnion hy hz)))]
    let I_mid : ℝ → ℝ := fun y ↦ ∫ x in midWin ε y, hfun x
    have hI_nn (y : ℝ) : 0 ≤ I_mid y :=
      setIntegral_nonneg measurableSet_Ioo fun x _ ↦
        cohesiveF_nonneg hc₀ (mul_nonneg hε.le (nonlocalAvg_nonneg a b ε g_ε x))
    have hJ_split : ∑ y ∈ J_all, I_mid y ≤
        (∑ y ∈ J_int, I_mid y) + ∑ i ∈ goodIdx, ∑ y ∈ FSub i, I_mid y := by
      have hu : ∑ y ∈ J_int ∪ goodIdx.biUnion FSub, I_mid y ≤
          (∑ y ∈ J_int, I_mid y) + ∑ y ∈ goodIdx.biUnion FSub, I_mid y := by
        have h := Finset.sum_union_inter (s₁ := J_int) (s₂ := goodIdx.biUnion FSub) (f := I_mid)
        linarith [Finset.sum_nonneg (s := J_int ∩ goodIdx.biUnion FSub) fun y _ ↦ hI_nn y]
      have hbi : ∀ S : Finset (Fin P.m),
          ∑ y ∈ S.biUnion FSub, I_mid y ≤ ∑ i ∈ S, ∑ y ∈ FSub i, I_mid y :=
        Finset.induction (by simp) fun i S hi ih ↦ by
          rw [Finset.biUnion_insert, Finset.sum_insert hi]
          have hu' := Finset.sum_union_inter (s₁ := FSub i) (s₂ := S.biUnion FSub) (f := I_mid)
          have hnn : 0 ≤ ∑ y ∈ FSub i ∩ S.biUnion FSub, I_mid y :=
            Finset.sum_nonneg fun y _ ↦ hI_nn y
          linarith
      exact (hJ_eq ▸ hu).trans (add_le_add le_rfl (hbi goodIdx))
    have hint_bd : ∑ y ∈ J_int, I_mid y ≤ ε * (2 * (ε + 1) * c₀ * ((P.m : ℝ) - 1)) := by
      have hpt_int (y : ℝ) (hy : y ∈ J_int) : I_mid y ≤ ε * (2 * (ε + 1) * c₀) :=
        (setIntegral_mono_on
          (hh_int.mono_set fun z hz ↦ hM_sub (mem_biUnion (hJ_eq ▸ Finset.mem_union_left _ hy) hz))
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo fun x _ ↦ cohesiveF_le_const hc₀ _).trans_eq (by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring)
      have hcard_le : (J_int.card : ℝ) ≤ (P.m : ℝ) - 1 := by
        have hint_eq : intIdx = Finset.univ.erase ⟨0, P.one_le_m hab⟩ := by
          ext i; simp only [intIdx, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase,
            true_and, ne_eq, Fin.ext_iff, Nat.pos_iff_ne_zero, and_true]
        have hc1 : intIdx.card = P.m - 1 := by
          rw [hint_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        have hc2 : (J_int.card : ℝ) ≤ (intIdx.card : ℝ) := by
          exact_mod_cast Finset.card_image_le
        rw [hc1, Nat.cast_sub (P.one_le_m hab), Nat.cast_one] at hc2
        exact hc2
      calc ∑ y ∈ J_int, I_mid y ≤ ∑ _ ∈ J_int, ε * (2 * (ε + 1) * c₀) :=
            Finset.sum_le_sum hpt_int
        _ = (J_int.card : ℝ) * (ε * (2 * (ε + 1) * c₀)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((P.m : ℝ) - 1) * (ε * (2 * (ε + 1) * c₀)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = ε * (2 * (ε + 1) * c₀ * ((P.m : ℝ) - 1)) := by ring
    have hgood_bd : ∑ i ∈ goodIdx, ∑ y ∈ FSub i, I_mid y ≤
        ε * ∑ i ∈ goodIdx, ∑ y ∈ FSub i, 2 * (ε + 1) *
          (cohesiveF c₀ (|c i y| / 2) + c₀ * M i * (ε ^ 2 + 2 * ε)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y hy ↦ ?_
      have hyJ : y ∈ J_all := hJ_eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hy⟩)
      let B_y := cohesiveF c₀ (|c i y| / 2) + c₀ * M i * (ε ^ 2 + 2 * ε)
      have hpt_y : ∀ x ∈ midWin ε y, hfun x ≤ B_y := fun x hx ↦ by
        have hx_in : x ∈ Ioo (a + ε) (b - ε) :=
          ⟨by linarith [(hsep.2.1 y hyJ).1, hx.1], by linarith [(hsep.2.1 y hyJ).2, hx.2]⟩
        have hwin_sub_y : Ioo (x - ε) (x + ε) ⊆ outerWin ε y := fun t ht ↦
          ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
        have hout_ioo : outerWin ε y ⊆ Ioo a b := fun t ht ↦
          ⟨(hsep.2.1 y hyJ).1.trans ht.1, ht.2.trans (hsep.2.1 y hyJ).2⟩
        have hg_on_out : ∀ t ∈ outerWin ε y,
            |g_ε t| = (innerWin ε y).indicator (fun _ ↦ |rampSlope uTil ε y|) t := fun t ht ↦ by
          have htU : t ∈ sbvJumpUnion J_all ε := mem_biUnion hyJ ht
          dsimp only [g_ε]
          rw [indicator_of_notMem (fun h : t ∈ Ioo a b \ sbvJumpUnion J_all ε ↦ h.2 htU), zero_add,
            Finset.sum_eq_single y (fun z hz hne ↦ indicator_of_notMem (fun hm ↦
              Set.disjoint_left.mp (hsep.pairwiseDisjoint_outerWin hyJ hz (Ne.symm hne)) ht
                ⟨by linarith [hm.1], by linarith [hm.2]⟩) _) (fun h ↦ (h hyJ).elim)]
          by_cases hti : t ∈ innerWin ε y <;> simp [hti]
        have hint_out : ∫ t in outerWin ε y, |g_ε t| =
            |uTil (y + ε ^ 2 + 2 * ε) - uTil (y - ε ^ 2 - 2 * ε)| := by
          have hin_sub : innerWin ε y ⊆ outerWin ε y :=
            fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [setIntegral_congr_fun measurableSet_Ioo hg_on_out,
            setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hin_sub,
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
            show y + ε ^ 2 - (y - ε ^ 2) = 2 * ε ^ 2 by ring, rampSlope_def, abs_div,
            abs_of_pos (by positivity : (0 : ℝ) < 2 * ε ^ 2), mul_div_cancel₀ _ (by positivity)]
        have hwin_le : ∫ t in Ioo (x - ε) (x + ε), |g_ε t| ≤ ∫ t in outerWin ε y, |g_ε t| :=
          setIntegral_mono_set (IntegrableOn.mono_set hg_ε_int.abs hout_ioo)
            (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall hwin_sub_y)
        let l_y := y - ε ^ 2 - 2 * ε; let r_y := y + ε ^ 2 + 2 * ε
        have hly_sub : l_y ∈ P.subinterval i :=
          ⟨(hwin_sub i hi y hy).1, by dsimp [l_y]; linarith [(hwin_sub i hi y hy).2]⟩
        have hry_sub : r_y ∈ P.subinterval i :=
          ⟨by dsimp [r_y]; linarith [(hwin_sub i hi y hy).1], (hwin_sub i hi y hy).2⟩
        have hsep_Fi : IsJumpSeparated (FSub i) a b ε :=
          ⟨hε, fun z hz ↦ hsep.2.1 z (hJ_eq ▸ Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, hi, hz⟩)),
            fun z₁ hz₁ z₂ hz₂ hne ↦ hsep.2.2 z₁
              (hJ_eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hz₁⟩))
              z₂ (hJ_eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hz₂⟩)) hne⟩
        have hu_diff : uTil r_y - uTil l_y = (φ i r_y - φ i l_y) + c i y := by
          rw [huTil_eq i hi r_y hry_sub, huTil_eq i hi l_y hly_sub]
          linarith [stepSum_window_diff hsep_Fi (c i) hy]
        have hmvt :=
          (convex_Icc (P.pts i.castSucc) (P.pts i.succ)).norm_image_sub_le_of_norm_deriv_le
            (fun z _ ↦ (hφ_c1 i hi).differentiable one_ne_zero z)
            (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hM i hi z hz)
            (Ioo_subset_Icc_self hly_sub) (Ioo_subset_Icc_self hry_sub)
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (show 0 < r_y - l_y by dsimp [r_y, l_y]; linarith)] at hmvt
        have hdu_bd : |uTil r_y - uTil l_y| / 2 ≤
            |c i y| / 2 + M i * (ε ^ 2 + 2 * ε) := by
          have h1 : |uTil r_y - uTil l_y| ≤ |c i y| + M i * (2 * ε ^ 2 + 4 * ε) := by
            rw [hu_diff]
            have hr_eq : r_y - l_y = 2 * ε ^ 2 + 4 * ε := by dsimp [r_y, l_y]; ring
            linarith [abs_add_le (φ i r_y - φ i l_y) (c i y), hmvt, hr_eq]
          linarith
        dsimp only [hfun]; rw [nonlocalAvg_of_mem_Ioo_inner hε hx_in g_ε]
        calc cohesiveF c₀ ((1 / 2) * ∫ t in Ioo (x - ε) (x + ε), |g_ε t|)
            ≤ cohesiveF c₀ (|uTil r_y - uTil l_y| / 2) :=
              monotone_cohesiveF hc₀ (by linarith [hwin_le, hint_out])
          _ ≤ cohesiveF c₀ (|c i y| / 2 + M i * (ε ^ 2 + 2 * ε)) :=
              monotone_cohesiveF hc₀ hdu_bd
          _ ≤ cohesiveF c₀ (|c i y| / 2) + cohesiveF c₀ (M i * (ε ^ 2 + 2 * ε)) :=
              cohesiveF_add_le hc₀ (by positivity)
                (mul_nonneg ((abs_nonneg (deriv (φ i) l_y)).trans
                  (hM i hi l_y (Ioo_subset_Icc_self hly_sub))) (by positivity))
          _ ≤ B_y := (add_le_add le_rfl (cohesiveF_le_mul hc₀ _)).trans_eq
              (by dsimp only [B_y]; ring)
      calc I_mid y ≤ ∫ _ in midWin ε y, B_y :=
            setIntegral_mono_on (hh_int.mono_set (fun z hz ↦ hM_sub (mem_biUnion hyJ hz)))
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioo hpt_y
        _ = ε * (2 * (ε + 1) * B_y) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
    linarith [hJ_split, hint_bd, hgood_bd]
  calc ε⁻¹ * ∫ x in Ioo a b, hfun x
      = ε⁻¹ * ((∫ x in Ioo a b \ M_win, hfun x) + ∫ x in M_win, hfun x) := by rw [hsplit]
    _ ≤ ε⁻¹ * (ε * (∑ i ∈ goodIdx, c₀ * ∫ x in P.subinterval i,
            nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) ε (gHat i) x) +
          ε * ((∑ i ∈ goodIdx, ∑ y ∈ FSub i, 2 * (ε + 1) *
              (cohesiveF c₀ (|c i y| / 2) + c₀ * M i * (ε ^ 2 + 2 * ε))) +
            2 * (ε + 1) * c₀ * ((P.m : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left (add_le_add hout_bound hmid_bound) (inv_nonneg.mpr hε.le)
    _ = (∑ i ∈ goodIdx, c₀ * ∫ x in P.subinterval i,
            nonlocalAvg (P.pts i.castSucc) (P.pts i.succ) ε (gHat i) x) +
          (∑ i ∈ goodIdx, ∑ y ∈ FSub i, 2 * (ε + 1) *
            (cohesiveF c₀ (|c i y| / 2) + c₀ * M i * (ε ^ 2 + 2 * ε))) +
          2 * (ε + 1) * c₀ * ((P.m : ℝ) - 1) := by
        rw [← mul_add, inv_mul_cancel_left₀ hε.ne', add_assoc]

/-! ### 2. Glued target function `gluedUTil` and piecewise evaluation -/

/-- Glued `C¹` derivative on `(a, b)` over good subintervals. -/
@[expose] noncomputable def gluedG' {a b : ℝ} (P : IntervalPartition a b)
    (goodIdx : Finset (Fin P.m)) (φSub : Fin P.m → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ goodIdx, (P.subinterval i).indicator (deriv (φSub i)) x

/-- Definitional expansion of `gluedG'`. -/
theorem gluedG'_def {a b : ℝ} (P : IntervalPartition a b)
    (goodIdx : Finset (Fin P.m)) (φSub : Fin P.m → ℝ → ℝ) (x : ℝ) :
    gluedG' P goodIdx φSub x =
      ∑ i ∈ goodIdx, (P.subinterval i).indicator (deriv (φSub i)) x := by
  rw [gluedG']

/-- Primitive of `(Ioo a b).indicator (gluedG' ...)` anchored at `a`. -/
@[expose] noncomputable def gluedGFun (a b : ℝ) (P : IntervalPartition a b)
    (goodIdx : Finset (Fin P.m)) (φSub : Fin P.m → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in a..x, (Ioo a b).indicator (gluedG' P goodIdx φSub) t

/-- Subinterval offset constant matching `φSub i` on good subintervals and `± r_esc` elsewhere. -/
@[expose] noncomputable def gluedCVal {a b : ℝ} {u : L0ERealIoo a b} (rep : BVInftyRep a b u)
    (goodIdx : Finset (Fin rep.part.m)) (φSub : Fin rep.part.m → ℝ → ℝ) (r_esc : ℝ)
    (i : Fin rep.part.m) : ℝ :=
  if rep.α i = 0 then φSub i (rep.part.pts i.castSucc) -
    gluedGFun a b rep.part goodIdx φSub (rep.part.pts i.castSucc)
  else if rep.α i = ⊤ then r_esc - gluedGFun a b rep.part goodIdx φSub (rep.part.pts i.castSucc)
  else -r_esc - gluedGFun a b rep.part goodIdx φSub (rep.part.pts i.castSucc)

/-- Total interior jump mass `∑_{y ∈ FSub i} cSub i y` on good subintervals. -/
@[expose] noncomputable def gluedSubJumpSum {m : ℕ} (goodIdx : Finset (Fin m))
    (FSub : Fin m → Finset ℝ) (cSub : Fin m → ℝ → ℝ) (i : Fin m) : ℝ :=
  if i ∈ goodIdx then ∑ y ∈ FSub i, cSub i y else 0

/-- Partition-boundary jump needed to transition from subinterval `i - 1` to subinterval `i`. -/
@[expose] noncomputable def gluedJumpInt {a b : ℝ} {u : L0ERealIoo a b} (rep : BVInftyRep a b u)
    (goodIdx : Finset (Fin rep.part.m)) (FSub : Fin rep.part.m → Finset ℝ)
    (φSub : Fin rep.part.m → ℝ → ℝ) (cSub : Fin rep.part.m → ℝ → ℝ) (r_esc : ℝ)
    (i : Fin rep.part.m) : ℝ :=
  (gluedCVal rep goodIdx φSub r_esc i -
      gluedCVal rep goodIdx φSub r_esc ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩) -
    gluedSubJumpSum goodIdx FSub cSub ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩

/-- Combined jump amplitude function supported on partition interfaces and subinterval jumps. -/
@[expose] noncomputable def gluedJumpFn {a b : ℝ} {u : L0ERealIoo a b} (rep : BVInftyRep a b u)
    (goodIdx intIdx : Finset (Fin rep.part.m)) (FSub : Fin rep.part.m → Finset ℝ)
    (φSub : Fin rep.part.m → ℝ → ℝ) (cSub : Fin rep.part.m → ℝ → ℝ) (r_esc y : ℝ) : ℝ :=
  (∑ i ∈ intIdx, if y = rep.part.pts i.castSucc then
      gluedJumpInt rep goodIdx FSub φSub cSub r_esc i else 0) +
    ∑ i ∈ goodIdx, if y ∈ FSub i then cSub i y else 0

/-- Glued piecewise `SBV²`-plus-escape function `uTil` on `(a, b)`. -/
@[expose] noncomputable def gluedUTil (a b : ℝ) {u : L0ERealIoo a b} (hab : a < b)
    (rep : BVInftyRep a b u) (goodIdx intIdx : Finset (Fin rep.part.m))
    (FSub : Fin rep.part.m → Finset ℝ) (φSub : Fin rep.part.m → ℝ → ℝ)
    (cSub : Fin rep.part.m → ℝ → ℝ) (J_all : Finset ℝ) (r_esc x : ℝ) : ℝ :=
  gluedCVal rep goodIdx φSub r_esc ⟨0, rep.part.one_le_m hab⟩ +
    gluedGFun a b rep.part goodIdx φSub x +
    stepSum J_all (gluedJumpFn rep goodIdx intIdx FSub φSub cSub r_esc) x

/-- Integrability of `gluedG'` on `(a, b)` when each `φSub i` is `C¹` on good subintervals. -/
theorem gluedG'_integrableOn {a b : ℝ} (P : IntervalPartition a b)
    (goodIdx : Finset (Fin P.m)) (φSub : Fin P.m → ℝ → ℝ)
    (hφ_c1 : ∀ i ∈ goodIdx, ContDiff ℝ 1 (φSub i)) :
    IntegrableOn (gluedG' P goodIdx φSub) (Ioo a b) volume :=
  (integrable_sum_finset goodIdx fun i hi ↦ (integrable_indicator_iff measurableSet_Ioo).mpr
    ((((hφ_c1 i hi).continuous_deriv le_rfl).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self)).integrableOn

/-- Piecewise evaluation of `gluedUTil` on every subinterval `rep.part.subinterval i`. -/
theorem gluedUTil_eq {a b : ℝ} {u : L0ERealIoo a b} (hab : a < b) (rep : BVInftyRep a b u)
    (goodIdx intIdx : Finset (Fin rep.part.m))
    (hgood : goodIdx = Finset.univ.filter fun i : Fin rep.part.m ↦ rep.α i = 0)
    (hint : intIdx = Finset.univ.filter fun i : Fin rep.part.m ↦ 0 < i.1)
    (FSub : Fin rep.part.m → Finset ℝ) (φSub : Fin rep.part.m → ℝ → ℝ)
    (cSub : Fin rep.part.m → ℝ → ℝ) (J_all : Finset ℝ)
    (hJ_eq : J_all = (intIdx.image fun i ↦ rep.part.pts i.castSucc) ∪ goodIdx.biUnion FSub)
    (hF_sub : ∀ i ∈ goodIdx, ∀ y ∈ FSub i, y ∈ rep.part.subinterval i)
    (hφ_c1 : ∀ i ∈ goodIdx, ContDiff ℝ 1 (φSub i))
    (r_esc : ℝ) (i : Fin rep.part.m) {x : ℝ} (hx : x ∈ rep.part.subinterval i) :
    gluedUTil a b hab rep goodIdx intIdx FSub φSub cSub J_all r_esc x =
      if rep.α i = 0 then φSub i x + stepSum (FSub i) (cSub i) x
      else if rep.α i = ⊤ then r_esc else -r_esc := by
  classical
  let P := rep.part
  let i₀ : Fin P.m := ⟨0, P.one_le_m hab⟩
  have hG_glob_i : Integrable ((Ioo a b).indicator (gluedG' P goodIdx φSub)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (gluedG'_integrableOn P goodIdx φSub hφ_c1)
  have hG_diff : gluedGFun a b P goodIdx φSub x - gluedGFun a b P goodIdx φSub (P.pts i.castSucc) =
      if i ∈ goodIdx then φSub i x - φSub i (P.pts i.castSucc) else 0 := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (a := a) (b := P.pts i.castSucc) (c := x) hG_glob_i.intervalIntegrable
      hG_glob_i.intervalIntegrable
    have hsub_eq : gluedGFun a b P goodIdx φSub x -
        gluedGFun a b P goodIdx φSub (P.pts i.castSucc) =
        ∫ t in (P.pts i.castSucc)..x, (Ioo a b).indicator (gluedG' P goodIdx φSub) t := by
      dsimp only [gluedGFun]; linarith
    rw [hsub_eq, intervalIntegral.integral_of_le hx.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hG'_on : ∀ t ∈ Ioo (P.pts i.castSucc) x,
        (Ioo a b).indicator (gluedG' P goodIdx φSub) t =
          if i ∈ goodIdx then deriv (φSub i) t else 0 := fun t ht ↦ by
      have hti : t ∈ P.subinterval i := ⟨ht.1, ht.2.trans hx.2⟩
      rw [indicator_of_mem ((P.subinterval_props i).2 hti)]
      dsimp only [gluedG']
      by_cases hi : i ∈ goodIdx
      · rw [ite_eq_left hi, Finset.sum_eq_single i
          (fun j _ hne ↦ indicator_of_notMem
            (fun htj ↦ Set.disjoint_left.mp (P.pairwise_disjoint_subinterval hne) htj hti) _)
          (fun hm ↦ (hm hi).elim), indicator_of_mem hti]
      · rw [ite_eq_right hi]
        exact Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem
          (fun htj ↦ Set.disjoint_left.mp
            (P.pairwise_disjoint_subinterval (fun heq : j = i ↦ hi (heq ▸ hj))) htj hti) _
    rw [setIntegral_congr_fun measurableSet_Ioo hG'_on]
    split_ifs with hi
    · rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.1.le]
      exact intervalIntegral.integral_deriv_eq_sub' (φSub i) rfl
        (fun z _ ↦ (hφ_c1 i hi).differentiable one_ne_zero z)
        ((hφ_c1 i hi).continuous_deriv le_rfl).continuousOn
    · exact integral_zero _ _
  have hstep_eq : stepSum J_all (gluedJumpFn rep goodIdx intIdx FSub φSub cSub r_esc) x =
      (gluedCVal rep goodIdx φSub r_esc i - gluedCVal rep goodIdx φSub r_esc i₀) +
        (if i ∈ goodIdx then stepSum (FSub i) (cSub i) x else 0) := by
    rw [stepSum_apply]
    have hsum_split : (∑ y ∈ J_all, if y ≤ x then
          gluedJumpFn rep goodIdx intIdx FSub φSub cSub r_esc y else 0) =
        (∑ y ∈ J_all, ∑ j ∈ intIdx,
          if y = P.pts j.castSucc then
            (if y ≤ x then gluedJumpInt rep goodIdx FSub φSub cSub r_esc j else 0) else 0) +
        (∑ y ∈ J_all, ∑ j ∈ goodIdx,
          if y ∈ FSub j then (if y ≤ x then cSub j y else 0) else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [gluedJumpFn]
      by_cases hyx : y ≤ x
      · simp only [hyx, ↓reduceIte]; rfl
      · simp only [hyx, ↓reduceIte, ite_self, Finset.sum_const_zero, add_zero]
    let fC : ℕ → ℝ := fun t ↦ if ht : t < P.m then gluedCVal rep goodIdx φSub r_esc ⟨t, ht⟩ else 0
    let fJ : ℕ → ℝ := fun t ↦ if ht : t < P.m then gluedSubJumpSum goodIdx FSub cSub ⟨t, ht⟩ else 0
    have hpart1 : (∑ y ∈ J_all, ∑ j ∈ intIdx,
          if y = P.pts j.castSucc then
            (if y ≤ x then gluedJumpInt rep goodIdx FSub φSub cSub r_esc j else 0) else 0) =
        (gluedCVal rep goodIdx φSub r_esc i - gluedCVal rep goodIdx φSub r_esc i₀) -
          ∑ s ∈ Finset.range i.1, fJ s := by
      rw [Finset.sum_comm]
      have hswap : (∑ j ∈ intIdx, ∑ y ∈ J_all,
            if y = P.pts j.castSucc then
              (if y ≤ x then gluedJumpInt rep goodIdx FSub φSub cSub r_esc j else 0) else 0) =
          ∑ j ∈ intIdx,
            if P.pts j.castSucc ≤ x then gluedJumpInt rep goodIdx FSub φSub cSub r_esc j else 0 :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hm : P.pts j.castSucc ∈ J_all :=
            hJ_eq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)
          rw [Finset.sum_ite_eq' J_all (P.pts j.castSucc)
            (fun y ↦ if y ≤ x then gluedJumpInt rep goodIdx FSub φSub cSub r_esc j else 0),
            ite_eq_left hm]
      have hpts_le (j : Fin P.m) : P.pts j.castSucc ≤ x ↔ j.1 ≤ i.1 := by
        constructor
        · intro hle
          have hlt : P.pts j.castSucc < P.pts i.succ := hle.trans_lt hx.2
          have hj_lt : j.castSucc < i.succ := P.strictMono.lt_iff_lt.mp hlt
          exact Nat.le_of_lt_succ hj_lt
        · intro hle
          have hle_c : j.castSucc ≤ i.castSucc := Fin.castSucc_le_castSucc_iff.mpr hle
          exact (P.strictMono.monotone hle_c).trans hx.1.le
      have hrew : (∑ j ∈ intIdx,
            if P.pts j.castSucc ≤ x then
              gluedJumpInt rep goodIdx FSub φSub cSub r_esc j else 0) =
          ∑ j : Fin P.m,
            if 0 < j.1 ∧ j.1 ≤ i.1 then (fC j.1 - fC (j.1 - 1)) - fJ (j.1 - 1) else 0 := by
        rw [hint, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj0 : 0 < j.1
        · rw [ite_eq_left hj0]
          by_cases hji : j.1 ≤ i.1
          · rw [ite_eq_left ((hpts_le j).mpr hji), ite_eq_left ⟨hj0, hji⟩]
            dsimp only [gluedJumpInt, fC, fJ]
            have hj2 : j.1 < P.m := j.2
            have hm1 : j.1 - 1 < P.m := lt_of_le_of_lt (Nat.sub_le j.1 1) hj2
            rw [dite_eq_left hj2, dite_eq_left hm1, dite_eq_left hm1]
          · rw [ite_eq_right (fun h ↦ hji ((hpts_le j).mp h)), ite_eq_right (fun h ↦ hji h.2)]
        · rw [ite_eq_right hj0, ite_eq_right (fun h ↦ hj0 h.1)]
      rw [hswap, hrew, Fin.sum_univ_eq_sum_range
        (fun t ↦ if 0 < t ∧ t ≤ i.1 then (fC t - fC (t - 1)) - fJ (t - 1) else 0) P.m]
      have hsub_rng : (∑ t ∈ Finset.range P.m,
            if 0 < t ∧ t ≤ i.1 then (fC t - fC (t - 1)) - fJ (t - 1) else 0) =
          ∑ t ∈ Finset.range (i.1 + 1),
            if 0 < t then (fC t - fC (t - 1)) - fJ (t - 1) else 0 := by
        have hi_lt : i.1 < P.m := i.2
        rw [← Finset.sum_filter, ← Finset.sum_filter (s := Finset.range (i.1 + 1))]
        refine Finset.sum_congr (by
          ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega) fun _ _ ↦ rfl
      rw [hsub_rng, Finset.sum_range_succ']
      simp only [Nat.lt_irrefl, ↓reduceIte, add_zero, Nat.succ_pos, Nat.add_sub_cancel]
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub fC i.1]
      have hfCi : fC i.1 = gluedCVal rep goodIdx φSub r_esc i := by
        have hi2 : i.1 < P.m := i.2
        dsimp only [fC]; rw [dite_eq_left hi2]
      have hfC0 : fC 0 = gluedCVal rep goodIdx φSub r_esc i₀ := by
        have hP0 : 0 < P.m := P.one_le_m hab
        dsimp only [fC]; rw [dite_eq_left hP0]
      rw [hfCi, hfC0]
    have hpart2 : (∑ y ∈ J_all, ∑ j ∈ goodIdx,
          if y ∈ FSub j then (if y ≤ x then cSub j y else 0) else 0) =
        (∑ s ∈ Finset.range i.1, fJ s) +
          (if i ∈ goodIdx then stepSum (FSub i) (cSub i) x else 0) := by
      rw [Finset.sum_comm]
      have hswap : (∑ j ∈ goodIdx, ∑ y ∈ J_all,
            if y ∈ FSub j then (if y ≤ x then cSub j y else 0) else 0) =
          ∑ j ∈ goodIdx,
            if j.1 < i.1 then gluedSubJumpSum goodIdx FSub cSub j
            else if j = i then stepSum (FSub i) (cSub i) x else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_sub : FSub j ⊆ J_all := hJ_eq ▸ Finset.Subset.trans
          (Finset.subset_biUnion_of_mem FSub hj) Finset.subset_union_right
        have hind_eq : (∑ y ∈ J_all, if y ∈ FSub j then
              (if y ≤ x then cSub j y else 0) else 0) =
            ∑ y ∈ FSub j, if y ≤ x then cSub j y else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hj_sub]
        rw [hind_eq]
        by_cases hlt : j.1 < i.1
        · rw [ite_eq_left hlt, show gluedSubJumpSum goodIdx FSub cSub j = ∑ y ∈ FSub j, cSub j y
            from ite_eq_left hj]
          refine Finset.sum_congr rfl fun y hy ↦ ite_eq_left ?_
          have hyP := hF_sub j hj y hy
          have hle : P.pts j.succ ≤ P.pts i.castSucc :=
            P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
          exact (hyP.2.trans_le hle).le.trans hx.1.le
        · rw [ite_eq_right hlt]
          by_cases heq : j = i
          · subst heq; rw [ite_eq_left rfl, stepSum_apply]
          · rw [ite_eq_right heq]
            have hgt : i.1 < j.1 := lt_of_le_of_ne (not_lt.mp hlt)
              (fun h ↦ heq (Fin.ext h.symm))
            exact Finset.sum_eq_zero fun y hy ↦ ite_eq_right fun hyx ↦ by
              have hyP := hF_sub j hj y hy
              have hle : P.pts i.succ ≤ P.pts j.castSucc :=
                P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
              linarith [hx.2, hle, hyP.1]
      have hsplit_g : (∑ j ∈ goodIdx,
            if j.1 < i.1 then gluedSubJumpSum goodIdx FSub cSub j
            else if j = i then stepSum (FSub i) (cSub i) x else 0) =
          (∑ j ∈ goodIdx, if j.1 < i.1 then gluedSubJumpSum goodIdx FSub cSub j else 0) +
            (∑ j ∈ goodIdx, if j = i then stepSum (FSub i) (cSub i) x else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by
          by_cases hlt : j.1 < i.1
          · rw [ite_eq_left hlt, ite_eq_left hlt,
              ite_eq_right (fun h ↦ hlt.ne (congrArg Fin.val h)), add_zero]
          · rw [ite_eq_right hlt, ite_eq_right hlt, zero_add]
      have hleft : (∑ j ∈ goodIdx,
            if j.1 < i.1 then gluedSubJumpSum goodIdx FSub cSub j else 0) =
          ∑ s ∈ Finset.range i.1, fJ s := by
        have hcongr_j : (∑ j ∈ goodIdx,
              if j.1 < i.1 then gluedSubJumpSum goodIdx FSub cSub j else 0) =
            ∑ j ∈ goodIdx, if j.1 < i.1 then fJ j.1 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hlt : j.1 < i.1
          · have hj2 : j.1 < P.m := j.2
            rw [ite_eq_left hlt, ite_eq_left hlt]
            change gluedSubJumpSum goodIdx FSub cSub j = fJ j.1
            dsimp only [fJ]; rw [dite_eq_left hj2]
          · rw [ite_eq_right hlt, ite_eq_right hlt]
        have hall : (∑ j ∈ goodIdx, if j.1 < i.1 then fJ j.1 else 0) =
            ∑ j : Fin P.m, if j.1 < i.1 then fJ j.1 else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ goodIdx)]
          intro j _ hj_not
          by_cases hlt : j.1 < i.1
          · have hj2 : j.1 < P.m := j.2
            rw [ite_eq_left hlt]; dsimp only [fJ, gluedSubJumpSum]
            rw [dite_eq_left hj2, ite_eq_right hj_not]
          · exact ite_eq_right hlt
        rw [hcongr_j, hall, Fin.sum_univ_eq_sum_range (fun t ↦ if t < i.1 then fJ t else 0) P.m,
          ← Finset.sum_filter]
        have heq_f : Finset.filter (· < i.1) (Finset.range P.m) = Finset.range i.1 := by
          have hi_lt : i.1 < P.m := i.2
          ext s; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨fun h ↦ h.2, fun h ↦
            ⟨h.trans hi_lt, h⟩⟩
        rw [heq_f]
      have hright : (∑ j ∈ goodIdx, if j = i then stepSum (FSub i) (cSub i) x else 0) =
          if i ∈ goodIdx then stepSum (FSub i) (cSub i) x else 0 := by
        by_cases hi : i ∈ goodIdx
        · rw [ite_eq_left hi, Finset.sum_ite_eq' goodIdx i, ite_eq_left hi]
        · rw [ite_eq_right hi, Finset.sum_ite_eq' goodIdx i, ite_eq_right hi]
      rw [hswap, hsplit_g, hleft, hright]
    rw [hsum_split, hpart1, hpart2]; ring
  dsimp only [gluedUTil]
  rw [hstep_eq]
  have hCi : gluedCVal rep goodIdx φSub r_esc i + gluedGFun a b P goodIdx φSub x =
      if rep.α i = 0 then φSub i x else if rep.α i = ⊤ then r_esc else -r_esc := by
    have hi_mem : i ∈ goodIdx ↔ rep.α i = 0 := by simp [hgood]
    rw [show gluedCVal rep goodIdx φSub r_esc i + gluedGFun a b P goodIdx φSub x =
        gluedCVal rep goodIdx φSub r_esc i + gluedGFun a b P goodIdx φSub (P.pts i.castSucc) +
          (gluedGFun a b P goodIdx φSub x - gluedGFun a b P goodIdx φSub (P.pts i.castSucc)) by
        ring, hG_diff]
    dsimp only [gluedCVal]
    by_cases h0 : rep.α i = 0
    · rw [ite_eq_left h0, ite_eq_left (hi_mem.mpr h0), ite_eq_left h0]; ring
    · rw [ite_eq_right h0, ite_eq_right (fun h ↦ h0 (hi_mem.mp h)), ite_eq_right h0]
      split_ifs <;> ring
  by_cases h0 : rep.α i = 0
  · have hi : i ∈ goodIdx := hgood ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    rw [ite_eq_left h0] at hCi ⊢; rw [ite_eq_left hi]
    linarith [hCi]
  · have hi : i ∉ goodIdx := fun hm ↦ by rw [hgood, Finset.mem_filter] at hm; exact h0 hm.2
    rw [ite_eq_right h0] at hCi ⊢; rw [ite_eq_right hi]
    split_ifs at hCi ⊢ <;> linarith [hCi]

end Papers.arxiv_2106_06470
