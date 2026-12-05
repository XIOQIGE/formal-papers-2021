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

public import Papers.arxiv_2106_06470.Compactness
public import Papers.arxiv_2106_06470.DefsKInfty

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Extended Jumps, Partition Coarsening, and `BV`/Flat-Norm Locality (`arXiv:2106.06470v2`)

Extended jump and finite-locus structure of `BVInftyRep` (including coarsening of adjacent
subintervals with identical escape values), subinterval signed-measure restriction and open-set
`BV`-derivative locality, and localized flat-norm gluing across finite partitions. Verified under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».BVInftyRep.subinterval_extLim_and_jump`,
  `Papers.«arxiv-2106.06470».BVInftyRep.extJumpSet_subset`,
  `Papers.«arxiv-2106.06470».BVInftyRep.coarsen`,
  `Papers.«arxiv-2106.06470».BVInftyRep.coarsen_props`.
- `Papers.«arxiv-2106.06470».restrictSignedMeasureIoo`,
  `Papers.«arxiv-2106.06470».restrictSignedMeasureIoo_add`,
  `Papers.«arxiv-2106.06470».flatNormOnOpen_Ioo_sub_eq`,
  `Papers.«arxiv-2106.06470».restrictSignedMeasureIoo_bvDeriv`,
  `Papers.«arxiv-2106.06470».restrictSignedMeasureIoo_lebesgueDensityMeasure`,
  `Papers.«arxiv-2106.06470».restrictSignedMeasureIoo_bvSingularPart`,
  `Papers.«arxiv-2106.06470».bvACDeriv_restrict_Ioo_ae_eq`,
  `Papers.«arxiv-2106.06470».bvDeriv_const_eq_zero`.
- `Papers.«arxiv-2106.06470».bvSingularPart_and_bvACDeriv_restrict_open_congr_ae`,
  `Papers.«arxiv-2106.06470».BVInftyRep.bvSingularPart_and_bvACDeriv_on_finiteLocus`,
  `Papers.«arxiv-2106.06470».IntervalPartition.exists_Icc_subset_subinterval`,
  `Papers.«arxiv-2106.06470».tendsto_flatNormOnOpen_of_subintervals`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:settingoned` (lines 470–486); Section `sec: compactness1d`,
  Theorem `com-K-infty` (lines 708–732).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Extended jump characterization and partition coarsening for `BVInftyRep` -/

private lemma coe_add_escape_eq_of_ne_zero {α : EReal} (hmem : α ∈ ({⊥, 0, ⊤} : Set EReal))
    (hne : α ≠ 0) (r : ℝ) : (r : EReal) + α = α := by
  rcases hmem with rfl | rfl | rfl
  · exact EReal.add_bot (r : EReal)
  · exact (hne rfl).elim
  · exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot r)

private lemma tendsto_coe_add_escape {l : Filter ℝ} {g : ℝ → ℝ} {r : ℝ} {α : EReal}
    (hmem : α ∈ ({⊥, 0, ⊤} : Set EReal)) (hg : Tendsto g l (𝓝 r)) :
    Tendsto (fun y ↦ (g y : EReal) + α) l (𝓝 ((r : EReal) + α)) := by
  by_cases hα : α = 0
  · simp_rw [hα, add_zero]; exact EReal.tendsto_coe.mpr hg
  · simp_rw [coe_add_escape_eq_of_ne_zero hmem hα]; exact tendsto_const_nhds

private lemma hasExtApproxRightLim_of_ae_tendsto {a b x δ : ℝ} {u : L0ERealIoo a b}
    {F : ℝ → EReal} {L : EReal} (hδ : 0 < δ)
    (hae : (u : ℝ → EReal) =ᵐ[volume.restrict (Ioo x (x + δ))] F)
    (htend : Tendsto F (𝓝[>] x) (𝓝 L)) : HasExtApproxRightLim a b u x L := fun U hU ↦ by
  obtain ⟨r, hr_pos, hrU⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (htend.eventually hU))
  have hnull_eq : volume ({y | (u : ℝ → EReal) y ≠ F y} ∩ Ioo x (x + δ)) = 0 := by
    have h := hae; rwa [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hr_pos)] with ρ ⟨_, hρδ₁⟩
  let B : Set ℝ := {y ∈ Ioo x (x + ρ) ∩ Ioo a b | (u : ℝ → EReal) y ∉ U}
  have hsubB : B ⊆ {y | (u : ℝ → EReal) y ≠ F y} ∩ Ioo x (x + δ) := fun y hy ↦ by
    obtain ⟨⟨hy_x, _⟩, hy_notU⟩ := hy
    refine ⟨fun heq ↦ hy_notU (heq ▸ hrU ?_ hy_x.1),
      hy_x.1, hy_x.2.trans_le (by linarith [min_le_left δ r])⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_x.1)]
    linarith [hy_x.2, min_le_right δ r]
  change 0 = volume.real B / ρ
  rw [Measure.real, measure_mono_null hsubB hnull_eq, ENNReal.toReal_zero, zero_div]

private lemma hasExtApproxLeftLim_of_ae_tendsto {a b x δ : ℝ} {u : L0ERealIoo a b}
    {F : ℝ → EReal} {L : EReal} (hδ : 0 < δ)
    (hae : (u : ℝ → EReal) =ᵐ[volume.restrict (Ioo (x - δ) x)] F)
    (htend : Tendsto F (𝓝[<] x) (𝓝 L)) : HasExtApproxLeftLim a b u x L := fun U hU ↦ by
  obtain ⟨r, hr_pos, hrU⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (htend.eventually hU))
  have hnull_eq : volume ({y | (u : ℝ → EReal) y ≠ F y} ∩ Ioo (x - δ) x) = 0 := by
    have h := hae; rwa [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hr_pos)] with ρ ⟨_, hρδ₁⟩
  let B : Set ℝ := {y ∈ Ioo (x - ρ) x ∩ Ioo a b | (u : ℝ → EReal) y ∉ U}
  have hsubB : B ⊆ {y | (u : ℝ → EReal) y ≠ F y} ∩ Ioo (x - δ) x := fun y hy ↦ by
    obtain ⟨⟨hy_x, _⟩, hy_notU⟩ := hy
    refine ⟨fun heq ↦ hy_notU (heq ▸ hrU ?_ hy_x.2),
      by linarith [hy_x.1, min_le_left δ r], hy_x.2⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_x.2)]
    linarith [hy_x.1, min_le_right δ r]
  change 0 = volume.real B / ρ
  rw [Measure.real, measure_mono_null hsubB hnull_eq, ENNReal.toReal_zero, zero_div]

private lemma BVInftyRep.extRightLim_of_Ioo_subset {a b x δ : ℝ} (hab : a < b)
    {u : L0ERealIoo a b} (rep : BVInftyRep a b u) (i : Fin rep.part.m)
    (hx : x ∈ Ico a b) (hδ : 0 < δ) (hsub : Ioo x (x + δ) ⊆ rep.part.subinterval i) :
    extRightLim a b u x = (approxRightLim rep.w x : EReal) + rep.α i := by
  obtain ⟨wR, hwR_bv, -, -, -, -, hwR_ae, -, -⟩ :=
    exists_rightContinuous_univ_bv_rep_Ioo hab rep.memBV_w
  have hlims := hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV rep.memBV_w hwR_bv hwR_ae
  have hae : (u : ℝ → EReal) =ᵐ[volume.restrict (Ioo x (x + δ))]
      fun y ↦ (wR y : EReal) + rep.α i := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (rep.ae_eq i),
      ae_restrict_of_ae_restrict_of_subset (hsub.trans (rep.part.subinterval_props i).2) hwR_ae]
      with y hy1 hy2
    rw [hy1, hy2]
  rw [(hasExtApproxRightLim_of_ae_tendsto hδ hae
    (tendsto_coe_add_escape (rep.α_mem i) (hwR_bv.tendsto_rightLim x))).extRightLim_eq hx,
    (hlims.1 x hx).2]

private lemma BVInftyRep.extLeftLim_of_Ioo_subset {a b x δ : ℝ} (hab : a < b)
    {u : L0ERealIoo a b} (rep : BVInftyRep a b u) (i : Fin rep.part.m)
    (hx : x ∈ Ioc a b) (hδ : 0 < δ) (hsub : Ioo (x - δ) x ⊆ rep.part.subinterval i) :
    extLeftLim a b u x = (approxLeftLim rep.w x : EReal) + rep.α i := by
  obtain ⟨wR, hwR_bv, -, -, -, -, hwR_ae, -, -⟩ :=
    exists_rightContinuous_univ_bv_rep_Ioo hab rep.memBV_w
  have hlims := hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV rep.memBV_w hwR_bv hwR_ae
  have hae : (u : ℝ → EReal) =ᵐ[volume.restrict (Ioo (x - δ) x)]
      fun y ↦ (wR y : EReal) + rep.α i := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (rep.ae_eq i),
      ae_restrict_of_ae_restrict_of_subset (hsub.trans (rep.part.subinterval_props i).2) hwR_ae]
      with y hy1 hy2
    rw [hy1, hy2]
  rw [(hasExtApproxLeftLim_of_ae_tendsto hδ hae
    (tendsto_coe_add_escape (rep.α_mem i) (hwR_bv.tendsto_leftLim x))).extLeftLim_eq hx,
    (hlims.2.1 x hx).2]

/-- On each open subinterval `rep.part.subinterval i` of `rep : BVInftyRep a b u`, extended
one-sided approximate limits and jump amplitudes agree with those of `rep.w` when `rep.α i = 0`,
and equal the constant `rep.α i` with empty jump set when `rep.α i ≠ 0`. -/
theorem BVInftyRep.subinterval_extLim_and_jump {a b : ℝ} (hab : a < b)
    {u : L0ERealIoo a b} (rep : BVInftyRep a b u) (i : Fin rep.part.m) :
    (rep.α i = 0 → ∀ x ∈ rep.part.subinterval i,
      extRightLim a b u x = (approxRightLim rep.w x : EReal) ∧
      extLeftLim a b u x = (approxLeftLim rep.w x : EReal) ∧
      (x ∈ extJumpSet a b u ↔ x ∈ approxJumpSet a b rep.w) ∧
      extJumpAbs a b u x = ENNReal.ofReal |approxJump rep.w x|) ∧
    (rep.α i ≠ 0 → ∀ x ∈ rep.part.subinterval i,
      extRightLim a b u x = rep.α i ∧ extLeftLim a b u x = rep.α i ∧
      x ∉ extJumpSet a b u ∧ extJumpAbs a b u x = 0) := by
  have hlims (x : ℝ) (hx : x ∈ rep.part.subinterval i) :
      extRightLim a b u x = (approxRightLim rep.w x : EReal) + rep.α i ∧
      extLeftLim a b u x = (approxLeftLim rep.w x : EReal) + rep.α i := by
    have hx_ioo := (rep.part.subinterval_props i).2 hx
    exact ⟨rep.extRightLim_of_Ioo_subset hab i ⟨hx_ioo.1.le, hx_ioo.2⟩ (sub_pos.mpr hx.2)
        fun y hy ↦ ⟨hx.1.trans hy.1, by linarith [hy.2]⟩,
      rep.extLeftLim_of_Ioo_subset hab i ⟨hx_ioo.1, hx_ioo.2.le⟩ (sub_pos.mpr hx.1)
        fun y hy ↦ ⟨by linarith [hy.1], hy.2.trans hx.2⟩⟩
  refine ⟨fun hα0 x hx ↦ ?_, fun hαne x hx ↦ ?_⟩
  · obtain ⟨hr, hl⟩ := hlims x hx
    rw [hα0, add_zero] at hr hl
    have hj : approxJump rep.w x = approxRightLim rep.w x - approxLeftLim rep.w x := rfl
    refine ⟨hr, hl, by rw [mem_extJumpSet_iff, mem_approxJumpSet_iff, hr, hl, Ne,
      EReal.coe_eq_coe_iff, hj, sub_ne_zero], ?_⟩
    rw [extJumpAbs_apply, hr, hl, hj]
    by_cases heq : approxRightLim rep.w x = approxLeftLim rep.w x
    · rw [heq, ite_eq_left rfl, sub_self, abs_zero, ENNReal.ofReal_zero]
    · rw [ite_eq_right fun h ↦ heq (EReal.coe_eq_coe_iff.mp h),
        ite_eq_left ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _,
          EReal.coe_ne_top _⟩,
        EReal.toReal_coe, EReal.toReal_coe]
  · obtain ⟨hr, hl⟩ := hlims x hx
    rw [coe_add_escape_eq_of_ne_zero (rep.α_mem i) hαne] at hr hl
    exact ⟨hr, hl, fun hm ↦ hm.2 (hr.trans hl.symm),
      by rw [extJumpAbs_apply, hr, hl, ite_eq_left rfl]⟩

/-- Inclusion `extJumpSet a b u ⊆ rep.part.interiorPts ∪ finiteLocus a b u` for any
`rep : BVInftyRep a b u` on `(a, b)` (`a < b`). -/
theorem BVInftyRep.extJumpSet_subset {a b : ℝ} (hab : a < b)
    {u : L0ERealIoo a b} (rep : BVInftyRep a b u) :
    extJumpSet a b u ⊆ rep.part.interiorPts ∪ finiteLocus a b u := fun x hx ↦ by
  by_cases hx_int : x ∈ rep.part.interiorPts
  · exact Or.inl hx_int
  · have hm : x ∈ ⋃ i, rep.part.subinterval i :=
      rep.part.sdiff_interiorPts_eq_iUnion ▸ ⟨hx.1, hx_int⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hm
    by_cases hα0 : rep.α i = 0
    · exact Or.inr ((rep.subinterval_finiteLocus_dichotomy i).1 hα0 hxi)
    · exact (((rep.subinterval_extLim_and_jump hab i).2 hα0 x hxi).2.2.1 hx).elim

private lemma BVInftyRep.adj_ne_props {a b : ℝ} (hab : a < b)
    {u : L0ERealIoo a b} (rep : BVInftyRep a b u)
    {i₁ i₂ : Fin rep.part.m} (hadj : i₁.succ = i₂.castSucc) (hne : rep.α i₁ ≠ rep.α i₂) :
    rep.part.pts i₁.succ ∈ extJumpSet a b u \ finiteLocus a b u ∧
      extJumpAbs a b u (rep.part.pts i₁.succ) = ⊤ := by
  let x := rep.part.pts i₁.succ
  have hx2 : x = rep.part.pts i₂.castSucc := congrArg rep.part.pts hadj
  have hlt1 : rep.part.pts i₁.castSucc < x := rep.part.strictMono Fin.castSucc_lt_succ
  have hlt2 : x < rep.part.pts i₂.succ := hx2 ▸ rep.part.strictMono Fin.castSucc_lt_succ
  have hx_ioo : x ∈ Ioo a b :=
    ⟨by linarith [rep.part.pts_zero, rep.part.strictMono.monotone (Fin.zero_le i₁.castSucc)],
      by linarith [rep.part.pts_last, rep.part.strictMono.monotone (Fin.le_last i₂.succ)]⟩
  have hl := rep.extLeftLim_of_Ioo_subset hab i₁ ⟨hx_ioo.1, hx_ioo.2.le⟩ (sub_pos.mpr hlt1)
    fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  have hr := rep.extRightLim_of_Ioo_subset hab i₂ ⟨hx_ioo.1.le, hx_ioo.2⟩ (sub_pos.mpr hlt2)
    fun y hy ↦ ⟨hx2 ▸ hy.1, by linarith [hy.2]⟩
  have hclass (r : ℝ) {α : EReal} (hm : α ∈ ({⊥, 0, ⊤} : Set EReal)) :
      ((r : EReal) + α = ⊥ ↔ α = ⊥) ∧ ((r : EReal) + α = ⊤ ↔ α = ⊤) := by
    rcases hm with rfl | rfl | rfl <;>
      simp [EReal.add_bot, EReal.coe_ne_bot, EReal.coe_ne_top,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot r)]
  have hrl_ne : extRightLim a b u x ≠ extLeftLim a b u x := fun heq ↦ by
    rw [hr, hl] at heq
    have hc1 := hclass (approxLeftLim rep.w x) (rep.α_mem i₁)
    have hc2 := hclass (approxRightLim rep.w x) (rep.α_mem i₂)
    rcases rep.α_mem i₂ with h2 | h2 | h2
    · exact hne ((hc1.1.mp (heq ▸ hc2.1.mpr h2)).trans h2.symm)
    · rcases rep.α_mem i₁ with h1 | h1 | h1
      · exact EReal.coe_ne_bot _ (by rw [h2, add_zero] at heq; exact heq.trans (hc1.1.mpr h1))
      · exact hne (h1.trans h2.symm)
      · exact EReal.coe_ne_top _ (by rw [h2, add_zero] at heq; exact heq.trans (hc1.2.mpr h1))
    · exact hne ((hc1.2.mp (heq ▸ hc2.2.mpr h2)).trans h2.symm)
  have hnot_fin : ¬(extRightLim a b u x ≠ ⊥ ∧ extRightLim a b u x ≠ ⊤ ∧
      extLeftLim a b u x ≠ ⊥ ∧ extLeftLim a b u x ≠ ⊤) := by
    rintro ⟨hrb, hrt, hlb, hlt⟩; rw [hr] at hrb hrt; rw [hl] at hlb hlt
    have hc1 := hclass (approxLeftLim rep.w x) (rep.α_mem i₁)
    have hc2 := hclass (approxRightLim rep.w x) (rep.α_mem i₂)
    have h1 : rep.α i₁ = 0 := by
      rcases rep.α_mem i₁ with h | h | h
      · exact (hlb (hc1.1.mpr h)).elim
      · exact h
      · exact (hlt (hc1.2.mpr h)).elim
    have h2 : rep.α i₂ = 0 := by
      rcases rep.α_mem i₂ with h | h | h
      · exact (hrb (hc2.1.mpr h)).elim
      · exact h
      · exact (hrt (hc2.2.mpr h)).elim
    exact hne (h1.trans h2.symm)
  have hnot_F : x ∉ finiteLocus a b u := fun hxF ↦ by
    obtain ⟨r, hr_pos, hrF⟩ := Metric.isOpen_iff.mp isOpen_finiteLocus x hxF
    have hα1 : rep.α i₁ = 0 := by_contra fun h1 ↦ by
      let y₁ := max (x - r / 2) ((rep.part.pts i₁.castSucc + x) / 2)
      have hy₁ : y₁ ∈ rep.part.subinterval i₁ :=
        ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
      exact Set.disjoint_iff.mp ((rep.subinterval_finiteLocus_dichotomy i₁).2 h1) ⟨hy₁, hrF <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_left (x - r / 2) ((rep.part.pts i₁.castSucc + x) / 2)],
          by linarith [hy₁.2]⟩⟩
    have hα2 : rep.α i₂ = 0 := by_contra fun h2 ↦ by
      let y₂ := min (x + r / 2) ((x + rep.part.pts i₂.succ) / 2)
      have hy₂ : y₂ ∈ rep.part.subinterval i₂ :=
        ⟨lt_min (by linarith [hx2]) (by linarith [hx2]),
          lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      exact Set.disjoint_iff.mp ((rep.subinterval_finiteLocus_dichotomy i₂).2 h2) ⟨hy₂, hrF <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy₂.1, hx2],
          by linarith [min_le_left (x + r / 2) ((x + rep.part.pts i₂.succ) / 2)]⟩⟩
    exact hne (hα1.trans hα2.symm)
  exact ⟨⟨⟨hx_ioo, hrl_ne⟩, hnot_F⟩,
    by rw [extJumpAbs_apply, ite_eq_right hrl_ne, ite_eq_right hnot_fin]⟩

/-- Coarsening of `rep : BVInftyRep a b u` (`a < b`) obtained by merging adjacent subintervals
with identical escape values so that `interiorPts = extJumpSet a b u \ finiteLocus a b u`. -/
noncomputable def BVInftyRep.coarsen {a b : ℝ} (hab : a < b)
    {u : L0ERealIoo a b} (rep : BVInftyRep a b u) : BVInftyRep a b u := by
  classical
  have hfin : (extJumpSet a b u \ finiteLocus a b u).Finite :=
    rep.part.finite_interiorPts.subset fun x ⟨hxJ, hxF⟩ ↦
      (rep.extJumpSet_subset hab hxJ).resolve_right hxF
  have hS_ioo : (hfin.toFinset : Set ℝ) ⊆ Ioo a b := by
    rw [Set.Finite.coe_toFinset]; exact fun _ hx ↦ hx.1.1
  let P' := IntervalPartition.ofFinset hab hfin.toFinset hS_ioo
  have hP'_int : P'.interiorPts = extJumpSet a b u \ finiteLocus a b u := by
    rw [IntervalPartition.interiorPts_ofFinset, Set.Finite.coe_toFinset]
  have hstep_eq {i' : Fin P'.m} : ∀ {n₁ n₂ : ℕ} (h₁ : n₁ < rep.part.m) (h₂ : n₂ < rep.part.m),
      n₁ ≤ n₂ → (P'.subinterval i' ∩ rep.part.subinterval ⟨n₁, h₁⟩).Nonempty →
      (P'.subinterval i' ∩ rep.part.subinterval ⟨n₂, h₂⟩).Nonempty →
      rep.α ⟨n₁, h₁⟩ = rep.α ⟨n₂, h₂⟩ := by
    intro n₁ n₂ h₁ h₂ hle ⟨y₁, hy₁P, hy₁R⟩ ⟨y₂, hy₂P, hy₂R⟩
    have hchain : ∀ d : ℕ, (hd : n₁ + d ≤ n₂) →
        rep.α ⟨n₁, h₁⟩ = rep.α ⟨n₁ + d, lt_of_le_of_lt hd h₂⟩ := by
      intro d; induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        let k₁ : Fin rep.part.m := ⟨n₁ + d, by omega⟩
        let k₂ : Fin rep.part.m := ⟨n₁ + d + 1, lt_of_le_of_lt hd h₂⟩
        have hadj : k₁.succ = k₂.castSucc := Fin.ext rfl
        have hz_P : rep.part.pts k₁.succ ∈ P'.subinterval i' :=
          ⟨hy₁P.1.trans (hy₁R.2.trans_le (rep.part.strictMono.monotone
              (Fin.succ_le_succ_iff.mpr (by change n₁ ≤ n₁ + d; omega)))),
            ((congrArg rep.part.pts hadj).trans_le (rep.part.strictMono.monotone
              (Fin.castSucc_le_castSucc_iff.mpr (by change n₁ + d + 1 ≤ n₂; omega)))).trans_lt
              (hy₂R.1.trans hy₂P.2)⟩
        have hz_not_int : rep.part.pts k₁.succ ∉ P'.interiorPts := fun hm ↦
          (P'.sdiff_interiorPts_eq_iUnion.symm.subset (mem_iUnion.mpr ⟨i', hz_P⟩)).2 hm
        exact (ih (by omega)).trans <| by_contra fun hne ↦
          hz_not_int (hP'_int ▸ (rep.adj_ne_props hab hadj hne).1)
    simpa [Nat.add_sub_of_le hle] using hchain (n₂ - n₁) (by omega)
  have hex_idx (i' : Fin P'.m) :
      ∃ i : Fin rep.part.m, (P'.subinterval i' ∩ rep.part.subinterval i).Nonempty := by
    have hpos : 0 < volume (P'.subinterval i') :=
      isOpen_Ioo.measure_pos volume ⟨(P'.pts i'.castSucc + P'.pts i'.succ) / 2,
        by linarith [(P'.subinterval_props i').1], by linarith [(P'.subinterval_props i').1]⟩
    have hne_diff : (P'.subinterval i' \ rep.part.interiorPts).Nonempty := by_contra fun hemp ↦
      hpos.ne' (measure_mono_null
        (Set.sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hemp))
        rep.part.volume_interiorPts)
    obtain ⟨z, hzP, hz_not⟩ := hne_diff
    have hm : z ∈ ⋃ i, rep.part.subinterval i :=
      rep.part.sdiff_interiorPts_eq_iUnion ▸ ⟨(P'.subinterval_props i').2 hzP, hz_not⟩
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hm
    exact ⟨i, z, hzP, hzi⟩
  refine
    { part := P'
      w := rep.w
      memBV_w := rep.memBV_w
      α := fun i' ↦ rep.α (hex_idx i').choose
      α_mem := fun _ ↦ rep.α_mem _
      ae_eq := fun i' ↦ ?_ }
  have hnot_int : ∀ᵐ y ∂volume.restrict (P'.subinterval i'), y ∉ rep.part.interiorPts :=
    ae_iff.mpr <| nonpos_iff_eq_zero.mp <| (Measure.restrict_apply_le _ _).trans
      ((measure_mono fun y hy ↦ by simpa using hy).trans_eq rep.part.volume_interiorPts)
  have hae_all : ∀ᵐ y ∂volume.restrict (P'.subinterval i'), ∀ i : Fin rep.part.m,
      y ∈ rep.part.subinterval i → (u : ℝ → EReal) y = (rep.w y : EReal) + rep.α i := by
    rw [ae_all_iff]; intro i
    have hi := rep.ae_eq i
    rw [IntervalPartition.subinterval_def, ae_restrict_iff' measurableSet_Ioo] at hi
    exact ae_restrict_of_ae hi
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot_int, hae_all] with y hyP hy_nint hy_eq
  have hm : y ∈ ⋃ i, rep.part.subinterval i :=
    rep.part.sdiff_interiorPts_eq_iUnion ▸ ⟨(P'.subinterval_props i').2 hyP, hy_nint⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hm
  let i₀ := (hex_idx i').choose
  have hα_eq : rep.α i = rep.α i₀ := by
    rcases le_total i.1 i₀.1 with hle | hge
    · exact hstep_eq i.2 i₀.2 hle ⟨y, hyP, hyi⟩ (hex_idx i').choose_spec
    · exact (hstep_eq i₀.2 i.2 hge (hex_idx i').choose_spec ⟨y, hyP, hyi⟩).symm
  rw [hy_eq i hyi, hα_eq]

/-- Structural properties of `rep.coarsen hab`: it preserves `w`, assigns distinct escape values
to adjacent subintervals, has `interiorPts = extJumpSet a b u \ finiteLocus a b u`, and has
infinite jump amplitude `extJumpAbs a b u x = ⊤` at every interior partition point. -/
theorem BVInftyRep.coarsen_props {a b : ℝ} (hab : a < b)
    {u : L0ERealIoo a b} (rep : BVInftyRep a b u) :
    (rep.coarsen hab).w = rep.w ∧
    (∀ i₁ i₂ : Fin (rep.coarsen hab).part.m,
      i₁.succ = i₂.castSucc → (rep.coarsen hab).α i₁ ≠ (rep.coarsen hab).α i₂) ∧
    (rep.coarsen hab).part.interiorPts = extJumpSet a b u \ finiteLocus a b u ∧
    ∀ x ∈ (rep.coarsen hab).part.interiorPts, extJumpAbs a b u x = ⊤ := by
  classical
  let rep' := rep.coarsen hab
  have hint_eq : rep'.part.interiorPts = extJumpSet a b u \ finiteLocus a b u := by
    dsimp only [rep', BVInftyRep.coarsen]
    rw [IntervalPartition.interiorPts_ofFinset, Set.Finite.coe_toFinset]
  have hadj_ne : ∀ i₁ i₂ : Fin rep'.part.m, i₁.succ = i₂.castSucc → rep'.α i₁ ≠ rep'.α i₂ := by
    intro i₁ i₂ hadj heq
    let x := rep'.part.pts i₁.succ
    have hx2 : x = rep'.part.pts i₂.castSucc := congrArg rep'.part.pts hadj
    have hx_ioo : x ∈ Ioo a b :=
      ⟨by linarith [rep'.part.pts_zero, rep'.part.strictMono (Fin.castSucc_lt_succ (i := i₁)),
          rep'.part.strictMono.monotone (Fin.zero_le i₁.castSucc)],
        by linarith [rep'.part.pts_last, rep'.part.strictMono (Fin.castSucc_lt_succ (i := i₂)),
          rep'.part.strictMono.monotone (Fin.le_last i₂.succ), hx2]⟩
    have hx_mem : x ∈ extJumpSet a b u \ finiteLocus a b u := hint_eq ▸ ⟨hx_ioo, i₁.succ, rfl⟩
    by_cases hα0 : rep'.α i₁ = 0
    · have hsub_F : Ioo (rep'.part.pts i₁.castSucc) (rep'.part.pts i₂.succ) ⊆
          finiteLocus a b u := by
        rw [rep'.finiteLocus_eq]
        refine isOpen_Ioo.subset_interior_iff.mpr fun z hz ↦ ?_
        rcases le_or_gt z x with hzx | hxz
        · exact mem_iUnion₂.mpr ⟨i₁, hα0, hz.1.le, hzx⟩
        · exact mem_iUnion₂.mpr ⟨i₂, heq ▸ hα0, hx2 ▸ hxz.le, hz.2.le⟩
      exact hx_mem.2 <| hsub_F ⟨rep'.part.strictMono Fin.castSucc_lt_succ,
        hx2 ▸ rep'.part.strictMono Fin.castSucc_lt_succ⟩
    · have hl := rep'.extLeftLim_of_Ioo_subset hab i₁ ⟨hx_ioo.1, hx_ioo.2.le⟩
        (sub_pos.mpr (rep'.part.strictMono Fin.castSucc_lt_succ))
        fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
      have hr := rep'.extRightLim_of_Ioo_subset hab i₂ ⟨hx_ioo.1.le, hx_ioo.2⟩
        (sub_pos.mpr (hx2 ▸ rep'.part.strictMono Fin.castSucc_lt_succ))
        fun y hy ↦ ⟨hx2 ▸ hy.1, by linarith [hy.2]⟩
      rw [← heq] at hr
      rw [coe_add_escape_eq_of_ne_zero (rep'.α_mem i₁) hα0] at hl hr
      exact hx_mem.1.2 (hr.trans hl.symm)
  refine ⟨rfl, hadj_ne, hint_eq, ?_⟩
  rintro x ⟨hx_ioo, j, rfl⟩
  have hj0 : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦
    hx_ioo.1.ne (by rw [show j = 0 from Fin.ext h0, rep'.part.pts_zero])
  have hjm : j.1 < rep'.part.m := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) fun hm ↦
    hx_ioo.2.ne (by rw [show j = Fin.last rep'.part.m from Fin.ext hm, rep'.part.pts_last])
  let i₁ : Fin rep'.part.m := ⟨j.1 - 1, by omega⟩
  let i₂ : Fin rep'.part.m := ⟨j.1, hjm⟩
  have hadj : i₁.succ = i₂.castSucc := Fin.ext (by dsimp [i₁, i₂]; omega)
  exact congrArg rep'.part.pts (Fin.ext (by dsimp [i₁]; omega) : i₁.succ = j) ▸
    (rep'.adj_ne_props hab hadj (hadj_ne i₁ i₂ hadj)).2

/-! ### 2. Subinterval signed-measure restriction, `BV` locality, and flat-norm gluing -/

/-- Restriction of a signed Radon measure on `(a, b)` to an open subinterval `(c, d)`. -/
noncomputable def restrictSignedMeasureIoo (a b c d : ℝ) (μ : SignedMeasure (Ioo a b)) :
    SignedMeasure (Ioo c d) :=
  comapSignedMeasureIoo c d (mapSignedMeasureIoo a b μ)

/-- Unfolding identity for `restrictSignedMeasureIoo`. -/
theorem restrictSignedMeasureIoo_def (a b c d : ℝ) (μ : SignedMeasure (Ioo a b)) :
    restrictSignedMeasureIoo a b c d μ = comapSignedMeasureIoo c d (mapSignedMeasureIoo a b μ) := by
  rw [restrictSignedMeasureIoo]

/-- Evaluation of `restrictSignedMeasureIoo` on measurable subsets of `(c, d)`. -/
@[simp] theorem restrictSignedMeasureIoo_apply (a b c d : ℝ) (μ : SignedMeasure (Ioo a b))
    {s : Set (Ioo c d)} (hs : MeasurableSet s) :
    restrictSignedMeasureIoo a b c d μ s =
      μ (((↑) : Ioo a b → ℝ) ⁻¹' (((↑) : Ioo c d → ℝ) '' s)) := by
  rw [restrictSignedMeasureIoo, comapSignedMeasureIoo_apply c d _ hs,
    mapSignedMeasureIoo_apply a b μ ((measurableEmbedding_coe_Ioo c d).measurableSet_image.mpr hs)]

/-- Linearity of `restrictSignedMeasureIoo` under subtraction of signed measures. -/
theorem restrictSignedMeasureIoo_sub (a b c d : ℝ) (μ ν : SignedMeasure (Ioo a b)) :
    restrictSignedMeasureIoo a b c d (μ - ν) =
      restrictSignedMeasureIoo a b c d μ - restrictSignedMeasureIoo a b c d ν := by
  ext s hs
  rw [sub_apply, restrictSignedMeasureIoo_apply a b c d _ hs,
    restrictSignedMeasureIoo_apply a b c d _ hs, restrictSignedMeasureIoo_apply a b c d _ hs,
    sub_apply]

/-- Linearity of `restrictSignedMeasureIoo` under addition of signed measures. -/
theorem restrictSignedMeasureIoo_add (a b c d : ℝ) (μ ν : SignedMeasure (Ioo a b)) :
    restrictSignedMeasureIoo a b c d (μ + ν) =
      restrictSignedMeasureIoo a b c d μ + restrictSignedMeasureIoo a b c d ν := by
  ext s hs
  rw [add_apply, restrictSignedMeasureIoo_apply a b c d _ hs,
    restrictSignedMeasureIoo_apply a b c d _ hs, restrictSignedMeasureIoo_apply a b c d _ hs,
    add_apply]

private lemma preimage_coe_image_coe_eq_inclusion {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b)
    (s : Set (Ioo c d)) :
    ((↑) : Ioo a b → ℝ) ⁻¹' (((↑) : Ioo c d → ℝ) '' s) = Set.inclusion hsub '' s := by
  ext x; constructor
  · rintro ⟨y, hy, he⟩; exact ⟨y, hy, Subtype.ext he⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩

private lemma measurableEmbedding_inclusion_Ioo {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b) :
    MeasurableEmbedding (Set.inclusion hsub) := by
  refine ⟨Set.inclusion_injective hsub, measurable_inclusion hsub, fun s hs ↦ ?_⟩
  rw [← preimage_coe_image_coe_eq_inclusion hsub s]
  exact ((measurableEmbedding_coe_Ioo c d).measurableSet_image.mpr hs).preimage
    measurable_subtype_coe

private lemma variation_restrictSignedMeasureIoo_univ {a b c d : ℝ}
    (μ : SignedMeasure (Ioo a b)) :
    (restrictSignedMeasureIoo a b c d μ).totalVariation univ =
      μ.totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' Ioo c d) := by
  rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
    restrictSignedMeasureIoo, variation_comapSignedMeasureIoo, variation_mapSignedMeasureIoo,
    (measurableEmbedding_coe_Ioo c d).comap_apply, image_univ, Subtype.range_coe_subtype,
    ofPred_mem_eq, Measure.map_apply measurable_subtype_coe measurableSet_Ioo]

private lemma signedIntegralIoo_restrictSignedMeasureIoo_eq {a b c d : ℝ}
    (hsub : Ioo c d ⊆ Ioo a b) (μ : SignedMeasure (Ioo a b)) {φ : ℝ → ℝ}
    (hφ_zero : ∀ x ∉ Ioo c d, φ x = 0) :
    signedIntegralIoo (restrictSignedMeasureIoo a b c d μ) φ = signedIntegralIoo μ φ := by
  let ι : Ioo c d → Ioo a b := Set.inclusion hsub
  have hι : MeasurableEmbedding ι := measurableEmbedding_inclusion_Ioo hsub
  let jp := μ.toJordanDecomposition.posPart; let jn := μ.toJordanDecomposition.negPart
  have hp_fin : IsFiniteMeasure (jp.comap ι) := ⟨by rw [hι.comap_apply]; exact measure_lt_top _ _⟩
  have hn_fin : IsFiniteMeasure (jn.comap ι) := ⟨by rw [hι.comap_apply]; exact measure_lt_top _ _⟩
  obtain ⟨S, hSm, hSp, hSn⟩ := μ.toJordanDecomposition.mutuallySingular
  have hms : jp.comap ι ⟂ₘ jn.comap ι := ⟨ι ⁻¹' S, hSm.preimage hι.measurable,
    by rw [hι.comap_apply]; exact measure_mono_null (image_preimage_subset _ _) hSp,
    by
      rw [← preimage_compl, hι.comap_apply]
      exact measure_mono_null (image_preimage_subset _ _) hSn⟩
  have hjd : (restrictSignedMeasureIoo a b c d μ).toJordanDecomposition =
      ⟨jp.comap ι, jn.comap ι, hms⟩ := SignedMeasure.toJordanDecomposition_eq <| by
    ext s hs
    change _ = ((jp.comap ι).toSignedMeasure - (jn.comap ι).toSignedMeasure) s
    rw [restrictSignedMeasureIoo_apply a b c d μ hs, preimage_coe_image_coe_eq_inclusion hsub s,
      sub_apply, Measure.toSignedMeasure_apply_measurable hs,
      Measure.toSignedMeasure_apply_measurable hs, measureReal_def, measureReal_def,
      hι.comap_apply, hι.comap_apply,
      μ.apply_eq_posPart_real_sub_negPart_real (hι.measurableSet_image.mpr hs),
      measureReal_def, measureReal_def]
  rw [signedIntegralIoo_def, signedIntegralIoo_def, hjd]
  have hint_part (ρ : Measure (Ioo a b)) :
      ∫ y : Ioo c d, φ y.1 ∂ρ.comap ι = ∫ x : Ioo a b, φ x.1 ∂ρ := by
    refine (hι.integral_map (μ := ρ.comap ι) fun x : Ioo a b ↦ φ x.1).symm.trans ?_
    rw [hι.map_comap]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hφ_zero x.1 fun hmem ↦ hx ⟨⟨x.1, hmem⟩, Subtype.ext rfl⟩
  dsimp only [jp, jn] at hint_part ⊢
  rw [hint_part μ.toJordanDecomposition.posPart, hint_part μ.toJordanDecomposition.negPart]

/-- On any open subinterval `Ioo c d ⊆ Ioo a b`, `flatNormOnOpen a b (Ioo c d) μ` coincides with
`flatNormIoo c d (restrictSignedMeasureIoo a b c d μ)`. -/
theorem flatNormOnOpen_Ioo_sub_eq {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b)
    (μ : SignedMeasure (Ioo a b)) :
    flatNormOnOpen a b (Ioo c d) μ = flatNormIoo c d (restrictSignedMeasureIoo a b c d μ) := by
  rw [flatNormOnOpen_def, inter_eq_left.mpr hsub, flatNormIoo_def]
  congr 1; ext r; constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, (isFlatTestFunIoo_iff c d φ).mpr ((isFlatTestFunOn_iff _ _).mp hφ),
      by rw [signedIntegralIoo_restrictSignedMeasureIoo_eq hsub μ hφ.2.2]⟩
  · rintro ⟨φ, hφ', rfl⟩
    have hφ := (isFlatTestFunOn_iff _ _).mpr ((isFlatTestFunIoo_iff c d φ).mp hφ')
    exact ⟨φ, hφ, by rw [signedIntegralIoo_restrictSignedMeasureIoo_eq hsub μ hφ.2.2]⟩

/-- Compatibility of `restrictSignedMeasureIoo` with `bvDeriv` on `Ioo c d ⊆ Ioo a b`. -/
theorem restrictSignedMeasureIoo_bvDeriv {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b)
    {u : ℝ → ℝ} (hu : MemBV volume (iooOpens a b) u) :
    MemBV volume (iooOpens c d) u ∧
      restrictSignedMeasureIoo a b c d (bvDeriv a b u) = bvDeriv c d u := by
  rcases le_or_gt d c with hdc | hcd
  · have : IsEmpty (Ioo c d) := by rw [Ioo_eq_empty_of_le hdc]; infer_instance
    refine ⟨(memBV_congr_ae (by simp [Ioo_eq_empty_of_le hdc, Filter.EventuallyEq])).mp MemBV.zero,
      ?_⟩
    ext s _; rw [Subsingleton.elim s ∅, VectorMeasure.empty, VectorMeasure.empty]
  · obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hcd
    obtain ⟨uR, huR_bv, -, -, -, -, huR_ae, -, -⟩ :=
      exists_rightContinuous_univ_bv_rep_Ioo ((hsub hx).1.trans (hsub hx).2) hu
    have huR_ae_cd : uR =ᵐ[volume.restrict (Ioo c d)] u :=
      ae_restrict_of_ae_restrict_of_subset hsub huR_ae
    refine ⟨(memBV_congr_ae huR_ae_cd).mp <| memBV_iff.mpr
        ⟨((huR_bv.memLp_top.locallyIntegrable le_top).integrableOn_isCompact
          isCompact_Icc).mono_set Ioo_subset_Icc_self, huR_bv.totalVariationOn_lt_top _⟩, ?_⟩
    rw [bvDeriv_def, bvDeriv_def, ← derivSignedMeasure_congr_ae huR_ae,
      ← derivSignedMeasure_congr_ae huR_ae_cd,
      derivSignedMeasure_eq_comap_vectorMeasure huR_bv,
      derivSignedMeasure_eq_comap_vectorMeasure huR_bv]
    ext s hs
    have hm_img := (measurableEmbedding_coe_Ioo c d).measurableSet_image.mpr hs
    rw [restrictSignedMeasureIoo_apply _ _ _ _ _ hs,
      comapSignedMeasureIoo_apply a b _ (hm_img.preimage measurable_subtype_coe),
      comapSignedMeasureIoo_apply c d _ hs, Subtype.image_preimage_coe,
      inter_eq_right.mpr ((Subtype.coe_image_subset _ s).trans hsub)]

/-- Compatibility of `restrictSignedMeasureIoo` with `lebesgueDensityMeasure` on
`Ioo c d ⊆ Ioo a b`. -/
theorem restrictSignedMeasureIoo_lebesgueDensityMeasure {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume) :
    restrictSignedMeasureIoo a b c d (lebesgueDensityMeasure a b g) =
      lebesgueDensityMeasure c d g := by
  let ι : Ioo c d → Ioo a b := Set.inclusion hsub
  have hι : MeasurableEmbedding ι := measurableEmbedding_inclusion_Ioo hsub
  have hleb : lebesgueIoo c d = (lebesgueIoo a b).comap ι := by
    ext s hs; rw [lebesgueIoo_apply, hι.comap_apply, lebesgueIoo_apply]
    congr 1; ext z; simp only [mem_image, ι, Set.inclusion]; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y.1, hsub y.2⟩, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  ext s hs
  rw [restrictSignedMeasureIoo_apply a b c d _ hs, preimage_coe_image_coe_eq_inclusion hsub s,
    lebesgueDensityMeasure_def, lebesgueDensityMeasure_def,
    withDensityᵥ_apply ((integrable_lebesgueIoo_iff_integrableOn a b g).mpr hg)
      (hι.measurableSet_image.mpr hs),
    withDensityᵥ_apply ((integrable_lebesgueIoo_iff_integrableOn c d g).mpr (hg.mono_set hsub)) hs,
    hleb]
  have hmap := hι.setIntegral_map (μ := (lebesgueIoo a b).comap ι)
    (fun x : Ioo a b ↦ g x.1) (ι '' s)
  rw [hι.map_comap, Measure.restrict_restrict (hι.measurableSet_image.mpr hs),
    inter_eq_left.mpr (image_subset_range ι s), hι.injective.preimage_image s] at hmap
  exact hmap

/-- Compatibility of `restrictSignedMeasureIoo` with `bvSingularPart` and `bvACDeriv` on any
subinterval `Ioo c d ⊆ Ioo a b`. -/
theorem restrictSignedMeasureIoo_bvSingularPart {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b)
    {w : ℝ → ℝ} (hw : MemBV volume (iooOpens a b) w) :
    restrictSignedMeasureIoo a b c d (bvSingularPart a b w) = bvSingularPart c d w ∧
      bvACDeriv a b w =ᵐ[volume.restrict (Ioo c d)] bvACDeriv c d w := by
  have hw_cd : MemBV volume (iooOpens c d) w := (restrictSignedMeasureIoo_bvDeriv hsub hw).1
  have hres_sum : bvDeriv c d w =
      restrictSignedMeasureIoo a b c d (bvSingularPart a b w) +
        lebesgueDensityMeasure c d (bvACDeriv a b w) := by
    rw [← (restrictSignedMeasureIoo_bvDeriv hsub hw).2, bvDeriv_eq_add_singularPart w,
      add_comm (lebesgueDensityMeasure a b _), restrictSignedMeasureIoo_add,
      restrictSignedMeasureIoo_lebesgueDensityMeasure hsub (integrableOn_bvACDeriv a b w)]
  have hms_res : restrictSignedMeasureIoo a b c d (bvSingularPart a b w) ⟂ᵥ
      (lebesgueIoo c d).toENNRealVectorMeasure := by
    rw [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    have hms0 : bvSingularPart a b w ⟂ᵥ (lebesgueIoo a b).toENNRealVectorMeasure :=
      SignedMeasure.mutuallySingular_singularPart (bvDeriv a b w) (lebesgueIoo a b)
    rw [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hms0
    obtain ⟨S₀, hS₀_m, hS₀_tv, hS₀_leb⟩ := hms0
    let ι : Ioo c d → Ioo a b := Set.inclusion hsub
    have hι : MeasurableEmbedding ι := measurableEmbedding_inclusion_Ioo hsub
    refine ⟨ι ⁻¹' S₀, hS₀_m.preimage hι.measurable, ?_, ?_⟩
    · have heq_tv : (restrictSignedMeasureIoo a b c d (bvSingularPart a b w)).totalVariation
          (ι ⁻¹' S₀) = (bvSingularPart a b w).totalVariation (ι '' (ι ⁻¹' S₀)) := by
        rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
          restrictSignedMeasureIoo, variation_comapSignedMeasureIoo, variation_mapSignedMeasureIoo,
          (measurableEmbedding_coe_Ioo c d).comap_apply,
          Measure.map_apply measurable_subtype_coe
            ((measurableEmbedding_coe_Ioo c d).measurableSet_image.mpr
              (hS₀_m.preimage hι.measurable)),
          ← preimage_coe_image_coe_eq_inclusion hsub]
      rw [heq_tv]; exact measure_mono_null (image_preimage_subset _ _) hS₀_tv
    · rw [← preimage_compl, lebesgueIoo_apply,
        show ((↑) : Ioo c d → ℝ) '' (ι ⁻¹' S₀ᶜ) = ((↑) : Ioo a b → ℝ) '' S₀ᶜ ∩ Ioo c d by
          ext x; simp only [mem_image, mem_compl_iff, mem_preimage, mem_inter_iff, ι, Set.inclusion]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact ⟨⟨⟨y.1, hsub y.2⟩, hy, rfl⟩, y.2⟩
          · rintro ⟨⟨z, hz, rfl⟩, hcd_z⟩; exact ⟨⟨z, hcd_z⟩, hz, rfl⟩]
      exact measure_mono_null inter_subset_left (by rwa [← lebesgueIoo_apply])
  have hsing : restrictSignedMeasureIoo a b c d (bvSingularPart a b w) = bvSingularPart c d w := by
    have hp1 := (singular_add_lebesgueDensityMeasure_props hms_res
      ((integrableOn_bvACDeriv a b w).mono_set hsub)).1
    rw [← hres_sum] at hp1
    exact hp1.symm
  refine ⟨hsing, ae_eq_of_lebesgueDensityMeasure_eq
    ((integrableOn_bvACDeriv a b w).mono_set hsub) (integrableOn_bvACDeriv c d w) ?_⟩
  have hcd_eq : bvSingularPart c d w + lebesgueDensityMeasure c d (bvACDeriv a b w) =
      bvSingularPart c d w + lebesgueDensityMeasure c d (bvACDeriv c d w) := by
    rw [← hsing, ← hres_sum, bvDeriv_eq_add_singularPart (a := c) (b := d) w,
      add_comm, ← hsing]
  exact add_left_cancel hcd_eq

/-- Restriction compatibility `bvACDeriv a b w =ᵐ bvACDeriv c d w` on `Ioo c d ⊆ Ioo a b`. -/
theorem bvACDeriv_restrict_Ioo_ae_eq {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b)
    {w : ℝ → ℝ} (hw : MemBV volume (iooOpens a b) w) :
    bvACDeriv a b w =ᵐ[volume.restrict (Ioo c d)] bvACDeriv c d w :=
  (restrictSignedMeasureIoo_bvSingularPart hsub hw).2

/-- The distributional `BV` derivative of a constant function on `(c, d)` (`c < d`) vanishes. -/
theorem bvDeriv_const_eq_zero {c d : ℝ} (hcd : c < d) (r : ℝ) :
    bvDeriv c d (fun _ ↦ r) = 0 := by
  rw [(bvDeriv_of_absolutelyContinuousOnInterval hcd
    (LipschitzWith.const r).lipschitzOnWith.absolutelyContinuousOnInterval).2.2]
  ext s hs
  have hz : IntegrableOn (deriv fun _ : ℝ ↦ r) (Ioo c d) volume := by
    rw [deriv_const']; exact integrableOn_zero
  rw [lebesgueDensityMeasure_def,
    withDensityᵥ_apply ((integrable_lebesgueIoo_iff_integrableOn c d _).mpr hz) hs]
  simp [deriv_const']

/-- Open-set locality of `bvDeriv`, `bvSingularPart`, and `bvACDeriv`: if two `BV(a, b)` functions
agree almost everywhere on an open subset `U ⊆ (a, b)`, then their distributional derivatives and
singular parts have identical restrictions to `U` and their approximate derivatives agree almost
everywhere on `U`. -/
theorem bvSingularPart_and_bvACDeriv_restrict_open_congr_ae {a b : ℝ}
    {U : Set ℝ} (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo a b)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : MemBV volume (iooOpens a b) w₁)
    (hw₂ : MemBV volume (iooOpens a b) w₂) (hae : w₁ =ᵐ[volume.restrict U] w₂) :
    (bvDeriv a b w₁).restrict (((↑) : Ioo a b → ℝ) ⁻¹' U) =
      (bvDeriv a b w₂).restrict (((↑) : Ioo a b → ℝ) ⁻¹' U) ∧
    (bvSingularPart a b w₁).restrict (((↑) : Ioo a b → ℝ) ⁻¹' U) =
      (bvSingularPart a b w₂).restrict (((↑) : Ioo a b → ℝ) ⁻¹' U) ∧
    bvACDeriv a b w₁ =ᵐ[volume.restrict U] bvACDeriv a b w₂ := by
  let U_sub : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' U
  have hU_meas : MeasurableSet U_sub := hU_open.measurableSet.preimage measurable_subtype_coe
  let ν : SignedMeasure (Ioo a b) := bvDeriv a b w₁ - bvDeriv a b w₂
  let Q := {q : ℚ × ℚ // (q.1 : ℝ) < (q.2 : ℝ) ∧ Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ U}
  have hU_cov : U_sub = ⋃ q : Q, (((↑) : Ioo a b → ℝ) ⁻¹' Ioo (q.1.1 : ℝ) (q.1.2 : ℝ)) := by
    ext x; simp only [U_sub, mem_preimage, mem_iUnion]
    refine ⟨fun hxU ↦ ?_, fun ⟨q, hq⟩ ↦ q.2.2 hq⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x.1 hxU
    obtain ⟨q₁, hq₁_l, hq₁_r⟩ := exists_rat_btwn (sub_lt_self x.1 hr)
    obtain ⟨q₂, hq₂_l, hq₂_r⟩ := exists_rat_btwn (lt_add_of_pos_right x.1 hr)
    refine ⟨⟨(q₁, q₂), hq₁_r.trans hq₂_l, fun z hz ↦ hball ?_⟩, hq₁_r, hq₂_l⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hν_tv_U : ν.totalVariation U_sub = 0 := by
    rw [hU_cov]; refine measure_iUnion_null fun q ↦ ?_
    let c := (q.1.1 : ℝ); let d := (q.1.2 : ℝ)
    have hsub_cd : Ioo c d ⊆ Ioo a b := q.2.2.trans hU_sub
    have hae_cd : (w₁ - w₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)] (fun _ ↦ 0) :=
      (ae_restrict_of_ae_restrict_of_subset q.2.2 hae).mono fun x hx ↦ by simp [hx]
    have hres0 : restrictSignedMeasureIoo a b c d ν = 0 := by
      rw [show ν = bvDeriv a b (w₁ - w₂) from (bvDeriv_sub hw₁ hw₂).symm,
        (restrictSignedMeasureIoo_bvDeriv hsub_cd (hw₁.sub hw₂)).2,
        bvDeriv_congr_ae hae_cd, bvDeriv_const_eq_zero q.2.1 0]
    rw [← variation_restrictSignedMeasureIoo_univ ν, hres0, SignedMeasure.totalVariation_zero]
    simp
  let σ : SignedMeasure (Ioo a b) := bvSingularPart a b w₁ - bvSingularPart a b w₂
  let f : ℝ → ℝ := fun x ↦ bvACDeriv a b w₁ x - bvACDeriv a b w₂ x
  have hf_int : IntegrableOn f (Ioo a b) volume :=
    (integrableOn_bvACDeriv a b w₁).sub (integrableOn_bvACDeriv a b w₂)
  have hσ_ms : σ ⟂ᵥ (lebesgueIoo a b).toENNRealVectorMeasure := by
    dsimp only [σ]; rw [sub_eq_add_neg]
    exact (SignedMeasure.mutuallySingular_singularPart _ _).add_left
      (SignedMeasure.mutuallySingular_singularPart _ _).neg_left
  have htv_sum := (singular_add_lebesgueDensityMeasure_props hσ_ms hf_int).2.2.1
  rw [show σ + lebesgueDensityMeasure a b f = ν by
    dsimp only [ν, σ, f]
    rw [bvDeriv_eq_add_singularPart w₁, bvDeriv_eq_add_singularPart w₂,
      lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b w₁) (integrableOn_bvACDeriv a b w₂)]
    abel] at htv_sum
  have hsum0 : σ.totalVariation U_sub + (lebesgueDensityMeasure a b f).totalVariation U_sub = 0 :=
    by rw [← add_apply, ← htv_sum, hν_tv_U]
  obtain ⟨hσ_tv_U, hld_tv_U⟩ := add_eq_zero.mp hsum0
  have hres_zero {μ : SignedMeasure (Ioo a b)} (htv : μ.totalVariation U_sub = 0) :
      μ.restrict U_sub = 0 := by
    ext E hEm; rw [VectorMeasure.restrict_apply _ hU_meas hEm, zero_apply]
    have htv_inter : μ.totalVariation (E ∩ U_sub) = 0 := measure_mono_null inter_subset_right htv
    rw [SignedMeasure.totalVariation, add_apply] at htv_inter
    obtain ⟨hp0, hn0⟩ := add_eq_zero.mp htv_inter
    rw [μ.apply_eq_posPart_real_sub_negPart_real (hEm.inter hU_meas),
      measureReal_def, measureReal_def, hp0, hn0, ENNReal.toReal_zero, sub_self]
  have hsub_eq {μ₁ μ₂ : SignedMeasure (Ioo a b)} (hz : (μ₁ - μ₂).restrict U_sub = 0) :
      μ₁.restrict U_sub = μ₂.restrict U_sub := by
    ext E hEm; have h := congrArg (fun m : SignedMeasure (Ioo a b) ↦ m E) hz
    simp only [VectorMeasure.restrict_apply _ hU_meas hEm, sub_apply, zero_apply] at h ⊢
    linarith
  refine ⟨hsub_eq (hres_zero hν_tv_U), hsub_eq (hres_zero hσ_tv_U), ?_⟩
  have hld_res := hres_zero hld_tv_U
  have hind_int : IntegrableOn (U.indicator f) (Ioo a b) volume :=
    hf_int.indicator hU_open.measurableSet
  have hld_ind : lebesgueDensityMeasure a b (U.indicator f) =
      lebesgueDensityMeasure a b (fun _ ↦ 0) := by
    ext E hEm
    rw [lebesgueDensityMeasure_def, lebesgueDensityMeasure_def,
      withDensityᵥ_apply ((integrable_lebesgueIoo_iff_integrableOn a b _).mpr hind_int) hEm,
      withDensityᵥ_apply ((integrable_lebesgueIoo_iff_integrableOn a b _).mpr integrableOn_zero)
        hEm]
    simp only [integral_zero]
    rw [setIntegral_congr_fun hEm (g := U_sub.indicator fun x : Ioo a b ↦ f x.1)
        (fun x _ ↦ by by_cases hx : x.1 ∈ U <;> simp [U_sub, hx]),
      setIntegral_indicator hU_meas]
    have happ := congrArg (fun m : SignedMeasure (Ioo a b) ↦ m E) hld_res
    rwa [VectorMeasure.restrict_apply _ hU_meas hEm, zero_apply, lebesgueDensityMeasure_def,
      withDensityᵥ_apply ((integrable_lebesgueIoo_iff_integrableOn a b f).mpr hf_int)
        (hEm.inter hU_meas)] at happ
  filter_upwards [ae_restrict_mem hU_open.measurableSet,
    ae_restrict_of_ae_restrict_of_subset hU_sub
      (ae_eq_of_lebesgueDensityMeasure_eq hind_int integrableOn_zero hld_ind)] with x hxU hx0
  rw [indicator_of_mem hxU] at hx0; exact sub_eq_zero.mp hx0

/-- Agreement of `bvDeriv`, `bvSingularPart`, and `bvACDeriv` between `finitePartFun a b u` and
`rep.w` on `finiteLocus a b u` for any `rep : BVInftyRep a b u`. -/
theorem BVInftyRep.bvSingularPart_and_bvACDeriv_on_finiteLocus {a b : ℝ}
    {u : L0ERealIoo a b} (rep : BVInftyRep a b u) :
    (bvDeriv a b (finitePartFun a b u)).restrict (((↑) : Ioo a b → ℝ) ⁻¹' finiteLocus a b u) =
      (bvDeriv a b rep.w).restrict (((↑) : Ioo a b → ℝ) ⁻¹' finiteLocus a b u) ∧
    (bvSingularPart a b (finitePartFun a b u)).restrict
        (((↑) : Ioo a b → ℝ) ⁻¹' finiteLocus a b u) =
      (bvSingularPart a b rep.w).restrict (((↑) : Ioo a b → ℝ) ⁻¹' finiteLocus a b u) ∧
    bvACDeriv a b (finitePartFun a b u) =ᵐ[volume.restrict (finiteLocus a b u)]
      bvACDeriv a b rep.w :=
  bvSingularPart_and_bvACDeriv_restrict_open_congr_ae isOpen_finiteLocus
    finiteLocus_subset_Ioo rep.memBV_finitePartFun rep.memBV_w
    rep.finitePartFun_ae_eq_on_finiteLocus

/-- Every closed interval `[c, d] ⊆ (a, b) \ P.interiorPts` (`c ≤ d`) lies inside a single open
subinterval `P.subinterval i` of `P : IntervalPartition a b`. -/
theorem IntervalPartition.exists_Icc_subset_subinterval {a b c d : ℝ}
    (P : IntervalPartition a b) (hcd : c ≤ d) (hsub : Icc c d ⊆ Ioo a b \ P.interiorPts) :
    ∃ i : Fin P.m, Icc c d ⊆ P.subinterval i := by
  have hm : c ∈ ⋃ i, P.subinterval i := P.sdiff_interiorPts_eq_iUnion ▸ hsub ⟨le_rfl, hcd⟩
  obtain ⟨i, hci⟩ := mem_iUnion.mp hm
  have hd_lt : d < P.pts i.succ := by_contra fun hge ↦ by
    push Not at hge
    have hd_ioo : d ∈ Ioo a b := (hsub ⟨hcd, le_rfl⟩).1
    exact (hsub ⟨hci.2.le, hge⟩).2
      ⟨⟨((P.subinterval_props i).2 hci).1.trans hci.2, lt_of_le_of_lt hge hd_ioo.2⟩,
        i.succ, rfl⟩
  exact ⟨i, fun x hx ↦ ⟨hci.1.trans_le hx.1, hx.2.trans_lt hd_lt⟩⟩

/-- Gluing of localized flat-norm convergence across a finite partition: if `U ⊆ (a, b)` is a
union of subintervals of `P` and `flatNormOnOpen a b (Ioo c d) (μSeq k) → 0` on every `[c, d]`
(`c < d`) inside `U \ P.interiorPts`, then `flatNormOnOpen a b A (μSeq k) → 0` for every `A`
with `closure A` compact and `closure A ⊆ U \ P.interiorPts`. -/
theorem tendsto_flatNormOnOpen_of_subintervals {a b : ℝ} (P : IntervalPartition a b)
    {U : Set ℝ} (hU_sub : U ⊆ Ioo a b)
    (hU_subint : ∀ i : Fin P.m, (P.subinterval i ∩ U).Nonempty → P.subinterval i ⊆ U)
    {μSeq : ℕ → SignedMeasure (Ioo a b)}
    (hsub_tend : ∀ c d : ℝ, c < d → Icc c d ⊆ U \ P.interiorPts →
      Tendsto (fun k ↦ flatNormOnOpen a b (Ioo c d) (μSeq k)) atTop (𝓝 0))
    {A : Set ℝ} (hA_comp : IsCompact (closure A)) (hA_sub : closure A ⊆ U \ P.interiorPts) :
    Tendsto (fun k ↦ flatNormOnOpen a b A (μSeq k)) atTop (𝓝 0) := by
  classical
  have hcl_ioo : closure A ⊆ Ioo a b \ P.interiorPts :=
    fun x hx ↦ ⟨hU_sub (hA_sub hx).1, (hA_sub hx).2⟩
  let S_act : Finset (Fin P.m) := Finset.univ.filter fun i ↦
    (closure A ∩ Icc (P.pts i.castSucc) (P.pts i.succ)).Nonempty
  have hex_cd (i : Fin P.m) (hi : i ∈ S_act) :
      ∃ c d : ℝ, c < d ∧ Icc c d ⊆ P.subinterval i ∧ Icc c d ⊆ U \ P.interiorPts ∧
        closure A ∩ Icc (P.pts i.castSucc) (P.pts i.succ) ⊆ Ioo c d := by
    let K_i := closure A ∩ Icc (P.pts i.castSucc) (P.pts i.succ)
    have hne : K_i.Nonempty := (Finset.mem_filter.mp hi).2
    have hK_comp : IsCompact K_i := hA_comp.inter_right isClosed_Icc
    have hK_sub : K_i ⊆ P.subinterval i := fun x ⟨hxA, hxI⟩ ↦
      ⟨lt_of_le_of_ne hxI.1 fun heq ↦ (hcl_ioo hxA).2 ⟨(hcl_ioo hxA).1, i.castSucc, heq⟩,
        lt_of_le_of_ne hxI.2 fun heq ↦ (hcl_ioo hxA).2 ⟨(hcl_ioo hxA).1, i.succ, heq.symm⟩⟩
    have hinf_sub : P.pts i.castSucc < sInf K_i ∧ sInf K_i < P.pts i.succ :=
      hK_sub (hK_comp.sInf_mem hne)
    have hsup_sub : P.pts i.castSucc < sSup K_i ∧ sSup K_i < P.pts i.succ :=
      hK_sub (hK_comp.sSup_mem hne)
    obtain ⟨z₀, hz₀⟩ := hne
    have hle : sInf K_i ≤ sSup K_i :=
      (csInf_le hK_comp.bddBelow hz₀).trans (le_csSup hK_comp.bddAbove hz₀)
    have hP_U : P.subinterval i ⊆ U := hU_subint i ⟨z₀, hK_sub hz₀, (hA_sub hz₀.1).1⟩
    let c := (P.pts i.castSucc + sInf K_i) / 2
    let d := (sSup K_i + P.pts i.succ) / 2
    have hcd_P : Icc c d ⊆ P.subinterval i :=
      fun x hx ↦ ⟨by dsimp [c] at hx; linarith [hinf_sub.1, hx.1],
        by dsimp [d] at hx; linarith [hsup_sub.2, hx.2]⟩
    refine ⟨c, d, by dsimp [c, d]; linarith [hinf_sub.1, hsup_sub.2, hle], hcd_P,
      fun x hx ↦ ⟨hP_U (hcd_P hx), fun hm ↦
        (P.sdiff_interiorPts_eq_iUnion.symm.subset (mem_iUnion.mpr ⟨i, hcd_P hx⟩)).2 hm⟩,
      fun x hx ↦ ⟨lt_of_lt_of_le (by dsimp [c]; linarith [hinf_sub.1])
          (csInf_le hK_comp.bddBelow hx),
        lt_of_le_of_lt (le_csSup hK_comp.bddAbove hx) (by dsimp [d]; linarith [hsup_sub.2])⟩⟩
  let c_of : Fin P.m → ℝ := fun i ↦ if hi : i ∈ S_act then (hex_cd i hi).choose else 0
  let d_of : Fin P.m → ℝ := fun i ↦
    if hi : i ∈ S_act then (hex_cd i hi).choose_spec.choose else 0
  have hsum_tend : Tendsto (fun k ↦ ∑ i ∈ S_act, flatNormOnOpen a b (Ioo (c_of i) (d_of i))
      (μSeq k)) atTop (𝓝 0) := by
    have hind : ∀ F : Finset (Fin P.m), F ⊆ S_act →
        Tendsto (fun k ↦ ∑ i ∈ F, flatNormOnOpen a b (Ioo (c_of i) (d_of i)) (μSeq k))
          atTop (𝓝 0) :=
      Finset.induction (fun _ ↦ by simp) fun i G hiG ih hsubG ↦ by
        have hi : i ∈ S_act := hsubG (Finset.mem_insert_self i G)
        have hi_t : Tendsto (fun k ↦ flatNormOnOpen a b (Ioo (c_of i) (d_of i)) (μSeq k))
            atTop (𝓝 0) := by
          dsimp only [c_of, d_of]; rw [dite_eq_left hi, dite_eq_left hi]
          exact hsub_tend _ _ (hex_cd i hi).choose_spec.choose_spec.1
            (hex_cd i hi).choose_spec.choose_spec.2.2.1
        simpa [Finset.sum_insert hiG] using
          hi_t.add (ih fun x hx ↦ hsubG (Finset.mem_insert_of_mem hx))
    exact hind S_act Subset.rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
    (fun k ↦ (flatNormOnOpen_nonneg_and_le_radonNorm A (μSeq k)).1) fun k ↦ ?_
  rw [flatNormOnOpen_def]
  refine csSup_le ⟨0, 0, ⟨(LipschitzWith.const 0).weaken zero_le_one, fun _ ↦ by simp,
    fun _ _ ↦ rfl⟩, by simp⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  have hφ_cl : ∀ x ∉ closure A, φ x = 0 := fun x hx ↦
    hφ.2.2 x fun hm ↦ hx (subset_closure hm.1)
  let φ_pc : Fin P.m → ℝ → ℝ := fun i ↦ (P.subinterval i).indicator φ
  have hφ_pc_test (i : Fin P.m) (hi : i ∈ S_act) :
      IsFlatTestFunOn (Ioo (c_of i) (d_of i) ∩ Ioo a b) (φ_pc i) := by
    have hsp := (hex_cd i hi).choose_spec.choose_spec
    have hc_eq : c_of i = (hex_cd i hi).choose := dite_eq_left hi
    have hd_eq : d_of i = (hex_cd i hi).choose_spec.choose := dite_eq_left hi
    rw [hc_eq, hd_eq]
    set c := (hex_cd i hi).choose; set d := (hex_cd i hi).choose_spec.choose
    have hsupp : ∀ x ∉ Ioo c d, φ_pc i x = 0 := fun x hx ↦ by
      dsimp only [φ_pc]
      by_cases hxP : x ∈ P.subinterval i
      · rw [indicator_of_mem hxP]
        exact hφ_cl x fun hxA ↦ hx (hsp.2.2.2 ⟨hxA, Ioo_subset_Icc_self hxP⟩)
      · exact indicator_of_notMem hxP φ
    have hl_zero : φ (P.pts i.castSucc) = 0 := hφ_cl _ fun hm ↦
      (hcl_ioo hm).2 ⟨(hcl_ioo hm).1, i.castSucc, rfl⟩
    have hr_zero : φ (P.pts i.succ) = 0 := hφ_cl _ fun hm ↦
      (hcl_ioo hm).2 ⟨(hcl_ioo hm).1, i.succ, rfl⟩
    have haux (u v : ℝ) (huv : u ≤ v) : |φ_pc i u - φ_pc i v| ≤ v - u := by
      dsimp only [φ_pc]
      by_cases huP : u ∈ P.subinterval i <;> by_cases hvP : v ∈ P.subinterval i
      · rw [indicator_of_mem huP, indicator_of_mem hvP]
        exact (by simpa [Real.dist_eq] using hφ.1.dist_le_mul u v : |φ u - φ v| ≤ |u - v|).trans_eq
          (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)])
      · rw [indicator_of_mem huP, indicator_of_notMem hvP, sub_zero]
        have hvge : P.pts i.succ ≤ v := by_contra fun hlt ↦
          hvP ⟨huP.1.trans_le huv, not_le.mp hlt⟩
        have h1 : |φ u - φ (P.pts i.succ)| ≤ |u - P.pts i.succ| := by
          simpa [Real.dist_eq] using hφ.1.dist_le_mul u (P.pts i.succ)
        rw [hr_zero, sub_zero, abs_of_neg (sub_neg.mpr huP.2)] at h1
        exact h1.trans (by linarith)
      · rw [indicator_of_notMem huP, indicator_of_mem hvP, zero_sub, abs_neg]
        have hule : u ≤ P.pts i.castSucc := by_contra fun hgt ↦
          huP ⟨not_le.mp hgt, huv.trans_lt hvP.2⟩
        have h1 : |φ v - φ (P.pts i.castSucc)| ≤ |v - P.pts i.castSucc| := by
          simpa [Real.dist_eq] using hφ.1.dist_le_mul v (P.pts i.castSucc)
        rw [hl_zero, sub_zero, abs_of_pos (sub_pos.mpr hvP.1)] at h1
        exact h1.trans (by linarith)
      · rw [indicator_of_notMem huP, indicator_of_notMem hvP, sub_self, abs_zero]
        exact sub_nonneg.mpr huv
    have hlip : LipschitzWith 1 (φ_pc i) := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rcases le_total x y with hxy | hyx
      · exact (haux x y hxy).trans_eq (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)])
      · rw [abs_sub_comm]; exact (haux y x hyx).trans_eq (abs_of_nonneg (sub_nonneg.mpr hyx)).symm
    exact ⟨hlip, fun x ↦ by
      dsimp only [φ_pc]; by_cases hx : x ∈ P.subinterval i
      · rw [indicator_of_mem hx]; exact hφ.2.1 x
      · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one,
      fun x hx ↦ hsupp x fun hm ↦
        hx ⟨hm, (P.subinterval_props i).2 (hsp.2.1 (Ioo_subset_Icc_self hm))⟩⟩
  have hsum_eq_φ : ∀ x ∈ Ioo a b, φ x = (∑ i ∈ S_act, φ_pc i) x := fun x hx ↦ by
    rw [Finset.sum_apply]
    by_cases hx_int : x ∈ P.interiorPts
    · rw [hφ_cl x fun hm ↦ (hcl_ioo hm).2 hx_int, Finset.sum_eq_zero fun i _ ↦
        indicator_of_notMem (fun hxi ↦
          (P.sdiff_interiorPts_eq_iUnion.symm.subset (mem_iUnion.mpr ⟨i, hxi⟩)).2 hx_int) φ]
    · have hm : x ∈ ⋃ i, P.subinterval i := P.sdiff_interiorPts_eq_iUnion ▸ ⟨hx, hx_int⟩
      obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp hm
      have hother : ∀ i ∈ S_act, i ≠ i₀ → φ_pc i x = 0 := fun i _ hne ↦
        indicator_of_notMem
          (fun hxi ↦ Set.disjoint_left.mp (P.pairwise_disjoint_subinterval hne) hxi hxi₀) φ
      by_cases hi₀ : i₀ ∈ S_act
      · rw [Finset.sum_eq_single i₀ (fun i hi hne ↦ hother i hi hne) fun hnot ↦ (hnot hi₀).elim]
        exact (indicator_of_mem hxi₀ φ).symm
      · rw [Finset.sum_eq_zero fun i hi ↦ hother i hi fun heq ↦ hi₀ (heq ▸ hi)]
        exact hφ_cl x fun hm ↦ hi₀ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, x, hm, Ioo_subset_Icc_self hxi₀⟩)
  have hint_pc (i : Fin P.m) (hi : i ∈ S_act) :
      Integrable (fun x : Ioo a b ↦ φ_pc i x.1) (μSeq k).totalVariation :=
    integrable_of_continuousOn_bounded (hφ_pc_test i hi).1.continuous.continuousOn
      fun x _ ↦ (hφ_pc_test i hi).2.1 x
  have hsum_int : signedIntegralIoo (μSeq k) φ =
      ∑ i ∈ S_act, signedIntegralIoo (μSeq k) (φ_pc i) := by
    rw [signedIntegralIoo_congr (μSeq k) hsum_eq_φ]
    have hind : ∀ F : Finset (Fin P.m), F ⊆ S_act →
        signedIntegralIoo (μSeq k) (∑ i ∈ F, φ_pc i) =
          ∑ i ∈ F, signedIntegralIoo (μSeq k) (φ_pc i) ∧
        Integrable (fun x : Ioo a b ↦ (∑ i ∈ F, φ_pc i) x.1) (μSeq k).totalVariation := by
      refine Finset.induction
        (fun _ ↦ ⟨by simp [signedIntegralIoo_zero_fun], integrable_zero _ _ _⟩)
        fun j G hjG ih hsubG ↦ ?_
      have hjS : j ∈ S_act := hsubG (Finset.mem_insert_self j G)
      obtain ⟨ih_eq, ih_int⟩ := ih (fun x hx ↦ hsubG (Finset.mem_insert_of_mem hx))
      rw [Finset.sum_insert hjG, Finset.sum_insert hjG,
        signedIntegralIoo_add (μSeq k) (hint_pc j hjS) ih_int, ih_eq]
      exact ⟨rfl, (hint_pc j hjS).add ih_int⟩
    exact (hind S_act Subset.rfl).1
  rw [hsum_int]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [flatNormOnOpen_def]
  have hbdd : BddAbove {r : ℝ | ∃ ψ : ℝ → ℝ,
      IsFlatTestFunOn (Ioo (c_of i) (d_of i) ∩ Ioo a b) ψ ∧
        r = |signedIntegralIoo (μSeq k) ψ|} := by
    refine ⟨(μSeq k).radonNorm, ?_⟩; rintro _ ⟨ψ, hψ, rfl⟩
    simpa using abs_signedIntegralIoo_le_radonNorm_mul (μSeq k) fun x _ ↦ hψ.2.1 x
  exact le_csSup hbdd ⟨φ_pc i, hφ_pc_test i hi, rfl⟩

end Papers.arxiv_2106_06470
