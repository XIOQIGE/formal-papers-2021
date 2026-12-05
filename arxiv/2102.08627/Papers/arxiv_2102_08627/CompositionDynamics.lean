/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.IntervalMap.LasotaYorke.ConvexMap
public import Papers.arxiv_2102_08627.PiecewiseLinearComp

import PaperLib.Dynamics.IntervalMap.BranchEntropy
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Invariant Measures, Exactness, Entropy, and Explicit Densities for Greedy Compositions

Formalizes the ergodic-theoretic and entropy results for compositions of greedy
$\beta$-transformations and single real-base $\beta$-transformations from
É. Charlier, C. Cisternino, and K. Dajani, *Dynamical behavior of alternate base expansions*
(`arXiv:2102.08627v1`):

1. **Constant-slope Lasota–Yorke bridge**: every `IsConstSlopePartitionMap F a s` satisfies
   `IsLasotaYorkeMap F a` with explicit branch top, inverse branch, weight `s⁻¹`, and
   `lyPerronFrobeniusOp F a = constSlopePF a s`.
2. **Full support and Rokhlin entropy**: when `F x = s * x` on `[0, 1 / s)`, the invariant AC
   probability measure is equivalent to Lebesgue measure with a uniformly positive bounded antitone
   density, and its Kolmogorov–Sinai entropy equals `ENNReal.ofReal (Real.log s)`.
3. **Greedy composition and single-base dynamics**: existence, uniqueness, Lebesgue equivalence,
   bounded antitone positive density, Rokhlin exactness, ergodicity, and entropy for
   `seqGreedyMeasure` and `realBetaMeasure`, plus Lebesgue non-singularity of `betaMap β` and the
   Lebesgue zero–one law for invariant sets of `seqGreedyCompose β n`.
4. **Góra's explicit density formula and `racine13Base` worked example**: identification of
   `seqGreedyMeasure` and its Radon–Nikodym derivative with `C⁻¹ * goraUnnormDensity`, instantiated
   to `racine13Base = ((1 + √13)/2, (5 + √13)/6)`.

## Main declarations

- `IsConstSlopePartitionMap.isLasotaYorkeMap`, `IsConstSlopePartitionMap.lyBranchTop_eq`,
  `IsConstSlopePartitionMap.lyBranchInv_eq`, `IsConstSlopePartitionMap.lyBranchWeight_eq`,
  `IsConstSlopePartitionMap.lyPerronFrobeniusOp_eq_constSlopePF`.
- `IsConstSlopePartitionMap.exists_pos_lower_bound_density_and_equiv`,
  `IsConstSlopePartitionMap.kolmogorovSinaiEntropy_eq_log_slope`.
- `existsUnique_seqGreedyMeasure`, `seqGreedyMeasure`, `isProbabilityMeasure_seqGreedyMeasure`,
  `seqGreedyMeasure_ac_leb`, `leb_ac_seqGreedyMeasure`, `measurePreserving_seqGreedyMeasure`,
  `eq_seqGreedyMeasure_of_ac`, `exists_bounded_antitone_density_seqGreedyMeasure`,
  `isExact_seqGreedyMeasure`, `ergodic_seqGreedyMeasure`, `kolmogorovSinaiEntropy_seqGreedyMeasure`.
- `existsUnique_realBetaMeasure`, `realBetaMeasure`, `isProbabilityMeasure_realBetaMeasure`,
  `measurePreserving_realBetaMeasure`, `eq_realBetaMeasure_of_ac`, `realBetaMeasure_equiv_leb`,
  `isExact_realBetaMeasure`, `ergodic_realBetaMeasure`, `kolmogorovSinaiEntropy_realBetaMeasure`.
- `betaMap_nonsingular_leb`, `leb_eq_zero_or_one_of_preimage_seqGreedyCompose`.
- `goraDensity_eq_seqGreedyMeasure`, `seqGreedyMeasure_racine13Base_density`,
  `seqGreedyMeasure_racine13Base_Ico` (all in `namespace Papers.«arxiv-2102.08627»`).

## Source correspondence

In `Charlier-Cisternino-Dajani.tex` (`arXiv:2102.08627v1`):
- Section 2.2 (`Thm : uniqueMeasure`, line 148; `Rem : NonSing`, line 153):
  `existsUnique_realBetaMeasure`, `realBetaMeasure`, `realBetaMeasure_equiv_leb`,
  `ergodic_realBetaMeasure`, `isExact_realBetaMeasure`, `kolmogorovSinaiEntropy_realBetaMeasure`,
  `betaMap_nonsingular_leb`.
- Section 4.1 (`Thm : mu`, line 952; `Cor : lambda`, line 963): `existsUnique_seqGreedyMeasure`,
  `seqGreedyMeasure`, `seqGreedyMeasure_ac_leb`, `leb_ac_seqGreedyMeasure`,
  `exists_bounded_antitone_density_seqGreedyMeasure`, `isExact_seqGreedyMeasure`,
  `kolmogorovSinaiEntropy_seqGreedyMeasure`, `leb_eq_zero_or_one_of_preimage_seqGreedyCompose`.
- Section 4.3 (`Pro : Density-Mu-i`, line 1191; worked example, lines 1259–1265):
  `goraDensity_eq_seqGreedyMeasure`, `seqGreedyMeasure_racine13Base_density`,
  `seqGreedyMeasure_racine13Base_Ico`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_08627

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

open Dynamics

/-! ### Local subspace-Lebesgue helpers -/

section SubspaceLebesgueHelpers
private lemma measurableEmbedding_icoVal :
    MeasurableEmbedding (Subtype.val : Ico (0 : ℝ) 1 → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ico
private lemma isProbabilityMeasure_restrictIcoMeasure_volume :
    IsProbabilityMeasure (restrictIcoMeasure (volume : Measure ℝ)) :=
  ⟨by rw [restrictIcoMeasure_apply _ MeasurableSet.univ, Subtype.coe_image_univ,
        Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩
private lemma liftIcoMeasure_restrictIcoMeasure_volume :
    liftIcoMeasure (restrictIcoMeasure (volume : Measure ℝ)) = volume.restrict (Ico (0 : ℝ) 1) := by
  ext A hA
  rw [liftIcoMeasure_apply _ hA, restrictIcoMeasure_apply _ (hA.preimage measurable_subtype_coe),
    Subtype.image_preimage_coe, Measure.restrict_apply hA, inter_comm]
private lemma ae_restrictIcoMeasure_of_ae_Ico {P : ℝ → Prop}
    (h : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)), P y) :
    ∀ᵐ x ∂(restrictIcoMeasure (volume : Measure ℝ)), P x.1 := by
  rwa [← liftIcoMeasure_restrictIcoMeasure_volume, liftIcoMeasure_def,
    measurableEmbedding_icoVal.ae_map_iff] at h
private lemma integrable_restrictIcoMeasure_iff {f : ℝ → ℝ} :
    Integrable (fun x : Ico (0 : ℝ) 1 ↦ f x.1) (restrictIcoMeasure (volume : Measure ℝ)) ↔
      IntegrableOn f (Ico (0 : ℝ) 1) volume := by
  rw [IntegrableOn, ← liftIcoMeasure_restrictIcoMeasure_volume, liftIcoMeasure_def,
    measurableEmbedding_icoVal.integrable_map_iff]; rfl
private lemma integral_restrictIcoMeasure (f : ℝ → ℝ) :
    ∫ x : Ico (0 : ℝ) 1, f x.1 ∂(restrictIcoMeasure (volume : Measure ℝ)) =
      ∫ y in Ico (0 : ℝ) 1, f y := by
  rw [← liftIcoMeasure_restrictIcoMeasure_volume, liftIcoMeasure_def,
    measurableEmbedding_icoVal.integral_map]
private lemma setIntegral_restrictIcoMeasure (f : ℝ → ℝ) {E : Set (Ico (0 : ℝ) 1)}
    (hE : MeasurableSet E) :
    ∫ x in E, f x.1 ∂(restrictIcoMeasure (volume : Measure ℝ)) = ∫ y in Subtype.val '' E, f y := by
  have hImg := measurableEmbedding_icoVal.measurableSet_image.mpr hE
  have hsub : Subtype.val '' E ⊆ Ico (0 : ℝ) 1 := by rintro _ ⟨x, _, rfl⟩; exact x.2
  rw [← inter_eq_left.mpr hsub, ← Measure.restrict_restrict hImg,
    ← liftIcoMeasure_restrictIcoMeasure_volume, liftIcoMeasure_def,
    measurableEmbedding_icoVal.setIntegral_map, Set.preimage_image_eq E Subtype.val_injective]
private lemma withDensity_restrictIcoMeasure_apply {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume)
    (hnn : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)), 0 ≤ f y)
    {E : Set (Ico (0 : ℝ) 1)} (hE : MeasurableSet E) :
    ((restrictIcoMeasure (volume : Measure ℝ)).withDensity fun x ↦ ENNReal.ofReal (f x.1)) E =
      ENNReal.ofReal (∫ y in Subtype.val '' E, f y) := by
  rw [withDensity_apply _ hE,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_restrictIcoMeasure_iff.mpr hf).integrableOn
      (ae_restrict_of_ae (ae_restrictIcoMeasure_of_ae_Ico hnn)),
    setIntegral_restrictIcoMeasure f hE]
private lemma withDensity_restrictIcoMeasure_real_apply {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (0 : ℝ) 1) volume)
    (hnn : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)), 0 ≤ f y)
    {E : Set (Ico (0 : ℝ) 1)} (hE : MeasurableSet E) :
    ((restrictIcoMeasure (volume : Measure ℝ)).withDensity fun x ↦ ENNReal.ofReal (f x.1)).real E =
      ∫ y in Subtype.val '' E, f y := by
  have hsub : Subtype.val '' E ⊆ Ico (0 : ℝ) 1 := by rintro _ ⟨x, _, rfl⟩; exact x.2
  rw [measureReal_def, withDensity_restrictIcoMeasure_apply hf hnn hE,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hsub hnn))]
private lemma setIntegral_withDensity_ofReal_Ico {f : ℝ → ℝ} (hf_meas : Measurable f)
    {E : Set (Ico (0 : ℝ) 1)} (hE : MeasurableSet E) (g : Ico (0 : ℝ) 1 → ℝ) :
    ∫ x in E, g x ∂((restrictIcoMeasure (volume : Measure ℝ)).withDensity
        fun x ↦ ENNReal.ofReal (f x.1)) =
      ∫ x in E, (ENNReal.ofReal (f x.1)).toReal • g x
        ∂(restrictIcoMeasure (volume : Measure ℝ)) := by
  rw [restrict_withDensity hE]
  exact integral_withDensity_eq_integral_toReal_smul₀
    (f := fun x : Ico (0 : ℝ) 1 ↦ ENNReal.ofReal (f x.1))
    (ENNReal.measurable_ofReal.comp (hf_meas.comp measurable_subtype_coe)).aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g
private lemma integral_withDensity_ofReal_Ico {f : ℝ → ℝ} (hf_meas : Measurable f)
    (g : Ico (0 : ℝ) 1 → ℝ) :
    ∫ x, g x ∂((restrictIcoMeasure (volume : Measure ℝ)).withDensity
        fun x ↦ ENNReal.ofReal (f x.1)) =
      ∫ x, (ENNReal.ofReal (f x.1)).toReal • g x ∂(restrictIcoMeasure (volume : Measure ℝ)) := by
  simpa only [setIntegral_univ] using
    setIntegral_withDensity_ofReal_Ico hf_meas MeasurableSet.univ g
private lemma integrableOn_of_measurable_bounded {f : ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hbdd : ∀ x ∈ Ico (0 : ℝ) 1, |f x| ≤ B) :
    IntegrableOn f (Ico (0 : ℝ) 1) volume :=
  Integrable.mono'
    (integrableOn_const (C := B) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
    hf.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hbdd x hx)
private lemma image_val_preimage_restrictIcoMap {F : ℝ → ℝ}
    (hF : MapsTo F (Ico (0 : ℝ) 1) (Ico 0 1)) (B : Set (Ico (0 : ℝ) 1)) :
    Subtype.val '' (restrictIcoMap F ⁻¹' B) = F ⁻¹' (Subtype.val '' B) ∩ Ico (0 : ℝ) 1 := by
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨restrictIcoMap F x, hx, coe_restrictIcoMap_of_mapsTo hF x⟩, x.2⟩
  · rintro ⟨⟨z, hzB, hzy⟩, hy⟩
    have hEq : restrictIcoMap F ⟨y, hy⟩ = z :=
      Subtype.ext ((coe_restrictIcoMap_of_mapsTo hF ⟨y, hy⟩).trans hzy.symm)
    exact ⟨⟨y, hy⟩, by simpa only [mem_preimage, hEq] using hzB, rfl⟩
end SubspaceLebesgueHelpers

/-! ### 1. Bridge from `IsConstSlopePartitionMap` to `IsLasotaYorkeMap` and `constSlopePF` -/

namespace IsConstSlopePartitionMap
variable {F : ℝ → ℝ} {K : ℕ} {a : Fin (K + 1) → ℝ} {s : ℝ}
private lemma derivWithin_branch (hF : IsConstSlopePartitionMap F a s) (k : Fin K) :
    derivWithin F (Ico (a k.castSucc) (a k.succ)) (a k.castSucc) = s := by
  have hlt : a k.castSucc < a k.succ := hF.strictMono_breakpoint k.castSucc_lt_succ
  have haff : HasDerivWithinAt (fun x : ℝ ↦ s * (x - a k.castSucc)) s
      (Ico (a k.castSucc) (a k.succ)) (a k.castSucc) := by
    simpa only [mul_one] using
      (((hasDerivAt_id' (a k.castSucc)).sub_const (a k.castSucc)).const_mul s).hasDerivWithinAt
  exact (haff.congr (fun _ hx ↦ hF.apply_on_branch k hx)
      (hF.apply_on_branch k (left_mem_Ico.mpr hlt))).derivWithin
    (uniqueDiffOn_Ico (a k.castSucc) (a k.succ) _ (left_mem_Ico.mpr hlt))
/-- Every constant-slope partition map `IsConstSlopePartitionMap F a s` is a Lasota–Yorke
piecewise convex expanding map `IsLasotaYorkeMap F a`. -/
theorem isLasotaYorkeMap (hF : IsConstSlopePartitionMap F a s) : IsLasotaYorkeMap F a := by
  rw [isLasotaYorkeMap_iff]
  refine ⟨hF.numBranches_pos, hF.breakpoint_zero, hF.breakpoint_last, hF.strictMono_breakpoint,
    hF.mapsTo_Ico, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k _ ↦ ?_⟩
  · have haff : ConvexOn ℝ (Ico (a k.castSucc) (a k.succ))
        (fun x : ℝ ↦ s * (x - a k.castSucc)) :=
      ((convexOn_id (convex_Ico _ _)).sub
        (concaveOn_const (a k.castSucc) (convex_Ico _ _))).smul hF.slope_pos.le
    exact haff.congr fun _ hx ↦ (hF.apply_on_branch k hx).symm
  · rw [hF.apply_on_branch k (left_mem_Ico.mpr (hF.strictMono_breakpoint k.castSucc_lt_succ)),
      sub_self, mul_zero]
  · rw [hF.derivWithin_branch k]; exact hF.slope_pos
  · rw [hF.derivWithin_branch k]; exact hF.one_lt_slope
private lemma branch_inv_mem (hF : IsConstSlopePartitionMap F a s) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (s * (a k.succ - a k.castSucc))) :
    a k.castSucc + t / s ∈ Ico (a k.castSucc) (a k.succ) :=
  ⟨le_add_of_nonneg_right (div_nonneg ht.1 hF.slope_pos.le), by
    linarith [(div_lt_iff₀ hF.slope_pos).mpr
      (by linarith [ht.2] : t < (a k.succ - a k.castSucc) * s)]⟩
/-- For a constant-slope partition map, the `k`-th branch image top `lyBranchTop F a k` equals
`s * (a k.succ - a k.castSucc)`. -/
theorem lyBranchTop_eq (hF : IsConstSlopePartitionMap F a s) (k : Fin K) :
    lyBranchTop F a k = s * (a k.succ - a k.castSucc) := by
  have hs0 : 0 < s := hF.slope_pos
  have himg : F '' Ico (a k.castSucc) (a k.succ) = Ico (0 : ℝ) (s * (a k.succ - a k.castSucc)) := by
    refine Subset.antisymm (fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hF.apply_on_branch k hx ▸
      ⟨mul_nonneg hs0.le (sub_nonneg.mpr hx.1),
        mul_lt_mul_of_pos_left (sub_lt_sub_right hx.2 _) hs0⟩)
      fun t ht ↦ ⟨a k.castSucc + t / s, hF.branch_inv_mem k ht, by
        rw [hF.apply_on_branch k (hF.branch_inv_mem k ht), add_sub_cancel_left,
          mul_div_cancel₀ _ hs0.ne']⟩
  have hEq : Ico (0 : ℝ) (lyBranchTop F a k) = Ico (0 : ℝ) (s * (a k.succ - a k.castSucc)) :=
    (hF.isLasotaYorkeMap.image_branch_eq_Ico k).symm.trans himg
  refine le_antisymm (not_lt.mp fun hgt ↦ ?_) (not_lt.mp fun hgt ↦ ?_)
  · have hm : s * (a k.succ - a k.castSucc) ∈ Ico (0 : ℝ) (lyBranchTop F a k) :=
      ⟨(hF.branch_img_pos k).le, hgt⟩
    rw [hEq] at hm; exact lt_irrefl _ hm.2
  · have hm : lyBranchTop F a k ∈ Ico (0 : ℝ) (s * (a k.succ - a k.castSucc)) :=
      ⟨(hF.isLasotaYorkeMap.lyBranchTop_pos k).le, hgt⟩
    rw [← hEq] at hm; exact lt_irrefl _ hm.2
/-- On `[0, s * (a k.succ - a k.castSucc))`, the `k`-th Lasota–Yorke inverse branch of a
constant-slope partition map equals `t ↦ a k.castSucc + t / s`. -/
theorem lyBranchInv_eq (hF : IsConstSlopePartitionMap F a s) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (s * (a k.succ - a k.castSucc))) :
    lyBranchInv F a k t = a k.castSucc + t / s := by
  have hx := hF.branch_inv_mem k ht
  have hFx : F (a k.castSucc + t / s) = t := by
    rw [hF.apply_on_branch k hx, add_sub_cancel_left, mul_div_cancel₀ _ hF.slope_pos.ne']
  simpa only [hFx] using hF.isLasotaYorkeMap.lyBranchInv_apply k hx
/-- On `[0, s * (a k.succ - a k.castSucc))`, the `k`-th Lasota–Yorke branch weight of a
constant-slope partition map equals `s⁻¹`. -/
theorem lyBranchWeight_eq (hF : IsConstSlopePartitionMap F a s) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (s * (a k.succ - a k.castSucc))) :
    lyBranchWeight F a k t = s⁻¹ := by
  have hd1 : HasDerivWithinAt (lyBranchInv F a k) (lyBranchWeight F a k t) (Ioi t) t :=
    (hF.isLasotaYorkeMap.hasDerivWithinAt_lyBranchInv k (hF.lyBranchTop_eq k ▸ ht)).Ioi_of_Ici
  have hlin : HasDerivWithinAt (fun u : ℝ ↦ a k.castSucc + u / s) s⁻¹ (Ioi t) t := by
    simpa only [one_div] using
      (((hasDerivAt_id' t).div_const s).const_add (a k.castSucc)).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (lyBranchInv F a k) s⁻¹ (Ioi t) t := by
    refine hlin.congr_of_eventuallyEq ?_ (hF.lyBranchInv_eq k ht)
    filter_upwards [Ioo_mem_nhdsGT ht.2] with u hu
    exact hF.lyBranchInv_eq k ⟨ht.1.trans hu.1.le, hu.2⟩
  rw [← hd1.derivWithin (uniqueDiffWithinAt_Ioi t), hd2.derivWithin (uniqueDiffWithinAt_Ioi t)]
/-- The Lasota–Yorke Perron–Frobenius operator `lyPerronFrobeniusOp F a` of a constant-slope
partition map coincides pointwise on `ℝ` with `constSlopePF a s`. -/
theorem lyPerronFrobeniusOp_eq_constSlopePF (hF : IsConstSlopePartitionMap F a s)
    (f : ℝ → ℝ) (x : ℝ) :
    lyPerronFrobeniusOp F a f x = constSlopePF a s f x := by
  rw [lyPerronFrobeniusOp_apply, constSlopePF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hF.lyBranchTop_eq k]
  by_cases hx : x ∈ Ico (0 : ℝ) (s * (a k.succ - a k.castSucc))
  · rw [indicator_of_mem hx, indicator_of_mem hx, hF.lyBranchInv_eq k hx,
      hF.lyBranchWeight_eq k hx, mul_comm]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

/-! ### 2. Full support, Lebesgue equivalence, and Rokhlin entropy -/

private lemma half_le_of_antitone_integral_one {f : ℝ → ℝ} {M : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ f x)
    (hf_bdd : ∀ x ∈ Ico (0 : ℝ) 1, f x ≤ M) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf_one : ∫ x in Ico (0 : ℝ) 1, f x = 1) :
    0 < M ∧ ∀ x ∈ Ico (0 : ℝ) (1 / (2 * M)), (1 : ℝ) / 2 ≤ f x := by
  have hf_int : IntegrableOn f (Ico (0 : ℝ) 1) volume :=
    integrableOn_of_measurable_bounded hf_meas fun x hx ↦ by
      rw [abs_of_nonneg (hf_nn x hx)]; exact hf_bdd x hx
  have hconst_int : ∀ {u v c : ℝ}, IntegrableOn (fun _ : ℝ ↦ c) (Ico u v) volume := fun {_ _ _} ↦
    integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have h1_le_M : 1 ≤ M := by
    have hle := setIntegral_mono_on hf_int hconst_int measurableSet_Ico hf_bdd
    rwa [hf_one, setIntegral_const, smul_eq_mul, Real.volume_real_Ico, sub_zero,
      max_eq_left zero_le_one, one_mul] at hle
  have hM_pos : 0 < M := zero_lt_one.trans_le h1_le_M
  let δ : ℝ := 1 / (2 * M)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt1 : δ < 1 := by dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
  refine ⟨hM_pos, fun x hx ↦ not_lt.mp fun hlt ↦ ?_⟩
  have hdisj : Disjoint (Ico (0 : ℝ) δ) (Ico δ 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hsplit : ∫ y in Ico (0 : ℝ) 1, f y = (∫ y in Ico (0 : ℝ) δ, f y) + ∫ y in Ico δ 1, f y := by
    rw [← Ico_union_Ico_eq_Ico hδ_pos.le hδ_lt1.le, setIntegral_union hdisj measurableSet_Ico
      (hf_int.mono_set (Ico_subset_Ico_right hδ_lt1.le))
      (hf_int.mono_set (Ico_subset_Ico_left hδ_pos.le))]
  have hleft : ∫ y in Ico (0 : ℝ) δ, f y ≤ δ * M := by
    have hle := setIntegral_mono_on (hf_int.mono_set (Ico_subset_Ico_right hδ_lt1.le)) hconst_int
      measurableSet_Ico fun y hy ↦ hf_bdd y ⟨hy.1, hy.2.trans hδ_lt1⟩
    rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Ico, sub_zero,
      max_eq_left hδ_pos.le] at hle
  have hright : ∫ y in Ico δ 1, f y ≤ (1 - δ) * f x := by
    have hle := setIntegral_mono_on (hf_int.mono_set (Ico_subset_Ico_left hδ_pos.le)) hconst_int
      measurableSet_Ico fun y hy ↦
        hf_anti ⟨hx.1, hx.2.trans hδ_lt1⟩ ⟨hδ_pos.le.trans hy.1, hy.2⟩ (hx.2.le.trans hy.1)
    rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr hδ_lt1.le)] at hle
  have hprod : δ * M = 1 / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
  nlinarith [hf_nn x ⟨hx.1, hx.2.trans hδ_lt1⟩]

private lemma iterate_restrictIcoMap_div_pow (hF : IsConstSlopePartitionMap F a s)
    (hfirst : ∀ x ∈ Ico (0 : ℝ) (1 / s), F x = s * x) (m : ℕ) (x : Ico (0 : ℝ) 1) :
    ((restrictIcoMap F)^[m])
      ⟨x.1 / s ^ m,
        ⟨div_nonneg x.2.1 (pow_nonneg hF.slope_pos.le m),
         (div_lt_one (pow_pos hF.slope_pos m)).mpr
           (x.2.2.trans_le (one_le_pow₀ hF.one_lt_slope.le))⟩⟩ = x := by
  have hs0 := hF.slope_pos; have hs1 := hF.one_lt_slope.le
  induction m generalizing x with
  | zero => exact Subtype.ext (by simp)
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hmem : x.1 / s ^ (m + 1) ∈ Ico (0 : ℝ) (1 / s) :=
      ⟨div_nonneg x.2.1 (pow_nonneg hs0.le _), by
        rw [pow_succ, ← div_div]
        exact div_lt_div_of_pos_right
          ((div_lt_one (pow_pos hs0 m)).mpr (x.2.2.trans_le (one_le_pow₀ hs1))) hs0⟩
    have hstep : restrictIcoMap F
          ⟨x.1 / s ^ (m + 1), Ico_subset_Ico_right ((div_le_one hs0).mpr hs1) hmem⟩ =
        ⟨x.1 / s ^ m, ⟨div_nonneg x.2.1 (pow_nonneg hs0.le _),
          (div_lt_one (pow_pos hs0 _)).mpr (x.2.2.trans_le (one_le_pow₀ hs1))⟩⟩ := by
      apply Subtype.ext
      rw [coe_restrictIcoMap_of_mapsTo hF.mapsTo_Ico, hfirst _ hmem]
      change s * (x.1 / s ^ (m + 1)) = x.1 / s ^ m
      rw [pow_succ']; field_simp [hs0.ne', (pow_pos hs0 m).ne']
    rw [hstep]; exact ih x

/-- **Full support and Lebesgue equivalence for constant-slope maps with onto first branch**:
if `hF : IsConstSlopePartitionMap F a s` satisfies `F x = s * x` on `[0, 1 / s)`, then any
`restrictIcoMap F`-invariant probability measure `μ` with a measurable, nonnegative, bounded,
antitone density `f` on `[0, 1)` satisfies `restrictIcoMeasure volume ≪ μ` and admits a uniform
strictly positive lower bound `0 < c ≤ f x` for all `x ∈ [0, 1)`. -/
theorem exists_pos_lower_bound_density_and_equiv (hF : IsConstSlopePartitionMap F a s)
    (hfirst : ∀ x ∈ Ico (0 : ℝ) (1 / s), F x = s * x)
    {μ : Measure (Ico (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ_mp : MeasurePreserving (restrictIcoMap F) μ μ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ f x)
    (hf_bdd : ∃ M, ∀ x ∈ Ico (0 : ℝ) 1, f x ≤ M) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hμ_eq : μ = (restrictIcoMeasure (volume : Measure ℝ)).withDensity
      fun x ↦ ENNReal.ofReal (f x.1)) :
    (∃ c > 0, ∀ x ∈ Ico (0 : ℝ) 1, c ≤ f x) ∧
      restrictIcoMeasure (volume : Measure ℝ) ≪ μ := by
  obtain ⟨M, hM⟩ := hf_bdd; have hs := hF.one_lt_slope; have hs0 := hF.slope_pos
  have hf_int : IntegrableOn f (Ico (0 : ℝ) 1) volume :=
    integrableOn_of_measurable_bounded hf_meas fun x hx ↦ by
      rw [abs_of_nonneg (hf_nn x hx)]; exact hM x hx
  have hf_one : ∫ x in Ico (0 : ℝ) 1, f x = 1 := by
    have huniv : μ.real univ = 1 := probReal_univ
    rwa [hμ_eq, withDensity_restrictIcoMeasure_real_apply hf_int
      (ae_restrict_of_forall_mem measurableSet_Ico hf_nn) MeasurableSet.univ,
      Subtype.coe_image_univ] at huniv
  obtain ⟨hM_pos, hhalf⟩ := half_le_of_antitone_integral_one hf_meas hf_nn hM hf_anti hf_one
  obtain ⟨m, hm_lt⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one hs0).mpr hs)).eventually (Iio_mem_nhds
      (by positivity : (0 : ℝ) < 1 / (2 * M)))).exists
  have hm_le : 1 / s ^ m ≤ 1 / (2 * M) := by simpa only [one_div_pow] using hm_lt.le
  have hsm_pos : 0 < s ^ m := pow_pos hs0 m; have hsm_ge1 : 1 ≤ s ^ m := one_le_pow₀ hs.le
  let leb : Measure (Ico (0 : ℝ) 1) := restrictIcoMeasure (volume : Measure ℝ)
  have hlower : ∀ {A : Set (Ico (0 : ℝ) 1)}, MeasurableSet A →
      ENNReal.ofReal (1 / (2 * s ^ m)) * leb A ≤ μ A := fun {A} hA ↦ by
    let B : Set (Ico (0 : ℝ) 1) := (fun y : Ico (0 : ℝ) 1 ↦ s ^ m * y.1) ⁻¹' (Subtype.val '' A)
    have hB_meas : MeasurableSet B :=
      (measurableEmbedding_icoVal.measurableSet_image.mpr hA).preimage
        (measurable_const.mul measurable_subtype_coe)
    have hB_sub : B ⊆ (restrictIcoMap F)^[m] ⁻¹' A := fun y ⟨x, hxA, hxy⟩ ↦ by
      dsimp only at hxy
      have hy_eq : y = ⟨x.1 / s ^ m, ⟨div_nonneg x.2.1 hsm_pos.le,
          (div_lt_one hsm_pos).mpr (x.2.2.trans_le hsm_ge1)⟩⟩ :=
        Subtype.ext (eq_div_of_mul_eq hsm_pos.ne' (by linarith))
      rw [mem_preimage, hy_eq, hF.iterate_restrictIcoMap_div_pow hfirst m x]; exact hxA
    have hB_img : Subtype.val '' B = (fun t : ℝ ↦ s ^ m * t) ⁻¹' (Subtype.val '' A) := by
      ext t; refine ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun ⟨x, hxA, hxt⟩ ↦ ?_⟩
      dsimp only at hxt
      exact ⟨⟨t, by nlinarith [x.2.1], by nlinarith [x.2.2]⟩, ⟨x, hxA, hxt⟩, rfl⟩
    have hlebB : leb B = ENNReal.ofReal (1 / s ^ m) * leb A := by
      rw [restrictIcoMeasure_apply _ hB_meas, restrictIcoMeasure_apply _ hA, hB_img,
        Real.volume_preimage_mul_left hsm_pos.ne', abs_of_pos (inv_pos.mpr hsm_pos), one_div]
    calc ENNReal.ofReal (1 / (2 * s ^ m)) * leb A
        = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (1 / s ^ m) * leb A) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
      _ = ∫⁻ _ in B, ENNReal.ofReal (1 / 2) ∂leb := by rw [← hlebB, setLIntegral_const]
      _ ≤ ∫⁻ y in B, ENNReal.ofReal (f y.1) ∂leb :=
          setLIntegral_mono' hB_meas fun y ⟨x, _, hxy⟩ ↦ ENNReal.ofReal_le_ofReal <| by
            dsimp only at hxy
            exact hhalf y.1
              ⟨y.2.1, ((lt_div_iff₀' hsm_pos).mpr (by linarith [x.2.2])).trans_le hm_le⟩
      _ = μ B := by rw [hμ_eq, withDensity_apply _ hB_meas]
      _ ≤ μ ((restrictIcoMap F)^[m] ⁻¹' A) := measure_mono hB_sub
      _ = μ A := (hμ_mp.iterate m).measure_preimage hA.nullMeasurableSet
  refine ⟨⟨1 / (2 * s ^ m), by positivity, fun x hx ↦ ?_⟩,
    Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ by
      have hle := hlower hA; rw [hμA, nonpos_iff_eq_zero, mul_eq_zero] at hle
      exact hle.resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'⟩
  let A : Set (Ico (0 : ℝ) 1) := Subtype.val ⁻¹' Ico x 1
  have hA_meas : MeasurableSet A := measurableSet_Ico.preimage measurable_subtype_coe
  have hlebA : leb A = ENNReal.ofReal (1 - x) := by
    rw [restrictIcoMeasure_apply _ hA_meas, Subtype.image_preimage_coe,
      inter_eq_right.mpr (Ico_subset_Ico_left hx.1), Real.volume_Ico]
  have hμA_le : μ A ≤ ENNReal.ofReal (f x) * leb A := by
    rw [hμ_eq, withDensity_apply _ hA_meas, ← setLIntegral_const]
    exact setLIntegral_mono' hA_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (hf_anti hx y.2 hy.1)
  have hmul_le : leb A * ENNReal.ofReal (1 / (2 * s ^ m)) ≤ leb A * ENNReal.ofReal (f x) := by
    rw [mul_comm, mul_comm (leb A)]; exact (hlower hA_meas).trans hμA_le
  exact (ENNReal.ofReal_le_ofReal_iff (hf_nn x hx)).mp
    ((ENNReal.mul_le_mul_iff_right (hlebA ▸ (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx.2)).ne')
      (hlebA ▸ ENNReal.ofReal_ne_top)).mp hmul_le)
private lemma setIntegral_branch_eq_open (k : Fin K) {g : ℝ → ℝ} (B : Set ℝ) :
    ∫ y in F ⁻¹' B ∩ Ioo (a k.castSucc) (a k.succ), g y =
      ∫ y in F ⁻¹' B ∩ Ico (a k.castSucc) (a k.succ), g y := by
  refine setIntegral_congr_set <| Filter.EventuallyEqSet.symm <| ae_eq_set.mpr ⟨?_, ?_⟩
  · exact measure_mono_null (fun y ⟨⟨hB, hy1, hy2⟩, hnot⟩ ↦
      mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨hB, hlt, hy2⟩) hy1)) (by simp)
  · exact measure_mono_null (fun _ ⟨h1, h2⟩ ↦ (h2 ⟨h1.1, Ioo_subset_Ico_self h1.2⟩).elim)
      measure_empty
private lemma branchCondProbOf_inl_ae_eq_zero {μ : Measure (Ico (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ_ac : μ ≪ restrictIcoMeasure (volume : Measure ℝ))
    (hμ_mp : MeasurePreserving (restrictIcoMap F) μ μ) (k : Fin K) :
    branchCondProbOf (restrictIcoMap F) (refinedAtom a) μ (Sum.inl k) =ᵐ[μ] 0 := by
  have hnull_leb : restrictIcoMeasure (volume : Measure ℝ) (refinedAtom a (Sum.inl k)) = 0 := by
    rw [refinedAtom_inl,
      restrictIcoMeasure_apply _ ((measurableSet_singleton _).preimage measurable_subtype_coe),
      Subtype.image_preimage_coe]
    exact measure_mono_null inter_subset_right (by simp)
  have hint0 : ∫ x, branchCondProbOf (restrictIcoMap F) (refinedAtom a) μ (Sum.inl k) x ∂μ = 0 := by
    rw [← setIntegral_univ, setIntegral_branchCondProbOf hμ_mp (Sum.inl k) MeasurableSet.univ,
      preimage_univ, inter_univ, measureReal_def, hμ_ac hnull_leb, ENNReal.toReal_zero]
  exact (integral_eq_zero_iff_of_nonneg (fun x ↦ branchCondProbOf_nonneg _ _ _ _ x)
    (integrable_branchCondProbOf hμ_mp (Sum.inl k))).mp hint0
private lemma branchCondProbOf_inr_ae_eq (hF : IsConstSlopePartitionMap F a s)
    {μ : Measure (Ico (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ_mp : MeasurePreserving (restrictIcoMap F) μ μ)
    {f : ℝ → ℝ} {c M : ℝ} (hf_meas : Measurable f) (hc_pos : 0 < c)
    (hf_lo : ∀ x ∈ Ico (0 : ℝ) 1, c ≤ f x) (hf_hi : ∀ x ∈ Ico (0 : ℝ) 1, f x ≤ M)
    (hμ_eq : μ = (restrictIcoMeasure (volume : Measure ℝ)).withDensity
      fun x ↦ ENNReal.ofReal (f x.1)) (k : Fin K) :
    branchCondProbOf (restrictIcoMap F) (refinedAtom a) μ (Sum.inr k) =ᵐ[μ]
      fun x ↦ (Ico (0 : ℝ) (s * (a k.succ - a k.castSucc))).indicator
        (fun t ↦ f (a k.castSucc + t / s) / (s * f t)) x.1 := by
  have hs0 : 0 < s := hF.slope_pos
  let L : ℝ := s * (a k.succ - a k.castSucc)
  let q : Ico (0 : ℝ) 1 → ℝ := fun x ↦
    (Ico (0 : ℝ) L).indicator (fun t ↦ f (a k.castSucc + t / s) / (s * f t)) x.1
  have hM_nn : 0 ≤ M := hc_pos.le.trans ((hf_lo 0 (left_mem_Ico.mpr zero_lt_one)).trans
    (hf_hi 0 (left_mem_Ico.mpr zero_lt_one)))
  have hq_int : Integrable q μ := Integrable.of_bound
    ((((hf_meas.comp (measurable_const.add (measurable_id.div_const s))).div
      (measurable_const.mul hf_meas)).indicator measurableSet_Ico).comp
        measurable_subtype_coe).aestronglyMeasurable
    (M / (s * c)) <| Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; dsimp only [q]
      by_cases hx : x.1 ∈ Ico (0 : ℝ) L
      · rw [indicator_of_mem hx]
        have hy := hF.branch_Ico_subset_Ico k (hF.branch_inv_mem k hx)
        rw [abs_of_nonneg (div_nonneg (hc_pos.le.trans (hf_lo _ hy))
          (mul_pos hs0 (hc_pos.trans_le (hf_lo _ x.2))).le)]
        exact div_le_div₀ hM_nn (hf_hi _ hy) (mul_pos hs0 hc_pos)
          (mul_le_mul_of_nonneg_left (hf_lo _ x.2) hs0.le)
      · rw [indicator_of_notMem hx, abs_zero]; exact div_nonneg hM_nn (mul_pos hs0 hc_pos).le
  have hf_int : IntegrableOn f (Ico (0 : ℝ) 1) volume :=
    integrableOn_of_measurable_bounded hf_meas fun y hy ↦ by
      rw [abs_of_nonneg (hc_pos.le.trans (hf_lo y hy))]; exact hf_hi y hy
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ ↦ (integrable_branchCondProbOf hμ_mp (Sum.inr k)).integrableOn)
    (fun _ _ _ ↦ hq_int.integrableOn) fun E hE _ ↦ ?_
  rw [setIntegral_branchCondProbOf hμ_mp (Sum.inr k) hE]
  have hB_meas := measurableEmbedding_icoVal.measurableSet_image.mpr hE
  have hS_meas := (hF.isPiecewiseMonotoneWith.isMeasurablePartition_refinedAtom.measurableSet
    (Sum.inr k)).inter (hE.preimage hF.isPiecewiseMonotoneWith.measurable_restrictIcoMap)
  have hS_img : Subtype.val '' (refinedAtom a (Sum.inr k) ∩ restrictIcoMap F ⁻¹' E) =
      F ⁻¹' (Subtype.val '' E) ∩ Ioo (a k.castSucc) (a k.succ) := by
    rw [image_inter Subtype.val_injective, image_val_preimage_restrictIcoMap hF.mapsTo_Ico E,
      refinedAtom_inr, Subtype.image_preimage_coe, openBranch_def]
    ext y; exact ⟨fun ⟨⟨_, hyO⟩, hyB, _⟩ ↦ ⟨hyB, hyO⟩,
      fun ⟨hyB, hyO⟩ ↦ ⟨⟨hF.branch_Ico_subset_Ico k (Ioo_subset_Ico_self hyO), hyO⟩,
        hyB, hF.branch_Ico_subset_Ico k (Ioo_subset_Ico_self hyO)⟩⟩
  have hLHS : μ.real (refinedAtom a (Sum.inr k) ∩ restrictIcoMap F ⁻¹' E) =
      ∫ t in Subtype.val '' E ∩ Ico (0 : ℝ) L, f (a k.castSucc + t / s) * s⁻¹ := by
    rw [hμ_eq, withDensity_restrictIcoMeasure_real_apply hf_int
        (ae_restrict_of_forall_mem measurableSet_Ico fun y hy ↦ hc_pos.le.trans (hf_lo y hy))
        hS_meas, hS_img, setIntegral_branch_eq_open k (Subtype.val '' E),
      ← hF.isLasotaYorkeMap.setIntegral_lyBranchInv_mul_lyBranchWeight k hf_int hB_meas,
      hF.lyBranchTop_eq k]
    exact setIntegral_congr_fun (hB_meas.inter measurableSet_Ico) fun t ht ↦ by
      rw [hF.lyBranchInv_eq k ht.2, hF.lyBranchWeight_eq k ht.2]
  rw [hLHS, hμ_eq, setIntegral_withDensity_ofReal_Ico hf_meas hE,
    ← setIntegral_indicator measurableSet_Ico, ← setIntegral_restrictIcoMeasure _ hE]
  refine setIntegral_congr_fun hE fun x _ ↦ ?_
  have hfx_pos : 0 < f x.1 := hc_pos.trans_le (hf_lo x.1 x.2)
  rw [smul_eq_mul, ENNReal.toReal_ofReal hfx_pos.le]
  by_cases hxL : x.1 ∈ Ico (0 : ℝ) L
  · rw [indicator_of_mem hxL, indicator_of_mem hxL]; field_simp [hs0.ne', hfx_pos.ne']
  · rw [indicator_of_notMem hxL, indicator_of_notMem hxL, mul_zero]

/-- **Exact Kolmogorov–Sinai entropy of a constant-slope partition map with onto first branch**:
for `hF : IsConstSlopePartitionMap F a s` with `F x = s * x` on `[0, 1 / s)`, any
`restrictIcoMap F`-invariant probability measure `μ ≪ restrictIcoMeasure volume` has
Kolmogorov–Sinai entropy equal to `ENNReal.ofReal (Real.log s)`. -/
theorem kolmogorovSinaiEntropy_eq_log_slope (hF : IsConstSlopePartitionMap F a s)
    (hfirst : ∀ x ∈ Ico (0 : ℝ) (1 / s), F x = s * x)
    {μ : Measure (Ico (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ_ac : μ ≪ restrictIcoMeasure (volume : Measure ℝ))
    (hμ_mp : MeasurePreserving (restrictIcoMap F) μ μ) :
    MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap F) μ = ENNReal.ofReal (Real.log s) := by
  have hs0 : 0 < s := hF.slope_pos
  obtain ⟨μ₀, ⟨hμ₀_prob, hμ₀_ac, hμ₀_mp⟩, hμ₀_uniq, -,
      ⟨f, hf_meas, hf_nn, ⟨M, hf_hi⟩, hf_anti, hμ₀_eq⟩⟩ :=
    hF.isLasotaYorkeMap.existsUnique_invariant_ac_probMeasure
  obtain ⟨⟨c, hc_pos, hf_lo⟩, -⟩ :=
    hF.exists_pos_lower_bound_density_and_equiv hfirst hμ₀_mp hf_meas hf_nn
      ⟨M, hf_hi⟩ hf_anti hμ₀_eq
  have hμ_eq_μ₀ : μ = μ₀ := hμ₀_uniq μ inferInstance hμ_ac hμ_mp
  subst hμ_eq_μ₀
  have hlt : MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap F) μ < ⊤ :=
    kolmogorovSinaiEntropy_lt_top_of_dynamicalSigmaAlgebra_eq hμ_mp
      hF.isPiecewiseMonotoneWith.isMeasurablePartition_refinedAtom
      hF.isUniformlyExpandingWith.dynamicalSigmaAlgebra_refinedAtom_eq
  let Find : ℝ → ℝ := (Ico (0 : ℝ) 1).indicator F
  let h : ℝ → ℝ := fun y ↦ f y * (Real.log s + Real.log (f (Find y)) - Real.log (f y))
  have hlog_bdd : ∀ y ∈ Ico (0 : ℝ) 1, |Real.log (f y)| ≤ max |Real.log c| |Real.log M| :=
    fun y hy ↦ abs_le.mpr
      ⟨by linarith [Real.log_le_log hc_pos (hf_lo y hy), neg_abs_le (Real.log c),
          le_max_left |Real.log c| |Real.log M|],
       (Real.log_le_log (hc_pos.trans_le (hf_lo y hy)) (hf_hi y hy)).trans
         ((le_abs_self (Real.log M)).trans (le_max_right _ _))⟩
  have hM_nn : 0 ≤ M := hc_pos.le.trans ((hf_lo 0 (left_mem_Ico.mpr zero_lt_one)).trans
    (hf_hi 0 (left_mem_Ico.mpr zero_lt_one)))
  have hh_int : IntegrableOn h (Ico (0 : ℝ) 1) volume := by
    refine integrableOn_of_measurable_bounded
      (hf_meas.mul (Measurable.sub
        (measurable_const.add (Real.measurable_log.comp
          (hf_meas.comp hF.isPiecewiseMonotoneWith.measurable_indicator_Ico)))
        (Real.measurable_log.comp hf_meas)))
      (B := M * (|Real.log s| + 2 * max |Real.log c| |Real.log M|)) fun y hy ↦ ?_
    have hFy : Find y ∈ Ico (0 : ℝ) 1 := by
      dsimp only [Find]; rw [indicator_of_mem hy]; exact hF.mapsTo_Ico hy
    dsimp only [h]; rw [abs_mul, abs_of_nonneg (hf_nn y hy)]
    refine mul_le_mul (hf_hi y hy) ?_ (abs_nonneg _) hM_nn
    linarith [abs_sub (Real.log s + Real.log (f (Find y))) (Real.log (f y)),
      abs_add_le (Real.log s) (Real.log (f (Find y))), hlog_bdd (Find y) hFy, hlog_bdd y hy]
  have hterm_inr : ∀ k : Fin K,
      ∫ x, Real.negMulLog
        (branchCondProbOf (restrictIcoMap F) (refinedAtom a) μ (Sum.inr k) x) ∂μ =
      ∫ y in Ico (a k.castSucc) (a k.succ), h y := fun k ↦ by
    let L : ℝ := s * (a k.succ - a k.castSucc)
    have hae := hF.branchCondProbOf_inr_ae_eq hμ_mp hf_meas hc_pos hf_lo hf_hi hμ₀_eq k
    have hcov := hF.isLasotaYorkeMap.setIntegral_lyBranchInv_mul_lyBranchWeight k hh_int
      MeasurableSet.univ
    rw [univ_inter, preimage_univ, univ_inter, hF.lyBranchTop_eq k] at hcov
    rw [integral_congr_ae (hae.mono fun _ hx ↦ congrArg Real.negMulLog hx),
      hμ₀_eq, integral_withDensity_ofReal_Ico hf_meas]
    conv_rhs =>
      rw [← hcov, ← inter_eq_right.mpr (Ico_subset_Ico_right (hF.branch_img_le_one k)),
        ← setIntegral_indicator measurableSet_Ico, ← integral_restrictIcoMeasure]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hfx_pos : 0 < f x.1 := hc_pos.trans_le (hf_lo x.1 x.2)
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal hfx_pos.le]
    by_cases hxL : x.1 ∈ Ico (0 : ℝ) L
    · rw [indicator_of_mem hxL, indicator_of_mem hxL, hF.lyBranchInv_eq k hxL,
        hF.lyBranchWeight_eq k hxL]
      have hy_br := hF.branch_inv_mem k hxL
      have hy_Ico := hF.branch_Ico_subset_Ico k hy_br
      have hfy_pos : 0 < f (a k.castSucc + x.1 / s) := hc_pos.trans_le (hf_lo _ hy_Ico)
      have hFind_eq : Find (a k.castSucc + x.1 / s) = x.1 := by
        dsimp only [Find]
        rw [indicator_of_mem hy_Ico, hF.apply_on_branch k hy_br, add_sub_cancel_left,
          mul_div_cancel₀ _ hs0.ne']
      dsimp only [h]
      rw [hFind_eq, Real.negMulLog, Real.log_div hfy_pos.ne' (mul_pos hs0 hfx_pos).ne',
        Real.log_mul hs0.ne' hfx_pos.ne']
      field_simp [hs0.ne', hfx_pos.ne']; ring
    · rw [indicator_of_notMem hxL, indicator_of_notMem hxL, Real.negMulLog_zero, mul_zero]
  have hsum_eq : (MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap F) μ).toReal =
      Real.log s := by
    rw [kolmogorovSinaiEntropy_toReal_eq_sum_integral_negMulLog hμ_mp
        (hF.isUniformlyExpandingWith.isGeneratingPartition_refinedAtom μ), Fintype.sum_sum_type,
      Finset.sum_eq_zero fun k _ ↦ by
        have h0 : (fun x ↦ Real.negMulLog (branchCondProbOf (restrictIcoMap F) (refinedAtom a) μ
            (Sum.inl k) x)) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
          (branchCondProbOf_inl_ae_eq_zero hμ_ac hμ_mp k).mono fun _ hx ↦ by
            dsimp only at hx ⊢; rw [hx, Pi.zero_apply, Real.negMulLog_zero]
        rw [integral_congr_ae h0, integral_zero],
      zero_add]
    simp_rw [hterm_inr]
    rw [← integral_iUnion_fintype (fun _ ↦ measurableSet_Ico) hF.pairwise_disjoint_Ico
      (fun k ↦ hh_int.mono_set (hF.branch_Ico_subset_Ico k)), hF.iUnion_Ico]
    let glog : Ico (0 : ℝ) 1 → ℝ := fun x ↦ Real.log (f x.1)
    have hback : ∫ y in Ico (0 : ℝ) 1, h y =
        ∫ x : Ico (0 : ℝ) 1, (Real.log s + glog (restrictIcoMap F x)) - glog x ∂μ := by
      rw [hμ₀_eq, integral_withDensity_ofReal_Ico hf_meas, ← integral_restrictIcoMeasure h]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [h, Find, glog]
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nn x.1 x.2),
        indicator_of_mem x.2, coe_restrictIcoMap_of_mapsTo hF.mapsTo_Ico x]
    have hglog_meas : Measurable glog :=
      Real.measurable_log.comp (hf_meas.comp measurable_subtype_coe)
    have hbd_int : ∀ {u : Ico (0 : ℝ) 1 → ℝ}, Measurable u →
        (∀ x, |u x| ≤ max |Real.log c| |Real.log M|) → Integrable u μ := fun hu hbd ↦
      Integrable.of_bound hu.aestronglyMeasurable _
        (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ hbd x)
    have hglog_comp_int : Integrable (fun x ↦ glog (restrictIcoMap F x)) μ :=
      hbd_int (hglog_meas.comp hμ_mp.measurable)
        fun x ↦ hlog_bdd (restrictIcoMap F x).1 (restrictIcoMap F x).2
    have hadd_int : Integrable (fun x ↦ Real.log s + glog (restrictIcoMap F x)) μ :=
      (integrable_const (Real.log s)).add hglog_comp_int
    have hglog_inv : ∫ x, glog (restrictIcoMap F x) ∂μ = ∫ x, glog x ∂μ := by
      have hmap :=
        integral_map (μ := μ) hμ_mp.measurable.aemeasurable hglog_meas.aestronglyMeasurable
      rw [hμ_mp.map_eq] at hmap; exact hmap.symm
    rw [hback, integral_sub hadd_int (hbd_int hglog_meas fun x ↦ hlog_bdd x.1 x.2),
      integral_add (integrable_const (Real.log s)) hglog_comp_int, integral_const,
      probReal_univ, one_smul, hglog_inv, add_sub_cancel_right]
  rw [← ENNReal.ofReal_toReal hlt.ne, hsum_eq]

end IsConstSlopePartitionMap

/-! ### 3. Invariant measures, exactness, entropy, and non-singularity for greedy compositions -/

section GreedyCompositionDynamics

/-- **Existence and uniqueness of the invariant AC probability measure for greedy compositions**:
for any base sequence `β : ℕ → ℝ`, `n ≥ 1`, and `∀ k < n, 1 < β k`, there exists a unique
`restrictIcoMap (seqGreedyCompose β n)`-invariant probability measure on `Set.Ico (0 : ℝ) 1` that
is absolutely continuous with respect to `restrictIcoMeasure volume`. -/
theorem existsUnique_seqGreedyMeasure {β : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ : ∀ k < n, 1 < β k) :
    ∃! μ : Measure (Ico (0 : ℝ) 1),
      IsProbabilityMeasure μ ∧ μ ≪ restrictIcoMeasure (volume : Measure ℝ) ∧
      MeasurePreserving (restrictIcoMap (seqGreedyCompose β n)) μ μ := by
  obtain ⟨K, a, hF⟩ := exists_isConstSlopePartitionMap_seqGreedyCompose hn hβ
  obtain ⟨μ, ⟨hprob, hac, hmp⟩, huniq, -, -⟩ :=
    hF.isLasotaYorkeMap.existsUnique_invariant_ac_probMeasure
  exact ⟨μ, ⟨hprob, hac, hmp⟩, fun ν ⟨hν_prob, hν_ac, hν_mp⟩ ↦ huniq ν hν_prob hν_ac hν_mp⟩

/-- The unique `restrictIcoMap (seqGreedyCompose β n)`-invariant probability measure on
`Set.Ico (0 : ℝ) 1` that is absolutely continuous with respect to `restrictIcoMeasure volume`, for
`1 ≤ n` and `∀ k < n, 1 < β k`. -/
noncomputable def seqGreedyMeasure (β : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hβ : ∀ k < n, 1 < β k) :
    Measure (Ico (0 : ℝ) 1) :=
  (existsUnique_seqGreedyMeasure hn hβ).choose

lemma seqGreedyMeasure_def (β : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (hβ : ∀ k < n, 1 < β k) :
    seqGreedyMeasure β n hn hβ = (existsUnique_seqGreedyMeasure hn hβ).choose := rfl

section SeqGreedyMeasureAPI
variable {β : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ : ∀ k < n, 1 < β k)
/-- `seqGreedyMeasure β n hn hβ` is a probability measure on `Set.Ico (0 : ℝ) 1`. -/
theorem isProbabilityMeasure_seqGreedyMeasure : IsProbabilityMeasure (seqGreedyMeasure β n hn hβ) :=
  (existsUnique_seqGreedyMeasure hn hβ).choose_spec.1.1
/-- `seqGreedyMeasure β n hn hβ` is absolutely continuous with respect to Lebesgue measure. -/
theorem seqGreedyMeasure_ac_leb :
    seqGreedyMeasure β n hn hβ ≪ restrictIcoMeasure (volume : Measure ℝ) :=
  (existsUnique_seqGreedyMeasure hn hβ).choose_spec.1.2.1
/-- `restrictIcoMap (seqGreedyCompose β n)` preserves `seqGreedyMeasure β n hn hβ`. -/
theorem measurePreserving_seqGreedyMeasure :
    MeasurePreserving (restrictIcoMap (seqGreedyCompose β n))
      (seqGreedyMeasure β n hn hβ) (seqGreedyMeasure β n hn hβ) :=
  (existsUnique_seqGreedyMeasure hn hβ).choose_spec.1.2.2
/-- Any `restrictIcoMap (seqGreedyCompose β n)`-invariant probability measure absolutely continuous
with respect to `restrictIcoMeasure volume` equals `seqGreedyMeasure β n hn hβ`. -/
theorem eq_seqGreedyMeasure_of_ac {μ : Measure (Ico (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ_ac : μ ≪ restrictIcoMeasure (volume : Measure ℝ))
    (hμ_mp : MeasurePreserving (restrictIcoMap (seqGreedyCompose β n)) μ μ) :
    μ = seqGreedyMeasure β n hn hβ :=
  (existsUnique_seqGreedyMeasure hn hβ).choose_spec.2 μ ⟨inferInstance, hμ_ac, hμ_mp⟩
private lemma seqGreedyMeasure_structure :
    restrictIcoMeasure (volume : Measure ℝ) ≪ seqGreedyMeasure β n hn hβ ∧
    IsExact (restrictIcoMap (seqGreedyCompose β n)) (seqGreedyMeasure β n hn hβ) ∧
    ∃ f : ℝ → ℝ, Measurable f ∧ (∃ c > 0, ∀ x ∈ Ico (0 : ℝ) 1, c ≤ f x) ∧
      (∃ M, ∀ x ∈ Ico (0 : ℝ) 1, f x ≤ M) ∧ AntitoneOn f (Ico (0 : ℝ) 1) ∧
      seqGreedyMeasure β n hn hβ =
        (restrictIcoMeasure (volume : Measure ℝ)).withDensity fun x ↦ ENNReal.ofReal (f x.1) := by
  obtain ⟨K, a, hF⟩ := exists_isConstSlopePartitionMap_seqGreedyCompose hn hβ
  obtain ⟨μ, ⟨hprob, hac, hmp⟩, -, hexact, ⟨f, hf_meas, hf_nn, hf_bdd, hf_anti, hμ_eq⟩⟩ :=
    hF.isLasotaYorkeMap.existsUnique_invariant_ac_probMeasure
  obtain ⟨hlo, hleb_ac⟩ := hF.exists_pos_lower_bound_density_and_equiv
    (fun _ hx ↦ seqGreedyCompose_eq_mul_on_first_branch hβ hx)
    hmp hf_meas hf_nn hf_bdd hf_anti hμ_eq
  have hEq : μ = seqGreedyMeasure β n hn hβ := eq_seqGreedyMeasure_of_ac hn hβ hac hmp
  subst hEq; exact ⟨hleb_ac, hexact, f, hf_meas, hlo, hf_bdd, hf_anti, hμ_eq⟩
/-- Lebesgue measure on `Set.Ico (0 : ℝ) 1` is absolutely continuous with respect to
`seqGreedyMeasure β n hn hβ`. -/
theorem leb_ac_seqGreedyMeasure :
    restrictIcoMeasure (volume : Measure ℝ) ≪ seqGreedyMeasure β n hn hβ :=
  (seqGreedyMeasure_structure hn hβ).1
/-- `seqGreedyMeasure β n hn hβ` admits a measurable, uniformly positive, bounded, antitone density
on `[0, 1)`. -/
theorem exists_bounded_antitone_density_seqGreedyMeasure :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∃ c > 0, ∀ x ∈ Ico (0 : ℝ) 1, c ≤ f x) ∧
      (∃ M, ∀ x ∈ Ico (0 : ℝ) 1, f x ≤ M) ∧ AntitoneOn f (Ico (0 : ℝ) 1) ∧
      seqGreedyMeasure β n hn hβ =
        (restrictIcoMeasure (volume : Measure ℝ)).withDensity fun x ↦ ENNReal.ofReal (f x.1) :=
  (seqGreedyMeasure_structure hn hβ).2.2
/-- `(restrictIcoMap (seqGreedyCompose β n), seqGreedyMeasure β n hn hβ)` is Rokhlin exact. -/
theorem isExact_seqGreedyMeasure :
    MeasureTheory.IsExact (restrictIcoMap (seqGreedyCompose β n)) (seqGreedyMeasure β n hn hβ) :=
  (seqGreedyMeasure_structure hn hβ).2.1
/-- `(restrictIcoMap (seqGreedyCompose β n), seqGreedyMeasure β n hn hβ)` is ergodic. -/
theorem ergodic_seqGreedyMeasure :
    Ergodic (restrictIcoMap (seqGreedyCompose β n)) (seqGreedyMeasure β n hn hβ) :=
  (isExact_seqGreedyMeasure hn hβ).ergodic
/-- The Kolmogorov–Sinai entropy of `(restrictIcoMap (seqGreedyCompose β n),
seqGreedyMeasure β n hn hβ)` equals `ENNReal.ofReal (Real.log (baseProd β 0 n))`. -/
theorem kolmogorovSinaiEntropy_seqGreedyMeasure :
    MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap (seqGreedyCompose β n))
        (seqGreedyMeasure β n hn hβ) =
      ENNReal.ofReal (Real.log (baseProd β 0 n)) := by
  have hprob := isProbabilityMeasure_seqGreedyMeasure hn hβ
  obtain ⟨K, a, hF⟩ := exists_isConstSlopePartitionMap_seqGreedyCompose hn hβ
  exact hF.kolmogorovSinaiEntropy_eq_log_slope
    (fun _ hx ↦ seqGreedyCompose_eq_mul_on_first_branch hβ hx)
    (seqGreedyMeasure_ac_leb hn hβ) (measurePreserving_seqGreedyMeasure hn hβ)
end SeqGreedyMeasureAPI

/-- **Lebesgue zero–one law for invariant sets of greedy compositions**:
for `1 ≤ n` and `∀ k < n, 1 < β k`, every measurable set `B : Set (Set.Ico (0 : ℝ) 1)` strictly
invariant under `restrictIcoMap (seqGreedyCompose β n)` has Lebesgue measure `0` or `1`. -/
theorem leb_eq_zero_or_one_of_preimage_seqGreedyCompose {β : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hβ : ∀ k < n, 1 < β k) {B : Set (Ico (0 : ℝ) 1)} (hB : MeasurableSet B)
    (hinv : restrictIcoMap (seqGreedyCompose β n) ⁻¹' B = B) :
    restrictIcoMeasure (volume : Measure ℝ) B = 0 ∨
      restrictIcoMeasure (volume : Measure ℝ) B = 1 := by
  have hprob_leb := isProbabilityMeasure_restrictIcoMeasure_volume
  have hleb_ac := leb_ac_seqGreedyMeasure hn hβ
  rcases (ergodic_seqGreedyMeasure hn hβ).measure_self_or_compl_eq_zero
      hB.nullMeasurableSet (by rw [hinv]) with h0 | hc0
  · exact Or.inl (hleb_ac h0)
  · exact Or.inr ((prob_compl_eq_zero_iff hB).mp (hleb_ac hc0))

/-! #### Specialization to single real-base $\beta$-transformations -/

private lemma seqGreedyCompose_const_one (β : ℝ) : seqGreedyCompose (fun _ ↦ β) 1 = betaMap β :=
  funext fun x ↦ by simp [seqGreedyCompose_succ, seqGreedyCompose_zero]
private lemma baseProd_const_zero_one (β : ℝ) : baseProd (fun _ ↦ β) 0 1 = β := by
  simp [baseProd_zero_succ, baseWeight_zero]

/-- **Unique invariant AC probability measure for `betaMap β`**: for every `β > 1`, there exists a
unique `restrictIcoMap (betaMap β)`-invariant probability measure on `Set.Ico (0 : ℝ) 1` absolutely
continuous with respect to `restrictIcoMeasure volume`. -/
theorem existsUnique_realBetaMeasure {β : ℝ} (hβ : 1 < β) :
    ∃! μ : Measure (Ico (0 : ℝ) 1),
      IsProbabilityMeasure μ ∧ μ ≪ restrictIcoMeasure (volume : Measure ℝ) ∧
      MeasurePreserving (restrictIcoMap (betaMap β)) μ μ := by
  rw [← seqGreedyCompose_const_one β]
  exact existsUnique_seqGreedyMeasure le_rfl (fun _ _ ↦ hβ)

/-- The unique `restrictIcoMap (betaMap β)`-invariant absolutely continuous probability measure on
`Set.Ico (0 : ℝ) 1` for `β > 1`. -/
noncomputable def realBetaMeasure (β : ℝ) (hβ : 1 < β) : Measure (Ico (0 : ℝ) 1) :=
  seqGreedyMeasure (fun _ ↦ β) 1 le_rfl (fun _ _ ↦ hβ)
lemma realBetaMeasure_def (β : ℝ) (hβ : 1 < β) :
    realBetaMeasure β hβ = seqGreedyMeasure (fun _ ↦ β) 1 le_rfl (fun _ _ ↦ hβ) := rfl

section RealBetaMeasureAPI
variable {β : ℝ} (hβ : 1 < β)
/-- `realBetaMeasure β hβ` is a probability measure on `Set.Ico (0 : ℝ) 1`. -/
theorem isProbabilityMeasure_realBetaMeasure : IsProbabilityMeasure (realBetaMeasure β hβ) :=
  isProbabilityMeasure_seqGreedyMeasure le_rfl (fun _ _ ↦ hβ)
/-- `restrictIcoMap (betaMap β)` preserves `realBetaMeasure β hβ`. -/
theorem measurePreserving_realBetaMeasure :
    MeasurePreserving (restrictIcoMap (betaMap β))
      (realBetaMeasure β hβ) (realBetaMeasure β hβ) := by
  rw [realBetaMeasure_def, ← seqGreedyCompose_const_one β]
  exact measurePreserving_seqGreedyMeasure le_rfl (fun _ _ ↦ hβ)
/-- Any `restrictIcoMap (betaMap β)`-invariant probability measure absolutely continuous with
respect to `restrictIcoMeasure volume` equals `realBetaMeasure β hβ`. -/
theorem eq_realBetaMeasure_of_ac {μ : Measure (Ico (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ_ac : μ ≪ restrictIcoMeasure (volume : Measure ℝ))
    (hμ_mp : MeasurePreserving (restrictIcoMap (betaMap β)) μ μ) :
    μ = realBetaMeasure β hβ := by
  rw [realBetaMeasure_def]; rw [← seqGreedyCompose_const_one β] at hμ_mp
  exact eq_seqGreedyMeasure_of_ac le_rfl (fun _ _ ↦ hβ) hμ_ac hμ_mp
/-- `realBetaMeasure β hβ` is equivalent to Lebesgue measure on `Set.Ico (0 : ℝ) 1`. -/
theorem realBetaMeasure_equiv_leb :
    realBetaMeasure β hβ ≪ restrictIcoMeasure (volume : Measure ℝ) ∧
      restrictIcoMeasure (volume : Measure ℝ) ≪ realBetaMeasure β hβ :=
  ⟨seqGreedyMeasure_ac_leb le_rfl (fun _ _ ↦ hβ),
   leb_ac_seqGreedyMeasure le_rfl (fun _ _ ↦ hβ)⟩
/-- `(restrictIcoMap (betaMap β), realBetaMeasure β hβ)` is Rokhlin exact. -/
theorem isExact_realBetaMeasure :
    MeasureTheory.IsExact (restrictIcoMap (betaMap β)) (realBetaMeasure β hβ) := by
  rw [realBetaMeasure_def, ← seqGreedyCompose_const_one β]
  exact isExact_seqGreedyMeasure le_rfl (fun _ _ ↦ hβ)
/-- `(restrictIcoMap (betaMap β), realBetaMeasure β hβ)` is ergodic. -/
theorem ergodic_realBetaMeasure :
    Ergodic (restrictIcoMap (betaMap β)) (realBetaMeasure β hβ) :=
  (isExact_realBetaMeasure hβ).ergodic
/-- The Kolmogorov–Sinai entropy of `(restrictIcoMap (betaMap β), realBetaMeasure β hβ)` equals
`ENNReal.ofReal (Real.log β)`. -/
theorem kolmogorovSinaiEntropy_realBetaMeasure :
    MeasureTheory.kolmogorovSinaiEntropy (restrictIcoMap (betaMap β)) (realBetaMeasure β hβ) =
      ENNReal.ofReal (Real.log β) := by
  have h := kolmogorovSinaiEntropy_seqGreedyMeasure (β := fun _ ↦ β) le_rfl (fun _ _ ↦ hβ)
  rwa [seqGreedyCompose_const_one, baseProd_const_zero_one] at h
end RealBetaMeasureAPI

/-- **Non-singularity of `betaMap β` with respect to Lebesgue measure**: for every `β > 1` and
measurable `B : Set (Set.Ico (0 : ℝ) 1)`, `B` has Lebesgue measure `0` if and only if
`restrictIcoMap (betaMap β) ⁻¹' B` has Lebesgue measure `0`. -/
theorem betaMap_nonsingular_leb {β : ℝ} (hβ : 1 < β) {B : Set (Ico (0 : ℝ) 1)}
    (hB : MeasurableSet B) :
    restrictIcoMeasure (volume : Measure ℝ) B = 0 ↔
      restrictIcoMeasure (volume : Measure ℝ) (restrictIcoMap (betaMap β) ⁻¹' B) = 0 := by
  obtain ⟨hμ_ac, hleb_ac⟩ := realBetaMeasure_equiv_leb hβ
  have hpre := (measurePreserving_realBetaMeasure hβ).measure_preimage hB.nullMeasurableSet
  exact ⟨fun h0 ↦ hleb_ac (hpre.trans (hμ_ac h0)), fun h0 ↦ hleb_ac (hpre.symm.trans (hμ_ac h0))⟩

end GreedyCompositionDynamics

/-! ### 4. Góra's explicit invariant density formula and `racine13Base` worked example -/

section GoraExplicitDensity

/-- **Góra's (2009) explicit invariant density formula**:
for any `β : ℕ → ℝ`, `n ≥ 1`, `∀ k < n, 1 < β k`, and constant-slope partition `a` of
`seqGreedyCompose β n` with slope `baseProd β 0 n`, if `1` is not an eigenvalue of Góra's matrix
`goraMatrix (seqGreedyCompose β n) a (baseProd β 0 n)`, then the normalization constant
`C = ∫ x in Ico 0 1, goraUnnormDensity ... x` is strictly positive, `seqGreedyMeasure β n hn hβ`
has Lebesgue density `x ↦ ENNReal.ofReal (C⁻¹ * goraUnnormDensity ... x.1)`, and its
Radon–Nikodym derivative equals this normalized density almost everywhere. -/
theorem goraDensity_eq_seqGreedyMeasure {β : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hβ : ∀ k < n, 1 < β k)
    {M : ℕ} {a : Fin (M + 1) → ℝ}
    (hF : IsConstSlopePartitionMap (seqGreedyCompose β n) a (baseProd β 0 n))
    (heig : ¬ Module.End.HasEigenvalue
      (Matrix.toLin' (goraMatrix (seqGreedyCompose β n) a (baseProd β 0 n))) 1) :
    let g := goraUnnormDensity (seqGreedyCompose β n) a (baseProd β 0 n)
    let C := ∫ x in Ico (0 : ℝ) 1, g x
    0 < C ∧
    seqGreedyMeasure β n hn hβ =
      (restrictIcoMeasure (volume : Measure ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (C⁻¹ * g x.1)) ∧
    (seqGreedyMeasure β n hn hβ).rnDeriv (restrictIcoMeasure (volume : Measure ℝ))
      =ᵐ[restrictIcoMeasure (volume : Measure ℝ)]
        fun x ↦ ENNReal.ofReal (C⁻¹ * g x.1) := by
  intro g C
  have hs := hF.one_lt_slope; have hprob_leb := isProbabilityMeasure_restrictIcoMeasure_volume
  obtain ⟨fStar, hfStar_meas, hfStar_nn, ⟨M₀, hfStar_bdd⟩, -, hfStar_one, hfStar_fix, -,
      huniq_fix⟩ := hF.isLasotaYorkeMap.exists_fixed_density_and_asymptotic_stability
  have hg_ae : g =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] fun x ↦ C * fStar x :=
    huniq_fix g (integrableOn_goraUnnormDensity_Ico hs) <|
      (constSlopePF_goraUnnormDensity_ae_eq hF heig).mono fun x hx ↦ by
        rw [hF.lyPerronFrobeniusOp_eq_constSlopePF g x]; exact hx
  have hC_pos : 0 < C := by
    obtain ⟨r, hr, hhalf⟩ := exists_Ioo_half_le_goraUnnormDensity hF
    have hvol_ne : (volume.restrict (Ico (0 : ℝ) 1)) (Ioo r 1) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ico_self.trans (Ico_subset_Ico_left hr.1)), Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr.2)).ne'
    have ⟨x, hx, hxg⟩ : ∃ x ∈ Ioo r 1, g x = C * fStar x := by
      by_contra hno; push Not at hno
      exact hvol_ne (measure_mono_null (fun x hx ↦ hno x hx) (ae_iff.mp hg_ae))
    by_contra hCle; push Not at hCle
    linarith [hhalf x hx, mul_nonpos_of_nonpos_of_nonneg hCle
      (hfStar_nn x ⟨hr.1.trans hx.1.le, hx.2⟩)]
  have hfStar_ae : (fun x ↦ C⁻¹ * g x) =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] fStar :=
    hg_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, inv_mul_cancel_left₀ hC_pos.ne']
  have hfStar_int : IntegrableOn fStar (Ico (0 : ℝ) 1) volume :=
    integrableOn_of_measurable_bounded hfStar_meas fun x hx ↦ by
      rw [abs_of_nonneg (hfStar_nn x hx)]; exact hfStar_bdd x hx
  have hfStar_nn_ae : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)), 0 ≤ fStar y :=
    ae_restrict_of_forall_mem measurableSet_Ico hfStar_nn
  let ν : Measure (Ico (0 : ℝ) 1) :=
    (restrictIcoMeasure (volume : Measure ℝ)).withDensity fun x ↦ ENNReal.ofReal (fStar x.1)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [withDensity_restrictIcoMeasure_apply hfStar_int hfStar_nn_ae MeasurableSet.univ,
          Subtype.coe_image_univ, hfStar_one, ENNReal.ofReal_one]⟩
  have hν_mp : MeasurePreserving (restrictIcoMap (seqGreedyCompose β n)) ν ν := by
    have hT := hF.isLasotaYorkeMap.measurable_restrictIcoMap
    refine ⟨hT, Measure.ext fun B hB ↦ ?_⟩
    have hE_sub : Subtype.val '' B ⊆ Ico (0 : ℝ) 1 := by rintro _ ⟨x, _, rfl⟩; exact x.2
    rw [Measure.map_apply hT hB,
      withDensity_restrictIcoMeasure_apply hfStar_int hfStar_nn_ae (hT hB),
      withDensity_restrictIcoMeasure_apply hfStar_int hfStar_nn_ae hB,
      image_val_preimage_restrictIcoMap hF.mapsTo_Ico B,
      ← hF.isLasotaYorkeMap.setIntegral_lyPerronFrobeniusOp hfStar_int
        (measurableEmbedding_icoVal.measurableSet_image.mpr hB),
      inter_eq_left.mpr hE_sub]
    exact congrArg ENNReal.ofReal <| integral_congr_ae <|
      ae_restrict_of_ae_restrict_of_subset hE_sub hfStar_fix
  have hμ_eq : seqGreedyMeasure β n hn hβ = (restrictIcoMeasure (volume : Measure ℝ)).withDensity
      (fun x ↦ ENNReal.ofReal (C⁻¹ * g x.1)) :=
    (eq_seqGreedyMeasure_of_ac hn hβ (withDensity_absolutelyContinuous _ _) hν_mp).symm.trans <|
      withDensity_congr_ae <| Filter.Eventually.mono (ae_restrictIcoMeasure_of_ae_Ico hfStar_ae)
        fun _ hx ↦ congrArg ENNReal.ofReal hx.symm
  refine ⟨hC_pos, hμ_eq, ?_⟩
  rw [hμ_eq]
  exact Measure.rnDeriv_withDensity (restrictIcoMeasure (volume : Measure ℝ))
    (ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_goraUnnormDensity hs)).comp measurable_subtype_coe))
private lemma not_hasEigenvalue_one_goraMatrix_racine13Comp :
    ¬ Module.End.HasEigenvalue (Matrix.toLin'
      (goraMatrix (seqGreedyCompose (cyclicBase racine13Base) 2) racine13CompPartition
        (baseProd (cyclicBase racine13Base) 0 2))) 1 := by
  rw [not_hasEigenvalue_one_iff_isUnit, goraMatrix_racine13Comp, neg_zero, zero_add]
  exact isUnit_one
/-- **Worked example (`racine13Base`)**: explicit density of the unique invariant AC probability
measure for `seqGreedyCompose (cyclicBase racine13Base) 2`. -/
theorem seqGreedyMeasure_racine13Base_density :
    seqGreedyMeasure (cyclicBase racine13Base) 2 (by omega)
        (fun _ _ ↦ cyclicBase_one_lt isAlternateBase_racine13Base.2 _) =
      (restrictIcoMeasure (volume : Measure ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal
          ((1 + 3 / racine13Base 0 ^ 2)⁻¹ *
            (1 + 3 / racine13Base 0 * (Icc (0 : ℝ) (1 / racine13Base 0)).indicator 1 x.1))) := by
  obtain ⟨-, hdens, -⟩ := goraDensity_eq_seqGreedyMeasure (by omega : 1 ≤ 2)
    (fun _ _ ↦ cyclicBase_one_lt isAlternateBase_racine13Base.2 _)
    isConstSlopePartitionMap_racine13Comp not_hasEigenvalue_one_goraMatrix_racine13Comp
  rw [setIntegral_goraUnnormDensity_racine13Comp_Ico] at hdens
  simp_rw [goraUnnormDensity_racine13Comp] at hdens; exact hdens
/-- **Worked example (`racine13Base`)**: the unique invariant AC probability measure for
`seqGreedyCompose (cyclicBase racine13Base) 2` assigns mass `(13 + √13) / 26` to `[0, 1 / β₀)`. -/
theorem seqGreedyMeasure_racine13Base_Ico :
    seqGreedyMeasure (cyclicBase racine13Base) 2 (by omega)
        (fun _ _ ↦ cyclicBase_one_lt isAlternateBase_racine13Base.2 _)
        (Subtype.val ⁻¹' Ico (0 : ℝ) (1 / racine13Base 0)) =
      ENNReal.ofReal ((13 + Real.sqrt 13) / 26) := by
  have hF := isConstSlopePartitionMap_racine13Comp
  obtain ⟨hC_pos, hdens, -⟩ := goraDensity_eq_seqGreedyMeasure (by omega : 1 ≤ 2)
    (fun _ _ ↦ cyclicBase_one_lt isAlternateBase_racine13Base.2 _) hF
    not_hasEigenvalue_one_goraMatrix_racine13Comp
  let g := goraUnnormDensity (seqGreedyCompose (cyclicBase racine13Base) 2) racine13CompPartition
    (baseProd (cyclicBase racine13Base) 0 2)
  have hb0_gt1 : 1 < racine13Base 0 := isAlternateBase_racine13Base.2 0
  have hb0_pos : 0 < racine13Base 0 := zero_lt_one.trans hb0_gt1
  have hg_nn : ∀ y : ℝ, 0 ≤ (∫ x in Ico (0 : ℝ) 1, g x)⁻¹ * g y := fun y ↦ by
    refine mul_nonneg (inv_nonneg.mpr hC_pos.le) ?_
    dsimp only [g]; rw [goraUnnormDensity_racine13Comp]
    have h1 := indicator_nonneg (s := Icc (0 : ℝ) (1 / racine13Base 0)) (f := (1 : ℝ → ℝ))
      (fun _ _ ↦ zero_le_one) y
    positivity
  rw [hdens, withDensity_restrictIcoMeasure_apply
      ((integrableOn_goraUnnormDensity_Ico hF.one_lt_slope).const_mul _)
      (Eventually.of_forall hg_nn) (measurableSet_Ico.preimage measurable_subtype_coe),
    Subtype.image_preimage_coe,
    inter_eq_right.mpr (Ico_subset_Ico_right ((div_lt_one hb0_pos).mpr hb0_gt1).le),
    integral_const_mul]
  exact congrArg ENNReal.ofReal normalized_setIntegral_goraUnnormDensity_racine13Comp
end GoraExplicitDensity

end Papers.arxiv_2102_08627
