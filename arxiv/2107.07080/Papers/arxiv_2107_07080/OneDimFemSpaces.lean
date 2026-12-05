module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Leng, Xiaochuan Tian, Leszek Demkowicz,
   Hector Gomez, John T. Foster, "A Petrov-Galerkin method for nonlocal convection-dominated
   diffusion problems", arXiv:2107.07080v1, https://arxiv.org/abs/2107.07080v1, DOI:
   https://doi.org/10.1016/j.jcp.2021.110919. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.GlobalSpace
public import PaperLib.NumericalAnalysis.FiniteElement.OptimalTest.Mixed
public import Papers.arxiv_2107_07080.Adjoints
public import Papers.arxiv_2107_07080.OperatorLifts
public import Papers.arxiv_2107_07080.LocalOpt
public import Papers.arxiv_2107_07080.OneDimMeshes
public import Papers.arxiv_2107_07080.ManufacturedSolutions

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# One-Dimensional Finite Element Energy Subspaces and Discrete Mixed Petrov–Galerkin Solvability

This module formalizes the one-dimensional conforming and discontinuous piecewise-polynomial
subspaces of $S_\delta(0, 1)$, unifies the general nonlocal diffusion and gradient operators with
their explicit one-dimensional constant-kernel forms, and establishes unconditional discrete
inf–sup stability and unique discrete mixed Petrov–Galerkin solvability under both
$\|\cdot\|_{\mathrm{eng}, V}$ and $\|\cdot\|_{\mathrm{app}, V}$ in `arXiv:2107.07080v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_07080.piecewisePolyEnergySubmodule`,
  `Papers.arxiv_2107_07080.conformingPolyEnergySubmodule`,
  `Papers.arxiv_2107_07080.conformingPolyEnergySubmodule_mono`,
  `Papers.arxiv_2107_07080.completeSpace_conformingPolyEnergySubmodule`,
  `Papers.arxiv_2107_07080.conformingP1EnergySubmodule`,
  `Papers.arxiv_2107_07080.conformingP2ZeroEnergySubmodule`,
  `Papers.arxiv_2107_07080.finrank_conformingP1EnergySubmodule`,
  `Papers.arxiv_2107_07080.finrank_conformingP2ZeroEnergySubmodule`.
* `Papers.arxiv_2107_07080.nlDiffusion_constDiffKernel1D_eq`,
  `Papers.arxiv_2107_07080.nlGradient_constConvKernel1D_eq`,
  `Papers.arxiv_2107_07080.confusionBilin1D`, `Papers.arxiv_2107_07080.confusionBilin1DApprox`,
  `Papers.arxiv_2107_07080.confusionBilin1D_self_eq`,
  `Papers.arxiv_2107_07080.satisfiesInfSupWith_confusionBilin1D_energyNorm`,
  `Papers.arxiv_2107_07080.satisfiesInfSupWith_confusionBilin1DApprox`,
  `Papers.arxiv_2107_07080.existsUnique_discreteMixed1D_energyNorm`,
  `Papers.arxiv_2107_07080.existsUnique_discreteMixed1D_approxOptNorm`.

## Source correspondence

* `main.tex` (Section 2, lines 216–249; Section 4.1–4.4,
  lines 668, 728–736, 813–916, 963; Equations (7), (38)–(41)).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_07080

open _root_.MeasureTheory Set NonlocalPDE ContinuousLinearMap Module PaperLib
open scoped ENNReal InnerProductSpace NNReal Topology

namespace FiniteElement

abbrev globalHatBasis {N : ℕ} (y : Fin (N + 2) → ℝ) (i : Fin (N + 2)) (t : ℝ) : ℝ :=
  FreeKnotSpline.hatBasis y i t

private lemma globalHatBasis_eq_re_globalHatExpansion {N : ℕ} (y : Fin (N + 2) → ℝ)
    (i : Fin (N + 2)) (t : ℝ) :
    globalHatBasis y i t =
      (PaperLib.FiniteElement.globalHatExpansion y
        (fun k ↦ if k = i then (1 : ℂ) else 0) t).re := by
  rw [PaperLib.FiniteElement.globalHatExpansion_apply]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp [globalHatBasis]

private lemma globalHatBasis_knot {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (i j : Fin (N + 2)) : globalHatBasis y i (y j) = if i = j then 1 else 0 := by
  rw [globalHatBasis_eq_re_globalHatExpansion,
    PaperLib.FiniteElement.globalHatExpansion_knot hy _ j]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

private lemma globalHatBasis_eq_zero_of_notMem {N : ℕ} (y : Fin (N + 2) → ℝ) (i : Fin (N + 2))
    {t : ℝ} (ht : t ∉ Set.Icc (y 0) (y (Fin.last (N + 1)))) : globalHatBasis y i t = 0 := by
  rw [globalHatBasis_eq_re_globalHatExpansion,
    PaperLib.FiniteElement.globalHatExpansion_eq_zero_of_notMem y _ ht, Complex.zero_re]

private lemma continuous_globalHatBasis {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    {i : Fin (N + 2)} (hi0 : i ≠ 0) (hiL : i ≠ Fin.last (N + 1)) :
    Continuous (globalHatBasis y i) := by
  have hsub : Order.IsStrictIntervalSubdivision y (y 0) (y (Fin.last (N + 1))) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hy, rfl, rfl⟩
  have hlt : y 0 < y (Fin.last (N + 1)) := hy (Fin.lt_def.mpr (by simp [Fin.val_last]))
  have hcontOn : ContinuousOn (globalHatBasis y i) (Set.Icc (y 0) (y (Fin.last (N + 1)))) := by
    have hC := PaperLib.FiniteElement.continuousOn_globalHatExpansion hsub
      (fun k ↦ if k = i then (1 : ℂ) else 0)
    exact (Complex.continuous_re.comp_continuousOn hC).congr
      fun t _ ↦ globalHatBasis_eq_re_globalHatExpansion y i t
  have hzero_left : ∀ t ∈ Set.Iic (y 0), globalHatBasis y i t = 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt_t
    · rw [globalHatBasis_knot hy, ite_eq_right hi0]
    · exact globalHatBasis_eq_zero_of_notMem y i fun h ↦ hlt_t.not_ge h.1
  have hzero_right :
      ∀ t ∈ Set.Ici (y (Fin.last (N + 1))), globalHatBasis y i t = 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hgt_t
    · rw [globalHatBasis_knot hy, ite_eq_right hiL]
    · exact globalHatBasis_eq_zero_of_notMem y i fun h ↦ hgt_t.not_ge h.2
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t (y 0) with ht0 | rfl | ht0
  · exact ((continuousOn_const (c := (0 : ℝ))).congr hzero_left).continuousAt (Iic_mem_nhds ht0)
  · have hL : ContinuousWithinAt (globalHatBasis y i) (Set.Iic (y 0)) (y 0) :=
      ((continuousOn_const (c := (0 : ℝ))).congr hzero_left).continuousWithinAt
        (Set.mem_Iic.mpr le_rfl)
    have hR : ContinuousWithinAt (globalHatBasis y i) (Set.Ici (y 0)) (y 0) :=
      (hcontOn.continuousWithinAt (left_mem_Icc.mpr hlt.le)).mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset
          (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun _ h ↦ ⟨h.1, h.2.le⟩))
    simpa only [Set.Iic_union_Ici, continuousWithinAt_univ] using hL.union hR
  · rcases lt_trichotomy t (y (Fin.last (N + 1))) with htL | rfl | htL
    · exact hcontOn.continuousAt (Icc_mem_nhds ht0 htL)
    · have hL : ContinuousWithinAt (globalHatBasis y i) (Set.Iic (y (Fin.last (N + 1))))
          (y (Fin.last (N + 1))) :=
        (hcontOn.continuousWithinAt (right_mem_Icc.mpr hlt.le)).mono_left
          (nhdsWithin_le_iff.mpr (Filter.mem_of_superset
            (inter_mem_nhdsWithin _ (Ioi_mem_nhds hlt)) fun _ h ↦ ⟨h.2.le, h.1⟩))
      have hR : ContinuousWithinAt (globalHatBasis y i) (Set.Ici (y (Fin.last (N + 1))))
          (y (Fin.last (N + 1))) :=
        ((continuousOn_const (c := (0 : ℝ))).congr hzero_right).continuousWithinAt
          (Set.mem_Ici.mpr le_rfl)
      simpa only [Set.Iic_union_Ici, continuousWithinAt_univ] using hL.union hR
    · exact ((continuousOn_const (c := (0 : ℝ))).congr hzero_right).continuousAt (Ici_mem_nhds htL)

end FiniteElement

/-! ### 1. Conforming and Piecewise-Polynomial Energy Subspaces -/

section FemSubspaces

private lemma memLp_Ioo01_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq_norm
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
  exact ((hf.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma memLp_indicator_Ioo01_ext (δ : ℝ) {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    MemLp ((Set.Ioo (0 : ℝ) 1).indicator φ) 2
      (volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ)) := by
  have hmeas : MeasurableSet (Set.Ioo (0 : ℝ) 1) := measurableSet_Ioo
  rwa [memLp_indicator_iff_restrict hmeas.nullMeasurableSet, Measure.restrict_restrict hmeas,
    Set.inter_eq_left.mpr (NonlocalPDE.subset_extendedDomain (Set.Ioo (0 : ℝ) 1) δ)]

private def indicatorToEnergySpace (δ : ℝ) [Fact (0 < δ)] {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) : EnergySpace1D δ :=
  let ψ : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator φ
  have hψ_lp := memLp_indicator_Ioo01_ext δ hφ
  have hψ_int : hψ_lp.toLp ψ =ᵐ[
      volume.restrict (NonlocalPDE.interactionDomain (Set.Ioo (0 : ℝ) 1) δ)] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (NonlocalPDE.interactionDomain_subset_extendedDomain (Set.Ioo (0 : ℝ) 1) δ) hψ_lp.coeFn_toLp,
      ae_restrict_mem (NonlocalPDE.measurableSet_interactionDomain measurableSet_Ioo δ)]
      with x hx hxint
    rw [hx]
    exact Set.indicator_of_notMem
      (Set.disjoint_left.mp (NonlocalPDE.disjoint_interactionDomain _ δ).symm hxint) φ
  NonlocalEnergySpace.ofSubtype ⟨hψ_lp.toLp ψ,
    NonlocalPDE.mem_nonlocalEnergySubmodule_of_bdd Fact.out instFactIsBoundedIoo01.out (3 / 2)
      (fun r _ ↦ NonlocalPDE.constDiffKernel1D_le r) hψ_int⟩

private lemma indicatorToEnergySpace_ae_Ioo (δ : ℝ) [Fact (0 < δ)] {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    (indicatorToEnergySpace δ hφ).toLp =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] φ := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (NonlocalPDE.subset_extendedDomain (Set.Ioo (0 : ℝ) 1) δ)
    (memLp_indicator_Ioo01_ext δ hφ).coeFn_toLp,
    ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with x hx hxIoo
  rw [indicatorToEnergySpace, NonlocalEnergySpace.toLp_ofSubtype]
  dsimp only at hx ⊢
  rw [hx, Set.indicator_of_mem hxIoo]

private lemma eq_zero_or_one_of_mem_Icc {t : ℝ} (htIcc : t ∈ Set.Icc (0 : ℝ) 1)
    (htIoo : t ∉ Set.Ioo (0 : ℝ) 1) : t = 0 ∨ t = 1 := by
  rcases eq_or_lt_of_le htIcc.1 with rfl | h0
  · exact Or.inl rfl
  · exact Or.inr (eq_or_lt_of_le htIcc.2 |>.resolve_right fun h1 ↦ htIoo ⟨h0, h1⟩)

private lemma indicatorToEnergySpace_ae_ext (δ : ℝ) [Fact (0 < δ)] {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hout : ∀ x ∉ Set.Icc (0 : ℝ) 1, φ x = 0) :
    (indicatorToEnergySpace δ hφ).toLp =ᵐ[
      volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ)] φ := by
  have hnull : ({(0 : ℝ), 1} : Set ℝ)ᶜ ∈
      ae (volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ)) := by
    rw [mem_ae_iff, compl_compl]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq
      (((Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)).measure_zero volume)) zero_le
  filter_upwards [(memLp_indicator_Ioo01_ext δ hφ).coeFn_toLp, hnull] with x hx hne
  rw [indicatorToEnergySpace, NonlocalEnergySpace.toLp_ofSubtype]
  dsimp only at hx ⊢
  rw [hx]
  by_cases hxI : x ∈ Set.Ioo (0 : ℝ) 1
  · exact Set.indicator_of_mem hxI φ
  · rw [Set.indicator_of_notMem hxI]
    exact (hout x fun hIcc ↦ hne <| by
      rcases eq_zero_or_one_of_mem_Icc hIcc hxI with rfl | rfl <;> simp).symm

private lemma lp_finset_sum_ae_eq {ι : Type*} {μ₁ μ₂ : Measure ℝ}
    (hle : μ₁ ≤ μ₂) (s : Finset ι) (v : ι → Lp ℝ 2 μ₂) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, v i =ᵐ[μ₁] g i) :
    (∑ i ∈ s, v i : Lp ℝ 2 μ₂) =ᵐ[μ₁] fun t ↦ ∑ i ∈ s, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ae_mono hle (Lp.coeFn_zero ℝ 2 μ₂)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [ae_mono hle (Lp.coeFn_add (v a) (∑ i ∈ s, v i)),
        hg a (Finset.mem_insert_self a s),
        ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)] with t h1 h2 h3
      simp only [Finset.sum_insert ha, Pi.add_apply] at h1 ⊢
      rw [h1, h2, h3]

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  fun_prop

private lemma cell_subset_Ioo01 {M : ℕ} {y : Fin (M + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y 0 1) (j : Fin (M + 1)) :
    Set.Ioo (y j.castSucc) (y j.succ) ⊆ Set.Ioo (0 : ℝ) 1 :=
  Ioo_subset_Ioo
    (hy.isIntervalSubdivision.apply_zero ▸ hy.isIntervalSubdivision.monotone (Fin.zero_le _))
    (hy.isIntervalSubdivision.apply_last ▸ hy.isIntervalSubdivision.monotone (Fin.le_last _))

/-- Discontinuous piecewise-polynomial subspace of $S_\delta(0, 1)$ of degree $\le p$ on a
one-dimensional partition `y : Fin (M + 2) → ℝ`. -/
def piecewisePolyEnergySubmodule (δ : ℝ) {M : ℕ} (y : Fin (M + 2) → ℝ)
    (p : ℕ) : Submodule ℝ (EnergySpace1D δ) where
  carrier := {u : EnergySpace1D δ | ∀ j : Fin (M + 1), ∃ q : Polynomial ℝ, q.natDegree ≤ p ∧
    u.toLp =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo (y j.castSucc) (y j.succ))]
      fun t ↦ q.eval t}
  zero_mem' j := ⟨0, by simp, by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.inter_subset_left.trans (NonlocalPDE.subset_extendedDomain _ δ))
      (Lp.coeFn_zero ℝ 2 (volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ)))]
      with t ht
    change (0 : EnergySpace1D δ).toLp t = (0 : Polynomial ℝ).eval t
    rw [NonlocalEnergySpace.toLp_zero, ht]; simp⟩
  add_mem' := by
    intro u v hu hv j
    obtain ⟨q₁, hd₁, hq₁⟩ := hu j
    obtain ⟨q₂, hd₂, hq₂⟩ := hv j
    refine ⟨q₁ + q₂, (Polynomial.natDegree_add_le _ _).trans (max_le hd₁ hd₂), ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.inter_subset_left.trans (NonlocalPDE.subset_extendedDomain _ δ))
      (Lp.coeFn_add u.toLp v.toLp), hq₁, hq₂] with t ht h1 h2
    change (u + v).toLp t = (q₁ + q₂).eval t
    rw [NonlocalEnergySpace.toLp_add]
    simp only [Pi.add_apply, Polynomial.eval_add] at *
    rw [ht, h1, h2]
  smul_mem' := by
    intro c u hu j
    obtain ⟨q, hd, hq⟩ := hu j
    refine ⟨Polynomial.C c * q, (Polynomial.natDegree_C_mul_le _ _).trans hd, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.inter_subset_left.trans (NonlocalPDE.subset_extendedDomain _ δ))
      (Lp.coeFn_smul c u.toLp), hq] with t ht h1
    change (c • u).toLp t = (Polynomial.C c * q).eval t
    rw [NonlocalEnergySpace.toLp_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C] at *
    rw [ht, h1]

/-- Cell-by-cell membership characterization of `piecewisePolyEnergySubmodule` for any strict
interval subdivision `y` of `[0, 1]`. -/
theorem mem_piecewisePolyEnergySubmodule_iff {δ : ℝ} {M : ℕ}
    {y : Fin (M + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y 0 1) (p : ℕ)
    {u : EnergySpace1D δ} :
    u ∈ piecewisePolyEnergySubmodule δ y p ↔
      ∀ j : Fin (M + 1), ∃ q : Polynomial ℝ, q.natDegree ≤ p ∧
        u.toLp =ᵐ[volume.restrict (Set.Ioo (y j.castSucc) (y j.succ))] fun t ↦ q.eval t := by
  simp only [piecewisePolyEnergySubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  exact forall_congr' fun j ↦ by rw [inter_eq_right.mpr (cell_subset_Ioo01 hy j)]

/-- Conforming continuous piecewise-polynomial subspace of $S_\delta(0, 1)$ of degree $\le p$
vanishing outside $(0, 1)$. -/
def conformingPolyEnergySubmodule (δ : ℝ) {M : ℕ} (y : Fin (M + 2) → ℝ)
    (p : ℕ) : Submodule ℝ (EnergySpace1D δ) where
  carrier := {u : EnergySpace1D δ | ∃ φ : ℝ → ℝ, Continuous φ ∧
    (∀ t ∉ Set.Ioo (0 : ℝ) 1, φ t = 0) ∧
    (u.toLp =ᵐ[volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ)] φ) ∧
    ∀ j : Fin (M + 1), ∃ q : Polynomial ℝ, q.natDegree ≤ p ∧
      Set.EqOn φ (fun t ↦ q.eval t) (Set.Icc (y j.castSucc) (y j.succ))}
  zero_mem' := ⟨0, continuous_zero, fun _ _ ↦ rfl,
    by rw [NonlocalEnergySpace.toLp_zero]; exact Lp.coeFn_zero ℝ 2 _,
    fun _ ↦ ⟨0, by simp, fun _ _ ↦ by simp⟩⟩
  add_mem' := by
    rintro u v ⟨φ₁, hc₁, ho₁, hae₁, hp₁⟩ ⟨φ₂, hc₂, ho₂, hae₂, hp₂⟩
    refine ⟨φ₁ + φ₂, hc₁.add hc₂, fun t ht ↦ by simp [ho₁ t ht, ho₂ t ht], ?_, fun j ↦ ?_⟩
    · filter_upwards [Lp.coeFn_add u.toLp v.toLp, hae₁, hae₂] with t ht h1 h2
      change (u + v).toLp t = (φ₁ + φ₂) t
      rw [NonlocalEnergySpace.toLp_add]
      simp only [Pi.add_apply] at *
      rw [ht, h1, h2]
    · obtain ⟨q₁, hd₁, hq₁⟩ := hp₁ j
      obtain ⟨q₂, hd₂, hq₂⟩ := hp₂ j
      exact ⟨q₁ + q₂, (Polynomial.natDegree_add_le _ _).trans (max_le hd₁ hd₂),
        fun _ ht ↦ by simp [hq₁ ht, hq₂ ht]⟩
  smul_mem' := by
    rintro c u ⟨φ, hc, ho, hae, hp⟩
    refine ⟨c • φ, continuous_const.smul hc, fun t ht ↦ by simp [ho t ht], ?_, fun j ↦ ?_⟩
    · filter_upwards [Lp.coeFn_smul c u.toLp, hae] with t ht h1
      change (c • u).toLp t = (c • φ) t
      rw [NonlocalEnergySpace.toLp_smul]
      simp only [Pi.smul_apply, smul_eq_mul] at *
      rw [ht, h1]
    · obtain ⟨q, hd, hq⟩ := hp j
      exact ⟨Polynomial.C c * q, (Polynomial.natDegree_C_mul_le _ _).trans hd,
        fun _ ht ↦ by simp [hq ht]⟩

/-- Membership characterization for `conformingPolyEnergySubmodule`. -/
@[simp, grind =]
theorem mem_conformingPolyEnergySubmodule_iff {δ : ℝ} {M : ℕ}
    {y : Fin (M + 2) → ℝ} {p : ℕ} {u : EnergySpace1D δ} :
    u ∈ conformingPolyEnergySubmodule δ y p ↔
      ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ t ∉ Set.Ioo (0 : ℝ) 1, φ t = 0) ∧
        (u.toLp =ᵐ[volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ)] φ) ∧
        ∀ j : Fin (M + 1), ∃ q : Polynomial ℝ, q.natDegree ≤ p ∧
          Set.EqOn φ (fun t ↦ q.eval t) (Set.Icc (y j.castSucc) (y j.succ)) := by rfl

/-- Inclusion of conforming piecewise polynomials into discontinuous piecewise polynomials of the
same degree `p`. -/
theorem conformingPolyEnergySubmodule_le_piecewisePolyEnergySubmodule {δ : ℝ}
    {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y 0 1) (p : ℕ) :
    conformingPolyEnergySubmodule δ y p ≤ piecewisePolyEnergySubmodule δ y p := by
  rintro u ⟨φ, -, -, hae, hp⟩
  rw [mem_piecewisePolyEnergySubmodule_iff hy]
  intro j
  obtain ⟨q, hd, hq⟩ := hp j
  refine ⟨q, hd, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    ((cell_subset_Ioo01 hy j).trans (NonlocalPDE.subset_extendedDomain _ _)) hae,
    ae_restrict_mem measurableSet_Ioo] with t ht htI
  rw [ht, hq (Ioo_subset_Icc_self htI)]

/-- Monotonicity of `conformingPolyEnergySubmodule` in the polynomial degree `p ≤ p_tilde`,
connecting trial spaces of degree `p` to enriched test spaces of degree `p + dp`. -/
theorem conformingPolyEnergySubmodule_mono {δ : ℝ} {M : ℕ}
    (y : Fin (M + 2) → ℝ) {p p_tilde : ℕ} (hp : p ≤ p_tilde) :
    conformingPolyEnergySubmodule δ y p ≤ conformingPolyEnergySubmodule δ y p_tilde := by
  rintro u ⟨φ, hc, ho, hae, hpoly⟩
  exact ⟨φ, hc, ho, hae, fun j ↦ let ⟨q, hd, hq⟩ := hpoly j; ⟨q, hd.trans hp, hq⟩⟩

/-- Every discontinuous piecewise-polynomial energy subspace on a strict subdivision of `[0, 1]`
is finite-dimensional. -/
theorem finiteDimensional_piecewisePolyEnergySubmodule {δ : ℝ} [Fact (0 < δ)] {M : ℕ}
    {y : Fin (M + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y 0 1) (p : ℕ) :
    FiniteDimensional ℝ (piecewisePolyEnergySubmodule δ y p) := by
  let gFun : Fin (M + 1) × Fin (p + 1) → ℝ → ℝ := fun jk t ↦
    (Set.Ioo (y jk.1.castSucc) (y jk.1.succ)).indicator (fun s ↦ s ^ jk.2.val) t
  have hg_lp : ∀ jk : Fin (M + 1) × Fin (p + 1),
      MemLp (gFun jk) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun jk ↦
    (memLp_Ioo01_of_continuousOn (continuous_pow jk.2.val).continuousOn).indicator
      (measurableSet_Ioo :
        MeasurableSet (Set.Ioo (y jk.1.castSucc) (y jk.1.succ))).nullMeasurableSet
  let e : Fin (M + 1) × Fin (p + 1) → EnergySpace1D δ := fun jk ↦
    indicatorToEnergySpace δ (hg_lp jk)
  have hle : piecewisePolyEnergySubmodule δ y p ≤ Submodule.span ℝ (Set.range e) := by
    intro u hu
    rw [mem_piecewisePolyEnergySubmodule_iff hy] at hu
    choose qs hdeg hqs using hu
    let w : EnergySpace1D δ := ∑ j : Fin (M + 1), ∑ k : Fin (p + 1),
      (qs j).coeff k.val • e (j, k)
    have hw_mem : w ∈ Submodule.span ℝ (Set.range e) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, k), rfl⟩)
    suffices u = w by rwa [this]
    refine NonlocalEnergySpace.toLp_injective (Lp.ext ?_)
    have h_Ioo : u.toLp =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] w.toLp := by
      have hcover : Set.Ioo (0 : ℝ) 1 ⊆
          (⋃ j : Fin (M + 1), Set.Ioo (y j.castSucc) (y j.succ)) ∪ Set.range y := fun t ht ↦ by
        by_cases hr : t ∈ Set.range y
        · exact Or.inr hr
        · have hmem : t ∈ ⋃ j : Fin (M + 1), Set.Icc (y j.castSucc) (y j.succ) := by
            rw [hy.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos M)]
            exact Ioo_subset_Icc_self ht
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
          exact Or.inl <| Set.mem_iUnion.mpr ⟨j,
            lt_of_le_of_ne hj.1 fun h ↦ hr ⟨j.castSucc, h⟩,
            lt_of_le_of_ne hj.2 fun h ↦ hr ⟨j.succ, h.symm⟩⟩
      have hμ_le : volume.restrict (Set.Ioo (0 : ℝ) 1) ≤
          volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ) :=
        Measure.restrict_mono (NonlocalPDE.subset_extendedDomain _ _) le_rfl
      have hae_w : w.toLp =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun t ↦
          ∑ j : Fin (M + 1), ∑ k : Fin (p + 1), (qs j).coeff k.val * gFun (j, k) t := by
        have hsum_lp : w.toLp = ∑ j : Fin (M + 1), ∑ k : Fin (p + 1),
            (qs j).coeff k.val • (e (j, k)).toLp := by
          simp only [w, NonlocalEnergySpace.toLp_sum, NonlocalEnergySpace.toLp_smul]
        rw [hsum_lp]
        refine lp_finset_sum_ae_eq hμ_le Finset.univ _ _ fun j _ ↦
          lp_finset_sum_ae_eq hμ_le Finset.univ _ _ fun k _ ↦ ?_
        filter_upwards [ae_mono hμ_le (Lp.coeFn_smul ((qs j).coeff k.val) (e (j, k)).toLp),
          indicatorToEnergySpace_ae_Ioo δ (hg_lp (j, k))] with t ht1 ht2
        simp only [Pi.smul_apply, smul_eq_mul] at ht1
        rw [ht1, ht2]
      have hae_cells : ∀ j₀ : Fin (M + 1),
          u.toLp =ᵐ[volume.restrict (Set.Ioo (y j₀.castSucc) (y j₀.succ))] w.toLp := fun j₀ ↦ by
        filter_upwards [hqs j₀,
          ae_restrict_of_ae_restrict_of_subset (cell_subset_Ioo01 hy j₀) hae_w,
          ae_restrict_mem measurableSet_Ioo] with t hu_t hw_t ht_cell
        rw [hu_t, hw_t, Finset.sum_eq_single j₀
          (fun j _ hne ↦ Finset.sum_eq_zero fun k _ ↦ by
            have hnot := Set.disjoint_right.mp
              (Order.pairwiseDisjoint_Ioo_castSucc_succ hy.strictMono.monotone
                (Set.mem_univ j) (Set.mem_univ j₀) hne) ht_cell
            simp [gFun, hnot])
          (fun h ↦ absurd (Finset.mem_univ j₀) h)]
        have hcell : ∑ k : Fin (p + 1), (qs j₀).coeff k.val * gFun (j₀, k) t =
            ∑ k : Fin (p + 1), (qs j₀).coeff k.val * t ^ k.val :=
          Finset.sum_congr rfl fun k _ ↦ by simp [gFun, ht_cell]
        rw [hcell, Fin.sum_univ_eq_sum_range (fun k ↦ (qs j₀).coeff k * t ^ k)]
        exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg j₀)) t
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      have hae_union : ∀ᵐ t ∂volume,
          t ∈ ⋃ j : Fin (M + 1), Set.Ioo (y j.castSucc) (y j.succ) →
            u.toLp t = w.toLp t := by
        have hu_iff := (ae_restrict_iUnion_iff
          (fun j : Fin (M + 1) ↦ Set.Ioo (y j.castSucc) (y j.succ))
          (fun t ↦ u.toLp t = w.toLp t)).mpr hae_cells
        exact (ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)).mp hu_iff
      have hnot_range : ∀ᵐ t ∂volume, t ∉ Set.range y := by
        simp only [ae_iff, Classical.not_not, Set.ofPred_mem_eq]
        exact (Set.finite_range y).measure_zero volume
      filter_upwards [hae_union, hnot_range] with t ht_u ht_r ht_Ioo
      exact (hcover ht_Ioo).elim ht_u fun h ↦ absurd h ht_r
    have hle_ext : volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ) ≤
        volume.restrict (Set.Ioo (0 : ℝ) 1) +
          volume.restrict (NonlocalPDE.interactionDomain (Set.Ioo (0 : ℝ) 1) δ) := by
      rw [NonlocalPDE.extendedDomain_def]; exact Measure.restrict_union_le _ _
    exact ae_mono hle_ext (ae_add_measure_iff.mpr
      ⟨h_Ioo, u.ae_zero_interactionDomain.trans w.ae_zero_interactionDomain.symm⟩)
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range e)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  exact Submodule.finiteDimensional_of_le hle

/-- Every conforming continuous piecewise-polynomial energy subspace on a strict subdivision of
`[0, 1]` is finite-dimensional. -/
theorem finiteDimensional_conformingPolyEnergySubmodule {δ : ℝ} [Fact (0 < δ)] {M : ℕ}
    {y : Fin (M + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y 0 1) (p : ℕ) :
    FiniteDimensional ℝ (conformingPolyEnergySubmodule δ y p) := by
  have _ := finiteDimensional_piecewisePolyEnergySubmodule (δ := δ) hy p
  exact Submodule.finiteDimensional_of_le
    (conformingPolyEnergySubmodule_le_piecewisePolyEnergySubmodule hy p)

/-- Every conforming continuous piecewise-polynomial energy subspace on a strict subdivision of
`[0, 1]` is topologically complete. -/
theorem completeSpace_conformingPolyEnergySubmodule {δ : ℝ} [Fact (0 < δ)] {M : ℕ}
    {y : Fin (M + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y 0 1) (p : ℕ) :
    CompleteSpace (conformingPolyEnergySubmodule δ y p) := by
  have _ := finiteDimensional_conformingPolyEnergySubmodule (δ := δ) hy p
  exact FiniteDimensional.completeSpace ℝ (conformingPolyEnergySubmodule δ y p)

private def aeSpanEnergySubmodule (δ : ℝ) {n : ℕ} (b : Fin n → ℝ → ℝ) :
    Submodule ℝ (EnergySpace1D δ) where
  carrier := {u : EnergySpace1D δ | ∃ a : Fin n → ℝ,
    u.toLp =ᵐ[volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ)]
      fun t ↦ ∑ i : Fin n, a i * b i t}
  zero_mem' := ⟨0, by
    filter_upwards [Lp.coeFn_zero ℝ 2
      (volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ))] with t ht
    change (0 : EnergySpace1D δ).toLp t = _
    rw [NonlocalEnergySpace.toLp_zero]
    exact ht.trans (by simp)⟩
  add_mem' := by
    rintro u v ⟨a, ha⟩ ⟨a', ha'⟩
    refine ⟨a + a', ?_⟩
    filter_upwards [Lp.coeFn_add u.toLp v.toLp, ha, ha'] with t ht h1 h2
    change (u + v).toLp t = _
    rw [NonlocalEnergySpace.toLp_add]
    simp only [Pi.add_apply] at *
    rw [ht, h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  smul_mem' := by
    rintro c₀ u ⟨a, ha⟩
    refine ⟨c₀ • a, ?_⟩
    filter_upwards [Lp.coeFn_smul c₀ u.toLp, ha] with t ht h1
    change (c₀ • u).toLp t = _
    rw [NonlocalEnergySpace.toLp_smul]
    simp only [Pi.smul_apply, smul_eq_mul] at *
    rw [ht, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Conforming $P^1_0$ energy subspace spanned by the $M$ interior hat basis functions. -/
def conformingP1EnergySubmodule (δ : ℝ) {M : ℕ} (y : Fin (M + 2) → ℝ) :
    Submodule ℝ (EnergySpace1D δ) :=
  aeSpanEnergySubmodule δ (fun i : Fin M ↦ FiniteElement.globalHatBasis y i.succ.castSucc)

/-- Membership characterization for `conformingP1EnergySubmodule`. -/
@[simp, grind =]
theorem mem_conformingP1EnergySubmodule_iff {δ : ℝ} {M : ℕ}
    {y : Fin (M + 2) → ℝ} {u : EnergySpace1D δ} :
    u ∈ conformingP1EnergySubmodule δ y ↔
      ∃ a : Fin M → ℝ,
        u.toLp =ᵐ[volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ)]
          fun t ↦ ∑ i : Fin M, a i * FiniteElement.globalHatBasis y i.succ.castSucc t := by rfl

/-- Conforming $P^2_0$ energy subspace spanned by the $2M + 1$ interior quadratic Lagrange basis
functions. -/
def conformingP2ZeroEnergySubmodule (δ : ℝ) {M : ℕ} (y : Fin (M + 2) → ℝ)
    (c : Fin (M + 1) → ℝ) : Submodule ℝ (EnergySpace1D δ) :=
  aeSpanEnergySubmodule δ (FiniteElement.globalQuadInteriorBasis y c)

/-- Membership characterization for `conformingP2ZeroEnergySubmodule`. -/
@[simp, grind =]
theorem mem_conformingP2ZeroEnergySubmodule_iff {δ : ℝ} {M : ℕ}
    {y : Fin (M + 2) → ℝ} {c : Fin (M + 1) → ℝ} {u : EnergySpace1D δ} :
    u ∈ conformingP2ZeroEnergySubmodule δ y c ↔
      ∃ a : Fin (2 * M + 1) → ℝ,
        u.toLp =ᵐ[volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ)]
          fun t ↦ ∑ k : Fin (2 * M + 1), a k * FiniteElement.globalQuadInteriorBasis y c k t := by
  rfl

private lemma real_poly_of_complex_poly {φ : ℝ → ℝ} {s : Set ℝ} {p : ℕ}
    (h : ∃ q : Polynomial ℂ, q.natDegree ≤ p ∧
      Set.EqOn (fun t ↦ (φ t : ℂ)) (fun t ↦ q.eval (t : ℂ)) s) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ p ∧ Set.EqOn φ (fun t ↦ q.eval t) s := by
  obtain ⟨qC, hdeg, hqC⟩ := h
  refine ⟨∑ k ∈ Finset.range (p + 1), Polynomial.C (qC.coeff k).re * Polynomial.X ^ k,
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le k).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))),
    fun t ht ↦ ?_⟩
  have hre : φ t = (qC.eval (t : ℂ)).re := by simpa using congrArg Complex.re (hqC ht)
  dsimp only
  rw [hre, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Complex.re_sum,
    poly_eval_finset_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [← Complex.ofReal_pow, Complex.mul_re]

private lemma complex_poly_of_real_poly {φ : ℝ → ℝ} {s : Set ℝ} {p : ℕ}
    (h : ∃ q : Polynomial ℝ, q.natDegree ≤ p ∧ Set.EqOn φ (fun t ↦ q.eval t) s) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ p ∧
      Set.EqOn (fun t ↦ (φ t : ℂ)) (fun t ↦ q.eval (t : ℂ)) s := by
  obtain ⟨q, hdeg, hq⟩ := h
  refine ⟨q.map Complex.ofRealHom, Polynomial.natDegree_map_le.trans hdeg, fun t ht ↦ ?_⟩
  dsimp only
  rw [hq ht, Polynomial.eval_map]
  exact (Polynomial.eval₂_hom Complex.ofRealHom t).symm

/-- Characterization of `conformingP1EnergySubmodule` as continuous piecewise linear functions
vanishing outside `(0, 1)`. -/
theorem conformingP1EnergySubmodule_eq_conformingPolyEnergySubmodule {δ : ℝ}
    {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y 0 1) :
    conformingP1EnergySubmodule δ y = conformingPolyEnergySubmodule δ y 1 := by
  ext u
  rw [mem_conformingP1EnergySubmodule_iff, mem_conformingPolyEnergySubmodule_iff]
  have h01 : y 0 = 0 ∧ y (Fin.last (M + 1)) = 1 :=
    ⟨hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last⟩
  constructor
  · rintro ⟨a, hae⟩
    let pad : Fin (M + 2) → ℂ := fun m ↦
      if h : 1 ≤ m.val ∧ m.val ≤ M then (a ⟨m.val - 1, by omega⟩ : ℂ) else 0
    let φ : ℝ → ℝ := fun t ↦ ∑ i : Fin M, a i * FiniteElement.globalHatBasis y i.succ.castSucc t
    have hC : (fun t ↦ (φ t : ℂ)) = FiniteElement.globalHatExpansion y pad := by
      ext t
      rw [FiniteElement.globalHatExpansion_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0 : pad 0 = 0 := by simp [pad]
      have hL : pad (Fin.last M).succ = 0 := by simp [pad]
      simp only [φ, h0, zero_mul, zero_add, hL, add_zero, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : 1 ≤ i.castSucc.succ.val ∧ i.castSucc.succ.val ≤ M := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      have hpad : pad i.castSucc.succ = (a i : ℂ) := by
        dsimp only [pad]
        split_ifs with h
        · congr 2
        · exact absurd hi h
      rw [hpad, Fin.succ_castSucc]
    have hp1 : (fun t ↦ (φ t : ℂ)) ∈ FiniteElement.p1Submodule y :=
      FiniteElement.mem_p1Submodule_iff_exists_expansion.mpr ⟨pad, hC⟩
    obtain ⟨houtC, -, hpolyC⟩ := (FiniteElement.mem_p1Submodule_iff_piecewise_poly hy).mp hp1
    have hcont : Continuous φ := continuous_sum_finset _ _ fun i _ ↦
      continuous_const.mul (FiniteElement.continuous_globalHatBasis hy.strictMono
        (Fin.ext_iff.not.mpr (by simp))
        (Fin.ext_iff.not.mpr (by simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega)))
    have hout : ∀ t ∉ Set.Ioo (0 : ℝ) 1, φ t = 0 := fun t ht ↦ by
      by_cases htIcc : t ∈ Set.Icc (0 : ℝ) 1
      · rcases eq_zero_or_one_of_mem_Icc htIcc ht with rfl | rfl
        · have hy0 : φ (y 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by
            rw [FiniteElement.globalHatBasis_knot hy.strictMono,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.ext_iff.not.mpr (by simp))), mul_zero]
          rwa [h01.1] at hy0
        · have hy1 : φ (y (Fin.last (M + 1))) = 0 := Finset.sum_eq_zero fun i _ ↦ by
            rw [FiniteElement.globalHatBasis_knot hy.strictMono,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.ext_iff.not.mpr
                (by simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega))), mul_zero]
          rwa [h01.2] at hy1
      · simpa using congrArg Complex.re (houtC t htIcc)
    exact ⟨φ, hcont, hout, hae, fun j ↦
      FiniteElement.elemCell_def y j ▸ real_poly_of_complex_poly (hpolyC j)⟩
  · rintro ⟨φ, hc, ho, hae, hp⟩
    have hp1 : (fun t ↦ (φ t : ℂ)) ∈ FiniteElement.p1Submodule y :=
      (FiniteElement.mem_p1Submodule_iff_piecewise_poly hy).mpr
        ⟨fun t ht ↦ by simp [ho t (fun h ↦ ht (Ioo_subset_Icc_self h))],
         (Complex.continuous_ofReal.comp hc).continuousOn,
         fun j ↦ (FiniteElement.elemCell_def y j).symm ▸ complex_poly_of_real_poly (hp j)⟩
    obtain ⟨p, hp_eq⟩ := FiniteElement.mem_p1Submodule_iff_exists_expansion.mp hp1
    have hp0 : p 0 = 0 := by
      have h := congrFun hp_eq (y 0)
      rwa [FiniteElement.globalHatExpansion_knot hy.strictMono p 0, h01.1, ho 0 (by simp),
        eq_comm] at h
    have hpL : p (Fin.last (M + 1)) = 0 := by
      have h := congrFun hp_eq (y (Fin.last (M + 1)))
      rwa [FiniteElement.globalHatExpansion_knot hy.strictMono p (Fin.last (M + 1)), h01.2,
        ho 1 (by simp), eq_comm] at h
    refine ⟨fun i ↦ (p i.succ.castSucc).re, ?_⟩
    filter_upwards [hae] with t ht
    rw [ht]
    have hre := congrArg Complex.re (congrFun hp_eq t)
    dsimp only [Complex.ofReal_re] at hre
    rw [hre, FiniteElement.globalHatExpansion_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
      show (Fin.last M).succ = Fin.last (M + 1) by rfl, hp0, hpL]
    simp only [zero_mul, zero_add, add_zero, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]

/-- Characterization of `conformingP2ZeroEnergySubmodule` as continuous piecewise quadratic
functions vanishing outside `(0, 1)`. -/
theorem conformingP2ZeroEnergySubmodule_eq_conformingPolyEnergySubmodule {δ : ℝ}
    {M : ℕ} {y : Fin (M + 2) → ℝ} {c : Fin (M + 1) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y 0 1) (hc : FiniteElement.IsInteriorNodeFamily y c) :
    conformingP2ZeroEnergySubmodule δ y c = conformingPolyEnergySubmodule δ y 2 := by
  ext u
  rw [mem_conformingP2ZeroEnergySubmodule_iff, mem_conformingPolyEnergySubmodule_iff]
  constructor
  · rintro ⟨a, hae⟩
    let φ : ℝ → ℝ := fun t ↦
      ∑ k : Fin (2 * M + 1), a k * FiniteElement.globalQuadInteriorBasis y c k t
    have hC : (fun t ↦ (φ t : ℂ)) =
        FiniteElement.globalQuadInteriorExpansion y c (fun k ↦ (a k : ℂ)) := by
      ext t; simp [φ, FiniteElement.globalQuadInteriorExpansion_apply]
    have hp2 : (fun t ↦ (φ t : ℂ)) ∈ FiniteElement.p2ZeroSubmodule y c :=
      FiniteElement.mem_p2ZeroSubmodule_iff_exists_expansion.mpr ⟨fun k ↦ (a k : ℂ), hC⟩
    obtain ⟨houtC, -, h0C, h1C, hpolyC⟩ :=
      (FiniteElement.mem_p2ZeroSubmodule_iff_piecewise_poly hy hc).mp hp2
    have hcont : Continuous φ := continuous_sum_finset _ _ fun k _ ↦
      continuous_const.mul (FiniteElement.continuous_globalQuadInteriorBasis hy.strictMono hc k)
    have hout : ∀ t ∉ Set.Ioo (0 : ℝ) 1, φ t = 0 := fun t ht ↦ by
      by_cases htIcc : t ∈ Set.Icc (0 : ℝ) 1
      · rcases eq_zero_or_one_of_mem_Icc htIcc ht with rfl | rfl
        · simpa using congrArg Complex.re h0C
        · simpa using congrArg Complex.re h1C
      · simpa using congrArg Complex.re (houtC t htIcc)
    exact ⟨φ, hcont, hout, hae, fun j ↦
      FiniteElement.elemCell_def y j ▸ real_poly_of_complex_poly (hpolyC j)⟩
  · rintro ⟨φ, hcont, ho, hae, hp⟩
    have hp2 : (fun t ↦ (φ t : ℂ)) ∈ FiniteElement.p2ZeroSubmodule y c :=
      (FiniteElement.mem_p2ZeroSubmodule_iff_piecewise_poly hy hc).mpr
        ⟨fun t ht ↦ by simp [ho t (fun h ↦ ht (Ioo_subset_Icc_self h))],
         (Complex.continuous_ofReal.comp hcont).continuousOn,
         by simp [ho 0 (by simp)], by simp [ho 1 (by simp)],
         fun j ↦ (FiniteElement.elemCell_def y j).symm ▸ complex_poly_of_real_poly (hp j)⟩
    obtain ⟨p, hp_eq⟩ := FiniteElement.mem_p2ZeroSubmodule_iff_exists_expansion.mp hp2
    refine ⟨fun k ↦ (p k).re, ?_⟩
    filter_upwards [hae] with t ht
    rw [ht]
    have hre := congrArg Complex.re (congrFun hp_eq t)
    dsimp only [Complex.ofReal_re] at hre
    rw [hre, FiniteElement.globalQuadInteriorExpansion_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Complex.mul_re]

private lemma continuous_eq_zero_on_Ioo_of_ae_eq_zero {g : ℝ → ℝ} (hg : Continuous g)
    (hae : g =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    g t = 0 := by
  by_contra hne
  have hpos : 0 < volume (Set.Ioo (0 : ℝ) 1 ∩ {x | g x ≠ 0}) :=
    (isOpen_Ioo.inter (isOpen_ne.preimage hg)).measure_pos volume ⟨t, ht, hne⟩
  have hzero : volume (Set.Ioo (0 : ℝ) 1 ∩ {x | g x ≠ 0}) = 0 := by
    rw [Set.inter_comm,
      ← Measure.restrict_apply' (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
    exact ae_iff.mp hae
  exact hpos.ne' hzero

private lemma finrank_aeSpanEnergySubmodule {δ : ℝ} [Fact (0 < δ)] {n : ℕ}
    {b : Fin n → ℝ → ℝ} {nodes : Fin n → ℝ} (hb_cont : ∀ k, Continuous (b k))
    (hb_out : ∀ k, ∀ x ∉ Set.Icc (0 : ℝ) 1, b k x = 0)
    (hnodes : ∀ k, nodes k ∈ Set.Ioo (0 : ℝ) 1)
    (hkron : ∀ k l, b k (nodes l) = if k = l then 1 else 0) :
    Module.finrank ℝ (aeSpanEnergySubmodule δ b) = n := by
  let S := aeSpanEnergySubmodule δ b
  have hb_lp : ∀ k, MemLp (b k) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun k ↦
    memLp_Ioo01_of_continuousOn (hb_cont k).continuousOn
  let e : Fin n → EnergySpace1D δ := fun k ↦ indicatorToEnergySpace δ (hb_lp k)
  have he_S : ∀ k, e k ∈ S := fun k ↦ ⟨fun j ↦ if j = k then 1 else 0, by
    filter_upwards [indicatorToEnergySpace_ae_ext δ (hb_lp k) (hb_out k)] with t ht
    dsimp only [e]; rw [ht]; simp⟩
  let eS : Fin n → S := fun k ↦ ⟨e k, he_S k⟩
  have hcoe_sum : ∀ a : Fin n → ℝ,
      ((∑ k : Fin n, a k • eS k : S) : EnergySpace1D δ) = ∑ k : Fin n, a k • e k := fun a ↦ by
    change S.subtype (∑ k : Fin n, a k • eS k) = _; simp only [map_sum, map_smul]; rfl
  have hμ_le : volume.restrict (Set.Ioo (0 : ℝ) 1) ≤
      volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ) :=
    Measure.restrict_mono (NonlocalPDE.subset_extendedDomain _ _) le_rfl
  have hli : LinearIndependent ℝ eS := Fintype.linearIndependent_iff.mpr fun a ha l ↦ by
    have hval : (∑ k : Fin n, a k • e k : EnergySpace1D δ) = 0 := by
      have hsub := congrArg Subtype.val ha; rwa [hcoe_sum a, Submodule.coe_zero] at hsub
    have hae_sum : (∑ k : Fin n, a k • (e k).toLp :
        Lp ℝ 2 (volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ))) =ᵐ[
          volume.restrict (Set.Ioo (0 : ℝ) 1)] fun t ↦ ∑ k : Fin n, a k * b k t :=
      lp_finset_sum_ae_eq hμ_le Finset.univ _ _ fun k _ ↦ by
        filter_upwards [ae_mono hμ_le (Lp.coeFn_smul (a k) (e k).toLp),
          indicatorToEnergySpace_ae_Ioo δ (hb_lp k)] with t h1 h2
        simp only [Pi.smul_apply, smul_eq_mul] at h1; rw [h1, h2]
    have h0 : (∑ k : Fin n, a k • (e k).toLp :
        Lp ℝ 2 (volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ))) = 0 := by
      rw [← NonlocalEnergySpace.toLp_zero, ← hval]
      simp only [NonlocalEnergySpace.toLp_sum, NonlocalEnergySpace.toLp_smul]
    have hlp0 := ae_mono hμ_le
      (Lp.coeFn_zero ℝ 2 (volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ)))
    rw [← h0] at hlp0
    have hpt := continuous_eq_zero_on_Ioo_of_ae_eq_zero
      (continuous_sum_finset _ _ fun k _ ↦ continuous_const.mul (hb_cont k))
      (hae_sum.symm.trans hlp0) (hnodes l)
    rw [Finset.sum_eq_single l (fun k _ hkl ↦ by simp [hkron k l, hkl])
      (fun hl ↦ absurd (Finset.mem_univ l) hl)] at hpt
    simpa [hkron l l] using hpt
  have hsp : Submodule.span ℝ (Set.range eS) = ⊤ := eq_top_iff.mpr fun ⟨u, a, hae⟩ _ ↦ by
    have hu_eq : (⟨u, a, hae⟩ : S) = ∑ k : Fin n, a k • eS k := Subtype.ext <| by
      rw [hcoe_sum a]
      refine NonlocalEnergySpace.toLp_injective (Lp.ext ?_)
      have hae_ext : (∑ k : Fin n, a k • (e k).toLp :
          Lp ℝ 2 (volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ))) =ᵐ[
            volume.restrict (NonlocalPDE.extendedDomain (Set.Ioo (0 : ℝ) 1) δ)]
          fun t ↦ ∑ k : Fin n, a k * b k t :=
        lp_finset_sum_ae_eq le_rfl Finset.univ _ _ fun k _ ↦ by
          filter_upwards [Lp.coeFn_smul (a k) (e k).toLp,
            indicatorToEnergySpace_ae_ext δ (hb_lp k) (hb_out k)] with t h1 h2
          simp only [Pi.smul_apply, smul_eq_mul] at h1; rw [h1, h2]
      simp only [NonlocalEnergySpace.toLp_sum, NonlocalEnergySpace.toLp_smul]
      exact hae.trans hae_ext.symm
    rw [hu_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge), Fintype.card_fin]

/-- Dimension of the conforming $P^1_0$ energy space `conformingP1EnergySubmodule δ y` equals
`M` (number of interior nodes). -/
theorem finrank_conformingP1EnergySubmodule {δ : ℝ} [Fact (0 < δ)] {M : ℕ}
    {y : Fin (M + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y 0 1) :
    Module.finrank ℝ (conformingP1EnergySubmodule δ y) = M :=
  finrank_aeSpanEnergySubmodule
    (nodes := fun i : Fin M ↦ y i.succ.castSucc)
    (fun i ↦ FiniteElement.continuous_globalHatBasis hy.strictMono
      (Fin.ext_iff.not.mpr (by simp))
      (Fin.ext_iff.not.mpr (by simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega)))
    (fun i _ hx ↦ FiniteElement.globalHatBasis_eq_zero_of_notMem y i.succ.castSucc
      (by rwa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last]))
    (fun i ↦ ⟨hy.isIntervalSubdivision.apply_zero ▸ hy.strictMono (Fin.lt_def.mpr (by simp)),
      hy.isIntervalSubdivision.apply_last ▸ hy.strictMono (Fin.lt_def.mpr
        (by simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega))⟩)
    (fun i l ↦ by
      rw [FiniteElement.globalHatBasis_knot hy.strictMono]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Fin.ext (by simpa using congrArg Fin.val h1)) h2
      · exact absurd (congrArg (fun k : Fin M ↦ k.succ.castSucc) h2) h1
      · rfl)

/-- Dimension of the conforming $P^2_0$ energy space `conformingP2ZeroEnergySubmodule δ y c`
equals `2 * M + 1`. -/
theorem finrank_conformingP2ZeroEnergySubmodule {δ : ℝ} [Fact (0 < δ)] {M : ℕ}
    {y : Fin (M + 2) → ℝ} {c : Fin (M + 1) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y 0 1) (hc : FiniteElement.IsInteriorNodeFamily y c) :
    Module.finrank ℝ (conformingP2ZeroEnergySubmodule δ y c) = 2 * M + 1 :=
  finrank_aeSpanEnergySubmodule
    (nodes := FiniteElement.quadInteriorNode y c)
    (fun k ↦ FiniteElement.continuous_globalQuadInteriorBasis hy.strictMono hc k)
    (fun k _ hx ↦ FiniteElement.globalQuadInteriorBasis_eq_zero_of_notMem hy.strictMono.monotone k
      (by rwa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last]))
    (fun k ↦ by
      simpa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last] using
        FiniteElement.quadInteriorNode_mem_Ioo hc k)
    (fun k l ↦ FiniteElement.globalQuadInteriorBasis_quadInteriorNode hy.strictMono hc k l)

/-- On the initial five-element uniform interior mesh `initialUnitNodes`, the conforming $P^1_0$
energy space has dimension `4`. -/
theorem finrank_conformingP1EnergySubmodule_initial (δ : ℝ) [Fact (0 < δ)] :
    Module.finrank ℝ (conformingP1EnergySubmodule δ initialUnitNodes) = 4 :=
  finrank_conformingP1EnergySubmodule isStrictIntervalSubdivision_initialUnitNodes

/-- On the initial five-element uniform interior mesh `initialUnitNodes` with element midpoints,
the conforming $P^2_0$ energy space has dimension `9`. -/
theorem finrank_conformingP2ZeroEnergySubmodule_initial (δ : ℝ) [Fact (0 < δ)] :
    Module.finrank ℝ (conformingP2ZeroEnergySubmodule δ initialUnitNodes
      (fun j : Fin 5 ↦ (initialUnitNodes j.castSucc + initialUnitNodes j.succ) / 2)) = 9 :=
  finrank_conformingP2ZeroEnergySubmodule isStrictIntervalSubdivision_initialUnitNodes
    (FiniteElement.isInteriorNodeFamily_iff.mpr fun j ↦ by
      have hlt := isStrictIntervalSubdivision_initialUnitNodes.apply_castSucc_lt_succ j
      exact ⟨by linarith, by linarith⟩)

end FemSubspaces

/-! ### 2. One-Dimensional Central Convection–Diffusion Form and Discrete Mixed Solvability -/

section DiscreteMixed1D

/-- Compatibility relation `constConvKernel1D r = (r / 1) * constDiffKernel1D r` on `[0, ∞)` with
full-ball influence ratio `η = 1`. -/
theorem constKernelRel1D {r : ℝ} (hr : 0 ≤ r) :
    constConvKernel1D r = (r / 1) * constDiffKernel1D r := by
  have h := constConvKernel1D_eq_mul_constDiffKernel1D r
  rw [abs_of_nonneg hr] at h; rw [h, div_one]

/-- The full Euclidean ball `x ↦ Metric.ball x δ` is an admissible nonlocal influence region on
`ℝ` for every horizon `δ`. -/
theorem isInfluenceRegion_ball1D (δ : ℝ) :
    IsInfluenceRegion δ (fun x : ℝ ↦ Metric.ball x δ) := by
  rw [isInfluenceRegion_iff]
  refine ⟨fun _ ↦ Subset.rfl, fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    fun x ↦ ?_, (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
      |>.nullMeasurableSet⟩
  have heq : {y : ℝ | x ∈ Metric.ball y δ} = Metric.ball x δ := by
    ext y; simp [Metric.mem_ball, dist_comm]
  rw [heq]; exact Metric.isOpen_ball.measurableSet.nullMeasurableSet

/-- Essential boundedness of the unit constant velocity field `x ↦ (1 : ℝ)` on `ℝ`. -/
theorem memLp_constVel1D : MemLp (fun _ : ℝ ↦ (1 : ℝ)) ⊤ volume := memLp_top_const (1 : ℝ)

/-- Unification of the general nonlocal diffusion operator `nlDiffusion` for `constDiffKernel1D`
with the explicit one-dimensional operator `nonlocalDiffOp1D`. -/
theorem nlDiffusion_constDiffKernel1D_eq (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nlDiffusion constDiffKernel1D δ u x = nonlocalDiffOp1D δ u x := by
  rw [nlDiffusion_def, nonlocalDiffOp1D_apply]

/-- Unification of the general nonlocal gradient operator `nlGradient` for `constConvKernel1D` and
full-ball influence region `Metric.ball z δ` with `nonlocalConvOp1D`. -/
theorem nlGradient_constConvKernel1D_eq (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nlGradient constConvKernel1D δ (fun z ↦ Metric.ball z δ) u x = nonlocalConvOp1D δ u x := by
  rw [nlGradient_def, nonlocalConvOp1D_apply]; simp [unitVec_def]

/-- Unification of `nlConvectField` for unit velocity `b ≡ 1`, `constConvKernel1D`, and full-ball
influence region `Metric.ball z δ` with `nonlocalConvOp1D`. -/
theorem nlConvectField_constConvKernel1D_eq (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nlConvectField constConvKernel1D δ (fun z ↦ Metric.ball z δ) (fun _ ↦ (1 : ℝ)) u x =
      nonlocalConvOp1D δ u x := by
  rw [nlConvectField_apply, nlGradient_constConvKernel1D_eq]; simp

/-- One-dimensional central nonlocal convection–diffusion bilinear form
$b(u, v) = \varepsilon (u, v)_{S_\delta(0, 1)} + (\mathcal{G}_\delta u, v)_{L^2(0, 1)}$ on
`EnergySpace1D δ`. -/
def confusionBilin1D (δ ε : ℝ) [Fact (0 < δ)] :
    EnergySpace1D δ →L[ℝ] EnergySpace1D δ →L[ℝ] ℝ :=
  ε • realInnerForm (EnergySpace1D δ) +
    (realInnerForm (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))).bilinearComp
      (nlConvectCLM ℝ (Set.Ioo (0 : ℝ) 1) δ 1 constConvKernel1D constDiffKernel1D
        (fun x ↦ Metric.ball x δ) (fun _ ↦ (1 : ℝ)) one_pos (fun _ hr ↦ constKernelRel1D hr)
        (isInfluenceRegion_ball1D δ) memLp_constVel1D)
      (NonlocalEnergySpace.toL2OmegaCLM ℝ (Set.Ioo (0 : ℝ) 1) δ constDiffKernel1D)

/-- Unapplied definitional formula for `confusionBilin1D`. -/
theorem confusionBilin1D_def (δ ε : ℝ) [Fact (0 < δ)] :
    confusionBilin1D δ ε =
      ε • realInnerForm (EnergySpace1D δ) +
        (realInnerForm (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))).bilinearComp
          (nlConvectCLM ℝ (Set.Ioo (0 : ℝ) 1) δ 1 constConvKernel1D constDiffKernel1D
            (fun x ↦ Metric.ball x δ) (fun _ ↦ (1 : ℝ)) one_pos (fun _ hr ↦ constKernelRel1D hr)
            (isInfluenceRegion_ball1D δ) memLp_constVel1D)
          (NonlocalEnergySpace.toL2OmegaCLM ℝ (Set.Ioo (0 : ℝ) 1) δ constDiffKernel1D) := by rfl

/-- Evaluation formula for `confusionBilin1D`. -/
@[simp, grind =]
theorem confusionBilin1D_apply (δ ε : ℝ) [Fact (0 < δ)] (u v : EnergySpace1D δ) :
    confusionBilin1D δ ε u v =
      ε * ⟪u, v⟫_ℝ +
        ⟪nlConvectCLM ℝ (Set.Ioo (0 : ℝ) 1) δ 1 constConvKernel1D constDiffKernel1D
            (fun x ↦ Metric.ball x δ) (fun _ ↦ (1 : ℝ)) one_pos (fun _ hr ↦ constKernelRel1D hr)
            (isInfluenceRegion_ball1D δ) memLp_constVel1D u,
          NonlocalEnergySpace.toL2OmegaCLM ℝ (Set.Ioo (0 : ℝ) 1) δ constDiffKernel1D v⟫_ℝ := by
  simp [confusionBilin1D_def]

/-- Integral formula for `confusionBilin1D` in terms of `nonlocalEnergyForm` and
`nonlocalConvOp1D`. -/
theorem confusionBilin1D_apply_eq_integral (δ ε : ℝ) [Fact (0 < δ)] (u v : EnergySpace1D δ) :
    confusionBilin1D δ ε u v = ε * nonlocalEnergyForm u v +
      ∫ x in Set.Ioo (0 : ℝ) 1, nonlocalConvOp1D δ u.toLp x * v.toLp x := by
  rw [confusionBilin1D_apply, NonlocalEnergySpace.inner_eq_nonlocalEnergyForm, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [nlConvectCLM_ae ℝ (Set.Ioo (0 : ℝ) 1) δ 1 constConvKernel1D constDiffKernel1D
      (fun x ↦ Metric.ball x δ) (fun _ ↦ (1 : ℝ)) one_pos (fun _ hr ↦ constKernelRel1D hr)
      (isInfluenceRegion_ball1D δ) memLp_constVel1D u,
    NonlocalEnergySpace.toL2OmegaCLM_ae
      (E := ℝ) (Ω := Set.Ioo (0 : ℝ) 1) (δ := δ) (γ := constDiffKernel1D) v] with x hx1 hx2
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hx1, hx2, nlConvectField_constConvKernel1D_eq, mul_comm]

/-- One-dimensional central nonlocal convection–diffusion bilinear form paired against the
approximate optimal test space `ApproxOptTestSpace δ ε`. -/
def confusionBilin1DApprox (δ ε : ℝ) [Fact (0 < δ)] [Fact (0 < ε)] :
    EnergySpace1D δ →L[ℝ] ApproxOptTestSpace δ ε →L[ℝ] ℝ :=
  (confusionBilin1D δ ε).bilinearComp (ContinuousLinearMap.id ℝ (EnergySpace1D δ))
    (ApproxOptTestSpace.equivEnergy δ ε).toContinuousLinearMap

/-- Unapplied definitional formula for `confusionBilin1DApprox`. -/
theorem confusionBilin1DApprox_def (δ ε : ℝ) [Fact (0 < δ)] [Fact (0 < ε)] :
    confusionBilin1DApprox δ ε =
      (confusionBilin1D δ ε).bilinearComp (ContinuousLinearMap.id ℝ (EnergySpace1D δ))
        (ApproxOptTestSpace.equivEnergy δ ε).toContinuousLinearMap := by rfl

/-- Evaluation formula for `confusionBilin1DApprox`. -/
@[simp, grind =]
theorem confusionBilin1DApprox_apply (δ ε : ℝ) [Fact (0 < δ)] [Fact (0 < ε)]
    (u : EnergySpace1D δ) (v : ApproxOptTestSpace δ ε) :
    confusionBilin1DApprox δ ε u v = confusionBilin1D δ ε u v.val := by
  simp [confusionBilin1DApprox_def]

/-- Skew-symmetry of the one-dimensional central nonlocal convection pairing on $S_\delta(0, 1)$,
yielding `(nonlocalConvOp1D δ u, u)_{L^2(0, 1)} = 0` and the exact diagonal energy identity
`confusionBilin1D δ ε u u = ε * ‖u‖ ^ 2`. -/
theorem confusionBilin1D_self_eq (δ ε : ℝ) [Fact (0 < δ)] (u : EnergySpace1D δ) :
    confusionBilin1D δ ε u u = ε * ‖u‖ ^ 2 := by
  have hδ : 0 < δ := Fact.out
  let Ω : Set ℝ := Set.Ioo (0 : ℝ) 1
  let H : ℝ → Set ℝ := fun x ↦ Metric.ball x δ
  let b : ℝ → ℝ := fun _ ↦ 1
  let μ_ext : Measure ℝ := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (ℝ × ℝ) := μ_ext.prod μ_ext
  let u₀ : ℝ → ℝ := Ω.indicator u.toLp
  have hconv_zero : ∫ x in Ω, nonlocalConvOp1D δ u.toLp x * u.toLp x = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
        rw [← nlConvectField_constConvKernel1D_eq],
      nlConvectInner_eq_prod measurableSet_Ioo instFactIsBoundedIoo01.out hδ one_pos
        isNonlocalDiffKernel_constDiffKernel1D (fun _ hr ↦ constKernelRel1D hr)
        (isInfluenceRegion_ball1D δ) memLp_constVel1D u u]
    obtain ⟨hW1_m, _, hW_bdd⟩ := convWeights_meas_and_bdd (Ω := Ω) hδ one_pos
      isNonlocalDiffKernel_constDiffKernel1D (fun _ hr ↦ constKernelRel1D hr)
      (isInfluenceRegion_ball1D δ) memLp_constVel1D
    have hA₁_int := integrable_convWeight_mul measurableSet_Ioo instFactIsBoundedIoo01.out hδ
      one_pos isNonlocalDiffKernel_constDiffKernel1D hW1_m (hW_bdd.mono fun _ h ↦ h.1) u u
      Prod.snd Prod.fst (Or.inr rfl) (Or.inl rfl)
    have hA₂_int := integrable_convWeight_mul measurableSet_Ioo instFactIsBoundedIoo01.out hδ
      one_pos isNonlocalDiffKernel_constDiffKernel1D hW1_m (hW_bdd.mono fun _ h ↦ h.1) u u
      Prod.fst Prod.fst (Or.inl rfl) (Or.inl rfl)
    rw [integral_sub hA₁_int hA₂_int]
    have hWL_eq_WR : ∀ z : ℝ × ℝ,
        convWeightR constConvKernel1D δ H b z = convWeightL constConvKernel1D δ H b z := fun z ↦ by
      simp only [convWeightL_def, convWeightR_def, H, b]
      have hmem : z.1 ∈ Metric.ball z.2 δ ↔ z.2 ∈ Metric.ball z.1 δ := by
        simp [Metric.mem_ball, dist_comm]
      by_cases hz : z.2 ∈ Metric.ball z.1 δ
      · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
    have hterm1 : (∫ z : ℝ × ℝ,
        convWeightL constConvKernel1D δ H b z * u₀ z.2 * u₀ z.1 ∂ν) = 0 := by
      let f₁ : ℝ × ℝ → ℝ := fun z ↦ convWeightL constConvKernel1D δ H b z * u₀ z.2 * u₀ z.1
      have hswap1 : ∫ z : ℝ × ℝ, f₁ z.swap ∂ν = ∫ z : ℝ × ℝ, f₁ z ∂ν := integral_prod_swap f₁
      have hswap2 : ∫ z : ℝ × ℝ, f₁ z.swap ∂ν = -(∫ z : ℝ × ℝ, f₁ z ∂ν) := by
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only [f₁]
        rw [Prod.fst_swap, Prod.snd_swap, (convWeight_swap constConvKernel1D δ H b z).1,
          hWL_eq_WR z]; ring
      change ∫ z : ℝ × ℝ, f₁ z ∂ν = 0; linarith
    have hterm2 : (∫ z : ℝ × ℝ,
        convWeightL constConvKernel1D δ H b z * u₀ z.1 * u₀ z.1 ∂ν) = 0 := by
      rw [integral_prod _ hA₂_int]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change (∫ y, convWeightL constConvKernel1D δ H b (x, y) * u₀ x * u₀ x ∂μ_ext) = 0
      by_cases hx : x ∈ Ω
      · have hpull : (fun y ↦ convWeightL constConvKernel1D δ H b (x, y) * u₀ x * u₀ x) =
            fun y ↦ (u₀ x * u₀ x) * (Metric.ball x δ).indicator (fun y ↦
              ⟪(1 : ℝ), unitVec (y - x)⟫_ℝ *
                nonlocalConvKernelScaled ℝ constConvKernel1D δ ‖y - x‖) y := by
          ext y
          by_cases hy : y ∈ Metric.ball x δ
          · simp only [convWeightL_def, H, b, Set.indicator_of_mem hy]; ring
          · simp [convWeightL_def, H, Set.indicator_of_notMem hy]
        rw [hpull, integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet,
          Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
          Set.inter_eq_left.mpr (ball_subset_extendedDomain hx)]
        let g : ℝ → ℝ := fun s ↦
          ⟪(1 : ℝ), unitVec s⟫_ℝ * nonlocalConvKernelScaled ℝ constConvKernel1D δ ‖s‖
        have hball : (∫ y in Metric.ball x δ, ⟪(1 : ℝ), unitVec (y - x)⟫_ℝ *
              nonlocalConvKernelScaled ℝ constConvKernel1D δ ‖y - x‖) =
            ∫ s in (-δ)..δ, g s := by
          rw [Real.ball_eq_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith : x - δ ≤ x + δ)]
          have hcomp := intervalIntegral.integral_comp_add_right
            (fun y ↦ g (y - x)) x (a := -δ) (b := δ)
          rw [show -δ + x = x - δ by ring, show δ + x = x + δ by ring] at hcomp
          rw [← hcomp]; exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [g]; simp
        have hodd : ∫ s in (-δ)..δ, g s = 0 := by
          have hneg := intervalIntegral.integral_comp_neg g (a := -δ) (b := δ)
          rw [neg_neg, show (fun s ↦ g (-s)) = fun s ↦ -g s from funext fun s ↦ by
              dsimp [g]; rw [unitVec_neg, abs_neg]; ring,
            intervalIntegral.integral_neg] at hneg
          linarith
        rw [hball, hodd, mul_zero]
      · rw [show (fun y ↦ convWeightL constConvKernel1D δ H b (x, y) * u₀ x * u₀ x) = 0 from
          funext fun _ ↦ by simp [u₀, Set.indicator_of_notMem hx], Pi.zero_def, integral_zero]
    rw [hterm1, hterm2, sub_zero]
  rw [confusionBilin1D_apply_eq_integral, hconv_zero, add_zero,
    NonlocalEnergySpace.norm_sq_eq_nonlocalEnergyForm]

/-- Unconditional discrete inf–sup stability with constant `ε` on any nested pair `U_h ≤ V_h` of
subspaces of `EnergySpace1D δ` equipped with the energy test norm `‖·‖_{\mathrm{eng}, V}`. -/
theorem satisfiesInfSupWith_confusionBilin1D_energyNorm (δ : ℝ) [Fact (0 < δ)] {ε : ℝ}
    (hε : 0 < ε) {U_h V_h : Submodule ℝ (EnergySpace1D δ)} (hUV : U_h ≤ V_h) :
    ((confusionBilin1D δ ε).bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith ε := by
  let B_h := (confusionBilin1D δ ε).bilinearComp U_h.subtypeL V_h.subtypeL
  rw [satisfiesInfSupWith_iff]
  refine ⟨hε, fun u_h ↦ ?_⟩
  by_cases hu : u_h = 0
  · rw [hu, norm_zero, mul_zero]; exact (B_h 0).opNorm_nonneg
  · let v_h : V_h := ⟨u_h.1, hUV u_h.2⟩
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hu)
    calc (ε * ‖u_h‖) * ‖u_h‖ = ε * ‖u_h.1‖ ^ 2 := by change (ε * ‖u_h.1‖) * ‖u_h.1‖ = _; ring
      _ = B_h u_h v_h := (confusionBilin1D_self_eq δ ε u_h.1).symm
      _ ≤ ‖B_h u_h v_h‖ := Real.norm_eq_abs _ ▸ le_abs_self _
      _ ≤ ‖B_h u_h‖ * ‖v_h‖ := (B_h u_h).le_opNorm v_h
      _ = ‖B_h u_h‖ * ‖u_h‖ := rfl

/-- Unconditional discrete inf–sup stability on any nested pair `U_h ≤ V_h` of subspaces of
`EnergySpace1D δ` when `V_h` is equipped with the approximate optimal test norm
`‖·‖_{\mathrm{app}, V}` via `ApproxOptTestSpace δ ε`. -/
theorem satisfiesInfSupWith_confusionBilin1DApprox (δ ε : ℝ) [Fact (0 < δ)] [Fact (0 < ε)]
    {U_h V_h : Submodule ℝ (EnergySpace1D δ)} (hUV : U_h ≤ V_h) :
    ((confusionBilin1DApprox δ ε).bilinearComp U_h.subtypeL
      (V_h.map (ApproxOptTestSpace.equivEnergy δ ε).symm.toLinearMap).subtypeL
      ).SatisfiesInfSupWith (ε / Real.sqrt (ε ^ 2 +
        (NonlocalEnergySpace.nonlocalPoincareConst ℝ (Set.Ioo (0 : ℝ) 1) δ
          constDiffKernel1D)⁻¹)) := by
  have hε : 0 < ε := Fact.out
  let W_h := V_h.map (ApproxOptTestSpace.equivEnergy δ ε).symm.toLinearMap
  set C_P := NonlocalEnergySpace.nonlocalPoincareConst ℝ (Set.Ioo (0 : ℝ) 1) δ constDiffKernel1D
  have hCP_pos : 0 < C_P := NonlocalEnergySpace.nonlocalPoincareConst_pos ℝ (Set.Ioo (0 : ℝ) 1) δ
    constDiffKernel1D
  set S := Real.sqrt (ε ^ 2 + C_P⁻¹)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  let B_h := (confusionBilin1DApprox δ ε).bilinearComp U_h.subtypeL W_h.subtypeL
  rw [satisfiesInfSupWith_iff]
  refine ⟨div_pos hε hS_pos, fun u_h ↦ ?_⟩
  let f_h : W_h →L[ℝ] ℝ := B_h u_h
  by_cases hu : u_h = 0
  · rw [hu, norm_zero, mul_zero]; exact (B_h 0).opNorm_nonneg
  · let v_h : W_h := ⟨(ApproxOptTestSpace.equivEnergy δ ε).symm u_h.1,
      Submodule.mem_map_of_mem (hUV u_h.2)⟩
    have hv_le : ‖v_h‖ ≤ S * ‖u_h‖ := by
      change ‖(ApproxOptTestSpace.equivEnergy δ ε).symm u_h.1‖ ≤ S * ‖u_h.1‖
      rw [ApproxOptTestSpace.equivEnergy_symm_apply]
      exact ApproxOptTestSpace.norm_le_sqrt_mul_norm_val δ ε (ApproxOptTestSpace.of u_h.1)
    have hf_apply : f_h v_h = confusionBilin1D δ ε u_h.1 u_h.1 := by simp [B_h, f_h, v_h]
    have hsq : (ε * ‖u_h‖) * ‖u_h‖ ≤ (‖f_h‖ * S) * ‖u_h‖ := by
      calc (ε * ‖u_h‖) * ‖u_h‖ = ε * ‖u_h.1‖ ^ 2 := by change (ε * ‖u_h.1‖) * ‖u_h.1‖ = _; ring
        _ = f_h v_h := (confusionBilin1D_self_eq δ ε u_h.1).symm.trans hf_apply.symm
        _ ≤ ‖f_h v_h‖ := Real.norm_eq_abs _ ▸ le_abs_self _
        _ ≤ ‖f_h‖ * ‖v_h‖ := f_h.le_opNorm v_h
        _ ≤ ‖f_h‖ * (S * ‖u_h‖) := mul_le_mul_of_nonneg_left hv_le f_h.opNorm_nonneg
        _ = (‖f_h‖ * S) * ‖u_h‖ := by ring
    exact (div_mul_eq_mul_div ε S ‖u_h‖).trans_le
      ((div_le_iff₀ hS_pos).mpr (le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hu)))

/-- Unconditional unique solvability of the one-dimensional discrete mixed Petrov–Galerkin problem
under the energy test norm `‖·‖_{\mathrm{eng}, V}` for conforming piecewise-polynomial trial space
`conformingPolyEnergySubmodule δ y p` and enriched test space
`conformingPolyEnergySubmodule δ y (p + dp)`. -/
theorem existsUnique_discreteMixed1D_energyNorm (δ : ℝ) [Fact (0 < δ)] {ε : ℝ} (hε : 0 < ε)
    {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y 0 1) (p dp : ℕ)
    (ℓ : StrongDual ℝ (EnergySpace1D δ)) :
    ∃! sol : conformingPolyEnergySubmodule δ y (p + dp) × conformingPolyEnergySubmodule δ y p,
      IsDiscreteMixedSol (confusionBilin1D δ ε) (conformingPolyEnergySubmodule δ y p)
        (conformingPolyEnergySubmodule δ y (p + dp)) ℓ sol.1 sol.2 := by
  have _ := completeSpace_conformingPolyEnergySubmodule (δ := δ) hy p
  have _ := completeSpace_conformingPolyEnergySubmodule (δ := δ) hy (p + dp)
  exact existsUnique_discreteMixedSol (confusionBilin1D δ ε)
    (conformingPolyEnergySubmodule δ y p) (conformingPolyEnergySubmodule δ y (p + dp))
    (satisfiesInfSupWith_confusionBilin1D_energyNorm δ hε
      (conformingPolyEnergySubmodule_mono y (Nat.le_add_right p dp))) ℓ

/-- Unconditional unique solvability of the one-dimensional discrete mixed Petrov–Galerkin problem
under the approximate optimal test norm `‖·‖_{\mathrm{app}, V}` (`ApproxOptTestSpace δ ε`) for
conforming piecewise-polynomial trial space `conformingPolyEnergySubmodule δ y p` and enriched test
space `(conformingPolyEnergySubmodule δ y (p + dp)).map (equivEnergy δ ε).symm`. -/
theorem existsUnique_discreteMixed1D_approxOptNorm (δ ε : ℝ) [Fact (0 < δ)] [Fact (0 < ε)]
    {M : ℕ} {y : Fin (M + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y 0 1) (p dp : ℕ)
    (ℓ : StrongDual ℝ (ApproxOptTestSpace δ ε)) :
    let U_h := conformingPolyEnergySubmodule δ y p
    let V_app := (conformingPolyEnergySubmodule δ y (p + dp)).map
      (ApproxOptTestSpace.equivEnergy δ ε).symm.toLinearMap
    ∃! sol : V_app × U_h,
      IsDiscreteMixedSol (confusionBilin1DApprox δ ε) U_h V_app ℓ sol.1 sol.2 := by
  intro U_h V_app
  have _ : CompleteSpace U_h := completeSpace_conformingPolyEnergySubmodule hy p
  have _ := finiteDimensional_conformingPolyEnergySubmodule (δ := δ) hy (p + dp)
  have _ : FiniteDimensional ℝ V_app := Module.Finite.map
    (conformingPolyEnergySubmodule δ y (p + dp))
    (ApproxOptTestSpace.equivEnergy δ ε).symm.toLinearMap
  have _ : CompleteSpace V_app := FiniteDimensional.completeSpace ℝ V_app
  exact existsUnique_discreteMixedSol (confusionBilin1DApprox δ ε) U_h V_app
    (satisfiesInfSupWith_confusionBilin1DApprox δ ε
      (conformingPolyEnergySubmodule_mono y (Nat.le_add_right p dp))) ℓ

/-- Specialization of discrete mixed Petrov–Galerkin solvability under `‖·‖_{\mathrm{eng}, V}` to
the initial uniform mesh `initialUnitNodes` with linear trials (`p = 1`) and cubic enriched tests
(`dp = 2`). -/
theorem existsUnique_discreteMixed1D_initial_energyNorm (δ : ℝ) [Fact (0 < δ)] {ε : ℝ}
    (hε : 0 < ε) (ℓ : StrongDual ℝ (EnergySpace1D δ)) :
    ∃! sol : conformingPolyEnergySubmodule δ initialUnitNodes (1 + 2) ×
        conformingPolyEnergySubmodule δ initialUnitNodes 1,
      IsDiscreteMixedSol (confusionBilin1D δ ε) (conformingPolyEnergySubmodule δ initialUnitNodes 1)
        (conformingPolyEnergySubmodule δ initialUnitNodes (1 + 2)) ℓ sol.1 sol.2 :=
  existsUnique_discreteMixed1D_energyNorm δ hε isStrictIntervalSubdivision_initialUnitNodes 1 2 ℓ

/-- Specialization of discrete mixed Petrov–Galerkin solvability under `‖·‖_{\mathrm{app}, V}` to
the initial uniform mesh `initialUnitNodes` with linear trials (`p = 1`) and cubic enriched tests
(`dp = 2`). -/
theorem existsUnique_discreteMixed1D_initial_approxOptNorm (δ ε : ℝ) [Fact (0 < δ)] [Fact (0 < ε)]
    (ℓ : StrongDual ℝ (ApproxOptTestSpace δ ε)) :
    let U_h := conformingPolyEnergySubmodule δ initialUnitNodes 1
    let V_app := (conformingPolyEnergySubmodule δ initialUnitNodes (1 + 2)).map
      (ApproxOptTestSpace.equivEnergy δ ε).symm.toLinearMap
    ∃! sol : V_app × U_h,
      IsDiscreteMixedSol (confusionBilin1DApprox δ ε) U_h V_app ℓ sol.1 sol.2 :=
  existsUnique_discreteMixed1D_approxOptNorm δ ε isStrictIntervalSubdivision_initialUnitNodes 1 2 ℓ

/-- Concrete enriched Lagrange witness on `initialUnitNodes`: the interior hat trial space
`conformingP1EnergySubmodule δ initialUnitNodes` (dimension `4`) is strictly contained in the
midpoint-enriched interior quadratic test space (dimension `9`), and the discrete mixed
Petrov–Galerkin system is uniquely solvable under both `‖·‖_{\mathrm{eng}, V}` and
`‖·‖_{\mathrm{app}, V}`. -/
theorem existsUnique_discreteMixed1D_initial_p1_p2Zero (δ ε : ℝ) [Fact (0 < δ)] [Fact (0 < ε)]
    (ℓ_eng : StrongDual ℝ (EnergySpace1D δ)) (ℓ_app : StrongDual ℝ (ApproxOptTestSpace δ ε)) :
    let mid : Fin 5 → ℝ := fun j ↦ (initialUnitNodes j.castSucc + initialUnitNodes j.succ) / 2
    let U_h := conformingP1EnergySubmodule δ initialUnitNodes
    let V_h := conformingP2ZeroEnergySubmodule δ initialUnitNodes mid
    let V_app := V_h.map (ApproxOptTestSpace.equivEnergy δ ε).symm.toLinearMap
    U_h ≤ V_h ∧ Module.finrank ℝ U_h < Module.finrank ℝ V_h ∧
      (∃! sol : V_h × U_h, IsDiscreteMixedSol (confusionBilin1D δ ε) U_h V_h ℓ_eng sol.1 sol.2) ∧
      (∃! sol : V_app × U_h,
        IsDiscreteMixedSol (confusionBilin1DApprox δ ε) U_h V_app ℓ_app sol.1 sol.2) := by
  intro mid U_h V_h V_app
  have hy := isStrictIntervalSubdivision_initialUnitNodes
  have hmid : FiniteElement.IsInteriorNodeFamily initialUnitNodes mid :=
    FiniteElement.isInteriorNodeFamily_iff.mpr fun j ↦ by
      have hlt := hy.apply_castSucc_lt_succ j; dsimp only [mid]; exact ⟨by linarith, by linarith⟩
  have hU_eq : U_h = conformingPolyEnergySubmodule δ initialUnitNodes 1 :=
    conformingP1EnergySubmodule_eq_conformingPolyEnergySubmodule hy
  have hV_eq : V_h = conformingPolyEnergySubmodule δ initialUnitNodes (1 + 1) :=
    conformingP2ZeroEnergySubmodule_eq_conformingPolyEnergySubmodule hy hmid
  refine ⟨hU_eq ▸ hV_eq ▸ conformingPolyEnergySubmodule_mono initialUnitNodes (by omega),
    by rw [finrank_conformingP1EnergySubmodule_initial δ,
        finrank_conformingP2ZeroEnergySubmodule_initial δ]; norm_num,
    hU_eq ▸ hV_eq ▸ existsUnique_discreteMixed1D_energyNorm δ (Fact.out : 0 < ε) hy 1 1 ℓ_eng, ?_⟩
  dsimp only [V_app]; rw [hU_eq, hV_eq]
  exact existsUnique_discreteMixed1D_approxOptNorm δ ε hy 1 1 ℓ_app

end DiscreteMixed1D

end Papers.arxiv_2107_07080

end
