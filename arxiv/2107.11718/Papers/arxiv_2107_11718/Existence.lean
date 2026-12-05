module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11718.PotentialRegularity

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic

/-!
# Existence and `$d_\infty$`-Local Euler–Lagrange Conditions for Minimizers

This module establishes the Prokhorov compactness existence of global minimizers and centered
global minimizers of `interactionEnergy (interactionKernel α β)`
(Proposition 2.1), the `$d_\infty$`-local Euler–Lagrange stationarity
conditions on `\mathcal{P}_c(\mathbb{R}^n)` and `\mathcal{P}_c^{ss}(\mathbb{R}^n)`,
and `[Nontrivial]` non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* Existence of global minimizers:
  `Papers.arxiv_2107_11718.isCompact_probabilityMeasure_compl_closedBall`,
  `Papers.arxiv_2107_11718.continuousOn_interactionEnergy_closedBall`,
  `Papers.arxiv_2107_11718.exists_isGlobalMinimizer_closedBall`,
  `Papers.arxiv_2107_11718.exists_isGlobalMinimizer_interactionKernel`,
  `Papers.arxiv_2107_11718.exists_centered_isGlobalMinimizer_interactionKernel`.
* `$d_\infty$`-local Euler–Lagrange conditions:
  `Papers.arxiv_2107_11718.IsWInftyLocalMinimizer.isLocalMin_potentialConv`,
  `Papers.arxiv_2107_11718.IsWInftyLocalMinimizer.fderiv_potentialConv_eq_zero`,
  `Papers.arxiv_2107_11718.IsWInftyLocalMinimizer.ae_fderiv_potentialConv_eq_zero`,
  `IsWInftyLocalMinimizer.isLocalMin_potentialConv_of_isSphericallySymmetric`,
  `IsWInftyLocalMinimizer.fderiv_potentialConv_eq_zero_of_isSphericallySymmetric`,
  `IsWInftyLocalMinimizer.ae_fderiv_potentialConv_eq_zero_of_isSphericallySymmetric`.
* `[Nontrivial]` non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`:
  `Papers.arxiv_2107_11718.exists_centered_isGlobalMinimizer_three_two_fin_two`,
  `Papers.arxiv_2107_11718.not_isLocalMin_potentialConv_dirac_zero_three_two_fin_two`,
  `Papers.arxiv_2107_11718.not_isWInftyLocalMinimizer_dirac_zero_three_two_fin_two`,
  `Papers.arxiv_2107_11718.not_isWInftyLocalMinimizer_ss_dirac_zero_three_two_fin_two`,
  `Papers.arxiv_2107_11718.not_isGlobalMinimizer_dirac_zero_three_two_fin_two`.

## Source correspondence

* `main.tex`:
  - Proposition 2.1 and Eq. (2.1) (lines 570–583).
  - `$d_\infty$`-local Euler–Lagrange equation (lines 907–910).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

/-! ### Section 1: Existence of global minimizers (`Proposition 2.1`) -/

section Existence

/-- The set of Borel probability measures supported in `closedBall 0 R` is weakly compact. -/
theorem isCompact_probabilityMeasure_compl_closedBall (n : ℕ) (R : ℝ) :
    IsCompact {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) |
      (μ : Measure (EuclideanSpace ℝ (Fin n))) (closedBall 0 R)ᶜ = 0} := by
  have heq : {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) |
      (μ : Measure (EuclideanSpace ℝ (Fin n))) (closedBall 0 R)ᶜ = 0} =
      {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) |
        ∀ _k : ℕ, μ (closedBall 0 R)ᶜ ≤ (0 : ℝ≥0)} := by
    ext μ; simp [ProbabilityMeasure.null_iff_toMeasure_null]
  rw [heq]
  exact isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ ↦ (0 : ℝ≥0)) (K := fun _ ↦ closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    tendsto_const_nhds (fun _ ↦ isCompact_closedBall 0 R) (Or.inr monotone_const)

private lemma integrable_interactionKernel_prod_of_compl_closedBall {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) {R : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hsupp : μ (closedBall 0 R)ᶜ = 0) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      interactionKernel α β (z.1 - z.2)) (μ.prod μ) := by
  have hα : 0 < α := hβ.trans hβα
  have hμ_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) μ := by
    refine (integrable_const (R ^ α)).mono'
      (continuous_norm.rpow_const (fun _ ↦ Or.inr hα.le)).aestronglyMeasurable ?_
    filter_upwards [mem_ae_iff.mpr hsupp] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) α)]
    exact Real.rpow_le_rpow (norm_nonneg y) (mem_closedBall_zero_iff.mp hy) hα.le
  exact integrable_interactionKernel_prod_of_moments hβ hβα.le hμ_int hμ_int

/-- Weak continuity of `μ ↦ (interactionEnergy (interactionKernel α β) μ).toReal` on the set
of probability measures supported in `closedBall 0 R`. -/
theorem continuousOn_interactionEnergy_closedBall {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (fun μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) ↦
      (interactionEnergy (interactionKernel α β) (μ : Measure (EuclideanSpace ℝ (Fin n)))).toReal)
      {μ | (μ : Measure (EuclideanSpace ℝ (Fin n))) (closedBall 0 R)ᶜ = 0} := by
  have hα : 0 < α := hβ.trans hβα
  let M : ℝ := (2 * R) ^ α / α + (2 * R) ^ β / β
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ interactionKernel α β (z.1 - z.2)
  have hf_cont : Continuous f :=
    (continuous_interactionKernel hα.le hβ.le).comp (continuous_fst.sub continuous_snd)
  let gFun : C(EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ℝ) :=
    ⟨fun z ↦ max (-M) (min M (f z)), (continuous_const.max (continuous_const.min hf_cont))⟩
  let g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ :=
    BoundedContinuousFunction.mkOfBound gFun (2 * M) fun x y ↦ by
      have hbd : ∀ z, |gFun z| ≤ M := fun z ↦ abs_le.mpr
        ⟨le_max_left _ _, max_le (by linarith [show 0 ≤ M by positivity]) (min_le_left _ _)⟩
      rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hbd x, hbd y])
  have hcont_g : Continuous (fun μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) ↦
      (∫ z, g z ∂((μ.prod μ : ProbabilityMeasure _) : Measure _)) / 2) :=
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))).div_const 2
  refine hcont_g.continuousOn.congr fun μ hμ ↦ ?_
  have hsupp_prod : (μ.prod μ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ = 0 := by
    have hsub : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆
        (closedBall 0 R)ᶜ ×ˢ univ ∪ univ ×ˢ (closedBall 0 R)ᶜ := by
      rintro ⟨x, y⟩ hxy; by_contra hnot
      simp only [mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and, not_or,
        not_not] at hnot
      exact hxy ⟨hnot.1, hnot.2⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
      exact mul_eq_zero_of_left hμ _
    · rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
      exact mul_eq_zero_of_right _ hμ
  rw [interactionEnergy_of_integrable
    (integrable_interactionKernel_prod_of_compl_closedBall hβ hβα hμ), EReal.toReal_coe]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.mpr hsupp_prod] with z ⟨hz1, hz2⟩
  have hnorm : ‖z.1 - z.2‖ ≤ 2 * R := by
    calc ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (mem_closedBall_zero_iff.mp hz1) (mem_closedBall_zero_iff.mp hz2)
      _ = 2 * R := by ring
  have hfz : |f z| ≤ M := by
    dsimp only [f]; rw [interactionKernel_apply, powerKernel_apply, powerKernel_apply]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hα.le),
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hβ.le)]
    exact add_le_add
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hnorm hα.le) hα.le)
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hnorm hβ.le) hβ.le)
  have hle := abs_le.mp hfz
  dsimp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, gFun]
  rw [min_eq_right hle.2, max_eq_right hle.1]

/-- Existence of a minimizer on `{ν | IsProbabilityMeasure ν ∧ ν (closedBall 0 R)ᶜ = 0}` for
any `R ≥ 0` and `0 < β < α`. -/
theorem exists_isGlobalMinimizer_closedBall {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
      IsGlobalMinimizer (interactionKernel α β)
        {ν | IsProbabilityMeasure ν ∧ ν (closedBall 0 R)ᶜ = 0} μ := by
  let S : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
    {μ | (μ : Measure (EuclideanSpace ℝ (Fin n))) (closedBall 0 R)ᶜ = 0}
  have hδ0 : (⟨Measure.dirac 0, inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) ∈ S := by
    change Measure.dirac (0 : EuclideanSpace ℝ (Fin n)) (closedBall 0 R)ᶜ = 0
    rw [Measure.dirac_apply' _ isClosed_closedBall.isOpen_compl.measurableSet,
      Set.indicator_of_notMem (by simp [hR])]
  obtain ⟨μ, hμ_mem, hμ_min⟩ := (isCompact_probabilityMeasure_compl_closedBall n R).exists_isMinOn
    ⟨_, hδ0⟩ (continuousOn_interactionEnergy_closedBall hβ hβα hR)
  refine ⟨(μ : Measure (EuclideanSpace ℝ (Fin n))), isGlobalMinimizer_iff.mpr
    ⟨⟨inferInstance, hμ_mem⟩, fun ν ⟨hν_prob, hν_supp⟩ ↦ ?_⟩⟩
  have hle := hμ_min (show (⟨ν, hν_prob⟩ : ProbabilityMeasure _) ∈ S from hν_supp)
  change (interactionEnergy (interactionKernel α β)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))).toReal ≤
    (interactionEnergy (interactionKernel α β) ν).toReal at hle
  have hint_μ := integrable_interactionKernel_prod_of_compl_closedBall hβ hβα hμ_mem
  have hint_ν := integrable_interactionKernel_prod_of_compl_closedBall hβ hβα hν_supp
  rw [interactionEnergy_of_integrable hint_μ, interactionEnergy_of_integrable hint_ν,
    EReal.toReal_coe, EReal.toReal_coe] at hle
  rw [interactionEnergy_of_integrable hint_μ, interactionEnergy_of_integrable hint_ν,
    EReal.coe_le_coe_iff]
  exact hle

/-- **Existence and properties of global minimizers**: for
`0 < β < α`, a global minimizer `μ` of `interactionEnergy (interactionKernel α β)` over probability
measures exists, has compact support of diameter `≤ zeroRadius α β < exp (1 / β)`, and satisfies
the global Euler–Lagrange condition. -/
theorem exists_isGlobalMinimizer_interactionKernel {n : ℕ} {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
      IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ ∧
        HasCompactSupportMeasure μ ∧
        (∀ x ∈ μ.support, ∀ y ∈ μ.support, ‖x - y‖ ≤ zeroRadius α β) ∧
        (∀ x ∈ μ.support, ∀ y ∈ μ.support, ‖x - y‖ < Real.exp (1 / β)) ∧
        μ {x | IsMinOn (potentialConv (interactionKernel α β) μ) Set.univ x} = 1 := by
  let R : ℝ := zeroRadius α β
  have hR : 0 ≤ R := (zeroRadius_pos hβ hβα).le
  obtain ⟨μ, hμ_min_ball⟩ := exists_isGlobalMinimizer_closedBall (n := n) hβ hβα hR
  have hμ_prob : IsProbabilityMeasure μ := hμ_min_ball.mem.1
  have hμ_supp : μ (closedBall 0 R)ᶜ = 0 := hμ_min_ball.mem.2
  have hμ_global : IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ := by
    rw [isGlobalMinimizer_iff]; refine ⟨hμ_prob, fun ν hν_mem ↦ ?_⟩
    have : IsProbabilityMeasure ν := hν_mem
    by_cases hν_top : interactionEnergy (interactionKernel α β) ν = ⊤
    · rw [hν_top]; exact le_top
    have hν_lt : interactionEnergy (interactionKernel α β) ν < ⊤ := lt_top_iff_ne_top.mpr hν_top
    have hν_prod := integrable_interactionKernel_prod_of_interactionEnergy_lt_top hβ hβα hν_lt
    have hacc : Tendsto (fun k : ℕ ↦ ν (closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)))
        atTop (𝓝 1) := by
      have hcov : (⋃ k : ℕ, closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)) = univ :=
        iUnion_closedBall_nat 0
      rw [← measure_univ (μ := ν), ← hcov]
      exact tendsto_measure_iUnion_atTop (μ := ν)
        (fun _ _ hab ↦ closedBall_subset_closedBall (Nat.cast_le.mpr hab))
    have hev_pos : ∀ᶠ k : ℕ in atTop,
        0 < ν (closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)) :=
      (tendsto_order.1 hacc).1 0 zero_lt_one
    let νk (k : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
      (ν (closedBall 0 (k : ℝ)))⁻¹ • ν.restrict (closedBall 0 (k : ℝ))
    have hνk_prod_eq (k : ℕ) :
        (νk k).prod (νk k) = ((ν (closedBall 0 (k : ℝ)))⁻¹ * (ν (closedBall 0 (k : ℝ)))⁻¹) •
          (ν.prod ν).restrict (closedBall 0 (k : ℝ) ×ˢ closedBall 0 (k : ℝ)) := by
      dsimp only [νk]
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict]
    have hνk_int (k : ℕ) (hk : 0 < ν (closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ))) :
        Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          interactionKernel α β (z.1 - z.2)) ((νk k).prod (νk k)) := by
      rw [hνk_prod_eq k]
      exact hν_prod.restrict.smul_measure
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hk.ne') (ENNReal.inv_ne_top.mpr hk.ne'))
    have hE_le : ∀ k : ℕ, 0 < ν (closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)) →
        interactionEnergy (interactionKernel α β) μ ≤
          interactionEnergy (interactionKernel α β) (νk k) := fun k hk_pos ↦ by
      let r : ℝ := max R (k : ℝ)
      obtain ⟨μk, hμk_min⟩ := exists_isGlobalMinimizer_closedBall (n := n) hβ hβα
        (le_max_of_le_left hR)
      have hμk_prob : IsProbabilityMeasure μk := hμk_min.mem.1
      have hμk_supp_sub : μk.support ⊆ closedBall 0 r :=
        Measure.support_subset_of_isClosed isClosed_closedBall hμk_min.mem.2
      have hμk_diam : ∀ x ∈ μk.support, ∀ y ∈ μk.support, ‖x - y‖ ≤ R :=
        norm_sub_le_zeroRadius_of_isGlobalMinimizer_support hβ hβα
          (IsGlobalMinimizer.mono
            (S := {ν | IsProbabilityMeasure ν ∧ ν (closedBall 0 r)ᶜ = 0})
            (S' := {ν | IsProbabilityMeasure ν ∧ ν μk.supportᶜ = 0})
            (fun _ ⟨h1, h2⟩ ↦ ⟨h1, measure_mono_null (compl_subset_compl.mpr hμk_supp_sub) h2⟩)
            hμk_min ⟨hμk_prob, Measure.measure_compl_support⟩)
      obtain ⟨x₀, hx₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μk)
      let μk' : Measure (EuclideanSpace ℝ (Fin n)) := μk.map (· - x₀)
      have hμk'_prob : IsProbabilityMeasure μk' := ⟨by
        rw [Measure.map_apply (measurable_sub_const x₀) MeasurableSet.univ, preimage_univ,
          measure_univ]⟩
      have hμk'_supp : μk' (closedBall 0 R)ᶜ = 0 := by
        rw [Measure.map_apply (measurable_sub_const x₀)
          isClosed_closedBall.isOpen_compl.measurableSet]
        refine measure_mono_null (fun y hy ↦ ?_) Measure.measure_compl_support
        by_contra hmem
        exact hy (mem_closedBall_zero_iff.mpr (hμk_diam y (notMem_compl_iff.mp hmem) x₀ hx₀))
      have hμ_le_μk : interactionEnergy (interactionKernel α β) μ ≤
          interactionEnergy (interactionKernel α β) μk := by
        have h1 := hμ_min_ball.le ⟨hμk'_prob, hμk'_supp⟩
        rwa [interactionEnergy_map_sub_right (measurable_interactionKernel α β) μk x₀] at h1
      have hνk_prob := isProbabilityMeasure_normalizedRestrict hk_pos
      have hνk_supp : νk k (closedBall 0 r)ᶜ = 0 := by
        have hdisj : (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ ∩ closedBall 0 (k : ℝ) = ∅ := by
          ext x; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
          exact fun hx hBx ↦ hx (closedBall_subset_closedBall (le_max_right R (k : ℝ)) hBx)
        rw [smul_apply, Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet,
          hdisj, measure_empty, smul_zero]
      exact hμ_le_μk.trans (hμk_min.le ⟨hνk_prob, hνk_supp⟩)
    have htrunc_lim : Tendsto (fun k : ℕ ↦
        (interactionEnergy (interactionKernel α β) (νk k)).toReal)
        atTop (𝓝 (interactionEnergy (interactionKernel α β) ν).toReal) := by
      have hmass_toReal : Tendsto (fun k : ℕ ↦
          (ν (closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ))).toReal) atTop (𝓝 1) := by
        simpa [Function.comp_def, ENNReal.toReal_one] using
          (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp hacc
      have hint_lim : Tendsto (fun k : ℕ ↦
          ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) ×ˢ
            closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ),
            interactionKernel α β (z.1 - z.2) ∂(ν.prod ν))
          atTop (𝓝 (∫ z, interactionKernel α β (z.1 - z.2) ∂(ν.prod ν))) := by
        simp_rw [← integral_indicator (isClosed_closedBall.measurableSet.prod
          isClosed_closedBall.measurableSet)]
        refine tendsto_integral_of_dominated_convergence
          (fun z ↦ ‖interactionKernel α β (z.1 - z.2)‖)
          (fun k ↦ hν_prod.aestronglyMeasurable.indicator
            (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet))
          hν_prod.norm (fun k ↦ .of_forall fun z ↦ norm_indicator_le_norm_self _ _)
          (.of_forall fun z ↦ ?_)
        obtain ⟨N, hN⟩ := exists_nat_ge (max ‖z.1‖ ‖z.2‖)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ici_mem_atTop N] with k hk
        have hz_mem : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) ×ˢ
            closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) := by
          have hk' : max ‖z.1‖ ‖z.2‖ ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr hk)
          exact ⟨mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hk'),
            mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hk')⟩
        exact (Set.indicator_of_mem hz_mem (fun z ↦ interactionKernel α β (z.1 - z.2))).symm
      have hev_eq : ∀ᶠ k : ℕ in atTop,
          (interactionEnergy (interactionKernel α β) (νk k)).toReal =
            ((ν (closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ))).toReal ^ 2)⁻¹ *
              ((∫ z in closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) ×ˢ
                closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ),
                interactionKernel α β (z.1 - z.2) ∂(ν.prod ν)) / 2) := by
        filter_upwards [hev_pos] with k hk_pos
        rw [interactionEnergy_of_integrable (hνk_int k hk_pos), EReal.toReal_coe, hνk_prod_eq k,
          integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_inv, smul_eq_mul]
        ring
      have hlim_prod := ((hmass_toReal.pow 2).inv₀ (by norm_num)).mul (hint_lim.div_const 2)
      rw [interactionEnergy_of_integrable hν_prod, EReal.toReal_coe]
      simpa only [one_pow, inv_one, one_mul] using hlim_prod.congr' (hev_eq.mono fun _ h ↦ h.symm)
    have hμ_int_prod := integrable_interactionKernel_prod_of_compl_closedBall hβ hβα hμ_supp
    have hreal_le : (interactionEnergy (interactionKernel α β) μ).toReal ≤
        (interactionEnergy (interactionKernel α β) ν).toReal := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htrunc_lim ?_
      filter_upwards [hev_pos] with k hk_pos
      have hνk_top : interactionEnergy (interactionKernel α β) (νk k) ≠ ⊤ := by
        rw [interactionEnergy_of_integrable (hνk_int k hk_pos)]; exact EReal.coe_ne_top _
      exact EReal.toReal_le_toReal (hE_le k hk_pos)
        (by rw [interactionEnergy_of_integrable hμ_int_prod]; exact EReal.coe_ne_bot _) hνk_top
    rw [interactionEnergy_of_integrable hμ_int_prod, interactionEnergy_of_integrable hν_prod,
      EReal.toReal_coe, EReal.toReal_coe] at hreal_le
    rw [interactionEnergy_of_integrable hμ_int_prod, interactionEnergy_of_integrable hν_prod,
      EReal.coe_le_coe_iff]
    exact hreal_le
  exact ⟨μ, hμ_global, hμ_global.hasCompactSupportMeasure hβ hβα,
    hμ_global.norm_sub_le_zeroRadius hβ hβα, hμ_global.norm_sub_lt_exp_inv hβ hβα,
    hμ_global.measure_isMinOn_potentialConv hβ hβα⟩

/-- Existence of a **centered** global minimizer supported in `closedBall 0 (zeroRadius α β)`. -/
theorem exists_centered_isGlobalMinimizer_interactionKernel {n : ℕ} {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
      IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ ∧
        IsCentered μ ∧ HasCompactSupportMeasure μ ∧
        μ.support ⊆ closedBall 0 (zeroRadius α β) ∧
        μ {x | IsMinOn (potentialConv (interactionKernel α β) μ) Set.univ x} = 1 := by
  obtain ⟨μ₀, hmin₀, hsupp₀, -, -, -⟩ := exists_isGlobalMinimizer_interactionKernel (n := n) hβ hβα
  have := hsupp₀.isProbabilityMeasure
  let m : EuclideanSpace ℝ (Fin n) := ∫ y, y ∂μ₀
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := μ₀.map (· - m)
  have hc : IsCentered μ := hsupp₀.isCentered_map_sub_integral
  have hmin : IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ := by
    rw [isGlobalMinimizer_iff]; refine ⟨hc.isProbabilityMeasure, fun ν hν ↦ ?_⟩
    rw [interactionEnergy_map_sub_right (measurable_interactionKernel α β) μ₀ m]
    exact hmin₀.le hν
  refine ⟨μ, hmin, hc, hmin.hasCompactSupportMeasure hβ hβα, fun x hx ↦ ?_,
    hmin.measure_isMinOn_potentialConv hβ hβα⟩
  exact mem_closedBall_zero_iff.mpr (hmin.norm_le_zeroRadius_of_isCentered hβ hβα hc x hx)

end Existence

/-! ### Section 2: `$d_\infty$`-local Euler–Lagrange (`main.tex:907-910`) -/

section WInftyEulerLagrange

private lemma integral_potentialConv_le_of_local_variation {n : ℕ} {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ_supp : HasCompactSupportMeasure μ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_meas : MeasurableSet A) (hA_pos : 0 < μ A)
    {σ : Measure (EuclideanSpace ℝ (Fin n))} (hσ_supp : HasCompactSupportMeasure σ)
    {πσ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hπσ : TauCeti.IsCoupling πσ ((μ A)⁻¹ • μ.restrict A) σ)
    {d : ℝ} (hbound : ∀ᵐ p ∂πσ, edist p.1 p.2 ≤ ENNReal.ofReal d)
    (hvar : ∀ (ν : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ), t ∈ Ioo 0 1 →
      ν = μ.restrict Aᶜ + ENNReal.ofReal (1 - t) • μ.restrict A +
        ENNReal.ofReal (t * (μ A).toReal) • σ →
      HasCompactSupportMeasure ν →
      TauCeti.wassersteinEDist ⊤ μ ν ≤ ENNReal.ofReal d →
      interactionEnergy (interactionKernel α β) μ ≤ interactionEnergy (interactionKernel α β) ν) :
    ∫ x, potentialConv (interactionKernel α β) μ x ∂((μ A)⁻¹ • μ.restrict A) ≤
      ∫ x, potentialConv (interactionKernel α β) μ x ∂σ := by
  have : IsProbabilityMeasure μ := hμ_supp.isProbabilityMeasure
  have : IsProbabilityMeasure σ := hσ_supp.isProbabilityMeasure
  let m : ℝ := (μ A).toReal
  have hm_pos : 0 < m := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)
  let μA : Measure (EuclideanSpace ℝ (Fin n)) := (μ A)⁻¹ • μ.restrict A
  have hμA_prob := isProbabilityMeasure_normalizedRestrict hA_pos
  have hμ_int := hμ_supp.integrable_norm_rpow (hβ.trans hβα).le
  have hμA_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ α) μA :=
    hμ_int.restrict.smul_measure (ENNReal.inv_ne_top.mpr hA_pos.ne')
  have hσ_int := hσ_supp.integrable_norm_rpow (hβ.trans hβα).le
  obtain ⟨R₁, _, hsupp₁⟩ := hμ_supp.exists_support_subset_closedBall
  obtain ⟨R₂, _, hsupp₂⟩ := hσ_supp.exists_support_subset_closedBall
  have hW_int : ∀ {ρ₁ ρ₂ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure ρ₁]
      [IsFiniteMeasure ρ₂],
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ α) ρ₁ →
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ α) ρ₂ →
      Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        interactionKernel α β (z.1 - z.2)) (ρ₁.prod ρ₂) := fun h1 h2 ↦
    integrable_interactionKernel_prod_of_moments hβ hβα.le h1 h2
  have h_ineq : ∀ t ∈ Ioo (0 : ℝ) 1,
      pairIntegral (interactionKernel α β) μ μA - pairIntegral (interactionKernel α β) μ σ ≤
        ((t * m) / 2) * (pairIntegral (interactionKernel α β) μA μA +
          pairIntegral (interactionKernel α β) σ σ -
          2 * pairIntegral (interactionKernel α β) μA σ) := fun t ⟨ht0, ht1⟩ ↦ by
    let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
      μ.restrict Aᶜ + ENNReal.ofReal (1 - t) • μ.restrict A + ENNReal.ofReal (t * m) • σ
    have hsm : ENNReal.ofReal (t * m) • μA = ENNReal.ofReal t • μ.restrict A := by
      dsimp only [μA, m]
      rw [smul_smul, ENNReal.ofReal_mul ht0.le, mul_assoc,
        ENNReal.ofReal_toReal (measure_ne_top μ A),
        ENNReal.mul_inv_cancel hA_pos.ne' (measure_ne_top μ A), mul_one]
    have hsplit : μ.restrict Aᶜ + ENNReal.ofReal (1 - t) • μ.restrict A +
        ENNReal.ofReal (t * m) • μA = μ := by
      rw [hsm, add_assoc, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht1.le) ht0.le,
        sub_add_cancel, ENNReal.ofReal_one, one_smul, Measure.restrict_compl_add_restrict hA_meas]
    have hadd : ν + ENNReal.ofReal (t * m) • μA = μ + ENNReal.ofReal (t * m) • σ := by
      dsimp only [ν]
      rw [add_assoc (μ.restrict Aᶜ + ENNReal.ofReal (1 - t) • μ.restrict A),
        add_comm (ENNReal.ofReal (t * m) • σ), ← add_assoc, hsplit]
    have hπ : TauCeti.IsCoupling
        ((μ.restrict Aᶜ).diagonalCoupling +
          (ENNReal.ofReal (1 - t) • μ.restrict A).diagonalCoupling +
          ENNReal.ofReal (t * m) • πσ) μ ν := by
      have hc := ((Measure.isCoupling_diagonalCoupling (μ.restrict Aᶜ)).add
        (Measure.isCoupling_diagonalCoupling (ENNReal.ofReal (1 - t) • μ.restrict A))).add
        (hπσ.smul (ENNReal.ofReal (t * m)))
      rwa [hsplit] at hc
    have hWdist : TauCeti.wassersteinEDist ⊤ μ ν ≤ ENNReal.ofReal d := by
      refine (TauCeti.wassersteinEDist_le hπ ⊤).trans ?_
      rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      have hae_diag : ∀ {ρ : Measure (EuclideanSpace ℝ (Fin n))},
          ∀ᵐ p ∂ρ.diagonalCoupling, edist p.1 p.2 ≤ ENNReal.ofReal d := fun {ρ} ↦ by
        rw [← (Measure.measurePreserving_diagonal ρ).map_eq,
          ae_map_iff (f := fun x : EuclideanSpace ℝ (Fin n) ↦ (x, x))
            (measurable_id.prodMk measurable_id).aemeasurable
            (measurableSet_le measurable_edist measurable_const)]
        exact .of_forall fun x ↦ by simp
      simpa only [eNorm_eq_self] using (ae_add_measure_iff.mpr
        ⟨ae_add_measure_iff.mpr ⟨hae_diag, hae_diag⟩,
          Measure.ae_smul_measure (hbound.mono fun _ hp ↦ hp) _⟩)
    have hν_prob : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
    have hν_supp : HasCompactSupportMeasure ν := by
      rw [hasCompactSupportMeasure_iff_exists_isCompact]
      refine ⟨hν_prob, closedBall 0 (max R₁ R₂), isCompact_closedBall 0 _, ?_⟩
      have hμ0 : μ (closedBall 0 (max R₁ R₂))ᶜ = 0 :=
        measure_mono_null (compl_subset_compl.mpr (hsupp₁.trans (closedBall_subset_closedBall
          (le_max_left _ _)))) Measure.measure_compl_support
      have hσ0 : σ (closedBall 0 (max R₁ R₂))ᶜ = 0 :=
        measure_mono_null (compl_subset_compl.mpr (hsupp₂.trans (closedBall_subset_closedBall
          (le_max_right _ _)))) Measure.measure_compl_support
      have hA1 : μ.restrict Aᶜ (closedBall 0 (max R₁ R₂))ᶜ = 0 :=
        le_antisymm ((Measure.restrict_le_self (μ := μ) _).trans_eq hμ0) bot_le
      have hA2 : μ.restrict A (closedBall 0 (max R₁ R₂))ᶜ = 0 :=
        le_antisymm ((Measure.restrict_le_self (μ := μ) _).trans_eq hμ0) bot_le
      simp [ν, hA1, hA2, hσ0]
    have hν_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ α) ν :=
      (hμ_int.add_measure (hσ_int.smul_measure ENNReal.ofReal_lt_top.ne)).mono_measure
        (Measure.le_iff.mpr fun s _ ↦ by rw [← hadd]; exact le_self_add)
    have hdiv := pairIntegral_le_of_interactionEnergy_le (hvar ν t ⟨ht0, ht1⟩ rfl hν_supp hWdist)
      (hW_int hμ_int hμ_int) (hW_int hν_int hν_int)
    have hexp := pairIntegral_eq_of_add_smul hβ hβα.le hμ_int hμA_int hσ_int
      (mul_nonneg ht0.le hm_pos.le) hadd
    have hpos : 0 ≤ (t * m) * (2 * (pairIntegral (interactionKernel α β) μ σ -
        pairIntegral (interactionKernel α β) μ μA) +
        (t * m) * (pairIntegral (interactionKernel α β) μA μA +
          pairIntegral (interactionKernel α β) σ σ -
          2 * pairIntegral (interactionKernel α β) μA σ)) := by linarith
    linarith [nonneg_of_mul_nonneg_right hpos (mul_pos ht0 hm_pos)]
  have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto (fun k : ℕ ↦
      (((1 : ℝ) / ((k : ℝ) + 2)) * m / 2) * (pairIntegral (interactionKernel α β) μA μA +
        pairIntegral (interactionKernel α β) σ σ -
        2 * pairIntegral (interactionKernel α β) μA σ)) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using (((h0.mul_const m).div_const 2).mul_const _)
  have hle_pair : pairIntegral (interactionKernel α β) μ μA ≤
      pairIntegral (interactionKernel α β) μ σ := by
    have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall fun k ↦
      h_ineq (1 / ((k : ℝ) + 2)) ⟨by positivity, by
        rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]⟩)
    linarith
  rw [pairIntegral_eq_integral_potentialConv (measurable_interactionKernel α β)
      (interactionKernel_neg α β) (hW_int hμA_int hμ_int),
    pairIntegral_eq_integral_potentialConv (measurable_interactionKernel α β)
      (interactionKernel_neg α β) (hW_int hσ_int hμ_int)] at hle_pair
  exact hle_pair

/-- **$d_\infty$-local Euler–Lagrange equation**: for `0 < β < α`, if `μ` is a
`$d_\infty$`-local minimizer among compactly supported probability measures `\cP_c(\mathbb{R}^n)`,
then every `x ∈ μ.support` is a local minimum of `potentialConv (interactionKernel α β) μ`. -/
theorem IsWInftyLocalMinimizer.isLocalMin_potentialConv {n : ℕ} {α β : ℝ} (hβ : 0 < β)
    (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν} μ) :
    ∀ x ∈ μ.support, IsLocalMin (potentialConv (interactionKernel α β) μ) x := by
  rw [isWInftyLocalMinimizer_iff_exists_pos_real] at hmin
  obtain ⟨hμ_supp, r, hr, hlocal⟩ := hmin
  have : IsProbabilityMeasure μ := hμ_supp.isProbabilityMeasure
  have hcont := continuous_potentialConv_interactionKernel hβ hβα.le
    (hμ_supp.integrable_norm_rpow (hβ.trans hβα).le)
  intro x₀ hx₀
  rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
  refine ⟨ball x₀ (r / 3), ball_mem_nhds x₀ (by positivity), fun y hy ↦ ?_⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨ρ, hρ_mem, hρ_ball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x₀)) η hη
  let B : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ (min ρ (r / 3))
  have hB_pos : 0 < μ B := (Measure.mem_support_iff_forall x₀).mp hx₀ B
    (isOpen_ball.mem_nhds (mem_ball_self (lt_min hρ_mem (by positivity))))
  let μB : Measure (EuclideanSpace ℝ (Fin n)) := (μ B)⁻¹ • μ.restrict B
  have hμB_prob := isProbabilityMeasure_normalizedRestrict hB_pos
  have hae1 : ∀ᵐ z ∂μB, z ∈ B := mem_ae_iff.mpr (normalizedRestrict_compl μ
    isOpen_ball.measurableSet)
  let πσ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    μB.prod (Measure.dirac y)
  have hbound : ∀ᵐ p ∂πσ, edist p.1 p.2 ≤ ENNReal.ofReal (2 * r / 3) := by
    have hae2 : ∀ᵐ z ∂(Measure.dirac y), z = y := (ae_dirac_iff measurableSet_eq).mpr rfl
    have hae : ∀ᵐ p ∂πσ, p.1 ∈ B ∧ p.2 = y :=
      (Measure.ae_prod_iff_ae_ae (p := fun p : EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) ↦ p.1 ∈ B ∧ p.2 = y)
        ((isOpen_ball.measurableSet.preimage measurable_fst).inter
          (measurable_snd (measurableSet_singleton y)))).mpr
        (hae1.mono fun a ha ↦ hae2.mono fun b hb ↦ ⟨ha, hb⟩)
    refine hae.mono fun p ⟨hp1, hp2⟩ ↦ ?_
    rw [hp2, edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖p.1 - x₀‖ < r / 3 := (mem_ball_iff_norm.mp hp1).trans_le (min_le_right _ _)
    have h2 : ‖x₀ - y‖ < r / 3 := by rw [norm_sub_rev]; exact mem_ball_iff_norm.mp hy
    calc ‖p.1 - y‖ = ‖(p.1 - x₀) + (x₀ - y)‖ := by abel_nf
      _ ≤ ‖p.1 - x₀‖ + ‖x₀ - y‖ := norm_add_le _ _
      _ ≤ r / 3 + r / 3 := add_le_add h1.le h2.le
      _ = 2 * r / 3 := by ring
  have hint_le := integral_potentialConv_le_of_local_variation hβ hβα hμ_supp
    isOpen_ball.measurableSet hB_pos (hasCompactSupportMeasure_dirac y)
    (TauCeti.isCoupling_prod μB (Measure.dirac y)) hbound
    (fun ν _ _ _ hν_supp hWdist ↦
      hlocal ν hν_supp (hWdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))))
  rw [integral_dirac] at hint_le
  have hlower : potentialConv (interactionKernel α β) μ x₀ - η ≤
      ∫ x, potentialConv (interactionKernel α β) μ x ∂μB := by
    have hae : ∀ᵐ z ∂μB, potentialConv (interactionKernel α β) μ x₀ - η ≤
        potentialConv (interactionKernel α β) μ z := hae1.mono fun z hz ↦ by
      have hsub := hρ_ball ((mem_ball.mp hz).trans_le (min_le_left _ _))
      rw [Real.dist_eq, abs_lt] at hsub; linarith
    have hintB : Integrable (potentialConv (interactionKernel α β) μ) μB :=
      (hμ_supp.integrable_continuous hcont).restrict.smul_measure
        (ENNReal.inv_ne_top.mpr hB_pos.ne')
    simpa [probReal_univ] using integral_mono_ae (integrable_const _) hintB hae
  linarith

/-- Differentiable `$d_\infty$`-local Euler–Lagrange condition on `\cP_c(\mathbb{R}^n)`: for
`1 < β < α`, `fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0` at every `x ∈ μ.support`. -/
theorem IsWInftyLocalMinimizer.fderiv_potentialConv_eq_zero {n : ℕ} {α β : ℝ} (hβ : 1 < β)
    (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν} μ) :
    ∀ x ∈ μ.support, fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0 :=
  fun x hx ↦ (hmin.isLocalMin_potentialConv (zero_lt_one.trans hβ) hβα x hx).fderiv_eq_zero

/-- Almost-everywhere `$d_\infty$`-local Euler–Lagrange condition on `\cP_c(\mathbb{R}^n)`. -/
theorem IsWInftyLocalMinimizer.ae_fderiv_potentialConv_eq_zero {n : ℕ} {α β : ℝ} (hβ : 1 < β)
    (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsWInftyLocalMinimizer (interactionKernel α β) {ν | HasCompactSupportMeasure ν} μ) :
    ∀ᵐ x ∂μ, fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0 :=
  have : IsProbabilityMeasure μ := hmin.mem.isProbabilityMeasure
  (ae_iff.mpr Measure.measure_compl_support).mono (hmin.fderiv_potentialConv_eq_zero hβ hβα)

private lemma isSphericallySymmetric_restrict_of_invariant {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hss : IsSphericallySymmetric μ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_meas : MeasurableSet A)
    (hA_inv : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), U ⁻¹' A = A) :
    IsSphericallySymmetric (μ.restrict A) := isSphericallySymmetric_iff.mpr fun U ↦ by
  ext s hs
  rw [Measure.map_apply U.continuous.measurable hs,
    Measure.restrict_apply (U.continuous.measurable hs), Measure.restrict_apply hs]
  nth_rw 1 [← hA_inv U]
  rw [← preimage_inter, ← Measure.map_apply U.continuous.measurable (hs.inter hA_meas),
    hss.map_eq U]

private lemma isSphericallySymmetric_local_variation {n : ℕ}
    {μ σ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsSphericallySymmetric μ)
    (hσ : IsSphericallySymmetric σ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_meas : MeasurableSet A)
    (hA_inv : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), U ⁻¹' A = A)
    (c₁ c₂ : ℝ≥0∞) :
    IsSphericallySymmetric (μ.restrict Aᶜ + c₁ • μ.restrict A + c₂ • σ) :=
  isSphericallySymmetric_iff.mpr fun U ↦ by
  have hAc_inv : ∀ V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), V ⁻¹' Aᶜ = Aᶜ :=
    fun V ↦ by rw [preimage_compl, hA_inv V]
  have h1 := isSphericallySymmetric_restrict_of_invariant hμ hA_meas.compl hAc_inv
  have h2 := isSphericallySymmetric_restrict_of_invariant hμ hA_meas hA_inv
  rw [Measure.map_add _ _ U.continuous.measurable, Measure.map_add _ _ U.continuous.measurable,
    Measure.map_smul _ U.continuous.measurable.aemeasurable,
    Measure.map_smul _ U.continuous.measurable.aemeasurable,
    h1.map_eq U, h2.map_eq U, hσ.map_eq U]

/-- **$d_\infty$-local Euler–Lagrange equation on `\cP_c^{ss}(\mathbb{R}^n)`**:
for `0 < β < α` and `[NeZero n]`, if `μ` is a `$d_\infty$`-local minimizer among spherically
symmetric compactly supported probability measures, then every `x ∈ μ.support` is a local minimum
of `potentialConv (interactionKernel α β) μ`. -/
theorem IsWInftyLocalMinimizer.isLocalMin_potentialConv_of_isSphericallySymmetric {n : ℕ} [NeZero n]
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsWInftyLocalMinimizer (interactionKernel α β)
      {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν} μ) :
    ∀ x ∈ μ.support, IsLocalMin (potentialConv (interactionKernel α β) μ) x := by
  rw [isWInftyLocalMinimizer_iff_exists_pos_real] at hmin
  obtain ⟨⟨hμ_ss, hμ_supp⟩, r, hr, hlocal⟩ := hmin
  have : IsProbabilityMeasure μ := hμ_supp.isProbabilityMeasure
  have hcont := continuous_potentialConv_interactionKernel hβ hβα.le
    (hμ_supp.integrable_norm_rpow (hβ.trans hβα).le)
  intro x₀ hx₀
  rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
  by_cases hx0 : x₀ = 0
  · subst hx0
    refine ⟨ball 0 (r / 3), ball_mem_nhds 0 (by positivity), fun y hy ↦ ?_⟩
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨ρ, hρ_mem, hρ_ball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) η hη
    let B : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (min ρ (r / 3))
    have hB_pos : 0 < μ B := (Measure.mem_support_iff_forall 0).mp hx₀ B
      (isOpen_ball.mem_nhds (mem_ball_self (lt_min hρ_mem (by positivity))))
    let μB : Measure (EuclideanSpace ℝ (Fin n)) := (μ B)⁻¹ • μ.restrict B
    have hμB_prob := isProbabilityMeasure_normalizedRestrict hB_pos
    have hae1 : ∀ᵐ z ∂μB, z ∈ B := mem_ae_iff.mpr (normalizedRestrict_compl μ
      isOpen_ball.measurableSet)
    let σ : Measure (EuclideanSpace ℝ (Fin n)) := sphericalShell n ‖y‖
    have hσ_prob := isProbabilityMeasure_sphericalShell n ‖y‖
    have hae2 : ∀ᵐ z ∂σ, z ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) ‖y‖ :=
      mem_ae_iff.mpr (sphericalShell_compl_sphere_eq_zero n (norm_nonneg y))
    have hbound : ∀ᵐ p ∂(μB.prod σ), edist p.1 p.2 ≤ ENNReal.ofReal (2 * r / 3) := by
      have hae : ∀ᵐ p ∂(μB.prod σ),
          p.1 ∈ B ∧ p.2 ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) ‖y‖ :=
        (Measure.ae_prod_iff_ae_ae (p := fun p : EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n) ↦
            p.1 ∈ B ∧ p.2 ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) ‖y‖)
          ((isOpen_ball.measurableSet.preimage measurable_fst).inter
            (isClosed_sphere.measurableSet.preimage measurable_snd))).mpr
          (hae1.mono fun a ha ↦ hae2.mono fun b hb ↦ ⟨ha, hb⟩)
      refine hae.mono fun p ⟨hp1, hp2⟩ ↦ ?_
      rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖p.1‖ < r / 3 := by
        simpa [B] using (mem_ball_iff_norm.mp hp1).trans_le (min_le_right _ _)
      have h2 : ‖p.2‖ = ‖y‖ := mem_sphere_zero_iff_norm.mp hp2
      have h3 : ‖y‖ < r / 3 := by simpa using mem_ball_iff_norm.mp hy
      calc ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
        _ ≤ r / 3 + r / 3 := by linarith
        _ = 2 * r / 3 := by ring
    have hB_inv : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), U ⁻¹' B = B :=
      fun U ↦ by ext z; simp [B]
    have hint_le := integral_potentialConv_le_of_local_variation hβ hβα hμ_supp
      isOpen_ball.measurableSet hB_pos (hasCompactSupportMeasure_sphericalShell n ‖y‖)
      (TauCeti.isCoupling_prod μB σ) hbound
      (fun ν _ _ hν_eq hν_supp hWdist ↦ hlocal ν
        ⟨hν_eq ▸ isSphericallySymmetric_local_variation hμ_ss
          (isSphericallySymmetric_sphericalShell n ‖y‖) isOpen_ball.measurableSet hB_inv _ _,
          hν_supp⟩
        (hWdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))))
    have hσ_eq : ∫ z, potentialConv (interactionKernel α β) μ z ∂σ =
        potentialConv (interactionKernel α β) μ y := by
      have hae_eq : ∀ᵐ z ∂σ, potentialConv (interactionKernel α β) μ z =
          potentialConv (interactionKernel α β) μ y := hae2.mono fun z hz ↦
        potentialConv_eq_of_norm_eq_of_isSphericallySymmetric
          (measurable_interactionKernel α β) (interactionKernel_apply_linearIsometryEquiv α β)
          hμ_ss (mem_sphere_zero_iff_norm.mp hz)
      rw [integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]
    rw [hσ_eq] at hint_le
    have hlower : potentialConv (interactionKernel α β) μ 0 - η ≤
        ∫ z, potentialConv (interactionKernel α β) μ z ∂μB := by
      have hae : ∀ᵐ z ∂μB, potentialConv (interactionKernel α β) μ 0 - η ≤
          potentialConv (interactionKernel α β) μ z := hae1.mono fun z hz ↦ by
        have hsub := hρ_ball ((mem_ball.mp hz).trans_le (min_le_left _ _))
        rw [Real.dist_eq, abs_lt] at hsub; linarith
      have hintB : Integrable (potentialConv (interactionKernel α β) μ) μB :=
        (hμ_supp.integrable_continuous hcont).restrict.smul_measure
          (ENNReal.inv_ne_top.mpr hB_pos.ne')
      simpa [probReal_univ] using integral_mono_ae (integrable_const _) hintB hae
    linarith
  · let r₀ : ℝ := ‖x₀‖
    have hr₀ : 0 < r₀ := norm_pos_iff.mpr hx0
    refine ⟨ball x₀ (min (r / 3) (r₀ / 2)),
      ball_mem_nhds x₀ (lt_min (by positivity) (half_pos hr₀)), fun y hy ↦ ?_⟩
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨ρ, hρ_mem, hρ_ball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x₀)) η hη
    let ρ' : ℝ := min ρ (min (r / 3) (r₀ / 2))
    have hρ'_pos : 0 < ρ' := lt_min hρ_mem (lt_min (by positivity) (half_pos hr₀))
    let A : Set (EuclideanSpace ℝ (Fin n)) := {z | |‖z‖ - r₀| < ρ'}
    have hA_open : IsOpen A := isOpen_Iio.preimage (continuous_norm.sub continuous_const).abs
    have hA_pos : 0 < μ A := (Measure.mem_support_iff_forall x₀).mp hx₀ A
      (hA_open.mem_nhds (by simp [A, r₀, hρ'_pos]))
    let μA : Measure (EuclideanSpace ℝ (Fin n)) := (μ A)⁻¹ • μ.restrict A
    have hμA_prob := isProbabilityMeasure_normalizedRestrict hA_pos
    have hae_A : ∀ᵐ z ∂μA, z ∈ A := mem_ae_iff.mpr (normalizedRestrict_compl μ
      hA_open.measurableSet)
    let R : ℝ := ‖y‖
    have hR_pos : 0 < R := by
      have hsub : ‖y - x₀‖ < r₀ / 2 := (mem_ball_iff_norm.mp hy).trans_le (min_le_right _ _)
      have htri : ‖x₀‖ ≤ ‖x₀ - y‖ + ‖y‖ := by
        calc ‖x₀‖ = ‖(x₀ - y) + y‖ := by abel_nf
          _ ≤ ‖x₀ - y‖ + ‖y‖ := norm_add_le _ _
      rw [norm_sub_rev] at htri
      dsimp [R, r₀] at hsub htri ⊢; linarith
    let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun z ↦ if z = 0 then 0 else (R / ‖z‖) • z
    have hT_meas : Measurable T := Measurable.ite (measurableSet_singleton 0) measurable_const
      ((measurable_const.div continuous_norm.measurable).smul measurable_id)
    let σ : Measure (EuclideanSpace ℝ (Fin n)) := μA.map T
    have hσ_prob : IsProbabilityMeasure σ :=
      ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hσ_supp : HasCompactSupportMeasure σ := by
      rw [hasCompactSupportMeasure_iff_exists_isCompact]
      refine ⟨hσ_prob, closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
      rw [Measure.map_apply hT_meas isClosed_closedBall.isOpen_compl.measurableSet]
      have hsub : T ⁻¹' (closedBall 0 R)ᶜ = ∅ := by
        ext z
        simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, mem_empty_iff_false,
          iff_false, not_not, T]
        split_ifs with hz
        · simpa using hR_pos.le
        · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le (norm_nonneg z)),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
      rw [hsub, measure_empty]
    have hT_comm : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        U ∘ T = T ∘ U := fun U ↦ by
      ext z; dsimp only [Function.comp_apply, T]
      by_cases hz : z = 0
      · subst hz; simp
      · have hUz : U z ≠ 0 := by simpa using U.injective.ne hz
        simp [hz, hUz, U.norm_map, map_smul]
    have hA_inv : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), U ⁻¹' A = A :=
      fun U ↦ by ext z; simp [A]
    have hμA_ss : IsSphericallySymmetric μA := isSphericallySymmetric_iff.mpr fun U ↦ by
      dsimp only [μA]
      rw [Measure.map_smul _ U.continuous.measurable.aemeasurable,
        (isSphericallySymmetric_restrict_of_invariant hμ_ss hA_open.measurableSet hA_inv).map_eq U]
    have hσ_ss : IsSphericallySymmetric σ := isSphericallySymmetric_iff.mpr fun U ↦ by
      dsimp only [σ]
      rw [Measure.map_map U.continuous.measurable hT_meas, hT_comm U,
        ← Measure.map_map hT_meas U.continuous.measurable, hμA_ss.map_eq U]
    let πσ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      μA.map (fun z ↦ (z, T z))
    have hπσ : TauCeti.IsCoupling πσ μA σ :=
      ⟨Measure.fst_map_prodMk measurable_id hT_meas |>.trans Measure.map_id,
       Measure.snd_map_prodMk measurable_id hT_meas⟩
    have hne_zero_of_A : ∀ z ∈ A, z ≠ 0 := fun z hz ↦ by
      rw [← norm_pos_iff]
      have h1 : |‖z‖ - r₀| < r₀ / 2 :=
        hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      linarith [(abs_lt.mp h1).1]
    have hbound : ∀ᵐ p ∂πσ, edist p.1 p.2 ≤ ENNReal.ofReal (2 * r / 3) := by
      dsimp only [πσ]
      rw [ae_map_iff (f := fun z ↦ (z, T z)) (measurable_id.prodMk hT_meas).aemeasurable
        (measurableSet_le measurable_edist measurable_const)]
      refine hae_A.mono fun z hz ↦ ?_
      rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hz_ne := hne_zero_of_A z hz
      have hTz : z - T z = (1 - R / ‖z‖) • z := by
        dsimp only [T]; simp [hz_ne, sub_smul, one_smul]
      have hnorm_diff : ‖z - T z‖ = |‖z‖ - R| := by
        rw [hTz, norm_smul, Real.norm_eq_abs]
        nth_rw 2 [← abs_of_nonneg (norm_nonneg z)]
        rw [← abs_mul,
          show (1 - R / ‖z‖) * ‖z‖ = ‖z‖ - R by field_simp [norm_ne_zero_iff.mpr hz_ne]]
      have h1 : |‖z‖ - r₀| < r / 3 := hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : |r₀ - R| < r / 3 := by
        have hsub : ‖y - x₀‖ < r / 3 := (mem_ball_iff_norm.mp hy).trans_le (min_le_left _ _)
        dsimp only [r₀, R]
        exact (abs_norm_sub_norm_le x₀ y).trans_lt (by simpa [norm_sub_rev] using hsub)
      rw [hnorm_diff]
      calc |‖z‖ - R| = |(‖z‖ - r₀) + (r₀ - R)| := by ring_nf
        _ ≤ |‖z‖ - r₀| + |r₀ - R| := abs_add_le _ _
        _ ≤ r / 3 + r / 3 := add_le_add h1.le h2.le
        _ = 2 * r / 3 := by ring
    have hint_le := integral_potentialConv_le_of_local_variation hβ hβα hμ_supp
      hA_open.measurableSet hA_pos hσ_supp hπσ hbound
      (fun ν _ _ hν_eq hν_supp hWdist ↦ hlocal ν
        ⟨hν_eq ▸ isSphericallySymmetric_local_variation hμ_ss hσ_ss hA_open.measurableSet
          hA_inv _ _, hν_supp⟩
        (hWdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))))
    have hσ_eq : ∫ z, potentialConv (interactionKernel α β) μ z ∂σ =
        potentialConv (interactionKernel α β) μ y := by
      have hae_sphere : ∀ᵐ z ∂σ, ‖z‖ = R := by
        dsimp only [σ]
        rw [ae_map_iff hT_meas.aemeasurable
          (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
        refine hae_A.mono fun z hz ↦ ?_
        have hz_ne := hne_zero_of_A z hz
        dsimp only [T]
        simp [hz_ne, norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le (norm_nonneg z)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz_ne)]
      have hae_eq : ∀ᵐ z ∂σ, potentialConv (interactionKernel α β) μ z =
          potentialConv (interactionKernel α β) μ y := hae_sphere.mono fun z hz ↦
        potentialConv_eq_of_norm_eq_of_isSphericallySymmetric
          (measurable_interactionKernel α β) (interactionKernel_apply_linearIsometryEquiv α β)
          hμ_ss hz
      rw [integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]
    rw [hσ_eq] at hint_le
    have hlower : potentialConv (interactionKernel α β) μ x₀ - η ≤
        ∫ z, potentialConv (interactionKernel α β) μ z ∂μA := by
      have hae : ∀ᵐ z ∂μA, potentialConv (interactionKernel α β) μ x₀ - η ≤
          potentialConv (interactionKernel α β) μ z := hae_A.mono fun z hz ↦ by
        let z' : EuclideanSpace ℝ (Fin n) := (‖z‖ / r₀) • x₀
        have hz'_norm : ‖z'‖ = ‖z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg z) hr₀.le),
            div_mul_cancel₀ _ hr₀.ne']
        have hz'_dist : dist z' x₀ < ρ := by
          rw [dist_eq_norm]
          have hsub : z' - x₀ = (‖z‖ / r₀ - 1) • x₀ := by dsimp only [z']; rw [sub_smul, one_smul]
          rw [hsub, norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg x₀), ← abs_mul,
            show (‖z‖ / r₀ - 1) * ‖x₀‖ = ‖z‖ - r₀ by dsimp only [r₀]; field_simp [hr₀.ne']]
          exact hz.trans_le (min_le_left _ _)
        have hVeq : potentialConv (interactionKernel α β) μ z =
            potentialConv (interactionKernel α β) μ z' :=
          potentialConv_eq_of_norm_eq_of_isSphericallySymmetric
            (measurable_interactionKernel α β) (interactionKernel_apply_linearIsometryEquiv α β)
            hμ_ss hz'_norm.symm
        have hsub := hρ_ball hz'_dist
        rw [Real.dist_eq, abs_lt] at hsub; linarith
      have hintA : Integrable (potentialConv (interactionKernel α β) μ) μA :=
        (hμ_supp.integrable_continuous hcont).restrict.smul_measure
          (ENNReal.inv_ne_top.mpr hA_pos.ne')
      simpa [probReal_univ] using integral_mono_ae (integrable_const _) hintA hae
    linarith

/-- Differentiable `$d_\infty$`-local Euler–Lagrange condition on `\cP_c^{ss}(\mathbb{R}^n)`:
for `1 < β < α` and `[NeZero n]`, `fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0`
at every `x ∈ μ.support`. -/
theorem IsWInftyLocalMinimizer.fderiv_potentialConv_eq_zero_of_isSphericallySymmetric {n : ℕ}
    [NeZero n] {α β : ℝ} (hβ : 1 < β) (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsWInftyLocalMinimizer (interactionKernel α β)
      {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν} μ) :
    ∀ x ∈ μ.support, fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0 :=
  fun x hx ↦
    (hmin.isLocalMin_potentialConv_of_isSphericallySymmetric
      (zero_lt_one.trans hβ) hβα x hx).fderiv_eq_zero

/-- Almost-everywhere `$d_\infty$`-local Euler–Lagrange condition on
`\cP_c^{ss}(\mathbb{R}^n)`. -/
theorem IsWInftyLocalMinimizer.ae_fderiv_potentialConv_eq_zero_of_isSphericallySymmetric {n : ℕ}
    [NeZero n] {α β : ℝ} (hβ : 1 < β) (hβα : β < α) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hmin : IsWInftyLocalMinimizer (interactionKernel α β)
      {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν} μ) :
    ∀ᵐ x ∂μ, fderiv ℝ (potentialConv (interactionKernel α β) μ) x = 0 :=
  have : IsProbabilityMeasure μ := hmin.mem.2.isProbabilityMeasure
  (ae_iff.mpr Measure.measure_compl_support).mono
    (hmin.fderiv_potentialConv_eq_zero_of_isSphericallySymmetric hβ hβα)

end WInftyEulerLagrange

/-! ### Section 3: `[Nontrivial]` non-vacuity and sharpness witnesses on `(Fin 2)` -/

section Witnesses

/-- Positive witness for `(n, α, β) = (2, 3, 2)`: existence of a centered global minimizer
supported in `closedBall 0 (zeroRadius 3 2)` satisfying the global and differentiable
Euler–Lagrange conditions. -/
theorem exists_centered_isGlobalMinimizer_three_two_fin_two :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      IsGlobalMinimizer (interactionKernel (n := 2) 3 2) {ν | IsProbabilityMeasure ν} μ ∧
        IsCentered μ ∧ HasCompactSupportMeasure μ ∧
        μ.support ⊆ closedBall 0 (zeroRadius 3 2) ∧
        μ {x | IsMinOn (potentialConv (interactionKernel 3 2) μ) Set.univ x} = 1 ∧
        ∀ x ∈ μ.support, fderiv ℝ (potentialConv (interactionKernel 3 2) μ) x = 0 := by
  obtain ⟨μ, hmin, hc, hsupp, hball, hEL⟩ :=
    exists_centered_isGlobalMinimizer_interactionKernel (n := 2) (α := 3) (β := 2)
      (by norm_num) (by norm_num)
  refine ⟨μ, hmin, hc, hsupp, hball, hEL, fun x hx ↦ ?_⟩
  have hloc : IsLocalMin (potentialConv (interactionKernel (n := 2) 3 2) μ) x :=
    Filter.Eventually.of_forall fun y ↦ hmin.isMinOn_potentialConv (by norm_num) (by norm_num)
      x hx (mem_univ y)
  exact hloc.fderiv_eq_zero

/-- Negative witness: `0` is not a local minimum of
`potentialConv (interactionKernel (n := 2) 3 2) (Measure.dirac 0)`. -/
theorem not_isLocalMin_potentialConv_dirac_zero_three_two_fin_two :
    ¬ IsLocalMin (potentialConv (interactionKernel (n := 2) 3 2) (Measure.dirac 0)) 0 := by
  intro hloc
  rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem] at hloc
  obtain ⟨U, hU, hle⟩ := hloc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let t : ℝ := min (1 / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hε)
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hmem : t • e₀ ∈ U := by
    apply hball
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀, mul_one]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  have h0 := hle (t • e₀) hmem
  have hval : ∀ z : EuclideanSpace ℝ (Fin 2),
      potentialConv (interactionKernel (n := 2) 3 2) (Measure.dirac 0) z =
        ‖z‖ ^ (3 : ℝ) / 3 - ‖z‖ ^ (2 : ℝ) / 2 := fun z ↦ by
    rw [potentialConv_apply, integral_dirac]
    simp [interactionKernel_apply, powerKernel_apply]
  simp only [hval, norm_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0),
    Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), zero_div, sub_zero, norm_smul,
    Real.norm_of_nonneg ht_pos.le, he₀, mul_one] at h0
  norm_cast at h0
  nlinarith [sq_pos_of_pos ht_pos]

private lemma zero_mem_support_dirac_zero {n : ℕ} :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))).support :=
  (Measure.mem_support_iff_forall 0).mpr fun _ hU ↦ by
    obtain ⟨V, hVU, hVo, hV0⟩ := _root_.mem_nhds_iff.mp hU
    exact lt_of_lt_of_le one_pos ((by
      rw [Measure.dirac_apply' _ hVo.measurableSet, Set.indicator_of_mem hV0, Pi.one_apply] :
      (1 : ℝ≥0∞) ≤ Measure.dirac 0 V).trans (measure_mono hVU))

/-- Negative witness: `Measure.dirac 0` is not a `$d_\infty$`-local minimizer on
`\cP_c(\mathbb{R}^2)` for `(α, β) = (3, 2)`. -/
theorem not_isWInftyLocalMinimizer_dirac_zero_three_two_fin_two :
    ¬ IsWInftyLocalMinimizer (interactionKernel (n := 2) 3 2) {ν | HasCompactSupportMeasure ν}
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) := fun hmin ↦
  not_isLocalMin_potentialConv_dirac_zero_three_two_fin_two
    (hmin.isLocalMin_potentialConv (by norm_num) (by norm_num) 0 zero_mem_support_dirac_zero)

/-- Negative witness: `Measure.dirac 0` is not a `$d_\infty$`-local minimizer on
`\cP_c^{ss}(\mathbb{R}^2)` for `(α, β) = (3, 2)`. -/
theorem not_isWInftyLocalMinimizer_ss_dirac_zero_three_two_fin_two :
    ¬ IsWInftyLocalMinimizer (interactionKernel (n := 2) 3 2)
      {ν | IsSphericallySymmetric ν ∧ HasCompactSupportMeasure ν}
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) := fun hmin ↦
  not_isLocalMin_potentialConv_dirac_zero_three_two_fin_two
    (hmin.isLocalMin_potentialConv_of_isSphericallySymmetric (by norm_num) (by norm_num) 0
      zero_mem_support_dirac_zero)

/-- Negative witness: `Measure.dirac 0` is not a global minimizer over probability measures on
`\mathbb{R}^2` for `(α, β) = (3, 2)`. -/
theorem not_isGlobalMinimizer_dirac_zero_three_two_fin_two :
    ¬ IsGlobalMinimizer (interactionKernel (n := 2) 3 2) {ν | IsProbabilityMeasure ν}
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) := fun hmin ↦
  not_isWInftyLocalMinimizer_dirac_zero_three_two_fin_two
    ((IsGlobalMinimizer.mono (S := {ν | IsProbabilityMeasure ν})
      (S' := {ν | HasCompactSupportMeasure ν}) (fun _ h ↦ h.isProbabilityMeasure) hmin
      (hasCompactSupportMeasure_dirac 0)).isWInftyLocalMinimizer)

end Witnesses

end Papers.arxiv_2107_11718
