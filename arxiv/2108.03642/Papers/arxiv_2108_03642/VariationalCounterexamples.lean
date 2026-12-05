module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Toader, Jerome Boulanger, Yury
   Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan, "Image
   reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise",
   arXiv:2108.03642 (v1), https://arxiv.org/abs/2108.03642. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03642.ConvergenceRates

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2108_03642.OscillatoryKernelEstimates

/-!
# Variational Convergence-Rate and Discrepancy-Principle Counterexamples

This module provides explicit genuine-carrier counterexamples on the centered cube
`Ω = rectDomain (1 / 2) (1 / 2) (1 / 2) = (-1 / 4, 1 / 4)³` (`p = 5 / 4 ∈ (1, 3 / 2)`) under
standard Lean axioms:

1. **Errata Counterexample 3a — Theorem 8 failure of one-sided `α = O(σ_G + √γ)`**
   (`exists_apriori_bigO_not_bregman_bigO_on_rectDomain`): nonnegative compactly supported symmetric
   PSFs `l, h` (`l` smooth, `h` continuous, `constOneLp ∉ ker L`), constant ground truth `u_dag`
   satisfying `IsTVMinimizingSolution` and `SatisfiesSourceCondition`, and vanishing mixed-noise
   schedules with `α_seq =O (σ_seq + √γ_seq)` such that every sequence of regularised minimisers
   `u_seq` fails Bregman `O(σ_seq + √γ_seq)`.
2. **Errata Counterexample 3b — Theorem 9 unboundedness of `discrepancySet`**
   (`discrepancySet_eq_Ioi_and_not_bddAbove_of_const_ground_truth`,
   `exists_const_ground_truth_discrepancySet_not_bddAbove_on_rectDomain`): for a constant ground
   truth `u_dag = c₀ • constOneLp Ω hbdd p` with `L u_dag = f_bar ∈ l1ProbSimplex Ω`, every
   `α > 0` belongs to `discrepancySet Ω p L f τ δ`, so `discrepancySet = Set.Ioi 0` and
   `¬ BddAbove (discrepancySet ...)`, together with an explicit smooth kernel and simplex
   realization.

## Main declarations

* `Papers.arxiv_2108_03642.discrepancySet_eq_Ioi_and_not_bddAbove_of_const_ground_truth`
* `Papers.arxiv_2108_03642.exists_const_ground_truth_discrepancySet_not_bddAbove_on_rectDomain`
* `Papers.arxiv_2108_03642.exists_apriori_bigO_not_bregman_bigO_on_rectDomain`

## Source correspondence

* `arXiv:2108.03642v1`, Section 3.2 (``): a priori parameter choice convergence
  rate theorem (Theorem 8) and discrepancy principle theorem (Theorem 9, ``).

## Formalization Notes

* `exists_apriori_bigO_not_bregman_bigO_on_rectDomain` establishes that stating only the upper
  bound `α(σ_G, γ) = O(σ_G + √γ)` in the a priori theorem fails Bregman convergence at rate
  `O(σ_G + √γ)` when `α` decays faster than `δ = σ_G² / 2 + γ` (the sharp two-sided linear rate
  is proved in `ConvergenceRates`).
* `discrepancySet_eq_Ioi_and_not_bddAbove_of_const_ground_truth` and
  `exists_const_ground_truth_discrepancySet_not_bddAbove_on_rectDomain` establish that the
  discrepancy principle theorem omits the non-constancy hypothesis `0 < TV(u†)` required for
  `discrepancySet` to be bounded above (proved under `0 < TV(u†)` in `ConvergenceRates`).
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace Asymptotics
open scoped ENNReal NNReal Topology

private lemma adjointL1Linfty_zero_apply {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (u : LpSpace Ω p) :
    adjointL1Linfty Ω p L 0 u = 0 := by
  rw [adjointL1Linfty_apply]
  refine integral_eq_zero_of_ae
    ((Lp.coeFn_zero ℝ ∞ (volume.restrict (Ω : Set Space3))).mono fun q hq ↦ ?_)
  dsimp only
  rw [hq, Pi.zero_apply, zero_mul]

private lemma five_fourths_lt_three_halves : (5 / 4 : ℝ≥0∞) < 3 / 2 := by
  rw [ENNReal.div_lt_iff (Or.inr (by simp)) (Or.inl (by simp))]
  have h6 : (6 : ℝ≥0∞) = (3 / 2 : ℝ≥0∞) * 4 := by
    have h := congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞))
      (by norm_num : ((3 / 2 : ℝ≥0) * 4 : ℝ≥0) = 6)
    simpa [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)] using h.symm
  exact h6 ▸ (by norm_num : (5 : ℝ≥0∞) < 6)

private lemma rectDomain_half_geom :
    (rectDomain (1 / 2 : ℝ) (1 / 2) (1 / 2) : Set Space3).Nonempty ∧
      Bornology.IsBounded (rectDomain (1 / 2 : ℝ) (1 / 2) (1 / 2) : Set Space3) ∧
      IsPreconnected (rectDomain (1 / 2 : ℝ) (1 / 2) (1 / 2) : Set Space3) ∧
      (rectDomain (1 / 2 : ℝ) (1 / 2) (1 / 2) : Set Space3).IsLipschitzDomain Space2 :=
  ⟨rectDomain_nonempty (by norm_num) (by norm_num) (by norm_num),
    isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2),
    isPreconnected_rectDomain (1 / 2) (1 / 2) (1 / 2),
    isLipschitzDomain_rectDomain (1 / 2) (1 / 2) (1 / 2)⟩

/-! ### 1. Errata Counterexample 3b: Theorem 9 Unboundedness of `discrepancySet` -/

/-- **Errata Counterexample 3b (Theorem 9 unboundedness of `discrepancySet` for constant ground
truth)**: on `Ω = rectDomain (1 / 2) (1 / 2) (1 / 2)` with `p = 5 / 4 ∈ (1, 3 / 2)` and any
light-sheet operator `L = lightSheetCLM Ω hbdd p l h` built from nonnegative bounded measurable
kernels (`constOneLp ∉ ker L`), if the ground truth `u_dag = c₀ • constOneLp Ω hbdd p` is
constant and `L u_dag = f_bar ∈ l1ProbSimplex Ω`, then for ANY `τ > 1`, `δ > 0`, and noisy data
`f : LpSpace Ω 2` satisfying `infConvFidelity Ω f_bar f ≤ (δ : EReal)`, EVERY `α > 0` belongs to
`discrepancySet Ω p L f τ δ`, so `discrepancySet Ω p L f τ δ = Set.Ioi 0` and
`¬ BddAbove (discrepancySet Ω p L f τ δ)`. -/
theorem discrepancySet_eq_Ioi_and_not_bddAbove_of_const_ground_truth
    (l h : Space3 → ℝ) (hl_meas : Measurable l) (hh_meas : Measurable h)
    (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂)
    (hl_nn : ∀ x, 0 ≤ l x) (hh_nn : ∀ x, 0 ≤ h x) :
    let Ω : Opens Space3 := rectDomain (1 / 2) (1 / 2) (1 / 2)
    let hbdd : Bornology.IsBounded (Ω : Set Space3) := isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)
    let p : ℝ≥0∞ := 5 / 4
    let _instP : Fact (1 ≤ p) := ⟨by simp [p, ENNReal.le_div_iff_mul_le]; norm_num⟩
    let L : LpSpace Ω p →L[ℝ] LpSpace Ω 1 :=
      lightSheetCLM Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd
    constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap →
      ∀ (c₀ : ℝ) (f_bar : LpSpace Ω 1) (f : LpSpace Ω 2) (τ δ : ℝ),
        let u_dag : LpSpace Ω p := c₀ • constOneLp Ω hbdd p
        L u_dag = f_bar → f_bar ∈ l1ProbSimplex Ω → 1 < τ → 0 < δ →
          infConvFidelity Ω f_bar f ≤ (δ : EReal) →
          discrepancySet Ω p L f τ δ = Set.Ioi 0 ∧ ¬ BddAbove (discrepancySet Ω p L f τ δ) := by
  intro Ω hbdd p _instP L hker c₀ f_bar f τ δ u_dag hLu hfbar hτ hδ hfid_le
  have hc₀_nonneg : 0 ≤ c₀ := by
    have hL1_cone : L (constOneLp Ω hbdd p) ∈ lpNonnegCone Ω 1 :=
      lightSheetCLM_mem_lpNonnegCone Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd hl_nn hh_nn
        (constOneLp_mem_lpNonnegCone Ω hbdd p)
    have hL1_pos : 0 < ∫ x in (Ω : Set Space3), (L (constOneLp Ω hbdd p) : Space3 → ℝ) x := by
      have hm : ∫ x in (Ω : Set Space3), (L (constOneLp Ω hbdd p) : Space3 → ℝ) x =
          ‖L (constOneLp Ω hbdd p)‖ := by
        rw [MeasureTheory.L1.norm_eq_integral_norm]; symm
        exact integral_congr_ae ((mem_lpNonnegCone_iff.mp hL1_cone).mono fun x hx ↦
          Real.norm_of_nonneg hx)
      exact hm ▸ norm_pos_iff.mpr fun h0 ↦ hker (LinearMap.mem_ker.mpr h0)
    have hae : (f_bar : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
        fun x ↦ c₀ * (L (constOneLp Ω hbdd p) : Space3 → ℝ) x := by
      rw [← hLu]
      filter_upwards [Lp.coeFn_smul c₀ (L (constOneLp Ω hbdd p))] with x hx
      simpa [u_dag, map_smul, smul_eq_mul] using hx
    have hmul1 : c₀ * ∫ x in (Ω : Set Space3), (L (constOneLp Ω hbdd p) : Space3 → ℝ) x = 1 := by
      rw [← integral_const_mul, ← integral_congr_ae hae]
      exact (mem_l1ProbSimplex_iff.mp hfbar).2
    nlinarith
  have hdag_cone : u_dag ∈ lpNonnegCone Ω p := mem_lpNonnegCone_iff.mpr
    (by filter_upwards [Lp.coeFn_smul c₀ (constOneLp Ω hbdd p),
          mem_lpNonnegCone_iff.mp (constOneLp_mem_lpNonnegCone Ω hbdd p)] with x hsm h1
        rw [hsm, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc₀_nonneg h1)
  have hdag_tv0 : tvExtended Ω p u_dag = 0 := by
    dsimp [u_dag]; rw [tvExtended_smul_of_nonneg hc₀_nonneg, tvExtended_constOneLp, mul_zero]
  rcases rectDomain_half_geom with ⟨hne, _, hconn, hlip⟩
  exact discrepancySet_eq_Ioi_of_tvExtended_eq_zero hne hbdd hconn hlip five_fourths_lt_three_halves
    hτ.le hδ.le hker hdag_cone hdag_tv0 (hLu.symm ▸ hfid_le)

/-- **Concrete joint realization of Errata Counterexample 3b**: on
`Ω = rectDomain (1 / 2) (1 / 2) (1 / 2)` with `p = 5 / 4 ∈ (1, 3 / 2)`, smooth nonnegative
compactly supported symmetric kernels `l, h` (`constOneLp ∉ ker L`), a constant ground truth
`u_dag = c₀ • constOneLp Ω hbdd p` (`IsTVMinimizingSolution Ω p L f_bar u_dag`,
`SatisfiesSourceCondition Ω p L u_dag 0`), and `f ∈ l2ProbSimplex Ω` satisfy for every `τ > 1`
and `δ > 0`: `infConvFidelity Ω f_bar f ≤ δ`, `discrepancySet Ω p L f τ δ = Set.Ioi 0`, and
`¬ BddAbove (discrepancySet Ω p L f τ δ)`. -/
theorem exists_const_ground_truth_discrepancySet_not_bddAbove_on_rectDomain :
    let Ω : Opens Space3 := rectDomain (1 / 2) (1 / 2) (1 / 2)
    let hbdd : Bornology.IsBounded (Ω : Set Space3) := isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)
    let p : ℝ≥0∞ := 5 / 4
    let _instP : Fact (1 ≤ p) := ⟨by simp [p, ENNReal.le_div_iff_mul_le]; norm_num⟩
    ∃ (l h : Space3 → ℝ) (hl_cd : ContDiff ℝ (⊤ : ℕ∞) l) (hh_cd : ContDiff ℝ (⊤ : ℕ∞) h)
      (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂),
      HasCompactSupport l ∧ HasCompactSupport h ∧ (∀ x, 0 ≤ l x) ∧ (∀ x, 0 ≤ h x) ∧
      (Function.support l ∩ Function.support h).Nonempty ∧
      let L : LpSpace Ω p →L[ℝ] LpSpace Ω 1 :=
        lightSheetCLM Ω hbdd p l h hl_cd.continuous.measurable hh_cd.continuous.measurable
          hl_bdd hh_bdd
      constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap ∧
      ∃ (c₀ : ℝ) (f_bar : LpSpace Ω 1) (f : LpSpace Ω 2),
        0 < c₀ ∧ L (c₀ • constOneLp Ω hbdd p) = f_bar ∧ f_bar ∈ l1ProbSimplex Ω ∧
        f ∈ l2ProbSimplex Ω ∧
        IsTVMinimizingSolution Ω p L f_bar (c₀ • constOneLp Ω hbdd p) ∧
        SatisfiesSourceCondition Ω p L (c₀ • constOneLp Ω hbdd p) 0 ∧
        ∀ {τ δ : ℝ}, 1 < τ → 0 < δ →
          infConvFidelity Ω f_bar f ≤ (δ : EReal) ∧
          discrepancySet Ω p L f τ δ = Set.Ioi 0 ∧ ¬ BddAbove (discrepancySet Ω p L f τ δ) := by
  intro Ω hbdd p _instP
  let L : LpSpace Ω p →L[ℝ] LpSpace Ω 1 :=
    lightSheetCLM Ω hbdd p sec1L sec1H sec1L_props.1.continuous.measurable
      sec1H_props.1.continuous.measurable sec1L_props.2.2.2.1 sec1H_props.2.2.2.1
  let L2 : LpSpace Ω p →L[ℝ] LpSpace Ω 2 :=
    lightSheetCLM_L2 Ω hbdd p sec1L sec1H sec1L_props.1.continuous.measurable
      sec1H_props.1.continuous.measurable sec1L_props.2.2.2.1 sec1H_props.2.2.2.1
  have hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap :=
    (constOneLp_notMem_ker_of_pos_at_zero Ω hbdd p sec1L sec1H sec1L_props.1.continuous
      sec1H_props.1.continuous sec1L_props.2.2.2.1 sec1H_props.2.2.2.1 sec1L_props.2.2.1
      sec1H_props.2.2.1 (by rw [SetLike.mem_coe, mem_rectDomain_iff]; simp; norm_num)
      (by linarith [sec1L_props.2.2.2.2.1]) (by linarith [sec1H_props.2.2.2.2.1])).2
  have hpos : ∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1 := fun _ hu ↦
    lightSheetCLM_mem_lpNonnegCone Ω hbdd p sec1L sec1H sec1L_props.1.continuous.measurable
      sec1H_props.1.continuous.measurable sec1L_props.2.2.2.1 sec1H_props.2.2.2.1
      sec1L_props.2.2.1 sec1H_props.2.2.1 hu
  obtain ⟨c₀, hc₀_pos, hc₀_cone, -, hLc₀_simp, -⟩ :=
    exists_feasible_const_of_mapsTo_lpNonnegCone hbdd L hker hpos
  let u_dag : LpSpace Ω p := c₀ • constOneLp Ω hbdd p
  let f_bar : LpSpace Ω 1 := L u_dag
  let f : LpSpace Ω 2 := L2 u_dag
  have hf_l2ToL1 : l2ToL1 Ω f = f_bar := by
    apply Lp.ext
    exact (l2ToL1_coeFn hbdd.measure_lt_top f).trans
      ((coeFn_lightSheetCLM_L2 Ω hbdd p sec1L sec1H sec1L_props.1.continuous.measurable
        sec1H_props.1.continuous.measurable sec1L_props.2.2.2.1 sec1H_props.2.2.2.1 u_dag).trans
        (coeFn_lightSheetCLM Ω hbdd p sec1L sec1H sec1L_props.1.continuous.measurable
          sec1H_props.1.continuous.measurable sec1L_props.2.2.2.1
          sec1H_props.2.2.2.1 u_dag).symm)
  have hf_simp : f ∈ l2ProbSimplex Ω :=
    (l2ToL1_mem_l1ProbSimplex_iff hbdd.measure_lt_top).mp (hf_l2ToL1.symm ▸ hLc₀_simp)
  have hdag_tv0 : tvExtended Ω p u_dag = 0 := by
    dsimp [u_dag]; rw [tvExtended_smul_of_nonneg hc₀_pos.le, tvExtended_constOneLp, mul_zero]
  have hdag_min : IsTVMinimizingSolution Ω p L f_bar u_dag :=
    isTVMinimizingSolution_iff.mpr ⟨hc₀_cone, hdag_tv0 ▸ EReal.zero_ne_top, rfl,
      fun u _ _ ↦ hdag_tv0.symm ▸ tvExtended_nonneg Ω p u⟩
  have hdag_sc : SatisfiesSourceCondition Ω p L u_dag 0 := by
    rw [satisfiesSourceCondition_iff, TauCeti.mem_subdifferential_iff]
    refine ⟨tvExtended_ne_bot Ω p u_dag, hdag_tv0 ▸ EReal.zero_ne_top, fun u' ↦ ?_⟩
    rw [dualPairing_apply, adjointL1Linfty_zero_apply L _, hdag_tv0, zero_add]
    exact tvExtended_nonneg Ω p u'
  have hfid0 : infConvFidelity Ω f_bar f = 0 :=
    (infConvFidelity_eq_zero_iff (Ω.isOpen.measure_pos volume
      (rectDomain_nonempty (by norm_num) (by norm_num) (by norm_num)))
      hbdd.measure_lt_top hf_simp).mpr hf_l2ToL1.symm
  refine ⟨sec1L, sec1H, sec1L_props.1, sec1H_props.1, sec1L_props.2.2.2.1, sec1H_props.2.2.2.1,
    sec1L_props.2.1, sec1H_props.2.1, sec1L_props.2.2.1, sec1H_props.2.2.1,
    ⟨0, by simp [Function.mem_support, sec1L_props.2.2.2.2.1, sec1H_props.2.2.2.2.1]⟩,
    hker, c₀, f_bar, f, hc₀_pos, rfl, hLc₀_simp, hf_simp, hdag_min, hdag_sc,
    fun {τ} {δ} hτ hδ ↦ ?_⟩
  have hfid_le : infConvFidelity Ω f_bar f ≤ (δ : EReal) :=
    hfid0 ▸ EReal.coe_nonneg.mpr hδ.le
  obtain ⟨hset, hnb⟩ := discrepancySet_eq_Ioi_and_not_bddAbove_of_const_ground_truth sec1L sec1H
    sec1L_props.1.continuous.measurable sec1H_props.1.continuous.measurable
    sec1L_props.2.2.2.1 sec1H_props.2.2.2.1 sec1L_props.2.2.1 sec1H_props.2.2.1
    hker c₀ f_bar f τ δ rfl hLc₀_simp hτ hδ hfid_le
  exact ⟨hfid_le, hset, hnb⟩

/-! ### 2. Errata Counterexample 3a: Theorem 8 One-Sided `α = O(σ_G + √γ)` Failure -/

/-- **Errata Counterexample 3a (Theorem 8 failure of one-sided `α = O(σ_G + √γ)`)**: on
`Ω = rectDomain (1 / 2) (1 / 2) (1 / 2)` with `p = 5 / 4 ∈ (1, 3 / 2)`, there exist nonnegative
compactly supported symmetric kernels `l, h : Space3 → ℝ` (`l` smooth, `h` continuous,
`constOneLp ∉ ker L`, `L` maps `lpNonnegCone` into `lpNonnegCone`), a TV-minimising ground truth
`u_dag ∈ lpNonnegCone Ω p` with `L u_dag = f_bar ∈ l1ProbSimplex Ω` and source multiplier
`μ_dag : LpSpace Ω ∞` (`SatisfiesSourceCondition Ω p L u_dag μ_dag`), and vanishing mixed-noise
sequences `σ_seq, γ_seq, α_seq > 0` and noisy data `f_seq = z_seq + w_seq ∈ l2ProbSimplex Ω`
satisfying `klDivergence Ω (z_seq n) f_bar ≤ γ_seq n`, `‖w_seq n‖ ≤ σ_seq n`,
`infConvFidelity Ω f_bar (f_seq n) ≤ σ_seq n ^ 2 / 2 + γ_seq n`, and the paper's one-sided
a priori condition `α_seq =O[atTop] (fun n ↦ σ_seq n + Real.sqrt (γ_seq n))`, such that a
minimiser exists at every `n` yet NO sequence of regularised minimisers `u_seq n` satisfies
`(fun n ↦ (genBregmanDist (tvExtended Ω p) (adjointL1Linfty Ω p L μ_dag) (u_seq n) u_dag).toReal)
=O[atTop] (fun n ↦ σ_seq n + Real.sqrt (γ_seq n))`. -/
theorem exists_apriori_bigO_not_bregman_bigO_on_rectDomain :
    let Ω : Opens Space3 := rectDomain (1 / 2) (1 / 2) (1 / 2)
    let hbdd : Bornology.IsBounded (Ω : Set Space3) := isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)
    let p : ℝ≥0∞ := 5 / 4
    let _instP : Fact (1 ≤ p) := ⟨by simp [p, ENNReal.le_div_iff_mul_le]; norm_num⟩
    ∃ (l h : Space3 → ℝ) (hl_cd : ContDiff ℝ (⊤ : ℕ∞) l) (hh_cont : Continuous h)
      (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂),
      HasCompactSupport l ∧ HasCompactSupport h ∧ (∀ x, 0 ≤ l x) ∧ (∀ x, 0 ≤ h x) ∧
      (∀ x y z, l (mkSpace3 (-x) y (-z)) = l (mkSpace3 x y z)) ∧
      (∀ x y z, h (mkSpace3 (-x) (-y) (-z)) = h (mkSpace3 x y z)) ∧
      (Function.support l ∩ Function.support h).Nonempty ∧
      let L : LpSpace Ω p →L[ℝ] LpSpace Ω 1 :=
        lightSheetCLM Ω hbdd p l h hl_cd.continuous.measurable hh_cont.measurable hl_bdd hh_bdd
      constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap ∧
      (∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1) ∧
      ∃ (f_bar : LpSpace Ω 1) (u_dag : LpSpace Ω p) (μ_dag : LpSpace Ω ∞),
        f_bar ∈ l1ProbSimplex Ω ∧ IsTVMinimizingSolution Ω p L f_bar u_dag ∧
        SatisfiesSourceCondition Ω p L u_dag μ_dag ∧
        ∃ (σ_seq γ_seq α_seq : ℕ → ℝ) (f_seq z_seq w_seq : ℕ → LpSpace Ω 2),
          (∀ n, 0 < σ_seq n) ∧ (∀ n, 0 < γ_seq n) ∧ (∀ n, 0 < α_seq n) ∧
          Tendsto σ_seq atTop (𝓝 0) ∧ Tendsto γ_seq atTop (𝓝 0) ∧
          α_seq =O[atTop] (fun n ↦ σ_seq n + Real.sqrt (γ_seq n)) ∧
          (∀ n, z_seq n ∈ l2ProbSimplex Ω ∧ f_seq n ∈ l2ProbSimplex Ω ∧
            f_seq n = z_seq n + w_seq n ∧
            klDivergence Ω (z_seq n) f_bar ≤ (γ_seq n : EReal) ∧
            ‖w_seq n‖ ≤ σ_seq n ∧
            infConvFidelity Ω f_bar (f_seq n) ≤
              ((σ_seq n ^ 2 / 2 + γ_seq n : ℝ) : EReal)) ∧
          (∀ n, ∃ u_n, IsVarRegMinimizer Ω p L (f_seq n) (α_seq n) u_n) ∧
          ∀ (u_seq : ℕ → LpSpace Ω p),
            (∀ n, IsVarRegMinimizer Ω p L (f_seq n) (α_seq n) (u_seq n)) →
            ¬ ((fun n ↦ (genBregmanDist (tvExtended Ω p)
                  (adjointL1Linfty Ω p L μ_dag) (u_seq n) u_dag).toReal) =O[atTop]
                (fun n ↦ σ_seq n + Real.sqrt (γ_seq n))) := by
  intro Ω hbdd p _instP
  rcases rectDomain_half_geom with ⟨hne, _, hconn, hlip⟩
  have hvol_pos : 0 < volume (Ω : Set Space3) := Ω.isOpen.measure_pos volume hne
  have hvol_fin : volume (Ω : Set Space3) < ∞ := hbdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) :=
    isFiniteMeasure_restrict_of_isBounded hbdd
  let L : LpSpace Ω p →L[ℝ] LpSpace Ω 1 :=
    lightSheetCLM Ω hbdd p thm8L thm8H thm8L_props.1.continuous.measurable
      thm8H_props.1.measurable thm8L_props.2.2.2.1 thm8H_props.2.2.2.1
  let L2 : LpSpace Ω p →L[ℝ] LpSpace Ω 2 :=
    lightSheetCLM_L2 Ω hbdd p thm8L thm8H thm8L_props.1.continuous.measurable
      thm8H_props.1.measurable thm8L_props.2.2.2.1 thm8H_props.2.2.2.1
  have hl2_eq_L : ∀ u : LpSpace Ω p, l2ToL1 Ω (L2 u) = L u := fun u ↦ Lp.ext
    ((l2ToL1_coeFn hvol_fin (L2 u)).trans
      ((coeFn_lightSheetCLM_L2 Ω hbdd p thm8L thm8H thm8L_props.1.continuous.measurable
        thm8H_props.1.measurable thm8L_props.2.2.2.1 thm8H_props.2.2.2.1 u).trans
        (coeFn_lightSheetCLM Ω hbdd p thm8L thm8H thm8L_props.1.continuous.measurable
          thm8H_props.1.measurable thm8L_props.2.2.2.1 thm8H_props.2.2.2.1 u).symm))
  have hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap :=
    (constOneLp_notMem_ker_of_pos_at_zero Ω hbdd p thm8L thm8H thm8L_props.1.continuous
      thm8H_props.1 thm8L_props.2.2.2.1 thm8H_props.2.2.2.1 thm8L_props.2.2.1
      thm8H_props.2.2.1 (by rw [SetLike.mem_coe, mem_rectDomain_iff]; simp; norm_num)
      (by linarith [thm8L_props.2.2.2.2.1]) (by linarith [thm8H_props.2.2.2.2.1])).2
  have hpos : ∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1 := fun _ hu ↦
    lightSheetCLM_mem_lpNonnegCone Ω hbdd p thm8L thm8H thm8L_props.1.continuous.measurable
      thm8H_props.1.measurable thm8L_props.2.2.2.1 thm8H_props.2.2.2.1
      thm8L_props.2.2.1 thm8H_props.2.2.1 hu
  obtain ⟨c₀, hc₀_pos, hc₀_cone, -, hLc₀_simp, -⟩ :=
    exists_feasible_const_of_mapsTo_lpNonnegCone hbdd L hker hpos
  let u_dag : LpSpace Ω p := c₀ • constOneLp Ω hbdd p
  let f_bar : LpSpace Ω 1 := L u_dag
  let f_bar_L2 : LpSpace Ω 2 := L2 u_dag
  have hf_bar_l2ToL1 : l2ToL1 Ω f_bar_L2 = f_bar := hl2_eq_L u_dag
  have hf_bar_L2_simp : f_bar_L2 ∈ l2ProbSimplex Ω :=
    (l2ToL1_mem_l1ProbSimplex_iff hvol_fin).mp (hf_bar_l2ToL1.symm ▸ hLc₀_simp)
  have hdag_tv0 : tvExtended Ω p u_dag = 0 := by
    dsimp [u_dag]; rw [tvExtended_smul_of_nonneg hc₀_pos.le, tvExtended_constOneLp, mul_zero]
  have hdag_min : IsTVMinimizingSolution Ω p L f_bar u_dag :=
    isTVMinimizingSolution_iff.mpr ⟨hc₀_cone, hdag_tv0 ▸ EReal.zero_ne_top, rfl,
      fun u _ _ ↦ hdag_tv0.symm ▸ tvExtended_nonneg Ω p u⟩
  have hdag_sc : SatisfiesSourceCondition Ω p L u_dag 0 := by
    rw [satisfiesSourceCondition_iff, TauCeti.mem_subdifferential_iff]
    refine ⟨tvExtended_ne_bot Ω p u_dag, hdag_tv0 ▸ EReal.zero_ne_top, fun u' ↦ ?_⟩
    rw [dualPairing_apply, adjointL1Linfty_zero_apply L _, hdag_tv0, zero_add]
    exact tvExtended_nonneg Ω p u'
  obtain ⟨ML1, ML2, hML1_nn, hML2_nn, hML1, hML2⟩ := bump_deriv_bounds thm8LBump
  obtain ⟨ME1, ME2, hME1_nn, hME2_nn, hME1, hME2⟩ := bump_deriv_bounds thm8EtaSmallBump
  let CL_pt : ℝ := (c₀ / 8) * (2 * (2 * (32 * 1 + ML1) + (1 / 32) * (64 * ML1 + ML2))) /
      (2 * Real.pi) ^ 2 + 1
  have hCL_pt_pos : 0 < CL_pt := by dsimp [CL_pt]; positivity
  let C_sigma : ℝ := CL_pt / Real.sqrt 8 + 1
  have hC_sigma_pos : 0 < C_sigma := by dsimp [C_sigma]; positivity
  let σ_seq : ℕ → ℝ := fun n ↦ C_sigma / (thm8K n : ℝ) ^ 2
  let γ_seq : ℕ → ℝ := fun n ↦ σ_seq n ^ 2
  let α_seq : ℕ → ℝ := fun n ↦ 1 / (thm8K n : ℝ) ^ 6
  have hK_ge1 : ∀ n : ℕ, (1 : ℝ) ≤ (thm8K n : ℝ) := fun n ↦ by
    rw [thm8K_def]; norm_cast; omega
  have hK_pos : ∀ n : ℕ, (0 : ℝ) < (thm8K n : ℝ) := fun n ↦ lt_of_lt_of_le zero_lt_one (hK_ge1 n)
  have hσ_pos : ∀ n, 0 < σ_seq n := fun n ↦ div_pos hC_sigma_pos (pow_pos (hK_pos n) 2)
  have hγ_pos : ∀ n, 0 < γ_seq n := fun n ↦ pow_pos (hσ_pos n) 2
  have hα_pos : ∀ n, 0 < α_seq n := fun n ↦ div_pos zero_lt_one (pow_pos (hK_pos n) 6)
  have hK_tendsto : Tendsto (fun n : ℕ ↦ (thm8K n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by rw [thm8K_def]; norm_cast; omega) tendsto_natCast_atTop_atTop
  have hσ_lim : Tendsto σ_seq atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((thm8K n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp hK_tendsto)
    simpa [σ_seq, div_eq_mul_inv] using hpow.const_mul C_sigma
  have hγ_lim : Tendsto γ_seq atTop (𝓝 0) := by
    simpa [γ_seq] using hσ_lim.pow 2
  have hα_bigO : α_seq =O[atTop] (fun n ↦ σ_seq n + Real.sqrt (γ_seq n)) := by
    refine isBigO_iff.mpr ⟨1 / (2 * C_sigma), Eventually.of_forall fun n ↦ ?_⟩
    have hk1 := hK_ge1 n
    have hk_le : (thm8K n : ℝ) ^ 2 ≤ (thm8K n : ℝ) ^ 6 :=
      pow_le_pow_right₀ hk1 (by norm_num)
    have hsqrt : Real.sqrt (γ_seq n) = σ_seq n := Real.sqrt_sq (hσ_pos n).le
    rw [Real.norm_of_nonneg (hα_pos n).le,
      Real.norm_of_nonneg (add_nonneg (hσ_pos n).le (Real.sqrt_nonneg _)), hsqrt]
    dsimp [α_seq, σ_seq]
    calc 1 / (thm8K n : ℝ) ^ 6 ≤ 1 / (thm8K n : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (pow_pos (hK_pos n) 2) hk_le
      _ = (1 / (2 * C_sigma)) *
            (C_sigma / (thm8K n : ℝ) ^ 2 + C_sigma / (thm8K n : ℝ) ^ 2) := by
          field_simp [hC_sigma_pos.ne', (hK_pos n).ne']
          ring
  let vFun : ℕ → Space3 → ℝ := fun n s ↦ c₀ * (1 + (1 / 2 : ℝ) * Real.sin (thm8Omega n * s 0))
  have hv_cont : ∀ n, Continuous (vFun n) := fun n ↦ continuous_const.mul (continuous_const.add
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      (PiLp.continuous_apply 2 _ 0)))))
  let v_seq : ℕ → LpSpace Ω p :=
    fun n ↦ (memLp_of_continuous_on_cube (q := p) (F := vFun n) (hv_cont n)).toLp _
  have hv_ae : ∀ n, (v_seq n : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] vFun n :=
    fun n ↦ (memLp_of_continuous_on_cube (q := p) (F := vFun n) (hv_cont n)).coeFn_toLp
  let f_seq : ℕ → LpSpace Ω 2 := fun n ↦ L2 (v_seq n)
  let z_seq : ℕ → LpSpace Ω 2 := fun _ ↦ f_bar_L2
  let w_seq : ℕ → LpSpace Ω 2 := fun n ↦ f_seq n - f_bar_L2
  have hv_cone : ∀ n, v_seq n ∈ lpNonnegCone Ω p := fun n ↦ mem_lpNonnegCone_iff.mpr
    ((hv_ae n).mono fun s hs ↦ by
      rw [hs]; dsimp [vFun]
      exact mul_nonneg hc₀_pos.le
        (by linarith [(abs_le.mp (Real.abs_sin_le_one (thm8Omega n * s 0))).1]))
  have hL_vs : ∀ n, ∀ᵐ q ∂volume.restrict (Ω : Set Space3),
      ((L (v_seq n) - f_bar : LpSpace Ω 1) : Space3 → ℝ) q =
        (c₀ / 8) * ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
          (thm8LBump : ℝ → ℝ) s * hatKernel (q 0 - s) * Real.sin (thm8Omega n * s) := by
    intro n
    have hdiff_ae : ((v_seq n - u_dag : LpSpace Ω p) : Space3 → ℝ)
        =ᵐ[volume.restrict (Ω : Set Space3)] fun s ↦ (c₀ / 2) * Real.sin (thm8Omega n * s 0) := by
      filter_upwards [Lp.coeFn_sub (v_seq n) u_dag, hv_ae n,
        Lp.coeFn_smul c₀ (constOneLp Ω hbdd p), coeFn_constOneLp Ω hbdd p] with s hsub hsv hsm h1
      rw [hsub, Pi.sub_apply, hsv, hsm, Pi.smul_apply, h1, smul_eq_mul, mul_one]
      dsimp [vFun]; ring
    have hprof := lightSheetCLM_thm8_x_profile (v_seq n - u_dag)
      (φ := fun s ↦ (c₀ / 2) * Real.sin (thm8Omega n * s)) hdiff_ae
    rw [map_sub] at hprof
    filter_upwards [hprof] with q hq
    rw [hq]
    have hcm : ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
        (thm8LBump : ℝ → ℝ) s * hatKernel (q 0 - s) * ((c₀ / 2) * Real.sin (thm8Omega n * s)) =
        (c₀ / 2) * ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
          (thm8LBump : ℝ → ℝ) s * hatKernel (q 0 - s) * Real.sin (thm8Omega n * s) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
    rw [hcm]; ring
  have hIsin_odd : ∀ n x,
      (∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
        (thm8LBump : ℝ → ℝ) s * hatKernel (-x - s) * Real.sin (thm8Omega n * s)) =
      -(∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
        (thm8LBump : ℝ → ℝ) s * hatKernel (x - s) * Real.sin (thm8Omega n * s)) := by
    intro n x
    rw [← integral_neg, show (-1 / 4 : ℝ) = -(1 / 4) by norm_num]
    rw [← integral_Ioo_neg_comp (r := 1 / 4)
      (fun s ↦ (thm8LBump : ℝ → ℝ) s * hatKernel (-x - s) * Real.sin (thm8Omega n * s))]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have hB : (thm8LBump : ℝ → ℝ) (-s) = (thm8LBump : ℝ → ℝ) s := thm8LBump.neg s
    have hK : hatKernel (-x - -s) = hatKernel (x - s) := by
      rw [show -x - -s = -(x - s) by ring, hatKernel_neg]
    rw [hB, hK, mul_neg, Real.sin_neg]; ring
  have hf_seq_simp : ∀ n, f_seq n ∈ l2ProbSimplex Ω := by
    intro n
    rw [← l2ToL1_mem_l1ProbSimplex_iff hvol_fin, hl2_eq_L (v_seq n), mem_l1ProbSimplex_iff]
    refine ⟨hpos (v_seq n) (hv_cone n), ?_⟩
    have hae_add : ((L (v_seq n) : LpSpace Ω 1) : Space3 → ℝ)
        =ᵐ[volume.restrict (Ω : Set Space3)]
        fun q ↦ (f_bar : Space3 → ℝ) q + ((L (v_seq n) - f_bar : LpSpace Ω 1) : Space3 → ℝ) q := by
      filter_upwards [Lp.coeFn_add f_bar (L (v_seq n) - f_bar)] with q hq
      have hsum : f_bar + (L (v_seq n) - f_bar) = L (v_seq n) := add_sub_cancel f_bar _
      rw [hsum] at hq; exact hq
    have hint_diff0 :
        ∫ q in (Ω : Set Space3), ((L (v_seq n) - f_bar : LpSpace Ω 1) : Space3 → ℝ) q = 0 := by
      rw [integral_congr_ae (hL_vs n), integral_const_mul,
        integral_cube_x_only (fun x ↦ ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
          (thm8LBump : ℝ → ℝ) s * hatKernel (x - s) * Real.sin (thm8Omega n * s)),
        show (-1 / 4 : ℝ) = -(1 / 4) by norm_num,
        integral_Ioo_neg_symm_eq_zero (fun x ↦ by
          simpa only [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num] using hIsin_odd n x),
        mul_zero, mul_zero]
    rw [integral_congr_ae hae_add, integral_add (L1.integrable_coeFn f_bar)
      (L1.integrable_coeFn (L (v_seq n) - f_bar)), (mem_l1ProbSimplex_iff.mp hLc₀_simp).2,
      hint_diff0, add_zero]
  have hkl_z : ∀ n, klDivergence Ω (z_seq n) f_bar ≤ (γ_seq n : EReal) := fun n ↦ by
    have := isProbabilityMeasure_densityMeasure_of_mem_l1ProbSimplex hLc₀_simp
    dsimp [z_seq]
    rw [klDivergence_of_mem hf_bar_L2_simp hLc₀_simp, ← densityMeasure_l2ToL1 hvol_fin f_bar_L2,
      hf_bar_l2ToL1, InformationTheory.klDiv_self]
    exact EReal.coe_nonneg.mpr (hγ_pos n).le
  have hw_norm : ∀ n, ‖w_seq n‖ ≤ σ_seq n := by
    intro n
    have hw_eq : l2ToL1 Ω (w_seq n) = L (v_seq n) - f_bar := by
      dsimp [w_seq]; rw [map_sub, hl2_eq_L (v_seq n), hl2_eq_L u_dag]
    have hw_ae : (w_seq n : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
        ((L (v_seq n) - f_bar : LpSpace Ω 1) : Space3 → ℝ) := by
      filter_upwards [l2ToL1_coeFn hvol_fin (w_seq n)] with q hq
      rw [← hq, hw_eq]
    have hpt : ∀ᵐ q ∂volume.restrict (Ω : Set Space3),
        |(w_seq n : Space3 → ℝ) q| ≤ CL_pt / (thm8K n : ℝ) ^ 2 := by
      filter_upwards [hw_ae, hL_vs n, ae_restrict_mem Ω.isOpen.measurableSet] with q hq1 hq2 hqΩ
      rw [hq1, hq2, abs_mul, abs_of_nonneg (div_nonneg hc₀_pos.le (by norm_num))]
      change q ∈ rectDomain (1 / 2) (1 / 2) (1 / 2) at hqΩ
      rw [mem_rectDomain_iff, mem_Ioo, show -(1 / 2 : ℝ) / 2 = -1 / 4 by norm_num,
        show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hqΩ
      have hconv' : |∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
          hatKernel (q 0 - s) * ((thm8LBump : ℝ → ℝ) s * Real.sin (thm8Omega n * s))| ≤
          2 * (2 * (32 * 1 + ML1) + (1 / 32) * (64 * ML1 + ML2)) / (thm8Omega n) ^ 2 :=
        abs_conv_hat_sin_le thm8LBump.contDiff
          (fun _ ht ↦ thm8LBump_zero_of_le ht)
          zero_le_one hML1_nn hML2_nn
          (fun t ↦ by rw [abs_of_nonneg (thm8LBump.nonneg' t)]; exact thm8LBump.le_one)
          hML1 hML2 (Ioo_subset_Icc_self hqΩ.1) (thm8Omega_pos n)
      have hcongr_in : ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
          (thm8LBump : ℝ → ℝ) s * hatKernel (q 0 - s) * Real.sin (thm8Omega n * s) =
          ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
            hatKernel (q 0 - s) * ((thm8LBump : ℝ → ℝ) s * Real.sin (thm8Omega n * s)) :=
        setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
      rw [hcongr_in]
      have hm := mul_le_mul_of_nonneg_left hconv'
        (div_nonneg hc₀_pos.le (by norm_num : (0 : ℝ) ≤ 8))
      have hle_pt : (c₀ / 8) * (2 * (2 * (32 * 1 + ML1) + (1 / 32) * (64 * ML1 + ML2)) /
          (thm8Omega n) ^ 2) ≤ CL_pt / (thm8K n : ℝ) ^ 2 := by
        rw [show (thm8Omega n) ^ 2 = (2 * Real.pi) ^ 2 * (thm8K n : ℝ) ^ 2 by
          rw [thm8Omega_def]; ring]
        rw [show c₀ / 8 * (2 * (2 * (32 * 1 + ML1) + 1 / 32 * (64 * ML1 + ML2)) /
            ((2 * Real.pi) ^ 2 * (thm8K n : ℝ) ^ 2)) =
            ((c₀ / 8) * (2 * (2 * (32 * 1 + ML1) + (1 / 32) * (64 * ML1 + ML2))) /
              (2 * Real.pi) ^ 2) / (thm8K n : ℝ) ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by dsimp [CL_pt]; linarith) (sq_nonneg _)
      exact hm.trans hle_pt
    let B : ℝ := CL_pt / (thm8K n : ℝ) ^ 2
    have hB0 : 0 ≤ B := div_nonneg hCL_pt_pos.le (sq_nonneg _)
    have hnorm_c : ‖w_seq n‖ ≤ ‖Lp.const 2 (volume.restrict (Ω : Set Space3)) B‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [hpt, Lp.coeFn_const 2 (volume.restrict (Ω : Set Space3)) B] with q hq1 hq2
      rw [hq2, Function.const_apply, Real.norm_eq_abs, Real.norm_of_nonneg hB0]; exact hq1
    have hconst_bnd : ‖Lp.const 2 (volume.restrict (Ω : Set Space3)) B‖ ≤
        B * volume.real (Ω : Set Space3) ^ (1 / (2 : ℝ)) := by
      simpa [Measure.real, Real.norm_of_nonneg hB0, ENNReal.toReal_ofNat] using
        Lp.norm_const_le 2 (volume.restrict (Ω : Set Space3)) B
    have hsqrt8 : volume.real (Ω : Set Space3) ^ (1 / (2 : ℝ)) = 1 / Real.sqrt 8 := by
      rw [volume_real_cube_half, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hfinal := hnorm_c.trans (hconst_bnd.trans_eq (by rw [hsqrt8]))
    refine hfinal.trans ?_
    dsimp [B, σ_seq, C_sigma]
    rw [show CL_pt / (thm8K n : ℝ) ^ 2 * (1 / Real.sqrt 8) =
        (CL_pt / Real.sqrt 8) / (thm8K n : ℝ) ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hfid_bnd : ∀ n, infConvFidelity Ω f_bar (f_seq n) ≤
      ((σ_seq n ^ 2 / 2 + γ_seq n : ℝ) : EReal) := fun n ↦
    infConvFidelity_le_mixed_noise (add_sub_cancel f_bar_L2 (f_seq n)).symm
      (mem_l2ProbSimplex_iff.mp hf_bar_L2_simp).1 (hw_norm n) (hkl_z n)
  have hex_min : ∀ n, ∃ u_n, IsVarRegMinimizer Ω p L (f_seq n) (α_seq n) u_n := fun n ↦
    exists_isVarRegMinimizer_of_mapsTo_lpNonnegCone hne hbdd hconn hlip
      five_fourths_lt_three_halves L (f_seq n) (hα_pos n) hker hpos
  refine ⟨thm8L, thm8H, thm8L_props.1, thm8H_props.1, thm8L_props.2.2.2.1, thm8H_props.2.2.2.1,
    thm8L_props.2.1, thm8H_props.2.1, thm8L_props.2.2.1, thm8H_props.2.2.1,
    thm8L_props.2.2.2.2.2, thm8H_props.2.2.2.2.2,
    ⟨0, by simp [Function.mem_support, thm8L_props.2.2.2.2.1, thm8H_props.2.2.2.2.1]⟩,
    hker, hpos, f_bar, u_dag, 0, hLc₀_simp, hdag_min, hdag_sc,
    σ_seq, γ_seq, α_seq, f_seq, z_seq, w_seq, hσ_pos, hγ_pos, hα_pos, hσ_lim, hγ_lim,
    hα_bigO, fun n ↦ ⟨hf_bar_L2_simp, hf_seq_simp n,
      (add_sub_cancel f_bar_L2 (f_seq n)).symm, hkl_z n, hw_norm n, hfid_bnd n⟩,
    hex_min, fun u_seq hu_min hbigO ↦ ?_⟩
  have hnoise_lim : Tendsto (fun n ↦ σ_seq n + Real.sqrt (γ_seq n)) atTop (𝓝 0) := by
    have h := hσ_lim.add (Real.continuous_sqrt.tendsto 0 |>.comp hγ_lim)
    simpa [Real.sqrt_zero] using h
  have hbreg_lim : Tendsto (fun n ↦
      (genBregmanDist (tvExtended Ω p) (adjointL1Linfty Ω p L 0) (u_seq n) u_dag).toReal)
      atTop (𝓝 0) := hbigO.trans_tendsto hnoise_lim
  have hbreg_eq_tv : ∀ n,
      (genBregmanDist (tvExtended Ω p) (adjointL1Linfty Ω p L 0) (u_seq n) u_dag).toReal =
        (tvExtended Ω p (u_seq n)).toReal := fun n ↦ by
    rw [genBregmanDist_apply, hdag_tv0, sub_zero]
    have h0 : adjointL1Linfty Ω p L 0 (u_seq n - u_dag) = 0 := adjointL1Linfty_zero_apply L _
    rw [h0, EReal.coe_zero, sub_zero]
  have htv_lim : Tendsto (fun n ↦ (tvExtended Ω p (u_seq n)).toReal) atTop (𝓝 0) := by
    simpa only [hbreg_eq_tv] using hbreg_lim
  let C_TV : ℝ := c₀ * Real.pi / 8 + 1
  have hC_TV_pos : 0 < C_TV := by dsimp [C_TV]; positivity
  have hC_fid_pos : 0 < infConvCoercivityConst Ω := infConvCoercivityConst_pos hvol_pos hvol_fin
  have htv_v_le : ∀ n, tvExtended Ω p (v_seq n) ≤ ((C_TV * (thm8K n : ℝ) : ℝ) : EReal) := by
    intro n
    refine (tvExtended_sin_profile_le hc₀_pos.le (thm8Omega_pos n).le).trans
      (EReal.coe_le_coe_iff.mpr ?_)
    rw [show c₀ * thm8Omega n / 16 = (c₀ * Real.pi / 8) * (thm8K n : ℝ) by
      rw [thm8Omega_def]; ring]
    dsimp [C_TV]; nlinarith [hK_pos n]
  have hfid_v_zero : ∀ n, infConvFidelity Ω (L (v_seq n)) (f_seq n) = 0 := fun n ↦
    (infConvFidelity_eq_zero_iff hvol_pos hvol_fin (hf_seq_simp n)).mpr (hl2_eq_L (v_seq n)).symm
  have hL_diff_bnd : ∀ n, ‖L (u_seq n) - L (v_seq n)‖ ≤
      Real.sqrt (C_TV / infConvCoercivityConst Ω / (thm8K n : ℝ)) / (thm8K n : ℝ) ^ 2 := by
    intro n
    have hbv_v : TauCeti.MemBV volume Ω (v_seq n : Space3 → ℝ) := by
      by_contra hnot
      have ht := htv_v_le n
      rw [tvExtended_of_not_memBV hnot] at ht
      exact EReal.coe_ne_top _ (top_le_iff.mp ht)
    have hobj_u_top : varRegObjective Ω p L (f_seq n) (α_seq n) (u_seq n) ≠ ⊤ :=
      (isVarRegMinimizer_iff.mp (hu_min n)).2.1
    obtain ⟨hu_cone, hbv_u, -, -⟩ :=
      apply_mem_l1ProbSimplex_of_varRegObjective_ne_top hobj_u_top
    have hopt := (isVarRegMinimizer_iff.mp (hu_min n)).2.2 (v_seq n) (hv_cone n)
    rw [varRegObjective_of_mem hu_cone hbv_u, varRegObjective_of_mem (hv_cone n) hbv_v,
      hfid_v_zero n, zero_add] at hopt
    have htv_v_tr : (TauCeti.totalVariationOn volume Ω (v_seq n : Space3 → ℝ)).toReal ≤
        C_TV * (thm8K n : ℝ) := by
      have ht := htv_v_le n
      rw [tvExtended_of_memBV hbv_v, ← ENNReal.ofReal_toReal hbv_v.totalVariationOn_lt_top.ne,
        EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.coe_le_coe_iff] at ht
      exact ht
    have hfid_u_le : infConvFidelity Ω (L (u_seq n)) (f_seq n) ≤
        ((C_TV / (thm8K n : ℝ) ^ 5 : ℝ) : EReal) := by
      have hterm1 : infConvFidelity Ω (L (u_seq n)) (f_seq n) ≤
          infConvFidelity Ω (L (u_seq n)) (f_seq n) +
            ((α_seq n * (TauCeti.totalVariationOn volume Ω (u_seq n : Space3 → ℝ)).toReal :
              ℝ) : EReal) :=
        le_add_of_nonneg_right (EReal.coe_nonneg.mpr
          (mul_nonneg (hα_pos n).le ENNReal.toReal_nonneg))
      refine (hterm1.trans hopt).trans (EReal.coe_le_coe_iff.mpr ?_)
      dsimp [α_seq]
      calc (1 / (thm8K n : ℝ) ^ 6) *
            (TauCeti.totalVariationOn volume Ω (v_seq n : Space3 → ℝ)).toReal
          ≤ (1 / (thm8K n : ℝ) ^ 6) * (C_TV * (thm8K n : ℝ)) :=
            mul_le_mul_of_nonneg_left htv_v_tr
              (div_nonneg zero_le_one (pow_nonneg (hK_pos n).le 6))
        _ = C_TV / (thm8K n : ℝ) ^ 5 := by field_simp [(hK_pos n).ne']
    have hcoerc := coercive_infConvFidelity hvol_pos hvol_fin (f_seq n) (L (u_seq n))
    rw [hl2_eq_L (v_seq n)] at hcoerc
    have hsq_le := hcoerc.trans hfid_u_le
    rw [EReal.coe_le_coe_iff] at hsq_le
    have hsq : ‖L (u_seq n) - L (v_seq n)‖ ^ 2 ≤
        (C_TV / infConvCoercivityConst Ω / (thm8K n : ℝ)) / ((thm8K n : ℝ) ^ 2) ^ 2 := by
      rw [show (C_TV / infConvCoercivityConst Ω / (thm8K n : ℝ)) / ((thm8K n : ℝ) ^ 2) ^ 2 =
          (C_TV / (thm8K n : ℝ) ^ 5) / infConvCoercivityConst Ω by
        field_simp [hC_fid_pos.ne', (hK_pos n).ne']]
      exact (le_div_iff₀' hC_fid_pos).mpr hsq_le
    calc ‖L (u_seq n) - L (v_seq n)‖
        ≤ Real.sqrt ((C_TV / infConvCoercivityConst Ω / (thm8K n : ℝ)) /
            ((thm8K n : ℝ) ^ 2) ^ 2) := Real.le_sqrt_of_sq_le hsq
      _ = Real.sqrt (C_TV / infConvCoercivityConst Ω / (thm8K n : ℝ)) / (thm8K n : ℝ) ^ 2 := by
          rw [Real.sqrt_div (div_nonneg (div_nonneg hC_TV_pos.le hC_fid_pos.le) (hK_pos n).le),
            Real.sqrt_sq (sq_nonneg _)]
  obtain ⟨C_pw, hC_pw_pos, hpw⟩ :=
    exists_norm_sub_average_le_tvExtended hlip hbdd hconn five_fourths_lt_three_halves.le
  let φFun : ℕ → ℝ → ℝ := fun n x ↦
    (thm8EtaSmallBump : ℝ → ℝ) x * Real.sin (thm8Omega n * x)
  have hφ_cont : ∀ n, Continuous (φFun n) := fun n ↦
    thm8EtaSmallBump.continuous.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hφ_bnd : ∀ n x, |φFun n x| ≤ 1 := fun n x ↦ by
    dsimp [φFun]; rw [abs_mul, abs_of_nonneg (thm8EtaSmallBump.nonneg' x)]
    exact (mul_le_mul thm8EtaSmallBump.le_one (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hφ_odd : ∀ n x, φFun n (-x) = -φFun n x := fun n x ↦ by
    dsimp [φFun]; rw [thm8EtaSmallBump.neg, mul_neg, Real.sin_neg]; ring
  have hL1_even : ∀ x : ℝ,
      (∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), (thm8LBump : ℝ → ℝ) s * hatKernel (-x - s)) =
      ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), (thm8LBump : ℝ → ℝ) s * hatKernel (x - s) := by
    intro x
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num]
    rw [← integral_Ioo_neg_comp (r := 1 / 4) (fun s ↦ (thm8LBump : ℝ → ℝ) s * hatKernel (-x - s))]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have hK : hatKernel (-x - -s) = hatKernel (x - s) := by
      rw [show -x - -s = -(x - s) by ring, hatKernel_neg]
    rw [thm8LBump.neg, hK]
  have hconst_orth : ∀ (n : ℕ) (c : ℝ),
      ∫ q in (Ω : Set Space3),
        (L (c • constOneLp Ω hbdd p) : Space3 → ℝ) q * φFun n (q 0) = 0 := by
    intro n c
    have hce_ae : ((c • constOneLp Ω hbdd p : LpSpace Ω p) : Space3 → ℝ)
        =ᵐ[volume.restrict (Ω : Set Space3)] fun _ ↦ c := by
      filter_upwards [Lp.coeFn_smul c (constOneLp Ω hbdd p), coeFn_constOneLp Ω hbdd p]
        with s hsm h1
      rw [hsm, Pi.smul_apply, h1, smul_eq_mul, mul_one]
    have hprof := lightSheetCLM_thm8_x_profile (c • constOneLp Ω hbdd p) (φ := fun _ ↦ c) hce_ae
    have hae_mul : (fun q : Space3 ↦
          (L (c • constOneLp Ω hbdd p) : Space3 → ℝ) q * φFun n (q 0))
        =ᵐ[volume.restrict (Ω : Set Space3)]
        fun q ↦ (c / 4) * ((∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
          (thm8LBump : ℝ → ℝ) s * hatKernel (q 0 - s)) * φFun n (q 0)) := by
      filter_upwards [hprof] with q hq
      rw [hq]
      have hpull : ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
          (thm8LBump : ℝ → ℝ) s * hatKernel (q 0 - s) * c =
          c * ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), (thm8LBump : ℝ → ℝ) s * hatKernel (q 0 - s) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
      rw [hpull]; ring
    rw [integral_congr_ae hae_mul, integral_const_mul,
      integral_cube_x_only (fun x ↦
        (∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), (thm8LBump : ℝ → ℝ) s * hatKernel (x - s)) *
          φFun n x),
      show (-1 / 4 : ℝ) = -(1 / 4) by norm_num,
      integral_Ioo_neg_symm_eq_zero (fun x ↦ by
        have h_even_x := hL1_even x
        rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num] at h_even_x
        rw [h_even_x, hφ_odd n x]
        ring),
      mul_zero, mul_zero]
  have hint_prod_bnd : ∀ (m : ℕ) (g : LpSpace Ω 1),
      IntegrableOn (fun q : Space3 ↦ (g : Space3 → ℝ) q * φFun m (q 0))
        (Ω : Set Space3) volume := fun m g ↦
    ((L1.integrable_coeFn g).bdd_mul
      ((hφ_cont m).comp (PiLp.continuous_apply 2 _ 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ by
        simpa [Real.norm_eq_abs] using hφ_bnd m (q 0))).congr
      (Filter.Eventually.of_forall fun q ↦ mul_comm _ _)
  have hmain_lb : ∀ n, c₀ / (32 * Real.pi ^ 2 * (thm8K n : ℝ) ^ 2) ≤
      ∫ q in (Ω : Set Space3), (L (v_seq n) : Space3 → ℝ) q * φFun n (q 0) := by
    intro n
    have hsplit_v : (fun q : Space3 ↦ (L (v_seq n) : Space3 → ℝ) q * φFun n (q 0))
        =ᵐ[volume.restrict (Ω : Set Space3)]
        fun q ↦ (f_bar : Space3 → ℝ) q * φFun n (q 0) +
          ((L (v_seq n) - f_bar : LpSpace Ω 1) : Space3 → ℝ) q * φFun n (q 0) := by
      filter_upwards [Lp.coeFn_add f_bar (L (v_seq n) - f_bar)] with q hq
      have hsum : f_bar + (L (v_seq n) - f_bar) = L (v_seq n) := add_sub_cancel f_bar _
      rw [hsum] at hq; rw [hq, Pi.add_apply, add_mul]
    rw [integral_congr_ae hsplit_v,
      integral_add (hint_prod_bnd n f_bar) (hint_prod_bnd n (L (v_seq n) - f_bar)),
      show f_bar = L (c₀ • constOneLp Ω hbdd p) from rfl, hconst_orth n c₀, zero_add]
    let Isin : ℝ → ℝ := fun x ↦ ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
      (thm8LBump : ℝ → ℝ) s * hatKernel (x - s) * Real.sin (thm8Omega n * s)
    have hIsin_cont : Continuous Isin := by
      refine MeasureTheory.continuous_of_dominated
        (μ := volume.restrict (Ioo (-1 / 4 : ℝ) (1 / 4))) (bound := fun _ ↦ (1 : ℝ))
        (fun x ↦ (((thm8LBump.continuous.mul
          (continuous_hatKernel.comp (continuous_const.sub continuous_id))).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable)
        (fun x ↦ Filter.Eventually.of_forall fun s ↦ ?_)
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
        (Filter.Eventually.of_forall fun s ↦ ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (thm8LBump.nonneg' s)]
        have h1 : (thm8LBump : ℝ → ℝ) s * |hatKernel (x - s)| ≤ 1 := by
          rw [abs_of_nonneg (hatKernel_nonneg _)]
          exact (mul_le_mul (thm8LBump.le_one (x := s)) (hatKernel_le_one (x - s))
            (hatKernel_nonneg _) zero_le_one).trans_eq (mul_one _)
        exact (mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
          (mul_one _)
      · exact continuous_const.mul
          (continuous_hatKernel.comp (continuous_id.sub continuous_const)) |>.mul continuous_const
    have hG_eq : ∫ q in (Ω : Set Space3),
          ((L (v_seq n) - f_bar : LpSpace Ω 1) : Space3 → ℝ) q * φFun n (q 0) =
        (c₀ / 32) * ∫ x in Ioo (-1 / 4 : ℝ) (1 / 4), Isin x * φFun n x := by
      have hae : (fun q : Space3 ↦
            ((L (v_seq n) - f_bar : LpSpace Ω 1) : Space3 → ℝ) q * φFun n (q 0))
          =ᵐ[volume.restrict (Ω : Set Space3)]
          fun q ↦ (c₀ / 8) * (Isin (q 0) * φFun n (q 0)) := by
        filter_upwards [hL_vs n] with q hq
        rw [hq]; dsimp [Isin]; ring
      rw [integral_congr_ae hae, integral_const_mul,
        integral_cube_x_only (fun x ↦ Isin x * φFun n x)]; ring
    have hG_nn : ∀ x : ℝ, 0 ≤ Isin x * φFun n x := fun x ↦ by
      by_cases hx : x ∈ Ioo (-1 / 16 : ℝ) (1 / 16)
      · have hex : Isin x = (128 / (thm8Omega n) ^ 2) * Real.sin (thm8Omega n * x) :=
          inner_sin_exact n hx
        rw [hex]; dsimp [φFun]
        have heq : 128 / thm8Omega n ^ 2 * Real.sin (thm8Omega n * x) *
            ((thm8EtaSmallBump : ℝ → ℝ) x * Real.sin (thm8Omega n * x)) =
            (128 / thm8Omega n ^ 2) * (thm8EtaSmallBump : ℝ → ℝ) x *
              Real.sin (thm8Omega n * x) ^ 2 := by ring
        rw [heq]
        exact mul_nonneg (mul_nonneg (by positivity) (thm8EtaSmallBump.nonneg' x)) (sq_nonneg _)
      · have hx_le : 1 / 16 ≤ |x| := by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
          rcases hx with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        have hzero : (thm8EtaSmallBump : ℝ → ℝ) x = 0 := thm8EtaSmallBump_zero_of_le hx_le
        simp [φFun, hzero]
    have hsub_set : Ioo (-1 / 32 : ℝ) (1 / 32) ⊆ Ioo (-1 / 4 : ℝ) (1 / 4) :=
      fun x ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
    have hint_outer : IntegrableOn (fun x ↦ Isin x * φFun n x)
        (Ioo (-1 / 4 : ℝ) (1 / 4)) volume :=
      ((hIsin_cont.mul (hφ_cont n)).continuousOn.integrableOn_compact
        (isCompact_Icc : IsCompact (Icc (-1 / 4 : ℝ) (1 / 4)))).mono_set Ioo_subset_Icc_self
    have hmono := setIntegral_mono_set hint_outer
      (Filter.Eventually.of_forall hG_nn) (Filter.Eventually.of_forall hsub_set)
    have hwin : ∫ x in Ioo (-1 / 32 : ℝ) (1 / 32), Isin x * φFun n x =
        4 / (thm8Omega n) ^ 2 := by
      have hcongr : ∫ x in Ioo (-1 / 32 : ℝ) (1 / 32), Isin x * φFun n x =
          (128 / (thm8Omega n) ^ 2) *
            ∫ x in Ioo (-1 / 32 : ℝ) (1 / 32), Real.sin (thm8Omega n * x) ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hx16 : x ∈ Ioo (-1 / 16 : ℝ) (1 / 16) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hb1 : (thm8EtaSmallBump : ℝ → ℝ) x = 1 :=
          thm8EtaSmallBump_one_of_le (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        dsimp [Isin, φFun]; rw [inner_sin_exact n hx16, hb1, one_mul]; ring
      rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 / 32 : ℝ) ≤ 1 / 32),
        integral_sin_sq_window n]
      ring
    rw [hG_eq]
    have hc := mul_le_mul_of_nonneg_left (hwin ▸ hmono)
      (div_nonneg hc₀_pos.le (by norm_num : (0 : ℝ) ≤ 32))
    refine le_of_eq_of_le ?_ hc
    rw [show (thm8Omega n) ^ 2 = (2 * Real.pi) ^ 2 * (thm8K n : ℝ) ^ 2 by
      rw [thm8Omega_def]; ring]
    ring
  let C_hat_E : ℝ := 2 * (2 * (32 * 1 + ME1) + (1 / 32) * (64 * ME1 + ME2))
  have hC_hat_E_nn : 0 ≤ C_hat_E := by dsimp [C_hat_E]; positivity
  let C_adj : ℝ := (1 / 4 : ℝ) * (C_hat_E / (2 * Real.pi) ^ 2) *
      (volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal) * C_pw) + 1
  have hC_adj_pos : 0 < C_adj := by dsimp [C_adj]; positivity
  have hineq : ∀ n,
      c₀ / (32 * Real.pi ^ 2) - Real.sqrt (C_TV / infConvCoercivityConst Ω / (thm8K n : ℝ)) ≤
        C_adj * (tvExtended Ω p (u_seq n)).toReal := by
    intro n
    let c_n : ℝ := ⨍ x in (Ω : Set Space3), (u_seq n : Space3 → ℝ) x
    let w_u : LpSpace Ω p := u_seq n - c_n • constOneLp Ω hbdd p
    have hw_norm_p : ‖w_u‖ ≤ C_pw * (tvExtended Ω p (u_seq n)).toReal := by
      have hpw_u := hpw (u_seq n)
      have htv_top : tvExtended Ω p (u_seq n) ≠ ⊤ := by
        obtain ⟨-, hbv_u, -, -⟩ := apply_mem_l1ProbSimplex_of_varRegObjective_ne_top
          (isVarRegMinimizer_iff.mp (hu_min n)).2.1
        rw [tvExtended_of_memBV hbv_u]
        exact EReal.coe_ennreal_eq_top_iff.not.mpr hbv_u.totalVariationOn_lt_top.ne
      rw [← EReal.coe_toReal htv_top (tvExtended_ne_bot Ω p (u_seq n)), ← EReal.coe_mul,
        EReal.coe_le_coe_iff] at hpw_u
      exact hpw_u
    have hw_l1 : ‖lpToL1CLM Ω hbdd p w_u‖ ≤
        volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal) *
          (C_pw * (tvExtended Ω p (u_seq n)).toReal) :=
      (norm_lpToL1CLM_apply_le Ω hbdd p w_u).trans
        (mul_le_mul_of_nonneg_left hw_norm_p (by positivity))
    have hadj_ub : ∫ q in (Ω : Set Space3), (L w_u : Space3 → ℝ) q * φFun n (q 0) ≤
        C_adj * (tvExtended Ω p (u_seq n)).toReal / (thm8K n : ℝ) ^ 2 := by
      rw [integral_thm8L_mul w_u (hφ_cont n) (hφ_bnd n)]
      have hinner_pt : ∀ s ∈ (Ω : Set Space3),
          |(thm8LBump : ℝ → ℝ) (s 0) *
              ∫ x in Ioo (-1 / 4 : ℝ) (1 / 4), hatKernel (s 0 - x) * φFun n x| ≤
            C_hat_E / (2 * Real.pi) ^ 2 / (thm8K n : ℝ) ^ 2 := by
        intro s hs
        change s ∈ rectDomain (1 / 2) (1 / 2) (1 / 2) at hs
        rw [mem_rectDomain_iff, mem_Ioo, show -(1 / 2 : ℝ) / 2 = -1 / 4 by norm_num,
          show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hs
        have hconv := abs_conv_hat_sin_le thm8EtaSmallBump.contDiff
          (fun _ ht ↦ thm8EtaSmallBump_zero_of_le (by linarith))
          zero_le_one hME1_nn hME2_nn
          (fun t ↦ by
            rw [abs_of_nonneg (thm8EtaSmallBump.nonneg' t)]; exact thm8EtaSmallBump.le_one)
          hME1 hME2 (Ioo_subset_Icc_self hs.1) (thm8Omega_pos n)
        rw [abs_mul, abs_of_nonneg (thm8LBump.nonneg' _)]
        have hb1 : (thm8LBump : ℝ → ℝ) (s 0) ≤ 1 := thm8LBump.le_one
        have h1 := mul_le_mul hb1 hconv (abs_nonneg _) zero_le_one
        refine (h1.trans_eq (one_mul _)).trans_eq ?_
        rw [show (thm8Omega n) ^ 2 = (2 * Real.pi) ^ 2 * (thm8K n : ℝ) ^ 2 by
          rw [thm8Omega_def]; ring]
        dsimp [C_hat_E]; ring
      have hL1_int : ∫ s in (Ω : Set Space3), |(w_u : Space3 → ℝ) s| =
          ‖lpToL1CLM Ω hbdd p w_u‖ := by
        rw [MeasureTheory.L1.norm_eq_integral_norm]
        exact integral_congr_ae ((coeFn_lpToL1CLM Ω hbdd p w_u).symm.mono fun s hs ↦ by
          dsimp only; rw [Real.norm_eq_abs, hs])
      let K_n : ℝ → ℝ := fun x ↦ (thm8LBump : ℝ → ℝ) x *
          ∫ y in Ioo (-1 / 4 : ℝ) (1 / 4), hatKernel (x - y) * φFun n y
      have hK_cont : Continuous K_n :=
        thm8LBump.continuous.mul (continuous_integral_Ioo_hatKernel_mul (hφ_cont n) (hφ_bnd n))
      have hK_bnd : ∀ x : ℝ, |K_n x| ≤ 1 := fun x ↦ by
        dsimp [K_n]; rw [abs_mul, abs_of_nonneg (thm8LBump.nonneg' x)]
        exact (mul_le_mul (thm8LBump.le_one (x := x))
          (abs_integral_Ioo_hatKernel_mul_le (hφ_cont n) (hφ_bnd n) x)
          (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hmono : |∫ s in (Ω : Set Space3), (w_u : Space3 → ℝ) s * K_n (s 0)| ≤
          (C_hat_E / (2 * Real.pi) ^ 2 / (thm8K n : ℝ) ^ 2) *
            ∫ s in (Ω : Set Space3), |(w_u : Space3 → ℝ) s| := by
        calc |∫ s in (Ω : Set Space3), (w_u : Space3 → ℝ) s * K_n (s 0)|
            ≤ ∫ s in (Ω : Set Space3), |(w_u : Space3 → ℝ) s * K_n (s 0)| :=
              MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ s in (Ω : Set Space3),
                (C_hat_E / (2 * Real.pi) ^ 2 / (thm8K n : ℝ) ^ 2) * |(w_u : Space3 → ℝ) s| := by
              refine setIntegral_mono_on ?_ (((Lp.memLp w_u).integrable Fact.out).norm.const_mul _)
                Ω.isOpen.measurableSet fun s hs ↦ ?_
              · exact ((((Lp.memLp w_u).integrable Fact.out).bdd_mul
                  (hK_cont.comp (PiLp.continuous_apply 2 _ 0)).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun s ↦ by
                    simpa [Real.norm_eq_abs] using hK_bnd (s 0))).congr
                  (Filter.Eventually.of_forall fun s ↦ mul_comm _ _)).abs
              · rw [abs_mul, mul_comm |(w_u : Space3 → ℝ) s|]
                exact mul_le_mul_of_nonneg_right (hinner_pt s hs) (abs_nonneg _)
          _ = (C_hat_E / (2 * Real.pi) ^ 2 / (thm8K n : ℝ) ^ 2) *
                ∫ s in (Ω : Set Space3), |(w_u : Space3 → ℝ) s| := integral_const_mul _ _
      have h1 : (1 / 4 : ℝ) * ∫ s in (Ω : Set Space3), (w_u : Space3 → ℝ) s * K_n (s 0) ≤
          (1 / 4 : ℝ) * ((C_hat_E / (2 * Real.pi) ^ 2 / (thm8K n : ℝ) ^ 2) *
            ∫ s in (Ω : Set Space3), |(w_u : Space3 → ℝ) s|) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hmono) (by norm_num)
      change (1 / 4 : ℝ) * ∫ s in (Ω : Set Space3), (w_u : Space3 → ℝ) s * K_n (s 0) ≤ _
      refine h1.trans ?_
      rw [hL1_int]
      have h2 : (1 / 4 : ℝ) * ((C_hat_E / (2 * Real.pi) ^ 2 / (thm8K n : ℝ) ^ 2) *
            ‖lpToL1CLM Ω hbdd p w_u‖) ≤
          (1 / 4 : ℝ) * ((C_hat_E / (2 * Real.pi) ^ 2 / (thm8K n : ℝ) ^ 2) *
            (volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal) *
              (C_pw * (tvExtended Ω p (u_seq n)).toReal))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw_l1
            (div_nonneg (div_nonneg hC_hat_E_nn (sq_nonneg (2 * Real.pi)))
              (sq_nonneg (thm8K n : ℝ))))
          (by norm_num)
      refine h2.trans ?_
      have htv_nn : 0 ≤ (tvExtended Ω p (u_seq n)).toReal :=
        EReal.toReal_nonneg (tvExtended_nonneg Ω p (u_seq n))
      rw [show (1 / 4 : ℝ) * (C_hat_E / (2 * Real.pi) ^ 2 / (thm8K n : ℝ) ^ 2 *
            (volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal) *
              (C_pw * (tvExtended Ω p (u_seq n)).toReal))) =
          ((1 / 4 : ℝ) * (C_hat_E / (2 * Real.pi) ^ 2) *
            (volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal) * C_pw)) *
            (tvExtended Ω p (u_seq n)).toReal / (thm8K n : ℝ) ^ 2 by ring]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ htv_nn) (sq_nonneg _)
      dsimp [C_adj]; linarith
    have hLu_eq_Lw :
        ∫ q in (Ω : Set Space3), (L (u_seq n) : Space3 → ℝ) q * φFun n (q 0) =
          ∫ q in (Ω : Set Space3), (L w_u : Space3 → ℝ) q * φFun n (q 0) := by
      have hLu_split : L (u_seq n) = L w_u + L (c_n • constOneLp Ω hbdd p) := by
        have hu : u_seq n = w_u + c_n • constOneLp Ω hbdd p := by dsimp [w_u]; abel
        rw [hu, map_add]
      have hae_add : (fun q : Space3 ↦ (L (u_seq n) : Space3 → ℝ) q * φFun n (q 0))
          =ᵐ[volume.restrict (Ω : Set Space3)]
          fun q ↦ (L w_u : Space3 → ℝ) q * φFun n (q 0) +
            (L (c_n • constOneLp Ω hbdd p) : Space3 → ℝ) q * φFun n (q 0) := by
        filter_upwards [Lp.coeFn_add (L w_u) (L (c_n • constOneLp Ω hbdd p))] with q hq
        rw [← hLu_split] at hq; rw [hq, Pi.add_apply, add_mul]
      rw [integral_congr_ae hae_add, integral_add (hint_prod_bnd n (L w_u))
        (hint_prod_bnd n (L (c_n • constOneLp Ω hbdd p))), hconst_orth n c_n, add_zero]
    have hLv_le_Lu_add :
        ∫ q in (Ω : Set Space3), (L (v_seq n) : Space3 → ℝ) q * φFun n (q 0) ≤
          (∫ q in (Ω : Set Space3), (L (u_seq n) : Space3 → ℝ) q * φFun n (q 0)) +
            ‖L (u_seq n) - L (v_seq n)‖ := by
      have hae_vu : (fun q : Space3 ↦ (L (v_seq n) : Space3 → ℝ) q * φFun n (q 0))
          =ᵐ[volume.restrict (Ω : Set Space3)]
          fun q ↦ (L (u_seq n) : Space3 → ℝ) q * φFun n (q 0) +
            ((L (v_seq n) - L (u_seq n) : LpSpace Ω 1) : Space3 → ℝ) q * φFun n (q 0) := by
        filter_upwards [Lp.coeFn_add (L (u_seq n)) (L (v_seq n) - L (u_seq n))] with q hq
        have hsum : L (u_seq n) + (L (v_seq n) - L (u_seq n)) = L (v_seq n) := add_sub_cancel _ _
        rw [hsum] at hq; rw [hq, Pi.add_apply, add_mul]
      have hdiff_bnd :
          ∫ q in (Ω : Set Space3),
              ((L (v_seq n) - L (u_seq n) : LpSpace Ω 1) : Space3 → ℝ) q * φFun n (q 0) ≤
            ‖L (u_seq n) - L (v_seq n)‖ := by
        calc ∫ q in (Ω : Set Space3),
                ((L (v_seq n) - L (u_seq n) : LpSpace Ω 1) : Space3 → ℝ) q * φFun n (q 0)
            ≤ ∫ q in (Ω : Set Space3),
                |((L (v_seq n) - L (u_seq n) : LpSpace Ω 1) : Space3 → ℝ) q * φFun n (q 0)| :=
              (le_abs_self _).trans MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ q in (Ω : Set Space3),
                ‖((L (v_seq n) - L (u_seq n) : LpSpace Ω 1) : Space3 → ℝ) q‖ := by
              refine setIntegral_mono_on (hint_prod_bnd n (L (v_seq n) - L (u_seq n))).abs
                (L1.integrable_coeFn (L (v_seq n) - L (u_seq n))).norm
                Ω.isOpen.measurableSet fun q _ ↦ ?_
              rw [abs_mul, Real.norm_eq_abs]
              exact (mul_le_mul_of_nonneg_left (hφ_bnd n (q 0)) (abs_nonneg _)).trans_eq (mul_one _)
          _ = ‖L (v_seq n) - L (u_seq n)‖ := (MeasureTheory.L1.norm_eq_integral_norm _).symm
          _ = ‖L (u_seq n) - L (v_seq n)‖ := norm_sub_rev _ _
      rw [integral_congr_ae hae_vu, integral_add (hint_prod_bnd n (L (u_seq n)))
        (hint_prod_bnd n (L (v_seq n) - L (u_seq n)))]
      exact add_le_add le_rfl hdiff_bnd
    have hcomb : c₀ / (32 * Real.pi ^ 2 * (thm8K n : ℝ) ^ 2) ≤
        C_adj * (tvExtended Ω p (u_seq n)).toReal / (thm8K n : ℝ) ^ 2 +
          Real.sqrt (C_TV / infConvCoercivityConst Ω / (thm8K n : ℝ)) / (thm8K n : ℝ) ^ 2 := by
      linarith [hmain_lb n, hLv_le_Lu_add, hLu_eq_Lw, hadj_ub, hL_diff_bnd n]
    have hK2_ne : (thm8K n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (hK_pos n).ne'
    have hmul : c₀ / (32 * Real.pi ^ 2) ≤
        C_adj * (tvExtended Ω p (u_seq n)).toReal +
          Real.sqrt (C_TV / infConvCoercivityConst Ω / (thm8K n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hcomb (sq_nonneg (thm8K n : ℝ))
      rwa [show c₀ / (32 * Real.pi ^ 2 * (thm8K n : ℝ) ^ 2) * (thm8K n : ℝ) ^ 2 =
          c₀ / (32 * Real.pi ^ 2) by field_simp [(hK_pos n).ne'],
        add_mul, div_mul_cancel₀ _ hK2_ne, div_mul_cancel₀ _ hK2_ne] at h1
    linarith
  have h_inv_lim :
      Tendsto (fun n : ℕ ↦ C_TV / infConvCoercivityConst Ω / (thm8K n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hK_tendsto).const_mul (C_TV / infConvCoercivityConst Ω)
  have h_sqrt_lim :
      Tendsto (fun n : ℕ ↦ Real.sqrt (C_TV / infConvCoercivityConst Ω / (thm8K n : ℝ)))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h_inv_lim
  have h_lhs_lim :
      Tendsto (fun n : ℕ ↦ c₀ / (32 * Real.pi ^ 2) -
          Real.sqrt (C_TV / infConvCoercivityConst Ω / (thm8K n : ℝ)))
        atTop (𝓝 (c₀ / (32 * Real.pi ^ 2))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h_sqrt_lim
  have h_rhs_lim :
      Tendsto (fun n : ℕ ↦ C_adj * (tvExtended Ω p (u_seq n)).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using htv_lim.const_mul C_adj
  have hlim_le := le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim (Eventually.of_forall hineq)
  have hlim_pos : 0 < c₀ / (32 * Real.pi ^ 2) := by positivity
  linarith

end Papers.arxiv_2108_03642
