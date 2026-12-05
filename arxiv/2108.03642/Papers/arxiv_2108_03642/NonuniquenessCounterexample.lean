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

public import Papers.arxiv_2108_03642.Section3Nonvacuity

/-!
# Errata Counterexample 2: Non-Uniqueness of Proposition 4 Minimisers

This module provides an explicit genuine-carrier counterexample on the centered cube
`Ω = rectDomain (1 / 2) (1 / 2) (1 / 2) = (-1 / 4, 1 / 4)³` (`p = 5 / 4 ∈ (1, 3 / 2)`) under
standard Lean axioms:

* **Errata Counterexample 2 — Proposition 4 non-uniqueness**
  (`exists_nonunique_varRegMinimizer_on_rectDomain`): smooth nonnegative compactly supported
  symmetric kernels `l, h` (`constOneLp ∉ ker L`), measurement `f ∈ l2ProbSimplex Ω`, `α > 0`,
  and distinct minimisers `u₁ ≠ u₂` of both `IsVarRegMinimizer` and `IsJointVarRegMinimizer`.

## Main declarations

* `Papers.arxiv_2108_03642.exists_nonunique_varRegMinimizer_on_rectDomain`: explicit
  non-uniqueness counterexample showing that without injectivity of `L` on `lpNonnegCone Ω p`,
  both the reduced and joint variational regularisation problems can admit distinct minimisers.

## Source correspondence

* `arXiv:2108.03642v1`, Section 3.1 (``): Proposition 4 (``).

## Formalization Notes

* `exists_nonunique_varRegMinimizer_on_rectDomain` establishes that Proposition 4
  (``) fails uniqueness of the primal minimiser `u*` unless `L` is injective
  on `lpNonnegCone Ω p` (universal uniqueness of `(L u*, v*)` and conditional uniqueness of `u*`
  are established in `WellPosedness`).
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-- **Errata Counterexample 2 (Proposition 4 non-uniqueness of `u*`)**: on
`Ω = rectDomain (1 / 2) (1 / 2) (1 / 2)` with `p = 5 / 4 ∈ (1, 3 / 2)`, there exist smooth
nonnegative compactly supported symmetric kernels `l, h : Space3 → ℝ` (locally `y`-invariant on
`[-1 / 2, 1 / 2]` for `l`, symmetric in `(x, z)` for `l` and in `(x, y, z)` for `h`, with
overlapping support and `constOneLp ∉ ker L`), measured data `f ∈ l2ProbSimplex Ω`, regularisation
parameter `α > 0`, a joint auxiliary variable `v_star ∈ l2ProbSimplex Ω`, and two distinct
reconstructions `u₁ ≠ u₂` in `LpSpace Ω p` such that BOTH `u₁` and `u₂` are minimisers of
`IsVarRegMinimizer Ω p L f α` and BOTH `(u₁, v_star)` and `(u₂, v_star)` are minimisers of
`IsJointVarRegMinimizer Ω p L f α`. -/
theorem exists_nonunique_varRegMinimizer_on_rectDomain :
    let Ω : Opens Space3 := rectDomain (1 / 2) (1 / 2) (1 / 2)
    let hbdd : Bornology.IsBounded (Ω : Set Space3) := isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)
    let p : ℝ≥0∞ := 5 / 4
    let _instP : Fact (1 ≤ p) :=
      ⟨ENNReal.le_div_iff_mul_le (Or.inr (by simp)) (Or.inl (by simp)) |>.mpr (by norm_num)⟩
    ∃ (l h : Space3 → ℝ) (hl_cd : ContDiff ℝ (⊤ : ℕ∞) l) (hh_cd : ContDiff ℝ (⊤ : ℕ∞) h)
      (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂),
      HasCompactSupport l ∧ HasCompactSupport h ∧ (∀ x, 0 ≤ l x) ∧ (∀ x, 0 ≤ h x) ∧
      (∀ x y z, l (mkSpace3 (-x) y (-z)) = l (mkSpace3 x y z)) ∧
      (∀ x y₁ y₂ z, |y₁| ≤ 1 / 2 → |y₂| ≤ 1 / 2 →
        l (mkSpace3 x y₁ z) = l (mkSpace3 x y₂ z)) ∧
      (∀ x y z, h (mkSpace3 (-x) (-y) (-z)) = h (mkSpace3 x y z)) ∧
      (Function.support l ∩ Function.support h).Nonempty ∧
      let L : LpSpace Ω p →L[ℝ] LpSpace Ω 1 :=
        lightSheetCLM Ω hbdd p l h hl_cd.continuous.measurable hh_cd.continuous.measurable
          hl_bdd hh_bdd
      constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap ∧
      ∃ (f : LpSpace Ω 2) (α : ℝ) (v_star : LpSpace Ω 2) (u₁ u₂ : LpSpace Ω p),
        f ∈ l2ProbSimplex Ω ∧ 0 < α ∧ v_star ∈ l2ProbSimplex Ω ∧ u₁ ≠ u₂ ∧
        IsVarRegMinimizer Ω p L f α u₁ ∧ IsVarRegMinimizer Ω p L f α u₂ ∧
        IsJointVarRegMinimizer Ω p L f α u₁ v_star ∧
        IsJointVarRegMinimizer Ω p L f α u₂ v_star := by
  intro Ω hbdd p _instP
  obtain ⟨u₁, u₂, μ_dag, hne_u, -, -, hLu1_simp, hLu1_ae, hmu_ae, hker, -, hadj_le, hprops⟩ :=
    sec1_source_pair_props
  let L : LpSpace Ω p →L[ℝ] LpSpace Ω 1 :=
    lightSheetCLM Ω hbdd p sec1L sec1H sec1L_props.1.continuous.measurable
      sec1H_props.1.continuous.measurable sec1L_props.2.2.2.1 sec1H_props.2.2.2.1
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  obtain ⟨gMin, hgMin_pos, hgMin⟩ := sec1GStarFun_min
  let Mμ : ℝ := (4 / sec1Ch) * (2 / sec1MuMass)
  have hMμ_pos : 0 < Mμ :=
    mul_pos (div_pos (by norm_num) sec1Ch_pos) (div_pos (by norm_num) sec1MuMass_pos)
  have hmu_bnd : ∀ q, |sec1MuFun q| ≤ Mμ := sec1MuFun_abs_le
  let α : ℝ := min (1 / (8 * Mμ)) (gMin / (32 * Mμ))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hαM1 : α * Mμ ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hMμ_pos.le).trans_eq (by field_simp [hMμ_pos.ne'])
  have hαM2 : α * Mμ ≤ gMin / 32 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hMμ_pos.le).trans_eq
      (by field_simp [hMμ_pos.ne'])
  let w : Space3 → ℝ := fun q ↦ -α * sec1MuFun q
  have hw_bnd : ∀ q, |w q| ≤ α * Mμ := fun q ↦ by
    dsimp [w]; rw [abs_mul, abs_neg, abs_of_pos hα_pos]
    exact mul_le_mul_of_nonneg_left (hmu_bnd q) hα_pos.le
  have hg_cont : Continuous fun q : Space3 ↦ sec1GStarFun (q 0) :=
    sec1GStarFun_continuous.comp p0.continuous
  have hmu_cont : Continuous sec1MuFun := sec1MuFun_continuous
  have hw_cont : Continuous w := continuous_const.mul hmu_cont
  have hg_int1 : ∫ q in (Ω : Set Space3), sec1GStarFun (q 0) = 1 := by
    rw [← integral_congr_ae hLu1_ae]; exact (mem_l1ProbSimplex_iff.mp hLu1_simp).2
  have hg_pos : ∀ q ∈ (Ω : Set Space3), gMin ≤ sec1GStarFun (q 0) := fun q hq ↦ by
    change q ∈ rectDomain (1 / 2) (1 / 2) (1 / 2) at hq
    rw [mem_rectDomain_iff, mem_Ioo, show -(1 / 2 : ℝ) / 2 = -1 / 4 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hq
    exact hgMin (q 0) (Ioo_subset_Icc_self hq.1)
  let lam0 : ℝ := -∫ q in (Ω : Set Space3), sec1GStarFun (q 0) * w q
  have hlam0_bnd : |lam0| ≤ α * Mμ := by
    dsimp [lam0]; rw [abs_neg]
    calc |∫ q in (Ω : Set Space3), sec1GStarFun (q 0) * w q|
        ≤ ∫ q in (Ω : Set Space3), |sec1GStarFun (q 0) * w q| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ q in (Ω : Set Space3), sec1GStarFun (q 0) * (α * Mμ) :=
          setIntegral_mono_on (integrableOn_of_continuous_on_cube (hg_cont.mul hw_cont).abs)
            (integrableOn_of_continuous_on_cube (hg_cont.mul continuous_const))
            Ω.isOpen.measurableSet fun q hq ↦ by
              rw [abs_mul, abs_of_pos (hgMin_pos.trans_le (hg_pos q hq))]
              exact mul_le_mul_of_nonneg_left (hw_bnd q) (hgMin_pos.trans_le (hg_pos q hq)).le
      _ = α * Mμ := by rw [integral_mul_const, hg_int1, one_mul]
  let r : Space3 → ℝ := fun q ↦ 1 - w q - lam0
  have hr_cont : Continuous r := (continuous_const.sub hw_cont).sub continuous_const
  have hr_diff : ∀ q, |1 - r q| ≤ 2 * (α * Mμ) := fun q ↦ by
    rw [show 1 - r q = w q + lam0 by dsimp [r]; ring]
    exact (abs_add_le _ _).trans (by linarith [hw_bnd q, hlam0_bnd])
  have hr_bounds : ∀ q, 3 / 4 ≤ r q ∧ r q ≤ 5 / 4 := fun q ↦ by
    have hle : |1 - r q| ≤ 1 / 4 := (hr_diff q).trans (by linarith [hαM1])
    rcases abs_le.mp hle with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hlog_bnd : ∀ q, |Real.log (r q)| ≤ 4 * (α * Mμ) := fun q ↦ by
    have hrp : 0 < r q := by linarith [(hr_bounds q).1]
    rcases abs_le.mp (hr_diff q) with ⟨hd1, hd2⟩
    have hlo : Real.log (r q) ≤ 4 * (α * Mμ) := (Real.log_le_sub_one_of_pos hrp).trans
      (by nlinarith [hα_pos, hMμ_pos])
    have hhi : -Real.log (r q) ≤ 4 * (α * Mμ) := by
      rw [← Real.log_inv]
      refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hrp)).trans ?_
      rw [← one_div, div_sub_one hrp.ne', div_le_iff₀ hrp]
      nlinarith [(hr_bounds q).1]
    exact abs_le.mpr ⟨by linarith, hlo⟩
  let vStarFun : Space3 → ℝ := fun q ↦ sec1GStarFun (q 0) * r q
  have hvStar_cont : Continuous vStarFun := hg_cont.mul hr_cont
  let v_star : LpSpace Ω 2 := (memLp_of_continuous_on_cube (q := 2) hvStar_cont).toLp vStarFun
  have hvStar_ae := (memLp_of_continuous_on_cube (q := 2) hvStar_cont).coeFn_toLp
  have hvStar_simp : v_star ∈ l2ProbSimplex Ω := by
    rw [mem_l2ProbSimplex_iff]; refine ⟨mem_lpNonnegCone_iff.mpr ?_, ?_⟩
    · filter_upwards [hvStar_ae, ae_restrict_mem Ω.isOpen.measurableSet] with q hq hqΩ
      rw [hq]
      exact mul_nonneg (hgMin_pos.trans_le (hg_pos q hqΩ)).le (by linarith [(hr_bounds q).1])
    · have hrw : (fun q ↦ vStarFun q) = fun q ↦
          (sec1GStarFun (q 0) - sec1GStarFun (q 0) * w q) - sec1GStarFun (q 0) * lam0 := by
        ext q; dsimp [vStarFun, r]; ring
      rw [integral_congr_ae hvStar_ae, hrw,
        integral_sub (f := fun q ↦ sec1GStarFun (q 0) - sec1GStarFun (q 0) * w q)
          (g := fun q ↦ sec1GStarFun (q 0) * lam0)
          ((integrableOn_of_continuous_on_cube hg_cont).sub
            (integrableOn_of_continuous_on_cube (hg_cont.mul hw_cont)))
          (integrableOn_of_continuous_on_cube (hg_cont.mul continuous_const)),
        integral_sub (f := fun q ↦ sec1GStarFun (q 0))
          (g := fun q ↦ sec1GStarFun (q 0) * w q)
          (integrableOn_of_continuous_on_cube hg_cont)
          (integrableOn_of_continuous_on_cube (hg_cont.mul hw_cont)),
        integral_mul_const, hg_int1]; dsimp [lam0]; ring
  have hlogr_cont : Continuous fun q ↦ Real.log (r q) :=
    hr_cont.log fun q ↦ by linarith [(hr_bounds q).1]
  let lam1 : ℝ := -8 * ∫ q in (Ω : Set Space3), Real.log (r q)
  have hlam1_bnd : |lam1| ≤ 4 * (α * Mμ) := by
    dsimp [lam1]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hi := (MeasureTheory.abs_integral_le_integral_abs
      (f := fun q ↦ Real.log (r q)) (μ := volume.restrict (Ω : Set Space3))).trans
      (setIntegral_mono_on (integrableOn_of_continuous_on_cube hlogr_cont.abs)
        (integrableOn_const (hs := hbdd.measure_lt_top.ne)) Ω.isOpen.measurableSet
        fun q _ ↦ hlog_bnd q)
    rw [setIntegral_const, smul_eq_mul, volume_real_cube_half] at hi; linarith
  let fFun : Space3 → ℝ := fun q ↦ vStarFun q + Real.log (r q) + lam1
  have hf_cont : Continuous fFun := (hvStar_cont.add hlogr_cont).add continuous_const
  let f : LpSpace Ω 2 := (memLp_of_continuous_on_cube (q := 2) hf_cont).toLp fFun
  have hf_ae := (memLp_of_continuous_on_cube (q := 2) hf_cont).coeFn_toLp
  have hf_simp : f ∈ l2ProbSimplex Ω := by
    rw [mem_l2ProbSimplex_iff]; refine ⟨mem_lpNonnegCone_iff.mpr ?_, ?_⟩
    · filter_upwards [hf_ae, ae_restrict_mem Ω.isOpen.measurableSet] with q hq hqΩ
      rw [hq]; dsimp [fFun, vStarFun]
      have h1 : (3 / 4 : ℝ) * gMin ≤ sec1GStarFun (q 0) * r q := by
        nlinarith [hg_pos q hqΩ, (hr_bounds q).1]
      linarith [(abs_le.mp (hlog_bnd q)).1, (abs_le.mp hlam1_bnd).1, hαM2]
    · rw [integral_congr_ae hf_ae,
        show (fun q ↦ fFun q) = fun q ↦ (vStarFun q + Real.log (r q)) + lam1 from rfl,
        integral_add (f := fun q ↦ vStarFun q + Real.log (r q)) (g := fun _ ↦ lam1)
          ((integrableOn_of_continuous_on_cube hvStar_cont).add
            (integrableOn_of_continuous_on_cube hlogr_cont))
          (integrableOn_const (hs := hbdd.measure_lt_top.ne)),
        integral_add (f := vStarFun) (g := fun q ↦ Real.log (r q))
          (integrableOn_of_continuous_on_cube hvStar_cont)
          (integrableOn_of_continuous_on_cube hlogr_cont),
        setIntegral_const, smul_eq_mul, volume_real_cube_half, ← integral_congr_ae hvStar_ae,
        (mem_l2ProbSimplex_iff.mp hvStar_simp).2]; dsimp [lam1]; ring
  have hkl_star : klDivergence Ω v_star (L u₁) =
      ((∫ q in (Ω : Set Space3),
        sec1GStarFun (q 0) - vStarFun q + vStarFun q * Real.log (r q) : ℝ) : EReal) := by
    have hac : densityMeasure Ω v_star ≪ densityMeasure Ω (L u₁) := by
      have h1 := Measure.absolutelyContinuous_of_eq
        (densityMeasure_congr_ae (Lp.aestronglyMeasurable v_star).ae_eq_mk)
      have h2 := absolutelyContinuous_densityMeasure_of_ae_imp
        (Lp.aestronglyMeasurable v_star).measurable_mk
        (Lp.aestronglyMeasurable (L u₁)).measurable_mk (by
          filter_upwards [(Lp.aestronglyMeasurable v_star).ae_eq_mk,
            (Lp.aestronglyMeasurable (L u₁)).ae_eq_mk, hLu1_ae,
            ae_restrict_mem Ω.isOpen.measurableSet] with q hvm hgm hq hqΩ hle
          rw [← hgm, hq] at hle
          exact absurd (hgMin_pos.trans_le (hg_pos q hqΩ)) (not_lt.mpr hle))
      have h3 := Measure.absolutelyContinuous_of_eq
        (densityMeasure_congr_ae (Lp.aestronglyMeasurable (L u₁)).ae_eq_mk).symm
      exact h1.trans (h2.trans h3)
    obtain ⟨-, hlin⟩ := klDiv_densityMeasure_eq_lintegral hvStar_simp hLu1_simp hac
    rw [klDivergence_of_mem hvStar_simp hLu1_simp, hlin]
    have hfun_ae : (fun q ↦ (L u₁ : Space3 → ℝ) q *
        InformationTheory.klFun ((v_star : Space3 → ℝ) q / (L u₁ : Space3 → ℝ) q)) =ᵐ[
          volume.restrict (Ω : Set Space3)]
        fun q ↦ sec1GStarFun (q 0) - vStarFun q + vStarFun q * Real.log (r q) := by
      filter_upwards [hLu1_ae, hvStar_ae, ae_restrict_mem Ω.isOpen.measurableSet] with q hqg hqv hqΩ
      rw [hqg, hqv, InformationTheory.klFun_apply,
        show vStarFun q / sec1GStarFun (q 0) = r q from
          mul_div_cancel_left₀ _ (hgMin_pos.trans_le (hg_pos q hqΩ)).ne']
      dsimp [vStarFun]; ring
    have hnn_ae : ∀ᵐ q ∂volume.restrict (Ω : Set Space3),
        0 ≤ sec1GStarFun (q 0) - vStarFun q + vStarFun q * Real.log (r q) := by
      filter_upwards [hfun_ae, hLu1_ae, hvStar_ae, ae_restrict_mem Ω.isOpen.measurableSet]
        with q heq hqg hqv hqΩ
      rw [← heq, hqg, hqv]
      have hr0 : 0 ≤ r q := by linarith [(hr_bounds q).1]
      have hg0 : 0 ≤ sec1GStarFun (q 0) := (hgMin_pos.trans_le (hg_pos q hqΩ)).le
      exact mul_nonneg hg0 (InformationTheory.klFun_nonneg
        (div_nonneg (mul_nonneg hg0 hr0) hg0))
    have hl_eq : ∫⁻ q in (Ω : Set Space3), ENNReal.ofReal ((L u₁ : Space3 → ℝ) q *
          InformationTheory.klFun ((v_star : Space3 → ℝ) q / (L u₁ : Space3 → ℝ) q)) =
        ENNReal.ofReal (∫ q in (Ω : Set Space3),
          sec1GStarFun (q 0) - vStarFun q + vStarFun q * Real.log (r q)) := by
      have hae_ofReal : (fun q ↦ ENNReal.ofReal ((L u₁ : Space3 → ℝ) q *
            InformationTheory.klFun ((v_star : Space3 → ℝ) q / (L u₁ : Space3 → ℝ) q))) =ᵐ[
              volume.restrict (Ω : Set Space3)]
          fun q ↦ ENNReal.ofReal (sec1GStarFun (q 0) - vStarFun q + vStarFun q * Real.log (r q)) :=
        hfun_ae.mono fun q hq ↦ congrArg ENNReal.ofReal hq
      rw [lintegral_congr_ae hae_ofReal]
      exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_of_continuous_on_cube
        ((hg_cont.sub hvStar_cont).add (hvStar_cont.mul hlogr_cont))) hnn_ae).symm
    rw [hl_eq, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hnn_ae)]
  have hjoint_min : ∀ u ∈ ({u₁, u₂} : Set (LpSpace Ω p)),
      IsJointVarRegMinimizer Ω p L f α u v_star ∧ IsVarRegMinimizer Ω p L f α u := by
    intro u hu_mem
    obtain ⟨hu_cone, hu_bv, -, -, hadj_u, htv_min, -⟩ := hprops u hu_mem
    have hLu_eq1 : L u = L u₁ := (isTVMinimizingSolution_iff.mp htv_min).2.2.1
    have hJ_fin : jointVarRegObjective Ω p L f α u v_star ≠ ⊤ := by
      rw [jointVarRegObjective_of_mem hu_cone (mem_l2ProbSimplex_iff.mp hvStar_simp).1 hu_bv,
        hLu_eq1, hkl_star]
      exact EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _))
        (EReal.coe_ne_top _)
    have hJ_le : ∀ u' ∈ lpNonnegCone Ω p, ∀ v' ∈ lpNonnegCone Ω 2,
        jointVarRegObjective Ω p L f α u v_star ≤ jointVarRegObjective Ω p L f α u' v' := by
      intro u' hu' v' hv'
      by_cases htop : jointVarRegObjective Ω p L f α u' v' = ⊤
      · rw [htop]; exact le_top
      have hbv' : TauCeti.MemBV volume Ω (u' : Space3 → ℝ) := by
        by_contra hnot; exact htop (jointVarRegObjective_of_not_mem fun h ↦ hnot h.2.2)
      rw [jointVarRegObjective_of_mem hu' hv' hbv'] at htop ⊢
      have hkl'_top : klDivergence Ω v' (L u') ≠ ⊤ := fun hk ↦ by
        rw [hk, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at htop; exact htop rfl
      have hsimp' : v' ∈ l2ProbSimplex Ω ∧ L u' ∈ l1ProbSimplex Ω := by
        by_contra hnot; exact hkl'_top (klDivergence_eq_top_of_not_mem hnot)
      have hac' : densityMeasure Ω v' ≪ densityMeasure Ω (L u') := by
        rw [klDivergence_of_mem hsimp'.1 hsimp'.2] at hkl'_top
        exact (InformationTheory.klDiv_ne_top_iff.mp
          (EReal.coe_ennreal_eq_top_iff.not.mp hkl'_top)).1
      obtain ⟨himp', hlin'⟩ := klDiv_densityMeasure_eq_lintegral hsimp'.1 hsimp'.2 hac'
      let kfun' : Space3 → ℝ := fun q ↦ (L u' : Space3 → ℝ) q *
        InformationTheory.klFun ((v' : Space3 → ℝ) q / (L u' : Space3 → ℝ) q)
      have hk'_nn : ∀ᵐ q ∂volume.restrict (Ω : Set Space3), 0 ≤ kfun' q := by
        filter_upwards [mem_lpNonnegCone_iff.mp hv',
          mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp hsimp'.2).1] with q hv0 hg0
        exact mul_nonneg hg0 (InformationTheory.klFun_nonneg (div_nonneg hv0 hg0))
      have hk'_int : IntegrableOn kfun' (Ω : Set Space3) volume := by
        refine ⟨((Lp.aestronglyMeasurable (L u')).aemeasurable.mul
          (InformationTheory.measurable_klFun.comp_aemeasurable
            ((Lp.aestronglyMeasurable v').aemeasurable.div
              (Lp.aestronglyMeasurable (L u')).aemeasurable))).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal hk'_nn]
        rw [klDivergence_of_mem hsimp'.1 hsimp'.2, hlin'] at hkl'_top
        exact lt_top_iff_ne_top.mpr (EReal.coe_ennreal_eq_top_iff.not.mp hkl'_top)
      have hkl'_eq : klDivergence Ω v' (L u') =
          ((∫ q in (Ω : Set Space3), kfun' q : ℝ) : EReal) := by
        rw [klDivergence_of_mem hsimp'.1 hsimp'.2, hlin',
          ← ofReal_integral_eq_lintegral_ofReal hk'_int hk'_nn, EReal.coe_ennreal_ofReal,
          max_eq_left (integral_nonneg_of_ae hk'_nn)]
      have hl2_sq : ∀ x : LpSpace Ω 2, ‖f - x‖ ^ 2 / 2 =
          ∫ q in (Ω : Set Space3), ((f : Space3 → ℝ) q - (x : Space3 → ℝ) q) ^ 2 / 2 := fun x ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_div]
        refine integral_congr_ae ((Lp.coeFn_sub f x).mono fun q hq ↦ ?_)
        simp only [hq, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]
      rw [jointVarRegObjective_of_mem hu_cone (mem_l2ProbSimplex_iff.mp hvStar_simp).1 hu_bv,
        hLu_eq1, hkl_star, hkl'_eq, hl2_sq v_star, hl2_sq v', ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have htv_diff : α * ((TauCeti.totalVariationOn volume Ω (u' : Space3 → ℝ)).toReal -
          (TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toReal) ≥
          α * adjointL1Linfty Ω p L μ_dag (u' - u) := by
        have hcoe_tr : ∀ (w : LpSpace Ω p), TauCeti.MemBV volume Ω (w : Space3 → ℝ) →
            (tvExtended Ω p w) =
              (((TauCeti.totalVariationOn volume Ω (w : Space3 → ℝ)).toReal : ℝ) : EReal) := by
          intro w hbw
          have h1 : (ENNReal.ofReal
              (TauCeti.totalVariationOn volume Ω (w : Space3 → ℝ)).toReal).toEReal =
              (TauCeti.totalVariationOn volume Ω (w : Space3 → ℝ)).toEReal := by
            rw [ENNReal.ofReal_toReal hbw.totalVariationOn_lt_top.ne]
          rw [tvExtended_of_memBV hbw, ← h1, EReal.coe_ennreal_ofReal,
            max_eq_left ENNReal.toReal_nonneg]
        have h1 : ((adjointL1Linfty Ω p L μ_dag u : ℝ) : EReal) =
            (((TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toReal : ℝ) : EReal) := by
          rw [hadj_u, hcoe_tr u hu_bv]
        have h2 : ((adjointL1Linfty Ω p L μ_dag u' : ℝ) : EReal) ≤
            (((TauCeti.totalVariationOn volume Ω (u' : Space3 → ℝ)).toReal : ℝ) : EReal) :=
          (hadj_le u').trans_eq (hcoe_tr u' hbv')
        rw [EReal.coe_eq_coe_iff] at h1
        rw [EReal.coe_le_coe_iff] at h2
        rw [map_sub]; nlinarith
      have hpt : ∀ᵐ q ∂volume.restrict (Ω : Set Space3),
          ((f : Space3 → ℝ) q - (v_star : Space3 → ℝ) q) ^ 2 / 2 +
            (sec1GStarFun (q 0) - vStarFun q + vStarFun q * Real.log (r q)) +
            ((1 - r q) * ((L u' : Space3 → ℝ) q - sec1GStarFun (q 0)) +
              (-lam1) * ((v' : Space3 → ℝ) q - vStarFun q)) ≤
          ((f : Space3 → ℝ) q - (v' : Space3 → ℝ) q) ^ 2 / 2 + kfun' q := by
        filter_upwards [hf_ae, hvStar_ae, mem_lpNonnegCone_iff.mp hv',
          mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp hsimp'.2).1, himp',
          ae_restrict_mem Ω.isOpen.measurableSet] with q hfq hvsq hv0 hg0 h0 hqΩ
        simp only [Pi.zero_apply] at hv0 hg0; rw [hfq, hvsq]
        have hrp : 0 < r q := by linarith [(hr_bounds q).1]
        have hkl_ineq : (sec1GStarFun (q 0) - vStarFun q + vStarFun q * Real.log (r q)) +
            (1 - r q) * ((L u' : Space3 → ℝ) q - sec1GStarFun (q 0)) +
            Real.log (r q) * ((v' : Space3 → ℝ) q - vStarFun q) ≤ kfun' q := by
          dsimp [kfun', vStarFun]; rw [InformationTheory.klFun_apply]
          rcases lt_or_eq_of_le hg0 with hg_pos' | hg_zero
          · rw [show (L u' : Space3 → ℝ) q * ((v' : Space3 → ℝ) q / (L u' : Space3 → ℝ) q *
                Real.log ((v' : Space3 → ℝ) q / (L u' : Space3 → ℝ) q) + 1 -
                (v' : Space3 → ℝ) q / (L u' : Space3 → ℝ) q) =
                (L u' : Space3 → ℝ) q - (v' : Space3 → ℝ) q +
                (v' : Space3 → ℝ) q * Real.log ((v' : Space3 → ℝ) q / (L u' : Space3 → ℝ) q) by
                  field_simp [hg_pos'.ne']; ring]
            rcases lt_or_eq_of_le hv0 with hv_pos' | hv_zero
            · have hlg := Real.log_le_sub_one_of_pos (div_pos (mul_pos hrp hg_pos') hv_pos')
              rw [Real.log_div (mul_pos hrp hg_pos').ne' hv_pos'.ne',
                Real.log_mul hrp.ne' hg_pos'.ne'] at hlg
              rw [Real.log_div hv_pos'.ne' hg_pos'.ne']
              have hmul := mul_le_mul_of_nonneg_left hlg hv_pos'.le
              have hrw_mul : (v' : Space3 → ℝ) q *
                  (r q * (L u' : Space3 → ℝ) q / (v' : Space3 → ℝ) q - 1) =
                  r q * (L u' : Space3 → ℝ) q - (v' : Space3 → ℝ) q := by
                field_simp [hv_pos'.ne']
              rw [hrw_mul] at hmul
              linarith
            · rw [← hv_zero]; simp only [zero_div, Real.log_zero, mul_zero, sub_zero, add_zero]
              nlinarith
          · have hv_zero : (v' : Space3 → ℝ) q = 0 := le_antisymm (h0 hg_zero.symm.le) hv0
            rw [← hg_zero, hv_zero]; simp; linarith
        have hsq : (fFun q - vStarFun q) ^ 2 / 2 + (vStarFun q - fFun q) *
            ((v' : Space3 → ℝ) q - vStarFun q) ≤ (fFun q - (v' : Space3 → ℝ) q) ^ 2 / 2 := by
          nlinarith [sq_nonneg ((v' : Space3 → ℝ) q - vStarFun q)]
        have hlink : vStarFun q - fFun q + Real.log (r q) = -lam1 := by dsimp [fFun]; ring
        linarith
      have hint_fvs : IntegrableOn (fun q ↦ ((f : Space3 → ℝ) q - (v_star : Space3 → ℝ) q) ^ 2 / 2)
          (Ω : Set Space3) volume := ((Lp.memLp (f - v_star)).integrable_sq.div_const 2).congr
        ((Lp.coeFn_sub f v_star).mono fun q hq ↦ by simp only [hq, Pi.sub_apply])
      have hint_fv' : IntegrableOn (fun q ↦ ((f : Space3 → ℝ) q - (v' : Space3 → ℝ) q) ^ 2 / 2)
          (Ω : Set Space3) volume := ((Lp.memLp (f - v')).integrable_sq.div_const 2).congr
        ((Lp.coeFn_sub f v').mono fun q hq ↦ by simp only [hq, Pi.sub_apply])
      have hint_ks : IntegrableOn
          (fun q ↦ sec1GStarFun (q 0) - vStarFun q + vStarFun q * Real.log (r q))
          (Ω : Set Space3) volume := integrableOn_of_continuous_on_cube
        ((hg_cont.sub hvStar_cont).add (hvStar_cont.mul hlogr_cont))
      have hint_g' : IntegrableOn
          (fun q ↦ (1 - r q) * ((L u' : Space3 → ℝ) q - sec1GStarFun (q 0)))
          (Ω : Set Space3) volume :=
        (((Lp.memLp (L u')).integrable le_rfl).sub
          (integrableOn_of_continuous_on_cube hg_cont)).bdd_mul
          (continuous_const.sub hr_cont).aestronglyMeasurable
          (Filter.Eventually.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hr_diff q)
      have hint_v' : IntegrableOn (fun q ↦ (-lam1) * ((v' : Space3 → ℝ) q - vStarFun q))
          (Ω : Set Space3) volume := (((Lp.memLp v').integrable (by norm_num)).sub
        (integrableOn_of_continuous_on_cube hvStar_cont)).const_mul (-lam1)
      have hint_mono := integral_mono_ae ((hint_fvs.add hint_ks).add (hint_g'.add hint_v'))
        (hint_fv'.add hk'_int) hpt
      have hA1 := integral_add (hint_fvs.add hint_ks) (hint_g'.add hint_v')
      have hA2 := integral_add hint_fvs hint_ks
      have hA3 := integral_add hint_g' hint_v'
      have hA4 := integral_add hint_fv' hk'_int
      simp only [Pi.add_apply] at hint_mono hA1 hA2 hA3 hA4
      have hIv : ∫ q in (Ω : Set Space3), (-lam1) * ((v' : Space3 → ℝ) q - vStarFun q) = 0 := by
        rw [integral_const_mul, integral_sub ((Lp.memLp v').integrable (by norm_num))
          (integrableOn_of_continuous_on_cube hvStar_cont), (mem_l2ProbSimplex_iff.mp hsimp'.1).2,
          ← integral_congr_ae hvStar_ae, (mem_l2ProbSimplex_iff.mp hvStar_simp).2,
          sub_self, mul_zero]
      have hIg : ∫ q in (Ω : Set Space3),
          (1 - r q) * ((L u' : Space3 → ℝ) q - sec1GStarFun (q 0)) =
          -α * adjointL1Linfty Ω p L μ_dag (u' - u) := by
        have hI1 : IntegrableOn
            (fun q ↦ sec1MuFun q * ((L u' : Space3 → ℝ) q - sec1GStarFun (q 0)))
            (Ω : Set Space3) volume :=
          (((Lp.memLp (L u')).integrable le_rfl).sub
            (integrableOn_of_continuous_on_cube hg_cont)).bdd_mul
            hmu_cont.aestronglyMeasurable
            (Filter.Eventually.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hmu_bnd q)
        have hI2 : IntegrableOn (fun q ↦ lam0 * ((L u' : Space3 → ℝ) q - sec1GStarFun (q 0)))
            (Ω : Set Space3) volume := (((Lp.memLp (L u')).integrable le_rfl).sub
          (integrableOn_of_continuous_on_cube hg_cont)).const_mul lam0
        rw [show (fun q ↦ (1 - r q) * ((L u' : Space3 → ℝ) q - sec1GStarFun (q 0))) =
            fun q ↦ (-α) * (sec1MuFun q * ((L u' : Space3 → ℝ) q - sec1GStarFun (q 0))) +
              lam0 * ((L u' : Space3 → ℝ) q - sec1GStarFun (q 0)) by ext q; dsimp [r, w]; ring,
          integral_add (hI1.const_mul (-α)) hI2, integral_const_mul, integral_const_mul,
          integral_sub ((Lp.memLp (L u')).integrable le_rfl)
            (integrableOn_of_continuous_on_cube hg_cont),
          (mem_l1ProbSimplex_iff.mp hsimp'.2).2, hg_int1, sub_self, mul_zero, add_zero]
        congr 1; rw [adjointL1Linfty_apply]; refine integral_congr_ae ?_
        filter_upwards [hmu_ae, Lp.coeFn_sub (L u') (L u), hLu1_ae] with q hmq hsub hLu1q
        rw [hmq, map_sub, hsub, Pi.sub_apply, hLu_eq1, hLu1q]
      linarith
    have hle_J : varRegObjective Ω p L f α u ≤ jointVarRegObjective Ω p L f α u v_star := by
      rw [varRegObjective_of_mem hu_cone hu_bv,
        jointVarRegObjective_of_mem hu_cone (mem_l2ProbSimplex_iff.mp hvStar_simp).1 hu_bv,
        infConvFidelity_apply]
      exact add_le_add (biInf_le (fun v : LpSpace Ω 2 ↦
        ((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v (L u))
        (mem_l2ProbSimplex_iff.mp hvStar_simp).1) le_rfl
    refine ⟨isJointVarRegMinimizer_iff.mpr ⟨hu_cone, (mem_l2ProbSimplex_iff.mp hvStar_simp).1,
      hJ_fin, hJ_le⟩, isVarRegMinimizer_iff.mpr ⟨hu_cone,
        (lt_of_le_of_lt hle_J (lt_top_iff_ne_top.mpr hJ_fin)).ne, fun u' hu' ↦ ?_⟩⟩
    by_cases hbv' : TauCeti.MemBV volume Ω (u' : Space3 → ℝ)
    · refine hle_J.trans ?_; rw [varRegObjective_of_mem hu' hbv', infConvFidelity_apply]
      have hinf : jointVarRegObjective Ω p L f α u v_star -
          ((α * (TauCeti.totalVariationOn volume Ω (u' : Space3 → ℝ)).toReal : ℝ) : EReal) ≤
          ⨅ v ∈ lpNonnegCone Ω 2,
            ((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v (L u') := by
        refine le_iInf₂ fun v' hv' ↦ ?_
        have hstep := hJ_le u' hu' v' hv'; rw [jointVarRegObjective_of_mem hu' hv' hbv'] at hstep
        exact EReal.sub_le_of_le_add hstep
      have hadd := add_le_add hinf
        (le_refl ((α * (TauCeti.totalVariationOn volume Ω (u' : Space3 → ℝ)).toReal : ℝ) : EReal))
      rwa [EReal.sub_add_cancel] at hadd
    · rw [varRegObjective_of_not_mem fun h ↦ hbv' h.2]; exact le_top
  obtain ⟨hJ1, hV1⟩ := hjoint_min u₁ (Set.mem_insert u₁ _)
  obtain ⟨hJ2, hV2⟩ := hjoint_min u₂ (Set.mem_insert_of_mem u₁ rfl)
  exact ⟨sec1L, sec1H, sec1L_props.1, sec1H_props.1, sec1L_props.2.2.2.1, sec1H_props.2.2.2.1,
    sec1L_props.2.1, sec1H_props.2.1, sec1L_props.2.2.1, sec1H_props.2.2.1,
    sec1L_props.2.2.2.2.2,
    fun x y₁ y₂ z hy₁ hy₂ ↦ sec1L_y_inv x y₁ y₂ z hy₁ hy₂,
    sec1H_props.2.2.2.2.2,
    ⟨0, by simp [Function.mem_support, sec1L_props.2.2.2.2.1, sec1H_props.2.2.2.2.1]⟩,
    hker, f, α, v_star, u₁, u₂, hf_simp, hα_pos, hvStar_simp, hne_u, hV1, hV2, hJ1, hJ2⟩

end Papers.arxiv_2108_03642
