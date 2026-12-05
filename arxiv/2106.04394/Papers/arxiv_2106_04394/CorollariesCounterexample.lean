module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay S. Rane, "A note on the 2-dual space
   of $L^p[0,1]$", arXiv:2106.04394, https://arxiv.org/abs/2106.04394. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04394.AntisymmKernelsAndCorollaries
public import Papers.arxiv_2106_04394.Theorem21Counterexample

/-!
# Disproof of Surjectivity in Corollaries 2 and 4

This module constructs an explicit antisymmetric bounded `2`-functional on `L^p[0, 1]`
(`2 ≤ p < ∞`, in particular `p = 2, q = 2`) using the measure-preserving half-interval swap
`σ` on `[0, 1]` and sign weight `sgn(1/2 - u)`:
`f_skew(x, y) = ∫ u : I, halfSign u * x u * y (halfShiftI u)`.
We prove that `f_skew` defines elements of both the Gähler `2`-dual and the Gunawan `2`-dual
spaces of `L^p[0, 1]` that admit no measurable integral-kernel representation, thereby disproving
the surjectivity claims in Corollaries 2 and 4 of Akshay S. Rane, *A note on the 2-dual space
of `L^p[0, 1]`*, `arXiv:2106.04394v1`.

## Main declarations

* `Papers.arxiv_2106_04394.halfShiftReal`, `Papers.arxiv_2106_04394.halfShiftI`,
  `Papers.arxiv_2106_04394.halfSign`: measure-preserving half-interval swap on `I = [0, 1]`
  and skew sign weight `sgn(1/2 - u)`.
* `Papers.arxiv_2106_04394.skewHalfSwapCLM`,
  `Papers.arxiv_2106_04394.skewHalfSwapCLM_apply`,
  `Papers.arxiv_2106_04394.skewHalfSwapCLM_antisymm`,
  `Papers.arxiv_2106_04394.skewHalfSwapGahlerDual`,
  `Papers.arxiv_2106_04394.skewHalfSwapGunawanDual`:
  antisymmetric continuous bilinear form `f_skew` on `L^p[0, 1]` (`2 ≤ p < ∞`) and its images in
  the Gähler and Gunawan `2`-duals.
* `Papers.arxiv_2106_04394.not_exists_kernel_skewHalfSwapGahlerDual`,
  `Papers.arxiv_2106_04394.not_exists_kernel_skewHalfSwapTwoFunctional`,
  `Papers.arxiv_2106_04394.not_exists_kernel_skewHalfSwapTwoFunctional_two`,
  `Papers.arxiv_2106_04394.not_surjective_lpAntisymmKernelToGahlerDualLI`,
  `Papers.arxiv_2106_04394.not_surjective_lpAntisymmKernelToGahlerDualLI_two`,
  `Papers.arxiv_2106_04394.not_surjective_lpAntisymmKernelToGunawanDualLI`,
  `Papers.arxiv_2106_04394.not_surjective_lpAntisymmKernelToGunawanDualLI_two`:
  non-kernel-representability and non-surjectivity in Corollaries 2 and 4 for `2 ≤ p < ∞` and
  at `p = 2, q = 2`.

## Source correspondence

* Section 2, Corollaries 2 and 4 (`main.tex`, lines 315--317 and 326--328): counterexample
  witnessing non-surjectivity of `lpAntisymmKernelToGahlerDualLI` and
  `lpAntisymmKernelToGunawanDualLI` for `2 ≤ p < ∞`.

## Formalization notes

* Corollaries 2 and 4 (`main.tex`, lines 315--317 and 326--328) deduce from Theorem 2.1 that
  the Gähler and Gunawan `2`-dual spaces of `L^p[0, 1]` are isometrically isomorphic to
  `Z_{[0,1] \times [0,1]}^q`. For every `2 ≤ p < ∞` (in particular `p = 2, q = 2`),
  `skewHalfSwapCLM` defines an element of both `2`-dual spaces not represented by any measurable
  kernel, so `lpAntisymmKernelToGahlerDualLI` and `lpAntisymmKernelToGunawanDualLI` are not
  surjective.
-/

public noncomputable section

open Filter MeasureTheory Set PaperLib
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_04394

/-! ### Disproof of Surjectivity in Corollaries 2 and 4 -/

section CounterexampleCorollaries2and4

/-- Half-interval swap map on `ℝ`: `t + 1/2` if `t < 1/2` and `t - 1/2` otherwise. -/
def halfShiftReal (t : ℝ) : ℝ :=
  if t < 1 / 2 then t + 1 / 2 else t - 1 / 2

private lemma halfShiftReal_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    halfShiftReal t ∈ Icc (0 : ℝ) 1 := by
  simp only [halfShiftReal, mem_Icc] at ht ⊢
  split_ifs with h <;> constructor <;> linarith

/-- Measure-preserving half-interval swap `σ` on `I = [0, 1]`. -/
def halfShiftI (u : I) : I :=
  ⟨halfShiftReal (u : ℝ), halfShiftReal_mem_Icc u.2⟩

/-- Skew sign weight on `I = [0, 1]`, equal to `1` on `[0, 1/2)` and `-1` on `[1/2, 1]`. -/
def halfSign (u : I) : ℝ :=
  if (u : ℝ) < 1 / 2 then 1 else -1

private lemma abs_halfSign (u : I) : |halfSign u| = 1 := by
  unfold halfSign; split_ifs <;> norm_num

private lemma measurable_halfShiftI : Measurable halfShiftI := by
  unfold halfShiftI halfShiftReal
  exact (Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    (measurable_subtype_coe.add measurable_const)
    (measurable_subtype_coe.sub measurable_const)).subtype_mk

private lemma halfShiftI_involutive_ae :
    ∀ᵐ u ∂(volume : Measure I), halfShiftI (halfShiftI u) = u := by
  have hnull : ({(1 : I)} : Set I)ᶜ ∈ ae (volume : Measure I) :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [hnull] with u hu
  have hne1 : (u : ℝ) ≠ 1 := fun h1 ↦ hu (mem_singleton_iff.mpr (Subtype.ext h1))
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hne1
  ext
  change halfShiftReal (halfShiftReal (u : ℝ)) = (u : ℝ)
  unfold halfShiftReal
  split_ifs with h1 h2 h3 <;> linarith

private lemma halfSign_halfShiftI_ae :
    ∀ᵐ u ∂(volume : Measure I), halfSign (halfShiftI u) = -halfSign u := by
  have hnull : ({(1 : I)} : Set I)ᶜ ∈ ae (volume : Measure I) :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [hnull] with u hu
  have hne1 : (u : ℝ) ≠ 1 := fun h1 ↦ hu (mem_singleton_iff.mpr (Subtype.ext h1))
  have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hne1
  change (if halfShiftReal (u : ℝ) < 1 / 2 then (1 : ℝ) else -1) =
    -(if (u : ℝ) < 1 / 2 then 1 else -1)
  rcases lt_or_ge (u : ℝ) (1 / 2) with hlt | hge
  · have h1 : halfShiftReal (u : ℝ) = (u : ℝ) + 1 / 2 := by
      unfold halfShiftReal; split_ifs with h'
      · rfl
      · exact absurd hlt h'
    have h2 : ¬ halfShiftReal (u : ℝ) < 1 / 2 := by linarith [u.2.1]
    split_ifs; norm_num
  · have h1 : halfShiftReal (u : ℝ) = (u : ℝ) - 1 / 2 := by
      unfold halfShiftReal; split_ifs with h'
      · exact absurd h' (not_lt.mpr hge)
      · rfl
    have h2 : halfShiftReal (u : ℝ) < 1 / 2 := by linarith
    have hnot : ¬ (u : ℝ) < 1 / 2 := not_lt.mpr hge
    split_ifs; norm_num

private lemma measurePreserving_halfShiftI :
    MeasurePreserving halfShiftI (volume : Measure I) (volume : Measure I) := by
  refine ⟨measurable_halfShiftI, ?_⟩
  refine Measure.ext fun s hs ↦ ?_
  have hemb : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [Measure.map_apply measurable_halfShiftI hs]
  change Measure.comap (Subtype.val : I → ℝ) volume (halfShiftI ⁻¹' s) =
    Measure.comap (Subtype.val : I → ℝ) volume s
  rw [hemb.comap_apply, hemb.comap_apply]
  let A : Set ℝ := (Subtype.val '' s) ∩ Ico (0 : ℝ) (1 / 2)
  let B : Set ℝ := (Subtype.val '' s) ∩ Ico (1 / 2 : ℝ) 1
  have hA_meas : MeasurableSet A := (hemb.measurableSet_image.mpr hs).inter measurableSet_Ico
  have hB_meas : MeasurableSet B := (hemb.measurableSet_image.mpr hs).inter measurableSet_Ico
  have hdisj_AB : Disjoint A B := by
    rw [Set.disjoint_left]; intro t hA hB; linarith [hA.2.2, hB.2.1]
  have hvol_s : (volume : Measure ℝ) (Subtype.val '' s) = volume (A ∪ B) := by
    refine le_antisymm ?_
      (measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left))
    calc (volume : Measure ℝ) (Subtype.val '' s)
        ≤ volume ((A ∪ B) ∪ ({(1 : ℝ)} : Set ℝ)) := by
          refine measure_mono fun t ht ↦ ?_
          obtain ⟨u, hu, rfl⟩ := ht
          by_cases h1 : (u : ℝ) = 1
          · exact Or.inr (mem_singleton_iff.mpr h1)
          · have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 h1
            rcases lt_or_ge (u : ℝ) (1 / 2) with hlt | hge
            · exact Or.inl (Or.inl ⟨⟨u, hu, rfl⟩, u.2.1, hlt⟩)
            · exact Or.inl (Or.inr ⟨⟨u, hu, rfl⟩, hge, hu1⟩)
      _ ≤ volume (A ∪ B) + volume ({(1 : ℝ)} : Set ℝ) := measure_union_le _ _
      _ = volume (A ∪ B) := by simp
  let P1 : Set ℝ := (fun t : ℝ ↦ t + 1 / 2) ⁻¹' B
  let P2 : Set ℝ := (fun t : ℝ ↦ t - 1 / 2) ⁻¹' A
  have hdisj_P : Disjoint P1 P2 := by
    rw [Set.disjoint_left]; intro t h1 h2
    simp only [P1, P2, mem_preimage, B, A, mem_inter_iff, mem_Ico] at h1 h2
    linarith [h1.2.1, h2.2.2]
  have hvol_pre : (volume : Measure ℝ) (Subtype.val '' (halfShiftI ⁻¹' s)) = volume (P1 ∪ P2) := by
    refine le_antisymm ?_ ?_
    · calc (volume : Measure ℝ) (Subtype.val '' (halfShiftI ⁻¹' s))
          ≤ volume ((P1 ∪ P2) ∪ ({(1 : ℝ)} : Set ℝ)) := by
            refine measure_mono fun t ht ↦ ?_
            obtain ⟨u, hu, rfl⟩ := ht
            simp only [mem_preimage] at hu
            by_cases h1 : (u : ℝ) = 1
            · exact Or.inr (mem_singleton_iff.mpr h1)
            · have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 h1
              rcases lt_or_ge (u : ℝ) (1 / 2) with hlt | hge
              · have hs1 : (halfShiftI u : ℝ) = (u : ℝ) + 1 / 2 := by
                  change halfShiftReal (u : ℝ) = (u : ℝ) + 1 / 2
                  unfold halfShiftReal; split_ifs with h'
                  · rfl
                  · exact absurd hlt h'
                refine Or.inl (Or.inl ?_)
                simp only [P1, mem_preimage, B, mem_inter_iff, mem_Ico, ← hs1]
                exact ⟨⟨halfShiftI u, hu, rfl⟩, by linarith [u.2.1], by linarith⟩
              · have hs2 : (halfShiftI u : ℝ) = (u : ℝ) - 1 / 2 := by
                  change halfShiftReal (u : ℝ) = (u : ℝ) - 1 / 2
                  unfold halfShiftReal; split_ifs with h'
                  · exact absurd h' (not_lt.mpr hge)
                  · rfl
                refine Or.inl (Or.inr ?_)
                simp only [P2, mem_preimage, A, mem_inter_iff, mem_Ico, ← hs2]
                exact ⟨⟨halfShiftI u, hu, rfl⟩, by linarith, by linarith⟩
        _ ≤ volume (P1 ∪ P2) + volume ({(1 : ℝ)} : Set ℝ) := measure_union_le _ _
        _ = volume (P1 ∪ P2) := by simp
    · refine measure_mono ?_
      rintro t (h1 | h2)
      · simp only [P1, mem_preimage, B, mem_inter_iff, mem_Ico] at h1
        obtain ⟨⟨u, hu, heq⟩, ht0, ht1⟩ := h1
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨⟨t, htI⟩, ?_, rfl⟩
        have hlt : t < 1 / 2 := by linarith
        have hshift : halfShiftI ⟨t, htI⟩ = u := by
          ext; change halfShiftReal t = (u : ℝ)
          unfold halfShiftReal; split_ifs with h'
          · exact heq.symm
          · exact absurd hlt h'
        rwa [mem_preimage, hshift]
      · simp only [P2, mem_preimage, A, mem_inter_iff, mem_Ico] at h2
        obtain ⟨⟨u, hu, heq⟩, ht0, ht1⟩ := h2
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨⟨t, htI⟩, ?_, rfl⟩
        have hge : ¬ t < 1 / 2 := by linarith
        have hshift : halfShiftI ⟨t, htI⟩ = u := by
          ext; change halfShiftReal t = (u : ℝ)
          unfold halfShiftReal; split_ifs with h'
          · exact absurd h' hge
          · exact heq.symm
        rwa [mem_preimage, hshift]
  have hP1 : (volume : Measure ℝ) P1 = volume B :=
    measure_preimage_add_right volume (1 / 2 : ℝ) B
  have hP2 : (volume : Measure ℝ) P2 = volume A := by
    have heq : P2 = (fun t : ℝ ↦ t + (-(1 / 2 : ℝ))) ⁻¹' A := by
      ext t; simp only [P2, mem_preimage, sub_eq_add_neg]
    rw [heq]; exact measure_preimage_add_right volume (-(1 / 2 : ℝ)) A
  rw [hvol_pre, hvol_s,
    measure_union hdisj_P (hA_meas.preimage (measurable_id.sub measurable_const)),
    measure_union hdisj_AB hB_meas, hP1, hP2, add_comm]

private lemma integral_comp_halfShiftI {g : I → ℝ} (hg : AEStronglyMeasurable g volume) :
    ∫ u : I, g (halfShiftI u) = ∫ v : I, g v := by
  have hg' : AEStronglyMeasurable g (Measure.map halfShiftI volume) := by
    rwa [measurePreserving_halfShiftI.map_eq]
  rw [← integral_map measurable_halfShiftI.aemeasurable hg', measurePreserving_halfShiftI.map_eq]

private lemma integrable_skewHalfSwap_mul {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (x y : Lp ℝ p (volume : Measure I)) :
    Integrable (fun u : I ↦ halfSign u * x u * y (halfShiftI u)) volume := by
  have hy : MemLp (fun u : I ↦ y (halfShiftI u)) p volume :=
    (Lp.memLp y).comp_measurePreserving measurePreserving_halfShiftI
  have hxy : Integrable (fun u : I ↦ x u * y (halfShiftI u)) volume :=
    ((Lp.memLp x).mono_exponent hp2).integrable_mul (hy.mono_exponent hp2)
  refine hxy.norm.mono' ?_ ?_
  · have hs : Measurable halfSign :=
      Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
        measurable_const measurable_const
    exact ((hs.mul (Lp.stronglyMeasurable x).measurable).mul
      ((Lp.stronglyMeasurable y).measurable.comp measurable_halfShiftI)).aestronglyMeasurable
  · refine Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_halfSign, one_mul, Real.norm_eq_abs, abs_mul]

private lemma abs_integral_skewHalfSwap_le {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (x y : Lp ℝ p (volume : Measure I)) :
    |∫ u : I, halfSign u * x u * y (halfShiftI u)| ≤ ‖x‖ * ‖y‖ := by
  have h1 : |∫ u : I, halfSign u * x u * y (halfShiftI u)| ≤
      ∫ u : I, |x u| * |y (halfShiftI u)| := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_halfSign, one_mul]
  have hnn : 0 ≤ ∫ u : I, |x u| * |y (halfShiftI u)| :=
    integral_nonneg fun u ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have henorm : ‖∫ u : I, |x u| * |y (halfShiftI u)|‖ₑ ≤
      eLpNorm (fun u : I ↦ |x u|) 2 volume *
        eLpNorm (fun u : I ↦ |y (halfShiftI u)|) 2 volume :=
    TauCeti.enorm_integral_mul_le (p := 2) (q := 2)
  have hx_norm : eLpNorm (fun u : I ↦ |x u|) 2 volume = eLpNorm x 2 volume := by
    simpa only [Real.norm_eq_abs] using
      eLpNorm_norm (x : I → ℝ) (Lp.aestronglyMeasurable x)
  have hy_norm : eLpNorm (fun u : I ↦ |y (halfShiftI u)|) 2 volume = eLpNorm y 2 volume := by
    have hsm : AEStronglyMeasurable (fun u : I ↦ y (halfShiftI u)) volume :=
      ((Lp.stronglyMeasurable y).measurable.comp measurable_halfShiftI).aestronglyMeasurable
    have h1' : eLpNorm (fun u : I ↦ |y (halfShiftI u)|) 2 volume =
        eLpNorm (fun u : I ↦ y (halfShiftI u)) 2 volume := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm (fun u : I ↦ y (halfShiftI u)) hsm
    rw [h1']
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable y) measurePreserving_halfShiftI
  have hx2 : eLpNorm x 2 volume ≤ eLpNorm x p volume := by
    simpa using eLpNorm_le_eLpNorm_of_exponent_le (μ := (volume : Measure I))
      (f := (x : I → ℝ)) hp2
  have hy2 : eLpNorm y 2 volume ≤ eLpNorm y p volume := by
    simpa using eLpNorm_le_eLpNorm_of_exponent_le (μ := (volume : Measure I))
      (f := (y : I → ℝ)) hp2
  have hfin : eLpNorm x p volume * eLpNorm y p volume ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top x) (Lp.eLpNorm_ne_top y)
  have hreal := ENNReal.toReal_mono hfin
    (henorm.trans (by rw [hx_norm, hy_norm]; exact mul_le_mul' hx2 hy2))
  rw [toReal_eNorm, Real.norm_eq_abs, abs_of_nonneg hnn, ENNReal.toReal_mul,
    ← Lp.norm_def, ← Lp.norm_def] at hreal
  exact h1.trans hreal

/-- Antisymmetric continuous bilinear form
`B_skew(x, y) = ∫ u : I, sgn(1 / 2 - u) * x(u) * y(σ(u))` on `L^p[0, 1]` (`2 ≤ p < ∞`), where
`σ` is the measure-preserving half-interval swap on `[0, 1]`. -/
def skewHalfSwapCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    Lp ℝ p (volume : Measure I) →L[ℝ] Lp ℝ p (volume : Measure I) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y : Lp ℝ p (volume : Measure I) ↦
        ∫ u : I, halfSign u * x u * y (halfShiftI u))
      (fun x₁ x₂ y ↦ by
        rw [← integral_add (integrable_skewHalfSwap_mul hp2 x₁ y)
          (integrable_skewHalfSwap_mul hp2 x₂ y)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add x₁ x₂] with u hu; rw [hu, Pi.add_apply]; ring)
      (fun c x y ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c x] with u hu
        rw [hu, Pi.smul_apply, smul_eq_mul]; ring)
      (fun x y₁ y₂ ↦ by
        rw [← integral_add (integrable_skewHalfSwap_mul hp2 x y₁)
          (integrable_skewHalfSwap_mul hp2 x y₂)]
        refine integral_congr_ae ?_
        have hae := measurePreserving_halfShiftI.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_add y₁ y₂)
        filter_upwards [hae] with u hu
        simp only [Function.comp_apply] at hu
        rw [hu, Pi.add_apply]; ring)
      (fun c x y ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hae := measurePreserving_halfShiftI.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_smul c y)
        filter_upwards [hae] with u hu
        simp only [Function.comp_apply] at hu
        rw [hu, Pi.smul_apply, smul_eq_mul]; ring))
    1
    (fun x y ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs, one_mul]
      exact abs_integral_skewHalfSwap_le hp2 x y)

@[simp, grind =]
theorem skewHalfSwapCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (x y : Lp ℝ p (volume : Measure I)) :
    skewHalfSwapCLM p hp2 x y = ∫ u : I, halfSign u * x u * y (halfShiftI u) := by
  simp [skewHalfSwapCLM]

theorem skewHalfSwapCLM_antisymm (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (x y : Lp ℝ p (volume : Measure I)) :
    skewHalfSwapCLM p hp2 x y = -skewHalfSwapCLM p hp2 y x := by
  simp only [skewHalfSwapCLM_apply]
  have haesm : AEStronglyMeasurable (fun u : I ↦ halfSign u * x u * y (halfShiftI u)) volume :=
    (integrable_skewHalfSwap_mul hp2 x y).aestronglyMeasurable
  calc (∫ u : I, halfSign u * x u * y (halfShiftI u))
      = ∫ v : I, halfSign (halfShiftI v) * x (halfShiftI v) * y (halfShiftI (halfShiftI v)) :=
        (integral_comp_halfShiftI haesm).symm
    _ = ∫ v : I, -(halfSign v * y v * x (halfShiftI v)) := by
        refine integral_congr_ae ?_
        filter_upwards [halfShiftI_involutive_ae, halfSign_halfShiftI_ae] with v hv1 hv2
        rw [hv1, hv2]; ring
    _ = -(∫ v : I, halfSign v * y v * x (halfShiftI v)) := integral_neg _

/-- Element of the Gähler `2`-dual space of `L^p[0, 1]` (`2 ≤ p < ∞`) induced by
`skewHalfSwapCLM p hp2`. -/
def skewHalfSwapGahlerDual (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp2 : 2 ≤ p) (hp : p ≠ ∞) :
    NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp) :=
  (lpGahlerDualEquivAntisymmBilin (p := p) (q := q) hp).symm
    ⟨skewHalfSwapCLM p hp2,
      NormedSpace.mem_antisymmBilinSubmodule_iff.mpr (skewHalfSwapCLM_antisymm p hp2)⟩

/-- Element of the Gunawan `2`-dual space of `L^p[0, 1]` (`2 ≤ p < ∞`) induced by
`skewHalfSwapCLM p hp2`. -/
def skewHalfSwapGunawanDual (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp2 : 2 ≤ p) (hp : p ≠ ∞) :
    NormedSpace.BoundedNFunctional (lpGunawanTwoNorm p hp) :=
  lpGahlerDualEquivGunawanDual p q hp (skewHalfSwapGahlerDual p q hp2 hp)

@[simp, grind =]
theorem skewHalfSwapGahlerDual_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp2 : 2 ≤ p) (hp : p ≠ ∞) (x y : Lp ℝ p (volume : Measure I)) :
    skewHalfSwapGahlerDual p q hp2 hp ![x, y] = ∫ u : I, halfSign u * x u * y (halfShiftI u) := by
  simp [skewHalfSwapGahlerDual, skewHalfSwapCLM_apply]

@[simp, grind =]
theorem skewHalfSwapGunawanDual_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp2 : 2 ≤ p) (hp : p ≠ ∞) (x y : Lp ℝ p (volume : Measure I)) :
    skewHalfSwapGunawanDual p q hp2 hp ![x, y] =
      ∫ u : I, halfSign u * x u * y (halfShiftI u) := by
  unfold skewHalfSwapGunawanDual
  rw [lpGahlerDualEquivGunawanDual_apply, skewHalfSwapGahlerDual_apply]

/-- Non-representability of `skewHalfSwapGahlerDual` by any measurable kernel `θ : I × I → ℝ`
for `2 ≤ p < ∞`. -/
theorem not_exists_kernel_skewHalfSwapGahlerDual (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp2 : 2 ≤ p) (hp : p ≠ ∞) :
    ¬ ∃ θ : I × I → ℝ, Measurable θ ∧
      ∀ x y : Lp ℝ p (volume : Measure I),
        ∫ v : I, lpKernelIntegral θ x v * y v = skewHalfSwapGahlerDual p q hp2 hp ![x, y] := by
  rintro ⟨θ, hθ_meas, hrep⟩
  have hae_of_lp : ∀ x : Lp ℝ p (volume : Measure I),
      lpKernelIntegral θ x =ᵐ[volume] fun v : I ↦ -halfSign v * x (halfShiftI v) := by
    intro x
    have hf_sm : StronglyMeasurable (lpKernelIntegral θ x) := by
      have hprod : StronglyMeasurable (fun z : I × I ↦ x z.1 * θ (z.1, z.2)) :=
        ((Lp.stronglyMeasurable x).comp_measurable measurable_fst).mul
          (hθ_meas.comp (measurable_fst.prodMk measurable_snd)).stronglyMeasurable
      have heq : lpKernelIntegral θ x = fun v : I ↦ ∫ u : I, x u * θ (u, v) :=
        funext fun v ↦ lpKernelIntegral_def θ x v
      rw [heq]; exact hprod.integral_prod_left
    have hg_int : Integrable (fun v : I ↦ -halfSign v * x (halfShiftI v)) volume := by
      have hx_shift : MemLp (fun v : I ↦ x (halfShiftI v)) p volume :=
        (Lp.memLp x).comp_measurePreserving measurePreserving_halfShiftI
      refine (hx_shift.integrable (Fact.out : 1 ≤ p)).norm.mono' ?_ ?_
      · have hs : Measurable halfSign :=
          Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
            measurable_const measurable_const
        exact (hs.neg.mul
          ((Lp.stronglyMeasurable x).measurable.comp measurable_halfShiftI)).aestronglyMeasurable
      · refine Eventually.of_forall fun v ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_halfSign, one_mul, Real.norm_eq_abs]
    refine ae_eq_of_forall_indicator_integral_eq hf_sm hg_int fun B hB ↦ ?_
    let yB := (memLp_indicator_const p hB.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top (volume : Measure I) B))).toLp (B.indicator 1)
    have hyB : (yB : I → ℝ) =ᵐ[volume] B.indicator 1 :=
      (memLp_indicator_const p hB.nullMeasurableSet (1 : ℝ)
        (Or.inr (measure_ne_top (volume : Measure I) B))).coeFn_toLp
    have h1 : (∫ v : I, lpKernelIntegral θ x v * B.indicator 1 v) =
        ∫ v : I, lpKernelIntegral θ x v * yB v :=
      integral_congr_ae (hyB.mono fun v hv ↦ by dsimp only; rw [hv])
    have haesm_B : AEStronglyMeasurable
        (fun u : I ↦ halfSign u * x u * B.indicator 1 (halfShiftI u)) volume := by
      have hs : Measurable halfSign :=
        Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
          measurable_const measurable_const
      exact ((hs.mul (Lp.stronglyMeasurable x).measurable).mul
        ((measurable_const.indicator hB).comp measurable_halfShiftI)).aestronglyMeasurable
    have h2 : (∫ v : I, (-halfSign v * x (halfShiftI v)) * B.indicator 1 v) =
        ∫ u : I, halfSign u * x u * yB (halfShiftI u) := by
      calc (∫ v : I, (-halfSign v * x (halfShiftI v)) * B.indicator 1 v)
          = ∫ v : I, halfSign (halfShiftI v) * x (halfShiftI v) *
              B.indicator 1 (halfShiftI (halfShiftI v)) := by
            refine integral_congr_ae ?_
            filter_upwards [halfShiftI_involutive_ae, halfSign_halfShiftI_ae] with v hv1 hv2
            rw [hv1, hv2]
        _ = ∫ u : I, halfSign u * x u * B.indicator 1 (halfShiftI u) :=
            integral_comp_halfShiftI haesm_B
        _ = ∫ u : I, halfSign u * x u * yB (halfShiftI u) := by
            have hyB_shift := measurePreserving_halfShiftI.quasiMeasurePreserving.ae_eq_comp hyB
            refine integral_congr_ae (hyB_shift.mono fun u hu ↦ ?_)
            simp only [Function.comp_apply] at hu; dsimp only; rw [← hu]
    rw [h1, h2, hrep x yB, skewHalfSwapGahlerDual_apply]
  let x₁ := (memLp_const (p := p) (μ := (volume : Measure I)) (1 : ℝ)).toLp (fun _ : I ↦ (1 : ℝ))
  have hx₁_coe : (x₁ : I → ℝ) =ᵐ[volume] fun _ : I ↦ (1 : ℝ) :=
    (memLp_const (p := p) (μ := (volume : Measure I)) (1 : ℝ)).coeFn_toLp
  have hae_one : ∀ᵐ v ∂(volume : Measure I), ∫ u : I, θ (u, v) = -halfSign v := by
    have hx₁_shift := measurePreserving_halfShiftI.quasiMeasurePreserving.ae_eq_comp hx₁_coe
    filter_upwards [hae_of_lp x₁, hx₁_coe, hx₁_shift] with v hv hv1 hv2
    have hcongr : lpKernelIntegral θ x₁ v = ∫ u : I, θ (u, v) := by
      rw [lpKernelIntegral_def]
      refine integral_congr_ae (hx₁_coe.mono fun u hu ↦ by simp [hu])
    simp only [Function.comp_apply] at hv2
    rw [← hcongr, hv, hv2]; ring
  have hae_dyad : ∀ (m : ℕ) (k : Fin (2 ^ m)), ∀ᵐ v ∂(volume : Measure I),
      ∫ u in dyadicUnitSubinterval m k.1, θ (u, v) =
        -halfSign v * (dyadicUnitSubinterval m k.1).indicator 1 (halfShiftI v) := by
    intro m k
    have hm := measurableSet_dyadicUnitSubinterval m k.1
    let xmk := (memLp_indicator_const p hm.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top (volume : Measure I) _))).toLp
        ((dyadicUnitSubinterval m k.1).indicator 1)
    have hxmk : (xmk : I → ℝ) =ᵐ[volume] (dyadicUnitSubinterval m k.1).indicator 1 :=
      (memLp_indicator_const p hm.nullMeasurableSet (1 : ℝ)
        (Or.inr (measure_ne_top (volume : Measure I) _))).coeFn_toLp
    have hxmk_shift := measurePreserving_halfShiftI.quasiMeasurePreserving.ae_eq_comp hxmk
    filter_upwards [hae_of_lp xmk, hxmk, hxmk_shift] with v hv hvk hvk_shift
    have hcongr : lpKernelIntegral θ xmk v = ∫ u in dyadicUnitSubinterval m k.1, θ (u, v) := by
      rw [lpKernelIntegral_def, ← integral_indicator hm]
      refine integral_congr_ae (hxmk.mono fun u hu ↦ ?_)
      dsimp only; rw [hu]; by_cases hu' : u ∈ dyadicUnitSubinterval m k.1 <;> simp [hu']
    simp only [Function.comp_apply] at hvk_shift
    rw [← hcongr, hv, hvk_shift]
  have hae_all : ∀ᵐ v ∂(volume : Measure I),
      (∫ u : I, θ (u, v) = -halfSign v) ∧
        ∀ (m : ℕ) (k : Fin (2 ^ m)),
          ∫ u in dyadicUnitSubinterval m k.1, θ (u, v) =
            -halfSign v * (dyadicUnitSubinterval m k.1).indicator 1 (halfShiftI v) :=
    hae_one.and (ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun k ↦ hae_dyad m k)
  obtain ⟨v₀, hv₀_one, hv₀_dyad⟩ := hae_all.exists
  have hsq : (-halfSign v₀) * (-halfSign v₀) = 1 := by
    unfold halfSign; split_ifs <;> norm_num
  refine not_exists_kernel_dyadic_averages_at (halfShiftI v₀)
    (g := fun u : I ↦ (-halfSign v₀) * θ (u, v₀)) ?_ ?_
  · rw [integral_const_mul, hv₀_one, hsq]
  · intro m k hk
    rw [integral_const_mul, hv₀_dyad m ⟨k, hk⟩, ← mul_assoc, hsq, one_mul]

/-- **Disproof of kernel representability in Corollaries 2 and 4**: for every `2 ≤ p < ∞`
(in particular `p = 2, q = 2`), the antisymmetric bounded `2`-functional
`f(x, y) = ∫ u : I, sgn(1 / 2 - u) * x(u) * y(σ(u))` belongs to both the Gähler `2`-dual
`BoundedNFunctional (lpGahlerTwoNorm p q hp)` and the Gunawan `2`-dual
`BoundedNFunctional (lpGunawanTwoNorm p hp)`, yet is not represented by any measurable kernel
`θ : I × I → ℝ`. -/
theorem not_exists_kernel_skewHalfSwapTwoFunctional (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp2 : 2 ≤ p) (hp : p ≠ ∞) :
    ∃ (fG : NormedSpace.BoundedNFunctional (lpGahlerTwoNorm p q hp))
      (fH : NormedSpace.BoundedNFunctional (lpGunawanTwoNorm p hp)),
      (∀ x y : Lp ℝ p (volume : Measure I), fG ![x, y] = fH ![x, y]) ∧
      ¬ ∃ θ : I × I → ℝ, Measurable θ ∧
        ∀ x y : Lp ℝ p (volume : Measure I),
          ∫ v : I, lpKernelIntegral θ x v * y v = fG ![x, y] :=
  ⟨skewHalfSwapGahlerDual p q hp2 hp, skewHalfSwapGunawanDual p q hp2 hp,
    fun x y ↦ by rw [skewHalfSwapGahlerDual_apply, skewHalfSwapGunawanDual_apply],
    not_exists_kernel_skewHalfSwapGahlerDual p q hp2 hp⟩

/-- Concrete Hilbert-space specialization (`p = 2, q = 2`) of
`not_exists_kernel_skewHalfSwapTwoFunctional`: the antisymmetric half-interval swap functional
belongs to both the Gähler and Gunawan `2`-duals of `L^2[0, 1]` yet is not induced by any
measurable kernel on `[0, 1] × [0, 1]`. -/
theorem not_exists_kernel_skewHalfSwapTwoFunctional_two :
    ∃ (fG : NormedSpace.BoundedNFunctional (lpGahlerTwoNorm 2 2 ENNReal.ofNat_ne_top))
      (fH : NormedSpace.BoundedNFunctional (lpGunawanTwoNorm 2 ENNReal.ofNat_ne_top)),
      (∀ x y : Lp ℝ 2 (volume : Measure I), fG ![x, y] = fH ![x, y]) ∧
      ¬ ∃ θ : I × I → ℝ, Measurable θ ∧
        ∀ x y : Lp ℝ 2 (volume : Measure I),
          ∫ v : I, lpKernelIntegral θ x v * y v = fG ![x, y] :=
  not_exists_kernel_skewHalfSwapTwoFunctional 2 2 le_rfl ENNReal.ofNat_ne_top

private lemma skewHalfSwapGahlerDual_not_mem_range (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp2 : 2 ≤ p) (hp : p ≠ ∞) (ζ : LpAntisymmKernelSpace p q)
    (hζ : lpAntisymmKernelToGahlerDual p q hp ζ = skewHalfSwapGahlerDual p q hp2 hp) : False := by
  obtain ⟨θ, _, hmk⟩ := (mem_lpAntisymmKernelSubmodule_iff p q).mp ζ.2
  have hθ : IsLpKernel p q θ.1 := (mem_lpKernelSubmodule_iff p q).mp θ.2
  refine not_exists_kernel_skewHalfSwapGahlerDual p q hp2 hp ⟨θ.1, hθ.1, fun x y ↦ ?_⟩
  have hcoe : (lpKernelOp p q θ.1 hθ x : I → ℝ) =ᵐ[volume] lpKernelIntegral θ.1 x :=
    coeFn_lpKernelOp θ.1 hθ x
  have hsub : ζ = ⟨Submodule.Quotient.mk θ, hmk.symm ▸ ζ.2⟩ := Subtype.ext hmk.symm
  calc (∫ v : I, lpKernelIntegral θ.1 x v * y v)
      = ∫ v : I, (lpKernelOp p q θ.1 hθ x) v * y v :=
        integral_congr_ae (hcoe.mono fun v hv ↦ by dsimp only; rw [hv])
    _ = lpKernelToCLM p q θ.1 hθ x y := by rw [lpKernelToCLM_apply]
    _ = (lpAntisymmKernelToAntisymmBilin p q hp ζ).1 x y := by
        rw [hsub, lpAntisymmKernelToAntisymmBilin_mk]
    _ = (lpAntisymmKernelToGahlerDual p q hp ζ) ![x, y] := by
        rw [lpAntisymmKernelToGahlerDual_apply]; rfl
    _ = skewHalfSwapGahlerDual p q hp2 hp ![x, y] := by rw [hζ]

/-- **Disproof of surjectivity in Corollary 2**: for every `2 ≤ p < ∞` with Hölder conjugate `q`,
the canonical isometric linear embedding `lpAntisymmKernelToGahlerDualLI p q hp` from
`(Z_{[0,1] \times [0,1]}^q, ‖·‖_{Z^q}^G)` into the Gähler `2`-dual space of `L^p[0, 1]` is not
surjective. -/
theorem not_surjective_lpAntisymmKernelToGahlerDualLI (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp2 : 2 ≤ p) (hp : p ≠ ∞) :
    ¬ Function.Surjective (lpAntisymmKernelToGahlerDualLI p q hp) := by
  intro hsurj
  obtain ⟨xG, hxG⟩ := hsurj (skewHalfSwapGahlerDual p q hp2 hp)
  exact skewHalfSwapGahlerDual_not_mem_range p q hp2 hp xG.toKernel
    (by simpa [lpAntisymmKernelToGahlerDualLI_apply] using hxG)

/-- Concrete Hilbert-space specialization (`p = 2, q = 2`) of
`not_surjective_lpAntisymmKernelToGahlerDualLI`. -/
theorem not_surjective_lpAntisymmKernelToGahlerDualLI_two :
    ¬ Function.Surjective (lpAntisymmKernelToGahlerDualLI 2 2 ENNReal.ofNat_ne_top) :=
  not_surjective_lpAntisymmKernelToGahlerDualLI 2 2 le_rfl ENNReal.ofNat_ne_top

/-- **Disproof of surjectivity in Corollary 4**: for every `2 ≤ p < ∞` with Hölder conjugate `q`,
the canonical isometric linear embedding `lpAntisymmKernelToGunawanDualLI p q hp` from
`(Z_{[0,1] \times [0,1]}^q, ‖·‖_{Z^q}^H)` into the Gunawan `2`-dual space of `L^p[0, 1]` is not
surjective. -/
theorem not_surjective_lpAntisymmKernelToGunawanDualLI (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp2 : 2 ≤ p) (hp : p ≠ ∞) :
    ¬ Function.Surjective (lpAntisymmKernelToGunawanDualLI p q hp) := by
  intro hsurj
  obtain ⟨xH, hxH⟩ := hsurj (skewHalfSwapGunawanDual p q hp2 hp)
  have heq : lpAntisymmKernelToGahlerDual p q hp xH.toKernel =
      skewHalfSwapGahlerDual p q hp2 hp :=
    (lpGahlerDualEquivGunawanDual p q hp).injective <| by
      rw [lpAntisymmKernelToGunawanDualLI_apply, lpAntisymmKernelToGunawanDual_apply] at hxH
      exact hxH
  exact skewHalfSwapGahlerDual_not_mem_range p q hp2 hp xH.toKernel heq

/-- Concrete Hilbert-space specialization (`p = 2, q = 2`) of
`not_surjective_lpAntisymmKernelToGunawanDualLI`. -/
theorem not_surjective_lpAntisymmKernelToGunawanDualLI_two :
    ¬ Function.Surjective (lpAntisymmKernelToGunawanDualLI 2 2 ENNReal.ofNat_ne_top) :=
  not_surjective_lpAntisymmKernelToGunawanDualLI 2 2 le_rfl ENNReal.ofNat_ne_top

end CounterexampleCorollaries2and4

end Papers.arxiv_2106_04394

end
