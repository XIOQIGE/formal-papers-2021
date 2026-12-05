module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "An alternative approach to sharp $L^1$ estimates for the dyadic maximal operator",
   arXiv:2104.03585 (v2), https://arxiv.org/abs/2104.03585. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03585.MainTheorem1
public import Papers.arxiv_2104_03585.TreeTruncation

import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Subtree Reduction for Maximal Set-Integrals

This module formalizes the subtree reduction lemmas used in Section 4 of Nikolidakis–Tolias
(`arXiv:2104.03585v2`, lines 621–675):

* `Papers.arxiv_2104_03585.setLIntegral_subtreeMeasure`: scaling identity for Lebesgue integrals
  against `subtreeMeasure μ I₀`.
* `Papers.arxiv_2104_03585.setIntegral_subtreeMeasure_of_nonneg`: scaling identity for Bochner
  integrals of nonnegative integrable functions against `subtreeMeasure μ I₀`.
* `Papers.arxiv_2104_03585.subtree_maximal_setIntegral_le`: subtree reduction bounding
  $\int_I \mathcal{M}_{\mathcal{T}}\psi\,d\mu \le \mu(I)(f_I + f_I\log(M/f_I))$ on any
  maximal tree set $I \in \mathcal{T}$ via `Theorem \ref{T1}` (`main.tex` lines 621–642).
* `Papers.arxiv_2104_03585.family_maximal_setIntegral_le`: Jensen aggregation of the subtree
  bound over an almost pairwise disjoint maximal subfamily $\mathcal{F} \subseteq \mathcal{T}$
  (`main.tex` lines 643–675).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2104_03585

section SubtreeReduction

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]

omit [IsProbabilityMeasure μ] [IsAtomless μ] in
/-- Lebesgue set-integral scaling identity on `subtreeMeasure μ I₀`. -/
lemma setLIntegral_subtreeMeasure {I₀ : Set X} (hI₀ : MeasurableSet I₀)
    (J : Set I₀) (f : X → ℝ≥0∞) :
    ∫⁻ x in J, f x.1 ∂(subtreeMeasure μ I₀) =
      (μ I₀)⁻¹ * ∫⁻ x in Subtype.val '' J, f x ∂μ := by
  rw [subtreeMeasure_def, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    setLIntegral_subtype hI₀]

omit [IsProbabilityMeasure μ] [IsAtomless μ] in
/-- Bochner set-integral scaling identity for nonnegative integrable functions on
`subtreeMeasure μ I₀`. -/
lemma setIntegral_subtreeMeasure_of_nonneg {I₀ : Set X} (hI₀ : MeasurableSet I₀)
    (hI₀_pos : 0 < μ I₀) (hI₀_fin : μ I₀ ≠ ⊤)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g μ) (J : Set I₀) (hJ : MeasurableSet J) :
    ∫ x in J, g x.1 ∂(subtreeMeasure μ I₀) =
      (μ I₀).toReal⁻¹ * ∫ x in Subtype.val '' J, g x ∂μ := by
  have : Fact (μ I₀ < ⊤) := ⟨hI₀_fin.lt_top⟩
  have hsub_int : Integrable (fun x : I₀ ↦ g x.1) (subtreeMeasure μ I₀) := by
    have h1 : ∫⁻ x : I₀, ‖g x.1‖ₑ ∂(subtreeMeasure μ I₀) < ⊤ := by
      rw [← setLIntegral_univ, setLIntegral_subtreeMeasure hI₀ univ (fun x ↦ ‖g x‖ₑ),
        image_univ, Subtype.range_coe]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hI₀_pos) hg_int.integrableOn.2
    exact ⟨(hg_meas.comp measurable_subtype_coe).aestronglyMeasurable, h1⟩
  have hlhs_eq := ofReal_integral_eq_lintegral_ofReal (hsub_int.integrableOn (s := J))
    (Eventually.of_forall fun x ↦ hg_nn x.1)
  have hrhs_eq := ofReal_integral_eq_lintegral_ofReal
    (hg_int.integrableOn (s := Subtype.val '' J)) (Eventually.of_forall hg_nn)
  have hlint : ENNReal.ofReal (∫ x in J, g x.1 ∂(subtreeMeasure μ I₀)) =
      ENNReal.ofReal ((μ I₀).toReal⁻¹ * ∫ x in Subtype.val '' J, g x ∂μ) := by
    rw [hlhs_eq, ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg), hrhs_eq,
      ← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hI₀_pos.ne')]
    rw [← setLIntegral_subtreeMeasure hI₀ J (fun x ↦ ENNReal.ofReal (g x))]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg hJ fun x _ ↦ hg_nn x.1)
    (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg ((MeasurableEmbedding.subtype_coe hI₀).measurableSet_image.mpr hJ)
        fun x _ ↦ hg_nn x))).mp hlint

/-- Subtree reduction (`main.tex` lines 591–612): on any element $I \in \mathcal{T}$ whose
average $\mathrm{Av}_I(\psi) = f_I$ dominates the averages on all strict ancestors
$J \supset I$ in $\mathcal{T}$,
$$\int_I \mathcal{M}_{\mathcal{T}}\psi\,d\mu \le \mu(I)\left(f_I + f_I\log\frac{M}{f_I}\right)$$
(with $0\log(M/0) := 0$). -/
theorem subtree_maximal_setIntegral_le (T : MeasurableTree μ)
    {I : Set X} (hI : I ∈ T.sets) {ψ : X → ℝ} {M : ℝ}
    (hψ_meas : Measurable ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_le : ∀ x, ψ x ≤ M) (hM : 0 < M)
    (hmax : ∀ J ∈ T.sets, I ⊂ J →
      (μ J).toReal⁻¹ * ∫ u in J, ψ u ∂μ ≤ (μ I).toReal⁻¹ * ∫ u in I, ψ u ∂μ) :
    ∫ x in I, dyadicTreeMaximalReal T ψ x ∂μ ≤
      (μ I).toReal *
        (let f_I := (μ I).toReal⁻¹ * ∫ u in I, ψ u ∂μ
         if f_I ≤ 0 then 0 else f_I + f_I * Real.log (M / f_I)) := by
  have : IsProbabilityMeasure (subtreeMeasure μ I) := T.isProbabilityMeasure_subtreeMeasure hI
  have : IsAtomless (subtreeMeasure μ I) := T.isAtomless_subtreeMeasure hI
  let T_I := T.restrict hI
  let ψ_I : I → ℝ := fun x ↦ ψ x.1
  have hI_meas := T.measurableSet hI
  have hI_pos := T.pos_measure I hI
  have hI_fin := measure_ne_top μ I
  have hI_toReal_pos : 0 < (μ I).toReal := ENNReal.toReal_pos hI_pos.ne' hI_fin
  have hψ_int : Integrable ψ μ :=
    Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hψ_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hψ_nn x)]; exact hψ_le x)
  have havg_real : ∀ {K : Set X}, K ∈ T.sets →
      ((μ K)⁻¹ * ∫⁻ u in K, ‖ψ u‖ₑ ∂μ).toReal = (μ K).toReal⁻¹ * ∫ u in K, ψ u ∂μ := by
    intro K hK
    have hK_meas := T.measurableSet hK
    have hlint : ∫⁻ u in K, ‖ψ u‖ₑ ∂μ = ENNReal.ofReal (∫ u in K, ψ u ∂μ) := by
      rw [setLIntegral_congr_fun hK_meas (fun u _ ↦ Real.eNorm_of_nonneg (hψ_nn u)),
        ← ofReal_integral_eq_lintegral_ofReal hψ_int.integrableOn (Eventually.of_forall hψ_nn)]
    rw [hlint, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (setIntegral_nonneg hK_meas fun u _ ↦ hψ_nn u)]
  have hmax_match : ∀ x : I, x.1 ∉ treeOverlapNull T →
      dyadicTreeMaximalReal T ψ x.1 = dyadicTreeMaximalReal T_I ψ_I x := by
    intro x hx
    have hsub_avg : ∀ J : Set I,
        (subtreeMeasure μ I J)⁻¹ * ∫⁻ y in J, ‖ψ_I y‖ₑ ∂(subtreeMeasure μ I) =
          (μ (Subtype.val '' J))⁻¹ * ∫⁻ u in Subtype.val '' J, ‖ψ u‖ₑ ∂μ := by
      intro J
      rw [setLIntegral_subtreeMeasure hI_meas J (fun u ↦ ‖ψ u‖ₑ), subtreeMeasure_def]
      rw [smul_apply, smul_eq_mul, (MeasurableEmbedding.subtype_coe hI_meas).comap_apply,
        ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hI_fin))
          (Or.inl (ENNReal.inv_ne_top.mpr hI_pos.ne')),
        inv_inv, mul_right_comm (μ I) (μ (Subtype.val '' J))⁻¹, ← mul_assoc (μ I),
        ENNReal.mul_inv_cancel hI_pos.ne' hI_fin, one_mul, mul_comm]
    have hM_lt : dyadicTreeMaximal T ψ x.1 < ⊤ :=
      (dyadicTreeMaximal_le_eLpNormEssSup T ψ x.1).trans_lt
        ((essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun y ↦ by
          dsimp only; rw [Real.eNorm_of_nonneg (hψ_nn y)]
          exact ENNReal.ofReal_le_ofReal (hψ_le y))).trans_lt ENNReal.ofReal_lt_top)
    have hMI_lt : dyadicTreeMaximal T_I ψ_I x < ⊤ :=
      (dyadicTreeMaximal_le_eLpNormEssSup T_I ψ_I x).trans_lt
        ((essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun y ↦ by
          dsimp only [ψ_I]; rw [Real.eNorm_of_nonneg (hψ_nn y.1)]
          exact ENNReal.ofReal_le_ofReal (hψ_le y.1))).trans_lt ENNReal.ofReal_lt_top)
    refine le_antisymm ?_ ?_
    · rw [dyadicTreeMaximalReal_def]
      refine ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg ?_
      rw [dyadicTreeMaximal_def]
      refine iSup₂_le fun K hK ↦ iSup_le fun hxK ↦ ?_
      have hnd : ¬ AEDisjoint μ K I := by
        intro hdisj
        apply hx
        exact mem_iUnion.mpr ⟨K, mem_iUnion.mpr ⟨hK,
          mem_iUnion.mpr ⟨I, mem_iUnion.mpr ⟨hI,
            mem_iUnion.mpr ⟨hdisj, ⟨hxK, x.2⟩⟩⟩⟩⟩⟩
      rcases T.subset_or_subset_of_not_aeDisjoint hK hI hnd with hKI | hIK
      · let J : Set I := Subtype.val ⁻¹' K
        have hJ_im : Subtype.val '' J = K := by
          ext u; simp only [J, mem_image, mem_preimage, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨hKI hu, hu⟩⟩
        have hJ_sets : J ∈ T_I.sets := by
          change Subtype.val '' J ∈ T.sets ∧ Subtype.val '' J ⊆ I
          rw [hJ_im]; exact ⟨hK, hKI⟩
        have hxJ : x ∈ J := hxK
        have hle1 : (μ K)⁻¹ * ∫⁻ u in K, ‖ψ u‖ₑ ∂μ ≤ dyadicTreeMaximal T_I ψ_I x := by
          rw [← hJ_im, ← hsub_avg J]
          exact avg_le_dyadicTreeMaximal hJ_sets hxJ
        rw [dyadicTreeMaximalReal_def, ENNReal.ofReal_toReal hMI_lt.ne]
        exact hle1
      · by_cases hEq : I = K
        · subst hEq
          have huniv_im : Subtype.val '' (univ : Set I) = I := by
            rw [image_univ, Subtype.range_coe]
          have hle1 : (μ I)⁻¹ * ∫⁻ u in I, ‖ψ u‖ₑ ∂μ ≤ dyadicTreeMaximal T_I ψ_I x := by
            conv_lhs => rw [← huniv_im, ← hsub_avg univ]
            exact avg_le_dyadicTreeMaximal T_I.univ_mem (mem_univ x)
          rw [dyadicTreeMaximalReal_def, ENNReal.ofReal_toReal hMI_lt.ne]
          exact hle1
        · have hssub : I ⊂ K := lt_of_le_of_ne hIK hEq
          have hK_fin : (μ K)⁻¹ * ∫⁻ u in K, ‖ψ u‖ₑ ∂μ ≠ ⊤ :=
            ((avg_le_dyadicTreeMaximal hK hxK).trans_lt hM_lt).ne
          rw [← ENNReal.ofReal_toReal_eq_iff.mpr hK_fin]
          refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mpr ?_
          rw [havg_real hK]
          refine (hmax K hK hssub).trans ?_
          rw [← havg_real hI]
          have huniv_im : Subtype.val '' (univ : Set I) = I := by
            rw [image_univ, Subtype.range_coe]
          have hle1 : (μ I)⁻¹ * ∫⁻ u in I, ‖ψ u‖ₑ ∂μ ≤ dyadicTreeMaximal T_I ψ_I x := by
            conv_lhs => rw [← huniv_im, ← hsub_avg univ]
            exact avg_le_dyadicTreeMaximal T_I.univ_mem (mem_univ x)
          exact ENNReal.toReal_mono hMI_lt.ne hle1
    · rw [dyadicTreeMaximalReal_def]
      refine ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg ?_
      rw [dyadicTreeMaximal_def]
      refine iSup₂_le fun J hJ ↦ iSup_le fun hxJ ↦ ?_
      rw [hsub_avg J, dyadicTreeMaximalReal_def, ENNReal.ofReal_toReal hM_lt.ne]
      exact avg_le_dyadicTreeMaximal hJ.1 (mem_image_of_mem Subtype.val hxJ)
  have hM_le : ∀ x, dyadicTreeMaximalReal T ψ x ≤ M := fun x ↦ by
    have h1 : dyadicTreeMaximal T ψ x ≤ ENNReal.ofReal M :=
      (dyadicTreeMaximal_le_eLpNormEssSup T ψ x).trans
        (essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun y ↦ by
          dsimp only; rw [Real.eNorm_of_nonneg (hψ_nn y)]
          exact ENNReal.ofReal_le_ofReal (hψ_le y)))
    simpa [dyadicTreeMaximalReal_def, ENNReal.toReal_ofReal hM.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  have hint_scale : ∫ x in I, dyadicTreeMaximalReal T ψ x ∂μ =
      (μ I).toReal * ∫ x : I, dyadicTreeMaximalReal T_I ψ_I x ∂(subtreeMeasure μ I) := by
    have hae_sub : ∀ᵐ x : I ∂(subtreeMeasure μ I),
        dyadicTreeMaximalReal T ψ x.1 = dyadicTreeMaximalReal T_I ψ_I x := by
      rw [ae_iff]
      have hsub_null :
          {x : I | ¬ dyadicTreeMaximalReal T ψ x.1 = dyadicTreeMaximalReal T_I ψ_I x} ⊆
            Subtype.val ⁻¹' treeOverlapNull T := by
        intro x hx
        by_contra hnot
        exact hx (hmax_match x hnot)
      refine nonpos_iff_eq_zero.mp ((measure_mono hsub_null).trans ?_)
      rw [subtreeMeasure_def, smul_apply, smul_eq_mul,
        (MeasurableEmbedding.subtype_coe hI_meas).comap_apply,
        image_preimage_eq_inter_range, Subtype.range_coe]
      have h0 : μ (treeOverlapNull T ∩ I) = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono inter_subset_left).trans
          (measure_treeOverlapNull T).le)
      rw [h0, mul_zero]
    have hsub_int : ∫ x : I, dyadicTreeMaximalReal T ψ x.1 ∂(subtreeMeasure μ I) =
        (μ I).toReal⁻¹ * ∫ x in I, dyadicTreeMaximalReal T ψ x ∂μ := by
      rw [← setIntegral_univ,
        setIntegral_subtreeMeasure_of_nonneg hI_meas hI_pos hI_fin
          (measurable_dyadicTreeMaximalReal T ψ)
          (fun _ ↦ ENNReal.toReal_nonneg)
          (Integrable.mono' (g := fun _ ↦ M) (integrable_const M)
            (measurable_dyadicTreeMaximalReal T ψ).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              rw [dyadicTreeMaximalReal_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]
              exact hM_le x))
          univ MeasurableSet.univ,
        image_univ, Subtype.range_coe]
    rw [integral_congr_ae (EventuallyEq.symm hae_sub), hsub_int, ← mul_assoc,
      mul_inv_cancel₀ hI_toReal_pos.ne', one_mul]
  let f_I : ℝ := (μ I).toReal⁻¹ * ∫ u in I, ψ u ∂μ
  have hf_I_eq : ∫ x : I, ψ_I x ∂(subtreeMeasure μ I) = f_I := by
    rw [← setIntegral_univ,
      setIntegral_subtreeMeasure_of_nonneg hI_meas hI_pos hI_fin hψ_meas hψ_nn hψ_int
        univ MeasurableSet.univ,
      image_univ, Subtype.range_coe]
  have hf_I_nn : 0 ≤ f_I := mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (setIntegral_nonneg hI_meas fun _ _ ↦ hψ_nn _)
  have hf_I_le : f_I ≤ M := by
    dsimp [f_I]
    rw [inv_mul_le_iff₀ hI_toReal_pos]
    have hconst : ∫ _ in I, M ∂μ = (μ I).toReal * M := by
      rw [setIntegral_const, smul_eq_mul]; rfl
    rw [← hconst]
    exact setIntegral_mono_on hψ_int.integrableOn (integrableOn_const (by simp)) hI_meas
      fun x _ ↦ hψ_le x
  rw [hint_scale]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  change ∫ x : I, dyadicTreeMaximalReal T_I ψ_I x ∂(subtreeMeasure μ I) ≤
    if f_I ≤ 0 then 0 else f_I + f_I * Real.log (M / f_I)
  by_cases hf0 : f_I ≤ 0
  · simp only [hf0, ↓reduceIte]
    have hf_zero : f_I = 0 := le_antisymm hf0 hf_I_nn
    have hψ_ae0 : ψ_I =ᵐ[subtreeMeasure μ I] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg (fun x : I ↦ hψ_nn x.1)
        (Integrable.mono' (g := fun _ ↦ M) (integrable_const M)
          (hψ_meas.comp measurable_subtype_coe).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (hψ_nn x.1)]; exact hψ_le x.1))]
      exact hf_I_eq.trans hf_zero
    have hmax_ae0 : dyadicTreeMaximalReal T_I ψ_I =ᵐ[subtreeMeasure μ I] 0 := by
      have hcongr_eq := dyadicTreeMaximal_congr_ae T_I hψ_ae0
      refine Eventually.of_forall fun x ↦ ?_
      have h0 : dyadicTreeMaximal T_I (0 : I → ℝ) x = 0 := by
        rw [dyadicTreeMaximal_def]
        simp
      simp [dyadicTreeMaximalReal_def, hcongr_eq, h0]
    rw [integral_congr_ae hmax_ae0]
    simp
  · push Not at hf0
    simp only [not_le.mpr hf0, ↓reduceIte]
    have hψ_I_meas : Measurable ψ_I := hψ_meas.comp measurable_subtype_coe
    have hψ_I_nn : ∀ x : I, 0 ≤ ψ_I x := fun x ↦ hψ_nn x.1
    have hψ_I_le : ∀ x : I, ψ_I x ≤ M := fun x ↦ hψ_le x.1
    have hψ_I_int : Integrable ψ_I (subtreeMeasure μ I) :=
      Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hψ_I_meas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hψ_I_nn x)]; exact hψ_I_le x)
    have hess_le_M : eLpNormEssSup ψ_I (subtreeMeasure μ I) ≤ ENNReal.ofReal M :=
      essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.eNorm_of_nonneg (hψ_I_nn x)]
        exact ENNReal.ofReal_le_ofReal (hψ_I_le x))
    have hbdd_I : eLpNormEssSup ψ_I (subtreeMeasure μ I) < ⊤ :=
      hess_le_M.trans_lt ENNReal.ofReal_lt_top
    let M₁_I : ℝ := (eLpNormEssSup ψ_I (subtreeMeasure μ I)).toReal
    let M₂_I : ℝ := essInf ψ_I (subtreeMeasure μ I)
    have hM₁_eq : eLpNormEssSup ψ_I (subtreeMeasure μ I) = ENNReal.ofReal M₁_I :=
      (ENNReal.ofReal_toReal hbdd_I.ne).symm
    have hM₁_le_M : M₁_I ≤ M := by
      simpa [M₁_I, ENNReal.toReal_ofReal hM.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hess_le_M
    have hM₂_nn : 0 ≤ M₂_I := essInf_nonneg_of_nonneg hψ_I_nn hbdd_I
    have hae_ge_M₂ : ∀ᵐ x : I ∂(subtreeMeasure μ I), M₂_I ≤ ψ_I x := by
      by_contra hnot
      rw [ae_iff] at hnot
      have hpos : 0 < subtreeMeasure μ I {x : I | ¬ M₂_I ≤ ψ_I x} := pos_iff_ne_zero.mpr hnot
      have hsub_u : {x : I | ψ_I x < M₂_I} =
          ⋃ n : ℕ, {x : I | ψ_I x < M₂_I - 1 / ((n : ℝ) + 1)} := by
        ext x; simp only [mem_ofPred_eq, mem_iUnion]
        refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
          exact ⟨n, by linarith⟩
        · exact lt_trans hn (by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity])
      have hconv : Tendsto
          (fun n : ℕ ↦ subtreeMeasure μ I {x : I | ψ_I x < M₂_I - 1 / ((n : ℝ) + 1)})
          atTop (𝓝 (subtreeMeasure μ I {x : I | ψ_I x < M₂_I})) := by
        rw [hsub_u]
        refine tendsto_measure_iUnion_atTop fun m n hmn x hx ↦ ?_
        simp only [mem_ofPred_eq] at hx ⊢
        have hle_div : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
      have hlt_eq : {x : I | ¬ M₂_I ≤ ψ_I x} = {x : I | ψ_I x < M₂_I} := by ext x; simp [not_le]
      rw [hlt_eq] at hpos
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hconv).1 0 hpos).exists
      have hne_ess : {a : ℝ | subtreeMeasure μ I {x : I | ψ_I x < a} = 0}.Nonempty := by
        refine ⟨0, ?_⟩
        have hemp : {x : I | ψ_I x < 0} = ∅ := by ext x; simp [not_lt.mpr (hψ_I_nn x)]
        simp [hemp]
      have hlt_sSup : M₂_I - 1 / ((n : ℝ) + 1) <
          sSup {a : ℝ | subtreeMeasure μ I {x : I | ψ_I x < a} = 0} := by
        rw [← essInf_eq_sSup]
        linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
      obtain ⟨a, ha0, ha_gt⟩ := exists_lt_of_lt_csSup hne_ess hlt_sSup
      exact hn.ne' (nonpos_iff_eq_zero.mp ((measure_mono
        (fun _ hx ↦ lt_trans hx ha_gt)).trans ha0.le))
    have hM₂_le_f : M₂_I ≤ f_I := by
      rw [← hf_I_eq]
      calc M₂_I = ∫ _ : I, M₂_I ∂(subtreeMeasure μ I) := by simp
        _ ≤ ∫ x : I, ψ_I x ∂(subtreeMeasure μ I) :=
            integral_mono_ae (integrable_const M₂_I) hψ_I_int hae_ge_M₂
    have hf_le_M₁ : f_I ≤ M₁_I := by
      rw [← hf_I_eq]
      have hae_le : ∀ᵐ x : I ∂(subtreeMeasure μ I), ψ_I x ≤ M₁_I := by
        refine (ae_le_eLpNormEssSup (f := ψ_I) (μ := subtreeMeasure μ I)).mono fun x hx ↦ ?_
        rw [hM₁_eq, Real.eNorm_of_nonneg (hψ_I_nn x),
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx
        exact hx
      calc ∫ x : I, ψ_I x ∂(subtreeMeasure μ I)
          ≤ ∫ _ : I, M₁_I ∂(subtreeMeasure μ I) :=
            integral_mono_ae hψ_I_int (integrable_const M₁_I) hae_le
        _ = M₁_I := by simp
    have hadm_I : ψ_I ∈ AdmissibleClassWithEssInf (subtreeMeasure μ I) M₁_I f_I M₂_I :=
      ⟨hψ_I_meas, hψ_I_nn, hM₁_eq, hf_I_eq, rfl⟩
    by_cases hM₂_eq : M₂_I = f_I
    · have hae_ge : ∀ᵐ x : I ∂(subtreeMeasure μ I), f_I ≤ ψ_I x := hM₂_eq ▸ hae_ge_M₂
      have hψ_ae_const : ψ_I =ᵐ[subtreeMeasure μ I] fun _ ↦ f_I := by
        have hdiff_zero : (fun x : I ↦ ψ_I x - f_I) =ᵐ[subtreeMeasure μ I] 0 := by
          rw [← integral_eq_zero_iff_of_nonneg_ae (hae_ge.mono fun _ hx ↦ sub_nonneg.mpr hx)
            (hψ_I_int.sub (integrable_const f_I)),
            integral_sub hψ_I_int (integrable_const f_I), hf_I_eq, integral_const]
          simp
        exact hdiff_zero.mono fun _ hx ↦ sub_eq_zero.mp hx
      have hmax_ae_const : dyadicTreeMaximalReal T_I ψ_I =ᵐ[subtreeMeasure μ I] fun _ ↦ f_I := by
        have hcongr_eq := dyadicTreeMaximal_congr_ae T_I hψ_ae_const
        refine Eventually.of_forall fun x ↦ ?_
        have hconst_max : dyadicTreeMaximal T_I (fun _ : I ↦ f_I) x = ENNReal.ofReal f_I := by
          refine le_antisymm ?_ ?_
          · refine (dyadicTreeMaximal_le_eLpNormEssSup T_I (fun _ : I ↦ f_I) x).trans ?_
            rw [eLpNormEssSup_const _ (IsProbabilityMeasure.ne_zero _), Real.eNorm_of_nonneg hf0.le]
          · have havg := avg_le_dyadicTreeMaximal (T := T_I) (ϕ := fun _ : I ↦ f_I)
              T_I.univ_mem (mem_univ x)
            simpa [measure_univ, Real.eNorm_of_nonneg hf0.le] using havg
        simp [dyadicTreeMaximalReal_def, hcongr_eq, hconst_max, ENNReal.toReal_ofReal hf0.le]
      rw [integral_congr_ae hmax_ae_const, integral_const]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      have hlog_nn : 0 ≤ f_I * Real.log (M / f_I) :=
        mul_nonneg hf0.le (Real.log_nonneg ((one_le_div hf0).mpr hf_I_le))
      linarith
    · have hM₂_lt_f : M₂_I < f_I := lt_of_le_of_ne hM₂_le_f hM₂_eq
      have hf_lt_M₁ : f_I < M₁_I := by
        by_contra hle_f
        push Not at hle_f
        have hM₁_eq_f : M₁_I = f_I := le_antisymm hle_f hf_le_M₁
        have hae_le : ∀ᵐ x : I ∂(subtreeMeasure μ I), ψ_I x ≤ f_I := by
          refine (ae_le_eLpNormEssSup (f := ψ_I) (μ := subtreeMeasure μ I)).mono fun x hx ↦ ?_
          rw [hM₁_eq, hM₁_eq_f, Real.eNorm_of_nonneg (hψ_I_nn x),
            ENNReal.ofReal_le_ofReal_iff hf0.le] at hx
          exact hx
        have hψ_ae_const : ψ_I =ᵐ[subtreeMeasure μ I] fun _ ↦ f_I := by
          have hdiff_zero : (fun x : I ↦ f_I - ψ_I x) =ᵐ[subtreeMeasure μ I] 0 := by
            rw [← integral_eq_zero_iff_of_nonneg_ae (hae_le.mono fun _ hx ↦ sub_nonneg.mpr hx)
              ((integrable_const f_I).sub hψ_I_int),
              integral_sub (integrable_const f_I) hψ_I_int, hf_I_eq, integral_const]
            simp
          exact hdiff_zero.mono fun _ hx ↦ (sub_eq_zero.mp hx).symm
        have hess_eq_f : M₂_I = f_I := by
          dsimp [M₂_I]
          rw [essInf_congr_ae hψ_ae_const, essInf_const']
        exact hM₂_eq hess_eq_f
      have hT1 := sSup_integral_dyadicTreeMaximal_withEssInf_eq T_I hf_lt_M₁ hM₂_lt_f hM₂_nn
      have hub_T1 :
          ∫ x : I, dyadicTreeMaximalReal T_I ψ_I x ∂(subtreeMeasure μ I) ≤
            f_I + (f_I - M₂_I) * Real.log ((M₁_I - M₂_I) / (f_I - M₂_I)) := by
        rw [← hT1]
        refine le_csSup ⟨M₁_I, ?_⟩ ⟨ψ_I, hadm_I, rfl⟩
        rintro val ⟨ϕ', hϕ', rfl⟩
        obtain ⟨_, _, hessSup', _, _⟩ := hϕ'
        have hle_M₁ : ∀ x : I, dyadicTreeMaximalReal T_I ϕ' x ≤ M₁_I := fun x ↦ by
          have h1 : dyadicTreeMaximal T_I ϕ' x ≤ ENNReal.ofReal M₁_I :=
            (dyadicTreeMaximal_le_eLpNormEssSup T_I ϕ' x).trans (by rw [hessSup'])
          simpa [dyadicTreeMaximalReal_def, ENNReal.toReal_ofReal (hf0.trans hf_lt_M₁).le] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        have hint' : Integrable (dyadicTreeMaximalReal T_I ϕ') (subtreeMeasure μ I) :=
          Integrable.mono' (g := fun _ ↦ M₁_I) (integrable_const M₁_I)
            (measurable_dyadicTreeMaximalReal T_I ϕ').aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              rw [dyadicTreeMaximalReal_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]
              exact hle_M₁ x)
        calc ∫ x : I, dyadicTreeMaximalReal T_I ϕ' x ∂(subtreeMeasure μ I)
            ≤ ∫ _ : I, M₁_I ∂(subtreeMeasure μ I) :=
              integral_mono_ae hint' (integrable_const M₁_I) (Eventually.of_forall hle_M₁)
          _ = M₁_I := by simp
      by_cases hM_eq_f : M = f_I
      · have hM₁_eq_f : M₁_I = f_I := le_antisymm (hM₁_le_M.trans hM_eq_f.le) hf_le_M₁
        linarith
      · have hf_lt_M : f_I < M := lt_of_le_of_ne hf_I_le (Ne.symm hM_eq_f)
        have hstep1 : (f_I - M₂_I) * Real.log ((M₁_I - M₂_I) / (f_I - M₂_I)) ≤
            (f_I - M₂_I) * Real.log ((M - M₂_I) / (f_I - M₂_I)) :=
          mul_le_mul_of_nonneg_left
            (Real.log_le_log (div_pos (by linarith) (by linarith))
              (div_le_div_of_nonneg_right (by linarith) (by linarith)))
            (by linarith)
        have hstep2 := entropyRatio_le_zero_endpoint hM₂_nn hM₂_lt_f hf_lt_M
        linarith

/-- Jensen aggregation of `subtree_maximal_setIntegral_le` over an almost pairwise disjoint
subfamily $\mathcal{F} \subseteq \mathcal{T}$ of maximal tree sets (`main.tex` lines 613–644). -/
theorem family_maximal_setIntegral_le (T : MeasurableTree μ)
    {ℱ : Set (Set X)} (hℱ_sub : ℱ ⊆ T.sets) (hℱ_disj : ℱ.Pairwise (AEDisjoint μ))
    {ψ : X → ℝ} {M : ℝ}
    (hψ_meas : Measurable ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_le : ∀ x, ψ x ≤ M) (hM : 0 < M)
    (hmax : ∀ I ∈ ℱ, ∀ J ∈ T.sets, I ⊂ J →
      (μ J).toReal⁻¹ * ∫ u in J, ψ u ∂μ ≤ (μ I).toReal⁻¹ * ∫ u in I, ψ u ∂μ) :
    ∫ x in ⋃₀ ℱ, dyadicTreeMaximalReal T ψ x ∂μ ≤
      ∫ x in ⋃₀ ℱ, ψ x ∂μ +
        (if ∫ x in ⋃₀ ℱ, ψ x ∂μ ≤ 0 then 0
         else (∫ x in ⋃₀ ℱ, ψ x ∂μ) *
           Real.log (M * (μ (⋃₀ ℱ)).toReal / ∫ x in ⋃₀ ℱ, ψ x ∂μ)) := by
  have hℱ_cnt : ℱ.Countable := T.sets_countable.mono hℱ_sub
  have _ : Countable ℱ := hℱ_cnt.to_subtype
  have hψ_int : Integrable ψ μ :=
    Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hψ_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hψ_nn x)]; exact hψ_le x)
  have hMψ_meas : Measurable (dyadicTreeMaximalReal T ψ) := measurable_dyadicTreeMaximalReal T ψ
  have hMψ_le : ∀ x, dyadicTreeMaximalReal T ψ x ≤ M := fun x ↦ by
    have h1 : dyadicTreeMaximal T ψ x ≤ ENNReal.ofReal M :=
      (dyadicTreeMaximal_le_eLpNormEssSup T ψ x).trans
        (essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun y ↦ by
          dsimp only; rw [Real.eNorm_of_nonneg (hψ_nn y)]
          exact ENNReal.ofReal_le_ofReal (hψ_le y)))
    simpa [dyadicTreeMaximalReal_def, ENNReal.toReal_ofReal hM.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  have hMψ_int : Integrable (dyadicTreeMaximalReal T ψ) μ :=
    Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hMψ_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [dyadicTreeMaximalReal_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hMψ_le x)
  have hdisj_sub : Pairwise (Function.onFun (AEDisjoint μ) fun I : ℱ ↦ I.1) :=
    fun a b hab ↦ hℱ_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
  have hmeas_sub : ∀ I : ℱ, NullMeasurableSet I.1 μ := fun I ↦
    (T.measurableSet (hℱ_sub I.2)).nullMeasurableSet
  have hvol_U : (μ (⋃₀ ℱ)).toReal = ∑' I : ℱ, (μ I.1).toReal := by
    rw [T.measure_sUnion_eq_tsum hℱ_sub hℱ_disj,
      ENNReal.tsum_toReal_eq (fun I : ℱ ↦ measure_ne_top μ I.1)]
  have hint_Mψ_U : ∫ x in ⋃₀ ℱ, dyadicTreeMaximalReal T ψ x ∂μ =
      ∑' I : ℱ, ∫ x in I.1, dyadicTreeMaximalReal T ψ x ∂μ := by
    rw [sUnion_eq_iUnion, integral_iUnion_ae hmeas_sub hdisj_sub hMψ_int.integrableOn]
  have hint_ψ_U : ∫ x in ⋃₀ ℱ, ψ x ∂μ = ∑' I : ℱ, ∫ x in I.1, ψ x ∂μ := by
    rw [sUnion_eq_iUnion, integral_iUnion_ae hmeas_sub hdisj_sub hψ_int.integrableOn]
  let f_I : ℱ → ℝ := fun I ↦ (μ I.1).toReal⁻¹ * ∫ u in I.1, ψ u ∂μ
  let ent_I : ℱ → ℝ := fun I ↦
    if f_I I ≤ 0 then 0 else f_I I * Real.log (M / f_I I)
  have hf_I_nn : ∀ I : ℱ, 0 ≤ f_I I := fun I ↦
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg (T.measurableSet (hℱ_sub I.2)) fun _ _ ↦ hψ_nn _)
  have hf_I_le : ∀ I : ℱ, f_I I ≤ M := fun I ↦ by
    dsimp [f_I]
    have hpos := ENNReal.toReal_pos (T.pos_measure I.1 (hℱ_sub I.2)).ne' (measure_ne_top μ I.1)
    rw [inv_mul_le_iff₀ hpos]
    have hconst : ∫ _ in I.1, M ∂μ = (μ I.1).toReal * M := by
      rw [setIntegral_const, smul_eq_mul]; rfl
    rw [← hconst]
    exact setIntegral_mono_on hψ_int.integrableOn (integrableOn_const (by simp))
      (T.measurableSet (hℱ_sub I.2)) fun x _ ↦ hψ_le x
  have hterm_le : ∀ I : ℱ,
      ∫ x in I.1, dyadicTreeMaximalReal T ψ x ∂μ ≤
        ∫ x in I.1, ψ x ∂μ + (μ I.1).toReal * ent_I I := by
    intro I
    have hsub := subtree_maximal_setIntegral_le T (hℱ_sub I.2) hψ_meas hψ_nn hψ_le hM (hmax I.1 I.2)
    have hpos := ENNReal.toReal_pos (T.pos_measure I.1 (hℱ_sub I.2)).ne' (measure_ne_top μ I.1)
    have hmul_f : (μ I.1).toReal * f_I I = ∫ u in I.1, ψ u ∂μ := by
      dsimp [f_I]; field_simp [hpos.ne']
    dsimp only [ent_I, f_I] at hf_I_nn ⊢
    dsimp only at hsub
    split_ifs at hsub with hf0
    · simp only [hf0, ↓reduceIte, mul_zero, add_zero]
      have hf_eq0 : (μ I.1).toReal⁻¹ * ∫ u in I.1, ψ u ∂μ = 0 := le_antisymm hf0 (hf_I_nn I)
      have hint0 : ∫ u in I.1, ψ u ∂μ = 0 := by
        have hmul_f' : (μ I.1).toReal * ((μ I.1).toReal⁻¹ * ∫ u in I.1, ψ u ∂μ) =
            ∫ u in I.1, ψ u ∂μ := by field_simp [hpos.ne']
        rw [← hmul_f', hf_eq0, mul_zero]
      linarith
    · simp only [hf0, ↓reduceIte]
      linarith
  have hsum_μ : Summable (fun I : ℱ ↦ (μ I.1).toReal) :=
    ENNReal.summable_toReal (by
      rw [← T.measure_sUnion_eq_tsum hℱ_sub hℱ_disj]
      exact measure_ne_top μ _)
  have hsum_ψ : Summable (fun I : ℱ ↦ ∫ x in I.1, ψ x ∂μ) := by
    have hrew : (fun I : ℱ ↦ ∫ x in I.1, ψ x ∂μ) = fun I : ℱ ↦ (μ I.1).toReal * f_I I := by
      ext I
      have hpos := ENNReal.toReal_pos (T.pos_measure I.1 (hℱ_sub I.2)).ne' (measure_ne_top μ I.1)
      dsimp [f_I]; field_simp [hpos.ne']
    rw [hrew]
    exact Summable.of_nonneg_of_le (fun I ↦ mul_nonneg ENNReal.toReal_nonneg (hf_I_nn I))
      (fun I ↦ mul_le_mul_of_nonneg_left (hf_I_le I) ENNReal.toReal_nonneg)
      (hsum_μ.mul_right M)
  have hsum_ent : Summable (fun I : ℱ ↦ (μ I.1).toReal * ent_I I) := by
    have hent_le_M : ∀ I : ℱ, ent_I I ≤ M := fun I ↦ by
      dsimp [ent_I]; split_ifs with hf0
      · exact hM.le
      · push Not at hf0
        have hlog : Real.log (M / f_I I) ≤ M / f_I I - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hM hf0)
        calc f_I I * Real.log (M / f_I I)
            ≤ f_I I * (M / f_I I - 1) := mul_le_mul_of_nonneg_left hlog hf0.le
          _ = M - f_I I := by field_simp [hf0.ne']
          _ ≤ M := by linarith
    exact Summable.of_nonneg_of_le
      (fun I ↦ mul_nonneg ENNReal.toReal_nonneg (by
        dsimp [ent_I]; split_ifs with hf0
        · exact le_rfl
        · push Not at hf0
          exact mul_nonneg hf0.le (Real.log_nonneg ((one_le_div hf0).mpr (hf_I_le I)))))
      (fun I ↦ mul_le_mul_of_nonneg_left (hent_le_M I) ENNReal.toReal_nonneg)
      (hsum_μ.mul_right M)
  have hsum_Mψ : Summable (fun I : ℱ ↦ ∫ x in I.1, dyadicTreeMaximalReal T ψ x ∂μ) :=
    Summable.of_nonneg_of_le
      (fun I ↦ setIntegral_nonneg (T.measurableSet (hℱ_sub I.2)) fun _ _ ↦ ENNReal.toReal_nonneg)
      hterm_le (hsum_ψ.add hsum_ent)
  have htsum_bound : ∫ x in ⋃₀ ℱ, dyadicTreeMaximalReal T ψ x ∂μ ≤
      ∫ x in ⋃₀ ℱ, ψ x ∂μ + ∑' I : ℱ, (μ I.1).toReal * ent_I I := by
    rw [hint_Mψ_U, hint_ψ_U, ← Summable.tsum_add hsum_ψ hsum_ent]
    exact hsum_Mψ.tsum_le_tsum hterm_le (hsum_ψ.add hsum_ent)
  refine htsum_bound.trans (add_le_add_right ?_ _)
  set F_U := ∫ x in ⋃₀ ℱ, ψ x ∂μ
  set V_U := (μ (⋃₀ ℱ)).toReal
  have hFU_nn : 0 ≤ F_U := setIntegral_nonneg
    (MeasurableSet.sUnion hℱ_cnt fun I hI ↦ T.measurableSet (hℱ_sub hI)) fun _ _ ↦ hψ_nn _
  by_cases hFU0 : F_U ≤ 0
  · simp only [hFU0, ↓reduceIte]
    have hFU_eq0 : F_U = 0 := le_antisymm hFU0 hFU_nn
    have hAll0 : ∀ I : ℱ, (μ I.1).toReal * ent_I I = 0 := by
      intro I
      have hterm_nn : ∀ J : ℱ, 0 ≤ ∫ x in J.1, ψ x ∂μ := fun J ↦
        setIntegral_nonneg (T.measurableSet (hℱ_sub J.2)) fun _ _ ↦ hψ_nn _
      have hJ0 : ∫ x in I.1, ψ x ∂μ = 0 :=
        le_antisymm ((Summable.le_tsum hsum_ψ I fun J _ ↦ hterm_nn J).trans_eq
          (hint_ψ_U.symm.trans hFU_eq0)) (hterm_nn I)
      have hfI0 : f_I I = 0 := by dsimp [f_I]; rw [hJ0, mul_zero]
      simp [ent_I, hfI0]
    simp [hAll0]
  · push Not at hFU0
    simp only [not_le.mpr hFU0, ↓reduceIte]
    have hVU_pos : 0 < V_U := by
      by_contra hVU0
      push Not at hVU0
      have hVU_eq0 : V_U = 0 := le_antisymm hVU0 ENNReal.toReal_nonneg
      dsimp [V_U] at hVU_eq0
      have hVU_or := (ENNReal.toReal_eq_zero_iff (μ (⋃₀ ℱ))).mp hVU_eq0
      have hμU0 : μ (⋃₀ ℱ) = 0 := hVU_or.resolve_right (measure_ne_top μ _)
      have hFU_eq0 : F_U = 0 := by
        dsimp [F_U]; rw [setIntegral_measure_zero _ hμU0]
      linarith
    let w : ℱ → ℝ := fun I ↦ (μ I.1).toReal / V_U
    have hw_nn : ∀ I : ℱ, 0 ≤ w I := fun _ ↦ div_nonneg ENNReal.toReal_nonneg hVU_pos.le
    have hw_sum : Summable w := hsum_μ.div_const V_U
    have hw_one : ∑' I : ℱ, w I = 1 := by
      dsimp [w]; rw [tsum_div_const, ← hvol_U, div_self hVU_pos.ne']
    let t₀ : ℝ := F_U / V_U
    have ht₀_pos : 0 < t₀ := div_pos hFU0 hVU_pos
    have ht₀_eq : ∑' I : ℱ, w I * f_I I = t₀ := by
      have hrew : (fun I : ℱ ↦ w I * f_I I) = fun I : ℱ ↦ (∫ u in I.1, ψ u ∂μ) / V_U := by
        ext I
        have hpos := ENNReal.toReal_pos (T.pos_measure I.1 (hℱ_sub I.2)).ne' (measure_ne_top μ I.1)
        dsimp [w, f_I]; field_simp [hpos.ne', hVU_pos.ne']
      rw [hrew, tsum_div_const, ← hint_ψ_U]
    have hjensen := tsum_mul_log_div_le hM hw_nn hw_sum hw_one hf_I_nn hf_I_le ht₀_pos ht₀_eq
    have hmul_V : ∑' I : ℱ, (μ I.1).toReal * ent_I I =
        V_U * ∑' I : ℱ, w I * ent_I I := by
      rw [← tsum_mul_left]
      refine tsum_congr fun I ↦ ?_
      dsimp [w, ent_I]; field_simp [hVU_pos.ne']
    rw [hmul_V]
    calc V_U * ∑' I : ℱ, w I * ent_I I
        ≤ V_U * (t₀ * Real.log (M / t₀)) := mul_le_mul_of_nonneg_left hjensen hVU_pos.le
      _ = F_U * Real.log (M * V_U / F_U) := by
          dsimp [t₀]; field_simp [hVU_pos.ne', hFU0.ne']

end SubtreeReduction

end Papers.arxiv_2104_03585
