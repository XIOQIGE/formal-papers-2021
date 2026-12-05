module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.BackwardProblem

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Solutions by Transposition (`Section 4`, `Definition 5.2` & Well-Posedness Theorem)

This module formalizes `Definition 5.2` and the Transposition Well-Posedness Theorem
(`main.tex:1109-1186`) of `arXiv:2103.08260`:
* Isometric zero extension `extendZeroLpCLM` and norm-continuous measure-preserving shift-reflection
  `shiftReflectLp` on `L²(ℝ)`.
* `Definition 5.2` (`IsTranspositionSolution`) and the explicit transposition operators
  `transpositionState` and `transpositionVel`.
* `C¹([0, T]; V⁻¹_a(Ω)) ∩ C([0, T]; L²(Ω))` regularity, uniqueness
  (`IsTranspositionSolution.unique`), linearity (`transposition_linear`), and the uniform
  `L^∞(0, T)` continuous dependence bound (`transposition_well_posedness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter Function MeasureTheory Set TopologicalSpace TauCeti TauCeti.Semigroups
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Zero extension / shift-reflection on `L²(ℝ)` and explicit transposition construction -/

section TranspositionConstruction

variable {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)

private lemma ite_pos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by simp [hc]

private lemma ite_neg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (hc : ¬ c) :
    (if c then a else b) = b := by simp [hc]

private lemma memLp_extendZero (T : ℝ) (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    MemLp ((Ioo 0 T).indicator (f : ℝ → ℝ)) 2 (volume : Measure ℝ) := by
  have hm : AEStronglyMeasurable ((Ioo 0 T).indicator (f : ℝ → ℝ)) (volume : Measure ℝ) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2 (Lp.memLp f).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  have hsq : (fun t ↦ ((Ioo 0 T).indicator (f : ℝ → ℝ) t) ^ 2) =
      (Ioo 0 T).indicator (fun t ↦ (f t) ^ 2) := by
    ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [ht]
  rw [hsq, integrable_indicator_iff measurableSet_Ioo]
  exact (Lp.memLp f).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)

/-- Isometric zero-extension continuous linear map `L²(0, T) →L[ℝ] L²(ℝ)`. -/
def extendZeroLpCLM (T : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_extendZero T f).toLp _
      map_add' := fun f g ↦ by
        ext1
        have h1 := (memLp_extendZero T (f + g)).coeFn_toLp
        have hfg_ae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo 0 T →
            ((f + g : Lp ℝ 2 (volume.restrict (Ioo 0 T))) : ℝ → ℝ) t = f t + g t :=
          (ae_restrict_iff' measurableSet_Ioo).1 (Lp.coeFn_add f g)
        have h3 := (Lp.coeFn_add ((memLp_extendZero T f).toLp _)
          ((memLp_extendZero T g).toLp _)).trans
          ((memLp_extendZero T f).coeFn_toLp.add (memLp_extendZero T g).coeFn_toLp)
        filter_upwards [h1, hfg_ae, h3] with t ht1 htfg ht3
        dsimp only [Pi.add_apply] at ht1 ht3 ⊢
        rw [ht1, ht3]
        by_cases ht : t ∈ Ioo 0 T
        · rw [indicator_of_mem ht, indicator_of_mem ht, indicator_of_mem ht, htfg ht]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, indicator_of_notMem ht, add_zero]
      map_smul' := fun c f ↦ by
        ext1
        have h1 := (memLp_extendZero T (c • f)).coeFn_toLp
        have hcf_ae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo 0 T →
            ((c • f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) : ℝ → ℝ) t = c * f t :=
          (ae_restrict_iff' measurableSet_Ioo).1 (Lp.coeFn_smul c f)
        have h3 := (Lp.coeFn_smul c ((memLp_extendZero T f).toLp _)).trans
          ((memLp_extendZero T f).coeFn_toLp.const_smul c)
        filter_upwards [h1, hcf_ae, h3] with t ht1 htcf ht3
        dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at ht1 ht3 ⊢
        rw [ht1, ht3]
        by_cases ht : t ∈ Ioo 0 T
        · rw [indicator_of_mem ht, indicator_of_mem ht, htcf ht]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero] }
    1
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hsq : ‖(memLp_extendZero T f).toLp _‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq f]
        have hae : (fun t ↦ ‖((memLp_extendZero T f).toLp _ : ℝ → ℝ) t‖ ^ 2) =ᵐ[
            (volume : Measure ℝ)] (Ioo 0 T).indicator (fun t ↦ ‖(f : ℝ → ℝ) t‖ ^ 2) := by
          filter_upwards [(memLp_extendZero T f).coeFn_toLp] with t ht
          rw [ht]
          by_cases hmem : t ∈ Ioo 0 T <;> simp [hmem]
        rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hsq).le)

lemma norm_extendZeroLpCLM_le (T : ℝ) (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    ‖extendZeroLpCLM T f‖ ≤ ‖f‖ := by
  calc
    ‖extendZeroLpCLM T f‖ ≤ ‖extendZeroLpCLM T‖ * ‖f‖ := (extendZeroLpCLM T).le_opNorm f
    _ ≤ 1 * ‖f‖ :=
        mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

lemma extendZeroLpCLM_ae (T : ℝ) (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    (extendZeroLpCLM T f : ℝ → ℝ) =ᵐ[(volume : Measure ℝ)] (Ioo 0 T).indicator (f : ℝ → ℝ) :=
  (memLp_extendZero T f).coeFn_toLp

/-- Measure-preserving shift-reflection `r ↦ s - r` on `L²(ℝ)`. -/
def shiftReflectLp (s : ℝ) : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun r : ℝ ↦ s - r)
    ((volume : Measure ℝ).measurePreserving_sub_left s)).toContinuousLinearMap

lemma norm_shiftReflectLp (s : ℝ) (F : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖shiftReflectLp s F‖ = ‖F‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun r : ℝ ↦ s - r)
    ((volume : Measure ℝ).measurePreserving_sub_left s)).norm_map F

lemma shiftReflectLp_ae (s : ℝ) (F : Lp ℝ 2 (volume : Measure ℝ)) :
    (shiftReflectLp s F : ℝ → ℝ) =ᵐ[(volume : Measure ℝ)] fun r ↦ F (s - r) :=
  Lp.coeFn_compMeasurePreserving F ((volume : Measure ℝ).measurePreserving_sub_left s)

lemma continuous_shiftReflectLp (F : Lp ℝ 2 (volume : Measure ℝ)) :
    Continuous (fun s : ℝ ↦ shiftReflectLp s F) := by
  let Φ : ℝ → C(ℝ, ℝ) := fun s ↦ ⟨fun r ↦ s - r, by fun_prop⟩
  have hΦ : Continuous Φ := ContinuousMap.continuous_of_continuous_uncurry Φ <| by
    dsimp only [Φ, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    fun_prop
  exact ((continuous_const (y := F)).compMeasurePreservingLp hΦ
    (fun s ↦ (volume : Measure ℝ).measurePreserving_sub_left s) ENNReal.ofNat_ne_top).congr
    fun _ ↦ rfl

/-- Restriction `L²(0, T) →L[ℝ] L²(0, s)` for `s ≤ T`. -/
private def restrictIooLpCLM {s T : ℝ} (hsT : s ≤ T) :
    Lp ℝ 2 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 s)) :=
  let hsub : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right hsT
  let hmono : (volume : Measure ℝ).restrict (Ioo 0 s) ≤ (volume : Measure ℝ).restrict (Ioo 0 T) :=
    Measure.restrict_mono hsub le_rfl
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_measure hmono).toLp f
      map_add' := fun f g ↦ by
        ext1
        have hsub_ae := ae_mono hmono
        filter_upwards [((Lp.memLp (f + g)).mono_measure hmono).coeFn_toLp,
          hsub_ae (Lp.coeFn_add f g),
          Lp.coeFn_add (((Lp.memLp f).mono_measure hmono).toLp f)
            (((Lp.memLp g).mono_measure hmono).toLp g),
          ((Lp.memLp f).mono_measure hmono).coeFn_toLp,
          ((Lp.memLp g).mono_measure hmono).coeFn_toLp]
          with t h1 hfg h3 hf hg
        dsimp only [Pi.add_apply] at *
        rw [h1, hfg, h3, hf, hg]
      map_smul' := fun c f ↦ by
        ext1
        have hsub_ae := ae_mono hmono
        filter_upwards [((Lp.memLp (c • f)).mono_measure hmono).coeFn_toLp,
          hsub_ae (Lp.coeFn_smul c f),
          Lp.coeFn_smul c (((Lp.memLp f).mono_measure hmono).toLp f),
          ((Lp.memLp f).mono_measure hmono).coeFn_toLp]
          with t h1 hcf h3 hf
        dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at *
        rw [h1, hcf, h3, hf] }
    1
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      have hsq : ‖((Lp.memLp f).mono_measure hmono).toLp f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq f]
        have hae : (fun t ↦ ‖(((Lp.memLp f).mono_measure hmono).toLp f : ℝ → ℝ) t‖ ^ 2) =ᵐ[
            volume.restrict (Ioo 0 s)] fun t ↦ ‖(f : ℝ → ℝ) t‖ ^ 2 := by
          filter_upwards [((Lp.memLp f).mono_measure hmono).coeFn_toLp] with t ht
          rw [ht]
        rw [integral_congr_ae hae]
        exact setIntegral_mono_set (Lp.memLp f).norm.integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq)

/-- Reversed zero-extended left backward trace `StateSpace V →L[ℝ] L²(ℝ)`. -/
private def revTraceLeftCLM {T : ℝ} (hT : 0 < T) :
    StateSpace V →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (shiftReflectLp T).comp ((extendZeroLpCLM T).comp (backwardTraceLeftCLM V hT))

/-- Reversed zero-extended right backward trace `StateSpace V →L[ℝ] L²(ℝ)`. -/
private def revTraceRightCLM {T : ℝ} (hT : 0 < T) :
    StateSpace V →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (shiftReflectLp T).comp ((extendZeroLpCLM T).comp (backwardTraceRightCLM V hT))

private lemma backwardOrbit_subtype_eq (T : ℝ) (W_s : (waveOperator V).domain) {u τ : ℝ}
    (h : u - T = τ) :
    (⟨backwardOrbit V T (W_s : StateSpace V) u,
        waveGroup_mem_waveDomain V W_s (u - T)⟩ : waveDomain V) =
      ⟨waveGroup V τ (W_s : StateSpace V), waveGroup_mem_waveDomain V W_s τ⟩ :=
  Subtype.ext ((backwardOrbit_def V T (W_s : StateSpace V) u).trans
    (congrArg (fun θ ↦ waveGroup V θ (W_s : StateSpace V)) h))

private lemma revTraceLeftCLM_ae_of_domain {T : ℝ} (hT : 0 < T) (W_s : (waveOperator V).domain) :
    (revTraceLeftCLM V hT (W_s : StateSpace V) : ℝ → ℝ) =ᵐ[(volume : Measure ℝ)]
      (Ioo 0 T).indicator fun r ↦ domainTraceLeft V
        ⟨waveGroup V (-r) (W_s : StateSpace V), waveGroup_mem_waveDomain V W_s (-r)⟩ := by
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left T
  have h1 := shiftReflectLp_ae T (extendZeroLpCLM T (backwardTraceLeftCLM V hT W_s))
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp
    (extendZeroLpCLM_ae T (backwardTraceLeftCLM V hT W_s))
  have hdom : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioo 0 T →
      backwardTraceLeftCLM V hT (W_s : StateSpace V) u =
      domainTraceLeft V ⟨backwardOrbit V T (W_s : StateSpace V) u,
        waveGroup_mem_waveDomain V W_s (u - T)⟩ :=
    (ae_restrict_iff' measurableSet_Ioo).1 (backwardTraceLeftCLM_ae_of_domain V hT W_s)
  have h3 := hmp.quasiMeasurePreserving.ae hdom
  filter_upwards [h1, h2, h3] with r hr1 hr2 hr3
  dsimp only [revTraceLeftCLM, ContinuousLinearMap.comp_apply, Function.comp_apply] at hr1 hr2 hr3 ⊢
  rw [hr1, hr2]
  have hmem_iff : T - r ∈ Ioo 0 T ↔ r ∈ Ioo 0 T := by
    simp only [mem_Ioo]; constructor <;> intro ⟨h0, h1⟩ <;> constructor <;> linarith
  by_cases hr : r ∈ Ioo 0 T
  · have hTr : T - r ∈ Ioo 0 T := hmem_iff.2 hr
    rw [indicator_of_mem hTr, indicator_of_mem hr, hr3 hTr,
      backwardOrbit_subtype_eq V T W_s (by ring : T - r - T = -r)]
  · rw [indicator_of_notMem (mt hmem_iff.1 hr), indicator_of_notMem hr]

private lemma revTraceRightCLM_ae_of_domain {T : ℝ} (hT : 0 < T) (W_s : (waveOperator V).domain) :
    (revTraceRightCLM V hT (W_s : StateSpace V) : ℝ → ℝ) =ᵐ[(volume : Measure ℝ)]
      (Ioo 0 T).indicator fun r ↦ domainTraceRight V
        ⟨waveGroup V (-r) (W_s : StateSpace V), waveGroup_mem_waveDomain V W_s (-r)⟩ := by
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left T
  have h1 := shiftReflectLp_ae T (extendZeroLpCLM T (backwardTraceRightCLM V hT W_s))
  have h2 := hmp.quasiMeasurePreserving.ae_eq_comp
    (extendZeroLpCLM_ae T (backwardTraceRightCLM V hT W_s))
  have hdom : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioo 0 T →
      backwardTraceRightCLM V hT (W_s : StateSpace V) u =
      domainTraceRight V ⟨backwardOrbit V T (W_s : StateSpace V) u,
        waveGroup_mem_waveDomain V W_s (u - T)⟩ :=
    (ae_restrict_iff' measurableSet_Ioo).1 (backwardTraceRightCLM_ae_of_domain V hT W_s)
  have h3 := hmp.quasiMeasurePreserving.ae hdom
  filter_upwards [h1, h2, h3] with r hr1 hr2 hr3
  dsimp only [revTraceRightCLM, ContinuousLinearMap.comp_apply,
    Function.comp_apply] at hr1 hr2 hr3 ⊢
  rw [hr1, hr2]
  have hmem_iff : T - r ∈ Ioo 0 T ↔ r ∈ Ioo 0 T := by
    simp only [mem_Ioo]; constructor <;> intro ⟨h0, h1⟩ <;> constructor <;> linarith
  by_cases hr : r ∈ Ioo 0 T
  · have hTr : T - r ∈ Ioo 0 T := hmem_iff.2 hr
    rw [indicator_of_mem hTr, indicator_of_mem hr, hr3 hTr,
      backwardOrbit_subtype_eq V T W_s (by ring : T - r - T = -r)]
  · rw [indicator_of_notMem (mt hmem_iff.1 hr), indicator_of_notMem hr]

private lemma inner_shiftReflect_revTraceLeft_eq {s T : ℝ} (hT : 0 < T) (hs : 0 < s) (hsT : s ≤ T)
    (fc : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (W_s : StateSpace V) :
    ⟪shiftReflectLp s (extendZeroLpCLM T fc), revTraceLeftCLM V hT W_s⟫_ℝ =
      ∫ t in Ioo 0 s, fc t * backwardTraceLeftCLM V hs W_s t := by
  let L₁ : StrongDual ℝ (StateSpace V) :=
    (innerSL ℝ (shiftReflectLp s (extendZeroLpCLM T fc))).comp (revTraceLeftCLM V hT)
  let L₂ : StrongDual ℝ (StateSpace V) :=
    (innerSL ℝ (restrictIooLpCLM hsT fc)).comp (backwardTraceLeftCLM V hs)
  have hL₂_eq : ∀ Z : StateSpace V, L₂ Z = ∫ t in Ioo 0 s, fc t * backwardTraceLeftCLM V hs Z t :=
    fun Z ↦ by
      dsimp only [L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp ((Lp.memLp fc).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right hsT) le_rfl))] with t ht
      dsimp only [restrictIooLpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [RCLike.inner_apply, conj_trivial, ht, mul_comm]
  suffices h_eq : L₁ W_s = L₂ W_s by
    rw [← hL₂_eq W_s, ← h_eq]; rfl
  refine closure_minimal (fun U_val hU ↦ ?_) (isClosed_eq L₁.continuous L₂.continuous)
    (dense_waveDomain V W_s)
  let U : (waveOperator V).domain := ⟨U_val, hU⟩
  change L₁ (U : StateSpace V) = L₂ (U : StateSpace V)
  dsimp only [L₁, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [hL₂_eq U, L2.inner_def]
  have hmp_s := (volume : Measure ℝ).measurePreserving_sub_left s
  have h_fc1 := shiftReflectLp_ae s (extendZeroLpCLM T fc)
  have h_fc2 := hmp_s.quasiMeasurePreserving.ae_eq_comp (extendZeroLpCLM_ae T fc)
  have h_rev := revTraceLeftCLM_ae_of_domain V hT U
  have hae_prod : (fun r ↦ ⟪(shiftReflectLp s (extendZeroLpCLM T fc) : ℝ → ℝ) r,
      (revTraceLeftCLM V hT (U : StateSpace V) : ℝ → ℝ) r⟫_ℝ) =ᵐ[(volume : Measure ℝ)]
      (Ioo 0 s).indicator fun r ↦ fc (s - r) * domainTraceLeft V
        ⟨waveGroup V (-r) (U : StateSpace V), waveGroup_mem_waveDomain V U (-r)⟩ := by
    filter_upwards [h_fc1, h_fc2, h_rev] with r h1 h2 h3
    dsimp only [Function.comp_apply] at h1 h2 h3 ⊢
    rw [RCLike.inner_apply, conj_trivial, h1, h2, h3]
    by_cases hrs : r ∈ Ioo 0 s
    · have hrT : r ∈ Ioo 0 T := ⟨hrs.1, hrs.2.trans_le hsT⟩
      have hsrT : s - r ∈ Ioo 0 T := ⟨by linarith [hrs.2], by linarith [hrs.1]⟩
      rw [indicator_of_mem hsrT, indicator_of_mem hrT, indicator_of_mem hrs, mul_comm]
    · rw [indicator_of_notMem hrs]
      rcases le_or_gt r 0 with hr0 | hr0
      · have hrT : r ∉ Ioo 0 T := fun h ↦ not_lt.2 hr0 h.1
        rw [indicator_of_notMem hrT, zero_mul]
      · have hsr : s ≤ r := not_lt.1 fun hlt ↦ hrs ⟨hr0, hlt⟩
        have hsrT : s - r ∉ Ioo 0 T := fun h ↦ by linarith [h.1]
        rw [indicator_of_notMem hsrT, mul_zero]
  rw [integral_congr_ae hae_prod]
  let H : ℝ → ℝ := fun t ↦ fc t * domainTraceLeft V
    ⟨waveGroup V (t - s) (U : StateSpace V), waveGroup_mem_waveDomain V U (t - s)⟩
  have h_ind_comp : ((Ioo 0 s).indicator fun r ↦ fc (s - r) * domainTraceLeft V
      ⟨waveGroup V (-r) (U : StateSpace V), waveGroup_mem_waveDomain V U (-r)⟩) =
      fun r ↦ (Ioo 0 s).indicator H (s - r) := by
    ext r
    have hiff : s - r ∈ Ioo 0 s ↔ r ∈ Ioo 0 s := by
      simp only [mem_Ioo]; constructor <;> intro ⟨h0, h1⟩ <;> constructor <;> linarith
    by_cases hrs : r ∈ Ioo 0 s
    · rw [indicator_of_mem hrs, indicator_of_mem (hiff.2 hrs)]
      dsimp only [H]
      exact congrArg (fun τ : ℝ ↦ fc (s - r) * domainTraceLeft V
        ⟨waveGroup V τ (U : StateSpace V), waveGroup_mem_waveDomain V U τ⟩)
        (by ring : -r = (s - r) - s)
    · rw [indicator_of_notMem hrs, indicator_of_notMem (mt hiff.1 hrs)]
  rw [h_ind_comp, integral_sub_left_eq_self ((Ioo 0 s).indicator H) volume s,
    integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [backwardTraceLeftCLM_ae_of_domain V hs U] with t ht
  dsimp only [H] at ht ⊢
  rw [ht, backwardOrbit_subtype_eq V s U rfl]

private lemma inner_shiftReflect_revTraceRight_eq {s T : ℝ} (hT : 0 < T) (hs : 0 < s) (hsT : s ≤ T)
    (fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (W_s : StateSpace V) :
    ⟪shiftReflectLp s (extendZeroLpCLM T fd), revTraceRightCLM V hT W_s⟫_ℝ =
      ∫ t in Ioo 0 s, fd t * backwardTraceRightCLM V hs W_s t := by
  let L₁ : StrongDual ℝ (StateSpace V) :=
    (innerSL ℝ (shiftReflectLp s (extendZeroLpCLM T fd))).comp (revTraceRightCLM V hT)
  let L₂ : StrongDual ℝ (StateSpace V) :=
    (innerSL ℝ (restrictIooLpCLM hsT fd)).comp (backwardTraceRightCLM V hs)
  have hL₂_eq : ∀ Z : StateSpace V, L₂ Z = ∫ t in Ioo 0 s, fd t * backwardTraceRightCLM V hs Z t :=
    fun Z ↦ by
      dsimp only [L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp ((Lp.memLp fd).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right hsT) le_rfl))] with t ht
      dsimp only [restrictIooLpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [RCLike.inner_apply, conj_trivial, ht, mul_comm]
  suffices h_eq : L₁ W_s = L₂ W_s by
    rw [← hL₂_eq W_s, ← h_eq]; rfl
  refine closure_minimal (fun U_val hU ↦ ?_) (isClosed_eq L₁.continuous L₂.continuous)
    (dense_waveDomain V W_s)
  let U : (waveOperator V).domain := ⟨U_val, hU⟩
  change L₁ (U : StateSpace V) = L₂ (U : StateSpace V)
  dsimp only [L₁, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [hL₂_eq U, L2.inner_def]
  have hmp_s := (volume : Measure ℝ).measurePreserving_sub_left s
  have h_fd1 := shiftReflectLp_ae s (extendZeroLpCLM T fd)
  have h_fd2 := hmp_s.quasiMeasurePreserving.ae_eq_comp (extendZeroLpCLM_ae T fd)
  have h_rev := revTraceRightCLM_ae_of_domain V hT U
  have hae_prod : (fun r ↦ ⟪(shiftReflectLp s (extendZeroLpCLM T fd) : ℝ → ℝ) r,
      (revTraceRightCLM V hT (U : StateSpace V) : ℝ → ℝ) r⟫_ℝ) =ᵐ[(volume : Measure ℝ)]
      (Ioo 0 s).indicator fun r ↦ fd (s - r) * domainTraceRight V
        ⟨waveGroup V (-r) (U : StateSpace V), waveGroup_mem_waveDomain V U (-r)⟩ := by
    filter_upwards [h_fd1, h_fd2, h_rev] with r h1 h2 h3
    dsimp only [Function.comp_apply] at h1 h2 h3 ⊢
    rw [RCLike.inner_apply, conj_trivial, h1, h2, h3]
    by_cases hrs : r ∈ Ioo 0 s
    · have hrT : r ∈ Ioo 0 T := ⟨hrs.1, hrs.2.trans_le hsT⟩
      have hsrT : s - r ∈ Ioo 0 T := ⟨by linarith [hrs.2], by linarith [hrs.1]⟩
      rw [indicator_of_mem hsrT, indicator_of_mem hrT, indicator_of_mem hrs, mul_comm]
    · rw [indicator_of_notMem hrs]
      rcases le_or_gt r 0 with hr0 | hr0
      · have hrT : r ∉ Ioo 0 T := fun h ↦ not_lt.2 hr0 h.1
        rw [indicator_of_notMem hrT, zero_mul]
      · have hsr : s ≤ r := not_lt.1 fun hlt ↦ hrs ⟨hr0, hlt⟩
        have hsrT : s - r ∉ Ioo 0 T := fun h ↦ by linarith [h.1]
        rw [indicator_of_notMem hsrT, mul_zero]
  rw [integral_congr_ae hae_prod]
  let H : ℝ → ℝ := fun t ↦ fd t * domainTraceRight V
    ⟨waveGroup V (t - s) (U : StateSpace V), waveGroup_mem_waveDomain V U (t - s)⟩
  have h_ind_comp : ((Ioo 0 s).indicator fun r ↦ fd (s - r) * domainTraceRight V
      ⟨waveGroup V (-r) (U : StateSpace V), waveGroup_mem_waveDomain V U (-r)⟩) =
      fun r ↦ (Ioo 0 s).indicator H (s - r) := by
    ext r
    have hiff : s - r ∈ Ioo 0 s ↔ r ∈ Ioo 0 s := by
      simp only [mem_Ioo]; constructor <;> intro ⟨h0, h1⟩ <;> constructor <;> linarith
    by_cases hrs : r ∈ Ioo 0 s
    · rw [indicator_of_mem hrs, indicator_of_mem (hiff.2 hrs)]
      dsimp only [H]
      exact congrArg (fun τ : ℝ ↦ fd (s - r) * domainTraceRight V
        ⟨waveGroup V τ (U : StateSpace V), waveGroup_mem_waveDomain V U τ⟩)
        (by ring : -r = (s - r) - s)
    · rw [indicator_of_notMem hrs, indicator_of_notMem (mt hiff.1 hrs)]
  rw [h_ind_comp, integral_sub_left_eq_self ((Ioo 0 s).indicator H) volume s,
    integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [backwardTraceRightCLM_ae_of_domain V hs U] with t ht
  dsimp only [H] at ht ⊢
  rw [ht, backwardOrbit_subtype_eq V s U rfl]

private lemma inner_shiftReflect_zero_revTraceLeft {T : ℝ} (hT : 0 < T)
    (fc : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (W_0 : StateSpace V) :
    ⟪shiftReflectLp 0 (extendZeroLpCLM T fc), revTraceLeftCLM V hT W_0⟫_ℝ = 0 := by
  let L : StrongDual ℝ (StateSpace V) :=
    (innerSL ℝ (shiftReflectLp 0 (extendZeroLpCLM T fc))).comp (revTraceLeftCLM V hT)
  change L W_0 = 0
  refine closure_minimal (fun U_val hU ↦ ?_) (isClosed_eq L.continuous continuous_const)
    (dense_waveDomain V W_0)
  let U : (waveOperator V).domain := ⟨U_val, hU⟩
  change L (U : StateSpace V) = 0
  dsimp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [L2.inner_def]
  have hmp_0 := (volume : Measure ℝ).measurePreserving_sub_left (0 : ℝ)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [shiftReflectLp_ae 0 (extendZeroLpCLM T fc),
    hmp_0.quasiMeasurePreserving.ae_eq_comp (extendZeroLpCLM_ae T fc),
    revTraceLeftCLM_ae_of_domain V hT U] with r h1 h2 h3
  dsimp only [Function.comp_apply, Pi.zero_apply] at h1 h2 h3 ⊢
  rw [RCLike.inner_apply, conj_trivial, h1, h2, h3]
  by_cases hr : r ∈ Ioo 0 T
  · have hnr : 0 - r ∉ Ioo 0 T := fun h ↦ by linarith [hr.1, h.1]
    rw [indicator_of_notMem hnr, mul_zero]
  · rw [indicator_of_notMem hr, zero_mul]

private lemma inner_shiftReflect_zero_revTraceRight {T : ℝ} (hT : 0 < T)
    (fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (W_0 : StateSpace V) :
    ⟪shiftReflectLp 0 (extendZeroLpCLM T fd), revTraceRightCLM V hT W_0⟫_ℝ = 0 := by
  let L : StrongDual ℝ (StateSpace V) :=
    (innerSL ℝ (shiftReflectLp 0 (extendZeroLpCLM T fd))).comp (revTraceRightCLM V hT)
  change L W_0 = 0
  refine closure_minimal (fun U_val hU ↦ ?_) (isClosed_eq L.continuous continuous_const)
    (dense_waveDomain V W_0)
  let U : (waveOperator V).domain := ⟨U_val, hU⟩
  change L (U : StateSpace V) = 0
  dsimp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [L2.inner_def]
  have hmp_0 := (volume : Measure ℝ).measurePreserving_sub_left (0 : ℝ)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [shiftReflectLp_ae 0 (extendZeroLpCLM T fd),
    hmp_0.quasiMeasurePreserving.ae_eq_comp (extendZeroLpCLM_ae T fd),
    revTraceRightCLM_ae_of_domain V hT U] with r h1 h2 h3
  dsimp only [Function.comp_apply, Pi.zero_apply] at h1 h2 h3 ⊢
  rw [RCLike.inner_apply, conj_trivial, h1, h2, h3]
  by_cases hr : r ∈ Ioo 0 T
  · have hnr : 0 - r ∉ Ioo 0 T := fun h ↦ by linarith [hr.1, h.1]
    rw [indicator_of_notMem hnr, mul_zero]
  · rw [indicator_of_notMem hr, zero_mul]

/-- Norm-continuous boundary forcing functional `s ↦ ℓ_bdry(s) ∈ (StateSpace V)'`. -/
private def bdryFunctional {T : ℝ} (hT : 0 < T)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (s : ℝ) : StrongDual ℝ (StateSpace V) :=
  W.a D.c • ((innerSL ℝ (shiftReflectLp s (extendZeroLpCLM T fc))).comp (revTraceLeftCLM V hT)) -
    W.a D.d • ((innerSL ℝ (shiftReflectLp s (extendZeroLpCLM T fd))).comp (revTraceRightCLM V hT))

private lemma continuous_bdryFunctional {T : ℝ} (hT : 0 < T)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    Continuous (bdryFunctional V hT fc fd) := by
  let compLeft : StrongDual ℝ (Lp ℝ 2 (volume : Measure ℝ)) →L[ℝ] StrongDual ℝ (StateSpace V) :=
    ContinuousLinearMap.compL ℝ (StateSpace V) (Lp ℝ 2 (volume : Measure ℝ)) ℝ
      |>.flip (revTraceLeftCLM V hT)
  let compRight : StrongDual ℝ (Lp ℝ 2 (volume : Measure ℝ)) →L[ℝ] StrongDual ℝ (StateSpace V) :=
    ContinuousLinearMap.compL ℝ (StateSpace V) (Lp ℝ 2 (volume : Measure ℝ)) ℝ
      |>.flip (revTraceRightCLM V hT)
  have hcL : Continuous (fun s : ℝ ↦
      W.a D.c • ((innerSL ℝ (shiftReflectLp s (extendZeroLpCLM T fc))).comp
        (revTraceLeftCLM V hT))) :=
    (compLeft.continuous.comp
      ((innerSL ℝ (E := Lp ℝ 2 (volume : Measure ℝ))).continuous.comp
        (continuous_shiftReflectLp (extendZeroLpCLM T fc)))).const_smul (W.a D.c)
  have hcR : Continuous (fun s : ℝ ↦
      W.a D.d • ((innerSL ℝ (shiftReflectLp s (extendZeroLpCLM T fd))).comp
        (revTraceRightCLM V hT))) :=
    (compRight.continuous.comp
      ((innerSL ℝ (E := Lp ℝ 2 (volume : Measure ℝ))).continuous.comp
        (continuous_shiftReflectLp (extendZeroLpCLM T fd)))).const_smul (W.a D.d)
  exact (hcL.sub hcR).congr fun _ ↦ rfl

/-- Total linear transposition functional `s ↦ ℓ(s) ∈ (StateSpace V)'` encoding `(5.2)`. -/
private def totalTranspositionFunctional {T : ℝ} (hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (s : ℝ) : StrongDual ℝ (StateSpace V) :=
  innerSL ℝ (waveGroup V s (StateSpace.mk ((ellipticDualIso V).symm y₁) (-y₀))) +
    bdryFunctional V hT fc fd s

/-- Explicit state trajectory `y : ℝ → L²(Ω)` of the `V¹_a`-solution by transposition. -/
def transpositionState {T : ℝ} (hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (s : ℝ) :
    Lp ℝ 2 (volume.restrict D.omega) :=
  -(InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict D.omega))).symm
    ((totalTranspositionFunctional V hT y₀ y₁ fc fd s).comp (StateSpace.inrL V))

/-- Explicit velocity trajectory `y_t : ℝ → V⁻¹_a(Ω)` of the `V¹_a`-solution by transposition. -/
def transpositionVel {T : ℝ} (hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (s : ℝ) :
    V1aDual V :=
  (totalTranspositionFunctional V hT y₀ y₁ fc fd s).comp (StateSpace.inlL V)

private lemma transposition_pairing_eq_total {T : ℝ} (hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (s : ℝ) (W_s : StateSpace V) :
    transpositionVel V hT y₀ y₁ fc fd s W_s.disp -
        ⟪transpositionState V hT y₀ y₁ fc fd s, W_s.vel⟫_ℝ =
      totalTranspositionFunctional V hT y₀ y₁ fc fd s W_s := by
  dsimp only [transpositionVel, transpositionState]
  rw [inner_neg_left, sub_neg_eq_add, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_add (totalTranspositionFunctional V hT y₀ y₁ fc fd s),
    ← StateSpace.eq_inlL_add_inrL W_s]

private lemma continuous_totalTranspositionFunctional {T : ℝ} (hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    Continuous (totalTranspositionFunctional V hT y₀ y₁ fc fd) :=
  (((innerSL ℝ (E := StateSpace V)).continuous.comp
    ((waveGroup V).continuous_orbit _)).add (continuous_bdryFunctional V hT fc fd)).congr
    fun _ ↦ rfl

lemma continuous_transpositionState {T : ℝ} (hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    Continuous (transpositionState V hT y₀ y₁ fc fd) := by
  let projR : StrongDual ℝ (StateSpace V) →L[ℝ] StrongDual ℝ (Lp ℝ 2 (volume.restrict D.omega)) :=
    ContinuousLinearMap.compL ℝ _ _ ℝ |>.flip (StateSpace.inrL V)
  exact (((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict D.omega))).symm.continuous.comp
    (projR.continuous.comp (continuous_totalTranspositionFunctional V hT y₀ y₁ fc fd))).neg).congr
    fun _ ↦ rfl

lemma continuous_transpositionVel {T : ℝ} (hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    Continuous (transpositionVel V hT y₀ y₁ fc fd) := by
  let projL : StrongDual ℝ (StateSpace V) →L[ℝ] V1aDual V :=
    ContinuousLinearMap.compL ℝ _ _ ℝ |>.flip (StateSpace.inlL V)
  exact projL.continuous.comp (continuous_totalTranspositionFunctional V hT y₀ y₁ fc fd)

@[simp]
lemma transpositionState_zero {T : ℝ} (hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    transpositionState V hT y₀ y₁ fc fd 0 = y₀ := by
  apply ext_inner_right ℝ
  intro w
  have hp := transposition_pairing_eq_total V hT y₀ y₁ fc fd 0 (StateSpace.mk 0 w)
  rw [StateSpace.disp_mk, StateSpace.vel_mk, map_zero, zero_sub] at hp
  dsimp only [totalTranspositionFunctional, bdryFunctional] at hp
  rw [add_apply, innerSL_apply_apply, (waveGroup V).map_zero_apply,
    StateSpace.inner_eq, StateSpace.disp_mk, StateSpace.vel_mk, StateSpace.disp_mk,
    StateSpace.vel_mk, inner_zero_right, zero_add, inner_neg_left, sub_apply,
    _root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
    inner_shiftReflect_zero_revTraceLeft, inner_shiftReflect_zero_revTraceRight,
    smul_zero, smul_zero, sub_zero, add_zero] at hp
  linarith

@[simp]
lemma transpositionVel_zero {T : ℝ} (hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    transpositionVel V hT y₀ y₁ fc fd 0 = y₁ := by
  ext v
  have hp := transposition_pairing_eq_total V hT y₀ y₁ fc fd 0 (StateSpace.mk v 0)
  rw [StateSpace.disp_mk, StateSpace.vel_mk, inner_zero_right, sub_zero] at hp
  dsimp only [totalTranspositionFunctional, bdryFunctional] at hp
  rw [add_apply, innerSL_apply_apply, (waveGroup V).map_zero_apply,
    StateSpace.inner_eq, StateSpace.disp_mk, StateSpace.vel_mk, StateSpace.disp_mk,
    StateSpace.vel_mk, inner_zero_right, add_zero, inner_ellipticDualIso_symm, sub_apply,
    _root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
    inner_shiftReflect_zero_revTraceLeft, inner_shiftReflect_zero_revTraceRight,
    smul_zero, smul_zero, sub_zero, add_zero] at hp
  exact hp

lemma transposition_identity_of_pos_le {s T : ℝ} (hT : 0 < T) (hs : 0 < s) (hsT : s ≤ T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (W_s : StateSpace V) :
    transpositionVel V hT y₀ y₁ fc fd s W_s.disp -
        ⟪transpositionState V hT y₀ y₁ fc fd s, W_s.vel⟫_ℝ =
      y₁ (backwardOrbit V s W_s 0).disp - ⟪y₀, (backwardOrbit V s W_s 0).vel⟫_ℝ -
        W.a D.d * (∫ t in Ioo 0 s, fd t * backwardTraceRightCLM V hs W_s t) +
        W.a D.c * (∫ t in Ioo 0 s, fc t * backwardTraceLeftCLM V hs W_s t) := by
  rw [transposition_pairing_eq_total]
  dsimp only [totalTranspositionFunctional, bdryFunctional]
  rw [add_apply, innerSL_apply_apply, inner_waveGroup_eq_neg,
    ← backwardOrbit_zero, StateSpace.inner_eq, StateSpace.disp_mk, StateSpace.vel_mk,
    inner_ellipticDualIso_symm, inner_neg_left, sub_apply,
    _root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul,
    smul_eq_mul, inner_shiftReflect_revTraceLeft_eq V hT hs hsT,
    inner_shiftReflect_revTraceRight_eq V hT hs hsT]
  ring

/-! ### `C¹([0, T]; V⁻¹_a(Ω))` differentiability of `pivotCLM V (y ·)` -/

/-- Bounded linear map `u ↦ a u_x ∈ L²(Ω)` on `V1a0Energy V`. -/
private def fluxValueCLM : V1a0Energy V →L[ℝ] Lp ℝ 2 (volume.restrict D.omega) :=
  let M : ℝ := W.exists_upper_bound.choose
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_flux_omega u.jet).toLp _
      map_add' := fun u v ↦ by
        ext1
        have h2 : ((u + v).jet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            (u.jet.deriv : ℝ → ℝ) + (v.jet.deriv : ℝ → ℝ) := by
          rw [V1a0Energy.jet_add, WeightedH1Jet.deriv_add]
          exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le (Lp.coeFn_add _ _)
        filter_upwards [(memLp_flux_omega (u + v).jet).coeFn_toLp, h2,
          Lp.coeFn_add ((memLp_flux_omega u.jet).toLp _) ((memLp_flux_omega v.jet).toLp _),
          (memLp_flux_omega u.jet).coeFn_toLp, (memLp_flux_omega v.jet).coeFn_toLp]
          with x h1 hd h3 hu hv
        dsimp only [Pi.add_apply] at *
        rw [h1, hd, h3, hu, hv]; ring
      map_smul' := fun c u ↦ by
        ext1
        have h2 : ((c • u).jet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            c • (u.jet.deriv : ℝ → ℝ) := by
          rw [V1a0Energy.jet_smul, WeightedH1Jet.deriv_smul]
          exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
            (Lp.coeFn_smul c _)
        filter_upwards [(memLp_flux_omega (c • u).jet).coeFn_toLp, h2,
          Lp.coeFn_smul c ((memLp_flux_omega u.jet).toLp _),
          (memLp_flux_omega u.jet).coeFn_toLp] with x h1 hd h3 hu
        dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at *
        rw [h1, hd, h3, hu]; ring }
    (Real.sqrt M)
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hM_pos : 0 < M := W.exists_upper_bound.choose_spec.1
      have hM_le : ∀ x ∈ D.omegaClosure, W.a x ≤ M := W.exists_upper_bound.choose_spec.2
      have hsq : ‖(memLp_flux_omega u.jet).toLp _‖ ^ 2 ≤ (Real.sqrt M * ‖u‖) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt hM_pos.le,
          V1a0Energy.norm_sq_eq_integral, ← integral_const_mul]
        have hae : (fun x ↦ ‖((memLp_flux_omega u.jet).toLp _ : ℝ → ℝ) x‖ ^ 2) =ᵐ[
            volume.restrict D.omega] fun x ↦ (W.a x) ^ 2 * (u.jet.deriv x) ^ 2 := by
          filter_upwards [(memLp_flux_omega u.jet).coeFn_toLp] with x hx
          rw [hx, Real.norm_eq_abs, sq_abs]; ring
        rw [integral_congr_ae hae]
        have hint_w : IntegrableOn (fun x ↦ W.a x * (u.jet.deriv x) ^ 2) D.omega := by
          rw [← integrable_weightedMeasure_iff]
          exact (Lp.memLp u.jet.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
        have hint1 : IntegrableOn (fun x ↦ (W.a x) ^ 2 * (u.jet.deriv x) ^ 2) D.omega :=
          (memLp_flux_omega u.jet).integrable_sq.congr
            (Eventually.of_forall fun x ↦ by dsimp only; ring)
        refine integral_mono_ae hint1 (hint_w.const_mul M) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have ha_nn : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
        calc
          (W.a x) ^ 2 * (u.jet.deriv x) ^ 2 = W.a x * (W.a x * (u.jet.deriv x) ^ 2) := by ring
          _ ≤ M * (W.a x * (u.jet.deriv x) ^ 2) :=
              mul_le_mul_of_nonneg_right (hM_le x (Ioo_subset_Icc_self hx))
                (mul_nonneg ha_nn (sq_nonneg _))
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq)

private lemma w1p_value_fluxW1p_eq {u : V1a0Energy V} (hu : HasW12Flux D W u.jet) :
    (W1p.value hu.fluxW1p : Lp ℝ 2 (volume.restrict D.omega)) = fluxValueCLM V u := by
  ext1
  exact hu.fluxW1p_value_ae.trans (memLp_flux_omega u.jet).coeFn_toLp.symm

private lemma fluxDeriv_zero_jet :
    (HasW12Flux.zero : HasW12Flux D W 0).fluxDeriv = 0 :=
  (HasW12Flux.fluxDeriv_congr HasW12Flux.zero (HasW12Flux.zero.smul (0 : ℝ))
    (zero_smul ℝ (0 : WeightedH1Jet D W)).symm).trans
    ((HasW12Flux.fluxDeriv_smul (0 : ℝ) (HasW12Flux.zero (D := D) (W := W))).trans (zero_smul ℝ _))

private lemma fluxCont_zero_jet (x : ℝ) :
    (HasW12Flux.zero : HasW12Flux D W 0).fluxCont x = 0 :=
  (HasW12Flux.fluxCont_congr HasW12Flux.zero (HasW12Flux.zero.smul (0 : ℝ))
    (zero_smul ℝ (0 : WeightedH1Jet D W)).symm x).trans
    ((HasW12Flux.fluxCont_smul (0 : ℝ) (HasW12Flux.zero (D := D) (W := W)) x).trans (zero_mul _))

/-- Submodule of `φ ∈ V¹_{a,0}(Ω)` with `a φ_x ∈ W^{1,2}(Ω)` and `(a φ_x)_x ∈ V¹_{a,0}(Ω)`
(i.e. `[φ; 0] ∈ D(\mathcal{A}^2)`), dense in `V¹_{a,0}(Ω)`. -/
private def smoothEllipticSubmodule : Submodule ℝ (V1a0Energy V) where
  carrier := { φ | ∃ hu : HasW12Flux D W φ.jet, hu.fluxDeriv ∈ Set.range (V1a0Energy.valueCLM V) }
  zero_mem' := by
    refine ⟨?_, 0, ?_⟩
    · rw [V1a0Energy.jet_zero]; exact HasW12Flux.zero
    · rw [map_zero]
      exact ((HasW12Flux.fluxDeriv_congr _ HasW12Flux.zero V1a0Energy.jet_zero).trans
        fluxDeriv_zero_jet).symm
  add_mem' := by
    rintro φ₁ φ₂ ⟨hu₁, w₁, hw₁⟩ ⟨hu₂, w₂, hw₂⟩
    have hu_add : HasW12Flux D W (φ₁ + φ₂).jet := by
      rw [V1a0Energy.jet_add]; exact hu₁.add hu₂
    refine ⟨hu_add, w₁ + w₂, ?_⟩
    rw [map_add, hw₁, hw₂, hu_add.fluxDeriv_congr (hu₁.add hu₂) (V1a0Energy.jet_add _ _),
      HasW12Flux.fluxDeriv_add]
  smul_mem' := by
    rintro c φ ⟨hu, w, hw⟩
    have hu_smul : HasW12Flux D W (c • φ).jet := by
      rw [V1a0Energy.jet_smul]; exact hu.smul c
    refine ⟨hu_smul, c • w, ?_⟩
    rw [map_smul, hw, hu_smul.fluxDeriv_congr (hu.smul c) (V1a0Energy.jet_smul _ _),
      HasW12Flux.fluxDeriv_smul]

private lemma dense_smoothEllipticSubmodule :
    Dense (smoothEllipticSubmodule V : Set (V1a0Energy V)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro w hw
  obtain ⟨u, hu_var, -⟩ := existsUnique_elliptic_eq V (V1a0Energy.valueCLM V w)
  obtain ⟨hu_flux, hfd⟩ := hasW12Flux_of_forall_inner_eq u (V1a0Energy.valueCLM V w) hu_var
  have hu_mem : u ∈ smoothEllipticSubmodule V :=
    ⟨hu_flux, -w, by rw [map_neg, hfd]⟩
  have h_orth : ⟪u, w⟫_ℝ = 0 := hw u hu_mem
  have hval_norm : ⟪V1a0Energy.valueCLM V w, V1a0Energy.valueCLM V w⟫_ℝ = 0 := by
    rw [← hu_var w, h_orth]
  exact valueCLM_injective V ((inner_self_eq_zero.1 hval_norm).trans (map_zero _).symm)

/-- Fundamental identity `∫_a^b domainTrace(U₁(τ)) dτ = domainTrace(U₀(b)) - domainTrace(U₀(a))`
when `\mathcal{A} U₀ = U₁ ∈ D(\mathcal{A})`. -/
private lemma intervalIntegral_domainTrace_of_waveOperator
    (U₀ U₁ : (waveOperator V).domain) (hAU : (waveOperator V U₀ : StateSpace V) = U₁)
    (a b : ℝ) :
    (∫ τ in a..b, domainTraceLeft V ⟨waveGroup V τ (U₁ : StateSpace V),
        waveGroup_mem_waveDomain V U₁ τ⟩ =
      domainTraceLeft V ⟨waveGroup V b (U₀ : StateSpace V), waveGroup_mem_waveDomain V U₀ b⟩ -
        domainTraceLeft V ⟨waveGroup V a (U₀ : StateSpace V), waveGroup_mem_waveDomain V U₀ a⟩) ∧
    (∫ τ in a..b, domainTraceRight V ⟨waveGroup V τ (U₁ : StateSpace V),
        waveGroup_mem_waveDomain V U₁ τ⟩ =
      domainTraceRight V ⟨waveGroup V b (U₀ : StateSpace V), waveGroup_mem_waveDomain V U₀ b⟩ -
        domainTraceRight V
          ⟨waveGroup V a (U₀ : StateSpace V), waveGroup_mem_waveDomain V U₀ a⟩) := by
  let F₀ : ℝ → W1p volume D.omegaOpens 2 := fun τ ↦
    ((isClassicalSolution_waveGroup V U₀).1 τ).1.fluxW1p
  let F₁ : ℝ → W1p volume D.omegaOpens 2 := fun τ ↦
    ((isClassicalSolution_waveGroup V U₁).1 τ).1.fluxW1p
  have hF₁_cont : Continuous F₁ := continuous_fluxW1p_orbit V U₁
  have hF_int : ∫ τ in a..b, F₁ τ = F₀ b - F₀ a := by
    apply W1p.ext
    · -- Compare `W1p.value` in `L²(Ω)`
      have hcomm := (W1p.valueL (mu := volume) (Omega := D.omegaOpens) (p := 2))
        |>.intervalIntegral_comp_comm (hF₁_cont.intervalIntegrable (μ := volume) a b)
      rw [← W1p.valueL_apply (mu := volume), ← hcomm, ← W1p.valueL_apply (mu := volume),
        map_sub (W1p.valueL (mu := volume) (Omega := D.omegaOpens) (p := 2))]
      simp_rw [W1p.valueL_apply (mu := volume)]
      change (∫ τ in a..b, (W1p.value (F₁ τ) : Lp ℝ 2 (volume.restrict D.omega))) =
        (W1p.value (F₀ b) : Lp ℝ 2 (volume.restrict D.omega)) -
          (W1p.value (F₀ a) : Lp ℝ 2 (volume.restrict D.omega))
      have hv₀ : ∀ τ : ℝ, (W1p.value (F₀ τ) : Lp ℝ 2 (volume.restrict D.omega)) =
          fluxValueCLM V (waveGroup V τ (U₀ : StateSpace V)).disp := fun _ ↦
        w1p_value_fluxW1p_eq V _
      have hv₁ : ∀ τ : ℝ, (W1p.value (F₁ τ) : Lp ℝ 2 (volume.restrict D.omega)) =
          fluxValueCLM V (waveGroup V τ (U₁ : StateSpace V)).disp := fun _ ↦
        w1p_value_fluxW1p_eq V _
      simp_rw [hv₁, hv₀]
      have hd_val : ∀ τ : ℝ, HasDerivAt
          (fun s ↦ fluxValueCLM V (waveGroup V s (U₀ : StateSpace V)).disp)
          (fluxValueCLM V (waveGroup V τ (U₁ : StateSpace V)).disp) τ := fun τ ↦ by
        have hd0 := ((isClassicalSolution_waveGroup V U₀).2.1 τ)
        rw [waveOperator_waveGroup_eq V U₀ τ, hAU] at hd0
        refine ((((fluxValueCLM V).comp (StateSpace.dispL V)).hasFDerivAt.comp_hasDerivAt τ hd0)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [StateSpace.dispL_apply]))
          |>.congr_deriv (by simp [StateSpace.dispL_apply])
      have hc_val : Continuous (fun τ ↦ fluxValueCLM V (waveGroup V τ (U₁ : StateSpace V)).disp) :=
        ((fluxValueCLM V).continuous.comp ((StateSpace.dispL V).continuous.comp
          ((waveGroup V).continuous_orbit (U₁ : StateSpace V)))).congr
          fun _ ↦ by simp [StateSpace.dispL_apply]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hd_val τ) (hc_val.intervalIntegrable a b)
    · -- Compare `W1p.gradient` in `L²(Ω)`
      have hcomm := (W1p.gradientL (mu := volume) (Omega := D.omegaOpens) (p := 2))
        |>.intervalIntegral_comp_comm (hF₁_cont.intervalIntegrable (μ := volume) a b)
      rw [← W1p.gradientL_apply (mu := volume), ← hcomm, ← W1p.gradientL_apply (mu := volume),
        map_sub (W1p.gradientL (mu := volume) (Omega := D.omegaOpens) (p := 2))]
      simp_rw [W1p.gradientL_apply (mu := volume)]
      change (∫ τ in a..b, (W1p.gradient (F₁ τ) : Lp ℝ 2 (volume.restrict D.omega))) =
        (W1p.gradient (F₀ b) : Lp ℝ 2 (volume.restrict D.omega)) -
          (W1p.gradient (F₀ a) : Lp ℝ 2 (volume.restrict D.omega))
      have hg₀ : ∀ τ : ℝ, (W1p.gradient (F₀ τ) : Lp ℝ 2 (volume.restrict D.omega)) =
          (waveGroup V τ (U₁ : StateSpace V)).vel := fun τ ↦ by
        have hgen := waveOperator_waveGroup_eq V U₀ τ
        rw [waveOperator_apply, hAU] at hgen
        have hvel := congrArg StateSpace.vel hgen
        rw [StateSpace.vel_mk, HasW12Flux.fluxDeriv_def] at hvel
        have hc := (((isClassicalSolution_waveGroup V U₀).1 τ).1).fluxW1p_congr
          (waveGroup_mem_waveDomain V U₀ τ).1 rfl
        dsimp only [F₀]; rw [hc]; exact hvel
      have hg₁ : ∀ τ : ℝ, (W1p.gradient (F₁ τ) : Lp ℝ 2 (volume.restrict D.omega)) =
          (waveGroup V τ (waveOperator V U₁)).vel := fun τ ↦ by
        have hgen := waveOperator_waveGroup_eq V U₁ τ
        rw [waveOperator_apply] at hgen
        have hvel := congrArg StateSpace.vel hgen
        rw [StateSpace.vel_mk, HasW12Flux.fluxDeriv_def] at hvel
        have hc := (((isClassicalSolution_waveGroup V U₁).1 τ).1).fluxW1p_congr
          (waveGroup_mem_waveDomain V U₁ τ).1 rfl
        dsimp only [F₁]; rw [hc]; exact hvel
      simp_rw [hg₁, hg₀]
      have hd_grad : ∀ τ : ℝ, HasDerivAt
          (fun s ↦ (waveGroup V s (U₁ : StateSpace V)).vel)
          ((waveGroup V τ (waveOperator V U₁)).vel) τ := fun τ ↦ by
        have hd1 := ((isClassicalSolution_waveGroup V U₁).2.1 τ)
        rw [waveOperator_waveGroup_eq V U₁ τ] at hd1
        refine (((StateSpace.velL V).hasFDerivAt.comp_hasDerivAt τ hd1).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp [StateSpace.velL_apply])).congr_deriv
          (by simp [StateSpace.velL_apply])
      have hc_grad : Continuous (fun τ ↦ (waveGroup V τ (waveOperator V U₁)).vel) :=
        ((StateSpace.velL V).continuous.comp
          ((waveGroup V).continuous_orbit (waveOperator V U₁ : StateSpace V))).congr
          fun _ ↦ by simp [StateSpace.velL_apply]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hd_grad τ) (hc_grad.intervalIntegrable a b)
  let R := W1p.intervalRepresentativeL (p := 2) D.c_lt_d
  let ptL : Icc D.c D.d := ⟨D.c, left_mem_Icc.2 D.c_le_d⟩
  let ptR : Icc D.c D.d := ⟨D.d, right_mem_Icc.2 D.c_le_d⟩
  let evL : W1p volume D.omegaOpens 2 →L[ℝ] ℝ :=
    (1 / W.a D.c) • ((ContinuousMap.evalCLM ℝ ptL).comp R)
  let evR : W1p volume D.omegaOpens 2 →L[ℝ] ℝ :=
    (1 / W.a D.d) • ((ContinuousMap.evalCLM ℝ ptR).comp R)
  have hevL_eq : ∀ (W_d : (waveOperator V).domain) (τ : ℝ),
      evL (((isClassicalSolution_waveGroup V W_d).1 τ).1.fluxW1p) =
        domainTraceLeft V ⟨waveGroup V τ (W_d : StateSpace V),
          waveGroup_mem_waveDomain V W_d τ⟩ := fun W_d τ ↦ by
    change (1 / W.a D.c) * R (((isClassicalSolution_waveGroup V W_d).1 τ).1.fluxW1p) ptL = _
    have hc := (((isClassicalSolution_waveGroup V W_d).1 τ).1).fluxW1p_congr
      (waveGroup_mem_waveDomain V W_d τ).1 rfl
    have hR := congrArg (fun G ↦ R G ptL) hc
    have hfc := (HasW12Flux.fluxCont_def (waveGroup_mem_waveDomain V W_d τ).1 D.c).trans
      (congrArg (R _) (projIcc_of_mem D.c_le_d (left_mem_Icc.2 D.c_le_d)))
    exact (congrArg ((1 / W.a D.c) * ·) hR).trans ((one_div_mul_eq_div _ _).trans
      ((congrArg (· / W.a D.c) hfc.symm).trans (domainTraceLeft_def V
        ⟨waveGroup V τ (W_d : StateSpace V), waveGroup_mem_waveDomain V W_d τ⟩).symm))
  have hevR_eq : ∀ (W_d : (waveOperator V).domain) (τ : ℝ),
      evR (((isClassicalSolution_waveGroup V W_d).1 τ).1.fluxW1p) =
        domainTraceRight V ⟨waveGroup V τ (W_d : StateSpace V),
          waveGroup_mem_waveDomain V W_d τ⟩ := fun W_d τ ↦ by
    change (1 / W.a D.d) * R (((isClassicalSolution_waveGroup V W_d).1 τ).1.fluxW1p) ptR = _
    have hc := (((isClassicalSolution_waveGroup V W_d).1 τ).1).fluxW1p_congr
      (waveGroup_mem_waveDomain V W_d τ).1 rfl
    have hR := congrArg (fun G ↦ R G ptR) hc
    have hfc := (HasW12Flux.fluxCont_def (waveGroup_mem_waveDomain V W_d τ).1 D.d).trans
      (congrArg (R _) (projIcc_of_mem D.c_le_d (right_mem_Icc.2 D.c_le_d)))
    exact (congrArg ((1 / W.a D.d) * ·) hR).trans ((one_div_mul_eq_div _ _).trans
      ((congrArg (· / W.a D.d) hfc.symm).trans (domainTraceRight_def V
        ⟨waveGroup V τ (W_d : StateSpace V), waveGroup_mem_waveDomain V W_d τ⟩).symm))
  refine ⟨?_, ?_⟩
  · have hcL := evL.intervalIntegral_comp_comm (hF₁_cont.intervalIntegrable (μ := volume) a b)
    rw [hF_int, map_sub, hevL_eq U₀ b, hevL_eq U₀ a] at hcL
    simpa only [F₁, hevL_eq U₁] using hcL
  · have hcR := evR.intervalIntegral_comp_comm (hF₁_cont.intervalIntegrable (μ := volume) a b)
    rw [hF_int, map_sub, hevR_eq U₀ b, hevR_eq U₀ a] at hcR
    simpa only [F₁, hevR_eq U₁] using hcR

/-- Scalar convolution-primitive identity via Fubini (`intervalIntegral_integral_swap`). -/
private lemma intervalIntegral_conv_prim_eq {s T : ℝ} (hs : 0 < s) (hsT : s ≤ T)
    (f : Lp ℝ 2 (volume.restrict (Ioo 0 T))) {g₀ g₁ : ℝ → ℝ}
    (_hg₀_cont : Continuous g₀) (hg₁_cont : Continuous g₁) (hg₀_zero : g₀ 0 = 0)
    (hftc : ∀ a b : ℝ, ∫ τ in a..b, g₁ τ = g₀ b - g₀ a) :
    (∫ r in (0 : ℝ)..s, ∫ t in Ioo 0 s, f t * (if t < r then g₁ (t - r) else 0)) =
      -∫ t in Ioo 0 s, f t * g₀ (t - s) := by
  have hg₀_deriv : ∀ τ : ℝ, HasDerivAt g₀ (g₁ τ) τ := fun τ ↦ by
    have heq : g₀ = fun u ↦ g₀ 0 + ∫ r in (0 : ℝ)..u, g₁ r :=
      funext fun u ↦ by linarith [hftc 0 u]
    rw [heq]
    simpa only [zero_add] using
      (hg₁_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_add (g₀ 0)
  let K : ℝ → ℝ → ℝ := fun r t ↦ f t * (if t < r then g₁ (t - r) else 0)
  have hf_int_s : Integrable f (volume.restrict (Ioo 0 s)) :=
    ((Lp.memLp f).integrable one_le_two).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right hsT) le_rfl)
  obtain ⟨τ_m, _, hmax_g₁⟩ := (isCompact_Icc (a := -s) (b := s)).exists_isMaxOn
    ⟨0, by linarith, by linarith⟩ hg₁_cont.norm.continuousOn
  let M₁ : ℝ := ‖g₁ τ_m‖
  have : IsFiniteMeasure (volume.restrict (uIoc 0 s)) :=
    ⟨by rw [Measure.restrict_apply_univ, uIoc_of_le hs.le, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have hK_meas : AEStronglyMeasurable (uncurry K)
      ((volume.restrict (uIoc 0 s)).prod (volume.restrict (Ioo 0 s))) := by
    have hf_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (f : ℝ → ℝ) p.2)
        ((volume.restrict (uIoc 0 s)).prod (volume.restrict (Ioo 0 s))) :=
      hf_int_s.aestronglyMeasurable.comp_snd
    have hg_ind : Measurable (fun p : ℝ × ℝ ↦ if p.2 < p.1 then g₁ (p.2 - p.1) else 0) :=
      Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
        (hg₁_cont.measurable.comp (continuous_snd.sub continuous_fst).measurable)
        measurable_const
    exact hf_m.mul hg_ind.aestronglyMeasurable
  have hK_int : Integrable (uncurry K)
      ((volume.restrict (uIoc 0 s)).prod (volume.restrict (Ioo 0 s))) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ M₁ * ‖(f : ℝ → ℝ) p.2‖)
        ((volume.restrict (uIoc 0 s)).prod (volume.restrict (Ioo 0 s))) :=
      (integrable_const M₁).mul_prod hf_int_s.norm
    refine hdom.mono' hK_meas ?_
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_uIoc.prod measurableSet_Ioo)]
    refine Eventually.of_forall fun p hp ↦ ?_
    rw [uIoc_of_le hs.le] at hp
    dsimp only [uncurry, K]
    rw [norm_mul, mul_comm M₁]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    split_ifs
    · exact hmax_g₁ ⟨by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2],
        by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩
    · rw [norm_zero]; exact norm_nonneg _
  rw [intervalIntegral_integral_swap hK_int, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  dsimp only [K]
  rw [intervalIntegral.integral_const_mul]
  have hsplit : (∫ r in (0 : ℝ)..s, (if t < r then g₁ (t - r) else 0)) =
      (∫ r in (0 : ℝ)..t, (if t < r then g₁ (t - r) else 0)) +
        ∫ r in t..s, (if t < r then g₁ (t - r) else 0) := by
    have hi : IntervalIntegrable (fun r ↦ if t < r then g₁ (t - r) else 0) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
      have hm : Measurable (fun r : ℝ ↦ if t < r then g₁ (t - r) else 0) :=
        Measurable.ite (isOpen_lt continuous_const continuous_id).measurableSet
          (hg₁_cont.measurable.comp (continuous_const.sub continuous_id).measurable)
          measurable_const
      refine (integrableOn_const (C := M₁) (hs := by simp)).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      split_ifs
      · exact hmax_g₁ ⟨by linarith [ht.1, ht.2, hr.1, hr.2], by linarith [ht.1, ht.2, hr.1, hr.2]⟩
      · rw [norm_zero]; exact norm_nonneg _
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hs.le]; exact ⟨ht.1.le, ht.2.le⟩)))
      (hi.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hs.le]; exact ⟨ht.1.le, ht.2.le⟩))))
      |>.symm
  have hleft0 : ∫ r in (0 : ℝ)..t, (if t < r then g₁ (t - r) else 0) = 0 := by
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le ht.1.le] at hr
    exact ite_neg (not_lt.2 hr.2)
  have hright_eq : ∫ r in t..s, (if t < r then g₁ (t - r) else 0) =
      ∫ r in t..s, g₁ (t - r) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le ht.2.le] at hr
    exact ite_pos hr.1
  have hright_val : ∫ r in t..s, g₁ (t - r) = -g₀ (t - s) := by
    have hd : ∀ r : ℝ, HasDerivAt (fun u ↦ -g₀ (t - u)) (g₁ (t - r)) r := fun r ↦ by
      have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (0 - 1) r :=
        ((hasDerivAt_const r t).sub (hasDerivAt_id r)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hc := ((hg₀_deriv (t - r)).comp r hsub).neg
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hcont : Continuous (fun r ↦ g₁ (t - r)) :=
      (hg₁_cont.comp (continuous_const.sub continuous_id)).congr fun _ ↦ rfl
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hd r) (hcont.intervalIntegrable t s)
    rw [sub_self, hg₀_zero, neg_zero, sub_zero] at h
    exact h
  rw [hsplit, hleft0, zero_add, hright_eq, hright_val]
  ring

private lemma pivot_transpositionState_eq_integral {T : ℝ} (hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) {s : ℝ} (hs : s ∈ Icc 0 T) :
    pivotCLM V (transpositionState V hT y₀ y₁ fc fd s) =
      pivotCLM V y₀ + ∫ r in (0 : ℝ)..s, transpositionVel V hT y₀ y₁ fc fd r := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [transpositionState_zero, intervalIntegral.integral_same, add_zero]
  ext φ₀
  refine closure_minimal (fun φ hφ_mem ↦ ?_)
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
    (dense_smoothEllipticSubmodule V φ₀)
  rcases hφ_mem with ⟨hu, -, -⟩
  change (pivotCLM V (transpositionState V hT y₀ y₁ fc fd s)) φ =
    (pivotCLM V y₀ + ∫ r in (0 : ℝ)..s, transpositionVel V hT y₀ y₁ fc fd r) φ
  rw [add_apply, ContinuousLinearMap.intervalIntegral_apply
    ((continuous_transpositionVel V hT y₀ y₁ fc fd).intervalIntegrable 0 s) φ]
  -- Split into homogeneous part (`fc = fd = 0`) and boundary part (`y₀ = 0, y₁ = 0`)
  let Z₀ : StateSpace V := StateSpace.mk ((ellipticDualIso V).symm y₁) (-y₀)
  have h_hom : ∀ Z : StateSpace V,
      -⟪(waveGroup V s Z).vel, V1a0Energy.valueCLM V φ⟫_ℝ =
        -⟪Z.vel, V1a0Energy.valueCLM V φ⟫_ℝ +
          ∫ r in (0 : ℝ)..s, ⟪(waveGroup V r Z).disp, φ⟫_ℝ := by
    have hcl : IsClosed { Z : StateSpace V |
        -⟪(waveGroup V s Z).vel, V1a0Energy.valueCLM V φ⟫_ℝ =
          -⟪Z.vel, V1a0Energy.valueCLM V φ⟫_ℝ +
            ∫ r in (0 : ℝ)..s, ⟪(waveGroup V r Z).disp, φ⟫_ℝ } := by
      have hc1 : Continuous (fun Z : StateSpace V ↦
          -⟪(waveGroup V s Z).vel, V1a0Energy.valueCLM V φ⟫_ℝ) :=
        ((((innerSL ℝ (V1a0Energy.valueCLM V φ)).continuous.comp
          ((StateSpace.velL V).continuous.comp (waveGroup V s).continuous)).neg)).congr
          fun Z ↦ by
            dsimp only [Pi.neg_apply, Function.comp_apply, innerSL_apply_apply]
            rw [StateSpace.velL_apply, real_inner_comm]
      have hc2 : Continuous (fun Z : StateSpace V ↦
          -⟪Z.vel, V1a0Energy.valueCLM V φ⟫_ℝ) :=
        ((((innerSL ℝ (V1a0Energy.valueCLM V φ)).continuous.comp
          (StateSpace.velL V).continuous).neg)).congr
          fun Z ↦ by
            dsimp only [Pi.neg_apply, Function.comp_apply, innerSL_apply_apply]
            rw [StateSpace.velL_apply, real_inner_comm]
      have hc_int : Continuous (fun Z : StateSpace V ↦
          ∫ r in (0 : ℝ)..s, ⟪(waveGroup V r Z).disp, φ⟫_ℝ) := by
        rw [continuous_iff_seqContinuous]
        intro z Z hz
        have hconv := tendsto_iff_norm_sub_tendsto_zero.1 hz
        obtain ⟨M_z, hM_z⟩ := hconv.bddAbove_range
        let C_z : ℝ := ‖φ‖ * (‖Z‖ + max M_z 0)
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_z)
          (Eventually.of_forall fun n ↦
            ((((innerSL ℝ φ).continuous.comp ((StateSpace.dispL V).continuous.comp
              ((waveGroup V).continuous_orbit (z n)))).congr fun _ ↦ by
                dsimp only [Function.comp_apply, innerSL_apply_apply]
                rw [StateSpace.dispL_apply, real_inner_comm]).aestronglyMeasurable))
          (Eventually.of_forall fun n ↦ Eventually.of_forall fun r _ ↦ by
            rw [Real.norm_eq_abs]
            have h1 := abs_real_inner_le_norm (waveGroup V r (z n)).disp φ
            have h2 : ‖(waveGroup V r (z n)).disp‖ ≤ ‖waveGroup V r (z n)‖ := by
              have hsq := StateSpace.norm_sq_eq (waveGroup V r (z n))
              exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
                (by linarith [sq_nonneg ‖(waveGroup V r (z n)).vel‖])
            rw [norm_waveGroup_apply] at h2
            have hzn : ‖z n‖ ≤ ‖Z‖ + max M_z 0 := by
              have := norm_le_insert' (z n) Z
              linarith [hM_z ⟨n, rfl⟩, le_max_left M_z 0]
            calc
              |⟪(waveGroup V r (z n)).disp, φ⟫_ℝ|
                  ≤ ‖(waveGroup V r (z n)).disp‖ * ‖φ‖ := h1
              _ ≤ (‖Z‖ + max M_z 0) * ‖φ‖ :=
                    mul_le_mul_of_nonneg_right (h2.trans hzn) (norm_nonneg _)
              _ = C_z := mul_comm _ _)
          ((continuous_const (y := C_z)).intervalIntegrable (μ := volume) 0 s)
          (Eventually.of_forall fun r _ ↦ by
            have hc_r : Continuous (fun W_r : StateSpace V ↦ ⟪(waveGroup V r W_r).disp, φ⟫_ℝ) :=
              (((innerSL ℝ φ).continuous.comp ((StateSpace.dispL V).continuous.comp
                (waveGroup V r).continuous)).congr fun _ ↦ by
                  dsimp only [Function.comp_apply, innerSL_apply_apply]
                  rw [StateSpace.dispL_apply, real_inner_comm])
            exact (hc_r.tendsto Z).comp hz)
      exact isClosed_eq hc1 ((hc2.add hc_int).congr fun _ ↦ rfl)
    intro Z
    refine closure_minimal (fun U_val hU ↦ ?_) hcl (dense_waveDomain V Z)
    let U : (waveOperator V).domain := ⟨U_val, hU⟩
    have hd_u : ∀ r : ℝ, HasDerivAt
        (fun t ↦ -⟪(waveGroup V t (U : StateSpace V)).vel, V1a0Energy.valueCLM V φ⟫_ℝ)
        ⟪(waveGroup V r (U : StateSpace V)).disp, φ⟫_ℝ r := fun r ↦ by
      have hd0 := ((isClassicalSolution_waveGroup V U).2.1 r)
      let ℓv : StrongDual ℝ (StateSpace V) :=
        -((innerSL ℝ (V1a0Energy.valueCLM V φ)).comp (StateSpace.velL V))
      have hd_in : HasDerivAt
          (fun t ↦ -⟪(waveGroup V t (U : StateSpace V)).vel, V1a0Energy.valueCLM V φ⟫_ℝ)
          (ℓv (waveOperator V ⟨waveGroup V r (U : StateSpace V),
            waveGroup_mem_waveDomain V U r⟩)) r :=
        (ℓv.hasFDerivAt.comp_hasDerivAt r hd0).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by
            dsimp only [ℓv, Function.comp_def]
            rw [neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
              StateSpace.velL_apply, real_inner_comm])
      refine hd_in.congr_deriv ?_
      dsimp only [ℓv]
      rw [neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        StateSpace.velL_apply, waveOperator_apply, StateSpace.vel_mk, real_inner_comm]
      let Ur : waveDomain V := ⟨waveGroup V r (U : StateSpace V), waveGroup_mem_waveDomain V U r⟩
      have heq_p := ellipticDualIso_eq_pivot_neg_fluxDeriv V Ur.2.1
      have hap := congrArg (fun ℓ : V1aDual V ↦ ℓ φ) heq_p
      rw [ellipticDualIso_apply, pivotCLM_apply, inner_neg_left] at hap
      linarith
    have hc_u : Continuous (fun r ↦ ⟪(waveGroup V r (U : StateSpace V)).disp, φ⟫_ℝ) :=
      (((innerSL ℝ φ).continuous).comp
        ((StateSpace.dispL V).continuous.comp ((waveGroup V).continuous_orbit _))).congr
        fun _ ↦ by
          dsimp only [Function.comp_apply, innerSL_apply_apply]
          rw [StateSpace.dispL_apply, real_inner_comm]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hd_u r) (hc_u.intervalIntegrable 0 s)
    rw [(waveGroup V).map_zero_apply] at hftc
    change -⟪(waveGroup V s (U : StateSpace V)).vel, V1a0Energy.valueCLM V φ⟫_ℝ =
      -⟪(U : StateSpace V).vel, V1a0Energy.valueCLM V φ⟫_ℝ +
        ∫ r in (0 : ℝ)..s, ⟪(waveGroup V r (U : StateSpace V)).disp, φ⟫_ℝ
    linarith
  -- Boundary part using `U₀ = [0; φ]` and `U₁ = [φ; 0]`
  let U₀ : (waveOperator V).domain := ⟨StateSpace.mk 0 (V1a0Energy.valueCLM V φ),
    ⟨by rw [StateSpace.disp_mk, V1a0Energy.jet_zero]; exact HasW12Flux.zero,
      φ, (StateSpace.vel_mk 0 _).symm⟩⟩
  let U₁ : (waveOperator V).domain := ⟨StateSpace.mk φ 0,
    ⟨by rw [StateSpace.disp_mk]; exact hu,
      0, (map_zero _).trans (StateSpace.vel_mk φ 0).symm⟩⟩
  have hAU : (waveOperator V U₀ : StateSpace V) = U₁ := by
    have hvl : velLift U₀ = φ := velLift_eq_of_eq U₀ (StateSpace.vel_mk 0 _).symm
    have hfd0 : U₀.2.1.fluxDeriv = 0 :=
      (U₀.2.1.fluxDeriv_congr HasW12Flux.zero
        (by dsimp only [U₀]; rw [StateSpace.disp_mk, V1a0Energy.jet_zero])).trans
        fluxDeriv_zero_jet
    exact (waveOperator_apply V U₀).trans (congrArg₂ StateSpace.mk hvl hfd0)
  let h₀ : ℝ → ℝ := fun τ ↦ domainTraceLeft V ⟨waveGroup V τ (U₀ : StateSpace V),
    waveGroup_mem_waveDomain V U₀ τ⟩
  let h₁ : ℝ → ℝ := fun τ ↦ domainTraceLeft V ⟨waveGroup V τ (U₁ : StateSpace V),
    waveGroup_mem_waveDomain V U₁ τ⟩
  let g₀ : ℝ → ℝ := fun τ ↦ domainTraceRight V ⟨waveGroup V τ (U₀ : StateSpace V),
    waveGroup_mem_waveDomain V U₀ τ⟩
  let g₁ : ℝ → ℝ := fun τ ↦ domainTraceRight V ⟨waveGroup V τ (U₁ : StateSpace V),
    waveGroup_mem_waveDomain V U₁ τ⟩
  have hh₀_0 : h₀ 0 = 0 := by
    dsimp only [h₀]
    rw [domainTraceLeft_def]
    have h0 : HasW12Flux D W (0 : WeightedH1Jet D W) := HasW12Flux.zero
    have hj : (waveGroup V 0 (U₀ : StateSpace V)).disp.jet = 0 := by
      rw [(waveGroup V).map_zero_apply]; dsimp only [U₀]
      rw [StateSpace.disp_mk, V1a0Energy.jet_zero]
    rw [HasW12Flux.fluxCont_congr _ h0 hj, fluxCont_zero_jet, zero_div]
  have hg₀_0 : g₀ 0 = 0 := by
    dsimp only [g₀]
    rw [domainTraceRight_def]
    have h0 : HasW12Flux D W (0 : WeightedH1Jet D W) := HasW12Flux.zero
    have hj : (waveGroup V 0 (U₀ : StateSpace V)).disp.jet = 0 := by
      rw [(waveGroup V).map_zero_apply]; dsimp only [U₀]
      rw [StateSpace.disp_mk, V1a0Energy.jet_zero]
    rw [HasW12Flux.fluxCont_congr _ h0 hj, fluxCont_zero_jet, zero_div]
  have hconv_L := intervalIntegral_conv_prim_eq hs_pos hs.2 fc
    (continuous_domainTraceLeft_orbit V U₀) (continuous_domainTraceLeft_orbit V U₁) hh₀_0
    (fun a b ↦ (intervalIntegral_domainTrace_of_waveOperator V U₀ U₁ hAU a b).1)
  have hconv_R := intervalIntegral_conv_prim_eq hs_pos hs.2 fd
    (continuous_domainTraceRight_orbit V U₀) (continuous_domainTraceRight_orbit V U₁) hg₀_0
    (fun a b ↦ (intervalIntegral_domainTrace_of_waveOperator V U₀ U₁ hAU a b).2)
  -- Express `pivotCLM V (transpositionState ... s) φ` via `U₀`
  have hp_s := transposition_pairing_eq_total V hT y₀ y₁ fc fd s (U₀ : StateSpace V)
  have hp_s_disp : (U₀ : StateSpace V).disp = 0 := StateSpace.disp_mk 0 _
  have hp_s_vel : (U₀ : StateSpace V).vel = V1a0Energy.valueCLM V φ := StateSpace.vel_mk 0 _
  rw [hp_s_disp, hp_s_vel, map_zero, zero_sub] at hp_s
  dsimp only [totalTranspositionFunctional, bdryFunctional] at hp_s
  rw [add_apply, innerSL_apply_apply, StateSpace.inner_eq,
    hp_s_disp, hp_s_vel, inner_zero_right, zero_add, sub_apply,
    _root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul,
    smul_eq_mul, inner_shiftReflect_revTraceLeft_eq V hT hs_pos hs.2 fc,
    inner_shiftReflect_revTraceRight_eq V hT hs_pos hs.2 fd] at hp_s
  have htrL_s : ∫ t in Ioo 0 s, fc t * backwardTraceLeftCLM V hs_pos (U₀ : StateSpace V) t =
      ∫ t in Ioo 0 s, fc t * h₀ (t - s) :=
    integral_congr_ae ((backwardTraceLeftCLM_ae_of_domain V hs_pos U₀).mono fun _ ht ↦ by
      dsimp only [h₀] at ht ⊢; rw [ht, backwardOrbit_subtype_eq V s U₀ rfl])
  have htrR_s : ∫ t in Ioo 0 s, fd t * backwardTraceRightCLM V hs_pos (U₀ : StateSpace V) t =
      ∫ t in Ioo 0 s, fd t * g₀ (t - s) :=
    integral_congr_ae ((backwardTraceRightCLM_ae_of_domain V hs_pos U₀).mono fun _ ht ↦ by
      dsimp only [g₀] at ht ⊢; rw [ht, backwardOrbit_subtype_eq V s U₀ rfl])
  rw [htrL_s, htrR_s] at hp_s
  -- Express `∫ r in 0..s, transpositionVel ... r φ` via `U₁`
  have hvel_ae : ∀ r ∈ Ioc 0 s, transpositionVel V hT y₀ y₁ fc fd r φ =
      ⟪(waveGroup V r Z₀).disp, φ⟫_ℝ +
        W.a D.c * (∫ t in Ioo 0 s, fc t * (if t < r then h₁ (t - r) else 0)) -
        W.a D.d * (∫ t in Ioo 0 s, fd t * (if t < r then g₁ (t - r) else 0)) := by
    intro r hr
    have hpr := transposition_pairing_eq_total V hT y₀ y₁ fc fd r (U₁ : StateSpace V)
    have h1_disp : (U₁ : StateSpace V).disp = φ := StateSpace.disp_mk φ 0
    have h1_vel : (U₁ : StateSpace V).vel = 0 := StateSpace.vel_mk φ 0
    rw [h1_disp, h1_vel, inner_zero_right, sub_zero] at hpr
    dsimp only [totalTranspositionFunctional, bdryFunctional] at hpr
    rw [add_apply, innerSL_apply_apply, StateSpace.inner_eq,
      h1_disp, h1_vel, inner_zero_right, add_zero, sub_apply,
      _root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul,
      smul_eq_mul, inner_shiftReflect_revTraceLeft_eq V hT hr.1 (hr.2.trans hs.2) fc,
      inner_shiftReflect_revTraceRight_eq V hT hr.1 (hr.2.trans hs.2) fd] at hpr
    have hL_r : ∫ t in Ioo 0 r, fc t * backwardTraceLeftCLM V hr.1 (U₁ : StateSpace V) t =
        ∫ t in Ioo 0 s, fc t * (if t < r then h₁ (t - r) else 0) := by
      have heq1 : ∫ t in Ioo 0 r, fc t * backwardTraceLeftCLM V hr.1 (U₁ : StateSpace V) t =
          ∫ t in Ioo 0 r, fc t * h₁ (t - r) :=
        integral_congr_ae ((backwardTraceLeftCLM_ae_of_domain V hr.1 U₁).mono fun _ ht ↦ by
          dsimp only [h₁] at ht ⊢; rw [ht, backwardOrbit_subtype_eq V r U₁ rfl])
      rw [heq1, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases htr : t ∈ Ioo 0 r
      · have hts : t ∈ Ioo 0 s := ⟨htr.1, htr.2.trans_le hr.2⟩
        rw [indicator_of_mem htr, indicator_of_mem hts, ite_pos htr.2]
      · rw [indicator_of_notMem htr]
        by_cases hts : t ∈ Ioo 0 s
        · have hnr : ¬t < r := fun hlt ↦ htr ⟨hts.1, hlt⟩
          rw [indicator_of_mem hts, ite_neg hnr, mul_zero]
        · rw [indicator_of_notMem hts]
    have hR_r : ∫ t in Ioo 0 r, fd t * backwardTraceRightCLM V hr.1 (U₁ : StateSpace V) t =
        ∫ t in Ioo 0 s, fd t * (if t < r then g₁ (t - r) else 0) := by
      have heq1 : ∫ t in Ioo 0 r, fd t * backwardTraceRightCLM V hr.1 (U₁ : StateSpace V) t =
          ∫ t in Ioo 0 r, fd t * g₁ (t - r) :=
        integral_congr_ae ((backwardTraceRightCLM_ae_of_domain V hr.1 U₁).mono fun _ ht ↦ by
          dsimp only [g₁] at ht ⊢; rw [ht, backwardOrbit_subtype_eq V r U₁ rfl])
      rw [heq1, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases htr : t ∈ Ioo 0 r
      · have hts : t ∈ Ioo 0 s := ⟨htr.1, htr.2.trans_le hr.2⟩
        rw [indicator_of_mem htr, indicator_of_mem hts, ite_pos htr.2]
      · rw [indicator_of_notMem htr]
        by_cases hts : t ∈ Ioo 0 s
        · have hnr : ¬t < r := fun hlt ↦ htr ⟨hts.1, hlt⟩
          rw [indicator_of_mem hts, ite_neg hnr, mul_zero]
        · rw [indicator_of_notMem hts]
    rw [hpr, hL_r, hR_r]
    ring
  have hint_congr : (∫ r in (0 : ℝ)..s, transpositionVel V hT y₀ y₁ fc fd r φ) =
      (∫ r in (0 : ℝ)..s, ⟪(waveGroup V r Z₀).disp, φ⟫_ℝ) +
        W.a D.c * (∫ r in (0 : ℝ)..s, ∫ t in Ioo 0 s, fc t * (if t < r then h₁ (t - r) else 0)) -
        W.a D.d *
          (∫ r in (0 : ℝ)..s, ∫ t in Ioo 0 s, fd t * (if t < r then g₁ (t - r) else 0)) := by
    have hc_hom : IntervalIntegrable (fun r ↦ ⟪(waveGroup V r Z₀).disp, φ⟫_ℝ) volume 0 s :=
      ((((innerSL ℝ φ).continuous.comp
        ((StateSpace.dispL V).continuous.comp ((waveGroup V).continuous_orbit Z₀))).congr
          fun _ ↦ by
            dsimp only [Function.comp_apply, innerSL_apply_apply]
            rw [StateSpace.dispL_apply, real_inner_comm]))
        |>.intervalIntegrable 0 s
    have : IsFiniteMeasure (volume.restrict (Ioc 0 s)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hiL : IntervalIntegrable
        (fun r ↦ ∫ t in Ioo 0 s, fc t * (if t < r then h₁ (t - r) else 0)) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
      obtain ⟨τ_m, _, hmax⟩ := (isCompact_Icc (a := -s) (b := s)).exists_isMaxOn
        ⟨0, by linarith, by linarith⟩ (continuous_domainTraceLeft_orbit V U₁).norm.continuousOn
      have hfc_s : Integrable fc (volume.restrict (Ioo 0 s)) :=
        ((Lp.memLp fc).integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2) le_rfl)
      have hprod : Integrable (uncurry fun r t ↦ fc t * (if t < r then h₁ (t - r) else 0))
          ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioo 0 s))) := by
        refine ((integrable_const ‖h₁ τ_m‖).mul_prod hfc_s.norm).mono' ?_ ?_
        · exact hfc_s.aestronglyMeasurable.comp_snd.mul
            (Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
              ((continuous_domainTraceLeft_orbit V U₁).measurable.comp
                (continuous_snd.sub continuous_fst).measurable)
              measurable_const).aestronglyMeasurable
        · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioo)]
          refine Eventually.of_forall fun p hp ↦ ?_
          dsimp only [uncurry]
          rw [norm_mul, mul_comm ‖h₁ τ_m‖]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          split_ifs
          · exact hmax ⟨by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2],
              by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩
          · rw [norm_zero]; exact norm_nonneg _
      exact hprod.integral_prod_left
    have hiR : IntervalIntegrable
        (fun r ↦ ∫ t in Ioo 0 s, fd t * (if t < r then g₁ (t - r) else 0)) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
      obtain ⟨τ_m, _, hmax⟩ := (isCompact_Icc (a := -s) (b := s)).exists_isMaxOn
        ⟨0, by linarith, by linarith⟩ (continuous_domainTraceRight_orbit V U₁).norm.continuousOn
      have hfd_s : Integrable fd (volume.restrict (Ioo 0 s)) :=
        ((Lp.memLp fd).integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hs.2) le_rfl)
      have hprod : Integrable (uncurry fun r t ↦ fd t * (if t < r then g₁ (t - r) else 0))
          ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioo 0 s))) := by
        refine ((integrable_const ‖g₁ τ_m‖).mul_prod hfd_s.norm).mono' ?_ ?_
        · exact hfd_s.aestronglyMeasurable.comp_snd.mul
            (Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
              ((continuous_domainTraceRight_orbit V U₁).measurable.comp
                (continuous_snd.sub continuous_fst).measurable)
              measurable_const).aestronglyMeasurable
        · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioo)]
          refine Eventually.of_forall fun p hp ↦ ?_
          dsimp only [uncurry]
          rw [norm_mul, mul_comm ‖g₁ τ_m‖]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          split_ifs
          · exact hmax ⟨by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2],
              by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩
          · rw [norm_zero]; exact norm_nonneg _
      exact hprod.integral_prod_left
    have hae_eq : ∫ r in (0 : ℝ)..s, transpositionVel V hT y₀ y₁ fc fd r φ =
        ∫ r in (0 : ℝ)..s, (⟪(waveGroup V r Z₀).disp, φ⟫_ℝ +
          W.a D.c * (∫ t in Ioo 0 s, fc t * (if t < r then h₁ (t - r) else 0)) -
          W.a D.d * (∫ t in Ioo 0 s, fd t * (if t < r then g₁ (t - r) else 0))) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ by
        rw [uIoc_of_le hs.1] at hr; exact hvel_ae r hr)
    rw [hae_eq, intervalIntegral.integral_sub (hc_hom.add (hiL.const_mul _)) (hiR.const_mul _),
      intervalIntegral.integral_add hc_hom (hiL.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Boundary part of `U₀` (`vel = φ`) in `pivot_transpositionState_eq_integral`:
  have hZ₀_vel : Z₀.vel = -y₀ := StateSpace.vel_mk _ (-y₀)
  have hhZ := h_hom Z₀
  rw [hZ₀_vel, inner_neg_left, neg_neg] at hhZ
  rw [pivotCLM_apply, pivotCLM_apply, hint_congr, hconv_L, hconv_R]
  linarith

/-! ### `Definition 5.2` and the Transposition Well-Posedness Theorem (`main.tex:1110-1186`) -/

/-- `Definition 5.2` (`main.tex:1110-1159`): `(y, y')` is a `V¹_a`-solution by transposition of
`(5.1.a)`–`(5.1.d)` on `[0, T]` if `y ∈ C([0, T]; L²(Ω))`, `y' ∈ C([0, T]; V⁻¹_a(Ω))`,
`s ↦ pivotCLM V (y s)` has derivative `y'` on `[0, T]` (`y ∈ C¹([0, T]; V⁻¹_a(Ω))`),
`(y(0), y'(0)) = (y₀, y₁)`, and the transposition identity `(5.2)` holds on `(0, T]`. -/
structure IsTranspositionSolution {T : ℝ} (_hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T)))
    (y : ℝ → Lp ℝ 2 (volume.restrict D.omega)) (y' : ℝ → V1aDual V) : Prop where
  continuousOn_state : ContinuousOn y (Icc 0 T)
  continuousOn_vel : ContinuousOn y' (Icc 0 T)
  hasDerivWithinAt_pivot : ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun s ↦ pivotCLM V (y s)) (y' t) (Icc 0 T) t
  init_state : y 0 = y₀
  init_vel : y' 0 = y₁
  transposition_eq : ∀ (s : ℝ) (hs : 0 < s), s ≤ T → ∀ W_s : StateSpace V,
    y' s W_s.disp - ⟪y s, W_s.vel⟫_ℝ =
      y₁ (backwardOrbit V s W_s 0).disp - ⟪y₀, (backwardOrbit V s W_s 0).vel⟫_ℝ -
        W.a D.d * (∫ t in Ioo 0 s, fd t * backwardTraceRightCLM V hs W_s t) +
        W.a D.c * (∫ t in Ioo 0 s, fc t * backwardTraceLeftCLM V hs W_s t)

/-- Terminal-time transposition identity `(5.2)` (`main.tex:1119-1124`) at `s = T`. -/
lemma IsTranspositionSolution.terminal_eq {V : V1a0Space D W} {T : ℝ} {hT : 0 < T}
    {y₀ : Lp ℝ 2 (volume.restrict D.omega)} {y₁ : V1aDual V}
    {fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))}
    {y : ℝ → Lp ℝ 2 (volume.restrict D.omega)} {y' : ℝ → V1aDual V}
    (hy : IsTranspositionSolution V hT y₀ y₁ fc fd y y') (W_T : StateSpace V) :
    y' T W_T.disp - ⟪y T, W_T.vel⟫_ℝ =
      y₁ (backwardOrbit V T W_T 0).disp - ⟪y₀, (backwardOrbit V T W_T 0).vel⟫_ℝ -
        W.a D.d * (∫ t in Ioo 0 T, fd t * backwardTraceRightCLM V hT W_T t) +
        W.a D.c * (∫ t in Ioo 0 T, fc t * backwardTraceLeftCLM V hT W_T t) :=
  hy.transposition_eq T hT le_rfl W_T

/-- `(transpositionState, transpositionVel)` is a `V¹_a`-solution by transposition (`Def 5.2`). -/
theorem isTranspositionSolution_transposition {T : ℝ} (hT : 0 < T)
    (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
    (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))) :
    IsTranspositionSolution V hT y₀ y₁ fc fd
      (transpositionState V hT y₀ y₁ fc fd) (transpositionVel V hT y₀ y₁ fc fd) where
  continuousOn_state := (continuous_transpositionState V hT y₀ y₁ fc fd).continuousOn
  continuousOn_vel := (continuous_transpositionVel V hT y₀ y₁ fc fd).continuousOn
  hasDerivWithinAt_pivot := fun t ht ↦ by
    let Y : ℝ → V1aDual V := fun s ↦
      pivotCLM V y₀ + ∫ r in (0 : ℝ)..s, transpositionVel V hT y₀ y₁ fc fd r
    have hY_deriv : HasDerivAt Y (transpositionVel V hT y₀ y₁ fc fd t) t := by
      simpa only [zero_add] using
        ((continuous_transpositionVel V hT y₀ y₁ fc fd).integral_hasStrictDerivAt 0 t)
          |>.hasDerivAt.const_add (pivotCLM V y₀)
    exact hY_deriv.hasDerivWithinAt.congr
      (fun s hs ↦ pivot_transpositionState_eq_integral V hT y₀ y₁ fc fd hs)
      (pivot_transpositionState_eq_integral V hT y₀ y₁ fc fd ht)
  init_state := transpositionState_zero V hT y₀ y₁ fc fd
  init_vel := transpositionVel_zero V hT y₀ y₁ fc fd
  transposition_eq := fun s hs hsT W_s ↦
    transposition_identity_of_pos_le V hT hs hsT y₀ y₁ fc fd W_s

/-- Uniqueness of `V¹_a`-solutions by transposition on `[0, T]` (`main.tex:1175-1180`). -/
theorem IsTranspositionSolution.unique {V : V1a0Space D W} {T : ℝ} {hT : 0 < T}
    {y₀ : Lp ℝ 2 (volume.restrict D.omega)} {y₁ : V1aDual V}
    {fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))}
    {y₁_s y₂_s : ℝ → Lp ℝ 2 (volume.restrict D.omega)} {y'₁_s y'₂_s : ℝ → V1aDual V}
    (h1 : IsTranspositionSolution V hT y₀ y₁ fc fd y₁_s y'₁_s)
    (h2 : IsTranspositionSolution V hT y₀ y₁ fc fd y₂_s y'₂_s) :
    EqOn y₁_s y₂_s (Icc 0 T) ∧ EqOn y'₁_s y'₂_s (Icc 0 T) := by
  have heq_pos : ∀ s ∈ Ioc 0 T, y₁_s s = y₂_s s ∧ y'₁_s s = y'₂_s s := fun s hs ↦ by
    refine ⟨?_, ?_⟩
    · apply ext_inner_right ℝ
      intro w
      have e1 := h1.transposition_eq s hs.1 hs.2 (StateSpace.mk 0 w)
      have e2 := h2.transposition_eq s hs.1 hs.2 (StateSpace.mk 0 w)
      rw [StateSpace.disp_mk, StateSpace.vel_mk, map_zero, zero_sub] at e1 e2
      linarith
    · ext v
      have e1 := h1.transposition_eq s hs.1 hs.2 (StateSpace.mk v 0)
      have e2 := h2.transposition_eq s hs.1 hs.2 (StateSpace.mk v 0)
      rw [StateSpace.disp_mk, StateSpace.vel_mk, inner_zero_right, sub_zero] at e1 e2
      exact e1.trans e2.symm
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · exact h1.init_state.trans h2.init_state.symm
    · exact (heq_pos s ⟨hpos, hs.2⟩).1
  · rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · exact h1.init_vel.trans h2.init_vel.symm
    · exact (heq_pos s ⟨hpos, hs.2⟩).2

/-- Linearity of `transpositionState` and `transpositionVel` in `(y₀, y₁, f_c, f_d)`
(`main.tex:1181`). -/
theorem transposition_linear {T : ℝ} (hT : 0 < T)
    (c₁ c₂ : ℝ)
    (y₀₁ y₀₂ : Lp ℝ 2 (volume.restrict D.omega)) (y₁₁ y₁₂ : V1aDual V)
    (fc₁ fc₂ fd₁ fd₂ : Lp ℝ 2 (volume.restrict (Ioo 0 T))) (s : ℝ) :
    transpositionState V hT (c₁ • y₀₁ + c₂ • y₀₂) (c₁ • y₁₁ + c₂ • y₁₂)
        (c₁ • fc₁ + c₂ • fc₂) (c₁ • fd₁ + c₂ • fd₂) s =
      c₁ • transpositionState V hT y₀₁ y₁₁ fc₁ fd₁ s +
        c₂ • transpositionState V hT y₀₂ y₁₂ fc₂ fd₂ s ∧
    transpositionVel V hT (c₁ • y₀₁ + c₂ • y₀₂) (c₁ • y₁₁ + c₂ • y₁₂)
        (c₁ • fc₁ + c₂ • fc₂) (c₁ • fd₁ + c₂ • fd₂) s =
      c₁ • transpositionVel V hT y₀₁ y₁₁ fc₁ fd₁ s +
        c₂ • transpositionVel V hT y₀₂ y₁₂ fc₂ fd₂ s := by
  have htot : totalTranspositionFunctional V hT (c₁ • y₀₁ + c₂ • y₀₂) (c₁ • y₁₁ + c₂ • y₁₂)
        (c₁ • fc₁ + c₂ • fc₂) (c₁ • fd₁ + c₂ • fd₂) s =
      c₁ • totalTranspositionFunctional V hT y₀₁ y₁₁ fc₁ fd₁ s +
        c₂ • totalTranspositionFunctional V hT y₀₂ y₁₂ fc₂ fd₂ s := by
    ext Z
    dsimp only [totalTranspositionFunctional, bdryFunctional]
    have hZ_eq : StateSpace.mk ((ellipticDualIso V).symm (c₁ • y₁₁ + c₂ • y₁₂))
        (-(c₁ • y₀₁ + c₂ • y₀₂)) =
        c₁ • StateSpace.mk ((ellipticDualIso V).symm y₁₁) (-y₀₁) +
          c₂ • StateSpace.mk ((ellipticDualIso V).symm y₁₂) (-y₀₂) := by
      apply StateSpace.ext <;> simp [map_add, map_smul]; abel
    simp only [add_apply, sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    rw [hZ_eq]
    simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · dsimp only [transpositionState]
    rw [htot]
    have hcomp : (c₁ • totalTranspositionFunctional V hT y₀₁ y₁₁ fc₁ fd₁ s +
        c₂ • totalTranspositionFunctional V hT y₀₂ y₁₂ fc₂ fd₂ s).comp (StateSpace.inrL V) =
        c₁ • ((totalTranspositionFunctional V hT y₀₁ y₁₁ fc₁ fd₁ s).comp (StateSpace.inrL V)) +
          c₂ • ((totalTranspositionFunctional V hT y₀₂ y₁₂ fc₂ fd₂ s).comp (StateSpace.inrL V)) :=
      by ext; simp
    rw [hcomp, map_add, map_smul, map_smul, neg_add, ← smul_neg, ← smul_neg]
  · dsimp only [transpositionVel]
    rw [htot]
    ext v; simp

/-- **Transposition Well-Posedness Theorem** (`main.tex:1176-1186`): for every `T > 0`, there is a
constant `C_T > 0` depending only on `(D, W, V, T)` such that for any `(y₀, y₁) ∈ L²(Ω) × V⁻¹_a(Ω)`
and `f_c, f_d ∈ L²(0, T)`, `(5.1.a)`–`(5.1.d)` admits a unique `V¹_a`-solution by transposition on
`[0, T]`, and its `L^∞(0, T; L²(Ω) × V⁻¹_a(Ω))` norm satisfies the continuous-dependence bound
`main.tex:1183-1185`. -/
theorem transposition_well_posedness {T : ℝ} (hT : 0 < T) :
    ∃ C_T > 0, ∀ (y₀ : Lp ℝ 2 (volume.restrict D.omega)) (y₁ : V1aDual V)
      (fc fd : Lp ℝ 2 (volume.restrict (Ioo 0 T))),
      IsTranspositionSolution V hT y₀ y₁ fc fd
        (transpositionState V hT y₀ y₁ fc fd) (transpositionVel V hT y₀ y₁ fc fd) ∧
      (∀ y₂ y'₂, IsTranspositionSolution V hT y₀ y₁ fc fd y₂ y'₂ →
        EqOn y₂ (transpositionState V hT y₀ y₁ fc fd) (Icc 0 T) ∧
          EqOn y'₂ (transpositionVel V hT y₀ y₁ fc fd) (Icc 0 T)) ∧
      (∀ s ∈ Icc 0 T,
        ‖transpositionState V hT y₀ y₁ fc fd s‖ + ‖transpositionVel V hT y₀ y₁ fc fd s‖ ≤
          C_T * (‖y₀‖ + ‖y₁‖ + ‖fc‖ + ‖fd‖)) := by
  let K : ℝ := 1 + W.a D.c * ‖revTraceLeftCLM V hT‖ + W.a D.d * ‖revTraceRightCLM V hT‖
  have hac_nn : 0 ≤ W.a D.c := (W.a_pos D.c (left_mem_Icc.2 D.c_le_d) D.hc_lt_one.ne).le
  have had_nn : 0 ≤ W.a D.d := (W.a_pos D.d (right_mem_Icc.2 D.c_le_d) D.one_lt_hd.ne').le
  have hK_pos : 0 < K := by
    dsimp only [K]
    linarith [mul_nonneg hac_nn (norm_nonneg (revTraceLeftCLM V hT)),
      mul_nonneg had_nn (norm_nonneg (revTraceRightCLM V hT))]
  refine ⟨2 * K, by positivity, fun y₀ y₁ fc fd ↦ ⟨isTranspositionSolution_transposition V hT
    y₀ y₁ fc fd, fun y₂ y'₂ h2 ↦ h2.unique (isTranspositionSolution_transposition V hT y₀ y₁ fc fd),
    fun s _ ↦ ?_⟩⟩
  -- Bound `‖totalTranspositionFunctional ... s‖ ≤ K * (‖y₀‖ + ‖y₁‖ + ‖fc‖ + ‖fd‖)`
  have htot_le : ‖totalTranspositionFunctional V hT y₀ y₁ fc fd s‖ ≤
      K * (‖y₀‖ + ‖y₁‖ + ‖fc‖ + ‖fd‖) := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hK_pos.le (by positivity)) fun Z ↦ ?_
    dsimp only [totalTranspositionFunctional, bdryFunctional]
    rw [add_apply, sub_apply, _root_.smul_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply,
      smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
    let Z₀ := StateSpace.mk ((ellipticDualIso V).symm y₁) (-y₀)
    have hZ₀_norm : ‖Z₀‖ ≤ ‖y₀‖ + ‖y₁‖ := by
      have hsq : ‖Z₀‖ ^ 2 ≤ (‖y₀‖ + ‖y₁‖) ^ 2 := by
        rw [StateSpace.norm_sq_eq, StateSpace.disp_mk, StateSpace.vel_mk,
          LinearIsometryEquiv.norm_map, norm_neg]
        nlinarith [norm_nonneg y₀, norm_nonneg y₁]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have h1 : |⟪waveGroup V s Z₀, Z⟫_ℝ| ≤ (‖y₀‖ + ‖y₁‖) * ‖Z‖ :=
      (abs_real_inner_le_norm (waveGroup V s Z₀) Z).trans
        (by rw [norm_waveGroup_apply]; exact mul_le_mul_of_nonneg_right hZ₀_norm (norm_nonneg Z))
    have h2 : |W.a D.c * ⟪shiftReflectLp s (extendZeroLpCLM T fc), revTraceLeftCLM V hT Z⟫_ℝ| ≤
        (W.a D.c * ‖revTraceLeftCLM V hT‖ * ‖fc‖) * ‖Z‖ := by
      rw [abs_mul, abs_of_nonneg hac_nn]
      have hfc_le : ‖shiftReflectLp s (extendZeroLpCLM T fc)‖ ≤ ‖fc‖ := by
        rw [norm_shiftReflectLp]; exact norm_extendZeroLpCLM_le T fc
      have hcs := (abs_real_inner_le_norm (shiftReflectLp s (extendZeroLpCLM T fc))
        (revTraceLeftCLM V hT Z)).trans (mul_le_mul hfc_le
        ((revTraceLeftCLM V hT).le_opNorm Z) (norm_nonneg _) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hcs hac_nn).trans_eq (by ring)
    have h3 : |W.a D.d * ⟪shiftReflectLp s (extendZeroLpCLM T fd), revTraceRightCLM V hT Z⟫_ℝ| ≤
        (W.a D.d * ‖revTraceRightCLM V hT‖ * ‖fd‖) * ‖Z‖ := by
      rw [abs_mul, abs_of_nonneg had_nn]
      have hfd_le : ‖shiftReflectLp s (extendZeroLpCLM T fd)‖ ≤ ‖fd‖ := by
        rw [norm_shiftReflectLp]; exact norm_extendZeroLpCLM_le T fd
      have hcs := (abs_real_inner_le_norm (shiftReflectLp s (extendZeroLpCLM T fd))
        (revTraceRightCLM V hT Z)).trans (mul_le_mul hfd_le
        ((revTraceRightCLM V hT).le_opNorm Z) (norm_nonneg _) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left hcs had_nn).trans_eq (by ring)
    have htri : |⟪waveGroup V s Z₀, Z⟫_ℝ +
          (W.a D.c * ⟪shiftReflectLp s (extendZeroLpCLM T fc), revTraceLeftCLM V hT Z⟫_ℝ -
            W.a D.d * ⟪shiftReflectLp s (extendZeroLpCLM T fd), revTraceRightCLM V hT Z⟫_ℝ)| ≤
        |⟪waveGroup V s Z₀, Z⟫_ℝ| +
          |W.a D.c * ⟪shiftReflectLp s (extendZeroLpCLM T fc), revTraceLeftCLM V hT Z⟫_ℝ| +
          |W.a D.d * ⟪shiftReflectLp s (extendZeroLpCLM T fd), revTraceRightCLM V hT Z⟫_ℝ| := by
      linarith [abs_add_le ⟪waveGroup V s Z₀, Z⟫_ℝ
        (W.a D.c * ⟪shiftReflectLp s (extendZeroLpCLM T fc), revTraceLeftCLM V hT Z⟫_ℝ -
          W.a D.d * ⟪shiftReflectLp s (extendZeroLpCLM T fd), revTraceRightCLM V hT Z⟫_ℝ),
        abs_sub (W.a D.c * ⟪shiftReflectLp s (extendZeroLpCLM T fc), revTraceLeftCLM V hT Z⟫_ℝ)
          (W.a D.d * ⟪shiftReflectLp s (extendZeroLpCLM T fd), revTraceRightCLM V hT Z⟫_ℝ)]
    have hsum : (‖y₀‖ + ‖y₁‖) + W.a D.c * ‖revTraceLeftCLM V hT‖ * ‖fc‖ +
        W.a D.d * ‖revTraceRightCLM V hT‖ * ‖fd‖ ≤ K * (‖y₀‖ + ‖y₁‖ + ‖fc‖ + ‖fd‖) := by
      dsimp only [K]
      nlinarith [mul_nonneg hac_nn (norm_nonneg (revTraceLeftCLM V hT)),
        mul_nonneg had_nn (norm_nonneg (revTraceRightCLM V hT)),
        norm_nonneg y₀, norm_nonneg y₁, norm_nonneg fc, norm_nonneg fd]
    exact (by linarith : _ ≤ ((‖y₀‖ + ‖y₁‖) + W.a D.c * ‖revTraceLeftCLM V hT‖ * ‖fc‖ +
      W.a D.d * ‖revTraceRightCLM V hT‖ * ‖fd‖) * ‖Z‖).trans
      (mul_le_mul_of_nonneg_right hsum (norm_nonneg Z))
  have hstate_le : ‖transpositionState V hT y₀ y₁ fc fd s‖ ≤
      ‖totalTranspositionFunctional V hT y₀ y₁ fc fd s‖ := by
    dsimp only [transpositionState]
    rw [norm_neg, LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ← StateSpace.norm_inrL_apply V v]
    exact (totalTranspositionFunctional V hT y₀ y₁ fc fd s).le_opNorm _
  have hvel_le : ‖transpositionVel V hT y₀ y₁ fc fd s‖ ≤
      ‖totalTranspositionFunctional V hT y₀ y₁ fc fd s‖ := by
    dsimp only [transpositionVel]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ← StateSpace.norm_inlL_apply V u]
    exact (totalTranspositionFunctional V hT y₀ y₁ fc fd s).le_opNorm _
  linarith

end TranspositionConstruction

end Papers.arxiv_2103_08260
