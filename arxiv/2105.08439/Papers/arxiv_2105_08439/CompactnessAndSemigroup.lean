module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08439.DampedInverse
public import Papers.arxiv_2105_08439.Defs
public import Papers.arxiv_2105_08439.IntegrationByParts
public import Papers.arxiv_2105_08439.InverseOperator
public import Papers.arxiv_2105_08439.Operators
public import Papers.arxiv_2105_08439.StateSpace
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Semigroups.Dissipative.Basic
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Compactness, Resolvent Properties, Semigroup Generation, and Trajectory Precompactness

This module formalizes:
1. Density of the operator domain `D(\tilde{A}) = D(A)` in the physical state space `X₀`.
2. Compactness of `A⁻¹` (`arXiv:2105.08439`, Lemma 2, lines 332–341) and `\tilde{A}⁻¹` via
   Arzelà–Ascoli compactness of `W^{1,2}(a, b) ↪ L²(a, b)`.
3. Compactness of the closed-loop resolvent `R_λ(\tilde{A}) = (I - λ \tilde{A})⁻¹` for all `λ > 0`
   (Theorem 1, ``, lines 390–468), maximality / `m`-dissipativity of `\tilde{A}` and `A`
   (Remark 1, lines 470–472), and generation of `C₀`-contraction semigroups on `X₀`
   (Corollary 1, lines 326–328).
4. Precompactness of closed-loop trajectories `{\tilde{S}(t) ξ₀ : t ≥ 0}` in `X₀`
   (Section 4, line 388).

## Main declarations

* `Papers.arxiv_2105_08439.dense_beamDomain`: density of `D(\tilde{A}) = D(A)` in `X₀`.
* `Papers.arxiv_2105_08439.isCompactOperator_undampedBeamInvCLM`: Lemma 2 (`A⁻¹` is compact).
* `Papers.arxiv_2105_08439.dampedBeamResolventOneSubCLM`,
  `Papers.arxiv_2105_08439.isCompactOperator_dampedBeamResolventOneSubCLM`: Theorem 1
  (``), compactness of `(I - λ \tilde{A})⁻¹ : X₀ →L[ℝ] X₀`.
* `Papers.arxiv_2105_08439.isMDissipative_dampedBeamOp`,
  `Papers.arxiv_2105_08439.dampedBeamSemigroup`: Remark 1 (`m`-dissipativity) and Corollary 1
  (`C₀`-contraction semigroup generation).
* `Papers.arxiv_2105_08439.precompact_dampedBeamSemigroup_orbit`: precompactness of closed-loop
  trajectories in `X₀`.

## Source correspondence

* `Asymptotic.tex`:
  * Section 3 (`lines 321–330`): `dense_beamDomain`, `isMDissipative_dampedBeamOp`,
    `dampedBeamSemigroup` (Corollary 1).
  * Lemma 2 (`lines 332–341`): `isCompactOperator_undampedBeamInvCLM`.
  * Theorem 1 (``, `lines 390–468`) and Remark 1 (`lines 470–472`):
    `dampedBeamResolventOneSubCLM`, `isCompactOperator_dampedBeamResolventOneSubCLM`,
    `surjective_one_sub_smul_dampedBeamOp`, `precompact_dampedBeamSemigroup_orbit`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

/-! ### Section 1: Density of `D(\tilde{A}) = D(A)` in `X₀` -/

section DomainDensity

variable {k : ℕ} (P : BeamShaker k)

/-- The orthogonal complement of `beamDomain P` in `BeamStateSpace P` is trivial (`⊥`). -/
theorem orthogonal_beamDomain_eq_bot : (beamDomain P)ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro η hη
  rw [Submodule.mem_orthogonal] at hη
  obtain ⟨ζ, hAζ⟩ := (undampedBeamOp_bijective P).2 η
  obtain ⟨ξ, hAξ⟩ := (undampedBeamOp_bijective P).2 (ζ : BeamStateSpace P)
  have h1 : ⟪(ξ : BeamStateSpace P), η⟫_ℝ = 0 :=
    hη (ξ : BeamStateSpace P) (mem_beamDomain_of_undamped P ξ)
  have hskew := inner_undampedBeamOp_skew P ξ ζ
  rw [hAξ, real_inner_self_eq_norm_sq, hAζ] at hskew
  rw [← neg_neg ⟪(ξ : BeamStateSpace P), η⟫_ℝ, ← hskew, neg_eq_zero, sq_eq_zero_iff,
    norm_eq_zero] at h1
  have hζ0 : ζ = 0 := Subtype.ext h1
  rw [← hAζ, hζ0, (undampedBeamOp P).map_zero]
  exact Submodule.zero_mem _

/-- `D(\tilde{A}) = D(A)` is dense in the physical Hilbert space `BeamStateSpace P`. -/
theorem dense_beamDomain : Dense (beamDomain P : Set (BeamStateSpace P)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  exact orthogonal_beamDomain_eq_bot P

end DomainDensity

/-! ### Section 2: Compactness of `A⁻¹` and `\tilde{A}⁻¹` (Lemma 2) -/

section CompactInverses

private lemma continuousMap_memLp_Ioo (a b : ℝ) (hab : a ≤ b) (f : C(Icc a b, ℝ)) :
    MemLp (fun x ↦ f (projIcc a b hab x)) 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  exact MemLp.of_bound (f.continuous.comp continuous_projIcc).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun x ↦ f.norm_coe_le_norm _)

private def continuousMapToLpCLM (a b : ℝ) (hab : a ≤ b) :
    C(Icc a b, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (continuousMap_memLp_Ioo a b hab f).toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(continuousMap_memLp_Ioo a b hab (f + g)).coeFn_toLp,
          (continuousMap_memLp_Ioo a b hab f).coeFn_toLp,
          (continuousMap_memLp_Ioo a b hab g).coeFn_toLp,
          Lp.coeFn_add ((continuousMap_memLp_Ioo a b hab f).toLp _)
            ((continuousMap_memLp_Ioo a b hab g).toLp _)] with x hfg hf hg hadd
        rw [hfg, hadd, Pi.add_apply, hf, hg, ContinuousMap.add_apply]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(continuousMap_memLp_Ioo a b hab (c • f)).coeFn_toLp,
          (continuousMap_memLp_Ioo a b hab f).coeFn_toLp,
          Lp.coeFn_smul c ((continuousMap_memLp_Ioo a b hab f).toLp _)] with x hcf hf hsmul
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hf,
          ContinuousMap.smul_apply, smul_eq_mul] }
    (Real.sqrt (b - a))
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hmeas : AEStronglyMeasurable (fun x ↦ f (projIcc a b hab x))
          (volume.restrict (Ioo a b)) :=
        (f.continuous.comp continuous_projIcc).aestronglyMeasurable
      have hbound : eLpNorm (fun x ↦ f (projIcc a b hab x)) 2 (volume.restrict (Ioo a b)) ≤
          volume.restrict (Ioo a b) Set.univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal ‖f‖ :=
        eLpNorm_le_of_ae_bound hmeas (ae_of_all _ fun x ↦ f.norm_coe_le_norm _)
      rw [Lp.norm_def, eLpNorm_congr_ae (continuousMap_memLp_Ioo a b hab f).coeFn_toLp]
      have hvol : volume.restrict (Ioo a b) Set.univ = ENNReal.ofReal (b - a) := by
        simp [Real.volume_Ioo]
      have htoReal : (ENNReal.toReal 2)⁻¹ = (1 / 2 : ℝ) := by norm_num
      have hrpow :
          ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((b - a) ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) (by norm_num)]
      rw [hvol, htoReal, hrpow, ← ENNReal.ofReal_mul (by positivity)] at hbound
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
      rw [ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow] at h1
      exact h1

private lemma abs_integral_Ioo_le_sqrt_mul_norm {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v)
    (hvb : v ≤ b) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    |∫ r in u..v, g r| ≤ Real.sqrt (v - u) * ‖g‖ := by
  have hsub : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hau hvb
  have hmem_sub : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Ioo u v)) :=
    (Lp.memLp g).mono_measure (Measure.restrict_mono hsub le_rfl)
  let g_sub : Lp ℝ 2 (volume.restrict (Ioo u v)) := hmem_sub.toLp (g : ℝ → ℝ)
  let c1 : Lp ℝ 2 (volume.restrict (Ioo u v)) := Lp.const 2 (volume.restrict (Ioo u v)) (1 : ℝ)
  have hcs := abs_real_inner_le_norm c1 g_sub
  have hinner : ⟪c1, g_sub⟫_ℝ = ∫ r in u..v, g r := by
    rw [L2.inner_def, intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (Ioo u v)) (1 : ℝ),
      hmem_sub.coeFn_toLp] with r hr1 hrg
    have hr1' : (c1 : ℝ → ℝ) r = 1 := by
      change (Lp.const 2 (volume.restrict (Ioo u v)) (1 : ℝ) : ℝ → ℝ) r = 1
      rw [hr1]; rfl
    rw [RCLike.inner_apply, conj_trivial, hr1', hrg, mul_one]
  have h1_norm : ‖c1‖ = Real.sqrt (v - u) := by
    have hsq : ‖c1‖ ^ 2 = v - u := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : ∫ r in Ioo u v, ⟪(c1 : ℝ → ℝ) r, (c1 : ℝ → ℝ) r⟫_ℝ =
          ∫ _ in Ioo u v, (1 : ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (Ioo u v)) (1 : ℝ)] with r hr
        have hr' : (c1 : ℝ → ℝ) r = 1 := by
          change (Lp.const 2 (volume.restrict (Ioo u v)) (1 : ℝ) : ℝ → ℝ) r = 1
          rw [hr]; rfl
        rw [hr', RCLike.inner_apply, conj_trivial, mul_one]
      rw [hcongr, MeasureTheory.integral_const, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr huv), smul_eq_mul, mul_one]
    calc ‖c1‖ = Real.sqrt (‖c1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg c1)).symm
      _ = Real.sqrt (v - u) := by rw [hsq]
  have hg_norm : ‖g_sub‖ ≤ ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem_sub.coeFn_toLp]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g)
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
  rw [hinner, h1_norm] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hg_norm (Real.sqrt_nonneg _))

private lemma abs_integral_Icc_le_sqrt_mul_norm {a b : ℝ}
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) (s t : Icc a b) :
    |∫ r in s.val..t.val, g r| ≤ Real.sqrt |t.val - s.val| * ‖g‖ := by
  rcases le_total s.val t.val with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact abs_integral_Ioo_le_sqrt_mul_norm s.2.1 hst t.2.2 g
  · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    exact abs_integral_Ioo_le_sqrt_mul_norm t.2.1 hts s.2.2 g

private theorem isCompactOperator_w1p_intervalRepresentativeL {a b : ℝ} (hab : a < b) :
    IsCompactOperator (W1p.intervalRepresentativeL (p := 2) hab) := by
  have hiff := isCompactOperator_iff_isCompact_closure_image_closedBall
    (W1p.intervalRepresentativeL (p := 2) hab :
      W1p volume (subInterval a b) 2 →ₗ[ℝ] C(Icc a b, ℝ)) zero_lt_one
  change IsCompactOperator (W1p.intervalRepresentativeL (p := 2) hab :
    W1p volume (subInterval a b) 2 →ₗ[ℝ] C(Icc a b, ℝ))
  rw [hiff]
  let ι := Metric.closedBall (0 : W1p volume (subInterval a b) 2) 1
  let f : ι → C(Icc a b, ℝ) := fun i ↦ W1p.intervalRepresentativeL (p := 2) hab i.1
  have himg : ((W1p.intervalRepresentativeL (p := 2) hab :
      W1p volume (subInterval a b) 2 →ₗ[ℝ] C(Icc a b, ℝ)) :
      W1p volume (subInterval a b) 2 → C(Icc a b, ℝ)) ''
      Metric.closedBall (0 : W1p volume (subInterval a b) 2) 1 = Set.range f := by
    ext y; simp [f, ι]
  rw [himg]
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous ?_ ?_
  · refine Metric.equicontinuous_of_continuity_modulus (fun d : ℝ ↦ Real.sqrt d) ?_
      (fun i x ↦ f i x) fun s t i ↦ ?_
    · simpa using (Real.continuous_sqrt.tendsto 0)
    · change |f i s - f i t| ≤ Real.sqrt (dist s t)
      rw [abs_sub_comm]
      change |W1p.intervalRepresentativeL (p := 2) hab i.1 t -
        W1p.intervalRepresentativeL (p := 2) hab i.1 s| ≤ Real.sqrt (dist s t)
      rw [← W1p.integral_gradient_eq_intervalRepresentativeL_sub hab i.1 s t]
      have hcs := abs_integral_Icc_le_sqrt_mul_norm (W1p.gradient i.1) s t
      have hi : ‖i.1‖ ≤ 1 := mem_closedBall_zero_iff.mp i.2
      have hgrad : ‖W1p.gradient i.1‖ ≤ 1 := (W1p.norm_gradient_le i.1).trans hi
      have hdist : Real.sqrt |t.val - s.val| = Real.sqrt (dist s t) := by
        simp [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      calc |∫ r in s.val..t.val, W1p.gradient i.1 r|
          ≤ Real.sqrt |t.val - s.val| * ‖W1p.gradient i.1‖ := hcs
        _ ≤ Real.sqrt (dist s t) * 1 := by
            rw [hdist]
            exact mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _)
        _ = Real.sqrt (dist s t) := mul_one _
  · intro x
    let C := ((b - a)⁻¹ + 1) * (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal
    refine ⟨Metric.closedBall (0 : ℝ) C, isCompact_closedBall 0 C, fun i ↦ ?_⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have h1 := (W1p.intervalRepresentativeL (p := 2) hab i.1).norm_coe_le_norm x
    have h2 := W1p.norm_intervalRepresentativeL_le hab i.1
    have hi : ‖i.1‖ ≤ 1 := mem_closedBall_zero_iff.mp i.2
    calc |W1p.intervalRepresentativeL (p := 2) hab i.1 x|
        ≤ ‖W1p.intervalRepresentativeL (p := 2) hab i.1‖ := h1
      _ ≤ C * ‖i.1‖ := h2
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hi (by dsimp only [C]; positivity)
      _ = C := mul_one C

private theorem isCompactOperator_w1p_valueL {a b : ℝ} (hab : a < b) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := subInterval a b) (p := 2)) := by
  have hfac : W1p.valueL (mu := volume) (Omega := subInterval a b) (p := 2) =
      (continuousMapToLpCLM a b hab.le).comp (W1p.intervalRepresentativeL (p := 2) hab) := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply]
    exact (W1p.value_ae_eq_intervalRepresentativeL hab u).trans
      (continuousMap_memLp_Ioo a b hab.le
        (W1p.intervalRepresentativeL (p := 2) hab u)).coeFn_toLp.symm
  rw [hfac]
  exact (isCompactOperator_w1p_intervalRepresentativeL hab).clm_comp
    (continuousMapToLpCLM a b hab.le)

private lemma norm_evalIG_one_le (M : IteratedGradient ℝ 1) : ‖evalIG 1 M‖ ≤ ‖M‖ := by
  rw [evalIG_one_apply, Real.norm_eq_abs]
  simpa using M.le_opNorm (1 : ℝ)

private lemma norm_evalIG_two_le (M : IteratedGradient ℝ 2) : ‖evalIG 2 M‖ ≤ ‖M‖ := by
  rw [evalIG_succ_apply, evalIG_one_apply, Real.norm_eq_abs]
  calc ‖M 1 1‖ ≤ ‖M 1‖ * ‖(1 : ℝ)‖ := (M 1).le_opNorm 1
    _ ≤ (‖M‖ * ‖(1 : ℝ)‖) * ‖(1 : ℝ)‖ :=
      mul_le_mul_of_nonneg_right (M.le_opNorm 1) (norm_nonneg _)
    _ = ‖M‖ := by simp

private def wkp4SecondDerivW1pL (a b : ℝ) :
    Wkp volume (subInterval a b) 2 4 →L[ℝ] W1p volume (subInterval a b) 2 :=
  LinearMap.mkContinuous
    { toFun := wkp4SecondDerivW1p
      map_add' := wkp4SecondDerivW1p_add
      map_smul' := wkp4SecondDerivW1p_smul }
    2
    fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h2 : ‖wkp4SecondDerivLp u‖ ≤ ‖u‖ := by
        have hg1 : ‖wkp4SecondDerivLp u‖ ≤ ‖Wkp.iteratedGradient 1 (wkp4Order2 a b u)‖ := by
          rw [wkp4SecondDerivLp_def, Lp.norm_def, Lp.norm_def]
          have hcomp : ∀ᵐ x ∂volume.restrict (Ioo a b),
              ‖((evalIG 1).compLpL 2 (volume.restrict (Ioo a b))
                (Wkp.iteratedGradient 1 (wkp4Order2 a b u)) : ℝ → ℝ) x‖ ≤
                ‖(Wkp.iteratedGradient 1 (wkp4Order2 a b u) : ℝ → IteratedGradient ℝ 1) x‖ := by
            filter_upwards [(evalIG 1).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
              (Wkp.iteratedGradient 1 (wkp4Order2 a b u))] with x hx
            rw [hx]; exact norm_evalIG_one_le _
          exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
            (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hcomp)
        have hlo := Wkp.norm_lowerOrder_le 2 (Wkp.lowerOrder 3 u)
        have hlo3 := Wkp.norm_lowerOrder_le 3 u
        have hig := Wkp.norm_iteratedGradient_le 1 (wkp4Order2 a b u)
        rw [← wkp4Order2_def] at hlo
        exact hg1.trans (hig.trans (hlo.trans hlo3))
      have h3 : ‖wkp4ThirdDerivLp u‖ ≤ ‖u‖ := by
        have hg2 : ‖wkp4ThirdDerivLp u‖ ≤
            ‖Wkp.iteratedGradient 2 (Wkp.lowerOrder 3 u)‖ := by
          rw [wkp4ThirdDerivLp_def, Lp.norm_def, Lp.norm_def]
          have hcomp : ∀ᵐ x ∂volume.restrict (Ioo a b),
              ‖((evalIG 2).compLpL 2 (volume.restrict (Ioo a b))
                (Wkp.iteratedGradient 2 (Wkp.lowerOrder 3 u)) : ℝ → ℝ) x‖ ≤
                ‖(Wkp.iteratedGradient 2 (Wkp.lowerOrder 3 u) :
                  ℝ → IteratedGradient ℝ 2) x‖ := by
            filter_upwards [(evalIG 2).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
              (Wkp.iteratedGradient 2 (Wkp.lowerOrder 3 u))] with x hx
            rw [hx]; exact norm_evalIG_two_le _
          exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
            (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hcomp)
        have hlo3 := Wkp.norm_lowerOrder_le 3 u
        have hig2 := Wkp.norm_iteratedGradient_le 2 (Wkp.lowerOrder 3 u)
        exact hg2.trans (hig2.trans hlo3)
      calc ‖wkp4SecondDerivW1p u‖
          ≤ ‖W1p.value (wkp4SecondDerivW1p u)‖ + ‖W1p.gradient (wkp4SecondDerivW1p u)‖ :=
            W1p.norm_le_norm_value_add_norm_gradient _
        _ = ‖wkp4SecondDerivLp u‖ + ‖wkp4ThirdDerivLp u‖ := by
            rw [wkp4SecondDerivW1p_value, wkp4SecondDerivW1p_gradient]
        _ ≤ ‖u‖ + ‖u‖ := add_le_add h2 h3
        _ = 2 * ‖u‖ := (two_mul _).symm

private def extendZeroSubCLM {a b l : ℝ} (hsub : Ioo a b ⊆ Ioo 0 l) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] L2Interval l :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
          (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp g)).toLp
          ((Ioo a b).indicator (g : ℝ → ℝ))
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        have h1 := ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
          (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp (g₁ + g₂))).coeFn_toLp
        have h2 := ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
          (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp g₁)).coeFn_toLp
        have h3 := ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
          (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp g₂)).coeFn_toLp
        have hga : ∀ᵐ x ∂volume.restrict (Ioo 0 l),
            x ∈ Ioo a b → (g₁ + g₂ : Lp ℝ 2 (volume.restrict (Ioo a b))) x = g₁ x + g₂ x := by
          have hg := (ae_restrict_iff' measurableSet_Ioo).1 (Lp.coeFn_add g₁ g₂)
          have hm : ae (volume.restrict (Ioo 0 l)) ≤ ae (volume : Measure ℝ) :=
            ae_mono Measure.restrict_le_self
          filter_upwards [hg.filter_mono hm] with x hx hxI
          exact hx hxI
        let z12 := ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
          (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp (g₁ + g₂))).toLp
          ((Ioo a b).indicator ((g₁ + g₂ : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ))
        let z1 := ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
          (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp g₁)).toLp
          ((Ioo a b).indicator (g₁ : ℝ → ℝ))
        let z2 := ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
          (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp g₂)).toLp
          ((Ioo a b).indicator (g₂ : ℝ → ℝ))
        filter_upwards [h1, h2, h3, Lp.coeFn_add z1 z2, hga] with x hx12 hx1 hx2 hadd hg
        change (z12 : ℝ → ℝ) x = (z1 + z2 : L2Interval l) x
        rw [hx12, hadd, Pi.add_apply, hx1, hx2]
        by_cases hxI : x ∈ Ioo a b
        · simp only [indicator_of_mem hxI]; exact hg hxI
        · simp [hxI]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        have h1 := ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
          (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp (c • g))).coeFn_toLp
        have h2 := ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
          (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp g)).coeFn_toLp
        have hgs : ∀ᵐ x ∂volume.restrict (Ioo 0 l),
            x ∈ Ioo a b → (c • g : Lp ℝ 2 (volume.restrict (Ioo a b))) x = c * g x := by
          have hg := (ae_restrict_iff' measurableSet_Ioo).1 (Lp.coeFn_smul c g)
          have hm : ae (volume.restrict (Ioo 0 l)) ≤ ae (volume : Measure ℝ) :=
            ae_mono Measure.restrict_le_self
          filter_upwards [hg.filter_mono hm] with x hx hxI
          exact hx hxI
        let zc : L2Interval l :=
          ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
            (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp (c • g))).toLp
            ((Ioo a b).indicator ((c • g : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ))
        let z1 : L2Interval l :=
          ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
            (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp g)).toLp
            ((Ioo a b).indicator (g : ℝ → ℝ))
        filter_upwards [h1, h2, Lp.coeFn_smul c z1, hgs] with x hxc hx1 hsmul hg
        change (zc : ℝ → ℝ) x = (c • z1 : L2Interval l) x
        rw [hxc, hsmul, Pi.smul_apply, smul_eq_mul, hx1]
        by_cases hxI : x ∈ Ioo a b
        · simp only [indicator_of_mem hxI]; exact hg hxI
        · simp [hxI] }
    1
    fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      have hmem := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
        (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp g)
      rw [eLpNorm_congr_ae hmem.coeFn_toLp,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
        Measure.restrict_restrict_of_subset hsub]

private lemma extendZeroSubCLM_ae_of_mem {a b l : ℝ} (hsub : Ioo a b ⊆ Ioo 0 l)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    (extendZeroSubCLM hsub g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (g : ℝ → ℝ) := by
  have hmem := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
    (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp g)
  have hm := ae_mono (Measure.restrict_mono (μ := volume) hsub le_rfl)
  filter_upwards [hmem.coeFn_toLp.filter_mono hm, ae_restrict_mem measurableSet_Ioo] with x hx hxI
  change ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
    (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp g)).toLp
    ((Ioo a b).indicator (g : ℝ → ℝ)) x = g x
  rw [hx, indicator_of_mem hxI]

private lemma extendZeroSubCLM_ae_of_disjoint {a b c d l : ℝ}
    (hsub : Ioo a b ⊆ Ioo 0 l) (hsub' : Ioo c d ⊆ Ioo 0 l) (hdisj : Disjoint (Ioo a b) (Ioo c d))
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    (extendZeroSubCLM hsub g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)] 0 := by
  have hmem := (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
    (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp g)
  have hm := ae_mono (Measure.restrict_mono (μ := volume) hsub' le_rfl)
  filter_upwards [hmem.coeFn_toLp.filter_mono hm, ae_restrict_mem measurableSet_Ioo] with x hx hxI
  change ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
    (by rw [Measure.restrict_restrict_of_subset hsub]; exact Lp.memLp g)).toLp
    ((Ioo a b).indicator (g : ℝ → ℝ)) x = (0 : ℝ → ℝ) x
  rw [hx, indicator_of_notMem (Set.disjoint_right.mp hdisj hxI), Pi.zero_apply]

variable {k : ℕ} (P : BeamShaker k)

private def invSecondDerivCLM : BeamStateSpace P →L[ℝ] L2Interval P.l :=
  (extendZeroSubCLM (beam_sub_left_le P)).comp
      ((W1p.valueL (mu := volume) (Omega := subInterval 0 P.l₀) (p := 2)).comp
        ((wkp4SecondDerivW1pL 0 P.l₀).comp (undampedBeamInvUL P))) +
    (extendZeroSubCLM (beam_sub_right_le P)).comp
      ((W1p.valueL (mu := volume) (Omega := subInterval P.l₀ P.l) (p := 2)).comp
        ((wkp4SecondDerivW1pL P.l₀ P.l).comp (undampedBeamInvUR P)))

private lemma invSecondDerivCLM_apply (η : BeamStateSpace P) :
    invSecondDerivCLM P η = (undampedBeamInvCLM P η).1.u.secondDeriv := by
  apply Lp.ext
  refine ae_restrict_Ioo_of_split P ?_ ?_
  · have hL_ae : (Wkp.value 4 (undampedBeamInvUL P η) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)]
        Wkp.value 2 (undampedBeamInvCLM P η).1.u.toWkp := by
      rw [undampedBeamInvCLM_apply_u]
      exact undampedBeamInvU_left_ae P η
    have hdisj : Disjoint (Ioo P.l₀ P.l) (Ioo 0 P.l₀) :=
      Set.disjoint_left.mpr fun _ hR hL ↦ not_lt.mpr hL.2.le hR.1
    have hmono : volume.restrict (Ioo 0 P.l₀) ≤ volume.restrict (Ioo 0 P.l) :=
      Measure.restrict_mono (beam_sub_left_le P) (le_rfl : volume ≤ volume)
    have hord2 : wkp4Order2 0 P.l₀ (undampedBeamInvUL P η) =
        Wkp.restrictL (beam_sub_left_le P) 2 (undampedBeamInvCLM P η).1.u.toWkp := by
      apply (Wkp.restrictL_eq_of_value_ae_eq (beam_sub_left_le P) 2 _).symm
      rw [wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
      exact hL_ae.symm
    let tL : L2Interval P.l := extendZeroSubCLM (beam_sub_left_le P)
      (W1p.valueL (mu := volume) (Omega := subInterval 0 P.l₀) (p := 2)
        (wkp4SecondDerivW1pL 0 P.l₀ (undampedBeamInvUL P η)))
    let tR : L2Interval P.l := extendZeroSubCLM (beam_sub_right_le P)
      (W1p.valueL (mu := volume) (Omega := subInterval P.l₀ P.l) (p := 2)
        (wkp4SecondDerivW1pL P.l₀ P.l (undampedBeamInvUR P η)))
    filter_upwards [(Lp.coeFn_add tL tR).filter_mono (ae_mono hmono),
      extendZeroSubCLM_ae_of_mem (beam_sub_left_le P)
        (W1p.valueL (mu := volume) (Omega := subInterval 0 P.l₀) (p := 2)
          (wkp4SecondDerivW1pL 0 P.l₀ (undampedBeamInvUL P η))),
      extendZeroSubCLM_ae_of_disjoint (beam_sub_right_le P) (beam_sub_left_le P) hdisj
        (W1p.valueL (mu := volume) (Omega := subInterval P.l₀ P.l) (p := 2)
          (wkp4SecondDerivW1pL P.l₀ P.l (undampedBeamInvUR P η))),
      wkp4SecondDerivLp_ae (undampedBeamInvUL P η),
      Wkp.iteratedGradient_restrictL_ae (beam_sub_left_le P) 1 (undampedBeamInvCLM P η).1.u.toWkp,
      (undampedBeamInvCLM P η).1.u.secondDeriv_ae.filter_mono (ae_mono hmono)] with
      x hadd hL hR h2L hig hu2
    change (tL + tR : L2Interval P.l) x = _
    rw [hadd, Pi.add_apply, hL, hR, Pi.zero_apply, add_zero, W1p.valueL_apply]
    change (W1p.value (wkp4SecondDerivW1p (undampedBeamInvUL P η)) : ℝ → ℝ) x = _
    rw [wkp4SecondDerivW1p_value, h2L, hord2, hig, hu2]
  · have hR_ae : (Wkp.value 4 (undampedBeamInvUR P η) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)]
        Wkp.value 2 (undampedBeamInvCLM P η).1.u.toWkp := by
      rw [undampedBeamInvCLM_apply_u]
      exact undampedBeamInvU_right_ae P η
    have hdisj : Disjoint (Ioo 0 P.l₀) (Ioo P.l₀ P.l) :=
      Set.disjoint_left.mpr fun _ hL hR ↦ not_lt.mpr hL.2.le hR.1
    have hmono : volume.restrict (Ioo P.l₀ P.l) ≤ volume.restrict (Ioo 0 P.l) :=
      Measure.restrict_mono (beam_sub_right_le P) (le_rfl : volume ≤ volume)
    have hord2 : wkp4Order2 P.l₀ P.l (undampedBeamInvUR P η) =
        Wkp.restrictL (beam_sub_right_le P) 2 (undampedBeamInvCLM P η).1.u.toWkp := by
      apply (Wkp.restrictL_eq_of_value_ae_eq (beam_sub_right_le P) 2 _).symm
      rw [wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
      exact hR_ae.symm
    let tL : L2Interval P.l := extendZeroSubCLM (beam_sub_left_le P)
      (W1p.valueL (mu := volume) (Omega := subInterval 0 P.l₀) (p := 2)
        (wkp4SecondDerivW1pL 0 P.l₀ (undampedBeamInvUL P η)))
    let tR : L2Interval P.l := extendZeroSubCLM (beam_sub_right_le P)
      (W1p.valueL (mu := volume) (Omega := subInterval P.l₀ P.l) (p := 2)
        (wkp4SecondDerivW1pL P.l₀ P.l (undampedBeamInvUR P η)))
    filter_upwards [(Lp.coeFn_add tL tR).filter_mono (ae_mono hmono),
      extendZeroSubCLM_ae_of_disjoint (beam_sub_left_le P) (beam_sub_right_le P) hdisj
        (W1p.valueL (mu := volume) (Omega := subInterval 0 P.l₀) (p := 2)
          (wkp4SecondDerivW1pL 0 P.l₀ (undampedBeamInvUL P η))),
      extendZeroSubCLM_ae_of_mem (beam_sub_right_le P)
        (W1p.valueL (mu := volume) (Omega := subInterval P.l₀ P.l) (p := 2)
          (wkp4SecondDerivW1pL P.l₀ P.l (undampedBeamInvUR P η))),
      wkp4SecondDerivLp_ae (undampedBeamInvUR P η),
      Wkp.iteratedGradient_restrictL_ae (beam_sub_right_le P) 1 (undampedBeamInvCLM P η).1.u.toWkp,
      (undampedBeamInvCLM P η).1.u.secondDeriv_ae.filter_mono (ae_mono hmono)] with
      x hadd hL hR h2R hig hu2
    change (tL + tR : L2Interval P.l) x = _
    rw [hadd, Pi.add_apply, hL, hR, Pi.zero_apply, zero_add, W1p.valueL_apply]
    change (W1p.value (wkp4SecondDerivW1p (undampedBeamInvUR P η)) : ℝ → ℝ) x = _
    rw [wkp4SecondDerivW1p_value, h2R, hord2, hig, hu2]

private lemma isCompactOperator_invSecondDerivCLM : IsCompactOperator (invSecondDerivCLM P) := by
  let vL : W1p volume (subInterval 0 P.l₀) 2 →L[ℝ] L2Interval P.l :=
    (extendZeroSubCLM (beam_sub_left_le P)).comp
      (W1p.valueL (mu := volume) (Omega := subInterval 0 P.l₀) (p := 2))
  let vR : W1p volume (subInterval P.l₀ P.l) 2 →L[ℝ] L2Interval P.l :=
    (extendZeroSubCLM (beam_sub_right_le P)).comp
      (W1p.valueL (mu := volume) (Omega := subInterval P.l₀ P.l) (p := 2))
  let t1 : BeamStateSpace P →L[ℝ] L2Interval P.l :=
    vL.comp ((wkp4SecondDerivW1pL 0 P.l₀).comp (undampedBeamInvUL P))
  let t2 : BeamStateSpace P →L[ℝ] L2Interval P.l :=
    vR.comp ((wkp4SecondDerivW1pL P.l₀ P.l).comp (undampedBeamInvUR P))
  have hvL : IsCompactOperator (vL : W1p volume (subInterval 0 P.l₀) 2 → L2Interval P.l) :=
    (isCompactOperator_w1p_valueL P.l₀_pos).clm_comp (extendZeroSubCLM (beam_sub_left_le P))
  have hvR : IsCompactOperator (vR : W1p volume (subInterval P.l₀ P.l) 2 → L2Interval P.l) :=
    (isCompactOperator_w1p_valueL P.l₀_lt_l).clm_comp (extendZeroSubCLM (beam_sub_right_le P))
  have ht1 : IsCompactOperator (t1 : BeamStateSpace P → L2Interval P.l) := hvL.comp_clm _
  have ht2 : IsCompactOperator (t2 : BeamStateSpace P → L2Interval P.l) := hvR.comp_clm _
  change IsCompactOperator (t1 + t2 : BeamStateSpace P → L2Interval P.l)
  exact ht1.add ht2

private def invVelCLM : BeamStateSpace P →L[ℝ] L2Interval P.l :=
  (W1p.valueL (mu := volume) (Omega := beamInterval P.l) (p := 2)).comp
    ((Wkp.firstOrderL 1).comp
      ((BeamDeflection.toWkpL P.l).comp
        ((BeamAmbientSpace.projU P).comp (compatibilitySubmodule P).subtypeL)))

private lemma invVelCLM_apply (η : BeamStateSpace P) :
    invVelCLM P η = (undampedBeamInvCLM P η).1.v := by
  rw [undampedBeamInvCLM_apply_v]
  dsimp only [invVelCLM, ContinuousLinearMap.comp_apply]
  rw [W1p.valueL_apply, Wkp.firstOrderL_apply, Wkp.firstOrder_one, Wkp.value_lowerOrder_one,
    BeamDeflection.toWkpL_apply]
  simp only [Submodule.coe_subtypeL, Submodule.subtype_apply, BeamAmbientSpace.projU_apply]

private lemma isCompactOperator_invVelCLM : IsCompactOperator (invVelCLM P) := by
  let w1pVal : W1p volume (beamInterval P.l) 2 →L[ℝ] L2Interval P.l :=
    W1p.valueL (mu := volume) (Omega := beamInterval P.l) (p := 2)
  have hfac : invVelCLM P = w1pVal.comp ((Wkp.firstOrderL 1).comp
      ((BeamDeflection.toWkpL P.l).comp
        ((BeamAmbientSpace.projU P).comp (compatibilitySubmodule P).subtypeL))) := rfl
  rw [hfac]
  exact (isCompactOperator_w1p_valueL P.l_pos).comp_clm _

private lemma isCompactOperator_toRealCLM (T : BeamStateSpace P →L[ℝ] ℝ) :
    IsCompactOperator (T : BeamStateSpace P → ℝ) := by
  have hfg : (T : BeamStateSpace P →ₗ[ℝ] ℝ).HasFiniteRange :=
    (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le le_top)
  exact LinearMap.HasFiniteRange.isCompactOperator hfg

private lemma isCompactOperator_prod_of_isCompactOperator {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {T₁ : E →L[ℝ] F} {T₂ : E →L[ℝ] G}
    (h₁ : IsCompactOperator (T₁ : E → F)) (h₂ : IsCompactOperator (T₂ : E → G)) :
    IsCompactOperator (T₁.prod T₂ : E → F × G) := by
  change IsCompactOperator (T₁.prod T₂ : E →ₗ[ℝ] F × G)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (T₁.prod T₂ : E →ₗ[ℝ] F × G)
    zero_lt_one]
  have hc1 := h₁.isCompact_closure_image_closedBall 1
  have hc2 := h₂.isCompact_closure_image_closedBall 1
  have hsub : closure ((T₁.prod T₂ : E → F × G) '' Metric.closedBall 0 1) ⊆
      closure ((T₁ : E → F) '' Metric.closedBall 0 1) ×ˢ
        closure ((T₂ : E → G) '' Metric.closedBall 0 1) := by
    refine closure_minimal ?_ (isClosed_closure.prod isClosed_closure)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨subset_closure ⟨x, hx, rfl⟩, subset_closure ⟨x, hx, rfl⟩⟩
  exact (hc1.prod hc2).of_isClosed_subset isClosed_closure hsub

/-- **Lemma 2 (`Asymptotic.tex`, lines 332–341):** The inverse operator `A⁻¹ : X₀ →L[ℝ] X₀`
of the undamped beam-shaker operator is compact. -/
theorem isCompactOperator_undampedBeamInvCLM : IsCompactOperator (undampedBeamInvCLM P) := by
  let emb : BeamStateSpace P →L[ℝ]
      WithLp 2 (L2Interval P.l × WithLp 2 (L2Interval P.l × WithLp 2 (ℝ × ℝ))) :=
    (BeamAmbientSpace.weightedEquiv P).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (compatibilitySubmodule P).subtypeL
  have hcomp_emb : IsCompactOperator (emb.comp (undampedBeamInvCLM P)) := by
    let c1 : BeamStateSpace P →L[ℝ] L2Interval P.l := Real.sqrt (P.E * P.I) • invSecondDerivCLM P
    let c2 : BeamStateSpace P →L[ℝ] L2Interval P.l := Real.sqrt P.rho • invVelCLM P
    let c3 : BeamStateSpace P →L[ℝ] ℝ :=
      Real.sqrt P.kappa • ((BeamDeflection.evalAt P.l_pos (ptl0Full P)).comp (undampedBeamInvU P))
    let c4 : BeamStateSpace P →L[ℝ] ℝ :=
      Real.sqrt P.m • ((BeamAmbientSpace.projP P).comp (compatibilitySubmodule P).subtypeL)
    have hc1 : IsCompactOperator (c1 : BeamStateSpace P → L2Interval P.l) :=
      (isCompactOperator_invSecondDerivCLM P).smul (Real.sqrt (P.E * P.I))
    have hc2 : IsCompactOperator (c2 : BeamStateSpace P → L2Interval P.l) :=
      (isCompactOperator_invVelCLM P).smul (Real.sqrt P.rho)
    have hc3 : IsCompactOperator (c3 : BeamStateSpace P → ℝ) := isCompactOperator_toRealCLM P c3
    have hc4 : IsCompactOperator (c4 : BeamStateSpace P → ℝ) := isCompactOperator_toRealCLM P c4
    let e34 : ℝ × ℝ →L[ℝ] WithLp 2 (ℝ × ℝ) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap
    let e234 : L2Interval P.l × WithLp 2 (ℝ × ℝ) →L[ℝ]
        WithLp 2 (L2Interval P.l × WithLp 2 (ℝ × ℝ)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval P.l)
        (WithLp 2 (ℝ × ℝ))).symm.toContinuousLinearMap
    let e1234 : L2Interval P.l × WithLp 2 (L2Interval P.l × WithLp 2 (ℝ × ℝ)) →L[ℝ]
        WithLp 2 (L2Interval P.l × WithLp 2 (L2Interval P.l × WithLp 2 (ℝ × ℝ))) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval P.l)
        (WithLp 2 (L2Interval P.l × WithLp 2 (ℝ × ℝ)))).symm.toContinuousLinearMap
    have hc34 : IsCompactOperator (e34.comp (c3.prod c4)) :=
      (isCompactOperator_prod_of_isCompactOperator hc3 hc4).clm_comp e34
    have hc234 : IsCompactOperator (e234.comp (c2.prod (e34.comp (c3.prod c4)))) :=
      (isCompactOperator_prod_of_isCompactOperator hc2 hc34).clm_comp e234
    have hc1234 :
        IsCompactOperator (e1234.comp (c1.prod (e234.comp (c2.prod (e34.comp (c3.prod c4)))))) :=
      (isCompactOperator_prod_of_isCompactOperator hc1 hc234).clm_comp e1234
    have heq : emb.comp (undampedBeamInvCLM P) =
        e1234.comp (c1.prod (e234.comp (c2.prod (e34.comp (c3.prod c4))))) := by
      apply ContinuousLinearMap.ext
      intro η
      have hwe : emb (undampedBeamInvCLM P η) =
          WithLp.toLp 2 (Real.sqrt (P.E * P.I) • (undampedBeamInvCLM P η).1.u.secondDeriv,
            WithLp.toLp 2 (Real.sqrt P.rho • (undampedBeamInvCLM P η).1.v,
              WithLp.toLp 2 (Real.sqrt P.kappa * (undampedBeamInvCLM P η).1.p,
                Real.sqrt P.m * (undampedBeamInvCLM P η).1.q))) := by
        simp only [emb, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
          Submodule.subtype_apply, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv]
        exact BeamAmbientSpace.weightedEquiv_apply P _
      rw [ContinuousLinearMap.comp_apply, hwe]
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change Real.sqrt (P.E * P.I) • (undampedBeamInvCLM P η).1.u.secondDeriv = c1 η
        change Real.sqrt (P.E * P.I) • (undampedBeamInvCLM P η).1.u.secondDeriv =
          Real.sqrt (P.E * P.I) • invSecondDerivCLM P η
        rw [invSecondDerivCLM_apply]
      · apply WithLp.ofLp_injective 2
        apply Prod.ext
        · change Real.sqrt P.rho • (undampedBeamInvCLM P η).1.v = c2 η
          change Real.sqrt P.rho • (undampedBeamInvCLM P η).1.v =
            Real.sqrt P.rho • invVelCLM P η
          rw [invVelCLM_apply]
        · apply WithLp.ofLp_injective 2
          apply Prod.ext
          · change Real.sqrt P.kappa * (undampedBeamInvCLM P η).1.p = c3 η
            change Real.sqrt P.kappa * (undampedBeamInvCLM P η).1.p =
              Real.sqrt P.kappa * ((undampedBeamInvU P η).evalAt P.l_pos (ptl0Full P))
            rw [undampedBeamInvCLM_apply_p]
          · change Real.sqrt P.m * (undampedBeamInvCLM P η).1.q = c4 η
            have hc4_val : c4 η = Real.sqrt P.m * η.1.p := by
              change (Real.sqrt P.m • ((BeamAmbientSpace.projP P).comp
                (compatibilitySubmodule P).subtypeL)) η = Real.sqrt P.m * η.1.p
              rw [smul_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
                Submodule.subtype_apply, BeamAmbientSpace.projP_apply, smul_eq_mul]
            rw [hc4_val, undampedBeamInvCLM_apply_q]
    rw [heq]
    exact hc1234
  have hcl : Topology.IsClosedEmbedding emb :=
    (BeamAmbientSpace.weightedEquiv P).toIsometryEquiv.toHomeomorph.isClosedEmbedding.comp
      (isClosed_compatibilitySubmodule P).isClosedEmbedding_subtypeVal
  change IsCompactOperator (undampedBeamInvCLM P : BeamStateSpace P →ₗ[ℝ] BeamStateSpace P)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (undampedBeamInvCLM P : BeamStateSpace P →ₗ[ℝ] BeamStateSpace P) zero_lt_one]
  let S : Set (BeamStateSpace P) :=
    (undampedBeamInvCLM P : BeamStateSpace P → BeamStateSpace P) '' Metric.closedBall 0 1
  have hcomp_img : IsCompact (closure ((emb : BeamStateSpace P → _) '' S)) := by
    have hc : IsCompact (closure ((emb.comp (undampedBeamInvCLM P) :
        BeamStateSpace P → _) '' Metric.closedBall 0 1)) :=
      hcomp_emb.isCompact_closure_image_closedBall 1
    have himg : ((emb.comp (undampedBeamInvCLM P) :
        BeamStateSpace P → _) '' Metric.closedBall 0 1) =
        (emb : BeamStateSpace P → _) '' S :=
      (Set.image_image emb (undampedBeamInvCLM P : BeamStateSpace P → BeamStateSpace P)
        (Metric.closedBall 0 1)).symm
    rwa [himg] at hc
  have hclos : closure ((emb : BeamStateSpace P → _) '' S) =
      (emb : BeamStateSpace P → _) '' closure S :=
    hcl.isClosedMap.closure_image_eq_of_continuous hcl.continuous S
  rw [hclos] at hcomp_img
  exact hcl.isCompact_iff.mpr hcomp_img

/-- The bounded inverse `\tilde{A}⁻¹ : X₀ →L[ℝ] X₀` of the closed-loop operator is also compact. -/
theorem isCompactOperator_dampedBeamInvCLM : IsCompactOperator (dampedBeamInvCLM P) := by
  rw [dampedBeamInvCLM_eq_undamped_comp P]
  exact (isCompactOperator_undampedBeamInvCLM P).comp_clm _

end CompactInverses

/-! ### Section 3: Resolvent Compactness (Theorem 1), Maximality, and Contraction Semigroups -/

section ResolventAndSemigroups

variable {k : ℕ} (P : BeamShaker k)

private def smulCLE {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : ℝ} (hc : c ≠ 0) : X ≃L[ℝ] X :=
  { toFun := fun x ↦ c • x
    invFun := fun x ↦ c⁻¹ • x
    map_add' := fun x y ↦ smul_add c x y
    map_smul' := fun r x ↦ smul_comm c r x
    left_inv := fun x ↦ by simp [smul_smul, hc]
    right_inv := fun x ↦ by simp [smul_smul, hc]
    continuous_toFun := continuous_const_smul c
    continuous_invFun := continuous_const_smul c⁻¹ }

private theorem isInvertible_dampedBeamInvCLM_sub_smul {lambda : ℝ} (hlambda : 0 < lambda) :
    (dampedBeamInvCLM P - lambda • ContinuousLinearMap.id ℝ (BeamStateSpace P)).IsInvertible := by
  have heq : dampedBeamInvCLM P - lambda • ContinuousLinearMap.id ℝ (BeamStateSpace P) =
      (-lambda) • (ContinuousLinearMap.id ℝ (BeamStateSpace P) +
        (-lambda⁻¹) • dampedBeamInvCLM P) := by
    apply ContinuousLinearMap.ext
    intro x
    change dampedBeamInvCLM P x - lambda • x = (-lambda) • (x + (-lambda⁻¹) • dampedBeamInvCLM P x)
    rw [smul_add, smul_smul, neg_mul_neg, mul_inv_cancel₀ hlambda.ne', one_smul, neg_smul]
    abel
  rw [heq]
  have hcomp : IsCompactOperator ((-lambda⁻¹) • dampedBeamInvCLM P) :=
    (isCompactOperator_dampedBeamInvCLM P).smul (-lambda⁻¹)
  have hfred : (1 + (-lambda⁻¹) • dampedBeamInvCLM P).IsFredholm := TauCeti.isFredholm_one_add hcomp
  have hidx : (1 + (-lambda⁻¹) • dampedBeamInvCLM P).index = 0 :=
    ContinuousLinearMap.index_one_add_eq_zero hcomp
  have hinv1 : (1 + (-lambda⁻¹) • dampedBeamInvCLM P).IsInvertible := by
    refine hfred.isInvertible_of_injective_of_index_eq_zero ?_ hidx
    intro x₁ x₂ hx
    let x := x₁ - x₂
    have hx0 : (1 + (-lambda⁻¹) • dampedBeamInvCLM P) x = 0 := by
      dsimp only [x]; rw [map_sub, hx, sub_self]
    have hx_eq : dampedBeamInvCLM P x = lambda • x := by
      have h1 : x + (-lambda⁻¹) • dampedBeamInvCLM P x = 0 := hx0
      have h2 : lambda⁻¹ • dampedBeamInvCLM P x = x := by
        calc lambda⁻¹ • dampedBeamInvCLM P x
            = (x + (-lambda⁻¹) • dampedBeamInvCLM P x) + lambda⁻¹ • dampedBeamInvCLM P x := by
              rw [h1, zero_add]
          _ = x := by
              rw [neg_smul]
              exact neg_add_cancel_right x (lambda⁻¹ • dampedBeamInvCLM P x)
      calc dampedBeamInvCLM P x = (lambda * lambda⁻¹) • dampedBeamInvCLM P x := by
            rw [mul_inv_cancel₀ hlambda.ne', one_smul]
        _ = lambda • (lambda⁻¹ • dampedBeamInvCLM P x) := mul_smul _ _ _
        _ = lambda • x := by rw [h2]
    have hx_mem : x ∈ beamDomain P := by
      have hm := dampedBeamInvCLM_mem_domain P x
      rw [hx_eq] at hm
      have h1 : lambda⁻¹ • (lambda • x) ∈ beamDomain P := (beamDomain P).smul_mem lambda⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hlambda.ne', one_smul] at h1
    let ξ : (dampedBeamOp P).domain := ⟨x, (dampedBeamOp_domain P).symm ▸ hx_mem⟩
    have hAx : dampedBeamOp P ξ = lambda⁻¹ • x := by
      let ξ' : (dampedBeamOp P).domain :=
        ⟨dampedBeamInvCLM P x, (dampedBeamOp_domain P).symm ▸ dampedBeamInvCLM_mem_domain P x⟩
      have hdom : ξ = lambda⁻¹ • ξ' := by
        apply Subtype.ext
        change x = lambda⁻¹ • dampedBeamInvCLM P x
        rw [hx_eq, smul_smul, inv_mul_cancel₀ hlambda.ne', one_smul]
      rw [hdom, (dampedBeamOp P).map_smul, dampedBeamOp_dampedBeamInvCLM P x]
    have hdiss := inner_dampedBeamOp_self_nonpos P ξ
    rw [hAx, real_inner_smul_left, real_inner_self_eq_norm_sq] at hdiss
    have hpos : 0 < lambda⁻¹ := inv_pos.mpr hlambda
    have hnorm0 : ‖x‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖x‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  obtain ⟨e, he⟩ := hinv1
  refine ⟨e.trans (smulCLE (neg_ne_zero.mpr hlambda.ne')), ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change (-lambda) • (e x) = ((-lambda) • (1 + (-lambda⁻¹) • dampedBeamInvCLM P)) x
  rw [← he, smul_apply]
  rfl

/-- The closed-loop resolvent `R_λ(\tilde{A}) = (I - λ \tilde{A})⁻¹ : X₀ →L[ℝ] X₀` for `λ > 0`
(`Asymptotic.tex`, Theorem 1, ``, lines 390–468). -/
def dampedBeamResolventOneSubCLM {lambda : ℝ} (hlambda : 0 < lambda) :
    BeamStateSpace P →L[ℝ] BeamStateSpace P :=
  (dampedBeamInvCLM P).comp
    ((isInvertible_dampedBeamInvCLM_sub_smul P hlambda).choose.symm :
      BeamStateSpace P ≃L[ℝ] BeamStateSpace P).toContinuousLinearMap

/-- Every vector `(I - λ \tilde{A})⁻¹ η` lies in `beamDomain P = D(\tilde{A})`. -/
theorem dampedBeamResolventOneSubCLM_mem_domain {lambda : ℝ} (hlambda : 0 < lambda)
    (η : BeamStateSpace P) :
    dampedBeamResolventOneSubCLM P hlambda η ∈ beamDomain P :=
  dampedBeamInvCLM_mem_domain P _

/-- Right-inverse identity `(I - λ \tilde{A}) (I - λ \tilde{A})⁻¹ η = η` for all `η ∈ X₀`
and `λ > 0`. -/
theorem one_sub_smul_dampedBeamResolventOneSubCLM {lambda : ℝ} (hlambda : 0 < lambda)
    (η : BeamStateSpace P) :
    dampedBeamResolventOneSubCLM P hlambda η -
      lambda • dampedBeamOp P ⟨dampedBeamResolventOneSubCLM P hlambda η,
        (dampedBeamOp_domain P).symm ▸
          dampedBeamResolventOneSubCLM_mem_domain P hlambda η⟩ = η := by
  let e := (isInvertible_dampedBeamInvCLM_sub_smul P hlambda).choose
  have he : (e : BeamStateSpace P →L[ℝ] BeamStateSpace P) =
      dampedBeamInvCLM P - lambda • ContinuousLinearMap.id ℝ (BeamStateSpace P) :=
    (isInvertible_dampedBeamInvCLM_sub_smul P hlambda).choose_spec
  have hA : dampedBeamOp P ⟨dampedBeamResolventOneSubCLM P hlambda η,
      (dampedBeamOp_domain P).symm ▸ dampedBeamResolventOneSubCLM_mem_domain P hlambda η⟩ =
      e.symm η :=
    dampedBeamOp_dampedBeamInvCLM P (e.symm η)
  rw [hA]
  change dampedBeamInvCLM P (e.symm η) - lambda • e.symm η = η
  have hsub : (dampedBeamInvCLM P - lambda • ContinuousLinearMap.id ℝ (BeamStateSpace P))
      (e.symm η) = η := by
    rw [← he]; exact e.apply_symm_apply η
  simpa using hsub

/-- Left-inverse identity `(I - λ \tilde{A})⁻¹ (ξ - λ \tilde{A} ξ) = ξ` for all `ξ ∈ D(\tilde{A})`
and `λ > 0`. -/
theorem dampedBeamResolventOneSubCLM_one_sub_smul {lambda : ℝ} (hlambda : 0 < lambda)
    (ξ : (dampedBeamOp P).domain) :
    dampedBeamResolventOneSubCLM P hlambda ((ξ : BeamStateSpace P) - lambda • dampedBeamOp P ξ) =
      (ξ : BeamStateSpace P) := by
  let y := (ξ : BeamStateSpace P) - lambda • dampedBeamOp P ξ
  let ζ : (dampedBeamOp P).domain :=
    ⟨dampedBeamResolventOneSubCLM P hlambda y,
      (dampedBeamOp_domain P).symm ▸ dampedBeamResolventOneSubCLM_mem_domain P hlambda y⟩
  have hright := one_sub_smul_dampedBeamResolventOneSubCLM P hlambda y
  have hdiff : ((ζ - ξ : (dampedBeamOp P).domain) : BeamStateSpace P) -
      lambda • dampedBeamOp P (ζ - ξ) = 0 := by
    rw [(dampedBeamOp P).map_sub, Submodule.coe_sub, smul_sub]
    calc (ζ : BeamStateSpace P) - (ξ : BeamStateSpace P) -
          (lambda • dampedBeamOp P ζ - lambda • dampedBeamOp P ξ)
        = ((ζ : BeamStateSpace P) - lambda • dampedBeamOp P ζ) -
          ((ξ : BeamStateSpace P) - lambda • dampedBeamOp P ξ) := by abel
      _ = y - y := by rw [hright]
      _ = 0 := sub_self y
  have hdiss := inner_dampedBeamOp_self_nonpos P (ζ - ξ)
  have hinner : ⟪((ζ - ξ : (dampedBeamOp P).domain) : BeamStateSpace P) -
      lambda • dampedBeamOp P (ζ - ξ),
      ((ζ - ξ : (dampedBeamOp P).domain) : BeamStateSpace P)⟫_ℝ = 0 := by
    rw [hdiff, inner_zero_left]
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
  have hnorm0 : ‖((ζ - ξ : (dampedBeamOp P).domain) : BeamStateSpace P)‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖((ζ - ξ : (dampedBeamOp P).domain) : BeamStateSpace P)‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Factorization `(I - λ \tilde{A})⁻¹ = \tilde{A}⁻¹ ∘ (λ⁻¹ ((I - λ \tilde{A})⁻¹ - I))`. -/
theorem dampedBeamResolventOneSubCLM_eq_dampedBeamInvCLM_comp {lambda : ℝ}
    (hlambda : 0 < lambda) :
    dampedBeamResolventOneSubCLM P hlambda =
      (dampedBeamInvCLM P).comp
        (lambda⁻¹ • (dampedBeamResolventOneSubCLM P hlambda -
          ContinuousLinearMap.id ℝ (BeamStateSpace P))) := by
  apply ContinuousLinearMap.ext
  intro η
  let ξ : (dampedBeamOp P).domain :=
    ⟨dampedBeamResolventOneSubCLM P hlambda η,
      (dampedBeamOp_domain P).symm ▸ dampedBeamResolventOneSubCLM_mem_domain P hlambda η⟩
  have hr := one_sub_smul_dampedBeamResolventOneSubCLM P hlambda η
  have hA : dampedBeamOp P ξ = lambda⁻¹ • (dampedBeamResolventOneSubCLM P hlambda η - η) := by
    have h1 : lambda • (dampedBeamOp P ξ : BeamStateSpace P) =
        dampedBeamResolventOneSubCLM P hlambda η - η := by
      calc lambda • (dampedBeamOp P ξ : BeamStateSpace P)
          = (dampedBeamResolventOneSubCLM P hlambda η -
              (dampedBeamResolventOneSubCLM P hlambda η -
                lambda • (dampedBeamOp P ξ : BeamStateSpace P))) := by abel
        _ = dampedBeamResolventOneSubCLM P hlambda η - η := by rw [hr]
    calc dampedBeamOp P ξ = (lambda⁻¹ * lambda) • dampedBeamOp P ξ := by
          rw [inv_mul_cancel₀ hlambda.ne', one_smul]
      _ = lambda⁻¹ • (lambda • dampedBeamOp P ξ) := mul_smul _ _ _
      _ = lambda⁻¹ • (dampedBeamResolventOneSubCLM P hlambda η - η) := by rw [h1]
  have hinv := congrArg (dampedBeamInvCLM P) hA
  rw [dampedBeamInvCLM_dampedBeamOp] at hinv
  exact hinv

/-- **Theorem 1 (`Asymptotic.tex`, ``, lines 390–468):** For every `λ > 0`, the
closed-loop resolvent `R_λ(\tilde{A}) = (I - λ \tilde{A})⁻¹ : X₀ →L[ℝ] X₀` is a compact linear
operator. -/
theorem isCompactOperator_dampedBeamResolventOneSubCLM {lambda : ℝ} (hlambda : 0 < lambda) :
    IsCompactOperator (dampedBeamResolventOneSubCLM P hlambda) := by
  rw [dampedBeamResolventOneSubCLM_eq_dampedBeamInvCLM_comp P hlambda]
  exact (isCompactOperator_dampedBeamInvCLM P).comp_clm _

/-- **Remark 1 (`Asymptotic.tex`, lines 470–472):** For every `λ > 0`, `(I - λ \tilde{A})` maps
`D(\tilde{A})` onto `X₀`, establishing maximality of `\tilde{A}`. -/
theorem surjective_one_sub_smul_dampedBeamOp {lambda : ℝ} (hlambda : 0 < lambda) :
    Function.Surjective fun x : (dampedBeamOp P).domain ↦
      (x : BeamStateSpace P) - lambda • dampedBeamOp P x := fun η ↦
  ⟨⟨dampedBeamResolventOneSubCLM P hlambda η,
      (dampedBeamOp_domain P).symm ▸ dampedBeamResolventOneSubCLM_mem_domain P hlambda η⟩,
    one_sub_smul_dampedBeamResolventOneSubCLM P hlambda η⟩

/-- For every `μ > 0`, `μ I - \tilde{A} : D(\tilde{A}) → X₀` is surjective. -/
theorem surjective_smul_sub_dampedBeamOp {mu : ℝ} (hmu : 0 < mu) :
    Function.Surjective fun x : (dampedBeamOp P).domain ↦
      mu • (x : BeamStateSpace P) - dampedBeamOp P x := by
  intro η
  obtain ⟨x, hx⟩ := surjective_one_sub_smul_dampedBeamOp P (inv_pos.mpr hmu) (mu⁻¹ • η)
  refine ⟨x, ?_⟩
  have h1 : mu • ((x : BeamStateSpace P) - mu⁻¹ • dampedBeamOp P x) = mu • (mu⁻¹ • η) :=
    congrArg (mu • ·) hx
  rwa [smul_sub, smul_smul, mul_inv_cancel₀ hmu.ne', one_smul, smul_smul,
    mul_inv_cancel₀ hmu.ne', one_smul] at h1

/-- The closed-loop operator `\tilde{A}` is `m`-dissipative on `BeamStateSpace P`. -/
theorem isMDissipative_dampedBeamOp : TauCeti.Semigroups.IsMDissipative (dampedBeamOp P) :=
  (isDissipative_dampedBeamOp P).isMDissipative zero_lt_one
    (surjective_smul_sub_dampedBeamOp P zero_lt_one)

private theorem isInvertible_undampedBeamInvCLM_sub_one :
    (undampedBeamInvCLM P - ContinuousLinearMap.id ℝ (BeamStateSpace P)).IsInvertible := by
  have heq : undampedBeamInvCLM P - ContinuousLinearMap.id ℝ (BeamStateSpace P) =
      (-1 : ℝ) •
        (ContinuousLinearMap.id ℝ (BeamStateSpace P) + (-1 : ℝ) • undampedBeamInvCLM P) := by
    apply ContinuousLinearMap.ext
    intro x
    change undampedBeamInvCLM P x - x = (-1 : ℝ) • (x + (-1 : ℝ) • undampedBeamInvCLM P x)
    rw [smul_add, smul_smul]
    norm_num
    abel
  rw [heq]
  have hcomp : IsCompactOperator ((-1 : ℝ) • undampedBeamInvCLM P) :=
    (isCompactOperator_undampedBeamInvCLM P).smul (-1 : ℝ)
  have hfred : (1 + (-1 : ℝ) • undampedBeamInvCLM P).IsFredholm := TauCeti.isFredholm_one_add hcomp
  have hidx : (1 + (-1 : ℝ) • undampedBeamInvCLM P).index = 0 :=
    ContinuousLinearMap.index_one_add_eq_zero hcomp
  have hinv1 : (1 + (-1 : ℝ) • undampedBeamInvCLM P).IsInvertible := by
    refine hfred.isInvertible_of_injective_of_index_eq_zero ?_ hidx
    intro x₁ x₂ hx
    let x := x₁ - x₂
    have hx0 : (1 + (-1 : ℝ) • undampedBeamInvCLM P) x = 0 := by
      dsimp only [x]; rw [map_sub, hx, sub_self]
    have hx_eq : undampedBeamInvCLM P x = x := by
      have h1 : x + (-1 : ℝ) • undampedBeamInvCLM P x = 0 := hx0
      calc undampedBeamInvCLM P x =
            (x + (-1 : ℝ) • undampedBeamInvCLM P x) + undampedBeamInvCLM P x := by
              rw [h1, zero_add]
        _ = x := by
              rw [neg_one_smul]
              exact neg_add_cancel_right x (undampedBeamInvCLM P x)
    have hx_mem : x ∈ beamDomain P := hx_eq ▸ undampedBeamInvCLM_mem_domain P x
    let ξ : (undampedBeamOp P).domain := ⟨x, (undampedBeamOp_domain P).symm ▸ hx_mem⟩
    have hAx : undampedBeamOp P ξ = x := by
      have hdom : ξ = ⟨undampedBeamInvCLM P x,
          (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P x⟩ :=
        Subtype.ext hx_eq.symm
      rw [hdom, undampedBeamOp_undampedBeamInvCLM P x]
    have hskew := inner_undampedBeamOp_self P ξ
    rw [hAx, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hskew
    exact sub_eq_zero.mp hskew
  obtain ⟨e, he⟩ := hinv1
  refine ⟨e.trans (smulCLE (by norm_num : (-1 : ℝ) ≠ 0)), ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change (-1 : ℝ) • (e x) = ((-1 : ℝ) • (1 + (-1 : ℝ) • undampedBeamInvCLM P)) x
  rw [← he, smul_apply]
  rfl

/-- The undamped open-loop operator `A` is `m`-dissipative on `BeamStateSpace P`. -/
theorem isMDissipative_undampedBeamOp : TauCeti.Semigroups.IsMDissipative (undampedBeamOp P) := by
  refine (isDissipative_undampedBeamOp P).isMDissipative zero_lt_one fun η ↦ ?_
  let e := (isInvertible_undampedBeamInvCLM_sub_one P).choose
  have he : (e : BeamStateSpace P →L[ℝ] BeamStateSpace P) =
      undampedBeamInvCLM P - ContinuousLinearMap.id ℝ (BeamStateSpace P) :=
    (isInvertible_undampedBeamInvCLM_sub_one P).choose_spec
  let ξ : (undampedBeamOp P).domain :=
    ⟨undampedBeamInvCLM P (e.symm η),
      (undampedBeamOp_domain P).symm ▸ undampedBeamInvCLM_mem_domain P (e.symm η)⟩
  refine ⟨ξ, ?_⟩
  have hA : undampedBeamOp P ξ = e.symm η := undampedBeamOp_undampedBeamInvCLM P (e.symm η)
  change (1 : ℝ) • (ξ : BeamStateSpace P) - undampedBeamOp P ξ = η
  rw [one_smul, hA]
  change (undampedBeamInvCLM P - ContinuousLinearMap.id ℝ (BeamStateSpace P)) (e.symm η) = η
  rw [← he]; exact e.apply_symm_apply η

/-- **Corollary 1 (`Asymptotic.tex`, lines 326–328):** The canonical `C₀`-contraction semigroup
`{\tilde{S}(t)}_{t ≥ 0}` on `BeamStateSpace P` generated by `\tilde{A}` via the Lumer–Phillips
theorem. -/
def dampedBeamSemigroup : TauCeti.Semigroups.ContractionSemigroup (BeamStateSpace P) :=
  (isMDissipative_dampedBeamOp P).yosidaLimitSemigroup
    (by rw [dampedBeamOp_domain]; exact dense_beamDomain P)

/-- The infinitesimal generator of `dampedBeamSemigroup P` equals `dampedBeamOp P`. -/
theorem dampedBeamSemigroup_generator :
    (dampedBeamSemigroup P).toStronglyContinuousSemigroup.generator = dampedBeamOp P :=
  (isMDissipative_dampedBeamOp P).yosidaLimitSemigroup_generator
    (by rw [dampedBeamOp_domain]; exact dense_beamDomain P)

/-- Existential form of Corollary 1 (`Asymptotic.tex`, lines 326–328). -/
theorem exists_contractionSemigroup_dampedBeamOp :
    ∃ S : TauCeti.Semigroups.ContractionSemigroup (BeamStateSpace P),
      S.toStronglyContinuousSemigroup.generator = dampedBeamOp P :=
  ⟨dampedBeamSemigroup P, dampedBeamSemigroup_generator P⟩

/-- The canonical `C₀`-contraction semigroup `{S(t)}_{t ≥ 0}` on `BeamStateSpace P` generated by
the undamped open-loop operator `A`. -/
def undampedBeamSemigroup : TauCeti.Semigroups.ContractionSemigroup (BeamStateSpace P) :=
  (isMDissipative_undampedBeamOp P).yosidaLimitSemigroup
    (by rw [undampedBeamOp_domain]; exact dense_beamDomain P)

/-- The infinitesimal generator of `undampedBeamSemigroup P` equals `undampedBeamOp P`. -/
theorem undampedBeamSemigroup_generator :
    (undampedBeamSemigroup P).toStronglyContinuousSemigroup.generator = undampedBeamOp P :=
  (isMDissipative_undampedBeamOp P).yosidaLimitSemigroup_generator
    (by rw [undampedBeamOp_domain]; exact dense_beamDomain P)

end ResolventAndSemigroups

/-! ### Section 4: Precompactness of Closed-Loop Trajectories -/

section TrajectoryPrecompactness

variable {k : ℕ} (P : BeamShaker k)

/-- For `ξ ∈ D(\tilde{A})`, the closed-loop trajectory remains in `D(\tilde{A})` for all `t ≥ 0`. -/
theorem dampedBeamSemigroup_mem_domain {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P)
    (t : ℝ≥0) :
    dampedBeamSemigroup P t ξ ∈ beamDomain P := by
  let S := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
  have hdom : ξ ∈ S.domain := by
    rw [← S.generator_domain, dampedBeamSemigroup_generator, dampedBeamOp_domain]
    exact hξ
  have hmem := S.map_mem_domain t hdom
  rw [← S.generator_domain, dampedBeamSemigroup_generator, dampedBeamOp_domain] at hmem
  exact hmem

/-- On `D(\tilde{A})`, the closed-loop semigroup commutes with its generator `\tilde{A}`. -/
theorem dampedBeamSemigroup_comm_generator {ξ : BeamStateSpace P} (hξ : ξ ∈ beamDomain P)
    (t : ℝ≥0) :
    dampedBeamOp P ⟨dampedBeamSemigroup P t ξ,
        (dampedBeamOp_domain P).symm ▸ dampedBeamSemigroup_mem_domain P hξ t⟩ =
      dampedBeamSemigroup P t (dampedBeamOp P ⟨ξ, (dampedBeamOp_domain P).symm ▸ hξ⟩) := by
  let S := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
  have hdom : ξ ∈ S.domain := by
    rw [← S.generator_domain, dampedBeamSemigroup_generator, dampedBeamOp_domain]
    exact hξ
  have hmap := S.generator_map t ⟨ξ, hdom⟩
  have hgen := dampedBeamSemigroup_generator P
  have h1 : S.generator ⟨S t ξ, by rw [S.generator_domain]; exact S.map_mem_domain t hdom⟩ =
      dampedBeamOp P ⟨dampedBeamSemigroup P t ξ,
        (dampedBeamOp_domain P).symm ▸ dampedBeamSemigroup_mem_domain P hξ t⟩ := by
    have hdomt : S t ξ ∈ S.generator.domain := by
      rw [S.generator_domain]; exact S.map_mem_domain t hdom
    change S.generator ⟨S t ξ, hdomt⟩ = _
    revert hdomt
    rw [hgen]
    intro _
    rfl
  have h2 : S t (S.generator ⟨ξ, by rw [S.generator_domain]; exact hdom⟩) =
      dampedBeamSemigroup P t (dampedBeamOp P ⟨ξ, (dampedBeamOp_domain P).symm ▸ hξ⟩) := by
    have hdom0 : ξ ∈ S.generator.domain := by rw [S.generator_domain]; exact hdom
    have hgx : S.generator ⟨ξ, hdom0⟩ = dampedBeamOp P ⟨ξ, (dampedBeamOp_domain P).symm ▸ hξ⟩ := by
      revert hdom0; rw [hgen]; intro _; rfl
    rw [hgx]; rfl
  rw [← h1, ← h2, hmap]

/-- **Section 4 (`Asymptotic.tex`, line 388):** Every closed-loop trajectory
`{\tilde{S}(t) ξ₀ : t ≥ 0}` has compact closure in `BeamStateSpace P`. -/
theorem precompact_dampedBeamSemigroup_orbit (ξ₀ : BeamStateSpace P) :
    IsCompact (closure (Set.range fun t : ℝ≥0 ↦ dampedBeamSemigroup P t ξ₀)) := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨η₀, hη₀_mem, hdist⟩ :=
    Metric.mem_closure_iff.mp ((dense_beamDomain P).closure_eq ▸ Set.mem_univ ξ₀)
      (ε / 3) (by positivity)
  have htot_dom : TotallyBounded (Set.range fun t : ℝ≥0 ↦ dampedBeamSemigroup P t η₀) := by
    let R := ‖dampedBeamOp P ⟨η₀, (dampedBeamOp_domain P).symm ▸ hη₀_mem⟩‖
    have hsub : (Set.range fun t : ℝ≥0 ↦ dampedBeamSemigroup P t η₀) ⊆
        (dampedBeamInvCLM P : BeamStateSpace P → BeamStateSpace P) '' Metric.closedBall 0 R := by
      rintro _ ⟨t, rfl⟩
      refine ⟨dampedBeamSemigroup P t
          (dampedBeamOp P ⟨η₀, (dampedBeamOp_domain P).symm ▸ hη₀_mem⟩), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff]
        calc ‖dampedBeamSemigroup P t _‖
            ≤ ‖dampedBeamSemigroup P t‖ * ‖dampedBeamOp P ⟨η₀, _⟩‖ :=
              (dampedBeamSemigroup P t).le_opNorm _
          _ ≤ 1 * R :=
              mul_le_mul_of_nonneg_right ((dampedBeamSemigroup P).contracting t) (norm_nonneg _)
          _ = R := one_mul R
      · rw [← dampedBeamSemigroup_comm_generator P hη₀_mem t, dampedBeamInvCLM_dampedBeamOp]
    have hcomp_ball : IsCompact (closure
        ((dampedBeamInvCLM P : BeamStateSpace P → BeamStateSpace P) '' Metric.closedBall 0 R)) :=
      (isCompactOperator_dampedBeamInvCLM P).isCompact_closure_image_closedBall R
    exact (hcomp_ball.totallyBounded.subset subset_closure).subset hsub
  obtain ⟨F, hF_fin, hF_cov⟩ := (Metric.totallyBounded_iff.mp htot_dom) (ε / 3) (by positivity)
  refine ⟨F, hF_fin, ?_⟩
  intro z hz
  obtain ⟨w, hw_rng, hzw⟩ := Metric.mem_closure_iff.mp hz (ε / 3) (by positivity)
  rcases hw_rng with ⟨t, rfl⟩
  have ht_mem : dampedBeamSemigroup P t η₀ ∈ ⋃ y ∈ F, Metric.ball y (ε / 3) :=
    hF_cov ⟨t, rfl⟩
  rw [Set.mem_iUnion₂] at ht_mem ⊢
  obtain ⟨y, hyF, hy_ball⟩ := ht_mem
  refine ⟨y, hyF, ?_⟩
  rw [Metric.mem_ball] at hy_ball ⊢
  have hcontr : dist (dampedBeamSemigroup P t ξ₀) (dampedBeamSemigroup P t η₀) ≤ dist ξ₀ η₀ := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc ‖dampedBeamSemigroup P t (ξ₀ - η₀)‖
        ≤ ‖dampedBeamSemigroup P t‖ * ‖ξ₀ - η₀‖ := (dampedBeamSemigroup P t).le_opNorm _
      _ ≤ 1 * ‖ξ₀ - η₀‖ :=
          mul_le_mul_of_nonneg_right ((dampedBeamSemigroup P).contracting t) (norm_nonneg _)
      _ = ‖ξ₀ - η₀‖ := one_mul _
  have hzy : dist z y ≤ dist z (dampedBeamSemigroup P t ξ₀) +
      dist (dampedBeamSemigroup P t ξ₀) (dampedBeamSemigroup P t η₀) +
      dist (dampedBeamSemigroup P t η₀) y :=
    (dist_triangle z (dampedBeamSemigroup P t η₀) y).trans
      (add_le_add_left (dist_triangle z (dampedBeamSemigroup P t ξ₀) (dampedBeamSemigroup P t η₀))
        _)
  linarith

end TrajectoryPrecompactness

end

end Papers.arxiv_2105_08439

end
