module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Nicolas Courty, François
   Septier, Lucas Drumetz, "Subspace Detours Meet Gromov-Wasserstein", arXiv:2110.10932 (v1),
   https://arxiv.org/abs/2110.10932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic
public import TauCeti.Probability.Cdf

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Quantile

/-!
# Background Theorems for Subspace Detours Meet Gromov-Wasserstein

This module formalizes two external background theorems invoked in *Subspace Detours Meet
Gromov-Wasserstein* (`arXiv:2110.10932v1`):

* `billingsley_prod_tendsto`: Billingsley's weak-convergence characterization for product
  measures on separable metric products (Theorem 2.8 in Billingsley 2013; Appendix B.2).
* `innerGW1D_optimal_quantile_or_anti`: Vayer's 1D inner-product Gromov-Wasserstein theorem
  (Theorem 4.2.4 in Vayer 2020; Theorem 2 in Section 2.3), showing that on atomless (in
  particular, Lebesgue-absolutely-continuous) marginals an optimal coupling is attained either by
  the increasing rearrangement `T_asc` or by the decreasing rearrangement `T_desc`.

## Main declarations

* `Papers.arxiv_2110_10932.billingsley_prod_tendsto`
* `Papers.arxiv_2110_10932.innerProd1D`
* `Papers.arxiv_2110_10932.antiCdf`
* `Papers.arxiv_2110_10932.increasingRearrangement`
* `Papers.arxiv_2110_10932.decreasingRearrangement`
* `Papers.arxiv_2110_10932.increasingPlan`
* `Papers.arxiv_2110_10932.decreasingPlan`
* `Papers.arxiv_2110_10932.innerGW1DDistortion`
* `Papers.arxiv_2110_10932.innerGW1DInf`
* `Papers.arxiv_2110_10932.innerGW1D_optimal_quantile_or_anti`
-/

noncomputable section

public section

namespace Papers.arxiv_2110_10932

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology

/-! ### Billingsley Theorem 2.8 for product probability measures -/

/-- **Billingsley's Product Measure Convergence Theorem** (Theorem 2.8 in Billingsley 2013;
`appendix.tex`, Theorem `\label{billingsley}`): on second-countable pseudometrizable spaces `X`
and `Y` with Borel measurable structure, the independent products `(P_n.map fst).prod (P_n.map snd)`
converge weakly to `P` if and only if the marginals `P_n.map fst`, `P_n.map snd` converge weakly to
the marginals of `P` and `P = (P.map fst).prod (P.map snd)`. -/
theorem billingsley_prod_tendsto {ι X Y : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {l : Filter ι} [l.NeBot] (P : ProbabilityMeasure (X × Y))
    (Pn : ι → ProbabilityMeasure (X × Y)) :
    Tendsto (fun n ↦ (Pn n).map Prod.fst |>.prod ((Pn n).map Prod.snd)) l (𝓝 P) ↔
      Tendsto (fun n ↦ (Pn n).map Prod.fst) l (𝓝 (P.map Prod.fst)) ∧
        Tendsto (fun n ↦ (Pn n).map Prod.snd) l (𝓝 (P.map Prod.snd)) ∧
        P = (P.map Prod.fst).prod (P.map Prod.snd) := by
  constructor
  · intro hprod
    have hfst : Tendsto (fun n ↦ (Pn n).map Prod.fst) l (𝓝 (P.map Prod.fst)) := by
      have hmap := (ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp
        hprod
      refine hmap.congr fun n ↦ ?_
      exact ProbabilityMeasure.map_fst_prod (μ := (Pn n).map Prod.fst) (ν := (Pn n).map Prod.snd)
    have hsnd : Tendsto (fun n ↦ (Pn n).map Prod.snd) l (𝓝 (P.map Prod.snd)) := by
      have hmap := (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp
        hprod
      refine hmap.congr fun n ↦ ?_
      exact ProbabilityMeasure.map_snd_prod (μ := (Pn n).map Prod.fst) (ν := (Pn n).map Prod.snd)
    have hpair : Tendsto (fun n ↦ ((Pn n).map Prod.fst, (Pn n).map Prod.snd)) l
        (𝓝 (P.map Prod.fst, P.map Prod.snd)) := hfst.prodMk_nhds hsnd
    have hprod2 : Tendsto (fun n ↦ (Pn n).map Prod.fst |>.prod ((Pn n).map Prod.snd)) l
        (𝓝 ((P.map Prod.fst).prod (P.map Prod.snd))) :=
      (ProbabilityMeasure.continuous_prod (α := X) (β := Y)).continuousAt.tendsto.comp hpair
    exact ⟨hfst, hsnd, tendsto_nhds_unique hprod hprod2⟩
  · rintro ⟨hfst, hsnd, hP⟩
    rw [hP]
    exact (ProbabilityMeasure.continuous_prod (α := X) (β := Y)).continuousAt.tendsto.comp
      (hfst.prodMk_nhds hsnd)

/-! ### 1D Inner-Product Gromov-Wasserstein Problem -/

/-- The 1D inner-product similarity kernel `(x, x') ↦ x * x'`. -/
def innerProd1D (p : ℝ × ℝ) : ℝ := p.1 * p.2

lemma innerProd1D_def : innerProd1D = fun p : ℝ × ℝ ↦ p.1 * p.2 := by rfl

@[simp]
lemma innerProd1D_apply (p : ℝ × ℝ) : innerProd1D p = p.1 * p.2 := by rfl

private lemma measurable_innerProd1D : Measurable innerProd1D := by
  rw [innerProd1D_def]
  fun_prop

/-- The anti-cumulative distribution function `F_μ^↘(x) = μ((-x, +∞))`. -/
def antiCdf (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Ioi (-x))

lemma antiCdf_def (μ : Measure ℝ) (x : ℝ) : antiCdf μ x = μ.real (Ioi (-x)) := by rfl

@[simp]
lemma antiCdf_apply (μ : Measure ℝ) (x : ℝ) : antiCdf μ x = μ.real (Ioi (-x)) := by rfl

/-- Increasing 1D rearrangement `T_asc(x) = F_ν⁻¹(F_μ(x))`. -/
def increasingRearrangement (μ ν : Measure ℝ) (x : ℝ) : ℝ := ν.quantile (cdf μ x)

lemma increasingRearrangement_def (μ ν : Measure ℝ) (x : ℝ) :
    increasingRearrangement μ ν x = ν.quantile (cdf μ x) := by rfl

@[simp]
lemma increasingRearrangement_apply (μ ν : Measure ℝ) (x : ℝ) :
    increasingRearrangement μ ν x = ν.quantile (cdf μ x) := by rfl

/-- Decreasing 1D rearrangement `T_desc(x) = F_ν⁻¹(F_μ^↘(-x))`. -/
def decreasingRearrangement (μ ν : Measure ℝ) (x : ℝ) : ℝ := ν.quantile (antiCdf μ (-x))

lemma decreasingRearrangement_def (μ ν : Measure ℝ) (x : ℝ) :
    decreasingRearrangement μ ν x = ν.quantile (antiCdf μ (-x)) := by rfl

@[simp]
lemma decreasingRearrangement_apply (μ ν : Measure ℝ) (x : ℝ) :
    decreasingRearrangement μ ν x = ν.quantile (antiCdf μ (-x)) := by rfl

/-- Graph coupling `(Id × T_asc)_# μ`. -/
def increasingPlan (μ ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  μ.map fun x ↦ (x, increasingRearrangement μ ν x)

lemma increasingPlan_def (μ ν : Measure ℝ) :
    increasingPlan μ ν = μ.map fun x ↦ (x, increasingRearrangement μ ν x) := by rfl

/-- Graph coupling `(Id × T_desc)_# μ`. -/
def decreasingPlan (μ ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  μ.map fun x ↦ (x, decreasingRearrangement μ ν x)

lemma decreasingPlan_def (μ ν : Measure ℝ) :
    decreasingPlan μ ν = μ.map fun x ↦ (x, decreasingRearrangement μ ν x) := by rfl

/-- The 1D inner-product Gromov-Wasserstein distortion (squared $L^2$ norm) of a coupling `γ`. -/
def innerGW1DDistortion (γ : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  gromovWassersteinDistortion 2 innerProd1D innerProd1D γ ^ (2 : ℝ)

lemma innerGW1DDistortion_def (γ : Measure (ℝ × ℝ)) :
    innerGW1DDistortion γ =
      gromovWassersteinDistortion 2 innerProd1D innerProd1D γ ^ (2 : ℝ) := by rfl

/-- The 1D inner-product Gromov-Wasserstein infimal squared distortion between `μ` and `ν`. -/
def innerGW1DInf (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (γ : Measure (ℝ × ℝ)) (_ : IsCoupling γ μ ν), innerGW1DDistortion γ

lemma innerGW1DInf_def (μ ν : Measure ℝ) :
    innerGW1DInf μ ν =
      ⨅ (γ : Measure (ℝ × ℝ)) (_ : IsCoupling γ μ ν), innerGW1DDistortion γ := by rfl

lemma innerGW1DDistortion_eq_lintegral (γ : Measure (ℝ × ℝ)) :
    innerGW1DDistortion γ =
      ∫⁻ q : (ℝ × ℝ) × (ℝ × ℝ), edist (q.1.1 * q.2.1) (q.1.2 * q.2.2) ^ (2 : ℝ)
        ∂(γ.prod γ) := by
  have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by norm_num
  rw [innerGW1DDistortion_def, gromovWassersteinDistortion_def, h2,
    eLpNorm_rpow_eq_lintegral (by norm_num) (by norm_num)]
  · simp only [ENNReal.toReal_ofNat, innerProd1D_apply]
  · simp only [innerProd1D_apply]
    fun_prop

lemma innerGW1DInf_eq_gromovWassersteinEDist_sq (μ ν : Measure ℝ) [SigmaFinite μ] :
    innerGW1DInf μ ν = gromovWassersteinEDist 2 μ innerProd1D ν innerProd1D ^ (2 : ℝ) := by
  have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by norm_num
  rw [innerGW1DInf_def, h2, gromovWassersteinEDist_rpow (by norm_num) (by norm_num)
    measurable_innerProd1D.aestronglyMeasurable measurable_innerProd1D.aestronglyMeasurable]
  refine iInf_congr fun γ ↦ iInf_congr fun _ ↦ ?_
  rw [innerGW1DDistortion_eq_lintegral]
  simp only [ENNReal.toReal_ofNat, innerProd1D_apply]

private lemma measurable_increasingRearrangement (μ ν : Measure ℝ) :
    Measurable (increasingRearrangement μ ν) :=
  (Measure.measurable_quantile ν).comp (monotone_cdf μ).measurable

private lemma measurable_antiCdf (μ : Measure ℝ) : Measurable (antiCdf μ) := by
  have hmono : Monotone fun x : ℝ ↦ μ (Ioi (-x)) :=
    fun _ _ hxy ↦ measure_mono fun _ hz ↦ (neg_le_neg hxy).trans_lt hz
  have heq : antiCdf μ = fun x ↦ (μ (Ioi (-x))).toReal :=
    funext fun x ↦ by rw [antiCdf_apply, Measure.real]
  rw [heq]
  exact ENNReal.measurable_toReal.comp hmono.measurable

private lemma measurable_decreasingRearrangement (μ ν : Measure ℝ) :
    Measurable (decreasingRearrangement μ ν) :=
  (Measure.measurable_quantile ν).comp ((measurable_antiCdf μ).comp measurable_neg)

private lemma isProbabilityMeasure_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (- ·)) :=
  ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma cdf_map_neg_eq_antiCdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (z : ℝ) :
    cdf (μ.map (- ·)) z = antiCdf μ z := by
  have := isProbabilityMeasure_map_neg μ
  rw [cdf_eq_real, Measure.real, Measure.map_apply measurable_neg measurableSet_Iic]
  have hpre : (- ·) ⁻¹' Iic z = Ici (-z) := by ext x; simp
  rw [hpre]
  have hdiff : Ici (-z) \ {-z} = Ioi (-z) := by
    ext x
    exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, fun heq ↦ h.ne heq.symm⟩⟩
  have hs : μ (Ici (-z)) = μ (Ioi (-z)) := by
    rw [← hdiff, measure_sdiff_null (measure_singleton (-z))]
  rw [hs, antiCdf_apply, Measure.real]

lemma increasingPlan_eq_quantileCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    increasingPlan μ ν = μ.quantileCoupling ν := by
  have hm : Measurable (increasingRearrangement μ ν) := measurable_increasingRearrangement μ ν
  rw [increasingPlan_def]
  nth_rw 2 [← Measure.map_quantile_volume_Ioo μ]
  rw [Measure.map_map (by fun_prop) (Measure.measurable_quantile μ), Measure.quantileCoupling_def]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [Function.comp_apply, increasingRearrangement_apply]
  rw [Measure.cdf_quantile_of_noAtoms μ ht.1 ht.2]

lemma isCoupling_increasingPlan (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] :
    IsCoupling (increasingPlan μ ν) μ ν := by
  rw [increasingPlan_eq_quantileCoupling]
  exact Measure.isCoupling_quantileCoupling μ ν

lemma decreasingPlan_eq_map_quantileCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    decreasingPlan μ ν = ((μ.map (- ·)).quantileCoupling ν).map (Prod.map (- ·) id) := by
  have := isProbabilityMeasure_map_neg μ
  have : NullSingletonClass (μ.map (- ·)) := ⟨fun y ↦ by
    rw [Measure.map_apply measurable_neg (measurableSet_singleton y),
      show (- ·) ⁻¹' {y} = {-y} from by ext x; simp,
      measure_singleton]⟩
  have hmi : Measurable (increasingRearrangement (μ.map (- ·)) ν) :=
    measurable_increasingRearrangement (μ.map (- ·)) ν
  have hmd : Measurable (decreasingRearrangement μ ν) := measurable_decreasingRearrangement μ ν
  have hm1 : Measurable (fun x : ℝ ↦ (x, increasingRearrangement (μ.map (- ·)) ν x)) := by
    fun_prop
  have hm2 : Measurable (fun x : ℝ ↦ (x, decreasingRearrangement μ ν x)) := by fun_prop
  have hmProd : Measurable (Prod.map (- · : ℝ → ℝ) (id : ℝ → ℝ)) :=
    measurable_neg.prodMap measurable_id
  have hpush : (μ.map (- ·)).quantileCoupling ν =
      (decreasingPlan μ ν).map (Prod.map (- ·) id) := by
    rw [← increasingPlan_eq_quantileCoupling (μ.map (- ·)) ν, increasingPlan_def,
      Measure.map_map hm1 measurable_neg, decreasingPlan_def, Measure.map_map hmProd hm2]
    refine congrArg (fun f ↦ μ.map f) ?_
    ext x
    · rfl
    · dsimp [Function.comp_apply, Prod.map_apply, id_eq]
      rw [increasingRearrangement_apply, decreasingRearrangement_apply, cdf_map_neg_eq_antiCdf]
  rw [hpush, Measure.map_map hmProd hmProd]
  simp [Prod.map_map, Function.comp_def]

lemma isCoupling_decreasingPlan (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] :
    IsCoupling (decreasingPlan μ ν) μ ν := by
  rw [decreasingPlan_eq_map_quantileCoupling]
  have := isProbabilityMeasure_map_neg μ
  have hc : IsCoupling ((μ.map (- ·)).quantileCoupling ν) (μ.map (- ·)) ν :=
    Measure.isCoupling_quantileCoupling (μ.map (- ·)) ν
  have hmap := hc.map measurable_neg measurable_id
  rw [Measure.map_map measurable_neg measurable_neg, Measure.map_id] at hmap
  simpa [Function.comp_def] using hmap

/-- Under finite second moments,
`∬ (x x' - y y')^2 dγ dγ' = (∫ x^2)^2 + (∫ y^2)^2 - 2 (∫ x y)^2`. -/
lemma innerGW1D_integral_formula {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {γ : Measure (ℝ × ℝ)} (hγ : IsCoupling γ μ ν)
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    ∫ q : (ℝ × ℝ) × (ℝ × ℝ), (q.1.1 * q.2.1 - q.1.2 * q.2.2) ^ 2 ∂(γ.prod γ) =
      (∫ x, x ^ 2 ∂μ) ^ 2 + (∫ y, y ^ 2 ∂ν) ^ 2 - 2 * (∫ z, z.1 * z.2 ∂γ) ^ 2 := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hx2_γ : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) γ :=
    (hμ2.comp_measurePreserving hγ.measurePreserving_fst).integrable_sq
  have hy2_γ : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) γ :=
    (hν2.comp_measurePreserving hγ.measurePreserving_snd).integrable_sq
  have hxy_γ : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) γ :=
    (hμ2.comp_measurePreserving hγ.measurePreserving_fst).integrable_mul
      (hν2.comp_measurePreserving hγ.measurePreserving_snd)
  have hx2_prod : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.1 ^ 2 * q.2.1 ^ 2) (γ.prod γ) :=
    hx2_γ.mul_prod hx2_γ
  have hy2_prod : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.2 ^ 2 * q.2.2 ^ 2) (γ.prod γ) :=
    hy2_γ.mul_prod hy2_γ
  have hadd_prod : Integrable
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.1 ^ 2 * q.2.1 ^ 2 + q.1.2 ^ 2 * q.2.2 ^ 2) (γ.prod γ) :=
    hx2_prod.add hy2_prod
  have hxy_prod : Integrable
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ 2 * ((q.1.1 * q.1.2) * (q.2.1 * q.2.2))) (γ.prod γ) :=
    (hxy_γ.mul_prod hxy_γ).const_mul 2
  have hexp : ∀ q : (ℝ × ℝ) × (ℝ × ℝ), (q.1.1 * q.2.1 - q.1.2 * q.2.2) ^ 2 =
      (q.1.1 ^ 2 * q.2.1 ^ 2 + q.1.2 ^ 2 * q.2.2 ^ 2) -
        2 * ((q.1.1 * q.1.2) * (q.2.1 * q.2.2)) := fun q ↦ by ring
  simp_rw [hexp]
  rw [integral_sub hadd_prod hxy_prod, integral_add hx2_prod hy2_prod, integral_const_mul,
    integral_prod_mul (f := fun z : ℝ × ℝ ↦ z.1 ^ 2) (g := fun z : ℝ × ℝ ↦ z.1 ^ 2),
    integral_prod_mul (f := fun z : ℝ × ℝ ↦ z.2 ^ 2) (g := fun z : ℝ × ℝ ↦ z.2 ^ 2),
    integral_prod_mul (f := fun z : ℝ × ℝ ↦ z.1 * z.2) (g := fun z : ℝ × ℝ ↦ z.1 * z.2)]
  have hfst : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂γ = ∫ x, x ^ 2 ∂μ :=
    hγ.integral_comp_fst (measurable_id.pow_const 2).aestronglyMeasurable
  have hsnd : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂γ = ∫ y, y ^ 2 ∂ν :=
    hγ.integral_comp_snd (measurable_id.pow_const 2).aestronglyMeasurable
  rw [hfst, hsnd]
  ring

lemma innerGW1DDistortion_eq_ofReal_of_memLp {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {γ : Measure (ℝ × ℝ)} (hγ : IsCoupling γ μ ν)
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    innerGW1DDistortion γ =
      ENNReal.ofReal ((∫ x, x ^ 2 ∂μ) ^ 2 + (∫ y, y ^ 2 ∂ν) ^ 2 -
        2 * (∫ z, z.1 * z.2 ∂γ) ^ 2) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hx2_γ : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) γ :=
    (hμ2.comp_measurePreserving hγ.measurePreserving_fst).integrable_sq
  have hy2_γ : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) γ :=
    (hν2.comp_measurePreserving hγ.measurePreserving_snd).integrable_sq
  have hxy_γ : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) γ :=
    (hμ2.comp_measurePreserving hγ.measurePreserving_fst).integrable_mul
      (hν2.comp_measurePreserving hγ.measurePreserving_snd)
  have hint : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.1 * q.2.1 - q.1.2 * q.2.2) ^ 2)
      (γ.prod γ) := by
    have hexp : ∀ q : (ℝ × ℝ) × (ℝ × ℝ), (q.1.1 * q.2.1 - q.1.2 * q.2.2) ^ 2 =
        (q.1.1 ^ 2 * q.2.1 ^ 2 + q.1.2 ^ 2 * q.2.2 ^ 2) -
          2 * ((q.1.1 * q.1.2) * (q.2.1 * q.2.2)) := fun q ↦ by ring
    simp_rw [hexp]
    exact ((hx2_γ.mul_prod hx2_γ).add (hy2_γ.mul_prod hy2_γ)).sub
      ((hxy_γ.mul_prod hxy_γ).const_mul 2)
  have hof : ∫⁻ q : (ℝ × ℝ) × (ℝ × ℝ),
      edist (q.1.1 * q.2.1) (q.1.2 * q.2.2) ^ (2 : ℝ) ∂(γ.prod γ) =
      ∫⁻ q : (ℝ × ℝ) × (ℝ × ℝ),
        ENNReal.ofReal ((q.1.1 * q.2.1 - q.1.2 * q.2.2) ^ 2) ∂(γ.prod γ) := by
    refine lintegral_congr fun q ↦ ?_
    rw [edist_dist, Real.dist_eq, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [innerGW1DDistortion_eq_lintegral, hof,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
    innerGW1D_integral_formula hγ hμ2 hν2]

private lemma lintegral_edist_sq_coupling_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    {π : Measure (ℝ × ℝ)} (hπ : IsCoupling π μ ν) :
    ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π =
      ENNReal.ofReal (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂π) := by
  have := hπ.isProbabilityMeasure
  have hx2 := (hμ2.comp_measurePreserving hπ.measurePreserving_fst).integrable_sq
  have hy2 := (hν2.comp_measurePreserving hπ.measurePreserving_snd).integrable_sq
  have hxy := (hμ2.comp_measurePreserving hπ.measurePreserving_fst).integrable_mul
    (hν2.comp_measurePreserving hπ.measurePreserving_snd)
  have hint : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) π := by
    have h : ∀ z : ℝ × ℝ, (z.1 - z.2) ^ 2 = (z.1 ^ 2 - 2 * (z.1 * z.2)) + z.2 ^ 2 :=
      fun z ↦ by ring
    simp_rw [h]
    exact (hx2.sub (hxy.const_mul 2)).add hy2
  have hof : ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ (2 : ℝ) ∂π =
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π := by
    refine lintegral_congr fun z ↦ ?_
    rw [edist_dist, Real.dist_eq, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hof, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]

private lemma integral_sub_sq_coupling_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    {π : Measure (ℝ × ℝ)} (hπ : IsCoupling π μ ν) :
    ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂π =
      ∫ x, x ^ 2 ∂μ + ∫ y, y ^ 2 ∂ν - 2 * ∫ z, z.1 * z.2 ∂π := by
  have := hπ.isProbabilityMeasure
  have hx2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) π :=
    (hμ2.comp_measurePreserving hπ.measurePreserving_fst).integrable_sq
  have hy2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) π :=
    (hν2.comp_measurePreserving hπ.measurePreserving_snd).integrable_sq
  have hxy : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) π :=
    (hμ2.comp_measurePreserving hπ.measurePreserving_fst).integrable_mul
      (hν2.comp_measurePreserving hπ.measurePreserving_snd)
  have hsub : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 - 2 * (z.1 * z.2)) π :=
    hx2.sub (hxy.const_mul 2)
  have hfst : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂π = ∫ x, x ^ 2 ∂μ :=
    hπ.integral_comp_fst (measurable_id.pow_const 2).aestronglyMeasurable
  have hsnd : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂π = ∫ y, y ^ 2 ∂ν :=
    hπ.integral_comp_snd (measurable_id.pow_const 2).aestronglyMeasurable
  have hring : ∀ z : ℝ × ℝ, (z.1 - z.2) ^ 2 = (z.1 ^ 2 - 2 * (z.1 * z.2)) + z.2 ^ 2 :=
    fun z ↦ by ring
  simp_rw [hring]
  rw [integral_add hsub hy2, integral_sub hx2 (hxy.const_mul 2), integral_const_mul, hfst, hsnd]
  ring

private lemma innerGW1D_le_of_memLp {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    {γ : Measure (ℝ × ℝ)} (hγ : IsCoupling γ μ ν) :
    innerGW1DDistortion (increasingPlan μ ν) ≤ innerGW1DDistortion γ ∨
      innerGW1DDistortion (decreasingPlan μ ν) ≤ innerGW1DDistortion γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hasc_c : IsCoupling (increasingPlan μ ν) μ ν := isCoupling_increasingPlan μ ν
  have hdesc_c : IsCoupling (decreasingPlan μ ν) μ ν := isCoupling_decreasingPlan μ ν
  have hxy_le_asc : ∫ z, z.1 * z.2 ∂γ ≤ ∫ z, z.1 * z.2 ∂(increasingPlan μ ν) := by
    have hopt := Measure.isOptimalCoupling_quantileCoupling μ ν (p := 2) (by norm_num)
    rw [← increasingPlan_eq_quantileCoupling] at hopt
    have hcost := hopt.lintegral_le hγ
    rw [lintegral_edist_sq_coupling_eq hμ2 hν2 hasc_c,
      lintegral_edist_sq_coupling_eq hμ2 hν2 hγ,
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _),
      integral_sub_sq_coupling_eq hμ2 hν2 hasc_c,
      integral_sub_sq_coupling_eq hμ2 hν2 hγ] at hcost
    linarith
  have hxy_ge_desc : -∫ z, z.1 * z.2 ∂γ ≤ -∫ z, z.1 * z.2 ∂(decreasingPlan μ ν) := by
    have := isProbabilityMeasure_map_neg μ
    have hneg_mem : MemLp (fun x : ℝ ↦ -x) 2 μ := hμ2.neg
    have hμneg2 : MemLp id 2 (μ.map (- ·)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_neg.aemeasurable).mpr hneg_mem
    have hγ_neg_c : IsCoupling (γ.map (Prod.map (- ·) id)) (μ.map (- ·)) ν := by
      simpa [Function.comp_def] using hγ.map measurable_neg measurable_id
    have hdesc_neg : (decreasingPlan μ ν).map (Prod.map (- ·) id) =
        (μ.map (- ·)).quantileCoupling ν := by
      rw [decreasingPlan_eq_map_quantileCoupling,
        Measure.map_map (measurable_neg.prodMap measurable_id)
          (measurable_neg.prodMap measurable_id)]
      simp [Prod.map_map, Function.comp_def]
    have hdesc_neg_c : IsCoupling ((μ.map (- ·)).quantileCoupling ν) (μ.map (- ·)) ν :=
      Measure.isCoupling_quantileCoupling (μ.map (- ·)) ν
    have hopt := Measure.isOptimalCoupling_quantileCoupling (μ.map (- ·)) ν (p := 2) (by norm_num)
    have hcost := hopt.lintegral_le hγ_neg_c
    rw [lintegral_edist_sq_coupling_eq hμneg2 hν2 hdesc_neg_c,
      lintegral_edist_sq_coupling_eq hμneg2 hν2 hγ_neg_c,
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _),
      integral_sub_sq_coupling_eq hμneg2 hν2 hdesc_neg_c,
      integral_sub_sq_coupling_eq hμneg2 hν2 hγ_neg_c] at hcost
    have hmap_int : ∀ π : Measure (ℝ × ℝ), IsCoupling π μ ν →
        ∫ z : ℝ × ℝ, z.1 * z.2 ∂(π.map (Prod.map (- ·) id)) = -∫ z : ℝ × ℝ, z.1 * z.2 ∂π := by
      intro π _
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp [neg_mul, integral_neg]
    have hJ1 : ∫ z : ℝ × ℝ, z.1 * z.2 ∂((μ.map (- ·)).quantileCoupling ν) =
        -∫ z : ℝ × ℝ, z.1 * z.2 ∂(decreasingPlan μ ν) := by
      rw [← hdesc_neg]; exact hmap_int _ hdesc_c
    have hJ2 : ∫ z : ℝ × ℝ, z.1 * z.2 ∂(γ.map (Prod.map (- ·) id)) =
        -∫ z : ℝ × ℝ, z.1 * z.2 ∂γ := hmap_int _ hγ
    linarith
  have hsq_le : (∫ z, z.1 * z.2 ∂γ) ^ 2 ≤ (∫ z, z.1 * z.2 ∂(increasingPlan μ ν)) ^ 2 ∨
      (∫ z, z.1 * z.2 ∂γ) ^ 2 ≤ (∫ z, z.1 * z.2 ∂(decreasingPlan μ ν)) ^ 2 := by
    by_cases hsign : 0 ≤ ∫ z, z.1 * z.2 ∂γ
    · left; nlinarith
    · right
      have hle : 0 ≤ -∫ z, z.1 * z.2 ∂γ := by linarith
      nlinarith
  rcases hsq_le with hsq | hsq
  · left
    rw [innerGW1DDistortion_eq_ofReal_of_memLp hasc_c hμ2 hν2,
      innerGW1DDistortion_eq_ofReal_of_memLp hγ hμ2 hν2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · right
    rw [innerGW1DDistortion_eq_ofReal_of_memLp hdesc_c hμ2 hν2,
      innerGW1DDistortion_eq_ofReal_of_memLp hγ hμ2 hν2]
    exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma memLp_of_line_or_memLp_id {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {γ : Measure (ℝ × ℝ)} (hγ : IsCoupling γ μ ν)
    (hfin : innerGW1DDistortion γ ≠ ∞) :
    (MemLp id 2 μ ∧ MemLp id 2 ν) ∨
      (∀ᵐ z ∂γ, z.2 = z.1) ∨ (∀ᵐ z ∂γ, z.2 = -z.1) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  rw [innerGW1DDistortion_eq_lintegral] at hfin
  have hae_fin : ∀ᵐ p₂ ∂γ, ∫⁻ p₁ : ℝ × ℝ, edist (p₁.1 * p₂.1) (p₁.2 * p₂.2) ^ (2 : ℝ) ∂γ ≠ ∞ := by
    have hsym : ∫⁻ p₂ : ℝ × ℝ, ∫⁻ p₁ : ℝ × ℝ,
        edist (p₁.1 * p₂.1) (p₁.2 * p₂.2) ^ (2 : ℝ) ∂γ ∂γ ≠ ∞ := by
      rwa [← lintegral_prod_symm
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist (q.1.1 * q.2.1) (q.1.2 * q.2.2) ^ (2 : ℝ))
        (by fun_prop)]
    exact ae_lt_top (by fun_prop) hsym |>.mono fun _ h ↦ h.ne
  have hae_nz : ∀ᵐ p₂ ∂γ, p₂.1 ≠ 0 := by
    have hnull : γ (Prod.fst ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply measurable_fst (measurableSet_singleton 0),
        hγ.measurePreserving_fst.map_eq, measure_singleton]
    exact ae_iff.mpr (by simpa [Set.preimage, Set.mem_singleton_iff] using hnull)
  have hae_good : ∀ᵐ p₂ ∂γ, p₂.1 ≠ 0 ∧
      MemLp (fun p₁ : ℝ × ℝ ↦ p₂.1 * p₁.1 - p₂.2 * p₁.2) 2 γ := by
    filter_upwards [hae_fin, hae_nz] with p₂ hfin₂ hnz₂
    refine ⟨hnz₂, ?_⟩
    have hlt : ∫⁻ p₁ : ℝ × ℝ, edist (p₁.1 * p₂.1) (p₁.2 * p₂.2) ^ (2 : ℝ) ∂γ < ∞ :=
      lt_top_iff_ne_top.mpr hfin₂
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (by fun_prop)]
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    refine lintegral_congr fun p₁ ↦ ?_
    simp only [ENNReal.toReal_ofNat, eDist_eq_eNorm_sub, Real.eNorm_eq_ofReal_abs, mul_comm p₁.1,
      mul_comm p₁.2]
  have hex : ∃ p₀ : ℝ × ℝ, p₀.1 ≠ 0 ∧
      MemLp (fun p₁ : ℝ × ℝ ↦ p₀.1 * p₁.1 - p₀.2 * p₁.2) 2 γ :=
    hae_good.exists
  rcases hex with ⟨p₀, hp₀_nz, hp₀_lp⟩
  by_cases hline : ∀ᵐ p₂ ∂γ, p₂.2 = (p₀.2 / p₀.1) * p₂.1
  · set c : ℝ := p₀.2 / p₀.1
    by_cases hc1 : c = 1
    · right; left
      filter_upwards [hline] with z hz
      rw [hz, hc1, one_mul]
    · by_cases hcm1 : c = -1
      · right; right
        filter_upwards [hline] with z hz
        rw [hz, hcm1, neg_one_mul]
      · left
        have h1mc2 : 1 - c ^ 2 ≠ 0 := by
          intro h0
          have hsq : c ^ 2 = 1 := by linarith
          rcases sq_eq_one_iff.mp hsq with hce | hce
          · exact hc1 hce
          · exact hcm1 hce
        have hae_eq : (fun p₁ : ℝ × ℝ ↦ p₀.1 * p₁.1 - p₀.2 * p₁.2) =ᵐ[γ]
            fun p₁ : ℝ × ℝ ↦ (p₀.1 * (1 - c ^ 2)) * p₁.1 := by
          filter_upwards [hline] with p₁ hp₁
          have hp₀2 : p₀.2 = c * p₀.1 := by simp only [c]; field_simp [hp₀_nz]
          rw [hp₁, hp₀2]
          ring
        have hmul_ne : p₀.1 * (1 - c ^ 2) ≠ 0 := mul_ne_zero hp₀_nz h1mc2
        have hfst_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 γ := by
          have hmem : MemLp (fun p₁ : ℝ × ℝ ↦ (p₀.1 * (1 - c ^ 2)) * p₁.1) 2 γ :=
            hp₀_lp.ae_eq hae_eq
          exact (hmem.const_mul (p₀.1 * (1 - c ^ 2))⁻¹).ae_eq
            (.of_forall fun p₁ ↦ by field_simp [hmul_ne])
        have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 γ := by
          refine (hfst_lp.const_mul c).ae_eq ?_
          filter_upwards [hline] with z hz
          exact hz.symm
        have hμ' : MemLp id 2 (γ.map Prod.fst) :=
          (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hfst_lp
        have hν' : MemLp id 2 (γ.map Prod.snd) :=
          (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hsnd_lp
        rw [hγ.measurePreserving_fst.map_eq] at hμ'
        rw [hγ.measurePreserving_snd.map_eq] at hν'
        exact ⟨hμ', hν'⟩
  · left
    have hex₁ : ∃ p₁ : ℝ × ℝ, (p₁.1 ≠ 0 ∧
        MemLp (fun p₂ : ℝ × ℝ ↦ p₁.1 * p₂.1 - p₁.2 * p₂.2) 2 γ) ∧
        p₁.2 ≠ (p₀.2 / p₀.1) * p₁.1 := by
      by_contra hnone
      push Not at hnone
      exact hline (hae_good.mono fun p₁ hp₁ ↦ hnone p₁ hp₁)
    rcases hex₁ with ⟨p₁, ⟨hp₁_nz, hp₁_lp⟩, hp₁_ne⟩
    set det : ℝ := p₀.1 * p₁.2 - p₁.1 * p₀.2
    have hdet : det ≠ 0 := by
      intro h0
      apply hp₁_ne
      field_simp [hp₀_nz]
      linarith
    have hfst_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 γ := by
      have hcomb : MemLp (fun z : ℝ × ℝ ↦
          det⁻¹ * (p₁.2 * (p₀.1 * z.1 - p₀.2 * z.2) -
            p₀.2 * (p₁.1 * z.1 - p₁.2 * z.2))) 2 γ :=
        ((hp₀_lp.const_mul p₁.2).sub (hp₁_lp.const_mul p₀.2)).const_mul det⁻¹
      refine hcomb.ae_eq (.of_forall fun z ↦ ?_)
      calc
        det⁻¹ * (p₁.2 * (p₀.1 * z.1 - p₀.2 * z.2) - p₀.2 * (p₁.1 * z.1 - p₁.2 * z.2))
            = det⁻¹ * (det * z.1) := by simp only [det]; ring
        _ = z.1 := by rw [← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
    have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 γ := by
      have hcomb : MemLp (fun z : ℝ × ℝ ↦
          det⁻¹ * (p₁.1 * (p₀.1 * z.1 - p₀.2 * z.2) -
            p₀.1 * (p₁.1 * z.1 - p₁.2 * z.2))) 2 γ :=
        ((hp₀_lp.const_mul p₁.1).sub (hp₁_lp.const_mul p₀.1)).const_mul det⁻¹
      refine hcomb.ae_eq (.of_forall fun z ↦ ?_)
      calc
        det⁻¹ * (p₁.1 * (p₀.1 * z.1 - p₀.2 * z.2) - p₀.1 * (p₁.1 * z.1 - p₁.2 * z.2))
            = det⁻¹ * (det * z.2) := by simp only [det]; ring
        _ = z.2 := by rw [← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
    have hμ' : MemLp id 2 (γ.map Prod.fst) :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hfst_lp
    have hν' : MemLp id 2 (γ.map Prod.snd) :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hsnd_lp
    rw [hγ.measurePreserving_fst.map_eq] at hμ'
    rw [hγ.measurePreserving_snd.map_eq] at hν'
    exact ⟨hμ', hν'⟩

private lemma innerGW1DDistortion_map_self_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    innerGW1DDistortion (μ.map fun x ↦ (x, x)) = 0 := by
  rw [innerGW1DDistortion_eq_lintegral]
  have hm : Measurable (fun x : ℝ ↦ (x, x)) := by fun_prop
  have hprod : (μ.map fun x ↦ (x, x)).prod (μ.map fun x ↦ (x, x)) =
      (μ.prod μ).map (Prod.map (fun x ↦ (x, x)) (fun x ↦ (x, x))) :=
    Measure.map_prod_map μ μ hm hm
  rw [hprod, lintegral_map (by fun_prop) (by fun_prop)]
  simp

private lemma innerGW1DDistortion_map_neg_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    innerGW1DDistortion (μ.map fun x ↦ (x, -x)) = 0 := by
  rw [innerGW1DDistortion_eq_lintegral]
  have hm : Measurable (fun x : ℝ ↦ (x, -x)) := by fun_prop
  have hprod : (μ.map fun x ↦ (x, -x)).prod (μ.map fun x ↦ (x, -x)) =
      (μ.prod μ).map (Prod.map (fun x ↦ (x, -x)) (fun x ↦ (x, -x))) :=
    Measure.map_prod_map μ μ hm hm
  rw [hprod, lintegral_map (by fun_prop) (by fun_prop)]
  simp [neg_mul, mul_neg]

private lemma increasingPlan_self_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    increasingPlan μ μ = μ.map (fun x ↦ (x, x)) := by
  rw [increasingPlan_def]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quantile_cdf_ae μ] with x hx
  simp [increasingRearrangement_apply, hx]

private lemma decreasingPlan_neg_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    decreasingPlan μ (μ.map (- ·)) = μ.map (fun x ↦ (x, -x)) := by
  rw [decreasingPlan_def]
  refine Measure.map_congr ?_
  have := isProbabilityMeasure_map_neg μ
  have hq : ∀ᵐ y ∂(μ.map (- ·)), (μ.map (- ·)).quantile (cdf (μ.map (- ·)) y) = y :=
    Measure.quantile_cdf_ae (μ.map (- ·))
  have hq' : ∀ᵐ x ∂μ, (μ.map (- ·)).quantile (cdf (μ.map (- ·)) (-x)) = -x :=
    ae_of_ae_map measurable_neg.aemeasurable hq
  filter_upwards [hq'] with x hx
  simp only [decreasingRearrangement_apply, ← cdf_map_neg_eq_antiCdf μ (-x)]
  rw [hx]

/-- **1D Inner-Product GW Optimality** (atomless generalization of Theorem 4.2.4 in
Vayer 2020): for any probability measures `μ, ν` on `ℝ` with `μ` atomless, either
`increasingPlan μ ν` (`T_asc`) or `decreasingPlan μ ν` (`T_desc`) minimizes the 1D
inner-product Gromov-Wasserstein distortion among all couplings of `μ` and `ν`. -/
theorem innerGW1D_optimal_of_noAtoms (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] :
    (IsCoupling (increasingPlan μ ν) μ ν ∧
        innerGW1DDistortion (increasingPlan μ ν) = innerGW1DInf μ ν ∧
        gromovWassersteinDistortion 2 innerProd1D innerProd1D (increasingPlan μ ν) =
          gromovWassersteinEDist 2 μ innerProd1D ν innerProd1D) ∨
      (IsCoupling (decreasingPlan μ ν) μ ν ∧
        innerGW1DDistortion (decreasingPlan μ ν) = innerGW1DInf μ ν ∧
        gromovWassersteinDistortion 2 innerProd1D innerProd1D (decreasingPlan μ ν) =
          gromovWassersteinEDist 2 μ innerProd1D ν innerProd1D) := by
  have hasc_c : IsCoupling (increasingPlan μ ν) μ ν := isCoupling_increasingPlan μ ν
  have hdesc_c : IsCoupling (decreasingPlan μ ν) μ ν := isCoupling_decreasingPlan μ ν
  have hmin : ∀ (γ : Measure (ℝ × ℝ)), IsCoupling γ μ ν →
      min (innerGW1DDistortion (increasingPlan μ ν))
        (innerGW1DDistortion (decreasingPlan μ ν)) ≤ innerGW1DDistortion γ := by
    intro γ hγ
    by_cases hfin : innerGW1DDistortion γ = ∞
    · rw [hfin]; exact le_top
    · rcases memLp_of_line_or_memLp_id hγ hfin with ⟨hμ2, hν2⟩ | hpos | hneg
      · rcases innerGW1D_le_of_memLp hμ2 hν2 hγ with h | h
        · exact (min_le_left _ _).trans h
        · exact (min_le_right _ _).trans h
      · have hνeq : ν = μ := by
          have hs : γ.map Prod.snd = γ.map Prod.fst :=
            Measure.map_congr (hpos.mono fun z hz ↦ hz)
          rw [hγ.measurePreserving_snd.map_eq, hγ.measurePreserving_fst.map_eq] at hs
          exact hs
        subst hνeq
        rw [increasingPlan_self_eq, innerGW1DDistortion_map_self_eq_zero]
        exact (min_le_left _ _).trans bot_le
      · have hνeq : ν = μ.map (- ·) := by
          have hs : γ.map Prod.snd = γ.map (fun z : ℝ × ℝ ↦ -z.1) :=
            Measure.map_congr (hneg.mono fun z hz ↦ hz)
          rw [hγ.measurePreserving_snd.map_eq] at hs
          rw [hs, show (fun z : ℝ × ℝ ↦ -z.1) = (- ·) ∘ Prod.fst from rfl,
            ← Measure.map_map measurable_neg measurable_fst, hγ.measurePreserving_fst.map_eq]
        subst hνeq
        rw [decreasingPlan_neg_eq, innerGW1DDistortion_map_neg_eq_zero]
        exact (min_le_right _ _).trans bot_le
  have hdist_eq : ∀ π : Measure (ℝ × ℝ), IsCoupling π μ ν →
      innerGW1DDistortion π = innerGW1DInf μ ν →
      gromovWassersteinDistortion 2 innerProd1D innerProd1D π =
        gromovWassersteinEDist 2 μ innerProd1D ν innerProd1D := by
    intro π hπ hpi
    have hrpow : gromovWassersteinDistortion 2 innerProd1D innerProd1D π ^ (2 : ℝ) =
        gromovWassersteinEDist 2 μ innerProd1D ν innerProd1D ^ (2 : ℝ) := by
      rw [← innerGW1DDistortion_def, ← innerGW1DInf_eq_gromovWassersteinEDist_sq, hpi]
    have h1 := ENNReal.rpow_le_rpow hrpow.le (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num)
    have h2 := ENNReal.rpow_le_rpow hrpow.symm.le (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num),
      ENNReal.rpow_one, ENNReal.rpow_one] at h1 h2
    exact le_antisymm h1 h2
  rcases le_total (innerGW1DDistortion (increasingPlan μ ν))
      (innerGW1DDistortion (decreasingPlan μ ν)) with h | h
  · left
    have heq : innerGW1DDistortion (increasingPlan μ ν) = innerGW1DInf μ ν := by
      refine le_antisymm ?_ ?_
      · exact le_iInf₂ fun γ hγ ↦ by simpa [min_eq_left h] using hmin γ hγ
      · exact iInf₂_le (increasingPlan μ ν) hasc_c
    exact ⟨hasc_c, heq, hdist_eq _ hasc_c heq⟩
  · right
    have heq : innerGW1DDistortion (decreasingPlan μ ν) = innerGW1DInf μ ν := by
      refine le_antisymm ?_ ?_
      · exact le_iInf₂ fun γ hγ ↦ by simpa [min_eq_right h] using hmin γ hγ
      · exact iInf₂_le (decreasingPlan μ ν) hdesc_c
    exact ⟨hdesc_c, heq, hdist_eq _ hdesc_c heq⟩

/-- **1D Inner-Product GW Optimality** (Theorem 4.2.4 in Vayer 2020; `neurips_2021.tex`,
Theorem `\label{gw_ip_1d}`): if `μ, ν ∈ P(ℝ)` with `μ` absolutely continuous with respect to
Lebesgue measure, then an optimal plan for the 1D inner-product Gromov-Wasserstein problem is
achieved either by `(Id × T_asc)_# μ` or by `(Id × T_desc)_# μ`. -/
theorem innerGW1D_optimal_quantile_or_anti (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ ≪ volume) :
    (IsCoupling (increasingPlan μ ν) μ ν ∧
        innerGW1DDistortion (increasingPlan μ ν) = innerGW1DInf μ ν ∧
        gromovWassersteinDistortion 2 innerProd1D innerProd1D (increasingPlan μ ν) =
          gromovWassersteinEDist 2 μ innerProd1D ν innerProd1D) ∨
      (IsCoupling (decreasingPlan μ ν) μ ν ∧
        innerGW1DDistortion (decreasingPlan μ ν) = innerGW1DInf μ ν ∧
        gromovWassersteinDistortion 2 innerProd1D innerProd1D (decreasingPlan μ ν) =
          gromovWassersteinEDist 2 μ innerProd1D ν innerProd1D) := by
  have hnoatom : NullSingletonClass μ := ⟨fun x ↦ hμ (measure_singleton x)⟩
  exact innerGW1D_optimal_of_noAtoms μ ν

end Papers.arxiv_2110_10932

