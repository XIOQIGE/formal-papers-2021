module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Risk Estimation in the Normal Means Problem via Coupled Bootstrap
   Techniques", arXiv:2111.09447 (v3), https://arxiv.org/abs/2111.09447. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2111_09447.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Weak Differentiability and Stein's Unbiased Risk Estimator (SURE)

Diagonal weak partial differentiability, trace divergence, orthogonal-line ACL characterizations,
Gaussian integration by parts, Stein's covariance identity, and unbiasedness of Stein's unbiased
risk estimator (`sureEstimator`) in the isotropic normal means model on `EuclideanSpace ℝ (Fin n)`,
formalized under standard Lean axioms.

## Main declarations

- `HasDiagWeakPartials`, `sum_apply_single_eq_trace`, `HasWeakFDerivOn.hasDiagWeakPartials`
- `hasWeakLineDerivOn_top_iff_exists_absolutelyContinuousOnInterval`,
  `hasWeakLineDerivOn_iff_ae_orthogonalLine`, `hasDiagWeakPartials_iff_ae_slice`
- `sureEstimator`, `sureEstimator_ne_without_const`
- `normalMeansLaw_eq_dirac_zero`, `integrable_normalMeansLaw_iff_volume`,
  `integral_normalMeansLaw_eq_volume`
- `integral_mul_deriv_gaussianPDFReal`, `stein_formula_coord`, `integral_div_eq_degreesOfFreedom`,
  `integral_sureEstimator_eq_risk`, `integral_sureEstimator_comp_eq_risk`,
  `integral_sureEstimator_trace_eq_risk`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_toarxiv.tex`): Sections
  1.2, 3 & Appendix C (`\label{thm:sure}`, `\eqref{eq:sure}`, `\eqref{eq:stein_formula}`,
  `\eqref{eq:df}`, `\eqref{eq:weak_diff}`).

## Formalization Notes

- See `sureEstimator_ne_without_const` in this file for the missing `- nσ²` term in
  `\eqref{eq:cb_noiseless}` (and `NoiselessLimit.lean` for
  `ae_tendsto_cbInfEstimator_sureEstimator`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set TopologicalSpace WithLp Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Distributions Convolution Pointwise

namespace Papers.arxiv_2111_09447

/-! ### 1. Weak differentiability, trace divergence, AC representatives, and SURE -/

/-- Coordinatewise diagonal weak partial differentiability of $g : \mathbb{R}^n \to \mathbb{R}^n$:
for each coordinate $i$, $y \mapsto g_i(y)$ has weak directional derivative `dgDiag i` along the
$i$-th standard basis vector `EuclideanSpace.single i 1`. -/
def HasDiagWeakPartials {n : ℕ} (g : Euc n → Euc n) (dgDiag : Fin n → Euc n → ℝ) : Prop :=
  ∀ i : Fin n, TauCeti.HasWeakLineDerivOn (volume : Measure (Euc n)) ⊤ (fun y ↦ g y i)
    (dgDiag i) (EuclideanSpace.single i 1)
theorem hasDiagWeakPartials_def {n : ℕ} (g : Euc n → Euc n) (dgDiag : Fin n → Euc n → ℝ) :
    HasDiagWeakPartials g dgDiag = ∀ i : Fin n, TauCeti.HasWeakLineDerivOn
      (volume : Measure (Euc n)) ⊤ (fun y ↦ g y i) (dgDiag i)
        (EuclideanSpace.single i 1) := by rfl
@[grind =] theorem hasDiagWeakPartials_iff {n : ℕ} {g : Euc n → Euc n}
    {dgDiag : Fin n → Euc n → ℝ} : HasDiagWeakPartials g dgDiag ↔ ∀ i : Fin n,
      TauCeti.HasWeakLineDerivOn (volume : Measure (Euc n)) ⊤ (fun y ↦ g y i) (dgDiag i)
        (EuclideanSpace.single i 1) := by rfl

/-- The sum of diagonal entries of a continuous linear operator on `Euc n` in the standard basis
equals its linear-algebraic trace. -/
theorem sum_apply_single_eq_trace {n : ℕ} (L : Euc n →L[ℝ] Euc n) :
    (∑ i : Fin n, L (EuclideanSpace.single i 1) i) =
      LinearMap.trace ℝ (Euc n) L.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner L.toLinearMap (EuclideanSpace.basisFun (Fin n) ℝ)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply]

/-- Full weak Fréchet differentiability of $g : \mathbb{R}^n \to \mathbb{R}^n$ with weak
derivative `Dg` implies `HasDiagWeakPartials` with diagonal partials `y ↦ Dg y (e_i) i`. -/
theorem HasWeakFDerivOn.hasDiagWeakPartials {n : ℕ} {g : Euc n → Euc n}
    {Dg : Euc n → Euc n →L[ℝ] Euc n}
    (hg : TauCeti.HasWeakFDerivOn (volume : Measure (Euc n)) ⊤ g Dg) :
    HasDiagWeakPartials g (fun i y ↦ Dg y (EuclideanSpace.single i 1) i) := fun i ↦ by
  simpa only [EuclideanSpace.coe_proj] using
    (hg.hasWeakLineDerivOn (EuclideanSpace.single i 1)).clm_comp (EuclideanSpace.proj (𝕜 := ℝ) i)

private lemma iSup_symmIoo_eq_top :
    (⨆ k : ℕ, (⟨Ioo (-(k : ℝ) - 1) ((k : ℝ) + 1), isOpen_Ioo⟩ : Opens ℝ)) = ⊤ := by
  ext t; simp only [Opens.coe_iSup, mem_iUnion, Opens.coe_top, mem_univ, iff_true]
  obtain ⟨k, _⟩ := exists_nat_gt |t|
  exact ⟨k, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- One-dimensional weak differentiability on `ℝ` is equivalent to admitting an almost-everywhere
representative that is absolutely continuous on every compact interval `[a, b]` with classical
almost-everywhere derivative `f'`. -/
theorem hasWeakLineDerivOn_top_iff_exists_absolutelyContinuousOnInterval {f f' : ℝ → ℝ} :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f f' 1 ↔
      ∃ v : ℝ → ℝ, f =ᵐ[volume] v ∧ (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval v a b) ∧
        deriv v =ᵐ[volume] f' := by
  let V : ℕ → Opens ℝ := fun k ↦ ⟨Ioo (-(k : ℝ) - 1) ((k : ℝ) + 1), isOpen_Ioo⟩; constructor
  · intro hf; obtain ⟨c, hc⟩ := hf.exists_ae_eq_add_intervalIntegral_top 0
    let v : ℝ → ℝ := fun t ↦ c + ∫ s in (0 : ℝ)..t, f' s
    have hf'_loc : LocallyIntegrable f' volume :=
      locallyIntegrableOn_univ.mp (Opens.coe_top (α := ℝ) ▸ hf.locallyIntegrableOn_deriv)
    have hv_ac (a b : ℝ) (hab : a ≤ b) : AbsolutelyContinuousOnInterval v a b := by
      have h0 : (0 : ℝ) ∈ uIcc (min 0 a) (max 0 b) := by
        rw [uIcc_of_le ((min_le_left 0 a).trans (le_max_left 0 b))]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
      exact (contDiffOn_const (c := c)).absolutelyContinuousOnInterval.add
        (((hf'_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
          |>.absolutelyContinuousOnInterval_intervalIntegral' h0).mono (by
            rw [uIcc_of_le hab, uIcc_of_le ((min_le_left 0 a).trans (le_max_left 0 b))]
            exact Icc_subset_Icc (min_le_right 0 a) (le_max_right 0 b)))
    refine ⟨v, hc, hv_ac, ?_⟩
    have hdk (k : ℕ) : ∀ᵐ t : ℝ, t ∈ (V k : Set ℝ) → deriv v t = f' t := by
      have hab : -(k : ℝ) - 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact ((hf.mono (Ω' := V k) le_top).ae_hasDerivAt ((hv_ac _ _ hab).continuousOn.mono
        (Ioo_subset_Icc_self.trans (by rw [uIcc_of_le hab]))) (ae_restrict_of_ae hc) hab).mono
        fun t ht hm ↦ (ht ((uIoc_of_le hab).symm ▸ Ioo_subset_Ioc_self hm)).deriv
    filter_upwards [ae_all_iff.mpr hdk] with t ht; obtain ⟨k, _⟩ := exists_nat_gt |t|
    exact ht k ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  · rintro ⟨v, hfv, hv_ac, hderiv⟩
    have hv_weak : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ v (deriv v) 1 := by
      rw [← iSup_symmIoo_eq_top, TauCeti.hasWeakLineDerivOn_iSup_iff]
      exact fun k ↦ (hv_ac (-(k : ℝ) - 1) ((k : ℝ) + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).hasWeakLineDerivOn
    exact (hv_weak.congr_ae (ae_restrict_of_ae hfv.symm)).congr_ae_deriv
      (ae_restrict_of_ae hderiv)

private lemma hasWeakLineDerivOn_orthogonal_forward {n : ℕ} {u u' : Euc n → ℝ} {e : Euc n}
    (he : ‖e‖ = 1) (h : TauCeti.HasWeakLineDerivOn (volume : Measure (Euc n)) ⊤ u u' e) :
    LocallyIntegrable u volume ∧ LocallyIntegrable u' volume ∧
      ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤
        (fun t ↦ u ((y : Euc n) + t • e)) (fun t ↦ u' ((y : Euc n) + t • e)) 1 := by
  let L := TauCeti.orthogonalLineEquiv e he
  have hL := TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hu : LocallyIntegrable u volume :=
    locallyIntegrableOn_univ.mp (Opens.coe_top (α := Euc n) ▸ h.locallyIntegrableOn)
  have hu' : LocallyIntegrable u' volume :=
    locallyIntegrableOn_univ.mp (Opens.coe_top (α := Euc n) ▸ h.locallyIntegrableOn_deriv)
  refine ⟨hu, hu', ?_⟩
  let bump : ℕ → ContDiffBump (0 : Euc n) := fun k ↦ ContDiffBump.shrinking zero_lt_one k
  let ρ : ℕ → Euc n → ℝ := fun k ↦ (bump k).normed volume
  let uk : ℕ → Euc n → ℝ := fun k ↦ ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  let u'k : ℕ → Euc n → ℝ := fun k ↦ ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u'
  have hsm {w : Euc n → ℝ} (hw : LocallyIntegrable w volume) (k : ℕ) :
      ContDiff ℝ (⊤ : ℕ∞) (ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) :=
    (ContDiffBump.hasCompactSupport_normed (bump k)).contDiff_convolution_left _
      (ContDiffBump.contDiff_normed (bump k)) hw
  have hslice_k (k : ℕ) (y : (ℝ ∙ e)ᗮ) (Ω' : Opens ℝ) :
      TauCeti.HasWeakLineDerivOn volume Ω' (fun t ↦ uk k ((y : Euc n) + t • e))
        (fun t ↦ u'k k ((y : Euc n) + t • e)) 1 := by
    have huk_line (x : Euc n) : HasLineDerivAt ℝ (uk k) (u'k k x) x e := by
      rw [show uk k = u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ k) from
          (MeasureTheory.convolution_flip _).symm,
        show u'k k = u' ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ k) from
          (MeasureTheory.convolution_flip _).symm]
      exact h.hasLineDerivAt_convolution_right hu (ρ k) (ContDiffBump.contDiff_normed (bump k))
        (ContDiffBump.hasCompactSupport_normed (bump k)) x (fun _ _ ↦ trivial)
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (((hsm hu k).continuous.comp (by fun_prop)).locallyIntegrable.locallyIntegrableOn _)
      (((hsm hu' k).continuous.comp (by fun_prop)).locallyIntegrable.locallyIntegrableOn _)
      fun t _ ↦ ?_
    have hf := ((hsm hu k).differentiable (by simp) ((y : Euc n) + t • e)).hasFDerivAt
    have harg : HasDerivAt (fun s : ℝ ↦ (y : Euc n) + s • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add (y : Euc n)
    have hd : HasDerivAt (fun s ↦ uk k ((y : Euc n) + s • e)) (u'k k ((y : Euc n) + t • e)) t :=
      by simpa only [Function.comp_def, (hf.hasLineDerivAt e).unique (huk_line _)] using
        hf.comp_hasDerivAt t harg
    simpa using hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  let V : ℕ → Opens ℝ := fun m ↦ ⟨Ioo (-(m : ℝ) - 1) ((m : ℝ) + 1), isOpen_Ioo⟩
  have hm_ae (m : ℕ) : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, y ∈ closedBall (0 : (ℝ ∙ e)ᗮ) ((m : ℝ) + 1) →
      TauCeti.HasWeakLineDerivOn volume (V m) (fun t ↦ u ((y : Euc n) + t • e))
        (fun t ↦ u' ((y : Euc n) + t • e)) 1 := by
    let R : ℝ := (m : ℝ) + 1; let Km : Set (Euc n) := closedBall 0 (2 * R)
    have hmem {y : (ℝ ∙ e)ᗮ} (hy : y ∈ closedBall (0 : (ℝ ∙ e)ᗮ) R) {t : ℝ}
        (ht : t ∈ (V m : Set ℝ)) : (y : Euc n) + t • e ∈ Km := by
      rw [mem_closedBall_zero_iff] at hy ⊢
      have htR : |t| ≤ R := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine (norm_add_le _ _).trans ?_; change ‖y‖ + ‖t • e‖ ≤ 2 * R
      rw [norm_smul, Real.norm_eq_abs, he, mul_one]; linarith
    have hrOut := ContDiffBump.tendsto_rOut_shrinking (c := (0 : Euc n)) zero_lt_one
    let gk : ℕ → Euc n → ℝ≥0∞ :=
      fun k ↦ Km.indicator (fun x ↦ ‖uk k x - u x‖ₑ + ‖u'k k x - u' x‖ₑ)
    have hgk_meas (k : ℕ) : AEMeasurable (gk k) volume :=
      ((((hsm hu k).continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable).eNorm).add
        (((hsm hu' k).continuous.aestronglyMeasurable.sub
          hu'.aestronglyMeasurable).eNorm)).indicator measurableSet_closedBall
    have hgk_lim : Tendsto (fun k ↦ ∫⁻ x, gk k x ∂volume) atTop (𝓝 0) := by
      have hsplit (k : ℕ) : ∫⁻ x, gk k x ∂volume =
          (∫⁻ x in Km, ‖uk k x - u x‖ₑ ∂volume) + ∫⁻ x in Km, ‖u'k k x - u' x‖ₑ ∂volume := by
        dsimp only [gk]; rw [lintegral_indicator measurableSet_closedBall]
        exact lintegral_add_left' ((hsm hu k).continuous.aestronglyMeasurable.sub
          hu.aestronglyMeasurable).eNorm.restrict _
      simp_rw [hsplit]
      simpa using (TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hrOut hu
        (isCompact_closedBall 0 (2 * R))).add
        (TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hrOut hu'
          (isCompact_closedBall 0 (2 * R)))
    obtain ⟨φm, _, hφm_ae⟩ :=
      TauCeti.exists_strictMono_ae_tendsto_lintegral_line e he hgk_meas hgk_lim
    filter_upwards
      [(hL.integrable_comp_of_integrable ((integrable_indicator_iff measurableSet_closedBall).mpr
        (hu.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))))).prod_right_ae,
      (hL.integrable_comp_of_integrable ((integrable_indicator_iff measurableSet_closedBall).mpr
        (hu'.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))))).prod_right_ae,
      hφm_ae] with y hyu hyu' hlim hyBy
    have hloc (f : Euc n → ℝ) (hf : Integrable (fun t ↦ Km.indicator f (L (y, t))) volume) :
        LocallyIntegrableOn (fun t ↦ f ((y : Euc n) + t • e)) (V m : Set ℝ) volume :=
      (hf.integrableOn.congr_fun (fun t ht ↦ by
        rw [TauCeti.orthogonalLineEquiv_apply, indicator_of_mem (hmem hyBy ht)])
        (V m).isOpen.measurableSet).locallyIntegrableOn
    have hlim_sub (F : ℕ → Euc n → ℝ≥0∞) (hF : ∀ k x, x ∈ Km → F k x ≤ gk k x) :
        Tendsto (fun j ↦ ∫⁻ t in (V m : Set ℝ), F (φm j) ((y : Euc n) + t • e) ∂volume)
          atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
        fun j ↦ by
          rw [← lintegral_indicator (V m).isOpen.measurableSet]; refine lintegral_mono fun t ↦ ?_
          by_cases ht : t ∈ (V m : Set ℝ)
          · rw [indicator_of_mem ht]; exact hF _ _ (hmem hyBy ht)
          · simp [ht]
    exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop) (hloc u hyu)
      (hloc u' hyu') (fun j ↦ hslice_k (φm j) y (V m))
      (hlim_sub (fun k x ↦ ‖uk k x - u x‖ₑ)
        fun k x hx ↦ by dsimp only [gk]; rw [indicator_of_mem hx]; exact le_self_add)
      (hlim_sub (fun k x ↦ ‖u'k k x - u' x‖ₑ)
        fun k x hx ↦ by dsimp only [gk]; rw [indicator_of_mem hx]; exact le_add_self)
  filter_upwards [ae_all_iff.mpr hm_ae] with y hy
  rw [← iSup_symmIoo_eq_top, TauCeti.hasWeakLineDerivOn_iSup_iff]; intro m₀
  let m := max m₀ ⌈‖y‖⌉₊
  refine (hy m (by rw [mem_closedBall, dist_zero_right]; linarith [Nat.le_ceil ‖y‖,
    (Nat.cast_le (α := ℝ)).mpr (le_max_right m₀ ⌈‖y‖⌉₊)])).mono fun t ht ↦ ?_
  have hm_le : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left m₀ _)
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Orthogonal-line slicing characterization of weak directional differentiability on `Euc n`: for
any unit vector `e`, `u` has weak directional derivative `u'` along `e` on `Euc n` if and only if
`u` and `u'` are locally integrable on `Euc n` and almost every orthogonal line slice has 1D weak
derivative `t ↦ u' (y + t • e)`. -/
theorem hasWeakLineDerivOn_iff_ae_orthogonalLine {n : ℕ} {u u' : Euc n → ℝ} {e : Euc n}
    (he : ‖e‖ = 1) :
    TauCeti.HasWeakLineDerivOn (volume : Measure (Euc n)) ⊤ u u' e ↔
      LocallyIntegrable u volume ∧ LocallyIntegrable u' volume ∧
        ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤
          (fun t ↦ u ((y : Euc n) + t • e)) (fun t ↦ u' ((y : Euc n) + t • e)) 1 := by
  refine ⟨hasWeakLineDerivOn_orthogonal_forward he, ?_⟩
  let L := TauCeti.orthogonalLineEquiv e he
  have hL := TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hLe := L.toHomeomorph.measurableEmbedding; rintro ⟨hu, hu', hslice⟩
  rw [TauCeti.hasWeakLineDerivOn_iff (locallyIntegrableOn_univ.mpr hu)
    (locallyIntegrableOn_univ.mpr hu')]; intro φ hφ hφc _
  have hline_eq (x : Euc n) : lineDeriv ℝ φ x e = fderiv ℝ φ x e :=
    ((hφ.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt e).lineDeriv
  have hdφ_cont : Continuous (fun x ↦ lineDeriv ℝ φ x e) := by
    simp_rw [hline_eq]; exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_cpt : HasCompactSupport (fun x ↦ lineDeriv ℝ φ x e) :=
    HasCompactSupport.of_support_subset_isCompact hφc fun x hx ↦
      by_contra fun hx0 ↦ hx (TauCeti.lineDeriv_of_notMem_tsupport hx0 e)
  rw [← hL.integral_comp hLe (fun x ↦ lineDeriv ℝ φ x e • u x),
    ← hL.integral_comp hLe (fun x ↦ φ x • u' x),
    integral_prod (fun p ↦ lineDeriv ℝ φ (L p) e • u (L p)) (hL.integrable_comp_of_integrable
      (hu.integrable_smul_left_of_hasCompactSupport hdφ_cont hdφ_cpt)),
    integral_prod (fun p ↦ φ (L p) • u' (L p)) (hL.integrable_comp_of_integrable
      (hu'.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)), ← integral_neg]
  refine integral_congr_ae (hslice.mono fun y hy ↦ ?_)
  let γ : ℝ → Euc n := fun t ↦ (y : Euc n) + t • e
  have hγ_iso : Isometry γ := Isometry.of_dist_eq fun _ _ ↦ by
    simp [γ, dist_eq_norm, ← sub_smul, norm_smul, he]
  have hψ_deriv (t : ℝ) : lineDeriv ℝ (φ ∘ γ) t 1 = lineDeriv ℝ φ (γ t) e := by
    rw [TauCeti.lineDeriv_one, hline_eq]; exact (((hφ.differentiable (by simp)
      (γ t)).hasFDerivAt).comp_hasDerivAt t (by simpa [γ] using
        ((hasDerivAt_id t).smul_const e).const_add (y : Euc n))).deriv
  simpa only [L, γ, Function.comp_apply, TauCeti.orthogonalLineEquiv_apply, hψ_deriv] using
    (TauCeti.hasWeakLineDerivOn_iff hy.locallyIntegrableOn hy.locallyIntegrableOn_deriv).mp hy
      (φ ∘ γ) (hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
      (hφc.comp_isClosedEmbedding hγ_iso.isClosedEmbedding) (subset_univ _)

/-- Coordinatewise ACL characterization of `HasDiagWeakPartials`: `g : Euc n → Euc n` has diagonal
weak partial derivatives `dgDiag` if and only if each `g_i` and `dgDiag i` are locally integrable
on `Euc n` and, for almost every orthogonal vector `y` in `(ℝ ∙ e_i)ᗮ`, the 1D slice
`t ↦ g_i (y + t • e_i)` admits an a.e. representative that is absolutely continuous on every
compact interval `[a, b]` with classical a.e. derivative `t ↦ dgDiag i (y + t • e_i)`. -/
theorem hasDiagWeakPartials_iff_ae_slice {n : ℕ} {g : Euc n → Euc n}
    {dgDiag : Fin n → Euc n → ℝ} : HasDiagWeakPartials g dgDiag ↔
      ∀ i : Fin n, LocallyIntegrable (fun x ↦ g x i) volume ∧
        LocallyIntegrable (dgDiag i) volume ∧
        ∀ᵐ y : (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ ∂volume, ∃ v : ℝ → ℝ,
          (fun t ↦ g ((y : Euc n) + t • EuclideanSpace.single i 1) i) =ᵐ[volume] v ∧
          (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval v a b) ∧
          deriv v =ᵐ[volume] fun t ↦ dgDiag i ((y : Euc n) + t • EuclideanSpace.single i 1) := by
  rw [hasDiagWeakPartials_iff]; refine forall_congr' fun i ↦ ?_
  rw [hasWeakLineDerivOn_iff_ae_orthogonalLine (by simp [PiLp.norm_single])]
  simp_rw [hasWeakLineDerivOn_top_iff_exists_absolutelyContinuousOnInterval]

/-- Stein's unbiased risk estimator
$\mathrm{SURE}(g)(y) = \|y - g(y)\|_2^2 + 2\sigma^2\,\mathrm{div}\,g(y) - n\sigma^2$. -/
def sureEstimator {n : ℕ} (σ : ℝ) (g : Euc n → Euc n) (divG : Euc n → ℝ) (y : Euc n) : ℝ :=
  ‖y - g y‖ ^ 2 + 2 * σ ^ 2 * divG y - (n : ℝ) * σ ^ 2
theorem sureEstimator_def {n : ℕ} (σ : ℝ) (g : Euc n → Euc n) (divG : Euc n → ℝ) :
    sureEstimator σ g divG = fun y ↦ ‖y - g y‖ ^ 2 + 2 * σ ^ 2 * divG y - (n : ℝ) * σ ^ 2 := by
  rfl
@[grind =] theorem sureEstimator_apply {n : ℕ} (σ : ℝ) (g : Euc n → Euc n)
    (divG : Euc n → ℝ) (y : Euc n) :
    sureEstimator σ g divG y = ‖y - g y‖ ^ 2 + 2 * σ ^ 2 * divG y - (n : ℝ) * σ ^ 2 := by rfl

/-- Concrete witness (`n = 1`, `σ = 1`, `g = 0`, `divG = 0`) that `sureEstimator` differs from
`‖y - g y‖ ^ 2 + 2 * σ ^ 2 * divG y` by the nonzero constant `- (n : ℝ) * σ ^ 2`. -/
theorem sureEstimator_ne_without_const (y : Euc 1) :
    sureEstimator 1 (0 : Euc 1 → Euc 1) (0 : Euc 1 → ℝ) y ≠
      ‖y - (0 : Euc 1 → Euc 1) y‖ ^ 2 + 2 * (1 : ℝ) ^ 2 * (0 : Euc 1 → ℝ) y := by
  simp [sureEstimator_apply]

/-! ### 2. Gaussian integration by parts, Stein's formula, and unbiasedness of SURE -/

private lemma tendsto_gaussianPDFReal_atTop (μ : ℝ) (v : ℝ≥0) :
    Tendsto (gaussianPDFReal μ v) atTop (𝓝 0) := by
  rcases eq_or_ne v 0 with rfl | hv; · rw [gaussianPDFReal_zero_var]; exact tendsto_const_nhds
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianPDFReal_def, ← mul_zero (√(2 * Real.pi * (v : ℝ)))⁻¹]
  exact Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp (by
    simpa only [neg_div] using ((tendsto_neg_atTop_atBot.comp ((Filter.tendsto_pow_atTop
      two_ne_zero).comp (tendsto_id.atTop_add tendsto_const_nhds))).atBot_div_const
      (by positivity) : Tendsto (fun x : ℝ ↦ -((x - μ) ^ 2) / (2 * (v : ℝ))) atTop atBot)))

private lemma integrable_deriv_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (deriv (gaussianPDFReal μ v)) volume := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [show deriv (gaussianPDFReal μ v) = fun x ↦ (-(v : ℝ)⁻¹ * (√(2 * Real.pi * (v : ℝ)))⁻¹) *
      ((x - μ) * Real.exp (-(2 * (v : ℝ))⁻¹ * (x - μ) ^ 2)) by
    ext x; rw [(TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v x).deriv, gaussianPDFReal_def]
    dsimp only; rw [show -(x - μ) ^ 2 / (2 * (v : ℝ)) = -(2 * (v : ℝ))⁻¹ * (x - μ) ^ 2 by
      field_simp [hv_pos.ne']]; ring]
  exact ((integrable_mul_exp_neg_mul_sq (by positivity)).comp_sub_right μ).const_mul _

private lemma integrableOn_Ici_intervalIntegral_mul_deriv_gaussianPDFReal (μ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) {g' : ℝ → ℝ} (hg'_loc : LocallyIntegrable g' volume)
    (hg'_int : Integrable (fun x ↦ g' x * gaussianPDFReal μ v x) volume) : IntegrableOn
      (fun x ↦ (∫ t in μ..x, g' t) * deriv (gaussianPDFReal μ v) x) (Ici μ) volume := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hφ'_neg (x : ℝ) (hx : μ ≤ x) : deriv (gaussianPDFReal μ v) x ≤ 0 := by
    rw [(TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hv_pos.le)
      (gaussianPDFReal_nonneg μ v x)
  have htail (t : ℝ) (ht : μ ≤ t) :
      ∫ x in Ioi t, (-deriv (gaussianPDFReal μ v) x) = gaussianPDFReal μ v t := by
    linarith [integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun x ↦ -gaussianPDFReal μ v x)
      (g' := fun x ↦ -deriv (gaussianPDFReal μ v) x) (a := t) (l := 0)
      (fun x _ ↦ (TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v x).deriv ▸
        (TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v x).neg)
      (fun x hx ↦ neg_nonneg.mpr (hφ'_neg x (ht.trans hx.le)))
      (by simpa using (tendsto_gaussianPDFReal_atTop μ v).neg)]
  refine ⟨(intervalIntegral.continuous_primitive (fun _ _ ↦
    (hg'_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) μ).aestronglyMeasurable
    |>.restrict.mul (integrable_deriv_gaussianPDFReal μ hv).aestronglyMeasurable.restrict, ?_⟩
  rw [HasFiniteIntegral]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | μ < p.2 ∧ p.2 ≤ p.1}
  let K : ℝ × ℝ → ℝ≥0∞ :=
    S.indicator (fun p ↦ ENNReal.ofReal (|g' p.2| * (-deriv (gaussianPDFReal μ v) p.1)))
  have hK_meas : AEMeasurable K (volume.prod volume) :=
    (((hg'_loc.aestronglyMeasurable.norm.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul ((integrable_deriv_gaussianPDFReal μ
        hv).aestronglyMeasurable.neg.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)).aemeasurable.ennreal_ofReal).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
  have hle : (∫⁻ x in Ici μ, ‖(∫ t in μ..x, g' t) * deriv (gaussianPDFReal μ v) x‖ₑ) ≤
      ∫⁻ x : ℝ, ∫⁻ t : ℝ, K (x, t) := by
    rw [← lintegral_indicator measurableSet_Ici]; refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Ici μ
    · rw [indicator_of_mem hx]
      have hint_abs : IntegrableOn (fun t ↦ |g' t|) (Ioc μ x) volume :=
        ((hg'_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self).norm
      refine (show ‖(∫ t in μ..x, g' t) * deriv (gaussianPDFReal μ v) x‖ₑ ≤
          ENNReal.ofReal ((∫ t in Ioc μ x, |g' t|) * (-deriv (gaussianPDFReal μ v) x)) by
        rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (hφ'_neg x hx),
          intervalIntegral.integral_of_le hx]
        exact mul_le_mul_of_nonneg_right abs_integral_le_integral_abs
          (neg_nonneg.mpr (hφ'_neg x hx))).trans ?_
      rw [ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hint_abs (.of_forall fun _ ↦ abs_nonneg _),
        ← lintegral_mul_const'' _ hint_abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
        ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_mono fun t ↦ ?_; dsimp only [K]; by_cases ht : t ∈ Ioc μ x
      · rw [indicator_of_mem ht, indicator_of_mem (show (x, t) ∈ S from ht),
          ENNReal.ofReal_mul (abs_nonneg _)]
      · rw [indicator_of_notMem ht, indicator_of_notMem (show (x, t) ∉ S from ht)]
    · rw [indicator_of_notMem hx]; exact bot_le
  refine lt_of_le_of_lt hle ?_; rw [lintegral_lintegral_swap (f := fun x t ↦ K (x, t)) hK_meas]
  refine (lintegral_mono (g := fun t ↦ ‖g' t * gaussianPDFReal μ v t‖ₑ) fun t ↦ ?_).trans_lt
    hg'_int.hasFiniteIntegral
  by_cases ht : μ < t
  · have hinner : (fun x : ℝ ↦ K (x, t)) = (Ici t).indicator fun x ↦
        ENNReal.ofReal |g' t| * ENNReal.ofReal (-deriv (gaussianPDFReal μ v) x) := by
      ext x; dsimp only [K]; by_cases hx : t ≤ x
      · rw [indicator_of_mem (show x ∈ Ici t from hx),
          indicator_of_mem (show (x, t) ∈ S from ⟨ht, hx⟩), ENNReal.ofReal_mul (abs_nonneg _)]
      · rw [indicator_of_notMem (show x ∉ Ici t from hx),
          indicator_of_notMem (show (x, t) ∉ S from fun h ↦ hx h.2)]
    rw [hinner, lintegral_indicator measurableSet_Ici,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← restrict_Ioi_eq_restrict_Ici,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ -deriv (gaussianPDFReal μ v) x)
        (integrable_deriv_gaussianPDFReal μ hv).neg.integrableOn
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
          neg_nonneg.mpr (hφ'_neg x (ht.le.trans hx.le))),
      htail t ht.le, ← ENNReal.ofReal_mul (abs_nonneg _), show |g' t| * gaussianPDFReal μ v t =
        ‖g' t * gaussianPDFReal μ v t‖ by rw [norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg (gaussianPDFReal_nonneg μ v t)], ofReal_norm]
  · simp [show (fun x : ℝ ↦ K (x, t)) = fun _ ↦ 0 from
      funext fun _ ↦ indicator_of_notMem (s := S) (fun h ↦ ht h.1) _]

private lemma integrable_mul_deriv_gaussianPDFReal_of_hasWeakLineDerivOn {μ : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) {f f' : ℝ → ℝ}
    (hf : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f f' 1)
    (hf'_int : Integrable (fun x ↦ f' x * gaussianPDFReal μ v x) volume) :
    Integrable (fun x ↦ f x * deriv (gaussianPDFReal μ v) x) volume := by
  obtain ⟨c, hc⟩ := hf.exists_ae_eq_add_intervalIntegral_top μ
  have hf'_loc : LocallyIntegrable f' volume :=
    locallyIntegrableOn_univ.mp (Opens.coe_top (α := ℝ) ▸ hf.locallyIntegrableOn_deriv)
  have hIci := integrableOn_Ici_intervalIntegral_mul_deriv_gaussianPDFReal μ hv hf'_loc hf'_int
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hemb := (Homeomorph.neg ℝ).measurableEmbedding
  have hIci_neg := integrableOn_Ici_intervalIntegral_mul_deriv_gaussianPDFReal (-μ) hv
    (locallyIntegrable_iff.mpr fun K hK ↦ by
      rw [IntegrableOn, ← show (Homeomorph.neg ℝ : ℝ → ℝ) ⁻¹' (-K) = K by ext y; simp]
      exact ((hmp.restrict_preimage_emb hemb (-K)).integrable_comp_emb hemb).mpr
        (hf'_loc.integrableOn_isCompact hK.neg))
    (hf'_int.comp_neg.congr
      (.of_forall fun y ↦ by dsimp only; rw [TauCeti.Probability.gaussianPDFReal_neg]; rfl))
  have hIic_pre : IntegrableOn (fun x ↦ (∫ t in (-μ)..(-x), f' (-t)) *
      deriv (gaussianPDFReal (-μ) v) (-x)) (Iic μ) volume := by
    rw [IntegrableOn, ← show (Homeomorph.neg ℝ : ℝ → ℝ) ⁻¹' Ici (-μ) = Iic μ by ext x; simp]
    exact ((hmp.restrict_preimage_emb hemb (Ici (-μ))).integrable_comp_emb hemb).mpr hIci_neg
  have hIic : IntegrableOn
      (fun x ↦ (∫ t in μ..x, f' t) * deriv (gaussianPDFReal μ v) x) (Iic μ) volume := by
    refine hIic_pre.congr_fun (fun x _ ↦ ?_) measurableSet_Iic
    rw [show ∫ t in μ..x, f' t = -∫ s in (-μ)..(-x), f' (-s) by
        rw [intervalIntegral.integral_comp_neg (a := -μ) (b := -x) f', neg_neg, neg_neg,
          intervalIntegral.integral_symm],
      show deriv (gaussianPDFReal μ v) x = -deriv (gaussianPDFReal (-μ) v) (-x) by
        rw [(TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v x).deriv,
          (TauCeti.Probability.hasDerivAt_gaussianPDFReal (-μ) v (-x)).deriv,
          ← TauCeti.Probability.gaussianPDFReal_neg μ v (-x), neg_neg]; ring]; ring
  exact (((integrable_deriv_gaussianPDFReal μ hv).const_mul c).add (integrableOn_univ.mp
    ((Ici_union_Iic (a := μ)) ▸ hIci.union hIic))).congr (hc.symm.mono fun x hx ↦ by
    change c * deriv (gaussianPDFReal μ v) x + (∫ t in μ..x, f' t) *
      deriv (gaussianPDFReal μ v) x = _; rw [← add_mul]; dsimp only at hx; rw [hx])

/-- Univariate Gaussian integration by parts under weak differentiability: if `f : ℝ → ℝ` has weak
derivative `f'` on `ℝ` and both `f * gaussianPDFReal μ v` and `f' * gaussianPDFReal μ v` are
Lebesgue integrable, then
`∫ x, f x * deriv (gaussianPDFReal μ v) x = -∫ x, f' x * gaussianPDFReal μ v x`. -/
theorem integral_mul_deriv_gaussianPDFReal {μ : ℝ} {v : ℝ≥0} {f f' : ℝ → ℝ}
    (hf : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ f f' 1)
    (hf_int : Integrable (fun x ↦ f x * gaussianPDFReal μ v x) volume)
    (hf'_int : Integrable (fun x ↦ f' x * gaussianPDFReal μ v x) volume) :
    ∫ x, f x * deriv (gaussianPDFReal μ v) x = -∫ x, f' x * gaussianPDFReal μ v x := by
  rcases eq_or_ne v 0 with rfl | hv; · simp [gaussianPDFReal_zero_var]
  let φ := gaussianPDFReal μ v
  have hf_loc : LocallyIntegrable f volume :=
    locallyIntegrableOn_univ.mp (Opens.coe_top (α := ℝ) ▸ hf.locallyIntegrableOn)
  have hf'_loc : LocallyIntegrable f' volume :=
    locallyIntegrableOn_univ.mp (Opens.coe_top (α := ℝ) ▸ hf.locallyIntegrableOn_deriv)
  have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ := by
    dsimp only [φ]; rw [gaussianPDFReal_def]; exact contDiff_const.mul
      (Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).pow 2).neg.div_const _))
  have hfφ'_int := integrable_mul_deriv_gaussianPDFReal_of_hasWeakLineDerivOn hv hf hf'_int
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl).norm
    |>.bounded_above_of_compact_support χ.hasCompactSupport.deriv.norm
  let ψ : ℕ → ℝ → ℝ := fun k x ↦ χ (x / ((k : ℝ) + 1)); let ξ : ℕ → ℝ → ℝ := fun k x ↦ ψ k x * φ x
  have hψ_sm (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) := χ.contDiff.comp (contDiff_id.div_const _)
  have hξ_sm (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ξ k) := (hψ_sm k).mul hφ_sm
  have hξ_cpt (k : ℕ) : HasCompactSupport (ξ k) := (χ.hasCompactSupport.comp_homeomorph
    (Homeomorph.mulRight₀ ((k : ℝ) + 1)⁻¹ (inv_ne_zero (by positivity)))).mul_right
  have hψ_bd (k : ℕ) (x : ℝ) : |ψ k x| ≤ 1 := by rw [abs_of_nonneg (χ.nonneg' _)]; exact χ.le_one
  have hψ_deriv (k : ℕ) (x : ℝ) :
      deriv (ψ k) x = deriv χ (x / ((k : ℝ) + 1)) / ((k : ℝ) + 1) := by
    have hχd : HasDerivAt (χ : ℝ → ℝ) (deriv χ (x / ((k : ℝ) + 1))) (x / ((k : ℝ) + 1)) :=
      ((χ.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasDerivAt
    simpa [ψ, Function.comp_def, div_eq_mul_inv] using
      (hχd.comp x ((hasDerivAt_id x).div_const ((k : ℝ) + 1))).deriv
  have hψ'_bd (k : ℕ) (x : ℝ) : |deriv (ψ k) x| ≤ C := by
    rw [hψ_deriv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    exact (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans
      (by simpa using hC (x / ((k : ℝ) + 1)))
  have hψ_lim (x : ℝ) : Tendsto (fun k ↦ ψ k x) atTop (𝓝 1) :=
    (χ.continuous.tendsto' 0 1
      (χ.one_of_mem_closedBall (mem_closedBall_self zero_le_one))).comp
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hψ'_lim (x : ℝ) : Tendsto (fun k ↦ deriv (ψ k) x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1)) atTop (𝓝 0))
    rw [hψ_deriv, norm_div, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    exact div_le_div_of_nonneg_right (by simpa using hC (x / ((k : ℝ) + 1))) (by positivity)
  have hξ_deriv (k : ℕ) (x : ℝ) : deriv (ξ k) x = deriv (ψ k) x * φ x + ψ k x * deriv φ x :=
    (((hψ_sm k).differentiable (by simp) x).hasDerivAt.mul
      ((hφ_sm.differentiable (by simp) x).hasDerivAt)).deriv
  have hibp (k : ℕ) : ∫ x, f x * deriv (ξ k) x = -∫ x, f' x * ξ k x := by
    simpa only [TauCeti.lineDeriv_one, smul_eq_mul, mul_comm] using
      (TauCeti.hasWeakLineDerivOn_iff hf.locallyIntegrableOn hf.locallyIntegrableOn_deriv).mp
        hf (ξ k) (hξ_sm k) (hξ_cpt k) (subset_univ _)
  have hlhs_lim :
      Tendsto (fun k ↦ ∫ x, f x * deriv (ξ k) x) atTop (𝓝 (∫ x, f x * deriv φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ C * ‖f x * φ x‖ + ‖f x * deriv φ x‖)
      (fun k ↦ hf_loc.aestronglyMeasurable.mul
        ((hξ_sm k).continuous_deriv (by simp)).aestronglyMeasurable)
      ((hf_int.norm.const_mul C).add hfφ'_int.norm)
      (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [hξ_deriv, show f x * (deriv (ψ k) x * φ x + ψ k x * deriv φ x) =
          deriv (ψ k) x * (f x * φ x) + ψ k x * (f x * deriv φ x) by ring]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul, Real.norm_eq_abs]
      · exact mul_le_mul_of_nonneg_right (hψ'_bd k x) (norm_nonneg _)
      · exact mul_le_of_le_one_left (norm_nonneg _) (hψ_bd k x)
    · simp_rw [hξ_deriv]; simpa using tendsto_const_nhds.mul
        (((hψ'_lim x).mul tendsto_const_nhds).add ((hψ_lim x).mul tendsto_const_nhds))
  have hrhs_lim : Tendsto (fun k ↦ -∫ x, f' x * ξ k x) atTop (𝓝 (-∫ x, f' x * φ x)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence (fun x ↦ ‖f' x * φ x‖)
      (fun k ↦ hf'_loc.aestronglyMeasurable.mul (hξ_sm k).continuous.aestronglyMeasurable)
      hf'_int.norm (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_))
    · dsimp only [ξ]; rw [← mul_assoc, mul_comm (f' x), mul_assoc, norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hψ_bd k x)
    · dsimp only [ξ]; simpa using tendsto_const_nhds.mul ((hψ_lim x).mul tendsto_const_nhds)
  exact tendsto_nhds_unique hlhs_lim (by simp_rw [hibp]; exact hrhs_lim)

private lemma isotropicGaussianPDFReal_eq {n : ℕ} (θ : Euc n) {c : ℝ} (hc : 0 < c) (y : Euc n) :
    TauCeti.Probability.multivariateGaussianPDFReal θ (c • (1 : Matrix (Fin n) (Fin n) ℝ)) y =
      (2 * Real.pi * c) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - θ‖ ^ 2 / (2 * c)) := by
  have hinv : (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hc.ne', one_smul])
  have hone (v : Euc n) : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Matrix.det_smul, Matrix.det_one, mul_one, hinv, map_smul,
    LinearMap.smul_apply, hone, inner_smul_right, real_inner_self_eq_norm_sq]
  have hpow : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (c ^ n) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * c) ^ (-(n : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hc.le, ← Real.rpow_natCast c n, ← Real.rpow_mul hc.le]
    congr 2; ring
  rw [hpow, show -(c⁻¹ * ‖y - θ‖ ^ 2) / 2 = -‖y - θ‖ ^ 2 / (2 * c) by field_simp [hc.ne']]

/-- Degenerate normal means law at `σ = 0` equals `Measure.dirac θ`. -/
theorem normalMeansLaw_eq_dirac_zero {n : ℕ} (θ : Euc n) :
    normalMeansLaw θ 0 = Measure.dirac θ := by
  simp [normalMeansLaw_def, TauCeti.Probability.multivariateGaussian_zero_right]

/-- Integrability equivalence between `normalMeansLaw θ σ` and Lebesgue density (`σ ≠ 0`). -/
theorem integrable_normalMeansLaw_iff_volume {n : ℕ} (θ : Euc n) {σ : ℝ} (hσ : σ ≠ 0)
    (F : Euc n → ℝ) : Integrable F (normalMeansLaw θ σ) ↔
      Integrable (fun x ↦ F x * TauCeti.Probability.multivariateGaussianPDFReal θ
        ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x) volume := by
  rw [normalMeansLaw_def, TauCeti.Probability.multivariateGaussian_eq_withDensity
      (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)) θ, MeasureTheory.integrable_withDensity_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
      (.of_forall fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)]
  exact integrable_congr
    (.of_forall fun _ ↦ by simp [TauCeti.Probability.toReal_multivariateGaussianPDF])

/-- Lebesgue-density integral representation for `normalMeansLaw θ σ` when `σ ≠ 0`. -/
theorem integral_normalMeansLaw_eq_volume {n : ℕ} (θ : Euc n) {σ : ℝ} (hσ : σ ≠ 0)
    (F : Euc n → ℝ) : ∫ x, F x ∂normalMeansLaw θ σ =
      ∫ x, F x * TauCeti.Probability.multivariateGaussianPDFReal θ
        ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x ∂volume := by
  rw [normalMeansLaw_def, TauCeti.Probability.multivariateGaussian_eq_withDensity
      (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)) θ,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
      (.of_forall fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)]
  exact integral_congr_ae
    (.of_forall fun _ ↦ by simp [TauCeti.Probability.toReal_multivariateGaussianPDF, mul_comm])

private lemma integral_sub_coord_mul_eq_sq_mul_integral_weakPartial {n : ℕ} (θ : Euc n) (σ : ℝ)
    (i : Fin n) {u u' : Euc n → ℝ}
    (hu_weak : TauCeti.HasWeakLineDerivOn (volume : Measure (Euc n)) ⊤ u u'
      (EuclideanSpace.single i 1))
    (hu_int : Integrable u (normalMeansLaw θ σ))
    (hu_sub_int : Integrable (fun x ↦ (x i - θ i) * u x) (normalMeansLaw θ σ))
    (hu'_int : Integrable u' (normalMeansLaw θ σ)) :
    ∫ x, (x i - θ i) * u x ∂normalMeansLaw θ σ = σ ^ 2 * ∫ x, u' x ∂normalMeansLaw θ σ := by
  rcases eq_or_ne σ 0 with rfl | hσ; · simp [normalMeansLaw_eq_dirac_zero]
  have hc : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ; let v : ℝ≥0 := ⟨σ ^ 2, hc.le⟩
  let e : Euc n := EuclideanSpace.single i 1; have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let L := TauCeti.orthogonalLineEquiv e he
  have hL := TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hLe := L.toHomeomorph.measurableEmbedding; let θ_orth : (ℝ ∙ e)ᗮ := (L.symm θ).1
  have hinner_e (x : Euc n) : ⟪e, x⟫ = x i := by simp [e, PiLp.inner_apply]
  have hL_θ : L (θ_orth, θ i) = θ := by
    have h := L.apply_symm_apply θ
    rwa [← Prod.eta (p := L.symm θ), TauCeti.orthogonalLineEquiv_symm_snd, hinner_e] at h
  have hL_coord (y : (ℝ ∙ e)ᗮ) (t : ℝ) : L (y, t) i = t := by
    rw [← hinner_e, TauCeti.orthogonalLineEquiv_apply, TauCeti.inner_add_smul e he y t]
  have hL_norm (y : (ℝ ∙ e)ᗮ) (t : ℝ) :
      ‖L (y, t) - θ‖ ^ 2 = ‖y - θ_orth‖ ^ 2 + (t - θ i) ^ 2 := by
    have hdiff : L (y, t) - θ = ((y - θ_orth : (ℝ ∙ e)ᗮ) : Euc n) + (t - θ i) • e := by
      conv_lhs => rw [TauCeti.orthogonalLineEquiv_apply,
        hL_θ.symm.trans (TauCeti.orthogonalLineEquiv_apply e he θ_orth (θ i))]
      rw [Submodule.coe_sub, sub_smul]; abel
    rw [hdiff, TauCeti.norm_add_smul_sq e he (y - θ_orth) (t - θ i)]
  let pdf := TauCeti.Probability.multivariateGaussianPDFReal θ
    ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
  let w : (ℝ ∙ e)ᗮ → ℝ := fun y ↦ (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) *
    √(2 * Real.pi * σ ^ 2) * Real.exp (-‖y - θ_orth‖ ^ 2 / (2 * σ ^ 2))
  have hw_ne (y : (ℝ ∙ e)ᗮ) : w y ≠ 0 := (show 0 < w y by positivity).ne'
  have hpdf_split (y : (ℝ ∙ e)ᗮ) (t : ℝ) : pdf (L (y, t)) = w y * gaussianPDFReal (θ i) v t := by
    dsimp only [pdf, w]; rw [isotropicGaussianPDFReal_eq θ hc, hL_norm, gaussianPDFReal_def,
      show (v : ℝ) = σ ^ 2 by rfl, show -(‖y - θ_orth‖ ^ 2 + (t - θ i) ^ 2) / (2 * σ ^ 2) =
        -‖y - θ_orth‖ ^ 2 / (2 * σ ^ 2) + -(t - θ i) ^ 2 / (2 * σ ^ 2) by ring, Real.exp_add]
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi * σ ^ 2)]
  have hpdf_deriv (y : (ℝ ∙ e)ᗮ) (t : ℝ) : (L (y, t) i - θ i) * u (L (y, t)) * pdf (L (y, t)) =
      (-σ ^ 2 * w y) * (u ((y : Euc n) + t • e) * deriv (gaussianPDFReal (θ i) v) t) := by
    rw [hL_coord, hpdf_split, (TauCeti.Probability.hasDerivAt_gaussianPDFReal (θ i) v t).deriv,
      TauCeti.orthogonalLineEquiv_apply, show (v : ℝ) = σ ^ 2 by rfl]; field_simp [hc.ne']
  have hu_vol := (integrable_normalMeansLaw_iff_volume θ hσ u).mp hu_int
  have hu'_vol := (integrable_normalMeansLaw_iff_volume θ hσ u').mp hu'_int
  rw [integral_normalMeansLaw_eq_volume θ hσ, integral_normalMeansLaw_eq_volume θ hσ,
    ← hL.integral_comp hLe (fun x ↦ (x i - θ i) * u x * pdf x),
    ← hL.integral_comp hLe (fun x ↦ u' x * pdf x),
    integral_prod (fun p ↦ (L p i - θ i) * u (L p) * pdf (L p)) (hL.integrable_comp_of_integrable
      ((integrable_normalMeansLaw_iff_volume θ hσ (fun x ↦ (x i - θ i) * u x)).mp hu_sub_int)),
    integral_prod (fun p ↦ u' (L p) * pdf (L p)) (hL.integrable_comp_of_integrable hu'_vol),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [((hasWeakLineDerivOn_iff_ae_orthogonalLine he).mp hu_weak).2.2,
    (hL.integrable_comp_of_integrable hu_vol).prod_right_ae,
    (hL.integrable_comp_of_integrable hu'_vol).prod_right_ae] with y hy_weak hy_u hy_u'
  have hint_slice (f : Euc n → ℝ)
      (hf : Integrable (fun t ↦ f (L (y, t)) * pdf (L (y, t))) volume) :
      Integrable (fun t ↦ f ((y : Euc n) + t • e) * gaussianPDFReal (θ i) v t) volume :=
    (hf.const_mul (w y)⁻¹).congr (.of_forall fun t ↦ by
      change (w y)⁻¹ * (f (L (y, t)) * pdf (L (y, t))) = _
      rw [hpdf_split, TauCeti.orthogonalLineEquiv_apply]; field_simp [hw_ne y])
  have hibp_y :=
    integral_mul_deriv_gaussianPDFReal hy_weak (hint_slice u hy_u) (hint_slice u' hy_u')
  have hpt_r (t : ℝ) : u' (L (y, t)) * pdf (L (y, t)) =
      w y * (u' ((y : Euc n) + t • e) * gaussianPDFReal (θ i) v t) := by
    rw [hpdf_split, TauCeti.orthogonalLineEquiv_apply]; ring
  simp_rw [hpdf_deriv, hpt_r, integral_const_mul, hibp_y]; ring

/-- Multivariate Stein covariance identity: for each coordinate `i`, if `g : Euc n → Euc n` has
diagonal weak partial derivatives `dgDiag`, `g ∈ L²(normalMeansLaw θ σ)`, and `dgDiag i` is
integrable under `normalMeansLaw θ σ`, then
`cov[y_i, g_i(y); normalMeansLaw θ σ] = σ ^ 2 * ∫ y, dgDiag i y ∂normalMeansLaw θ σ`. -/
theorem stein_formula_coord {n : ℕ} (θ : Euc n) (σ : ℝ) {g : Euc n → Euc n}
    {dgDiag : Fin n → Euc n → ℝ} (hg_weak : HasDiagWeakPartials g dgDiag)
    (hg : MemLp g 2 (normalMeansLaw θ σ))
    {i : Fin n} (hdg : Integrable (dgDiag i) (normalMeansLaw θ σ)) :
    cov[fun y : Euc n ↦ y i, fun y ↦ g y i; normalMeansLaw θ σ] =
      σ ^ 2 * ∫ y, dgDiag i y ∂normalMeansLaw θ σ := by
  have hyi : MemLp (fun y : Euc n ↦ y i) 2 (normalMeansLaw θ σ) := by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
      (IsGaussian.memLp_two_id (μ := normalMeansLaw θ σ))
  have hgi : MemLp (fun y : Euc n ↦ g y i) 2 (normalMeansLaw θ σ) := by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hg
  have hyi_sub : MemLp (fun y : Euc n ↦ y i - θ i) 2 (normalMeansLaw θ σ) :=
    hyi.sub (memLp_const _)
  have hmean_i : ∫ y : Euc n, (y i - θ i) ∂normalMeansLaw θ σ = 0 := by
    rw [integral_sub (hyi.integrable one_le_two) (integrable_const _),
      normalMeansLaw_def, TauCeti.Probability.integral_eval_multivariateGaussian,
      integral_const, probReal_univ, one_smul, sub_self]
  rw [← covariance_add_const_left (hyi.integrable one_le_two) (-θ i)]
  change cov[fun y : Euc n ↦ y i - θ i, fun y ↦ g y i; normalMeansLaw θ σ] = _
  rw [covariance_eq_sub hyi_sub hgi, hmean_i, zero_mul, sub_zero]
  exact integral_sub_coord_mul_eq_sq_mul_integral_weakPartial θ σ i (hg_weak i)
    (hgi.integrable one_le_two) (hyi_sub.integrable_mul hgi) hdg

/-- Divergence identity for effective degrees of freedom: when `σ ≠ 0`,
`degreesOfFreedom θ σ g = ∫ y, (∑ i, dgDiag i y) ∂normalMeansLaw θ σ`. -/
theorem integral_div_eq_degreesOfFreedom {n : ℕ} (θ : Euc n) {σ : ℝ} (hσ : σ ≠ 0)
    {g : Euc n → Euc n} {dgDiag : Fin n → Euc n → ℝ}
    (hg_weak : HasDiagWeakPartials g dgDiag) (hg : MemLp g 2 (normalMeansLaw θ σ))
    (hdg : ∀ i, Integrable (dgDiag i) (normalMeansLaw θ σ)) :
    ∫ y, (∑ i : Fin n, dgDiag i y) ∂normalMeansLaw θ σ = degreesOfFreedom θ σ g := by
  rw [integral_finsetSum _ fun i _ ↦ hdg i, degreesOfFreedom_def,
    show (∑ i : Fin n, cov[fun y : Euc n ↦ y i, fun y ↦ g y i; normalMeansLaw θ σ]) =
      σ ^ 2 * ∑ i : Fin n, ∫ y, dgDiag i y ∂normalMeansLaw θ σ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦
        stein_formula_coord θ σ hg_weak hg (hdg i), inv_mul_cancel_left₀ (pow_ne_zero 2 hσ)]

/-- Unbiasedness of Stein's risk estimator: `sureEstimator` has expectation equal to `risk θ σ g`
under `HasDiagWeakPartials`, `g ∈ L²(normalMeansLaw θ σ)`, and `L¹` diagonal weak partials. -/
theorem integral_sureEstimator_eq_risk {n : ℕ} (θ : Euc n) (σ : ℝ) {g : Euc n → Euc n}
    {dgDiag : Fin n → Euc n → ℝ} (hg_weak : HasDiagWeakPartials g dgDiag)
    (hg : MemLp g 2 (normalMeansLaw θ σ))
    (hdg : ∀ i, Integrable (dgDiag i) (normalMeansLaw θ σ)) :
    ∫ y, sureEstimator σ g (fun u ↦ ∑ i : Fin n, dgDiag i u) y ∂normalMeansLaw θ σ =
      risk θ σ g := by
  have htrain_int : Integrable (fun y : Euc n ↦ ‖y - g y‖ ^ 2) (normalMeansLaw θ σ) :=
    ((IsGaussian.memLp_two_id (μ := normalMeansLaw θ σ)).sub hg).norm.integrable_sq
  have hdiv_int : Integrable (fun y : Euc n ↦ 2 * σ ^ 2 * ∑ i : Fin n, dgDiag i y)
      (normalMeansLaw θ σ) := (integrable_finsetSum _ fun i _ ↦ hdg i).const_mul (2 * σ ^ 2)
  simp_rw [sureEstimator_apply]
  rw [integral_sub (f := fun y ↦ ‖y - g y‖ ^ 2 + 2 * σ ^ 2 * ∑ i : Fin n, dgDiag i y)
      (htrain_int.add hdiv_int) (integrable_const _),
    integral_add htrain_int hdiv_int, integral_const_mul, integral_finsetSum _ fun i _ ↦ hdg i,
    integral_const, probReal_univ, one_smul, efron_covariance_decomposition θ σ hg]
  congr 1; congr 1; rw [Finset.mul_sum, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ by
    rw [stein_formula_coord θ σ hg_weak hg (hdg i)]; ring).symm

/-- Random-variable formulation of SURE unbiasedness: for any `Y ~ normalMeansLaw θ σ` on
`(Ω, P)`, `∫ ω, sureEstimator σ g (fun u ↦ ∑ i, dgDiag i u) (Y ω) ∂P = risk θ σ g`. -/
theorem integral_sureEstimator_comp_eq_risk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {θ : Euc n} {σ : ℝ} {Y : Ω → Euc n} {g : Euc n → Euc n}
    {dgDiag : Fin n → Euc n → ℝ} (hY : HasLaw Y (normalMeansLaw θ σ) P)
    (hg_weak : HasDiagWeakPartials g dgDiag) (hg : MemLp g 2 (normalMeansLaw θ σ))
    (hdg : ∀ i, Integrable (dgDiag i) (normalMeansLaw θ σ)) :
    ∫ ω, sureEstimator σ g (fun u ↦ ∑ i : Fin n, dgDiag i u) (Y ω) ∂P = risk θ σ g := by
  have hsure_int : Integrable (sureEstimator σ g (fun u ↦ ∑ i : Fin n, dgDiag i u))
      (normalMeansLaw θ σ) :=
    ((((IsGaussian.memLp_two_id (μ := normalMeansLaw θ σ)).sub hg).norm.integrable_sq).add
      ((integrable_finsetSum _ fun i _ ↦ hdg i).const_mul (2 * σ ^ 2))).sub (integrable_const _)
  change ∫ ω, (sureEstimator σ g (fun u ↦ ∑ i : Fin n, dgDiag i u) ∘ Y) ω ∂P = _
  rw [hY.integral_comp hsure_int.aestronglyMeasurable]
  exact integral_sureEstimator_eq_risk θ σ hg_weak hg hdg

/-- Full weak-Fréchet-derivative specialization of SURE unbiasedness using trace divergence
`y ↦ LinearMap.trace ℝ (Euc n) (Dg y).toLinearMap`. -/
theorem integral_sureEstimator_trace_eq_risk {n : ℕ} (θ : Euc n) (σ : ℝ) {g : Euc n → Euc n}
    {Dg : Euc n → Euc n →L[ℝ] Euc n}
    (hg_weak : TauCeti.HasWeakFDerivOn (volume : Measure (Euc n)) ⊤ g Dg)
    (hg : MemLp g 2 (normalMeansLaw θ σ))
    (hDg : ∀ i : Fin n, Integrable (fun y ↦ Dg y (EuclideanSpace.single i 1) i)
      (normalMeansLaw θ σ)) :
    ∫ y, sureEstimator σ g (fun u ↦ LinearMap.trace ℝ (Euc n) (Dg u).toLinearMap) y
      ∂normalMeansLaw θ σ = risk θ σ g := by
  rw [show (fun u ↦ LinearMap.trace ℝ (Euc n) (Dg u).toLinearMap) =
    fun u ↦ ∑ i : Fin n, Dg u (EuclideanSpace.single i 1) i from
      funext fun u ↦ (sum_apply_single_eq_trace (Dg u)).symm]
  exact integral_sureEstimator_eq_risk θ σ (HasWeakFDerivOn.hasDiagWeakPartials hg_weak) hg hDg


end Papers.arxiv_2111_09447
