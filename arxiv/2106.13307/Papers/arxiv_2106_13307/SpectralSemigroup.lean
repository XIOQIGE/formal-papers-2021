module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13307.StationarySpectrum
import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Spectral PVM Representation of the Dyson–Volterra Semigroup

This module formalizes the singleton spectral projection characterization
`realSpectralPVM_proj_eq_self_iff_apply_eq_smul`, the bounded Borel symbol `expHalfNegSymbol`,
the spectral PVM identification `complexDysonSemigroup_eq_spectralSchrodingerSemigroup` and
`ofReal_dysonOp_eq_spectralIntegral`, and the spectral subspace decay and bottom-of-spectrum
equality rigidity theorems `norm_dysonOp_le_of_proj_Iio_eq_zero` and
`proj_singleton_eq_self_of_le_re_inner_spectralIntegral`, from Section 2 of Koralov and
Vainberg, *Global Limit Theorem for Parabolic Equations with a Potential* (`arXiv:2106.13307v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped Distributions ENNReal LinearPMap NNReal SchwartzMap ZeroAtInfty

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

section SpectralPVMSemigroup

variable {d : ℕ}

private abbrev castTopL2 (d : ℕ) :
    Lp ℝ 2 ((volume : Measure (Space d)).restrict ((⊤ : Opens (Space d)) : Set (Space d))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Space d)) :=
  TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))

private abbrev ofRealLpL (d : ℕ) :
    Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℂ 2 (volume : Measure (Space d)) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure (Space d))

private abbrev reLpL (d : ℕ) :
    Lp ℂ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
  Complex.reCLM.compLpL 2 (volume : Measure (Space d))

private abbrev imLpL (d : ℕ) :
    Lp ℂ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
  Complex.imCLM.compLpL 2 (volume : Measure (Space d))

private theorem reLpL_ofRealLpL (f : Lp ℝ 2 (volume : Measure (Space d))) :
    reLpL d (ofRealLpL d f) = f := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLp (ofRealLpL d f),
    Complex.ofRealCLM.coeFn_compLp f] with x h1 h2
  have h1' : (reLpL d (ofRealLpL d f) : Space d → ℝ) x = Complex.reCLM ((ofRealLpL d f) x) := h1
  have h2' : (ofRealLpL d f : Space d → ℂ) x = Complex.ofRealCLM (f x) := h2
  rw [h1', h2', Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.ofReal_re]

private theorem imLpL_ofRealLpL (f : Lp ℝ 2 (volume : Measure (Space d))) :
    imLpL d (ofRealLpL d f) = 0 := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLp (ofRealLpL d f),
    Complex.ofRealCLM.coeFn_compLp f, Lp.coeFn_zero ℝ 2 (volume : Measure (Space d))]
    with x h1 h2 hz
  have h1' : (imLpL d (ofRealLpL d f) : Space d → ℝ) x = Complex.imCLM ((ofRealLpL d f) x) := h1
  have h2' : (ofRealLpL d f : Space d → ℂ) x = Complex.ofRealCLM (f x) := h2
  rw [h1', h2', hz, Pi.zero_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply, Complex.ofReal_im]

private theorem ofRealLpL_re_add_I_smul_im (w : Lp ℂ 2 (volume : Measure (Space d))) :
    ofRealLpL d (reLpL d w) + Complex.I • ofRealLpL d (imLpL d w) = w := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (ofRealLpL d (reLpL d w)) (Complex.I • ofRealLpL d (imLpL d w)),
    Lp.coeFn_smul Complex.I (ofRealLpL d (imLpL d w)),
    Complex.ofRealCLM.coeFn_compLp (reLpL d w), Complex.ofRealCLM.coeFn_compLp (imLpL d w),
    Complex.reCLM.coeFn_compLp w, Complex.imCLM.coeFn_compLp w]
    with x hadd hsm hc1 hc2 hre him
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul,
    show (ofRealLpL d (reLpL d w) : Space d → ℂ) x = _ from hc1,
    show (ofRealLpL d (imLpL d w) : Space d → ℂ) x = _ from hc2,
    Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
    show (reLpL d w : Space d → ℝ) x = _ from hre,
    show (imLpL d w : Space d → ℝ) x = _ from him,
    Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I, Complex.re_add_im]

private theorem reLpL_I_smul (w : Lp ℂ 2 (volume : Measure (Space d))) :
    reLpL d (Complex.I • w) = -imLpL d w := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLp (Complex.I • w), Lp.coeFn_smul Complex.I w,
    Lp.coeFn_neg (imLpL d w), Complex.imCLM.coeFn_compLp w] with x h1 h2 hneg h3
  change (Complex.reCLM.compLp (Complex.I • w)) x = (-imLpL d w) x
  rw [h1, h2, hneg, Pi.neg_apply, show (imLpL d w : Space d → ℝ) x = _ from h3,
    Pi.smul_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_mul_re]

private theorem imLpL_I_smul (w : Lp ℂ 2 (volume : Measure (Space d))) :
    imLpL d (Complex.I • w) = reLpL d w := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLp (Complex.I • w), Lp.coeFn_smul Complex.I w,
    Complex.reCLM.coeFn_compLp w] with x h1 h2 h3
  change (Complex.imCLM.compLp (Complex.I • w)) x = (reLpL d w) x
  rw [h1, h2, show (reLpL d w : Space d → ℝ) x = _ from h3,
    Pi.smul_apply, smul_eq_mul, Complex.imCLM_apply, Complex.reCLM_apply, Complex.I_mul_im]

private theorem norm_reLpL_le (w : Lp ℂ 2 (volume : Measure (Space d))) :
    ‖reLpL d w‖ ≤ ‖w‖ := by
  have h1 : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z
  exact (Complex.reCLM.norm_compLp_le w).trans (mul_le_of_le_one_left (norm_nonneg w) h1)

private theorem norm_imLpL_le (w : Lp ℂ 2 (volume : Measure (Space d))) :
    ‖imLpL d w‖ ≤ ‖w‖ := by
  have h1 : ‖Complex.imCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  exact (Complex.imCLM.norm_compLp_le w).trans (mul_le_of_le_one_left (norm_nonneg w) h1)


/-- Characterization of singleton spectral projections of an unbounded self-adjoint operator `A`:
`(A.realSpectralPVM hA).proj {r} measurableSet_singleton w = w` if and only if `w ∈ A.domain` and
`A w = r • w`. -/
theorem realSpectralPVM_proj_eq_self_iff_apply_eq_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (r : ℝ) (w : H) :
    (A.realSpectralPVM hA).proj {r} (measurableSet_singleton r) w = w ↔
      ∃ hw : w ∈ A.domain, A ⟨w, hw⟩ = (r : ℂ) • w := by
  let Q := A.realSpectralPVM hA
  have hm : Measurable (fun s : ℝ ↦ s - r) := measurable_id.sub_const r
  have hAr_sa : IsSelfAdjoint (A.subScalar (r : ℂ)) :=
    LinearPMap.isSelfAdjoint_subScalar_ofReal hA r
  have hAr_pvm : (A.subScalar (r : ℂ)).realSpectralPVM hAr_sa = Q.map (fun s : ℝ ↦ s - r) hm :=
    LinearPMap.realSpectralPVM_subScalar_ofReal hA r
  have hmap_diag : (Q.map (fun s : ℝ ↦ s - r) hm).diag w =
      Measure.map (fun s : ℝ ↦ s - r) (Q.diag w) :=
    Q.map_diag (fun s : ℝ ↦ s - r) hm w
  constructor
  · intro hproj
    have hcompl0 : Q.proj ({r}ᶜ) (measurableSet_singleton r).compl w = 0 := by
      rw [Q.proj_compl {r} (measurableSet_singleton r), _root_.sub_apply,
        ContinuousLinearMap.id_apply, hproj, sub_self]
    have hdiag0 : (Q.diag w) ({r}ᶜ) = 0 := by
      have hsq := Q.norm_sq_proj_apply ({r}ᶜ) (measurableSet_singleton r).compl w
      rw [hcompl0, norm_zero, sq, mul_zero] at hsq
      exact (ENNReal.toReal_eq_zero_iff _).mp hsq.symm |>.resolve_right (measure_ne_top _ _)
    have hae_eq : ∀ᵐ s ∂(Q.diag w), s = r := by
      rwa [ae_iff, show {s : ℝ | ¬ s = r} = ({r}ᶜ : Set ℝ) by ext s; simp]
    have hint_sq : Integrable (fun s : ℝ ↦ s ^ 2) (Q.diag w) :=
      (integrable_const (r ^ 2)).congr (hae_eq.mono fun s hs ↦ by dsimp only; rw [hs])
    have hw_dom : w ∈ A.domain :=
      (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hA w).mpr hint_sq
    refine ⟨hw_dom, ?_⟩
    have hw_dom' : w ∈ (A.subScalar (r : ℂ)).domain := by simpa using hw_dom
    have hnorm_sub := LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hAr_sa ⟨w, hw_dom'⟩
    rw [hAr_pvm, hmap_diag, integral_map hm.aemeasurable
      (by fun_prop : Continuous fun u : ℝ ↦ u ^ 2).aestronglyMeasurable] at hnorm_sub
    have hint0 : (∫ s : ℝ, (s - r) ^ 2 ∂(Q.diag w)) = 0 :=
      (integral_congr_ae (hae_eq.mono fun s hs ↦ by
        change (s - r) ^ 2 = 0; rw [hs, sub_self, sq, mul_zero])).trans (integral_zero ℝ ℝ)
    rw [hint0] at hnorm_sub
    have hsub0 : (A.subScalar (r : ℂ)) ⟨w, hw_dom'⟩ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub)
    rw [LinearPMap.subScalar_apply] at hsub0
    exact sub_eq_zero.mp hsub0
  · rintro ⟨hw_dom, heig⟩
    have hw_dom' : w ∈ (A.subScalar (r : ℂ)).domain := by simpa using hw_dom
    have hsub0 : (A.subScalar (r : ℂ)) ⟨w, hw_dom'⟩ = 0 := by
      rw [LinearPMap.subScalar_apply]; exact sub_eq_zero.mpr heig
    have hnorm_sub := LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hAr_sa ⟨w, hw_dom'⟩
    rw [hsub0, norm_zero, sq, mul_zero, hAr_pvm, hmap_diag,
      integral_map hm.aemeasurable
        (by fun_prop : Continuous fun u : ℝ ↦ u ^ 2).aestronglyMeasurable] at hnorm_sub
    have hint_sr : Integrable (fun s : ℝ ↦ (s - r) ^ 2) (Q.diag w) := by
      have hint_s2 := (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hA w).mp hw_dom
      have h1 : Integrable (fun s : ℝ ↦ 2 * |r| * (1 + s ^ 2) + s ^ 2 + r ^ 2) (Q.diag w) :=
        ((((integrable_const (1 : ℝ)).add hint_s2).const_mul (2 * |r|)).add hint_s2).add
          (integrable_const (r ^ 2))
      exact h1.mono' (by fun_prop : Continuous fun s : ℝ ↦ (s - r) ^ 2).aestronglyMeasurable
        (ae_of_all _ fun s ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hs1 : |s| ≤ 1 + s ^ 2 := by
            nlinarith [sq_nonneg (|s| - 1), sq_abs s, abs_nonneg s]
          have hsr : -(s * r) ≤ |r| * (1 + s ^ 2) := (neg_le_abs _).trans <| by
            rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg r)
          nlinarith only [hsr])
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun s ↦ sq_nonneg (s - r))
      hint_sr).mp hnorm_sub.symm
    have hdiag0 : (Q.diag w) ({r}ᶜ) = 0 := by
      rw [← show {s : ℝ | ¬ (s - r) ^ 2 = 0} = ({r}ᶜ : Set ℝ) by ext s; simp [sub_eq_zero]]
      exact ae_iff.mp hae0
    have hcompl0 : Q.proj ({r}ᶜ) (measurableSet_singleton r).compl w = 0 := by
      have hsq := Q.norm_sq_proj_apply ({r}ᶜ) (measurableSet_singleton r).compl w
      rw [hdiag0, ENNReal.toReal_zero] at hsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [Q.proj_compl {r} (measurableSet_singleton r), _root_.sub_apply,
      ContinuousLinearMap.id_apply] at hcompl0
    exact (sub_eq_zero.mp hcompl0).symm

/-- Bounded Borel symbol `s ↦ exp(-t * max(s, -2M) / 2)` on `ℝ` for `t : ℝ≥0`. -/
def expHalfNegSymbol (M : ℝ) (t : ℝ≥0) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun s : ℝ ↦ ((Real.exp (-(t : ℝ) * max s (-2 * M) / 2) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.max continuous_const)).div_const 2))).measurable
    ⟨Real.exp (M * (t : ℝ)), Real.exp_nonneg _, fun s ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.mpr ?_
      have hmax : -2 * M ≤ max s (-2 * M) := le_max_right s (-2 * M)
      have ht : 0 ≤ (t : ℝ) := t.coe_nonneg
      nlinarith⟩

@[simp]
theorem expHalfNegSymbol_apply (M : ℝ) (t : ℝ≥0) (s : ℝ) :
    expHalfNegSymbol M t s = ((Real.exp (-(t : ℝ) * max s (-2 * M) / 2) : ℝ) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

@[simp]
theorem expHalfNegSymbol_zero (M : ℝ) : expHalfNegSymbol M 0 = 1 := by
  ext s; simp

theorem expHalfNegSymbol_add (M : ℝ) (t₁ t₂ : ℝ≥0) :
    expHalfNegSymbol M (t₁ + t₂) = expHalfNegSymbol M t₁ * expHalfNegSymbol M t₂ := by
  ext s
  simp only [expHalfNegSymbol_apply, TauCeti.BoundedBorelFunction.mul_apply, NNReal.coe_add,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

@[simp]
theorem star_expHalfNegSymbol (M : ℝ) (t : ℝ≥0) :
    star (expHalfNegSymbol M t) = expHalfNegSymbol M t := by
  ext s
  rw [TauCeti.BoundedBorelFunction.star_apply, expHalfNegSymbol_apply, RCLike.star_def,
    Complex.conj_ofReal]

/-- Strongly continuous semigroup on `Lp ℂ 2 volume` generated by integrating `expHalfNegSymbol M t`
against the spectral PVM of `TauCeti.schrodingerPMap 0 (-(2 : ℝ) • V₀)`. -/
def spectralSchrodingerSemigroup {d : ℕ} (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    {M : ℝ} (hM : 0 ≤ M) :
    TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) where
  toFun t := (((TauCeti.schrodingerPMap 0 (-(2 : ℝ) • V₀)).realSpectralPVM
    (TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀))).integral
      (expHalfNegSymbol M t)).restrictScalars ℝ
  map_zero' := ContinuousLinearMap.ext fun ξ ↦ by simp
  map_add' t₁ t₂ := ContinuousLinearMap.ext fun ξ ↦ by
    let Q := (TauCeti.schrodingerPMap (E := Space d) 0 (-(2 : ℝ) • V₀)).realSpectralPVM
      (TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀))
    change Q.integral (expHalfNegSymbol M (t₁ + t₂)) ξ =
      Q.integral (expHalfNegSymbol M t₁) (Q.integral (expHalfNegSymbol M t₂) ξ)
    rw [expHalfNegSymbol_add, map_mul]; rfl
  continuousAt_zero' ξ := by
    let Q := (TauCeti.schrodingerPMap (E := Space d) 0 (-(2 : ℝ) • V₀)).realSpectralPVM
      (TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀))
    have hlim : Tendsto (fun t : ℝ≥0 ↦ Q.integral (expHalfNegSymbol M t) ξ) (𝓝 0)
        (𝓝 (Q.integral 1 ξ)) :=
      Q.tendsto_integral_apply_filter_of_dominated_convergence (M := Real.exp M)
        (by filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0) < 1)] with t ht
            refine Eventually.of_forall fun s ↦ ?_
            rw [expHalfNegSymbol_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            refine Real.exp_le_exp.mpr ?_
            have hmax : -2 * M ≤ max s (-2 * M) := le_max_right _ _
            have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg
            have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht.le
            nlinarith)
        (Eventually.of_forall fun s ↦ by
          have hc : Continuous fun t : ℝ≥0 ↦
              ((Real.exp (-(t : ℝ) * max s (-2 * M) / 2) : ℝ) : ℂ) :=
            Complex.continuous_ofReal.comp (Real.continuous_exp.comp
              ((NNReal.continuous_coe.neg.mul continuous_const).div_const 2))
          simpa using hc.tendsto 0) ξ
    change Tendsto (fun t : ℝ≥0 ↦ Q.integral (expHalfNegSymbol M t) ξ) (𝓝 0)
      (𝓝 (Q.integral (expHalfNegSymbol M 0) ξ))
    rwa [expHalfNegSymbol_zero]

/-- Growth bound `(M, 1)` for `spectralSchrodingerSemigroup`. -/
theorem hasGrowthBound_spectralSchrodingerSemigroup {d : ℕ}
    (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M : ℝ} (hM : 0 ≤ M) :
    (spectralSchrodingerSemigroup V₀ hM).HasGrowthBound M 1 := by
  let Q := (TauCeti.schrodingerPMap (E := Space d) 0 (-(2 : ℝ) • V₀)).realSpectralPVM
    (TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀))
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, one_mul]
  have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun ξ ↦ ?_
  have hC : ‖Q.integral (expHalfNegSymbol M t.toNNReal)‖ ≤ Real.exp (M * t) :=
    Q.norm_integral_le (Real.exp_nonneg _) fun s ↦ by
      rw [expHalfNegSymbol_apply, hcoe, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith [le_max_right s (-2 * M)])
  exact (Q.integral (expHalfNegSymbol M t.toNNReal)).le_opNorm ξ |>.trans
    (mul_le_mul_of_nonneg_right hC (norm_nonneg ξ))

private def liftRealLpCLM {d : ℕ}
    (T : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d))) :
    Lp ℂ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℂ 2 (volume : Measure (Space d)) :=
  (ofRealLpL d).comp (T.comp (reLpL d)) +
    (((Complex.I • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (Space d)))
      ).restrictScalars ℝ).comp ((ofRealLpL d).comp (T.comp (imLpL d))))

private theorem liftRealLpCLM_apply {d : ℕ}
    (T : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (w : Lp ℂ 2 (volume : Measure (Space d))) :
    liftRealLpCLM T w =
      ofRealLpL d (T (reLpL d w)) + Complex.I • ofRealLpL d (T (imLpL d w)) := rfl

private theorem liftRealLpCLM_ofReal {d : ℕ}
    (T : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (f : Lp ℝ 2 (volume : Measure (Space d))) :
    liftRealLpCLM T (ofRealLpL d f) = ofRealLpL d (T f) := by
  rw [liftRealLpCLM_apply, reLpL_ofRealLpL, imLpL_ofRealLpL, map_zero, map_zero, smul_zero,
    add_zero]

private theorem reLpL_liftRealLpCLM {d : ℕ}
    (T : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (w : Lp ℂ 2 (volume : Measure (Space d))) :
    reLpL d (liftRealLpCLM T w) = T (reLpL d w) := by
  rw [liftRealLpCLM_apply, map_add, reLpL_ofRealLpL, reLpL_I_smul, imLpL_ofRealLpL, neg_zero,
    add_zero]

private theorem imLpL_liftRealLpCLM {d : ℕ}
    (T : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (w : Lp ℂ 2 (volume : Measure (Space d))) :
    imLpL d (liftRealLpCLM T w) = T (imLpL d w) := by
  rw [liftRealLpCLM_apply, map_add, imLpL_ofRealLpL, imLpL_I_smul, reLpL_ofRealLpL, zero_add]

private theorem liftRealLpCLM_id {d : ℕ} :
    liftRealLpCLM (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure (Space d)))) =
      ContinuousLinearMap.id ℝ (Lp ℂ 2 (volume : Measure (Space d))) :=
  ContinuousLinearMap.ext fun w ↦ ofRealLpL_re_add_I_smul_im w

private theorem liftRealLpCLM_comp {d : ℕ}
    (T₁ T₂ : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d))) :
    liftRealLpCLM (T₁.comp T₂) = (liftRealLpCLM T₁).comp (liftRealLpCLM T₂) :=
  ContinuousLinearMap.ext fun w ↦ by
    rw [ContinuousLinearMap.comp_apply, liftRealLpCLM_apply, liftRealLpCLM_apply,
      reLpL_liftRealLpCLM, imLpL_liftRealLpCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]

private theorem norm_liftRealLpCLM_le {d : ℕ}
    (T : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Space d))) :
    ‖liftRealLpCLM T‖ ≤ 2 * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two (norm_nonneg T)) fun w ↦ ?_
  rw [liftRealLpCLM_apply]
  have h1 : ‖ofRealLpL d (T (reLpL d w))‖ ≤ ‖T‖ * ‖w‖ := by
    change ‖Complex.ofRealCLM.compLp (T (reLpL d w))‖ ≤ _
    rw [norm_ofReal_compLp]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_reLpL_le w) (norm_nonneg T))
  have h2 : ‖Complex.I • ofRealLpL d (T (imLpL d w))‖ ≤ ‖T‖ * ‖w‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    change ‖Complex.ofRealCLM.compLp (T (imLpL d w))‖ ≤ _
    rw [norm_ofReal_compLp]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_imLpL_le w) (norm_nonneg T))
  exact (norm_add_le _ _).trans (by linarith)

/-- Complexified Dyson–Volterra semigroup on `Lp ℂ 2 (volume : Measure ℝᵈ)` acting separately on
real and imaginary parts via `dysonSemigroup`. -/
def complexDysonSemigroup {d : ℕ} (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V₀ z| ≤ M) :
    TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) where
  toFun t := liftRealLpCLM
    (dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM t)
  map_zero' := by rw [dysonSemigroup_apply_zero, liftRealLpCLM_id]
  map_add' s t := by
    rw [(dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM).map_add,
      ← liftRealLpCLM_comp]
  continuousAt_zero' w := by
    let S := dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM
    let cI : Lp ℂ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℂ 2 (volume : Measure (Space d)) :=
      (Complex.I • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (Space d)))).restrictScalars ℝ
    have hre : Tendsto (fun t : ℝ≥0 ↦ ofRealLpL d (S t (reLpL d w))) (𝓝 0)
        (𝓝 (ofRealLpL d (S 0 (reLpL d w)))) :=
      (ofRealLpL d).continuous.continuousAt.tendsto.comp (S.continuousAt_zero (reLpL d w))
    have him : Tendsto (fun t : ℝ≥0 ↦ cI (ofRealLpL d (S t (imLpL d w)))) (𝓝 0)
        (𝓝 (cI (ofRealLpL d (S 0 (imLpL d w))))) :=
      (cI.comp (ofRealLpL d)).continuous.continuousAt.tendsto.comp
        (S.continuousAt_zero (imLpL d w))
    exact hre.add him

/-- Growth bound `(M, 2)` for `complexDysonSemigroup`. -/
theorem hasGrowthBound_complexDysonSemigroup {d : ℕ} (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V₀ z| ≤ M) :
    (complexDysonSemigroup V₀ hM hvM).HasGrowthBound M 2 := by
  let S := dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM
  have hb := hasGrowthBound_dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound one_le_two
    fun t ht ↦ ?_
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change ‖liftRealLpCLM (S t.toNNReal)‖ ≤ 2 * Real.exp (M * t)
  have hS : ‖S t.toNNReal‖ ≤ 1 * Real.exp (M * t) := by
    simpa [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def] using hb.bound t ht
  linarith [norm_liftRealLpCLM_le (S t.toNNReal), hS]

private def spectralResolventSymbol (M Λ : ℝ) (hMΛ : M < Λ) :
    TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun s : ℝ ↦ ((2 / (2 * Λ + max s (-2 * M)) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_const.div
      (continuous_const.add (continuous_id.max continuous_const)) fun s ↦ by
        have hden : 2 * (Λ - M) ≤ 2 * Λ + max s (-2 * M) := by linarith [le_max_right s (-2 * M)]
        change 2 * Λ + max s (-2 * M) ≠ 0
        linarith)).measurable
    ⟨(Λ - M)⁻¹, inv_nonneg.mpr (sub_pos.mpr hMΛ).le, fun s ↦ by
      have hden : 2 * (Λ - M) ≤ 2 * Λ + max s (-2 * M) := by linarith [le_max_right s (-2 * M)]
      have hpos : 0 < 2 * (Λ - M) := by linarith
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_two (hpos.trans_le hden).le)]
      calc 2 / (2 * Λ + max s (-2 * M)) ≤ 2 / (2 * (Λ - M)) :=
            div_le_div_of_nonneg_left zero_le_two hpos hden
        _ = (Λ - M)⁻¹ := by rw [← div_div, div_self two_ne_zero, one_div]⟩

private theorem spectralResolventSymbol_apply (M Λ : ℝ) (hMΛ : M < Λ) (s : ℝ) :
    spectralResolventSymbol M Λ hMΛ s = ((2 / (2 * Λ + max s (-2 * M)) : ℝ) : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

private theorem star_spectralResolventSymbol (M Λ : ℝ) (hMΛ : M < Λ) :
    star (spectralResolventSymbol M Λ hMΛ) = spectralResolventSymbol M Λ hMΛ := by
  ext s
  rw [TauCeti.BoundedBorelFunction.star_apply, spectralResolventSymbol_apply, RCLike.star_def,
    Complex.conj_ofReal]

private theorem inner_pvm_integral_symm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : TauCeti.ProjValMeasure ℝ H) {g : TauCeti.BoundedBorelFunction ℝ} (hg : star g = g)
    (x y : H) :
    ⟪Q.integral g x, y⟫_ℂ = ⟪x, Q.integral g y⟫_ℂ := by
  have hsa : IsSelfAdjoint (Q.integral g) := by rw [IsSelfAdjoint, ← map_star, hg]
  have hadj : ContinuousLinearMap.adjoint (Q.integral g) = Q.integral g :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa
  calc ⟪Q.integral g x, y⟫_ℂ
      = ⟪ContinuousLinearMap.adjoint (Q.integral g) x, y⟫_ℂ := by rw [hadj]
    _ = ⟪x, Q.integral g y⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ y x

private theorem real_inner_Lp_eq_re {d : ℕ}
    (u v : Lp ℂ 2 (volume : Measure (Space d))) :
    ⟪u, v⟫_ℝ = RCLike.re ⟪u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  change _ = Complex.reCLM (∫ a, ⟪u a, v a⟫_ℂ)
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner u v)]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  simp [Complex.inner, RCLike.inner_apply]

private theorem integral_Ioi_exp_neg_mul_pos {μ : ℝ} (hμ : 0 < μ) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-μ * t)) = μ⁻¹ := by
  have htop : Tendsto (fun t : ℝ ↦ -μ⁻¹ * Real.exp (-μ * t)) atTop (𝓝 0) := by
    simpa [neg_mul] using (tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop hμ tendsto_id)).const_mul (-μ⁻¹)
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ ((((hasDerivAt_id' t).const_mul (-μ)).exp).const_mul (-μ⁻¹)).congr_deriv
      (by field_simp [hμ.ne']))
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0) htop

private theorem resolvent_spectralSchrodingerSemigroup_eq {d : ℕ}
    (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (ξ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let Q := (TauCeti.schrodingerPMap (E := Space d) 0 (-(2 : ℝ) • V₀)).realSpectralPVM
      (TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀))
    (spectralSchrodingerSemigroup V₀ hM).resolvent
      (hasGrowthBound_spectralSchrodingerSemigroup V₀ hM) (M + 1) (lt_add_one M) ξ =
      Q.integral (spectralResolventSymbol M (M + 1) (lt_add_one M)) ξ := by
  intro Q
  let T := spectralSchrodingerSemigroup V₀ hM
  let hb := hasGrowthBound_spectralSchrodingerSemigroup V₀ hM
  let Λ : ℝ := M + 1
  have hMΛ : M < Λ := lt_add_one M
  let rSym := spectralResolventSymbol M Λ hMΛ
  have hdiag_eq : ∀ ζ : Lp ℂ 2 (volume : Measure (Space d)),
      ⟪ζ, T.resolvent hb Λ hMΛ ζ⟫_ℝ = ⟪ζ, Q.integral rSym ζ⟫_ℝ := fun ζ ↦ by
    let μt := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    let Φ : ℝ × ℝ → ℝ := fun ts ↦ Real.exp (-((Λ + max ts.2 (-2 * M) / 2) * ts.1))
    have hΦ_meas : Measurable Φ := by dsimp [Φ]; fun_prop
    have hΦ_int : Integrable Φ (μt.prod (Q.diag ζ)) := by
      rw [integrable_prod_iff hΦ_meas.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        exact (integrable_const (1 : ℝ)).mono' (by dsimp [Φ]; fun_prop) (ae_of_all _ fun s ↦ by
          dsimp only [Φ]
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by
            have : 1 ≤ Λ + max s (-2 * M) / 2 := by dsimp [Λ]; linarith [le_max_right s (-2 * M)]
            nlinarith))
      · have hexp_int : Integrable (fun t : ℝ ↦ Real.exp ((-1 : ℝ) * t) * ‖ζ‖ ^ 2) μt :=
          (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mul_const (‖ζ‖ ^ 2)
        refine hexp_int.mono'
          hΦ_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hnonneg : 0 ≤ ∫ s : ℝ, ‖Φ (t, s)‖ ∂(Q.diag ζ) :=
          integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hnonneg]
        calc (∫ s : ℝ, ‖Φ (t, s)‖ ∂(Q.diag ζ))
            ≤ ∫ _ : ℝ, Real.exp ((-1 : ℝ) * t) ∂(Q.diag ζ) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (integrable_const _) (ae_of_all _ fun s ↦ ?_)
              dsimp only [Φ]
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              refine Real.exp_le_exp.mpr ?_
              have : 1 ≤ Λ + max s (-2 * M) / 2 := by dsimp [Λ]; linarith [le_max_right s (-2 * M)]
              nlinarith
          _ = Real.exp ((-1 : ℝ) * t) * ‖ζ‖ ^ 2 := by
              rw [integral_const, Q.diag_real_univ, smul_eq_mul, mul_comm]
    have hlhs : ⟪ζ, T.resolvent hb Λ hMΛ ζ⟫_ℝ = ∫ t : ℝ, (∫ s : ℝ, Φ (t, s) ∂(Q.diag ζ)) ∂μt := by
      rw [← innerSL_apply_apply ℝ ζ, T.resolvent_apply hb Λ hMΛ ζ,
        ← (innerSL ℝ ζ).integral_comp_comm (T.integrableOn_resolvent_integrand hb Λ hMΛ ζ)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
      rw [innerSL_apply_apply, inner_smul_right,
        TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, real_inner_Lp_eq_re]
      change Real.exp (-(Λ * t)) * RCLike.re ⟪ζ, Q.integral (expHalfNegSymbol M t.toNNReal) ζ⟫_ℂ = _
      rw [← Q.integral_diag_eq_inner_integral (expHalfNegSymbol M t.toNNReal) ζ]
      have hre_int : RCLike.re (∫ s : ℝ, expHalfNegSymbol M t.toNNReal s ∂(Q.diag ζ)) =
          ∫ s : ℝ, Real.exp (-t * max s (-2 * M) / 2) ∂(Q.diag ζ) := by
        change Complex.reCLM _ = _
        rw [← Complex.reCLM.integral_comp_comm ((expHalfNegSymbol M t.toNNReal).integrable _)]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        change Complex.reCLM (expHalfNegSymbol M t.toNNReal s) = _
        rw [expHalfNegSymbol_apply, hcoe, Complex.reCLM_apply, Complex.ofReal_re]
      rw [hre_int, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only [Φ]; rw [← Real.exp_add]; congr 1; ring
    have hrhs : ⟪ζ, Q.integral rSym ζ⟫_ℝ = ∫ s : ℝ, (∫ t : ℝ, Φ (t, s) ∂μt) ∂(Q.diag ζ) := by
      rw [real_inner_Lp_eq_re, ← Q.integral_diag_eq_inner_integral rSym ζ]
      change Complex.reCLM (∫ s : ℝ, rSym s ∂(Q.diag ζ)) = _
      rw [← Complex.reCLM.integral_comp_comm (rSym.integrable _)]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      change Complex.reCLM (rSym s) = _
      rw [spectralResolventSymbol_apply, Complex.reCLM_apply, Complex.ofReal_re]
      set μ : ℝ := Λ + max s (-2 * M) / 2
      have hμ : 0 < μ := by dsimp [μ, Λ]; linarith [le_max_right s (-2 * M)]
      have hΦs : (∫ t : ℝ, Φ (t, s) ∂μt) = μ⁻¹ := by
        have hfun : (fun t : ℝ ↦ Φ (t, s)) = fun t ↦ Real.exp (-μ * t) := by
          funext t; dsimp [Φ, μ]; congr 1; ring
        rw [hfun]; exact integral_Ioi_exp_neg_mul_pos hμ
      change 2 / (2 * Λ + max s (-2 * M)) = ∫ t : ℝ, Φ (t, s) ∂μt
      rw [hΦs]; dsimp [μ]
      have hden : 2 * Λ + max s (-2 * M) ≠ 0 := by dsimp [Λ]; linarith [le_max_right s (-2 * M)]
      field_simp [hden, hμ.ne']
    rw [hlhs, hrhs]
    exact integral_integral_swap hΦ_int
  have hsymm_T : ∀ x y : Lp ℂ 2 (volume : Measure (Space d)),
      ⟪T.resolvent hb Λ hMΛ x, y⟫_ℝ = ⟪x, T.resolvent hb Λ hMΛ y⟫_ℝ := fun x y ↦ by
    rw [T.resolvent_apply hb Λ hMΛ x, T.resolvent_apply hb Λ hMΛ y, real_inner_comm,
      ← innerSL_apply_apply ℝ y,
      ← (innerSL ℝ y).integral_comp_comm (T.integrableOn_resolvent_integrand hb Λ hMΛ x),
      ← innerSL_apply_apply ℝ x,
      ← (innerSL ℝ x).integral_comp_comm (T.integrableOn_resolvent_integrand hb Λ hMΛ y)]
    refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t (_ : 0 < t) ↦ ?_)
    simp only [innerSL_apply_apply, inner_smul_right]
    rw [real_inner_comm]
    congr 1
    rw [real_inner_Lp_eq_re, real_inner_Lp_eq_re,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
    dsimp only [T, spectralSchrodingerSemigroup]
    change RCLike.re ⟪(Q.integral (expHalfNegSymbol M t.toNNReal)) x, y⟫_ℂ =
      RCLike.re ⟪x, (Q.integral (expHalfNegSymbol M t.toNNReal)) y⟫_ℂ
    rw [inner_pvm_integral_symm Q (star_expHalfNegSymbol M t.toNNReal) x y]
  have hsymm_Q : ∀ x y : Lp ℂ 2 (volume : Measure (Space d)),
      ⟪Q.integral rSym x, y⟫_ℝ = ⟪x, Q.integral rSym y⟫_ℝ := fun x y ↦ by
    rw [real_inner_Lp_eq_re, real_inner_Lp_eq_re,
      inner_pvm_integral_symm Q (star_spectralResolventSymbol M Λ hMΛ) x y]
  refine ext_inner_left ℝ fun η ↦ ?_
  have hpol : ∀ B : Lp ℂ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℂ 2 (volume : Measure (Space d)),
      (∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ) →
      2 * ⟪η, B ξ⟫_ℝ = ⟪η + ξ, B (η + ξ)⟫_ℝ - ⟪η, B η⟫_ℝ - ⟪ξ, B ξ⟫_ℝ := fun B hB ↦ by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, real_inner_comm (B η) ξ,
      hB η ξ]
    ring
  have h1 := hpol (T.resolvent hb Λ hMΛ) hsymm_T
  have h2 := hpol ((Q.integral rSym).restrictScalars ℝ) hsymm_Q
  change 2 * ⟪η, Q.integral rSym ξ⟫_ℝ =
    ⟪η + ξ, Q.integral rSym (η + ξ)⟫_ℝ - ⟪η, Q.integral rSym η⟫_ℝ - ⟪ξ, Q.integral rSym ξ⟫_ℝ at h2
  linarith [hdiag_eq (η + ξ), hdiag_eq η, hdiag_eq ξ]

private theorem pvm_integral_sub_one_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : TauCeti.ProjValMeasure ℝ H) (c : ℂ) (r : TauCeti.BoundedBorelFunction ℝ) (y : H) :
    Q.integral (c • r - 1) y = c • Q.integral r y - y := by
  rw [map_sub, map_smul, map_one]; rfl

private theorem pvm_integral_smul_mul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : TauCeti.ProjValMeasure ℝ H) (c : ℂ)
    (a b : TauCeti.BoundedBorelFunction ℝ) (y : H) :
    Q.integral ((c • a) * b) y = c • Q.integral a (Q.integral b y) := by
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_smul]; rfl

private theorem ofReal_resolvent_dyson_aux {d : ℕ}
    (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V₀ z| ≤ M)
    (f : Lp ℝ 2 (volume : Measure (Space d))) :
    let A := TauCeti.schrodingerPMap (E := Space d) 0 (-(2 : ℝ) • V₀)
    let Q := A.realSpectralPVM (TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀))
    let Λ : ℝ := M + 1
    let hinj := injective_realSchrodingerOp_two_mul_of_lt V₀ hM hvM (lt_add_one M)
    let u : TauCeti.LaplacianH2Space (Space d) :=
      (TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective
        (show 0 < 2 * Λ by dsimp [Λ]; linarith) (-(2 : ℝ) • V₀) hinj).symm
        ((2 : ℝ) • (castTopL2 d).symm f)
    let uℂ : Lp ℂ 2 (volume : Measure (Space d)) :=
      Complex.ofRealCLM.compLp (castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u))
    let hz : (-Complex.I).im ≠ 0 := by simp
    let rNegI := TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) hz
    let gSym : TauCeti.BoundedBorelFunction ℝ :=
      (-Complex.I + ((2 * Λ : ℝ) : ℂ)) • rNegI - 1
    ∃ y : Lp ℂ 2 (volume : Measure (Space d)),
      uℂ = Q.integral rNegI y ∧ (2 : ℂ) • ofRealLpL d f = Q.integral gSym y := by
  intro A Q Λ hinj u uℂ hz rNegI gSym
  have hA : IsSelfAdjoint A := TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀)
  have h2Λ : 0 < 2 * Λ := by dsimp [Λ]; linarith
  have hu_op : TauCeti.LaplacianH2Space.realSchrodingerOp (2 * Λ) (-(2 : ℝ) • V₀) u =
      (2 : ℝ) • (castTopL2 d).symm f :=
    TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective_apply_symm_apply h2Λ _ hinj _
  have hu_op0 : TauCeti.LaplacianH2Space.realSchrodingerOp 0 (-(2 : ℝ) • V₀) u =
      (2 : ℝ) • (castTopL2 d).symm f - (2 * Λ) • TauCeti.LaplacianH2Space.toL2CLM u := by
    have hA' := TauCeti.LaplacianH2Space.realSchrodingerOp_apply (2 * Λ) (-(2 : ℝ) • V₀) u
    have hB' := TauCeti.LaplacianH2Space.realSchrodingerOp_apply 0 (-(2 : ℝ) • V₀) u
    have hC' := TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply (2 * Λ) u
    have hD' := TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply 0 u
    rw [hA', hC'] at hu_op
    rw [hB', hD', zero_smul, add_zero]
    have hcomm := add_right_comm (-TauCeti.LaplacianH2Space.laplacianCLM u)
      (TauCeti.LaplacianH2Space.mulC0CLM (-(2 : ℝ) • V₀) u)
      ((2 * Λ) • TauCeti.LaplacianH2Space.toL2CLM u)
    rw [hu_op] at hcomm
    exact eq_sub_of_add_eq hcomm
  obtain ⟨huℂ_dom, huℂ_eq⟩ := ofReal_toL2CLM_mem_domain_and_apply 0 (-(2 : ℝ) • V₀) u
  have hAu : A ⟨uℂ, huℂ_dom⟩ = (2 : ℂ) • ofRealLpL d f - ((2 * Λ : ℝ) : ℂ) • uℂ := by
    change TauCeti.schrodingerPMap 0 (-(2 : ℝ) • V₀) ⟨uℂ, huℂ_dom⟩ = _
    rw [huℂ_eq, hu_op0]
    change (ofRealLpL d) (castTopL2 d ((2 : ℝ) • (castTopL2 d).symm f -
        (2 * Λ) • TauCeti.LaplacianH2Space.toL2CLM u)) = _
    rw [map_sub, map_smul, map_smul, (castTopL2 d).apply_symm_apply, map_sub, map_smul, map_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast; rfl
  have hR_negI : A.resolvent (-Complex.I) = Q.integral rNegI :=
    LinearPMap.resolvent_eq_integral_realSpectralPVM hA hz
  let y : Lp ℂ 2 (volume : Measure (Space d)) := (-Complex.I) • uℂ - A ⟨uℂ, huℂ_dom⟩
  have hu_rNegI : uℂ = Q.integral rNegI y := by
    rw [← hR_negI]
    exact (LinearPMap.resolvent_smul_sub_apply hA.neg_I_mem_resolventSet ⟨uℂ, huℂ_dom⟩).symm
  have hgSym : Q.integral gSym y =
      (-Complex.I + ((2 * Λ : ℝ) : ℂ)) • Q.integral rNegI y - y :=
    pvm_integral_sub_one_smul Q (-Complex.I + ((2 * Λ : ℝ) : ℂ)) rNegI y
  refine ⟨y, hu_rNegI, ?_⟩
  have h1 : (2 : ℂ) • ofRealLpL d f = (-Complex.I + ((2 * Λ : ℝ) : ℂ)) • uℂ - y := by
    dsimp only [y]; rw [hAu]; module
  rw [h1, hgSym, ← hu_rNegI]

private theorem ofReal_resolvent_dysonSemigroup_eq {d : ℕ}
    (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V₀ z| ≤ M)
    (f : Lp ℝ 2 (volume : Measure (Space d))) :
    let Q := (TauCeti.schrodingerPMap (E := Space d) 0 (-(2 : ℝ) • V₀)).realSpectralPVM
      (TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀))
    ofRealLpL d ((dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM).resolvent
      (hasGrowthBound_dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM)
      (M + 1) (lt_add_one M) f) =
      Q.integral (spectralResolventSymbol M (M + 1) (lt_add_one M)) (ofRealLpL d f) := by
  intro Q
  let A := TauCeti.schrodingerPMap (E := Space d) 0 (-(2 : ℝ) • V₀)
  have hA : IsSelfAdjoint A := TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀)
  let Λ : ℝ := M + 1
  have hMΛ : M < Λ := lt_add_one M
  have h2Λ : 0 < 2 * Λ := by dsimp [Λ]; linarith
  let rSym := spectralResolventSymbol M Λ hMΛ
  have hinj := injective_realSchrodingerOp_two_mul_of_lt V₀ hM hvM hMΛ
  let u : TauCeti.LaplacianH2Space (Space d) :=
    (TauCeti.LaplacianH2Space.realSchrodingerCLEOfInjective h2Λ (-(2 : ℝ) • V₀) hinj).symm
      ((2 : ℝ) • (castTopL2 d).symm f)
  have hlap := laplace_dysonSemigroup_eq_realSchrodingerCLE_symm V₀ hM hvM hMΛ f
  have hRf_eq : (dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM).resolvent
      (hasGrowthBound_dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM)
      Λ hMΛ f = castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u) :=
    (castTopL2 d).symm.injective (hlap.trans ((castTopL2 d).symm_apply_apply _).symm)
  let uℂ : Lp ℂ 2 (volume : Measure (Space d)) :=
    Complex.ofRealCLM.compLp (castTopL2 d (TauCeti.LaplacianH2Space.toL2CLM u))
  have hz : (-Complex.I).im ≠ 0 := by simp
  let rNegI := TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) hz
  let gSym : TauCeti.BoundedBorelFunction ℝ :=
    (-Complex.I + ((2 * Λ : ℝ) : ℂ)) • rNegI - 1
  obtain ⟨y, hu_rNegI, h2f⟩ := ofReal_resolvent_dyson_aux V₀ hM hvM f
  have hproj0 : Q.proj (Set.Iio (-2 * M)) measurableSet_Iio = 0 := by
    refine LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hA measurableSet_Iio ?_
    refine Set.disjoint_left.mpr fun s hs hspec ↦ ?_
    have hge := preimage_ofReal_spectrum_schrodingerPMap_subset_Ici V₀ hM hvM hspec
    simp only [Set.mem_Iio, Set.mem_Ici] at hs hge
    linarith
  have hae_ge : ∀ᶠ s in Q.ae, -2 * M ≤ s := by
    have hc := (Q.proj_eq_zero_iff_compl_mem_ae (Set.Iio (-2 * M)) measurableSet_Iio).mp hproj0
    rwa [Set.compl_Iio] at hc
  have hsym_ae : ⇑(((2 : ℂ)⁻¹ • rSym) * gSym) =ᶠ[Q.ae] ⇑rNegI := by
    filter_upwards [hae_ge] with s hs
    simp only [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.smul_apply,
      TauCeti.BoundedBorelFunction.sub_apply, TauCeti.BoundedBorelFunction.one_apply,
      rSym, spectralResolventSymbol_apply, gSym, rNegI,
      TauCeti.ProjValMeasure.resolventSymbol_apply, max_eq_left hs]
    have hdenR : 2 * Λ + s ≠ 0 := by dsimp [Λ]; linarith
    have hdenC : ((2 * Λ + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenR
    have hnegI_s : -Complex.I - (s : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp at this
    push_cast at hdenC ⊢
    field_simp [hdenC, hnegI_s]; ring
  rw [hRf_eq]
  change uℂ = Q.integral rSym (ofRealLpL d f)
  calc uℂ = Q.integral rNegI y := hu_rNegI
    _ = Q.integral (((2 : ℂ)⁻¹ • rSym) * gSym) y :=
        (congrArg (fun T : Lp ℂ 2 (volume : Measure (Space d)) →L[ℂ]
            Lp ℂ 2 (volume : Measure (Space d)) ↦ T y) (Q.integral_congr_ae hsym_ae)).symm
    _ = (2 : ℂ)⁻¹ • Q.integral rSym (Q.integral gSym y) :=
        pvm_integral_smul_mul Q (2 : ℂ)⁻¹ rSym gSym y
    _ = (2 : ℂ)⁻¹ • Q.integral rSym ((2 : ℂ) • ofRealLpL d f) := by
        congr 2; exact h2f.symm
    _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Q.integral rSym (ofRealLpL d f)) := by
        rw [(Q.integral rSym).map_smul (2 : ℂ) (ofRealLpL d f)]
    _ = Q.integral rSym (ofRealLpL d f) := by
        rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private lemma complexDysonSemigroup_realOperator_split {d : ℕ}
    (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V₀ z| ≤ M)
    (w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (t : ℝ) :
    let S := dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM
    let cI : Lp ℂ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℂ 2 (volume : Measure (Space d)) :=
      (Complex.I • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (Space d)))).restrictScalars ℝ
    (complexDysonSemigroup V₀ hM hvM).realOperator t w =
      ofRealLpL d (S.realOperator t (reLpL d w)) +
        (cI.comp (ofRealLpL d)) (S.realOperator t (imLpL d w)) := by
  intro S cI
  simp only [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  change liftRealLpCLM (S t.toNNReal) w = _
  rw [liftRealLpCLM_apply, ContinuousLinearMap.comp_apply]
  dsimp only [cI]
  rw [ContinuousLinearMap.coe_restrictScalars', smul_apply, ContinuousLinearMap.id_apply]

private theorem resolvent_complexDysonSemigroup_split {d : ℕ}
    (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V₀ z| ≤ M)
    (w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let S := dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM
    let hbS := hasGrowthBound_dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM
    (complexDysonSemigroup V₀ hM hvM).resolvent
      (hasGrowthBound_complexDysonSemigroup V₀ hM hvM) (M + 1) (lt_add_one M) w =
      ofRealLpL d (S.resolvent hbS (M + 1) (lt_add_one M) (reLpL d w)) +
        Complex.I • ofRealLpL d (S.resolvent hbS (M + 1) (lt_add_one M) (imLpL d w)) := by
  intro S hbS
  let Sℂ := complexDysonSemigroup V₀ hM hvM
  let hbC := hasGrowthBound_complexDysonSemigroup V₀ hM hvM
  let Λ : ℝ := M + 1
  have hMΛ : M < Λ := lt_add_one M
  let cI : Lp ℂ 2 (volume : Measure (Space d)) →L[ℝ] Lp ℂ 2 (volume : Measure (Space d)) :=
    (Complex.I • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure (Space d)))).restrictScalars ℝ
  have hint_re := S.integrableOn_resolvent_integrand hbS Λ hMΛ (reLpL d w)
  have hint_im := S.integrableOn_resolvent_integrand hbS Λ hMΛ (imLpL d w)
  have hfun : (fun t : ℝ ↦ Real.exp (-(Λ * t)) • Sℂ.realOperator t w) =
      fun t ↦ (ofRealLpL d) (Real.exp (-(Λ * t)) • S.realOperator t (reLpL d w)) +
        (cI.comp (ofRealLpL d)) (Real.exp (-(Λ * t)) • S.realOperator t (imLpL d w)) := by
    funext t
    rw [complexDysonSemigroup_realOperator_split V₀ hM hvM w t, smul_add, map_smul, map_smul]
  have hres_re : S.resolvent hbS Λ hMΛ (reLpL d w) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(Λ * t)) • S.realOperator t (reLpL d w) :=
    S.resolvent_apply hbS Λ hMΛ (reLpL d w)
  have hres_im : S.resolvent hbS Λ hMΛ (imLpL d w) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(Λ * t)) • S.realOperator t (imLpL d w) :=
    S.resolvent_apply hbS Λ hMΛ (imLpL d w)
  have hI_eq : (cI.comp (ofRealLpL d)) (S.resolvent hbS Λ hMΛ (imLpL d w)) =
      Complex.I • ofRealLpL d (S.resolvent hbS Λ hMΛ (imLpL d w)) := by
    simp only [cI, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      smul_apply, ContinuousLinearMap.id_apply]
  rw [Sℂ.resolvent_apply hbC Λ hMΛ w, hfun,
    integral_add ((ofRealLpL d).integrable_comp hint_re)
      ((cI.comp (ofRealLpL d)).integrable_comp hint_im)]
  congr 1
  · exact ((ofRealLpL d).integral_comp_comm hint_re).trans (congrArg _ hres_re.symm)
  · exact ((cI.comp (ofRealLpL d)).integral_comp_comm hint_im).trans
      ((congrArg _ hres_im.symm).trans hI_eq)

private theorem resolvent_complexDysonSemigroup_eq {d : ℕ}
    (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V₀ z| ≤ M)
    (w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let Q := (TauCeti.schrodingerPMap (E := Space d) 0 (-(2 : ℝ) • V₀)).realSpectralPVM
      (TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀))
    (complexDysonSemigroup V₀ hM hvM).resolvent
      (hasGrowthBound_complexDysonSemigroup V₀ hM hvM) (M + 1) (lt_add_one M) w =
      Q.integral (spectralResolventSymbol M (M + 1) (lt_add_one M)) w := by
  intro Q
  let Λ : ℝ := M + 1
  have hMΛ : M < Λ := lt_add_one M
  let rSym := spectralResolventSymbol M Λ hMΛ
  rw [resolvent_complexDysonSemigroup_split V₀ hM hvM w,
    ofReal_resolvent_dysonSemigroup_eq V₀ hM hvM (reLpL d w),
    ofReal_resolvent_dysonSemigroup_eq V₀ hM hvM (imLpL d w),
    ← (Q.integral rSym).map_smul Complex.I, ← (Q.integral rSym).map_add,
    ofRealLpL_re_add_I_smul_im]

private theorem eq_of_isResolventAt_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G₁ G₂ : X →ₗ.[ℝ] X} {Λ : ℝ} {R : X →L[ℝ] X}
    (h₁ : LinearPMap.IsResolventAt G₁ Λ R) (h₂ : LinearPMap.IsResolventAt G₂ Λ R) :
    G₁ = G₂ := by
  have hiff : ∀ {G : X →ₗ.[ℝ] X}, LinearPMap.IsResolventAt G Λ R →
      ∀ p : X × X, p ∈ G.graph ↔ p.1 = R (Λ • p.1 - p.2) := fun {G} hG p ↦ by
    obtain ⟨h1, h2⟩ := LinearPMap.isResolventAt_iff_forall_mem_graph.mp hG
    refine ⟨fun hp ↦ (h2 p hp).symm, fun hp ↦ ?_⟩
    have hy := h1 (Λ • p.1 - p.2)
    have hsnd : Λ • R (Λ • p.1 - p.2) - (Λ • p.1 - p.2) = p.2 := by rw [← hp]; abel
    rw [hsnd, ← hp] at hy
    exact hy
  have hg : G₁.graph = G₂.graph := Submodule.ext fun p ↦ (hiff h₁ p).trans (hiff h₂ p).symm
  have hdom : G₁.domain = G₂.domain := Submodule.ext fun x ↦ by
    constructor
    · intro hx
      have hp : (x, G₁ ⟨x, hx⟩) ∈ G₁.graph :=
        (LinearPMap.mem_graph_iff G₁).mpr ⟨⟨x, hx⟩, rfl, rfl⟩
      rw [hg, LinearPMap.mem_graph_iff] at hp
      obtain ⟨y, hy1, _⟩ := hp
      change (y : X) = x at hy1
      rw [← hy1]; exact y.2
    · intro hx
      have hp : (x, G₂ ⟨x, hx⟩) ∈ G₂.graph :=
        (LinearPMap.mem_graph_iff G₂).mpr ⟨⟨x, hx⟩, rfl, rfl⟩
      rw [← hg, LinearPMap.mem_graph_iff] at hp
      obtain ⟨y, hy1, _⟩ := hp
      change (y : X) = x at hy1
      rw [← hy1]; exact y.2
  refine LinearPMap.ext hdom fun x hx₁ hx₂ ↦ ?_
  have hp : (x, G₁ ⟨x, hx₁⟩) ∈ G₁.graph :=
    (LinearPMap.mem_graph_iff G₁).mpr ⟨⟨x, hx₁⟩, rfl, rfl⟩
  rw [hg, LinearPMap.mem_graph_iff] at hp
  obtain ⟨y, hy1, hy2⟩ := hp
  change (y : X) = x at hy1
  change G₂ y = G₁ ⟨x, hx₁⟩ at hy2
  have hy_eq : y = ⟨x, hx₂⟩ := Subtype.ext hy1
  rw [hy_eq] at hy2
  exact hy2.symm

/-- **Spectral PVM identification of the Dyson semigroup**: the complexified Dyson–Volterra
semigroup `complexDysonSemigroup` coincides identically with `spectralSchrodingerSemigroup`. -/
theorem complexDysonSemigroup_eq_spectralSchrodingerSemigroup {d : ℕ}
    (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V₀ z| ≤ M) :
    complexDysonSemigroup V₀ hM hvM = spectralSchrodingerSemigroup V₀ hM := by
  let Sℂ := complexDysonSemigroup V₀ hM hvM
  let T := spectralSchrodingerSemigroup V₀ hM
  let hbC := hasGrowthBound_complexDysonSemigroup V₀ hM hvM
  let hbT := hasGrowthBound_spectralSchrodingerSemigroup V₀ hM
  have hMΛ : M < M + 1 := lt_add_one M
  have hR_eq : Sℂ.resolvent hbC (M + 1) hMΛ = T.resolvent hbT (M + 1) hMΛ :=
    ContinuousLinearMap.ext fun w ↦
      (resolvent_complexDysonSemigroup_eq V₀ hM hvM w).trans
        (resolvent_spectralSchrodingerSemigroup_eq V₀ hM w).symm
  have hres₁ := Sℂ.isResolventAt_generator hbC hMΛ
  have hres₂ := T.isResolventAt_generator hbT hMΛ
  rw [hR_eq] at hres₁
  exact TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
    (eq_of_isResolventAt_eq hres₁ hres₂)

/-- Spectral PVM integral representation of `dysonSemigroup` on real `L²(ℝᵈ)` for all `t : ℝ≥0`. -/
theorem ofReal_dysonSemigroup_eq_spectralIntegral {d : ℕ}
    (V₀ : C₀(EuclideanSpace ℝ (Fin d), ℝ)) {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |V₀ z| ≤ M)
    (t : ℝ≥0) (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Complex.ofRealCLM.compLp
      (dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM t f) =
      ((TauCeti.schrodingerPMap 0 (-(2 : ℝ) • V₀)).realSpectralPVM
        (TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀))).integral
          (expHalfNegSymbol M t) (Complex.ofRealCLM.compLp f) := by
  have heq := congrArg (fun G : TauCeti.Semigroups.StronglyContinuousSemigroup _ ↦
    G t (ofRealLpL d f)) (complexDysonSemigroup_eq_spectralSchrodingerSemigroup V₀ hM hvM)
  dsimp only [complexDysonSemigroup, spectralSchrodingerSemigroup] at heq
  change (liftRealLpCLM _) (ofRealLpL d f) = _ at heq
  rwa [liftRealLpCLM_ofReal] at heq

private theorem realSpectralPVM_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A₁ A₂ : H →ₗ.[ℂ] H} (h : A₁ = A₂)
    (h₁ : IsSelfAdjoint A₁) (h₂ : IsSelfAdjoint A₂) :
    A₁.realSpectralPVM h₁ = A₂.realSpectralPVM h₂ := by
  subst h; rfl

/-- Spectral PVM integral representation of `dysonOp` for `t > 0` and compactly supported continuous
`v`. -/
theorem ofReal_dysonOp_eq_spectralIntegral {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ} {R M : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Complex.ofRealCLM.compLp (dysonOp hv_cont.measurable hM hvM t ht f) =
      ((minusTwoStationaryPMap hv_cont hv_supp).realSpectralPVM
        (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp)).integral
          (expHalfNegSymbol M t.toNNReal) (Complex.ofRealCLM.compLp f) := by
  let V₀ := potentialC0 hv_cont hv_supp
  have hvM' : ∀ z, |V₀ z| ≤ M := fun z ↦ by simpa [V₀] using hvM z
  have hv_fun : (⇑V₀.toContinuousMap : Space d → ℝ) = v :=
    funext fun z ↦ potentialC0_apply hv_cont hv_supp z
  have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
  have ht_nn : 0 < ((t.toNNReal : ℝ≥0) : ℝ) := by rw [hcoe]; exact ht
  have hd_op : dysonOp hv_cont.measurable hM hvM t ht f =
      dysonOp V₀.continuous.measurable hM hvM' (t.toNNReal : ℝ) ht_nn f := by
    apply Lp.ext
    filter_upwards [dysonOp_ae_eq hv_cont.measurable hM hvM ht f,
      dysonOp_ae_eq V₀.continuous.measurable hM hvM' ht_nn f] with x h1 h2
    rw [h1, h2]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    rw [hv_fun, hcoe]
  have hd_eq : dysonOp hv_cont.measurable hM hvM t ht f =
      dysonSemigroup (v := fun z ↦ V₀ z) V₀.continuous.measurable hM hvM' t.toNNReal f :=
    hd_op.trans
      (congrArg (fun T : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ]
          Lp ℝ 2 (volume : Measure (Space d)) ↦ T f)
        (dysonSemigroup_apply_of_pos V₀.continuous.measurable hM hvM' ht_nn).symm)
  have hQ_eq : (minusTwoStationaryPMap hv_cont hv_supp).realSpectralPVM
        (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp) =
      (TauCeti.schrodingerPMap (E := Space d) 0 (-(2 : ℝ) • V₀)).realSpectralPVM
        (TauCeti.isSelfAdjoint_schrodingerPMap 0 (-(2 : ℝ) • V₀)) :=
    realSpectralPVM_congr (minusTwoStationaryPMap_def hv_cont hv_supp) _ _
  rw [hd_eq, hQ_eq]
  exact ofReal_dysonSemigroup_eq_spectralIntegral V₀ hM hvM' t.toNNReal f

/-- Exponential operator-norm decay bound on any spectral subspace `B ⊆ [r₀, ∞)` (`-2M ≤ r₀`):
`‖∫ e^{-s t / 2} dQ(s) (Q(B) z)‖ ≤ exp(-(r₀ / 2) t) ‖Q(B) z‖`. -/
theorem norm_spectralIntegral_proj_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : TauCeti.ProjValMeasure ℝ H) {M r₀ : ℝ} {B : Set ℝ} (hB : MeasurableSet B)
    (hr₀ : -2 * M ≤ r₀) (hBr₀ : B ⊆ Set.Ici r₀) (t : ℝ≥0) (z : H) :
    ‖Q.integral (expHalfNegSymbol M t) (Q.proj B hB z)‖ ≤
      Real.exp (-(r₀ / 2) * (t : ℝ)) * ‖Q.proj B hB z‖ := by
  let w := Q.proj B hB z
  have hw_proj : Q.proj B hB w = w := Q.proj_apply_proj B hB z
  let cutSym := expHalfNegSymbol M t * TauCeti.BoundedBorelFunction.indicator B hB 1
  have hrew : Q.integral (expHalfNegSymbol M t) w = Q.integral cutSym w := by
    dsimp only [cutSym]
    rw [map_mul, Q.integral_indicator hB, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, hw_proj]
  have hnorm : ‖Q.integral cutSym‖ ≤ Real.exp (-(r₀ / 2) * (t : ℝ)) :=
    Q.norm_integral_le (Real.exp_pos _).le fun s ↦ by
      dsimp only [cutSym]
      rw [TauCeti.BoundedBorelFunction.mul_apply, TauCeti.BoundedBorelFunction.indicator_apply]
      by_cases hsB : s ∈ B
      · have hsr₀ : r₀ ≤ s := hBr₀ hsB
        have hsM : -2 * M ≤ s := hr₀.trans hsr₀
        rw [Set.indicator_of_mem hsB, TauCeti.BoundedBorelFunction.one_apply, mul_one,
          expHalfNegSymbol_apply, max_eq_left hsM, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (by nlinarith [t.coe_nonneg])
      · rw [Set.indicator_of_notMem hsB, mul_zero, norm_zero]
        exact (Real.exp_pos _).le
  rw [hrew]
  exact (Q.integral cutSym).le_opNorm w |>.trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg w))

/-- Global `L²` norm bound `‖P_t f‖ ≤ exp(-(r₀ / 2) t) ‖f‖` whenever the spectral projection of
`minusTwoStationaryPMap` onto `(-∞, r₀)` vanishes (`-2M ≤ r₀`). -/
theorem norm_dysonOp_le_of_proj_Iio_eq_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {R M r₀ : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (hr₀ : -2 * M ≤ r₀)
    (hproj0 : ((minusTwoStationaryPMap hv_cont hv_supp).realSpectralPVM
      (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp)).proj
        (Set.Iio r₀) measurableSet_Iio = 0)
    {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖dysonOp hv_cont.measurable hM hvM t ht f‖ ≤ Real.exp (-(r₀ / 2) * t) * ‖f‖ := by
  let Q := (minusTwoStationaryPMap hv_cont hv_supp).realSpectralPVM
    (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp)
  have hproj_Ici : Q.proj (Set.Ici r₀) measurableSet_Ici = ContinuousLinearMap.id ℂ _ := by
    rw [Q.proj_congr Set.compl_Iio.symm measurableSet_Ici measurableSet_Iio.compl,
      Q.proj_compl (Set.Iio r₀) measurableSet_Iio, hproj0, sub_zero]
  have hcoe : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
  rw [← norm_ofReal_compLp (dysonOp hv_cont.measurable hM hvM t ht f),
    ofReal_dysonOp_eq_spectralIntegral hv_cont hv_supp hM hvM ht f,
    ← norm_ofReal_compLp f]
  change ‖Q.integral (expHalfNegSymbol M t.toNNReal) (Complex.ofRealCLM.compLp f)‖ ≤ _
  have hw : Q.proj (Set.Ici r₀) measurableSet_Ici (Complex.ofRealCLM.compLp f) =
      Complex.ofRealCLM.compLp f := by
    rw [hproj_Ici]; rfl
  have hbd := norm_spectralIntegral_proj_le Q measurableSet_Ici hr₀ Subset.rfl t.toNNReal
    (Complex.ofRealCLM.compLp f)
  rw [hw, hcoe] at hbd
  exact hbd

/-- Equality rigidity at the bottom of the spectrum: if `Q((-∞, r₀)) = 0` (`-2M ≤ r₀`), `t > 0`,
and `exp(-(r₀ / 2) t) ‖w‖² ≤ Re ⟪w, ∫ e^{-s t / 2} dQ(s) w⟫_ℂ`, then `Q({r₀}) w = w`. -/
theorem proj_singleton_eq_self_of_le_re_inner_spectralIntegral
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : TauCeti.ProjValMeasure ℝ H) {M r₀ : ℝ} (hr₀ : -2 * M ≤ r₀)
    (hproj0 : Q.proj (Set.Iio r₀) measurableSet_Iio = 0)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) {w : H}
    (hle : Real.exp (-(r₀ / 2) * (t : ℝ)) * ‖w‖ ^ 2 ≤
      RCLike.re ⟪w, Q.integral (expHalfNegSymbol M t) w⟫_ℂ) :
    Q.proj {r₀} (measurableSet_singleton r₀) w = w := by
  have hdiag_Iio : (Q.diag w) (Set.Iio r₀) = 0 :=
    (Q.proj_eq_zero_iff_forall_diag_apply_eq_zero (Set.Iio r₀) measurableSet_Iio).mp hproj0 w
  have hae_ge : ∀ᵐ s ∂(Q.diag w), r₀ ≤ s := by
    rwa [ae_iff, show {s : ℝ | ¬ r₀ ≤ s} = Set.Iio r₀ by ext s; simp]
  have hinner_eq := (Q.integral_diag_eq_inner_integral (expHalfNegSymbol M t) w).symm
  have hint_sym : Integrable (fun s : ℝ ↦ expHalfNegSymbol M t s) (Q.diag w) :=
    (expHalfNegSymbol M t).integrable (Q.diag w)
  have hre_congr : ∀ s : ℝ, (Complex.reCLM ∘ fun u : ℝ ↦ expHalfNegSymbol M t u) s =
      Real.exp (-(t : ℝ) * max s (-2 * M) / 2) := fun s ↦ by
    rw [Function.comp_apply, expHalfNegSymbol_apply, Complex.reCLM_apply, Complex.ofReal_re]
  have hint_exp : Integrable (fun s : ℝ ↦ Real.exp (-(t : ℝ) * max s (-2 * M) / 2)) (Q.diag w) :=
    (Complex.reCLM.integrable_comp hint_sym).congr (ae_of_all _ hre_congr)
  have hre_int : RCLike.re ⟪w, Q.integral (expHalfNegSymbol M t) w⟫_ℂ =
      ∫ s : ℝ, Real.exp (-(t : ℝ) * max s (-2 * M) / 2) ∂(Q.diag w) := by
    rw [hinner_eq]
    change Complex.reCLM (∫ s : ℝ, expHalfNegSymbol M t s ∂(Q.diag w)) = _
    rw [← Complex.reCLM.integral_comp_comm hint_sym]
    exact integral_congr_ae (ae_of_all _ hre_congr)
  have hnorm_int : Real.exp (-(r₀ / 2) * (t : ℝ)) * ‖w‖ ^ 2 =
      ∫ _ : ℝ, Real.exp (-(r₀ / 2) * (t : ℝ)) ∂(Q.diag w) := by
    rw [integral_const, Q.diag_real_univ, smul_eq_mul, mul_comm]
  let g : ℝ → ℝ := fun s ↦
    Real.exp (-(r₀ / 2) * (t : ℝ)) - Real.exp (-(t : ℝ) * max s (-2 * M) / 2)
  have hg_int : Integrable g (Q.diag w) := (integrable_const _).sub hint_exp
  have hg_nn : ∀ᵐ s ∂(Q.diag w), 0 ≤ g s := by
    filter_upwards [hae_ge] with s hs
    dsimp only [g]
    rw [max_eq_left (hr₀.trans hs), sub_nonneg]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hint_le : (∫ s : ℝ, g s ∂(Q.diag w)) ≤ 0 := by
    dsimp only [g]
    rw [integral_sub (integrable_const _) hint_exp, ← hnorm_int, ← hre_int]
    linarith
  have hint_zero : (∫ s : ℝ, g s ∂(Q.diag w)) = 0 :=
    le_antisymm hint_le (integral_nonneg_of_ae hg_nn)
  have hg_ae0 := (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hint_zero
  have hae_eq : ∀ᵐ s ∂(Q.diag w), s = r₀ := by
    filter_upwards [hae_ge, hg_ae0] with s hs hgs
    dsimp only [g] at hgs
    rw [Pi.zero_apply, max_eq_left (hr₀.trans hs), sub_eq_zero, Real.exp_eq_exp] at hgs
    nlinarith
  have hdiag_compl : (Q.diag w) ({r₀}ᶜ) = 0 := by
    rw [← show {s : ℝ | ¬ s = r₀} = ({r₀}ᶜ : Set ℝ) by ext s; simp]
    exact ae_iff.mp hae_eq
  have hcompl0 : Q.proj ({r₀}ᶜ) (measurableSet_singleton r₀).compl w = 0 := by
    have hsq := Q.norm_sq_proj_apply ({r₀}ᶜ) (measurableSet_singleton r₀).compl w
    rw [hdiag_compl, ENNReal.toReal_zero] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [Q.proj_compl {r₀} (measurableSet_singleton r₀), _root_.sub_apply,
    ContinuousLinearMap.id_apply] at hcompl0
  exact (sub_eq_zero.mp hcompl0).symm

end SpectralPVMSemigroup

end Papers.arxiv_2106_13307
