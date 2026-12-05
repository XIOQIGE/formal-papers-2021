module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Ducrot, Hao Kang, Pierre Magal, "A
   short proof for Hopf bifurcation in Gurtin-MacCamy’s population dynamics model",
   arXiv:2105.07478, https://arxiv.org/abs/2105.07478, DOI: https://doi.org/10.1090/proc/15892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2105_07478.Defs
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.ODE.Gronwall
/-! # Spectral Theory, Explicit Resolvents, and Eigenvalue Branches
Complexified spectral/resolvent theory for `A` and `B_ν = A + ∂_v H(ν, v̄_ν)` on `Ω = {Re λ > -m}`
(`arXiv:2105.07478`, standard Lean axioms). ## Main: `ComplexStateSpace`, `complexAgeOperator`,
`complexLinearizedBirthCLM`, `complexLinearizedOperator`, `ageResolventCLM`,
`analyticOnNhd_resolvent_complexAgeOperator`, `linearizedResolventAlpha1`, `analyticOnNhd_charFun`,
`resolvent_complexLinearizedOperator_eq`, `spectrum_linearizedOperator_isolated_eigenvalue_pole`,
`exists_eigenvalue_branch` (`main.tex:359-525`). ## Formalization notes: `main.tex:419, 473`,
inverting `(449)` gives `+` (not `-`) before the `∂_w f(ν, w̄_ν)` Volterra integral in
`linearizedResolventAlpha1`. -/
public section
namespace Papers.arxiv_2105_07478
open MeasureTheory Set Filter Topology intervalIntegral TauCeti
open Complex (I)
open scoped ENNReal NNReal Real
/-! ### 1. Complexified state space, boundary unit, and unbounded operators -/
/-- Taylor complexification `X_ℂ = X ⊕ i X` of `StateSpace`. -/
abbrev ComplexStateSpace : Type := Complexification StateSpace
private abbrev Xc := ComplexStateSpace
private noncomputable abbrev μhl := halfLineMeasure
private abbrev Ω := spectralHalfPlane
private noncomputable abbrev toState := ageSobolevToStateCLM
private noncomputable abbrev aEval := ageEval
private lemma aeIoi : ∀ᵐ a ∂μhl, a ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
/-- Complexified age operator `A_ℂ` on `ComplexStateSpace`. -/
noncomputable abbrev complexAgeOperator (m : ℝ) : ComplexStateSpace →ₗ.[ℂ] ComplexStateSpace :=
  (ageOperator m).complexify
/-- Complexified linearized birth operator `(∂_v H(ν, v̄_ν))_ℂ` on `ComplexStateSpace`. -/
noncomputable abbrev complexLinearizedBirthCLM (b : ℝ → ℝ) (hb : MemLp b ⊤ halfLineMeasure)
    (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν : ℝ) : ComplexStateSpace →L[ℂ] ComplexStateSpace :=
  (linearizedBirthCLM b hb f wBar ν).complexify
/-- Complexified linearized operator `(B_ν)_ℂ` on `ComplexStateSpace`. -/
noncomputable abbrev complexLinearizedOperator (m : ℝ) (b : ℝ → ℝ) (hb : MemLp b ⊤ halfLineMeasure)
    (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν : ℝ) : ComplexStateSpace →ₗ.[ℂ] ComplexStateSpace :=
  (linearizedOperator m b hb f wBar ν).complexify
/-- Boundary unit vector `(1, 0)` embedded into `ComplexStateSpace`. -/
noncomputable def complexBoundaryUnit : ComplexStateSpace :=
  Complexification.ofReal (WithLp.toLp 1 (1, 0))
private noncomputable abbrev u₀ := complexBoundaryUnit
@[simp] theorem complexBoundaryUnit_re : complexBoundaryUnit.re = WithLp.toLp 1 (1, 0) := by
  simp [complexBoundaryUnit]
@[simp] theorem complexBoundaryUnit_im : complexBoundaryUnit.im = 0 := by simp [complexBoundaryUnit]
@[simp] theorem norm_complexBoundaryUnit : ‖complexBoundaryUnit‖ = 1 := by
  rw [complexBoundaryUnit, Complexification.norm_ofReal, stateSpace_norm_eq]; simp
theorem complexBoundaryUnit_ne_zero : complexBoundaryUnit ≠ 0 := fun h ↦ by
  linarith [norm_complexBoundaryUnit, show ‖complexBoundaryUnit‖ = 0 by rw [h, norm_zero]]
/-- Continuous `ℂ`-linear boundary embedding `α ↦ (α, 0)` into `ComplexStateSpace`. -/
@[expose] noncomputable def complexBoundaryCLM : ℂ →L[ℂ] ComplexStateSpace :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) complexBoundaryUnit
@[simp] theorem complexBoundaryCLM_apply (α : ℂ) :
    complexBoundaryCLM α = α • complexBoundaryUnit := rfl
/-- Continuous `ℂ`-linear extraction `(α, ψ) ↦ α` of the boundary scalar coordinate. -/
noncomputable def complexScalarCLM : ComplexStateSpace →L[ℂ] ℂ :=
  Complexification.complexifyDual (WithLp.fstL 1 ℝ ℝ (Lp ℝ 1 halfLineMeasure))
theorem complexScalarCLM_apply (w : ComplexStateSpace) :
    complexScalarCLM w = ⟨w.re.fst, w.im.fst⟩ := Complexification.complexifyDual_apply _ w
@[simp] theorem complexScalarCLM_boundaryUnit : complexScalarCLM complexBoundaryUnit = 1 := by
  apply Complex.ext <;> simp [complexScalarCLM_apply]
/-- Pointwise complex age-density representative `s ↦ w.re.snd s + i w.im.snd s`. -/
@[expose] noncomputable def complexDensity (w : ComplexStateSpace) (s : ℝ) : ℂ :=
  (w.re.snd s : ℂ) + I * (w.im.snd s : ℂ)
@[simp] theorem complexDensity_re (w : ComplexStateSpace) (s : ℝ) :
    (complexDensity w s).re = w.re.snd s := by simp [complexDensity]
@[simp] theorem complexDensity_im (w : ComplexStateSpace) (s : ℝ) :
    (complexDensity w s).im = w.im.snd s := by simp [complexDensity]
private noncomputable abbrev cScal := complexScalarCLM
private noncomputable abbrev cDens := complexDensity
private lemma lp_int (f : Lp ℝ 1 μhl) : Integrable f μhl := memLp_one_iff_integrable.mp (Lp.memLp f)
private lemma int_dens (w : Xc) : IntegrableOn (cDens w) (Ioi 0) volume :=
  (lp_int w.re.snd).ofReal.add ((lp_int w.im.snd).ofReal.const_mul I)
private lemma intIoc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Integrable f μhl)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((show IntegrableOn f (Ioi (0 : ℝ)) volume from hf).mono_set fun _ h ↦ ha.trans_lt h.1)
private lemma lp_norm (f : Lp ℝ 1 μhl) : ‖f‖ = ∫ s, |f s| ∂μhl := by
  have hi := lp_int f; rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  simpa [Real.norm_eq_abs] using (integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable).symm
private lemma lp_lin (a b : ℝ) (f g : Lp ℝ 1 μhl) :
    ((a • f + b • g : Lp ℝ 1 μhl) : ℝ → ℝ) =ᵐ[μhl] fun t ↦ a * f t + b * g t := by
  filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g] with
    t h1 h2 h3; rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply]; rfl
private lemma dens_add (w₁ w₂ : Xc) : cDens (w₁ + w₂) =ᵐ[μhl] fun s ↦ cDens w₁ s + cDens w₂ s := by
  filter_upwards [Lp.coeFn_add w₁.re.snd w₂.re.snd, Lp.coeFn_add w₁.im.snd w₂.im.snd] with s hr hi
  change ((w₁.re.snd + w₂.re.snd : Lp ℝ 1 μhl) s : ℂ) +
    I * ((w₁.im.snd + w₂.im.snd : Lp ℝ 1 μhl) s : ℂ) = _
  rw [hr, hi, Pi.add_apply, Pi.add_apply]; dsimp [cDens, complexDensity]; push_cast; ring
private lemma dens_smul (c : ℂ) (w : Xc) : cDens (c • w) =ᵐ[μhl] fun s ↦ c * cDens w s := by
  filter_upwards [lp_lin c.re (-c.im) w.re.snd w.im.snd, lp_lin c.im c.re w.re.snd w.im.snd] with
    s hr hi
  have hre : (c • w).re.snd s = c.re * w.re.snd s - c.im * w.im.snd s := by
    change (c.re • w.re.snd - c.im • w.im.snd : Lp ℝ 1 μhl) s = _
    rw [sub_eq_add_neg, ← neg_smul, hr]; ring
  apply Complex.ext; · rw [cDens, complexDensity_re, hre]; simp [Complex.mul_re]
  · rw [cDens, complexDensity_im, show (c • w).im.snd s = _ from hi]; simp [Complex.mul_im]; ring
theorem isOpen_spectralHalfPlane (m : ℝ) : IsOpen (spectralHalfPlane m) :=
  spectralHalfPlane_def m ▸ (isOpen_Ioi (a := -m)).preimage Complex.continuous_re
theorem convex_spectralHalfPlane (m : ℝ) : Convex ℝ (spectralHalfPlane m) :=
  spectralHalfPlane_def m ▸ (convex_Ioi (-m)).linear_preimage Complex.reCLM.toLinearMap
/-! ### 2. Explicit resolvent of `A` on `Ω = {Re λ > -m}` and resolvent analyticity -/
private noncomputable abbrev expNeg (m : ℝ) (z : ℂ) (t : ℝ) :=
  Complex.exp (-((z + (m : ℂ)) * (t : ℂ)))
/-- Pointwise Volterra profile for the resolvent of `A` at `z`, extended by `0` on `(-∞, 0)`. -/
noncomputable def ageResolventProfile (m : ℝ) (z : ℂ) (α : ℂ) (ψ : ℝ → ℂ) (a : ℝ) : ℂ :=
  if 0 ≤ a then Complex.exp (-((z + (m : ℂ)) * (a : ℂ))) * α +
    ∫ s in (0 : ℝ)..a, Complex.exp (-((z + (m : ℂ)) * ((a - s : ℝ) : ℂ))) * ψ s else 0
theorem ageResolventProfile_of_nonneg (m : ℝ) (z : ℂ) (α : ℂ) (ψ : ℝ → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ageResolventProfile m z α ψ a = Complex.exp (-((z + (m : ℂ)) * (a : ℂ))) * α +
      ∫ s in (0 : ℝ)..a, Complex.exp (-((z + (m : ℂ)) * ((a - s : ℝ) : ℂ))) * ψ s := by
  simp [ageResolventProfile, ha]
@[simp] theorem ageResolventProfile_zero (m : ℝ) (z : ℂ) (α : ℂ) (ψ : ℝ → ℂ) :
    ageResolventProfile m z α ψ 0 = α := by simp [ageResolventProfile]
private noncomputable abbrev rProf := ageResolventProfile
private lemma prof_fac (m : ℝ) (z : ℂ) (α : ℂ) (ψ : ℝ → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    rProf m z α ψ a =
      expNeg m z a * (α + ∫ s in (0 : ℝ)..a, Complex.exp ((z + (m : ℂ)) * (s : ℂ)) * ψ s) := by
  rw [rProf, ageResolventProfile_of_nonneg m z α ψ ha, mul_add,
    ← intervalIntegral.integral_const_mul]
  congr 2; ext s; rw [expNeg, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
private lemma int_exp {σ : ℝ} (hσ : 0 < σ) : ∫ t in Ioi (0 : ℝ), Real.exp (-σ * t) = σ⁻¹ := by
  rw [integral_exp_mul_Ioi (a := -σ) (by linarith) 0]; simp [div_eq_inv_mul]
private lemma int_prof {m : ℝ} {z : ℂ} (hz : z ∈ Ω m) (α : ℂ) {ψ : ℝ → ℂ}
    (hψ : IntegrableOn ψ (Ioi 0) volume) : Integrable (rProf m z α ψ) μhl ∧
      ∫ a, ‖rProf m z α ψ a‖ ∂μhl ≤ (z.re + m)⁻¹ * (‖α‖ + ∫ s, ‖ψ s‖ ∂μhl) := by
  set σ : ℝ := z.re + m; have hσ : 0 < σ := by simp [σ, Ω] at hz ⊢; linarith
  let f := (Ioi (0 : ℝ)).indicator ψ; let g := (Ioi (0 : ℝ)).indicator (expNeg m z)
  have hexp1 : IntegrableOn (expNeg m z) (Ioi 0) volume := by
    rw [show expNeg m z = fun t : ℝ ↦ Complex.exp ((-(z + (m : ℂ))) * (t : ℂ)) by
      ext t; dsimp only [expNeg]; congr 1; ring]
    exact integrableOn_exp_mul_complex_Ioi (by simp [Ω] at hz ⊢; linarith) 0
  have hp := ((integrable_indicator_iff measurableSet_Ioi).mpr hψ).convolution_integrand
    (ContinuousLinearMap.mul ℂ ℂ) ((integrable_indicator_iff measurableSet_Ioi).mpr hexp1)
  have hEn (t : ℝ) : ‖expNeg m z t‖ = Real.exp (-σ * t) := by
    rw [expNeg, Complex.norm_exp]; congr 1; simp [σ]; ring
  have hconv {a : ℝ} (ha : 0 < a) : (∫ s in (0 : ℝ)..a, expNeg m z (a - s) * ψ s) =
      ∫ s, f s * g (a - s) := by
    rw [integral_of_le ha.le, ← restrict_Ioo_eq_restrict_Ioc, ← MeasureTheory.integral_indicator
      measurableSet_Ioo]; congr 1; ext s
    by_cases h1 : 0 < s <;> by_cases h2 : s < a <;> simp [f, g, sub_pos, h1, h2, mul_comm]
  have hvi : Integrable (fun a ↦ ∫ s in (0 : ℝ)..a, expNeg m z (a - s) * ψ s) μhl :=
    hp.integral_prod_left.integrableOn.congr_fun_ae (aeIoi.mono fun _ ha ↦ (hconv ha).symm)
  have hec : Integrable (fun a : ℝ ↦ expNeg m z a * α) μhl := hexp1.mul_const α
  have hsi := (hec.add hvi).congr (aeIoi.mono fun _ ha ↦
    (ageResolventProfile_of_nonneg m z α ψ ha.le).symm)
  have hfub : ∫ a, ‖∫ s in (0 : ℝ)..a, expNeg m z (a - s) * ψ s‖ ∂μhl ≤ σ⁻¹ * ∫ s, ‖ψ s‖ ∂μhl :=
    ((MeasureTheory.integral_congr_ae (aeIoi.mono fun _ ha ↦ congrArg norm (hconv ha))).le.trans
      ((setIntegral_le_integral hp.integral_prod_left.norm (Eventually.of_forall fun _ ↦
        norm_nonneg _)).trans (integral_mono hp.integral_prod_left.norm hp.norm.integral_prod_left
          fun _ ↦ MeasureTheory.norm_integral_le_integral_norm _))).trans
      (((by simpa only [ContinuousLinearMap.mul_apply', norm_mul] using
          (integral_prod _ hp.norm).symm.trans (integral_prod_symm _ hp.norm) :
          _ = ∫ s, ∫ a, ‖f s‖ * ‖g (a - s)‖)).le.trans_eq (by
        simp_rw [MeasureTheory.integral_const_mul, integral_sub_right_eq_self (‖g ·‖), g,
          norm_indicator_eq_indicator_norm, MeasureTheory.integral_indicator measurableSet_Ioi,
          hEn, int_exp hσ, MeasureTheory.integral_mul_const, f,
          norm_indicator_eq_indicator_norm, MeasureTheory.integral_indicator measurableSet_Ioi,
          μhl, halfLineMeasure_eq, mul_comm]))
  refine ⟨hsi, (le_trans (by
    rw [← MeasureTheory.integral_add hec.norm hvi.norm]
    exact integral_mono_ae hsi.norm (hec.norm.add hvi.norm) (aeIoi.mono fun a ha ↦ by
      dsimp only [rProf]; rw [ageResolventProfile_of_nonneg m z α ψ ha.le]; exact norm_add_le _ _))
    (add_le_add (by simp_rw [μhl, halfLineMeasure_eq, norm_mul, hEn,
      MeasureTheory.integral_mul_const, int_exp hσ]; rfl) hfub)).trans_eq (by ring)⟩
private noncomputable def profDeriv (m : ℝ) (z : ℂ) (α : ℂ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  (Ioi 0).indicator fun t ↦ -(z + (m : ℂ)) * rProf m z α ψ t + ψ t
private lemma prof_prim {m : ℝ} {z : ℂ} (hz : z ∈ Ω m) (α : ℂ) {ψ : ℝ → ℂ}
    (hψ : IntegrableOn ψ (Ioi 0) volume) {b : ℝ} (hb : 0 ≤ b) :
    rProf m z α ψ b = α + ∫ t in (0 : ℝ)..b, profDeriv m z α ψ t := by
  rcases hb.eq_or_lt with rfl | hbpos; · simp [rProf]
  set μc : ℂ := z + (m : ℂ); let En (t : ℝ) := Complex.exp (-μc * t)
  let Ep (s : ℝ) := Complex.exp (μc * s); let G (t : ℝ) : ℂ := α + ∫ s in (0 : ℝ)..t, Ep s * ψ s
  have hi0b :=
    (intIoc hψ le_rfl hbpos.le).continuousOn_mul (by fun_prop : Continuous Ep).continuousOn
  have hEd (t : ℝ) : HasDerivAt En (-μc * En t) t := ((Complex.ofRealCLM.hasDerivAt
    (x := t)).const_mul (-μc)).cexp.congr_deriv (by simp [En, Complex.ofRealCLM_apply]; ring)
  have hEa := ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
    (by fun_prop) countable_empty (fun t _ ↦ hEd t)
    ((by fun_prop : Continuous fun t ↦ -μc * En t).intervalIntegrable 0 b)
  have hG_ac : AbsolutelyContinuousOnInterval G 0 b := (LipschitzWith.const α
    ).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hi0b.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hibp := hEa.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hG_ac
    (Eventually.of_forall fun t _ ↦ hEd t) (hi0b.ae_hasDerivAt_integral.mono fun t ht hm ↦
      (ht (uIoc_subset_uIcc hm) 0 left_mem_uIcc).const_add α)
  rw [integral_congr fun t _ ↦ (by dsimp [En, Ep]; rw [← mul_assoc, ← Complex.exp_add]; simp :
      En t * (Ep t * ψ t) = ψ t),
    integral_congr fun t ht ↦ (by
      rw [uIcc_of_le hbpos.le] at ht; rw [prof_fac m z α ψ ht.1]
      dsimp only [En, Ep, G, μc, expNeg]; rw [neg_mul (z + (m : ℂ)) (t : ℂ)]; ring :
      (-μc * En t) * G t = -μc * rProf m z α ψ t),
    (show En b * G b = rProf m z α ψ b by
      rw [prof_fac m z α ψ hbpos.le]; dsimp only [En, Ep, G, μc, expNeg]; rw [neg_mul]),
    (show En 0 * G 0 = α by simp [En, G])] at hibp
  rw [← (show (∫ t in (0 : ℝ)..b, (-μc * rProf m z α ψ t + ψ t)) =
      ∫ t in (0 : ℝ)..b, profDeriv m z α ψ t from integral_congr_ae (Eventually.of_forall fun t ht ↦
        by simp [profDeriv, μc, mem_Ioi.mpr (uIoc_of_le hbpos.le ▸ ht).1])),
    intervalIntegral.integral_add (intIoc ((int_prof hz α hψ).1.const_mul (-μc)) le_rfl hbpos.le)
      (intIoc hψ le_rfl hbpos.le)]; linear_combination -hibp
private noncomputable abbrev rpart (p : ℂ →L[ℝ] ℝ) (m : ℝ) (z : ℂ) (hz : z ∈ Ω m) (w : Xc) :
    AgeSobolev :=
  let α := cScal w; let ψ := cDens w; let φ := rProf m z α ψ; have hψ := int_dens w
  have hφi := (int_prof hz α hψ).1; have hg : Integrable (profDeriv m z α ψ) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr ((hφi.const_mul _).add hψ)
  ageSobolevOfFTC (f := fun x ↦ p (φ x)) (g := fun x ↦ p (-(z + (m : ℂ)) * φ x + ψ x))
    (p.continuous.comp_continuousOn ((continuous_const.add (continuous_primitive (fun _ _ ↦
      hg.intervalIntegrable) 0)).continuousOn.congr fun b hb ↦ prof_prim hz α hψ hb))
    (memLp_one_iff_integrable.mpr (p.integrable_comp hφi)) (memLp_one_iff_integrable.mpr
      (p.integrable_comp ((hφi.const_mul (-(z + (m : ℂ)))).add hψ))) fun a b ha hab ↦ by
      have hi : IntervalIntegrable (fun t ↦ -(z + (m : ℂ)) * φ t + ψ t) volume a b :=
        intIoc ((hφi.const_mul (-(z + (m : ℂ)))).add hψ) ha hab
      refine (map_sub p (φ b) (φ a)).symm.trans ((congrArg p ?_).trans (by
        simpa only [Function.comp_def] using (p.intervalIntegral_comp_comm hi).symm))
      dsimp only [φ, ψ]; rw [prof_prim hz α hψ (ha.trans hab), prof_prim hz α hψ ha,
        add_sub_add_left_eq_sub, integral_interval_sub_left hg.intervalIntegrable
          hg.intervalIntegrable]
      exact (integral_congr_ae (Eventually.of_forall fun t ht ↦ by
        rw [uIoc_of_le hab] at ht; simp [profDeriv, ψ, mem_Ioi.mpr (ha.trans_lt ht.1)])).symm
private lemma mem_gr_re (m : ℝ) (x w : StateSpace) : (x, w) ∈ (ageOperator m).graph ↔
    ∃ ψ : AgeSobolev, toState ψ = x ∧ w.fst = -aEval ψ 0 ∧
      ∀ᵐ a ∂μhl, w.snd a = -W1p.gradient ψ a - m * aEval ψ a := by
  have hlin (ψ : AgeSobolev) : ((-W1p.gradient ψ - m • W1p.value ψ : Lp ℝ 1 μhl) : ℝ → ℝ)
      =ᵐ[μhl] fun a ↦ -W1p.gradient ψ a - m * aEval ψ a := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ, ← neg_smul]; filter_upwards [lp_lin (-1) (-m)
      (W1p.gradient ψ) (W1p.value ψ), value_ae_eq_ageEval ψ] with a h1 h2; rw [h1, h2]; ring
  rw [(ageOperator m).mem_graph_iff]; refine ⟨fun ⟨d, h1, h2⟩ ↦ ?_, fun ⟨ψ, h1, hf, hs⟩ ↦ ?_⟩
  · subst h1 h2; let ψ := ageSobolevEquivDomain.symm d; have hA := (congrArg (ageOperator m)
      (ageSobolevEquivDomain.apply_symm_apply d)).symm.trans (ageOperator_apply_equiv m ψ)
    exact ⟨ψ, (ageSobolevToStateCLM_apply ψ).trans (ageSobolevEquivDomain_symm_coe d),
      by simp [hA], (hlin ψ).mono fun _ ha ↦ by simpa [hA] using ha⟩
  · subst h1; refine ⟨ageSobolevEquivDomain ψ, (coe_ageSobolevEquivDomain ψ).trans
      (ageSobolevToStateCLM_apply ψ).symm, ?_⟩
    rw [ageOperator_apply_equiv]; apply (WithLp.equiv 1 _).injective; ext : 1; · exact hf.symm
    exact Lp.ext (by filter_upwards [hlin ψ, hs] with _ h1 h2; exact h1.trans h2.symm)
private lemma mem_gr_age (m : ℝ) (q y : Xc) : (q, y) ∈ (complexAgeOperator m).graph ↔
    ∃ u v : AgeSobolev, q = ⟨toState u, toState v⟩ ∧
      cScal y = -((aEval u 0 : ℂ) + I * (aEval v 0 : ℂ)) ∧
      ∀ᵐ a ∂μhl, cDens y a = -((W1p.gradient u a : ℂ) + I * (W1p.gradient v a : ℂ)) -
        (m : ℂ) * ((aEval u a : ℂ) + I * (aEval v a : ℂ)) := by
  rw [(ageOperator m).mem_graph_complexify_iff, mem_gr_re, mem_gr_re]
  exact ⟨fun ⟨⟨u, hu, hfr, hsr⟩, ⟨v, hv, hfi, hsi⟩⟩ ↦ ⟨u, v, Complexification.ext hu.symm hv.symm,
    Complex.ext (by simp [cScal, complexScalarCLM_apply, hfr]) (by simp [cScal,
      complexScalarCLM_apply, hfi]), (hsr.and hsi).mono fun _ ⟨hr, hi⟩ ↦ Complex.ext
      (by simp [cDens, hr]) (by simp [cDens, hi])⟩,
    fun ⟨u, v, hq, hsc, hd⟩ ↦
      ⟨⟨u, congrArg Complexification.re hq.symm,
        by
          simpa [cScal, complexScalarCLM_apply] using congrArg Complex.re hsc,
        hd.mono fun _ ha ↦ by simpa [cDens] using congrArg Complex.re ha⟩,
       ⟨v, congrArg Complexification.im hq.symm,
        by
          simpa [cScal, complexScalarCLM_apply] using congrArg Complex.im hsc,
        hd.mono fun _ ha ↦ by simpa [cDens] using congrArg Complex.im ha⟩⟩⟩
private lemma zero_of_gr (m : ℝ) (z : ℂ) {q : Xc}
    (hq : (q, z • q) ∈ (complexAgeOperator m).graph) : q = 0 := by
  obtain ⟨u, v, hq_eq, hscal, hdens⟩ := (mem_gr_age m q (z • q)).mp hq
  let U (t : ℝ) : ℂ := (aEval u t : ℂ) + I * (aEval v t : ℂ)
  have hU0 : U 0 = 0 := neg_eq_zero.mp ((by apply Complex.ext <;>
    simp [hq_eq, toState, ageSobolevToStateCLM_apply, cScal, complexScalarCLM_apply] :
    cScal (z • q) = 0) ▸ hscal.symm)
  have hgae : ∀ᵐ t ∂μhl, (W1p.gradient u t : ℂ) + I * (W1p.gradient v t : ℂ) =
      -(z + (m : ℂ)) * U t := by
    filter_upwards [hdens, dens_smul z q, value_ae_eq_ageEval u, value_ae_eq_ageEval v] with
      t hd hsm hvu hvv; rw [hsm, show cDens q t = U t by simp [cDens, complexDensity, hq_eq,
      toState, ageSobolevToStateCLM_apply, hvu, hvv, U]] at hd; linear_combination hd
  have hgψ (ψ : AgeSobolev) := lp_int (W1p.gradient ψ)
  have hUa (T : ℝ) (hT : 0 ≤ T) : U T = 0 := norm_le_zero_iff.mp <| by
    have hle : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ 0 + ‖z + (m : ℂ)‖ * ∫ s in (0 : ℝ)..t, ‖U s‖ :=
      fun t ⟨ht0, _⟩ ↦ by
      have hftc (ψ : AgeSobolev) (h0 : aEval ψ 0 = 0) :
          (aEval ψ t : ℂ) = ∫ s in (0 : ℝ)..t, ((W1p.gradient ψ : ℝ → ℝ) s : ℂ) := by
        simpa [aEval, h0] using (congrArg Complex.ofRealCLM
          (ageEval_sub_eq_integral_gradient ψ le_rfl ht0)).trans
          (Complex.ofRealCLM.intervalIntegral_comp_comm (intIoc (hgψ ψ) le_rfl ht0)).symm
      rw [show U t = -(z + (m : ℂ)) * ∫ s in (0 : ℝ)..t, U s by
        symm; rw [← intervalIntegral.integral_const_mul, show (∫ s in (0 : ℝ)..t,
          -(z + (m : ℂ)) * U s) = ∫ s in (0 : ℝ)..t, (((W1p.gradient u : ℝ → ℝ) s : ℂ) +
            I * ((W1p.gradient v : ℝ → ℝ) s : ℂ)) from integral_congr_ae
          (((ae_restrict_iff' measurableSet_Ioi).mp hgae).mono fun s hs hm ↦
            (hs (uIoc_of_le ht0 ▸ hm).1).symm)]
        erw [intervalIntegral.integral_add (intIoc (hgψ u).ofReal le_rfl ht0)
            ((intIoc (hgψ v).ofReal le_rfl ht0).const_mul I), intervalIntegral.integral_const_mul,
          ← hftc u (by simpa [U] using congrArg Complex.re hU0),
          ← hftc v (by simpa [U] using congrArg Complex.im hU0)], norm_mul, norm_neg, zero_add]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm ht0) (norm_nonneg _)
    simpa using le_mul_exp_of_le_add_mul_integral (((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_ageEval u)).add (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_ageEval v)))).mono
      (fun _ (hx : _ ∈ Icc 0 T) ↦ hx.1)).norm (norm_nonneg _) hle T ⟨hT, le_rfl⟩
  have hzero (ψ : AgeSobolev) (h0 : ∀ t ≥ (0 : ℝ), aEval ψ t = 0) : ψ = 0 := W1p.ext_value <|
    Lp.ext <| by
      filter_upwards [value_ae_eq_ageEval ψ, Lp.coeFn_zero ℝ 1 μhl, aeIoi] with t ht h0t hp
      rw [ht, show ageEval ψ t = 0 from h0 t hp.le, ← W1p.valueL_apply, map_zero, h0t,
        Pi.zero_apply]
  rw [hq_eq, hzero u fun t ht ↦ by simpa [U] using congrArg Complex.re (hUa t ht),
    hzero v fun t ht ↦ by simpa [U] using congrArg Complex.im (hUa t ht), map_zero]; rfl
private noncomputable def rraw (m : ℝ) (z : ℂ) (hz : z ∈ Ω m) (w : Xc) : Xc :=
  ⟨toState (rpart Complex.reCLM m z hz w), toState (rpart Complex.imCLM m z hz w)⟩
private lemma rraw_sc (m : ℝ) (z : ℂ) (hz : z ∈ Ω m) (w : Xc) : cScal (rraw m z hz w) = 0 := by
  apply Complex.ext <;>
    simp [rraw, toState, ageSobolevToStateCLM_apply, cScal, complexScalarCLM_apply]
private lemma rraw_dens (m : ℝ) (z : ℂ) (hz : z ∈ Ω m) (w : Xc) :
    cDens (rraw m z hz w) =ᵐ[μhl] rProf m z (cScal w) (cDens w) := by
  have hr : (W1p.value (rpart Complex.reCLM m z hz w) : ℝ → ℝ) =ᵐ[μhl]
      fun x ↦ (rProf m z (cScal w) (cDens w) x).re :=
    value_ageSobolevOfFTC_ae _ _ _ _
  have hi : (W1p.value (rpart Complex.imCLM m z hz w) : ℝ → ℝ) =ᵐ[μhl]
      fun x ↦ (rProf m z (cScal w) (cDens w) x).im :=
    value_ageSobolevOfFTC_ae _ _ _ _
  filter_upwards [hr, hi] with _ hr hi; apply Complex.ext <;>
    [simpa [rraw, cDens, toState, ageSobolevToStateCLM_apply] using hr;
     simpa [rraw, cDens, toState, ageSobolevToStateCLM_apply] using hi]
private lemma rraw_gr (m : ℝ) {z : ℂ} (hz : z ∈ Ω m) (w : Xc) :
    (rraw m z hz w, z • rraw m z hz w - w) ∈ (complexAgeOperator m).graph := by
  let r := rraw m z hz w; rw [mem_gr_age]
  refine ⟨rpart Complex.reCLM m z hz w, rpart Complex.imCLM m z hz w, rfl, ?_, ?_⟩
  · rw [map_sub, map_smul, rraw_sc m z hz w, smul_zero, zero_sub, aEval,
      ageEval_ageSobolevOfFTC _ _ _ _ le_rfl, ageEval_ageSobolevOfFTC _ _ _ _ le_rfl,
      rProf, ageResolventProfile_zero]; apply Complex.ext <;> simp [cScal, complexScalarCLM_apply]
  · filter_upwards [dens_add (z • r) ((-1 : ℂ) • w), dens_smul z r, dens_smul (-1 : ℂ) w,
      rraw_dens m z hz w, gradient_ageSobolevOfFTC_ae _ _ _ _,
      gradient_ageSobolevOfFTC_ae _ _ _ _, aeIoi] with a hadd hsm1 hsm2 hd hr hi ha
    rw [show z • r - w = z • r + (-1 : ℂ) • w by rw [sub_eq_add_neg, neg_one_smul], hadd, hsm1,
      hsm2, hd, hr, hi, aEval, ageEval_ageSobolevOfFTC _ _ _ _ ha.le,
      ageEval_ageSobolevOfFTC _ _ _ _ ha.le]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, mul_comm I, Complex.re_add_im]; ring
private lemma rraw_eq {m : ℝ} {z : ℂ} (hz : z ∈ Ω m) {w q : Xc}
    (hq : (q, z • q - w) ∈ (complexAgeOperator m).graph) : rraw m z hz w = q :=
  sub_eq_zero.mp <| zero_of_gr m z <| by simpa only [Prod.sub_def, smul_sub,
    sub_sub_sub_cancel_right] using (complexAgeOperator m).graph.sub_mem (rraw_gr m hz w) hq
/-- Explicit continuous `ℂ`-linear Volterra resolvent operator `(z I - A_ℂ)⁻¹` on `Ω`. -/
noncomputable def ageResolventCLM (m : ℝ) (z : ℂ) (hz : z ∈ spectralHalfPlane m) :
    ComplexStateSpace →L[ℂ] ComplexStateSpace :=
  LinearMap.mkContinuous
    ({ toFun := rraw m z hz
       map_add' := fun w₁ w₂ ↦ rraw_eq hz <| by
         simpa only [Prod.add_def, smul_add, add_sub_add_comm] using
           (complexAgeOperator m).graph.add_mem (rraw_gr m hz w₁) (rraw_gr m hz w₂)
       map_smul' := fun c w ↦ rraw_eq hz <| by
         simpa only [Prod.smul_mk, smul_sub, smul_comm z c, RingHom.id_apply] using
           (complexAgeOperator m).graph.smul_mem c (rraw_gr m hz w) } :
      ComplexStateSpace →ₗ[ℂ] ComplexStateSpace) (4 * (z.re + m)⁻¹) fun w ↦ by
    let α := cScal w; let ψ := cDens w
    have hσ : 0 < z.re + m := by simp only [mem_spectralHalfPlane_iff] at hz; linarith
    obtain ⟨hφi, hφb⟩ := int_prof hz α (int_dens w)
    have hp (p : ℂ →L[ℝ] ℝ) (hle : ∀ c : ℂ, |p c| ≤ ‖c‖) :
        ‖toState (rpart p m z hz w)‖ ≤ ∫ a, ‖rProf m z α ψ a‖ ∂μhl := by
      rw [toState, ageSobolevToStateCLM_apply, stateSpace_norm_eq, WithLp.toLp_fst, abs_zero,
        zero_add, WithLp.toLp_snd, lp_norm]
      exact (MeasureTheory.integral_congr_ae ((value_ageSobolevOfFTC_ae _ _ _ _).mono fun _ ha ↦
        congrArg abs ha)).le.trans (integral_mono_ae (p.integrable_comp hφi).abs hφi.norm
          (Eventually.of_forall fun _ ↦ hle _))
    have hws : ‖α‖ + ∫ s, ‖ψ s‖ ∂μhl ≤ 2 * ‖w‖ := by
      have hr := lp_int w.re.snd; have hi := lp_int w.im.snd
      have hd : ∫ s, ‖ψ s‖ ∂μhl ≤ ‖w.re.snd‖ + ‖w.im.snd‖ := by
        rw [lp_norm, lp_norm, ← MeasureTheory.integral_add hr.abs hi.abs]
        exact integral_mono_ae (int_dens w).norm (hr.abs.add hi.abs) (Eventually.of_forall fun s ↦
          by simpa [ψ] using Complex.norm_le_abs_re_add_abs_im (ψ s))
      have hsc : ‖α‖ ≤ |w.re.fst| + |w.im.fst| := by
        rw [show α = complexScalarCLM w from rfl, complexScalarCLM_apply]
        exact Complex.norm_le_abs_re_add_abs_im _
      have h1 := Complexification.norm_re_le w; have h2 := Complexification.norm_im_le w
      rw [stateSpace_norm_eq] at h1 h2; linarith
    simp only [LinearMap.coe_mk]
    calc ‖rraw m z hz w‖ ≤ ‖(rraw m z hz w).re‖ + ‖(rraw m z hz w).im‖ :=
          Complexification.norm_le_norm_re_add_norm_im _
      _ ≤ 2 * ∫ a, ‖rProf m z α ψ a‖ ∂μhl := (add_le_add
          (hp Complex.reCLM Complex.abs_re_le_norm) (hp Complex.imCLM Complex.abs_im_le_norm)
          ).trans_eq (two_mul _).symm
      _ ≤ 2 * ((z.re + m)⁻¹ * (‖α‖ + ∫ s, ‖ψ s‖ ∂μhl)) := by gcongr
      _ ≤ 2 * ((z.re + m)⁻¹ * (2 * ‖w‖)) := by gcongr
      _ = 4 * (z.re + m)⁻¹ * ‖w‖ := by ring
@[simp] theorem complexScalarCLM_ageResolventCLM (m : ℝ) (z : ℂ) (hz : z ∈ spectralHalfPlane m)
    (w : ComplexStateSpace) : complexScalarCLM (ageResolventCLM m z hz w) = 0 := rraw_sc m z hz w
theorem complexDensity_ageResolventCLM_ae (m : ℝ) (z : ℂ) (hz : z ∈ spectralHalfPlane m)
    (w : ComplexStateSpace) : complexDensity (ageResolventCLM m z hz w) =ᵐ[halfLineMeasure]
      ageResolventProfile m z (complexScalarCLM w) (complexDensity w) := rraw_dens m z hz w
/-- `ageResolventCLM m z hz` is the two-sided bounded inverse of `z I - A_ℂ` on `Ω`. -/
theorem isResolventAt_complexAgeOperator (m : ℝ) {z : ℂ} (hz : z ∈ spectralHalfPlane m) :
    LinearPMap.IsResolventAt (complexAgeOperator m) z (ageResolventCLM m z hz) :=
  LinearPMap.isResolventAt_iff_forall_mem_graph.mpr
    ⟨rraw_gr m hz, fun ⟨_, _⟩ hp ↦ rraw_eq hz (by simpa only [sub_sub_cancel] using hp)⟩
theorem spectralHalfPlane_subset_resolventSet_ageOperator (m : ℝ) :
    spectralHalfPlane m ⊆ (complexAgeOperator m).resolventSet :=
  fun _ hz ↦ (isResolventAt_complexAgeOperator m hz).mem_resolventSet
theorem resolvent_complexAgeOperator_eq (m : ℝ) {z : ℂ} (hz : z ∈ spectralHalfPlane m) :
    (complexAgeOperator m).resolvent z = ageResolventCLM m z hz :=
  LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_complexAgeOperator m hz)
theorem analyticOnNhd_resolvent_complexAgeOperator (m : ℝ) :
    AnalyticOnNhd ℂ (complexAgeOperator m).resolvent (spectralHalfPlane m) :=
  (LinearPMap.analyticOnNhd_resolvent (complexAgeOperator m)).mono
    (spectralHalfPlane_subset_resolventSet_ageOperator m)
/-! ### 3. Spectrum and explicit resolvent of `B_ν` on `Ω` -/
private noncomputable abbrev rAge := ageResolventCLM
private noncomputable abbrev cBirth := complexLinearizedBirthCLM
private noncomputable abbrev cLin := complexLinearizedOperator
private noncomputable abbrev lapKer (m : ℝ) (b : ℝ → ℝ) (z : ℂ) (l : ℝ) : ℂ :=
  (b l : ℂ) * Complex.exp (-(((m : ℂ) + z) * (l : ℂ)))
private lemma lapKer_eq (m : ℝ) (b : ℝ → ℝ) (z : ℂ) (a : ℝ) :
    lapKer m b z a = (b a : ℂ) * expNeg m z a := by dsimp [lapKer, expNeg]; rw [add_comm (m : ℂ) z]
private lemma abs_le_top {b : ℝ → ℝ} (hb : MemLp b ⊤ μhl) :
    ∀ᵐ a ∂μhl, |b a| ≤ (eLpNorm b ⊤ μhl).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := b) (μ := μhl)] with a ha
  rw [← eLpNorm_exponent_top hb.aestronglyMeasurable] at ha
  simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.toReal_mono hb.eLpNorm_ne_top ha
private lemma int_b_mul {b : ℝ → ℝ} (hb : MemLp b ⊤ μhl) {φ : ℝ → ℂ} (hφ : Integrable φ μhl) :
    Integrable (fun a ↦ (b a : ℂ) * φ a) μhl := (hφ.norm.const_mul (eLpNorm b ⊤ μhl).toReal).mono'
  ((Complex.continuous_ofReal.comp_aestronglyMeasurable hb.aestronglyMeasurable).mul
    hφ.aestronglyMeasurable) ((abs_le_top hb).mono fun _ ha ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _))
private lemma int_lapKer {m : ℝ} {b : ℝ → ℝ} (hb : MemLp b ⊤ μhl) {z : ℂ} (hz : z ∈ Ω m) :
    Integrable (lapKer m b z) μhl := int_b_mul hb <| by
  change IntegrableOn _ (Ioi 0) volume; simpa only [neg_mul] using
    integrableOn_exp_mul_complex_Ioi (a := -((m : ℂ) + z)) (by simp [Ω] at hz ⊢; linarith) 0
private lemma mem_gr_vadd {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] (L : E →ₗ[𝕜] E)
    (A : E →ₗ.[𝕜] E) (x y : E) : (x, y) ∈ (L +ᵥ A).graph ↔ (x, y - L x) ∈ A.graph := by
  simp only [LinearPMap.mem_graph_iff]
  exact ⟨fun ⟨d, hx, hy⟩ ↦ ⟨⟨d.1, d.2⟩, hx, by dsimp at hx hy ⊢; rw [← hy, ← hx]; abel⟩,
    fun ⟨d, hx, hy⟩ ↦ ⟨⟨d.1, d.2⟩, hx, by dsimp at hx hy ⊢; rw [hy, ← hx]; abel⟩⟩
private lemma prof_unit (m : ℝ) (z : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    rProf m z (cScal u₀) (cDens u₀) a = expNeg m z a := by
  have hd0 : cDens u₀ =ᵐ[μhl] 0 := (Lp.coeFn_zero ℝ 1 μhl).mono fun s hs ↦ by
    dsimp only [u₀, cDens, complexDensity, Pi.zero_apply] at hs ⊢
    rw [complexBoundaryUnit_re, complexBoundaryUnit_im, WithLp.toLp_snd, WithLp.zero_snd, hs]; simp
  rw [u₀, cScal, complexScalarCLM_boundaryUnit, rProf, ageResolventProfile_of_nonneg _ _ _ _ ha,
    mul_one, (integral_congr_ae (((ae_restrict_iff' measurableSet_Ioi).mp hd0).mono fun s hs hm ↦
      by rw [uIoc_of_le ha] at hm; simp [hs hm.1])).trans integral_zero, add_zero]
private lemma res_u0_ne (m : ℝ) {z : ℂ} (hz : z ∈ Ω m) : rAge m z hz u₀ ≠ 0 := fun h0 ↦ by
  have h1 := (LinearPMap.isResolventAt_iff_forall_mem_graph.mp
    (isResolventAt_complexAgeOperator m hz)).1 u₀
  rw [show rAge m z hz u₀ = 0 from h0, smul_zero, zero_sub] at h1
  exact complexBoundaryUnit_ne_zero <| neg_eq_zero.mp <|
    (complexAgeOperator m).mem_graph_snd_inj h1 (complexAgeOperator m).graph.zero_mem rfl
theorem complexLinearizedBirthCLM_apply (b : ℝ → ℝ) (hb : MemLp b ⊤ halfLineMeasure)
    (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν : ℝ) (w : ComplexStateSpace) :
    complexLinearizedBirthCLM b hb f wBar ν w = ((partialW f ν (wBar ν) : ℂ) *
      ∫ a in Ioi (0 : ℝ), (b a : ℂ) * complexDensity w a) • complexBoundaryUnit := by
  have hi := int_b_mul hb (int_dens w); set I_w : ℂ := ∫ a, (b a : ℂ) * cDens w a ∂μhl
  have hre : I_w.re = birthIntegral b w.re.snd := by simpa [I_w, μhl, cDens, birthIntegral_def,
    Complex.mul_re] using (Complex.reCLM.integral_comp_comm hi).symm
  have him : I_w.im = birthIntegral b w.im.snd := by simpa [I_w, μhl, cDens, birthIntegral_def,
    Complex.mul_im] using (Complex.imCLM.integral_comp_comm hi).symm
  change cBirth b hb f wBar ν w = ((partialW f ν (wBar ν) : ℂ) * I_w) • u₀
  apply Complexification.ext <;> apply (WithLp.equiv 1 _).injective <;> ext : 1 <;>
    simp [u₀, hre, him]
/-- Boundary scalar `α_1` in the resolvent profile of `(B_ν)_ℂ`, with `+` before the Volterra
term from `(1 - K)⁻¹ = 1 + Δ⁻¹ K`. -/
@[expose] noncomputable def linearizedResolventAlpha1 (m : ℝ) (b : ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (wBar : ℝ → ℝ) (ν : ℝ) (z : ℂ) (α : ℂ) (ψ : ℝ → ℂ) : ℂ :=
  (charFun m b f wBar ν z)⁻¹ * (α + (partialW f ν (wBar ν) : ℂ) * ∫ a in Ioi (0 : ℝ), (b a : ℂ) *
    ∫ s in (0 : ℝ)..a, Complex.exp (-((z + (m : ℂ)) * ((a - s : ℝ) : ℂ))) * ψ s)
section LinearizedResolvent
variable (m : ℝ) (b : ℝ → ℝ) (hb : MemLp b ⊤ halfLineMeasure) (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν : ℝ)
private lemma lin_vadd :
    cLin m b hb f wBar ν = (cBirth b hb f wBar ν).toLinearMap +ᵥ complexAgeOperator m := by
  apply LinearPMap.eq_of_eq_graph; ext ⟨x, y⟩
  change (x, y) ∈ ((linearizedBirthCLM b hb f wBar ν).toLinearMap +ᵥ ageOperator m).complexify.graph
    ↔ (x, y) ∈ ((cBirth b hb f wBar ν).toLinearMap +ᵥ complexAgeOperator m).graph
  rw [LinearPMap.mem_graph_complexify_iff, mem_gr_vadd, mem_gr_vadd, mem_gr_vadd,
    LinearPMap.mem_graph_complexify_iff]; simp
theorem complexLinearizedBirthCLM_ageResolvent_boundaryUnit {z : ℂ} (hz : z ∈ spectralHalfPlane m) :
    complexLinearizedBirthCLM b hb f wBar ν (ageResolventCLM m z hz complexBoundaryUnit) =
      (1 - charFun m b f wBar ν z) • complexBoundaryUnit := by
  rw [complexLinearizedBirthCLM_apply, charFun_def, sub_sub_cancel]; congr 2
  refine MeasureTheory.integral_congr_ae ?_; filter_upwards
    [complexDensity_ageResolventCLM_ae m z hz u₀, aeIoi] with a ha hp
  rw [ha, ← rProf, prof_unit m z hp.le, ← lapKer_eq]
private lemma isRes_lin {z : ℂ} (hz : z ∈ Ω m) (hΔ : charFun m b f wBar ν z ≠ 0) :
    LinearPMap.IsResolventAt (cLin m b hb f wBar ν) z (rAge m z hz + (charFun m b f wBar ν z)⁻¹ •
      ((rAge m z hz).comp ((cBirth b hb f wBar ν).comp (rAge m z hz)))) := by
  set L_B := cBirth b hb f wBar ν; set R_A := rAge m z hz; set Δ := charFun m b f wBar ν z
  set K : Xc →L[ℂ] Xc := L_B * R_A
  have hR : (complexAgeOperator m).resolvent z = R_A := resolvent_complexAgeOperator_eq m hz
  have hK2 (w : Xc) : K (K w) = (1 - Δ) • K w := by
    change L_B (R_A (L_B (R_A w))) = (1 - Δ) • (L_B (R_A w)); dsimp only [L_B, R_A, cBirth, rAge]
    rw [complexLinearizedBirthCLM_apply b hb f wBar ν (ageResolventCLM m z hz w), map_smul,
      map_smul, complexLinearizedBirthCLM_ageResolvent_boundaryUnit, smul_comm]
  have hc : Δ⁻¹ * (1 - Δ) = Δ⁻¹ - 1 := by field_simp [hΔ]
  let u : (Xc →L[ℂ] Xc)ˣ := ⟨1 - K, 1 + Δ⁻¹ • K, ContinuousLinearMap.ext fun w ↦ by
      change (w + Δ⁻¹ • K w) - K (w + Δ⁻¹ • K w) = w
      rw [map_add, map_smul, hK2 w, smul_smul, hc, sub_smul, one_smul]; abel,
    ContinuousLinearMap.ext fun w ↦ by
      change (w - K w) + Δ⁻¹ • K (w - K w) = w
      rw [map_sub, hK2 w, smul_sub, smul_smul, hc, sub_smul, one_smul]; abel⟩
  have hr := ContinuousLinearMap.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent L_B
    (spectralHalfPlane_subset_resolventSet_ageOperator m hz) (hR ▸ u.isUnit)
  rw [← lin_vadd, hR,
    show Ring.inverse (1 - L_B * R_A) = 1 + Δ⁻¹ • K from Ring.inverse_unit u] at hr
  refine (ContinuousLinearMap.ext fun w ↦ ?_ : R_A * (1 + Δ⁻¹ • K) =
    R_A + Δ⁻¹ • (R_A.comp (L_B.comp R_A))) ▸ hr
  change R_A (w + Δ⁻¹ • (L_B (R_A w))) = R_A w + Δ⁻¹ • R_A (L_B (R_A w)); rw [map_add, map_smul]
private lemma eig_of_zero {z : ℂ} (hz : z ∈ Ω m) (hΔ : charFun m b f wBar ν z = 0) :
    ∃ v : (cLin m b hb f wBar ν).domain,
      (v : Xc) ≠ 0 ∧ cLin m b hb f wBar ν v = z • (v : Xc) := by
  have hB : (cBirth b hb f wBar ν).toLinearMap (rAge m z hz u₀) = u₀ := by
    simpa [u₀, cBirth, rAge, hΔ] using
      complexLinearizedBirthCLM_ageResolvent_boundaryUnit m b hb f wBar ν hz
  obtain ⟨v, hv, hBv⟩ := (cLin m b hb f wBar ν).mem_graph_iff.mp <| by
    rw [lin_vadd, mem_gr_vadd, hB]
    exact (LinearPMap.isResolventAt_iff_forall_mem_graph.mp
      (isResolventAt_complexAgeOperator m hz)).1 u₀
  exact ⟨v, hv.symm ▸ res_u0_ne m hz, hv.symm ▸ hBv⟩
theorem mem_resolventSet_complexLinearizedOperator_iff {z : ℂ} (hz : z ∈ spectralHalfPlane m) :
    z ∈ (complexLinearizedOperator m b hb f wBar ν).resolventSet ↔ charFun m b f wBar ν z ≠ 0 :=
  ⟨fun hr hΔ ↦ let ⟨v, hv0, he⟩ := eig_of_zero m b hb f wBar ν hz hΔ
    hv0 (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hr v he)),
   fun hΔ ↦ (isRes_lin m b hb f wBar ν hz hΔ).mem_resolventSet⟩
theorem mem_spectrum_complexLinearizedOperator_iff {z : ℂ} (hz : z ∈ spectralHalfPlane m) :
    z ∈ (complexLinearizedOperator m b hb f wBar ν).spectrum ↔ charFun m b f wBar ν z = 0 := by
  rw [LinearPMap.mem_spectrum_iff,
    mem_resolventSet_complexLinearizedOperator_iff m b hb f wBar ν hz, not_not]
/-- Explicit rank-one resolvent identity for `(B_ν)_ℂ` on `spectralHalfPlane m`. -/
theorem resolvent_complexLinearizedOperator_eq {z : ℂ} (hz : z ∈ spectralHalfPlane m)
    (hΔ : charFun m b f wBar ν z ≠ 0) : (complexLinearizedOperator m b hb f wBar ν).resolvent z =
      ageResolventCLM m z hz + (charFun m b f wBar ν z)⁻¹ • ((ageResolventCLM m z hz).comp
        ((complexLinearizedBirthCLM b hb f wBar ν).comp (ageResolventCLM m z hz))) :=
  LinearPMap.resolvent_eq_of_isResolventAt (isRes_lin m b hb f wBar ν hz hΔ)
theorem resolvent_complexLinearizedOperator_density_ae {z : ℂ} (hz : z ∈ spectralHalfPlane m)
    (hΔ : charFun m b f wBar ν z ≠ 0) (w : ComplexStateSpace) :
    complexScalarCLM ((complexLinearizedOperator m b hb f wBar ν).resolvent z w) = 0 ∧
      complexDensity ((complexLinearizedOperator m b hb f wBar ν).resolvent z w) =ᵐ[halfLineMeasure]
        ageResolventProfile m z (linearizedResolventAlpha1 m b f wBar ν z (complexScalarCLM w)
          (complexDensity w)) (complexDensity w) := by
  rw [resolvent_complexLinearizedOperator_eq m b hb f wBar ν hz hΔ]
  set α := cScal w; set ψ := cDens w; set R_A := rAge m z hz; let Δ := charFun m b f wBar ν z
  let V (a : ℝ) := ∫ s in (0 : ℝ)..a, expNeg m z (a - s) * ψ s
  set c : ℂ := (partialW f ν (wBar ν) : ℂ) * ∫ a in Ioi (0 : ℝ), (b a : ℂ) * cDens (R_A w) a
  have hei : Integrable (fun a : ℝ ↦ (b a : ℂ) * (expNeg m z a * α)) μhl :=
    ((int_lapKer hb hz).mul_const α).congr (Eventually.of_forall fun _ ↦ by
      dsimp; rw [lapKer_eq, mul_assoc])
  have h1 : (∫ a in Ioi (0 : ℝ), (b a : ℂ) * cDens (R_A w) a) =
      (∫ a in Ioi (0 : ℝ), lapKer m b z a) * α + ∫ a in Ioi (0 : ℝ), (b a : ℂ) * V a := by
    change (∫ a, (b a : ℂ) * cDens (R_A w) a ∂μhl) = _; dsimp only [cDens, R_A, rAge]
    rw [MeasureTheory.integral_congr_ae (by
      filter_upwards [complexDensity_ageResolventCLM_ae m z hz w, aeIoi] with a hd ha
      rw [hd, ageResolventProfile_of_nonneg m z α ψ ha.le, mul_add]),
      MeasureTheory.integral_add hei (((int_b_mul hb (int_prof hz α (int_dens w)).1).sub hei).congr
        (aeIoi.mono fun a ha ↦ by rw [Pi.sub_apply, rProf, ageResolventProfile_of_nonneg m z α ψ
          ha.le, mul_add, add_sub_cancel_left]))]; congr 1
    simp_rw [← mul_assoc, ← lapKer_eq]; exact MeasureTheory.integral_mul_const α _
  have hc_eq : Δ⁻¹ * c + α = linearizedResolventAlpha1 m b f wBar ν z α ψ := by
    dsimp only [Δ, c, V, linearizedResolventAlpha1, lapKer, expNeg] at h1 ⊢
    have hΔ' := hΔ; rw [charFun_def] at hΔ' ⊢; rw [h1]; field_simp [hΔ']; ring
  refine ⟨by simp, ?_⟩
  change cDens (R_A w + Δ⁻¹ • R_A (cBirth b hb f wBar ν (R_A w))) =ᵐ[μhl] _
  rw [complexLinearizedBirthCLM_apply b hb f wBar ν (R_A w), map_smul, smul_smul]
  filter_upwards [dens_add (R_A w) ((Δ⁻¹ * c) • R_A u₀), dens_smul (Δ⁻¹ * c) (R_A u₀),
    complexDensity_ageResolventCLM_ae m z hz w, complexDensity_ageResolventCLM_ae m z hz u₀,
    aeIoi] with a hadd hsm hdw hdu ha
  rw [hadd, hsm]; dsimp only [cDens, R_A, rAge]; rw [hdw, hdu, ← rProf, prof_unit m z ha.le, rProf,
    ageResolventProfile_of_nonneg _ _ _ _ ha.le, ageResolventProfile_of_nonneg _ _ _ _ ha.le,
    ← hc_eq]; dsimp only [expNeg]; ring
end LinearizedResolvent
/-! ### 4. Analyticity of `Δ(ν, ·)`, isolated eigenvalues, and poles of the resolvent -/
private noncomputable def charLap (m : ℝ) (b : ℝ → ℝ) (z : ℂ) := ∫ l in Ioi (0 : ℝ), lapKer m b z l
private lemma hasDeriv_lap {m : ℝ} {b : ℝ → ℝ} (hb : MemLp b ⊤ μhl) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω m) :
    HasDerivAt (charLap m b) (∫ l in Ioi (0 : ℝ), -(l : ℂ) * lapKer m b z₀ l) z₀ := by
  let δ : ℝ := (z₀.re + m) / 2; let M : ℝ := (eLpNorm b ⊤ μhl).toReal
  let F' (z : ℂ) (l : ℝ) : ℂ := -(l : ℂ) * lapKer m b z l
  have hδe : δ = (z₀.re + m) / 2 := rfl; have hδ : 0 < δ := by simp [δ, Ω] at hz₀ ⊢; linarith
  have hme (z : ℂ) : AEStronglyMeasurable (fun l : ℝ ↦ Complex.exp (-(((m : ℂ) + z) * l))) μhl :=
    (by fun_prop : Continuous fun l : ℝ ↦ Complex.exp (-(((m : ℂ) + z) * l))).aestronglyMeasurable
  have hmb := Complex.continuous_ofReal.comp_aestronglyMeasurable hb.aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := lapKer m b) (F' := F')
    (s := Metric.ball z₀ δ) (Metric.ball_mem_nhds z₀ hδ) (Eventually.of_forall fun z ↦
      hmb.mul (hme z)) (int_lapKer hb hz₀) (Complex.continuous_ofReal.aestronglyMeasurable.neg.mul
        (hmb.mul (hme z₀))) ?_ ((integrableOn_exp_mul_Ioi (a := -(δ / 2)) (by linarith) 0
      ).const_mul (M * (2 / δ))) ?_).2
  · filter_upwards [abs_le_top hb, aeIoi] with l hbl hl z hz
    have hre : δ ≤ z.re + m := by
      have h1 := (Complex.abs_re_le_norm (z - z₀)).trans_lt (mem_ball_iff_norm.mp hz)
      simp only [Complex.sub_re] at h1; linarith [(abs_lt.mp h1).1, hδe]
    have hll : l ≤ (2 / δ) * Real.exp ((δ / 2) * l) := by
      have h2 := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((δ / 2) * l)] :
        (δ / 2) * l ≤ Real.exp ((δ / 2) * l)) (by positivity : 0 ≤ 2 / δ)
      rwa [show (2 / δ) * ((δ / 2) * l) = l by field_simp] at h2
    have hen : ‖Complex.exp (-(((m : ℂ) + z) * l))‖ ≤ Real.exp (-δ * l) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr; simp; nlinarith [hl.le]
    calc ‖F' z l‖ = l * (|b l| * ‖Complex.exp (-(((m : ℂ) + z) * l))‖) := by
          simp [F', lapKer, abs_of_pos hl]
      _ ≤ ((2 / δ) * Real.exp ((δ / 2) * l)) * (M * Real.exp (-δ * l)) := by
          have := (abs_nonneg _).trans hbl; gcongr
      _ = M * (2 / δ) * Real.exp (-(δ / 2) * l) := by
          rw [show (2 / δ) * Real.exp ((δ / 2) * l) * (M * Real.exp (-δ * l)) = M * (2 / δ) *
            (Real.exp ((δ / 2) * l) * Real.exp (-δ * l)) by ring, ← Real.exp_add]; congr 2; ring
  · filter_upwards [aeIoi] with l _ z _; exact ((((((hasDerivAt_id z).const_add
      (m : ℂ)).mul_const (l : ℂ)).neg.cexp).const_mul (b l : ℂ)).congr_deriv
      (by dsimp [F', lapKer]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
section CharFunDeriv
variable {m : ℝ} {b : ℝ → ℝ} (hb : MemLp b ⊤ halfLineMeasure) (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ)
  (ν : ℝ) {z : ℂ} (hz : z ∈ spectralHalfPlane m)
include hb hz
theorem hasDerivAt_charFun : HasDerivAt (charFun m b f wBar ν) ((partialW f ν (wBar ν) : ℂ) *
    ∫ l in Ioi (0 : ℝ), (b l : ℂ) * (l : ℂ) * Complex.exp (-(((m : ℂ) + z) * (l : ℂ)))) z := by
  have hd := ((hasDeriv_lap hb hz).const_mul (partialW f ν (wBar ν) : ℂ)).const_sub 1
  rw [show (∫ l in Ioi (0 : ℝ), -(l : ℂ) * lapKer m b z l) = -∫ l in Ioi (0 : ℝ), (b l : ℂ) *
    (l : ℂ) * Complex.exp (-(((m : ℂ) + z) * (l : ℂ))) by
      rw [← MeasureTheory.integral_neg]; congr 1; ext l; dsimp only [lapKer]; ring,
    mul_neg, neg_neg] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by rw [charFun_def]; rfl)
theorem deriv_charFun_eq : deriv (charFun m b f wBar ν) z = (partialW f ν (wBar ν) : ℂ) *
    ∫ l in Ioi (0 : ℝ), (b l : ℂ) * (l : ℂ) * Complex.exp (-(((m : ℂ) + z) * (l : ℂ))) :=
  (hasDerivAt_charFun hb f wBar ν hz).deriv
theorem deriv_charFun_ne_zero_iff : deriv (charFun m b f wBar ν) z ≠ 0 ↔
    (partialW f ν (wBar ν) : ℂ) * (∫ l in Ioi (0 : ℝ), (b l : ℂ) * (l : ℂ) *
      Complex.exp (-(((m : ℂ) + z) * (l : ℂ)))) ≠ 0 := by rw [deriv_charFun_eq hb f wBar ν hz]
end CharFunDeriv
/-- Point-spectrum eigenvalue predicate on `ComplexStateSpace`. -/
@[expose] def IsEigenvalue (T : ComplexStateSpace →ₗ.[ℂ] ComplexStateSpace) (z : ℂ) : Prop :=
  ∃ v : T.domain, (v : ComplexStateSpace) ≠ 0 ∧ T v = z • (v : ComplexStateSpace)
/-- Isolated point of the spectrum of an unbounded operator on `ComplexStateSpace`. -/
@[expose] def IsIsolatedSpectralPoint (T : ComplexStateSpace →ₗ.[ℂ] ComplexStateSpace) (z : ℂ) :
    Prop := z ∈ T.spectrum ∧ ∀ᶠ w in 𝓝[≠] z, w ∈ T.resolventSet
/-- Pole of exact order `k ≥ 1` of `w ↦ T.resolvent w` at `z`. -/
@[expose] def IsResolventPoleOfOrder (T : ComplexStateSpace →ₗ.[ℂ] ComplexStateSpace) (z : ℂ)
    (k : ℕ) : Prop := 1 ≤ k ∧ ∃ H : ℂ → ComplexStateSpace →L[ℂ] ComplexStateSpace,
  AnalyticAt ℂ H z ∧ H z ≠ 0 ∧ ∀ᶠ w in 𝓝[≠] z, w ∈ T.resolventSet ∧
    (w - z) ^ k • T.resolvent w = H w
/-- Pole of finite positive order of `w ↦ T.resolvent w` at `z`. -/
@[expose] def IsResolventPole (T : ComplexStateSpace →ₗ.[ℂ] ComplexStateSpace) (z : ℂ) : Prop :=
  ∃ k : ℕ, IsResolventPoleOfOrder T z k
theorem tendsto_norm_resolvent_atTop_of_isResolventPole
    {T : ComplexStateSpace →ₗ.[ℂ] ComplexStateSpace} {z : ℂ} (h : IsResolventPole T z) :
    Tendsto (fun w ↦ ‖T.resolvent w‖) (𝓝[≠] z) atTop := by
  obtain ⟨k, hk, H, hH_an, hHz0, hev⟩ := h; have hp := norm_pos_iff.mpr hHz0
  refine tendsto_atTop_mono' (𝓝[≠] z) ?_ ((tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hk)] using ((by fun_prop :
          Continuous fun w : ℂ ↦ ‖w - z‖ ^ k).tendsto z).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hw ↦ pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw)) k
    ⟩)).const_mul_atTop (half_pos hp))
  filter_upwards [nhdsWithin_le_nhds (hH_an.continuousAt.norm.eventually (Ici_mem_nhds
    (half_lt_self hp))), hev, eventually_mem_nhdsWithin] with w hw ⟨_, hEq⟩ hwz
  simpa [Function.comp_apply, div_eq_mul_inv] using (div_le_iff₀' (pow_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr hwz)) k)).mpr (hw.trans_eq (by rw [← hEq, norm_smul, norm_pow]))
section CharFunAnalytic
variable (m : ℝ) {b : ℝ → ℝ} (hb : MemLp b ⊤ halfLineMeasure) (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν : ℝ)
include hb
theorem differentiableOn_charFun :
    DifferentiableOn ℂ (charFun m b f wBar ν) (spectralHalfPlane m) :=
  fun _ hz ↦ (hasDerivAt_charFun hb f wBar ν hz).differentiableAt.differentiableWithinAt
theorem analyticOnNhd_charFun : AnalyticOnNhd ℂ (charFun m b f wBar ν) (spectralHalfPlane m) :=
  (differentiableOn_charFun m hb f wBar ν).analyticOnNhd (isOpen_spectralHalfPlane m)
theorem tendsto_charFun_atTop : Tendsto (fun x : ℝ ↦ charFun m b f wBar ν (x : ℂ)) atTop (𝓝 1) := by
  let M : ℝ := (eLpNorm b ⊤ μhl).toReal; let C : ℝ := |partialW f ν (wBar ν)| * M
  rw [tendsto_iff_norm_sub_tendsto_zero]; refine squeeze_zero_norm' ?_ (by simpa using
    ((tendsto_atTop_add_const_right atTop m tendsto_id).inv_tendsto_atTop).const_mul C)
  filter_upwards [eventually_gt_atTop (-m)] with x hx; have hσ : 0 < x + m := by linarith
  have hlap : ‖charLap m b (x : ℂ)‖ ≤ M * (x + m)⁻¹ := (MeasureTheory.norm_integral_le_integral_norm
    _).trans ((MeasureTheory.integral_mono_ae (int_lapKer hb (by simpa [Ω] using hx :
      (x : ℂ) ∈ Ω m)).norm ((integrableOn_exp_mul_Ioi (a := -(x + m)) (by linarith) 0).const_mul M)
      ((abs_le_top hb).mono fun l hbl ↦ by
        dsimp only [lapKer]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          show (-(((m : ℂ) + (x : ℂ)) * (l : ℂ))).re = -(x + m) * l by simp; ring]
        exact mul_le_mul_of_nonneg_right hbl (Real.exp_nonneg _))).trans_eq
    (by rw [μhl, halfLineMeasure_eq, MeasureTheory.integral_const_mul, int_exp hσ]))
  rw [Real.norm_of_nonneg (norm_nonneg _), charFun_def, sub_sub_cancel_left, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hlap (abs_nonneg _)).trans_eq (by dsimp only [C]; ring)
theorem exists_real_mem_spectralHalfPlane_charFun_ne_zero :
    ∃ x₀ : ℝ, (x₀ : ℂ) ∈ spectralHalfPlane m ∧ charFun m b f wBar ν (x₀ : ℂ) ≠ 0 :=
  have ⟨x₀, hx₀, hne⟩ := ((eventually_gt_atTop (-m)).and
    ((tendsto_charFun_atTop m hb f wBar ν).eventually_ne one_ne_zero)).exists
  ⟨x₀, by simpa using hx₀, hne⟩
/-- Every point of `σ((B_ν)_ℂ) ∩ Ω` is an isolated eigenvalue and a pole of the resolvent of
exact order `(analyticOrderAt (charFun m b f wBar ν) z₀).toNat`. -/
theorem spectrum_linearizedOperator_isolated_eigenvalue_pole {z₀ : ℂ}
    (hz₀ : z₀ ∈ (complexLinearizedOperator m b hb f wBar ν).spectrum ∩ spectralHalfPlane m) :
    IsEigenvalue (complexLinearizedOperator m b hb f wBar ν) z₀ ∧
      IsIsolatedSpectralPoint (complexLinearizedOperator m b hb f wBar ν) z₀ ∧
      IsResolventPoleOfOrder (complexLinearizedOperator m b hb f wBar ν) z₀
        (analyticOrderAt (charFun m b f wBar ν) z₀).toNat ∧
      IsResolventPole (complexLinearizedOperator m b hb f wBar ν) z₀ := by
  rcases hz₀ with ⟨hspec, hΩ⟩; let B := cLin m b hb f wBar ν; let Δ := charFun m b f wBar ν
  let k : ℕ := analyticOrderNatAt Δ z₀; have hAn := analyticOnNhd_charFun m hb f wBar ν
  have hΔ₀ : Δ z₀ = 0 := (mem_spectrum_complexLinearizedOperator_iff m b hb f wBar ν hΩ).mp hspec
  have hnt : analyticOrderAt Δ z₀ ≠ ⊤ := fun htop ↦
    let ⟨x₀, hx₀, hx⟩ := exists_real_mem_spectralHalfPlane_charFun_ne_zero m hb f wBar ν
    hx (hAn.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_spectralHalfPlane
      m).isPreconnected hΩ (((analyticOrderAt_eq_top.mp htop).filter_mono
        nhdsWithin_le_nhds).frequently) hx₀)
  obtain ⟨g, hg_an, hg0, hfg⟩ := (hAn z₀ hΩ).analyticOrderAt_ne_top.mp hnt
  have hkn : k ≠ 0 := fun hk0 ↦ ((hAn z₀ hΩ).analyticOrderAt_ne_zero.mpr hΔ₀)
    (by rw [← Nat.cast_analyticOrderNatAt hnt]; exact congrArg Nat.cast hk0)
  have hev : ∀ᶠ w in 𝓝[≠] z₀, w ∈ Ω m ∧ w ≠ z₀ ∧ Δ w = (w - z₀) ^ k * g w ∧ Δ w ≠ 0 ∧
      w ∈ B.resolventSet := by
    filter_upwards [nhdsWithin_le_nhds ((isOpen_spectralHalfPlane m).mem_nhds hΩ),
      nhdsWithin_le_nhds (hg_an.continuousAt.eventually_ne hg0), nhdsWithin_le_nhds hfg,
      eventually_mem_nhdsWithin] with w hwΩ hgw hfw hwz
    have hfw' : Δ w = (w - z₀) ^ k * g w := by simpa [k, smul_eq_mul] using hfw
    have hΔw : Δ w ≠ 0 := hfw' ▸ mul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr hwz)) hgw
    exact ⟨hwΩ, hwz, hfw', hΔw, (mem_resolventSet_complexLinearizedOperator_iff m b hb f wBar ν
      hwΩ).mpr hΔw⟩
  let R_g := (complexAgeOperator m).resolvent; let L_B := cBirth b hb f wBar ν
  let H (w : ℂ) : Xc →L[ℂ] Xc := (w - z₀) ^ k • R_g w + (g w)⁻¹ • (R_g w * (L_B * R_g w))
  have hR := analyticOnNhd_resolvent_complexAgeOperator m z₀ hΩ
  have hpole : IsResolventPoleOfOrder B z₀ k := ⟨Nat.one_le_iff_ne_zero.mpr hkn, H,
    (((analyticAt_id.sub analyticAt_const).pow k).smul hR).add
      ((hg_an.inv hg0).smul (hR.mul (analyticAt_const.mul hR))), fun h0 ↦ by
      have ha : ((z₀ - z₀) ^ k • R_g z₀ u₀) + (g z₀)⁻¹ • R_g z₀ (L_B (R_g z₀ u₀)) = 0 :=
        (congrFun (congrArg DFunLike.coe h0) u₀ : H z₀ u₀ = 0)
      dsimp only [R_g, L_B, cBirth] at ha; rw [sub_self, zero_pow hkn, zero_smul, zero_add,
        resolvent_complexAgeOperator_eq m hΩ, u₀,
        complexLinearizedBirthCLM_ageResolvent_boundaryUnit m b hb f wBar ν hΩ,
        show charFun m b f wBar ν z₀ = 0 from hΔ₀, sub_zero, one_smul] at ha
      exact (smul_ne_zero (inv_ne_zero hg0) (res_u0_ne m hΩ)) ha,
    hev.mono fun w ⟨hwΩ, hwz, hfw, hΔw, hw⟩ ↦ ⟨hw, by
      change (w - z₀) ^ k • B.resolvent w = H w; dsimp only [B, cLin]
      rw [resolvent_complexLinearizedOperator_eq m b hb f wBar ν hwΩ hΔw, smul_add, smul_smul]
      change (w - z₀) ^ k • ageResolventCLM m w hwΩ + ((w - z₀) ^ k * (Δ w)⁻¹) • _ = H w
      rw [hfw, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero k (sub_ne_zero.mpr hwz))]
      simp [H, R_g, L_B, cBirth, resolvent_complexAgeOperator_eq m hwΩ,
        ContinuousLinearMap.mul_def]⟩⟩
  exact ⟨eig_of_zero m b hb f wBar ν hΩ hΔ₀, ⟨hspec, hev.mono fun _ h ↦ h.2.2.2.2⟩, hpole, k, hpole⟩
end CharFunAnalytic
theorem isResolventPoleOfOrder_one_at_hopf {m : ℝ} (hm : 0 < m) {b : ℝ → ℝ}
    (hb : MemLp b ⊤ halfLineMeasure) (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν₀ ω₀ : ℝ)
    (h0 : charFun m b f wBar ν₀ ((ω₀ : ℂ) * I) = 0)
    (h1 : deriv (charFun m b f wBar ν₀) ((ω₀ : ℂ) * I) ≠ 0) : IsResolventPoleOfOrder
      (complexLinearizedOperator m b hb f wBar ν₀) ((ω₀ : ℂ) * I) 1 := by
  let z₀ : ℂ := (ω₀ : ℂ) * I; have hz₀ : z₀ ∈ spectralHalfPlane m := by simp [z₀, hm]
  simpa [z₀, (analyticOnNhd_charFun m hb f wBar ν₀ z₀ hz₀
    ).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 h1] using
    (spectrum_linearizedOperator_isolated_eigenvalue_pole m hb f wBar ν₀
      ⟨(mem_spectrum_complexLinearizedOperator_iff m b hb f wBar ν₀ hz₀).mpr h0, hz₀⟩).2.2.1
/-! ### 5. Smooth eigenvalue branch `λ(ν)` and transversality at Hopf criticality -/
theorem charFun_conj (m : ℝ) (b : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (wBar : ℝ → ℝ) (ν : ℝ) (z : ℂ) :
    charFun m b f wBar ν (star z) = star (charFun m b f wBar ν z) := by
  rw [charFun_def, charFun_def, RCLike.star_def, map_sub, map_one, map_mul, Complex.conj_ofReal,
    show (starRingEnd ℂ) (∫ l in Ioi (0 : ℝ), lapKer m b z l) =
      ∫ l in Ioi (0 : ℝ), (starRingEnd ℂ) (lapKer m b z l) by simpa only
        [LinearIsometryEquiv.coe_toLinearIsometry, Complex.conjLIE_apply] using
        (Complex.conjLIE.toLinearIsometry.integral_comp_comm (lapKer m b z)).symm]
  congr 2; exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only [lapKer]; simp [← Complex.exp_conj])
/-- Local `C¹` eigenvalue curve `eig : ℝ → ℂ` through `i ω₀` with `Re(eig'(ν₀)) ≠ 0`. -/
theorem exists_eigenvalue_branch {m : ℝ} (hm : 0 < m) {b : ℝ → ℝ} (hb : MemLp b ⊤ halfLineMeasure)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) {I : Set ℝ} {wBar : ℝ → ℝ}
    (hEq : IsEquilibriumBranch f I wBar) {ν₀ ω₀ : ℝ}
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ ω₀) :
    ∃ η > 0, ∃ eig : ℝ → ℂ, Ioo (ν₀ - η) (ν₀ + η) ⊆ I ∧ ContDiffOn ℝ 1 eig (Ioo (ν₀ - η) (ν₀ + η)) ∧
      eig ν₀ = (ω₀ : ℂ) * Complex.I ∧ (∀ ν ∈ Ioo (ν₀ - η) (ν₀ + η),
        eig ν ∈ spectralHalfPlane m ∧ charFun m b f wBar ν (eig ν) = 0 ∧
        charFun m b f wBar ν (star (eig ν)) = 0) ∧
      deriv eig ν₀ = -(deriv (fun ν ↦ charFun m b f wBar ν ((ω₀ : ℂ) * Complex.I)) ν₀) /
        (deriv (charFun m b f wBar ν₀) ((ω₀ : ℂ) * Complex.I)) ∧ (deriv eig ν₀).re ≠ 0 := by
  let z₀ : ℂ := (ω₀ : ℂ) * Complex.I; have hz₀ : z₀ ∈ Ω m := by simp [z₀, Ω, hm]
  have hgc : ContDiffAt ℝ 1 (fun ν : ℝ ↦ (partialW f ν (wBar ν) : ℂ)) ν₀ :=
    ((Complex.ofRealCLM.contDiff.comp ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
      (hf.fderiv_right (by norm_num)))).contDiffAt.comp ν₀ (contDiffAt_id.prodMk
        (hEq.contDiffOn_wBar.contDiffAt (hEq.isOpen_interval.mem_nhds hHopf.mem_interval)))
      ).congr_of_eventuallyEq (Eventually.of_forall fun ν ↦ by
        dsimp only [Function.comp_apply, id_eq]; rw [partialW_def]; congr 1
        change deriv (f ∘ Prod.mk ν) (wBar ν) = _
        simpa using (((hf.differentiable (by norm_num) (ν, wBar ν)).hasFDerivAt.comp (wBar ν)
          (hasFDerivAt_prodMk_right ν (wBar ν))).hasDerivAt).deriv)
  let F (p : ℝ × ℂ) : ℂ := charFun m b f wBar p.1 p.2
  have cdf : ContDiffAt ℝ 1 F (ν₀, z₀) := by
    rw [show F = fun p : ℝ × ℂ ↦ 1 - (partialW f p.1 (wBar p.1) : ℂ) * charLap m b p.2 from
      funext fun p ↦ by dsimp only [F, charLap, lapKer]; rw [charFun_def]]
    exact contDiffAt_const.sub ((hgc.comp (ν₀, z₀) contDiffAt_fst).mul
      (((DifferentiableOn.analyticOnNhd (fun _ hz ↦ (hasDeriv_lap hb
        hz).differentiableAt.differentiableWithinAt) (isOpen_spectralHalfPlane m) z₀
        hz₀).contDiffAt.restrict_scalars ℝ).comp (ν₀, z₀) contDiffAt_snd))
  let dL := deriv (charFun m b f wBar ν₀) z₀; let dN := deriv (fun ν ↦ charFun m b f wBar ν z₀) ν₀
  let e : ℂ ≃L[ℝ] ℂ :=
    { toFun := (dL * ·), invFun := (dL⁻¹ * ·), map_add' := mul_add dL,
      left_inv := inv_mul_cancel_left₀ hHopf.simple_root,
      right_inv := mul_inv_cancel_left₀ hHopf.simple_root,
      map_smul' := fun _ _ ↦ by simp [mul_left_comm], continuous_toFun := by fun_prop,
      continuous_invFun := by fun_prop }
  let D := fderiv ℝ F (ν₀, z₀); let inr := ContinuousLinearMap.inr ℝ ℝ ℂ
  have hL₂ : D ∘L inr = (e : ℂ →L[ℝ] ℂ) := (((cdf.differentiableAt one_ne_zero).hasFDerivAt).comp z₀
    (hasFDerivAt_prodMk_right ν₀ z₀)).unique ((((hasDerivAt_charFun hb f wBar ν₀ hz₀).congr_deriv
      (deriv_charFun_eq hb f wBar ν₀ hz₀).symm).hasFDerivAt.restrictScalars ℝ).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ mul_comm v dL))
  have if₂ : (D ∘L inr).IsInvertible := hL₂ ▸ ContinuousLinearMap.isInvertible_equiv
  let eig : ℝ → ℂ := cdf.implicitFunction (by simp) if₂
  have he0 : eig ν₀ = z₀ := cdf.implicitFunction_apply_self (by simp) if₂
  have hec : ContDiffAt ℝ 1 eig ν₀ := cdf.contDiffAt_implicitFunction (by simp) if₂
  obtain ⟨η, hη, hb'⟩ := Metric.eventually_nhds_iff_ball.mp <|
    (by filter_upwards [hEq.isOpen_interval.mem_nhds hHopf.mem_interval, hec.eventually (by simp),
      hec.continuousAt.eventually ((isOpen_spectralHalfPlane m).mem_nhds (he0 ▸ hz₀)),
      cdf.eventually_apply_implicitFunction (by simp) if₂] with ν hI hcd hΩ hF
        exact ⟨hI, hcd, hΩ, hF.trans hHopf.charFun_eq_zero⟩ :
      ∀ᶠ ν in 𝓝 ν₀, ν ∈ I ∧ ContDiffAt ℝ 1 eig ν ∧ eig ν ∈ Ω m ∧ charFun m b f wBar ν (eig ν) = 0)
  have hder : deriv eig ν₀ = -dN / dL := by
    have hd := (cdf.hasStrictFDerivAt_implicitFunction (by simp) if₂).hasFDerivAt.hasDerivAt.deriv
    have hL₁ : (D ∘L ContinuousLinearMap.inl ℝ ℝ ℂ) 1 = dN := ((((cdf.differentiableAt
      one_ne_zero).hasFDerivAt).comp ν₀ (hasFDerivAt_prodMk_left ν₀ z₀)).hasDerivAt.deriv).symm
    change deriv eig ν₀ = -((D ∘L inr).inverse ((D ∘L ContinuousLinearMap.inl ℝ ℝ ℂ) 1)) at hd
    rw [hd, hL₁, hL₂, ContinuousLinearMap.inverse_equiv]; change -(dL⁻¹ * dN) = -dN / dL; ring
  have hrn : (deriv eig ν₀).re ≠ 0 := by
    rw [hder, Complex.div_re]; simp only [Complex.neg_re, Complex.neg_im, neg_mul, neg_div]
    rw [← neg_add, ← add_div]; exact neg_ne_zero.mpr (div_ne_zero
      (by simpa [Complex.mul_re] using hHopf.transversality)
      (Complex.normSq_pos.mpr hHopf.simple_root).ne')
  rw [Real.ball_eq_Ioo] at hb'
  exact ⟨η, hη, eig, fun ν hν ↦ (hb' ν hν).1, fun ν hν ↦ (hb' ν hν).2.1.contDiffWithinAt, he0,
    fun ν hν ↦ ⟨(hb' ν hν).2.2.1, (hb' ν hν).2.2.2, by
      rw [charFun_conj, (hb' ν hν).2.2.2, star_zero]⟩, hder, hrn⟩
end Papers.arxiv_2105_07478
