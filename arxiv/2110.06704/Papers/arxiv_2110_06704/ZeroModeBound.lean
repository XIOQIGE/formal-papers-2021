module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Duong Ngoc Son, "An
   upper bound for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real
   hypersurfaces", arXiv:2110.06704, https://arxiv.org/abs/2110.06704, DOI:
   https://doi.org/10.1090/proc/16077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06704.ModeSchrodingerSpectrum
public import Papers.arxiv_2110_06704.WhittakerHill

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Zero-Mode Variational Formula, Curvature Upper Bound, and Circle Rigidity

Formalizes Section 3 of Dall'Ara and Son (*An upper bound for the first positive eigenvalue of the
Kohn Laplacian on Reinhardt real hypersurfaces*, `arXiv:2110.06704v1`) under standard Lean axioms:
the $W^{1,2}(\mathbb{R}/\ell\mathbb{Z}, \mathbb{R})$ variational characterization of
$\lambda_1(B_{0,0})$, Frenet tangent test-function identities, the curvature upper bound
$\lambda_1(B_{0,0}) \le \frac{1}{4\pi}\int_0^\ell \kappa^2\,ds$, and circle rigidity of equality.

## Source correspondence & errata

`main.tex`, Section 3 (`main.tex:325–403`, zero errata):
* Variational formula (`\label{variational}`, `350–352`) ->
  `zeroModeVariationalSet`, `modeSchrodingerEigval_zero_zero_one_eq_sInf`.
* Frenet test functions (`353–378`) -> `pSmooth`, `qSmooth`, `inner_expW_zero_pSmooth`,
  `inner_expW_zero_qSmooth`, `inner_zeroMode_pSmooth`, `inner_zeroMode_qSmooth`,
  `inner_zeroMode_pSmooth_add_qSmooth`, `norm_sq_pSmooth_add_qSmooth`.
* Proposition 3.1 (`329–334`, `380–402`) -> `modeSchrodingerEigval_zero_zero_one_le`,
  `modeSchrodingerEigval_zero_zero_one_of_kappa_eq`,
  `modeSchrodingerEigval_zero_zero_one_eq_iff_isCircle`,
  `modeSchrodingerEigval_zero_zero_one_eq_iff_kappa_const`,
  `modeSchrodingerEigval_zero_zero_one_eq_iff_circle_radius`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace

namespace Papers.arxiv_2110_06704

private lemma h12 : (1 / 2 : ℝ) < 1 := by norm_num
private lemma h01 : (0 : ℝ) ≤ 1 := by norm_num
private lemma h11 : (0 : ℝ) + 1 ≤ 1 := by norm_num

/-! ### Part 1: Periodic $W^{1,2}$ variational characterization of $\lambda_1(B_{0,0})$ -/

private lemma coeff_toSobolev0_smooth (γ : GeneratingCurve) (f : SmoothPeriodic1D γ) (n : ℤ) :
    (toSobolev0 γ f.toLp).coeff n = fourierCoeff f.lift n := by
  rw [← CircleSobolev.fourierCoeff_toLpₗᵢ γ.ell]
  have ha2 := f.coeFn_toLp
  rw [ae_kappaMeasure_eq_circleLen, ae_circleLenMeasure_eq_haar] at ha2
  exact congrFun (fourierCoeff_congr_ae ((coe_toLp_toSobolev0 γ f.toLp).trans ha2)) n

private lemma exists_toSobolev1_smooth (γ : GeneratingCurve) (v : SmoothPeriodic1D γ) :
    ∃ u : CircleSobolev 1 ℂ, CircleSobolev.inclusion h01 u = toSobolev0 γ v.toLp ∧
      CircleSobolev.derivative γ.ell h11 u = toSobolev0 γ v.deriv.toLp := by
  obtain ⟨c, hc_inc, hc_der⟩ := CircleSobolev.exists_inclusion_eq_and_derivative_eq γ.ell
    (toSobolev0 γ v.toLp) (toSobolev0 γ v.deriv.toLp) fun n ↦ by
      rw [coeff_toSobolev0_smooth, coeff_toSobolev0_smooth]
      exact TauCeti.fourierCoeff_of_hasDerivAt
        (fun x ↦ (v.differentiable x).hasDerivAt) v.deriv.continuous_lift n
  refine ⟨sobolevCast (zero_add (1 : ℝ)) c, (CircleSobolev.ext (funext fun n ↦ ?_)).trans hc_inc,
    (CircleSobolev.ext (funext fun n ↦ ?_)).trans hc_der⟩
  · rw [CircleSobolev.coeff_inclusion, coeff_sobolevCast, CircleSobolev.coeff_inclusion]
  · rw [CircleSobolev.coeff_derivative, coeff_sobolevCast, CircleSobolev.coeff_derivative]

/-- Canonical lift of a smooth `γ.ell`-periodic function `v` to `CircleSobolev 1 ℂ`. -/
def SmoothPeriodic1D.toSobolev1 (γ : GeneratingCurve) (v : SmoothPeriodic1D γ) :
    CircleSobolev 1 ℂ := (exists_toSobolev1_smooth γ v).choose
theorem SmoothPeriodic1D.inclusion_toSobolev1 (γ : GeneratingCurve) (v : SmoothPeriodic1D γ) :
    CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (v.toSobolev1 γ) =
      toSobolev0 γ v.toLp := (exists_toSobolev1_smooth γ v).choose_spec.1
theorem SmoothPeriodic1D.derivative_toSobolev1 (γ : GeneratingCurve) (v : SmoothPeriodic1D γ) :
    CircleSobolev.derivative γ.ell (by norm_num : (0 : ℝ) + 1 ≤ 1) (v.toSobolev1 γ) =
      toSobolev0 γ v.deriv.toLp := (exists_toSobolev1_smooth γ v).choose_spec.2
@[simp] theorem SmoothPeriodic1D.toContinuousMap_toSobolev1 (γ : GeneratingCurve)
    (v : SmoothPeriodic1D γ) (x : AddCircle γ.ell) :
    CircleSobolev.toContinuousMap γ.ell (by norm_num : (1 / 2 : ℝ) < 1) (v.toSobolev1 γ) x =
      v.lift x := by
  let F₁ := CircleSobolev.toContinuousMap γ.ell h12 (v.toSobolev1 γ)
  let G : C(AddCircle γ.ell, ℂ) := ⟨v.lift, v.continuous_lift⟩
  suffices h : F₁ = G from congrFun (congrArg DFunLike.coe h) x
  refine sub_eq_zero.mp (ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero (F₁ - G) fun n ↦ ?_)
  have hi (H : C(AddCircle γ.ell, ℂ)) : Integrable (fun t ↦ fourier (-n) t • H t)
      AddCircle.haarAddCircle := ((fourier (-n)).continuous.smul
        H.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : fourierCoeff ⇑(F₁ - G) n = fourierCoeff ⇑F₁ n - fourierCoeff ⇑G n := by
    simp only [fourierCoeff, ContinuousMap.coe_sub, Pi.sub_apply, smul_sub]
    exact integral_sub (hi F₁) (hi G)
  have hc : (v.toSobolev1 γ).coeff n = (toSobolev0 γ v.toLp).coeff n := by
    rw [← CircleSobolev.coeff_inclusion h01 (v.toSobolev1 γ), v.inclusion_toSobolev1 γ]
  rw [hsub, CircleSobolev.fourierCoeff_toContinuousMap, hc, coeff_toSobolev0_smooth]
  exact sub_self _

/-- Real-valuedness predicate on `CircleSobolev 1 ℂ` via its continuous representative. -/
def IsRealW12 (γ : GeneratingCurve) (u : CircleSobolev 1 ℂ) : Prop :=
  ∀ x : AddCircle γ.ell,
    (CircleSobolev.toContinuousMap γ.ell (by norm_num : (1 / 2 : ℝ) < 1) u x).im = 0
theorem isRealW12_def (γ : GeneratingCurve) (u : CircleSobolev 1 ℂ) :
    IsRealW12 γ u ↔ ∀ x : AddCircle γ.ell,
      (CircleSobolev.toContinuousMap γ.ell (by norm_num : (1 / 2 : ℝ) < 1) u x).im = 0 := by rfl
@[simp] theorem isRealW12_iff (γ : GeneratingCurve) (u : CircleSobolev 1 ℂ) :
    IsRealW12 γ u ↔ ∀ x : AddCircle γ.ell,
      (CircleSobolev.toContinuousMap γ.ell (by norm_num : (1 / 2 : ℝ) < 1) u x).im = 0 := by rfl

/-- Dirichlet energy `\frac{1}{2} \int_0^\ell |u'(s)|^2 ds` on `CircleSobolev 1 ℂ`. -/
def zeroModeDirichletEnergy (γ : GeneratingCurve) (u : CircleSobolev 1 ℂ) : ℝ :=
  (1 / 2 : ℝ) * γ.ell *
    ‖CircleSobolev.derivative γ.ell (by norm_num : (0 : ℝ) + 1 ≤ 1) u‖ ^ 2
theorem zeroModeDirichletEnergy_def (γ : GeneratingCurve) :
    zeroModeDirichletEnergy γ = fun u ↦ (1 / 2 : ℝ) * γ.ell *
      ‖CircleSobolev.derivative γ.ell (by norm_num : (0 : ℝ) + 1 ≤ 1) u‖ ^ 2 := by rfl
@[simp] theorem zeroModeDirichletEnergy_apply (γ : GeneratingCurve) (u : CircleSobolev 1 ℂ) :
    zeroModeDirichletEnergy γ u = (1 / 2 : ℝ) * γ.ell *
      ‖CircleSobolev.derivative γ.ell (by norm_num : (0 : ℝ) + 1 ≤ 1) u‖ ^ 2 := by rfl

/-- Weighted `L^2(\mathbb{R}/\ell\mathbb{Z}, \kappa ds)` squared norm on `CircleSobolev 1 ℂ`. -/
def zeroModeKappaNormSq (γ : GeneratingCurve) (u : CircleSobolev 1 ℂ) : ℝ :=
  ‖(toSobolev0 γ).symm (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)‖ ^ 2
theorem zeroModeKappaNormSq_def (γ : GeneratingCurve) :
    zeroModeKappaNormSq γ = fun u ↦
      ‖(toSobolev0 γ).symm (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)‖ ^ 2 := by rfl
@[simp] theorem zeroModeKappaNormSq_apply (γ : GeneratingCurve) (u : CircleSobolev 1 ℂ) :
    zeroModeKappaNormSq γ u =
      ‖(toSobolev0 γ).symm (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)‖ ^ 2 := by rfl

/-- Curvature-weighted integral `\int_0^\ell u(s) \kappa(s) ds` on `CircleSobolev 1 ℂ`. -/
def zeroModeKappaIntegral (γ : GeneratingCurve) (u : CircleSobolev 1 ℂ) : ℂ :=
  ⟪(expW γ 0 0).toLp,
    (toSobolev0 γ).symm (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)⟫_ℂ
theorem zeroModeKappaIntegral_def (γ : GeneratingCurve) :
    zeroModeKappaIntegral γ = fun u ↦ ⟪(expW γ 0 0).toLp,
      (toSobolev0 γ).symm (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)⟫_ℂ := by rfl
@[simp] theorem zeroModeKappaIntegral_apply (γ : GeneratingCurve) (u : CircleSobolev 1 ℂ) :
    zeroModeKappaIntegral γ u = ⟪(expW γ 0 0).toLp,
      (toSobolev0 γ).symm (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)⟫_ℂ := by rfl

/-- Rayleigh quotient set for `\lambda_1(B_{0,0})` over real non-constant periodic `W^{1,2}`
functions orthogonal to `\kappa`. -/
def zeroModeVariationalSet (γ : GeneratingCurve) : Set ℝ :=
  {q : ℝ | ∃ u : CircleSobolev 1 ℂ, IsRealW12 γ u ∧ zeroModeKappaIntegral γ u = 0 ∧
    (¬ ∃ c : ℝ, ∀ s : ℝ,
      CircleSobolev.toContinuousMap γ.ell (by norm_num : (1 / 2 : ℝ) < 1) u s = (c : ℂ)) ∧
    q = zeroModeDirichletEnergy γ u / zeroModeKappaNormSq γ u}
theorem zeroModeVariationalSet_def (γ : GeneratingCurve) :
    zeroModeVariationalSet γ = {q : ℝ | ∃ u : CircleSobolev 1 ℂ,
      IsRealW12 γ u ∧ zeroModeKappaIntegral γ u = 0 ∧
      (¬ ∃ c : ℝ, ∀ s : ℝ,
        CircleSobolev.toContinuousMap γ.ell (by norm_num : (1 / 2 : ℝ) < 1) u s = (c : ℂ)) ∧
      q = zeroModeDirichletEnergy γ u / zeroModeKappaNormSq γ u} := by rfl
@[simp] theorem mem_zeroModeVariationalSet_iff {γ : GeneratingCurve} {q : ℝ} :
    q ∈ zeroModeVariationalSet γ ↔ ∃ u : CircleSobolev 1 ℂ,
      IsRealW12 γ u ∧ zeroModeKappaIntegral γ u = 0 ∧
      (¬ ∃ c : ℝ, ∀ s : ℝ,
        CircleSobolev.toContinuousMap γ.ell (by norm_num : (1 / 2 : ℝ) < 1) u s = (c : ℂ)) ∧
      q = zeroModeDirichletEnergy γ u / zeroModeKappaNormSq γ u := by rfl

private lemma ae_symm_inclusion_eq_toContinuousMap (γ : GeneratingCurve) (u : CircleSobolev 1 ℂ) :
    (((toSobolev0 γ).symm (CircleSobolev.inclusion h01 u) : L2CircleKappa γ) :
      AddCircle γ.ell → ℂ) =ᵐ[kappaMeasure γ] CircleSobolev.toContinuousMap γ.ell h12 u := by
  have h1 := coe_toLp_toSobolev0 γ ((toSobolev0 γ).symm (CircleSobolev.inclusion h01 u))
  rw [(toSobolev0 γ).apply_symm_apply,
    CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (T := γ.ell) h12 u] at h1
  have hae := h1.symm.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
    (CircleSobolev.toContinuousMap γ.ell h12 u))
  rwa [← ae_circleLenMeasure_eq_haar, ← ae_kappaMeasure_eq_circleLen] at hae

/-- Integral representation `zeroModeKappaNormSq γ u = ∫ s in 0..γ.ell, ‖u(s)‖² κ(s)`. -/
theorem zeroModeKappaNormSq_eq_integral (γ : GeneratingCurve) (u : CircleSobolev 1 ℂ) :
    zeroModeKappaNormSq γ u = ∫ s in (0 : ℝ)..γ.ell,
      ‖CircleSobolev.toContinuousMap γ.ell (by norm_num : (1 / 2 : ℝ) < 1) u s‖ ^ 2 *
        γ.kappa s := by
  let f := (toSobolev0 γ).symm (CircleSobolev.inclusion h01 u)
  have hnorm : ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hae : (fun x : AddCircle γ.ell ↦ ⟪(f : AddCircle γ.ell → ℂ) x,
      (f : AddCircle γ.ell → ℂ) x⟫_ℂ) =ᵐ[kappaMeasure γ]
      fun x ↦ ((‖CircleSobolev.toContinuousMap γ.ell h12 u x‖ ^ 2 : ℝ) : ℂ) :=
    (ae_symm_inclusion_eq_toContinuousMap γ u).mono fun x hx ↦ by
      dsimp only [f]; rw [hx, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [zeroModeKappaNormSq_apply, hnorm, MeasureTheory.L2.inner_def, integral_congr_ae hae,
    integral_kappaMeasure, integral_circleLenMeasure_eq_intervalIntegral]
  have hpt : (fun s : ℝ ↦ γ.kappaLift (s : AddCircle γ.ell) •
      ((‖CircleSobolev.toContinuousMap γ.ell h12 u s‖ ^ 2 : ℝ) : ℂ)) =
      fun s : ℝ ↦ ((‖CircleSobolev.toContinuousMap γ.ell h12 u s‖ ^ 2 * γ.kappa s : ℝ) : ℂ) :=
    funext fun s ↦ by rw [Complex.real_smul, γ.kappaLift_coe]; push_cast; ring
  rw [hpt, intervalIntegral.integral_ofReal, Complex.ofReal_re]

/-- Integral representation `zeroModeKappaIntegral γ u = ∫ s in 0..γ.ell, u(s) κ(s)`. -/
theorem zeroModeKappaIntegral_eq_integral (γ : GeneratingCurve) (u : CircleSobolev 1 ℂ) :
    zeroModeKappaIntegral γ u = ∫ s in (0 : ℝ)..γ.ell,
      CircleSobolev.toContinuousMap γ.ell (by norm_num : (1 / 2 : ℝ) < 1) u s *
        (γ.kappa s : ℂ) := by
  let f := (toSobolev0 γ).symm (CircleSobolev.inclusion h01 u)
  have hae : (fun x : AddCircle γ.ell ↦ ⟪((expW γ 0 0).toLp : AddCircle γ.ell → ℂ) x,
      (f : AddCircle γ.ell → ℂ) x⟫_ℂ) =ᵐ[kappaMeasure γ]
      fun x ↦ CircleSobolev.toContinuousMap γ.ell h12 u x := by
    filter_upwards [(expW γ 0 0).coeFn_toLp, ae_symm_inclusion_eq_toContinuousMap γ u]
      with x hx1 hx2
    rw [RCLike.inner_apply', hx1, hx2]
    induction x using QuotientAddGroup.induction_on with | H s => simp [expW_apply]
  rw [zeroModeKappaIntegral_apply, MeasureTheory.L2.inner_def, integral_congr_ae hae,
    integral_kappaMeasure, integral_circleLenMeasure_eq_intervalIntegral]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [Complex.real_smul, γ.kappaLift_coe, mul_comm]

theorem zeroModeKappaNormSq_toSobolev1 (γ : GeneratingCurve) (v : SmoothPeriodic1D γ) :
    zeroModeKappaNormSq γ (v.toSobolev1 γ) = ‖v.toLp‖ ^ 2 := by
  rw [zeroModeKappaNormSq_apply, v.inclusion_toSobolev1 γ, (toSobolev0 γ).symm_apply_apply]

theorem zeroModeKappaIntegral_toSobolev1 (γ : GeneratingCurve) (v : SmoothPeriodic1D γ) :
    zeroModeKappaIntegral γ (v.toSobolev1 γ) = ⟪(expW γ 0 0).toLp, v.toLp⟫_ℂ := by
  rw [zeroModeKappaIntegral_apply, v.inclusion_toSobolev1 γ, (toSobolev0 γ).symm_apply_apply]

private lemma ell_mul_norm_sq_toSobolev0 (γ : GeneratingCurve) (f : SmoothPeriodic1D γ) :
    γ.ell * ‖toSobolev0 γ f.toLp‖ ^ 2 = ∫ s in (0 : ℝ)..γ.ell, ‖f.toFun s‖ ^ 2 := by
  let g := toHaarLp γ f.toLp
  have hnorm_iso : ‖toSobolev0 γ f.toLp‖ = ‖g‖ := (CircleSobolev.toLpₗᵢ γ.ell).symm.norm_map g
  have hg_sq : ‖g‖ ^ 2 = (⟪g, g⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have ha2 := f.coeFn_toLp
  rw [ae_kappaMeasure_eq_circleLen, ae_circleLenMeasure_eq_haar] at ha2
  have hae : (fun x : AddCircle γ.ell ↦ ⟪(g : AddCircle γ.ell → ℂ) x,
      (g : AddCircle γ.ell → ℂ) x⟫_ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ ((‖f.lift x‖ ^ 2 : ℝ) : ℂ) :=
    ((coeFn_toHaarLp γ f.toLp).trans ha2).mono fun x hx ↦ by
      dsimp only [g]; rw [hx, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hnorm_iso, hg_sq, MeasureTheory.L2.inner_def, integral_congr_ae hae,
    integral_complex_ofReal, Complex.ofReal_re, ← smul_eq_mul,
    ← integral_circleLenMeasure_eq_smul_haar, integral_circleLenMeasure_eq_intervalIntegral]
  rfl

/-- Bridge equating `zeroModeDirichletEnergy γ (v.toSobolev1 γ)` with
`\frac{1}{2} \int_0^\ell ‖v'(s)‖^2 ds` and `(⟪(v.modeSchrodinger γ 0 0).toLp, v.toLp⟫_ℂ).re`. -/
theorem zeroModeDirichletEnergy_smooth (γ : GeneratingCurve) (v : SmoothPeriodic1D γ) :
    zeroModeDirichletEnergy γ (v.toSobolev1 γ) =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..γ.ell, ‖deriv v.toFun s‖ ^ 2 ∧
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..γ.ell, ‖deriv v.toFun s‖ ^ 2 =
      (⟪(v.modeSchrodinger γ 0 0).toLp, v.toLp⟫_ℂ).re := by
  refine ⟨by rw [zeroModeDirichletEnergy_apply, v.derivative_toSobolev1 γ, mul_assoc,
    ell_mul_norm_sq_toSobolev0 γ v.deriv]; rfl, ?_⟩
  have hinner : ⟪(v.modeSchrodinger γ 0 0).toLp, v.toLp⟫_ℂ = starRingEnd ℂ (∫ s : AddCircle γ.ell,
      modeSchrodingerLift γ 0 0 v s * starRingEnd ℂ (v.lift s) ∂kappaMeasure γ) := by
    rw [MeasureTheory.L2.inner_def, ← integral_conj]
    exact integral_congr_ae (((v.modeSchrodinger γ 0 0).coeFn_toLp.and v.coeFn_toLp).mono
      fun s ⟨h1, h2⟩ ↦ by
        dsimp only; rw [RCLike.inner_apply', h1, h2, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply]; rfl)
  rw [hinner, Complex.conj_re, integral_modeSchrodinger_mul_star,
    integral_circleLenMeasure_eq_intervalIntegral]
  have hpt : (fun x : ℝ ↦ (derivLift v (x : AddCircle γ.ell) -
      ((((0 : ℤ) : ℝ) * γ.pLift (x : AddCircle γ.ell) +
        ((0 : ℤ) : ℝ) * γ.qLift (x : AddCircle γ.ell) : ℝ) : ℂ) * v.lift (x : AddCircle γ.ell)) *
      starRingEnd ℂ (derivLift v (x : AddCircle γ.ell) -
      ((((0 : ℤ) : ℝ) * γ.pLift (x : AddCircle γ.ell) +
        ((0 : ℤ) : ℝ) * γ.qLift (x : AddCircle γ.ell) : ℝ) : ℂ) * v.lift (x : AddCircle γ.ell))) =
      fun x ↦ ((‖deriv v.toFun x‖ ^ 2 : ℝ) : ℂ) := funext fun x ↦ by
    simp [derivLift_coe, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hpt, intervalIntegral.integral_ofReal]; norm_cast; simp

private def toSobolev1LinearMap (γ : GeneratingCurve) :
    SmoothPeriodic1D γ →ₗ[ℂ] CircleSobolev 1 ℂ where
  toFun v := v.toSobolev1 γ
  map_add' u v := CircleSobolev.inclusion_injective h01 <| by
    rw [SmoothPeriodic1D.inclusion_toSobolev1, SmoothPeriodic1D.toLp_add, map_add, map_add,
      SmoothPeriodic1D.inclusion_toSobolev1, SmoothPeriodic1D.inclusion_toSobolev1]
  map_smul' c v := CircleSobolev.inclusion_injective h01 <| by
    rw [SmoothPeriodic1D.inclusion_toSobolev1, SmoothPeriodic1D.toLp_smul, map_smul,
      RingHom.id_apply, map_smul, SmoothPeriodic1D.inclusion_toSobolev1]
private lemma toSobolev1_fourierMode1D (γ : GeneratingCurve) (n : ℤ) :
    (fourierMode1D γ n).toSobolev1 γ = CircleSobolev.single (s := 1) n (1 : ℂ) :=
  CircleSobolev.inclusion_injective h01 <| by
    rw [SmoothPeriodic1D.inclusion_toSobolev1, toSobolev0_toLp_fourierMode1D,
      CircleSobolev.inclusion_single]
private lemma inner_expW_zero_self (γ : GeneratingCurve) :
    ⟪(expW γ 0 0).toLp, (expW γ 0 0).toLp⟫_ℂ = (2 * Real.pi : ℂ) := by
  have hae : (fun x : AddCircle γ.ell ↦ ⟪((expW γ 0 0).toLp : AddCircle γ.ell → ℂ) x,
      ((expW γ 0 0).toLp : AddCircle γ.ell → ℂ) x⟫_ℂ) =ᵐ[kappaMeasure γ] fun _ ↦ (1 : ℂ) :=
    (expW γ 0 0).coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [RCLike.inner_apply', hx]
      induction x using QuotientAddGroup.induction_on with | H s => simp [expW_apply]
  rw [MeasureTheory.L2.inner_def, integral_congr_ae hae, integral_const, Measure.real,
    kappaMeasure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le, Complex.real_smul, mul_one]
  push_cast; rfl
private lemma derivative_toSobolev1_expW_zero (γ : GeneratingCurve) :
    CircleSobolev.derivative γ.ell h11 ((expW γ 0 0).toSobolev1 γ) = 0 := by
  have hd0 : (expW γ 0 0).deriv = 0 := SmoothPeriodic1D.ext <| funext fun s ↦ by
    have hconst : (expW γ 0 0).toFun = fun _ ↦ (1 : ℂ) := funext fun t ↦ by simp [expW_apply]
    rw [SmoothPeriodic1D.toFun_deriv, hconst, deriv_const]; rfl
  rw [SmoothPeriodic1D.derivative_toSobolev1, hd0,
    show (0 : SmoothPeriodic1D γ).toLp = 0 from (SmoothPeriodic1D.toLpLinearMap γ).map_zero,
    map_zero]

private lemma eigval_mul_kappaNormSq_le_dirichletEnergy (γ : GeneratingCurve)
    {u : CircleSobolev 1 ℂ} (horth : zeroModeKappaIntegral γ u = 0) :
    modeSchrodingerEigval γ 0 0 1 * zeroModeKappaNormSq γ u ≤ zeroModeDirichletEnergy γ u := by
  let v : Finset ℤ → SmoothPeriodic1D γ := fun S ↦ ∑ n ∈ S, u.coeff n • fourierMode1D γ n
  have hv_sob (S : Finset ℤ) :
      (v S).toSobolev1 γ = ∑ n ∈ S, CircleSobolev.single (s := 1) n (u.coeff n) := by
    change toSobolev1LinearMap γ (∑ n ∈ S, u.coeff n • fourierMode1D γ n) = _
    rw [map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul]; change u.coeff n • (fourierMode1D γ n).toSobolev1 γ = _
    rw [toSobolev1_fourierMode1D, ← (CircleSobolev.single (s := 1) n).map_smul, smul_eq_mul,
      mul_one]
  have hconv_u : Tendsto (fun S : Finset ℤ ↦ (v S).toSobolev1 γ) atTop (𝓝 u) := by
    have hsum := CircleSobolev.hasSum_single u
    rw [HasSum, SummationFilter.unconditional_filter] at hsum
    simpa only [hv_sob] using hsum
  let F : CircleSobolev 1 ℂ →L[ℂ] L2CircleKappa γ :=
    (toSobolev0 γ).symm.toContinuousLinearMap.comp (CircleSobolev.inclusion h01)
  have hF_v (S : Finset ℤ) : F ((v S).toSobolev1 γ) = (v S).toLp := by
    dsimp only [F]; rw [ContinuousLinearMap.comp_apply, SmoothPeriodic1D.inclusion_toSobolev1]
    exact (toSobolev0 γ).symm_apply_apply _
  have hconv_Lp : Tendsto (fun S : Finset ℤ ↦ (v S).toLp) atTop (𝓝 (F u)) := by
    simpa only [Function.comp_def, hF_v] using (F.continuous.tendsto u).comp hconv_u
  let c : Finset ℤ → ℂ := fun S ↦ ⟪(expW γ 0 0).toLp, (v S).toLp⟫_ℂ / (2 * Real.pi : ℂ)
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    have h1 : Tendsto (fun S : Finset ℤ ↦ ⟪(expW γ 0 0).toLp, (v S).toLp⟫_ℂ) atTop
        (𝓝 ⟪(expW γ 0 0).toLp, F u⟫_ℂ) :=
      ((continuous_const.inner continuous_id).tendsto (F u)).comp hconv_Lp
    change Tendsto (fun S : Finset ℤ ↦ ⟪(expW γ 0 0).toLp, (v S).toLp⟫_ℂ) atTop
      (𝓝 (zeroModeKappaIntegral γ u)) at h1
    simpa only [c, horth, zero_div] using h1.div_const (2 * Real.pi : ℂ)
  let w : Finset ℤ → SmoothPeriodic1D γ := fun S ↦ v S - c S • expW γ 0 0
  have hw_Lp (S : Finset ℤ) : (w S).toLp = (v S).toLp - c S • (expW γ 0 0).toLp := by
    change (SmoothPeriodic1D.toLpLinearMap γ) (v S - c S • expW γ 0 0) = _
    rw [map_sub, map_smul]; rfl
  have hw_orth (S : Finset ℤ) : ⟪(expW γ 0 0).toLp, (w S).toLp⟫_ℂ = 0 := by
    rw [hw_Lp S, inner_sub_right, inner_smul_right, inner_expW_zero_self]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    dsimp only [c]; field_simp [h2pi]; ring
  have hstep (S : Finset ℤ) : modeSchrodingerEigval γ 0 0 1 * ‖(w S).toLp‖ ^ 2 ≤
      zeroModeDirichletEnergy γ ((v S).toSobolev1 γ) := by
    have hsm := zeroModeDirichletEnergy_smooth γ (w S)
    have hw_sob : (w S).toSobolev1 γ = (v S).toSobolev1 γ - c S • (expW γ 0 0).toSobolev1 γ := by
      change toSobolev1LinearMap γ (v S - c S • expW γ 0 0) = _; rw [map_sub, map_smul]; rfl
    have heq : (⟪((w S).modeSchrodinger γ 0 0).toLp, (w S).toLp⟫_ℂ).re =
        zeroModeDirichletEnergy γ ((v S).toSobolev1 γ) := by
      rw [← hsm.2, ← hsm.1, zeroModeDirichletEnergy_apply, zeroModeDirichletEnergy_apply, hw_sob,
        map_sub, map_smul, derivative_toSobolev1_expW_zero, smul_zero, sub_zero]
    rw [← heq]; exact modeSchrodingerEigval_one_le_smooth γ 0 0 (w S) (hw_orth S)
  have hconv_w : Tendsto (fun S : Finset ℤ ↦ (w S).toLp) atTop (𝓝 (F u)) := by
    simpa only [hw_Lp, zero_smul, sub_zero] using hconv_Lp.sub (hc_lim.smul_const _)
  have hLHS : Tendsto (fun S : Finset ℤ ↦ modeSchrodingerEigval γ 0 0 1 * ‖(w S).toLp‖ ^ 2)
      atTop (𝓝 (modeSchrodingerEigval γ 0 0 1 * zeroModeKappaNormSq γ u)) := by
    have hFu_norm : ‖F u‖ ^ 2 = zeroModeKappaNormSq γ u := by rw [zeroModeKappaNormSq_apply]; rfl
    rw [← hFu_norm]; exact ((hconv_w.norm).pow 2).const_mul (modeSchrodingerEigval γ 0 0 1)
  have hcont_E : Continuous (zeroModeDirichletEnergy γ) := by
    rw [zeroModeDirichletEnergy_def]
    exact continuous_const.mul (((CircleSobolev.derivative γ.ell h11).continuous.norm).pow 2)
  exact le_of_tendsto_of_tendsto hLHS ((hcont_E.tendsto u).comp hconv_u)
    (Filter.Eventually.of_forall hstep)

private lemma le_of_mem_zeroModeVariationalSet (γ : GeneratingCurve) {q : ℝ}
    (hq : q ∈ zeroModeVariationalSet γ) : modeSchrodingerEigval γ 0 0 1 ≤ q := by
  rcases hq with ⟨u, _, horth, hnc, rfl⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ hnc ⟨0, fun s ↦ by simp [h0]⟩
  have hinc_ne : CircleSobolev.inclusion h01 u ≠ 0 := fun h ↦
    hu_ne (CircleSobolev.inclusion_injective h01 (h.trans (map_zero _).symm))
  have hf_ne : (toSobolev0 γ).symm (CircleSobolev.inclusion h01 u) ≠ 0 :=
    fun h ↦ hinc_ne ((toSobolev0 γ).symm.injective (h.trans (map_zero _).symm))
  exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hf_ne))).mpr
    (eigval_mul_kappaNormSq_le_dirichletEnergy γ horth)
private lemma potentialML_zero_zero (γ : GeneratingCurve) (s : ℝ) : potentialML γ 0 0 s = 0 := by
  change (((0 : ℤ) : ℝ) * γ.p s + ((0 : ℤ) : ℝ) * γ.q s) ^ 2 +
    γ.kappa s * (((0 : ℤ) : ℝ) * γ.q s - ((0 : ℤ) : ℝ) * γ.p s) = 0; simp
private def mapSmoothCLM {γ : GeneratingCurve} (L : ℂ →L[ℝ] ℂ) (w : SmoothPeriodic1D γ) :
    SmoothPeriodic1D γ :=
  ⟨fun s ↦ L (w.toFun s), L.contDiff.comp w.contDiff, fun s ↦ by dsimp only; rw [w.periodic s]⟩

private lemma smooth_rayleigh_mem_variationalSet {γ : GeneratingCurve} {v : SmoothPeriodic1D γ}
    (hv_ne : v ≠ 0) (hv_im : ∀ s : ℝ, (v.toFun s).im = 0)
    (horth : ⟪(expW γ 0 0).toLp, v.toLp⟫_ℂ = 0) :
    0 < ‖v.toLp‖ ^ 2 ∧ zeroModeDirichletEnergy γ (v.toSobolev1 γ) /
      zeroModeKappaNormSq γ (v.toSobolev1 γ) ∈ zeroModeVariationalSet γ := by
  have hlp_ne : v.toLp ≠ 0 := fun hz ↦ hv_ne <| SmoothPeriodic1D.toLp_injective <|
    hz.trans (SmoothPeriodic1D.toLpLinearMap γ).map_zero.symm
  refine ⟨sq_pos_of_pos (norm_pos_iff.mpr hlp_ne), v.toSobolev1 γ, fun x ↦ ?_, ?_, ?_, rfl⟩
  · rw [v.toContinuousMap_toSobolev1 γ]
    induction x using QuotientAddGroup.induction_on with | H s => exact hv_im s
  · rw [zeroModeKappaIntegral_toSobolev1]; exact horth
  · rintro ⟨c, hc⟩
    have hveq : v = (c : ℂ) • expW γ 0 0 := SmoothPeriodic1D.ext <| funext fun s ↦ by
      have hs := hc s; rw [v.toContinuousMap_toSobolev1 γ, SmoothPeriodic1D.lift_coe] at hs
      rw [hs, congrFun (SmoothPeriodic1D.toFun_smul (c : ℂ) (expW γ 0 0)) s, expW_apply]; simp
    have h0 := horth
    rw [hveq, SmoothPeriodic1D.toLp_smul, inner_smul_right, inner_expW_zero_self] at h0
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [(mul_eq_zero.mp h0).resolve_right h2pi, zero_smul] at hveq
    exact hv_ne hveq

private lemma modeSchrodingerEigval_mem_zeroModeVariationalSet (γ : GeneratingCurve) :
    modeSchrodingerEigval γ 0 0 1 ∈ zeroModeVariationalSet γ := by
  let ψ := modeSchrodingerEigfun γ 0 0 1
  let lam := modeSchrodingerEigval γ 0 0 1
  have hpart_eig (L : ℂ →L[ℝ] ℂ) (hL : ∀ r : ℝ, ∀ z : ℂ, L ((r : ℂ) * z) = (r : ℂ) * L z) :
      (mapSmoothCLM L ψ).modeSchrodinger γ 0 0 = (lam : ℂ) • mapSmoothCLM L ψ := by
    ext s
    have hd1 : deriv (mapSmoothCLM L ψ).toFun = fun t ↦ L (deriv ψ.toFun t) :=
      funext fun t ↦ (L.hasFDerivAt.comp_hasDerivAt t (ψ.differentiable t).hasDerivAt).deriv
    have hd2 : deriv (deriv (mapSmoothCLM L ψ).toFun) s = L (deriv (deriv ψ.toFun) s) := by
      rw [hd1]
      exact (L.hasFDerivAt.comp_hasDerivAt s (ψ.deriv.differentiable s).hasDerivAt).deriv
    have hpt := congrFun (congrArg SmoothPeriodic1D.toFun
      (modeSchrodingerEigfun_modeSchrodinger_smul γ 0 0 1)) s
    have hBs (f : ℝ → ℂ) : modeSchrodinger γ 0 0 f s =
        (((2 * γ.kappa s)⁻¹ : ℝ) : ℂ) * (-deriv (deriv f) s) := by
      change (2 * (γ.kappa s : ℂ))⁻¹ *
        (-deriv (deriv f) s + (potentialML γ 0 0 s : ℂ) * f s) = _
      rw [potentialML_zero_zero]; push_cast; ring
    change modeSchrodinger γ 0 0 (mapSmoothCLM L ψ).toFun s = (lam : ℂ) * L (ψ.toFun s)
    change modeSchrodinger γ 0 0 ψ.toFun s = (lam : ℂ) * ψ.toFun s at hpt
    rw [hBs] at hpt ⊢
    rw [hd2, ← map_neg, ← hL ((2 * γ.kappa s)⁻¹) (-deriv (deriv ψ.toFun) s), hpt, hL lam]
  let wRe := mapSmoothCLM (Complex.ofRealCLM.comp Complex.reCLM) ψ
  let wIm := mapSmoothCLM (Complex.ofRealCLM.comp Complex.imCLM) ψ
  obtain ⟨φ, hφ_ne, hφ_im, hφ_eig⟩ : ∃ φ : SmoothPeriodic1D γ, φ ≠ 0 ∧
      (∀ s : ℝ, (φ.toFun s).im = 0) ∧ φ.modeSchrodinger γ 0 0 = (lam : ℂ) • φ := by
    by_cases hre : wRe ≠ 0
    · exact ⟨wRe, hre, fun s ↦ by simp [wRe, mapSmoothCLM, Complex.ofRealCLM_apply],
        hpart_eig _ fun _ _ ↦ by simp [Complex.ofRealCLM_apply]⟩
    · push Not at hre
      refine ⟨wIm, fun him0 ↦ modeSchrodingerEigfun_ne_zero γ 0 0 1 <| SmoothPeriodic1D.ext <|
        funext fun s ↦ Complex.ext
          (Complex.ofReal_eq_zero.mp (congrFun (congrArg SmoothPeriodic1D.toFun hre) s))
          (Complex.ofReal_eq_zero.mp (congrFun (congrArg SmoothPeriodic1D.toFun him0) s)),
        fun s ↦ by simp [wIm, mapSmoothCLM, Complex.ofRealCLM_apply],
        hpart_eig _ fun _ _ ↦ by simp [Complex.ofRealCLM_apply]⟩
  have hlam_ne : (lam : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (modeSchrodingerEigval_pos γ 0 0 0).ne'
  have horth : ⟪(expW γ 0 0).toLp, φ.toLp⟫_ℂ = 0 := by
    have h0_eig : (expW γ 0 0).modeSchrodinger γ 0 0 = 0 :=
      SmoothPeriodic1D.ext <| funext fun s ↦ by
        have hc : (expW γ 0 0).toFun = fun _ ↦ (1 : ℂ) := funext fun t ↦ by simp [expW_apply]
        change (2 * (γ.kappa s : ℂ))⁻¹ * (-deriv (deriv (expW γ 0 0).toFun) s +
          (potentialML γ 0 0 s : ℂ) * (expW γ 0 0).toFun s) = 0
        rw [hc, deriv_const', deriv_const, potentialML_zero_zero]; simp
    have hz0 : (0 : SmoothPeriodic1D γ).toLp = 0 := (SmoothPeriodic1D.toLpLinearMap γ).map_zero
    have hsym := inner_modeSchrodinger_symm γ 0 0 (expW γ 0 0) φ
    rw [h0_eig, hz0, inner_zero_left, hφ_eig, SmoothPeriodic1D.toLp_smul,
      inner_smul_right] at hsym
    exact (mul_eq_zero.mp hsym.symm).resolve_left hlam_ne
  obtain ⟨hpos, hmem⟩ := smooth_rayleigh_mem_variationalSet hφ_ne hφ_im horth
  have hE := (zeroModeDirichletEnergy_smooth γ φ).1.trans (zeroModeDirichletEnergy_smooth γ φ).2
  have hff : (⟪φ.toLp, φ.toLp⟫_ℂ).re = ‖φ.toLp‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hφ_eig, SmoothPeriodic1D.toLp_smul, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul, hff] at hE
  rwa [hE, zeroModeKappaNormSq_toSobolev1, mul_div_cancel_right₀ lam hpos.ne'] at hmem

/-- Nonemptiness of `zeroModeVariationalSet γ`. -/
theorem zeroModeVariationalSet_nonempty (γ : GeneratingCurve) :
    (zeroModeVariationalSet γ).Nonempty :=
  ⟨modeSchrodingerEigval γ 0 0 1, modeSchrodingerEigval_mem_zeroModeVariationalSet γ⟩

/-- `zeroModeVariationalSet γ` is bounded below. -/
theorem bddBelow_zeroModeVariationalSet (γ : GeneratingCurve) :
    BddBelow (zeroModeVariationalSet γ) :=
  ⟨modeSchrodingerEigval γ 0 0 1, fun _ hq ↦ le_of_mem_zeroModeVariationalSet γ hq⟩

/-- Exact variational characterization of `\lambda_1(B_{0,0})` over periodic real `W^{1,2}`
functions orthogonal to `\kappa`. -/
theorem modeSchrodingerEigval_zero_zero_one_eq_sInf (γ : GeneratingCurve) :
    modeSchrodingerEigval γ 0 0 1 = sInf (zeroModeVariationalSet γ) :=
  le_antisymm
    (le_csInf (zeroModeVariationalSet_nonempty γ) fun _ ↦ le_of_mem_zeroModeVariationalSet γ)
    (csInf_le (bddBelow_zeroModeVariationalSet γ)
      (modeSchrodingerEigval_mem_zeroModeVariationalSet γ))

/-! ### Part 2: Frenet tangent test functions, geometric upper bound, and circle rigidity -/

/-- Smooth `γ.ell`-periodic tangent component `p(s) = η'(s)` in `SmoothPeriodic1D γ`. -/
def pSmooth (γ : GeneratingCurve) : SmoothPeriodic1D γ :=
  ⟨fun s ↦ (γ.p s : ℂ), Complex.ofRealCLM.contDiff.comp γ.p_contDiff,
   fun s ↦ by simp [γ.p_periodic s]⟩
theorem pSmooth_toFun_def (γ : GeneratingCurve) :
    (pSmooth γ).toFun = fun s ↦ (γ.p s : ℂ) := by rfl
@[simp] theorem pSmooth_apply (γ : GeneratingCurve) (s : ℝ) :
    (pSmooth γ).toFun s = (γ.p s : ℂ) := by rfl

/-- Smooth `γ.ell`-periodic tangent component `q(s) = ξ'(s)` in `SmoothPeriodic1D γ`. -/
def qSmooth (γ : GeneratingCurve) : SmoothPeriodic1D γ :=
  ⟨fun s ↦ (γ.q s : ℂ), Complex.ofRealCLM.contDiff.comp γ.q_contDiff,
   fun s ↦ by simp [γ.q_periodic s]⟩
theorem qSmooth_toFun_def (γ : GeneratingCurve) :
    (qSmooth γ).toFun = fun s ↦ (γ.q s : ℂ) := by rfl
@[simp] theorem qSmooth_apply (γ : GeneratingCurve) (s : ℝ) :
    (qSmooth γ).toFun s = (γ.q s : ℂ) := by rfl

/-- Orthogonality of `pSmooth γ` to `expW γ 0 0` (`\int_0^\ell p \kappa ds = 0`). -/
theorem inner_expW_zero_pSmooth (γ : GeneratingCurve) :
    ⟪(expW γ 0 0).toLp, (pSmooth γ).toLp⟫_ℂ = 0 := by
  rw [← zeroModeKappaIntegral_toSobolev1, zeroModeKappaIntegral_eq_integral]
  have hpt : (fun s : ℝ ↦ CircleSobolev.toContinuousMap γ.ell h12
      ((pSmooth γ).toSobolev1 γ) s * (γ.kappa s : ℂ)) = fun s ↦ ((-deriv γ.q s : ℝ) : ℂ) :=
    funext fun s ↦ by
      rw [(pSmooth γ).toContinuousMap_toSobolev1 γ, SmoothPeriodic1D.lift_coe, pSmooth_apply,
        γ.frenet_q_eq s]; push_cast; ring
  rw [hpt, intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (γ.q_differentiable s).hasDerivAt.neg)
    (γ.q_contDiff.continuous_deriv (by simp) |>.neg.intervalIntegrable 0 γ.ell)]
  have hper := γ.q_periodic 0; rw [zero_add] at hper; simp [hper]

/-- Orthogonality of `qSmooth γ` to `expW γ 0 0` (`\int_0^\ell q \kappa ds = 0`). -/
theorem inner_expW_zero_qSmooth (γ : GeneratingCurve) :
    ⟪(expW γ 0 0).toLp, (qSmooth γ).toLp⟫_ℂ = 0 := by
  rw [← zeroModeKappaIntegral_toSobolev1, zeroModeKappaIntegral_eq_integral]
  have hpt : (fun s : ℝ ↦ CircleSobolev.toContinuousMap γ.ell h12
      ((qSmooth γ).toSobolev1 γ) s * (γ.kappa s : ℂ)) = fun s ↦ ((deriv γ.p s : ℝ) : ℂ) :=
    funext fun s ↦ by
      rw [(qSmooth γ).toContinuousMap_toSobolev1 γ, SmoothPeriodic1D.lift_coe, qSmooth_apply,
        γ.frenet_p_eq s]; push_cast; ring
  rw [hpt, intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (γ.p_differentiable s).hasDerivAt)
    (γ.p_contDiff.continuous_deriv (by simp) |>.intervalIntegrable 0 γ.ell)]
  have hper := γ.p_periodic 0; rw [zero_add] at hper; simp [hper]

/-- Quadratic form identity `(B_{0,0} p, p) = \frac{1}{2} \int_0^\ell \kappa(s)^2 q(s)^2 ds`. -/
theorem inner_zeroMode_pSmooth (γ : GeneratingCurve) :
    (⟪((pSmooth γ).modeSchrodinger γ 0 0).toLp, (pSmooth γ).toLp⟫_ℂ).re =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 * (γ.q s) ^ 2 := by
  rw [← (zeroModeDirichletEnergy_smooth γ (pSmooth γ)).2]
  refine congrArg ((1 / 2 : ℝ) * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
  rw [pSmooth_toFun_def, (γ.p_differentiable s).hasDerivAt.ofReal_comp.deriv, γ.frenet_p_eq s,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

/-- Quadratic form identity `(B_{0,0} q, q) = \frac{1}{2} \int_0^\ell \kappa(s)^2 p(s)^2 ds`. -/
theorem inner_zeroMode_qSmooth (γ : GeneratingCurve) :
    (⟪((qSmooth γ).modeSchrodinger γ 0 0).toLp, (qSmooth γ).toLp⟫_ℂ).re =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 * (γ.p s) ^ 2 := by
  rw [← (zeroModeDirichletEnergy_smooth γ (qSmooth γ)).2]
  refine congrArg ((1 / 2 : ℝ) * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
  rw [qSmooth_toFun_def, (γ.q_differentiable s).hasDerivAt.ofReal_comp.deriv, γ.frenet_q_eq s,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

/-- Sum of quadratic forms:
`(B_{0,0} p, p) + (B_{0,0} q, q) = \frac{1}{2} \int_0^\ell \kappa^2 ds`. -/
theorem inner_zeroMode_pSmooth_add_qSmooth (γ : GeneratingCurve) :
    (⟪((pSmooth γ).modeSchrodinger γ 0 0).toLp, (pSmooth γ).toLp⟫_ℂ).re +
      (⟪((qSmooth γ).modeSchrodinger γ 0 0).toLp, (qSmooth γ).toLp⟫_ℂ).re =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 := by
  have h1 : Continuous fun s : ℝ ↦ (γ.kappa s) ^ 2 * (γ.q s) ^ 2 :=
    (γ.kappa_continuous.pow 2).mul (γ.q_continuous.pow 2)
  have h2 : Continuous fun s : ℝ ↦ (γ.kappa s) ^ 2 * (γ.p s) ^ 2 :=
    (γ.kappa_continuous.pow 2).mul (γ.p_continuous.pow 2)
  rw [inner_zeroMode_pSmooth, inner_zeroMode_qSmooth, ← mul_add,
    ← intervalIntegral.integral_add (h1.intervalIntegrable 0 γ.ell)
      (h2.intervalIntegrable 0 γ.ell)]
  refine congrArg ((1 / 2 : ℝ) * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
  linear_combination (γ.kappa s) ^ 2 * γ.unitSpeed_pq s

/-- Hopf winding normalization `(p, p) + (q, q) = \int_0^\ell (p^2 + q^2) \kappa ds = 2\pi`. -/
theorem norm_sq_pSmooth_add_qSmooth (γ : GeneratingCurve) :
    ‖(pSmooth γ).toLp‖ ^ 2 + ‖(qSmooth γ).toLp‖ ^ 2 = 2 * Real.pi := by
  rw [← zeroModeKappaNormSq_toSobolev1, ← zeroModeKappaNormSq_toSobolev1,
    zeroModeKappaNormSq_eq_integral, zeroModeKappaNormSq_eq_integral]
  have hp : (fun s : ℝ ↦ ‖CircleSobolev.toContinuousMap γ.ell h12
      ((pSmooth γ).toSobolev1 γ) s‖ ^ 2 * γ.kappa s) = fun s ↦ (γ.p s) ^ 2 * γ.kappa s :=
    funext fun s ↦ by simp [(pSmooth γ).toContinuousMap_toSobolev1 γ, sq_abs]
  have hq : (fun s : ℝ ↦ ‖CircleSobolev.toContinuousMap γ.ell h12
      ((qSmooth γ).toSobolev1 γ) s‖ ^ 2 * γ.kappa s) = fun s ↦ (γ.q s) ^ 2 * γ.kappa s :=
    funext fun s ↦ by simp [(qSmooth γ).toContinuousMap_toSobolev1 γ, sq_abs]
  have hc1 : Continuous fun s : ℝ ↦ (γ.p s) ^ 2 * γ.kappa s :=
    (γ.p_continuous.pow 2).mul γ.kappa_continuous
  have hc2 : Continuous fun s : ℝ ↦ (γ.q s) ^ 2 * γ.kappa s :=
    (γ.q_continuous.pow 2).mul γ.kappa_continuous
  rw [hp, hq, ← intervalIntegral.integral_add (hc1.intervalIntegrable 0 γ.ell)
      (hc2.intervalIntegrable 0 γ.ell),
    show (fun s : ℝ ↦ (γ.p s) ^ 2 * γ.kappa s + (γ.q s) ^ 2 * γ.kappa s) = γ.kappa from
      funext fun s ↦ by rw [← add_mul, γ.unitSpeed_pq s, one_mul],
    γ.integral_kappa_eq_two_pi]

/-- Curvature upper bound `\lambda_1(B_{0,0}) \le \frac{1}{4\pi} \int_0^\ell \kappa(s)^2 ds`. -/
theorem modeSchrodingerEigval_zero_zero_one_le (γ : GeneratingCurve) :
    modeSchrodingerEigval γ 0 0 1 ≤
      (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 := by
  have hray (v : SmoothPeriodic1D γ) (him : ∀ s, (v.toFun s).im = 0)
      (horth : ⟪(expW γ 0 0).toLp, v.toLp⟫_ℂ = 0) :
      modeSchrodingerEigval γ 0 0 1 * ‖v.toLp‖ ^ 2 ≤
        (⟪(v.modeSchrodinger γ 0 0).toLp, v.toLp⟫_ℂ).re := by
    by_cases hv : v = 0
    · subst hv; have hz : (0 : SmoothPeriodic1D γ).toLp = 0 :=
        (SmoothPeriodic1D.toLpLinearMap γ).map_zero; simp [hz]
    · obtain ⟨hpos, hmem⟩ := smooth_rayleigh_mem_variationalSet hv him horth
      rw [← zeroModeKappaNormSq_toSobolev1] at hpos
      have hm := (le_div_iff₀ hpos).mp <| (modeSchrodingerEigval_zero_zero_one_eq_sInf γ).trans_le
        (csInf_le (bddBelow_zeroModeVariationalSet γ) hmem)
      rwa [zeroModeKappaNormSq_toSobolev1, (zeroModeDirichletEnergy_smooth γ v).1,
        (zeroModeDirichletEnergy_smooth γ v).2] at hm
  have hp_mul := hray (pSmooth γ) (fun s ↦ by simp [pSmooth_apply]) (inner_expW_zero_pSmooth γ)
  have hq_mul := hray (qSmooth γ) (fun s ↦ by simp [qSmooth_apply]) (inner_expW_zero_qSmooth γ)
  have hsum : modeSchrodingerEigval γ 0 0 1 * (2 * Real.pi) ≤
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 := by
    rw [← norm_sq_pSmooth_add_qSmooth γ, mul_add, ← inner_zeroMode_pSmooth_add_qSmooth γ]
    exact add_le_add hp_mul hq_mul
  rw [show (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 =
      ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2) / (2 * Real.pi) by
      field_simp [Real.pi_ne_zero]; ring]
  exact (le_div_iff₀ Real.two_pi_pos).mpr hsum

private lemma kappa_eq_two_mul_eigval_of_eq (γ : GeneratingCurve)
    (heq : modeSchrodingerEigval γ 0 0 1 =
      (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2) :
    ∀ s : ℝ, γ.kappa s = 2 * modeSchrodingerEigval γ 0 0 1 := by
  let lam := modeSchrodingerEigval γ 0 0 1
  have hp_le := modeSchrodingerEigval_one_le_smooth γ 0 0 (pSmooth γ) (inner_expW_zero_pSmooth γ)
  have hq_le := modeSchrodingerEigval_one_le_smooth γ 0 0 (qSmooth γ) (inner_expW_zero_qSmooth γ)
  have hsum_lhs : lam * ‖(pSmooth γ).toLp‖ ^ 2 + lam * ‖(qSmooth γ).toLp‖ ^ 2 =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 := by
    rw [← mul_add, norm_sq_pSmooth_add_qSmooth]; dsimp only [lam]; rw [heq]
    field_simp [Real.pi_ne_zero]; ring
  have hsum_rhs := inner_zeroMode_pSmooth_add_qSmooth γ
  have hp_eq := eq_smul_of_modeSchrodingerEigval_one_eq_smooth γ 0 0 (pSmooth γ)
    (inner_expW_zero_pSmooth γ) (by linarith)
  have hq_eq := eq_smul_of_modeSchrodingerEigval_one_eq_smooth γ 0 0 (qSmooth γ)
    (inner_expW_zero_qSmooth γ) (by linarith)
  intro s
  have hdp2 : deriv (deriv (pSmooth γ).toFun) s =
      ((deriv γ.kappa s * γ.q s - (γ.kappa s) ^ 2 * γ.p s : ℝ) : ℂ) := by
    rw [show deriv (pSmooth γ).toFun = fun t ↦ ((deriv γ.p t : ℝ) : ℂ) from funext fun t ↦ by
      rw [pSmooth_toFun_def]; exact (γ.p_differentiable t).hasDerivAt.ofReal_comp.deriv]
    have hd_r : HasDerivAt (deriv γ.p) (deriv γ.kappa s * γ.q s + γ.kappa s * deriv γ.q s) s := by
      rw [funext γ.frenet_p_eq]
      exact (γ.kappa_differentiable s).hasDerivAt.mul (γ.q_differentiable s).hasDerivAt
    rw [hd_r.ofReal_comp.deriv, γ.frenet_q_eq s]; push_cast; ring
  have hdq2 : deriv (deriv (qSmooth γ).toFun) s =
      ((-deriv γ.kappa s * γ.p s - (γ.kappa s) ^ 2 * γ.q s : ℝ) : ℂ) := by
    rw [show deriv (qSmooth γ).toFun = fun t ↦ ((deriv γ.q t : ℝ) : ℂ) from funext fun t ↦ by
      rw [qSmooth_toFun_def]; exact (γ.q_differentiable t).hasDerivAt.ofReal_comp.deriv]
    have hd_r : HasDerivAt (deriv γ.q)
        (-deriv γ.kappa s * γ.p s + -γ.kappa s * deriv γ.p s) s := by
      rw [funext γ.frenet_q_eq]
      exact (γ.kappa_differentiable s).hasDerivAt.neg.mul (γ.p_differentiable s).hasDerivAt
    rw [hd_r.ofReal_comp.deriv, γ.frenet_p_eq s]; push_cast; ring
  have hps_c : (2 * (γ.kappa s : ℂ))⁻¹ *
      (-deriv (deriv (pSmooth γ).toFun) s + (potentialML γ 0 0 s : ℂ) * (pSmooth γ).toFun s) =
      (lam : ℂ) * (pSmooth γ).toFun s := congrFun (congrArg SmoothPeriodic1D.toFun hp_eq) s
  have hqs_c : (2 * (γ.kappa s : ℂ))⁻¹ *
      (-deriv (deriv (qSmooth γ).toFun) s + (potentialML γ 0 0 s : ℂ) * (qSmooth γ).toFun s) =
      (lam : ℂ) * (qSmooth γ).toFun s := congrFun (congrArg SmoothPeriodic1D.toFun hq_eq) s
  rw [potentialML_zero_zero, pSmooth_apply, hdp2] at hps_c
  rw [potentialML_zero_zero, qSmooth_apply, hdq2] at hqs_c
  have hps : (2 * γ.kappa s)⁻¹ * (-(deriv γ.kappa s * γ.q s - (γ.kappa s) ^ 2 * γ.p s)) =
      lam * γ.p s := Complex.ofReal_inj.mp (by push_cast; simpa using hps_c)
  have hqs : (2 * γ.kappa s)⁻¹ * (-(-deriv γ.kappa s * γ.p s - (γ.kappa s) ^ 2 * γ.q s)) =
      lam * γ.q s := Complex.ofReal_inj.mp (by push_cast; simpa using hqs_c)
  have hk_ne : γ.kappa s ≠ 0 := γ.kappa_ne_zero s
  have hp_ode : lam * (γ.p s) ^ 2 = (γ.kappa s / 2) * (γ.p s) ^ 2 -
      (1 / 2) * (deriv γ.kappa s / γ.kappa s) * (γ.p s * γ.q s) := by
    have h1 : 2 * γ.kappa s * (lam * γ.p s) = (γ.kappa s) ^ 2 * γ.p s - deriv γ.kappa s * γ.q s :=
      by field_simp [hk_ne] at hps; linarith
    field_simp [hk_ne]; linear_combination γ.p s * h1
  have hq_ode : lam * (γ.q s) ^ 2 = (γ.kappa s / 2) * (γ.q s) ^ 2 +
      (1 / 2) * (deriv γ.kappa s / γ.kappa s) * (γ.p s * γ.q s) := by
    have h1 : 2 * γ.kappa s * (lam * γ.q s) = (γ.kappa s) ^ 2 * γ.q s + deriv γ.kappa s * γ.p s :=
      by field_simp [hk_ne] at hqs; linarith
    field_simp [hk_ne]; linear_combination γ.q s * h1
  have hadd : lam * ((γ.p s) ^ 2 + (γ.q s) ^ 2) = (γ.kappa s / 2) * ((γ.p s) ^ 2 + (γ.q s) ^ 2) :=
    by linear_combination hp_ode + hq_ode
  rw [γ.unitSpeed_pq s, mul_one, mul_one] at hadd; linarith

/-- On a generating curve of constant curvature `κ ≡ c`, `\lambda_1(B_{0,0}) = c / 2` and
equality holds in the curvature upper bound. -/
theorem modeSchrodingerEigval_zero_zero_one_of_kappa_eq {γ : GeneratingCurve} {c : ℝ}
    (hκ : ∀ s, γ.kappa s = c) :
    modeSchrodingerEigval γ 0 0 1 = c / 2 ∧
      modeSchrodingerEigval γ 0 0 1 =
        (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 := by
  obtain ⟨_, hcell⟩ := γ.mul_ell_eq_two_pi_of_kappa_eq hκ
  have hint : (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 = c / 2 := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ by rw [hκ s]), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, show γ.ell * c ^ 2 = (c * γ.ell) * c by ring, hcell]
    field_simp [Real.pi_ne_zero]; ring
  have heq : modeSchrodingerEigval γ 0 0 1 = c / 2 := le_antisymm
    ((modeSchrodingerEigval_zero_zero_one_le γ).trans_eq hint)
    (circle_modeSchrodinger_eigenvalue_ge_smooth hκ 0 0
      (modeSchrodingerEigfun_ne_zero γ 0 0 1) (modeSchrodingerEigval_pos γ 0 0 0)
      (modeSchrodingerEigfun_modeSchrodinger_smul γ 0 0 1))
  exact ⟨heq, heq.trans hint.symm⟩

/-- Equality holds in `\lambda_1(B_{0,0}) \le \frac{1}{4\pi} \int_0^\ell \kappa^2 ds` if and only
if `γ` has constant curvature (`γ.IsCircle`). -/
theorem modeSchrodingerEigval_zero_zero_one_eq_iff_isCircle (γ : GeneratingCurve) :
    modeSchrodingerEigval γ 0 0 1 =
      (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 ↔ γ.IsCircle :=
  ⟨fun heq ↦ ⟨2 * modeSchrodingerEigval γ 0 0 1, kappa_eq_two_mul_eigval_of_eq γ heq⟩,
   fun ⟨_, hκ⟩ ↦ (modeSchrodingerEigval_zero_zero_one_of_kappa_eq hκ).2⟩

/-- Equality holds in `\lambda_1(B_{0,0}) \le \frac{1}{4\pi} \int_0^\ell \kappa^2 ds` if and only
if `\kappa(s) = 2 \lambda_1(B_{0,0})` for all `s`. -/
theorem modeSchrodingerEigval_zero_zero_one_eq_iff_kappa_const (γ : GeneratingCurve) :
    modeSchrodingerEigval γ 0 0 1 =
      (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 ↔
      ∀ s : ℝ, γ.kappa s = 2 * modeSchrodingerEigval γ 0 0 1 :=
  ⟨kappa_eq_two_mul_eigval_of_eq γ,
   fun hκ ↦ (modeSchrodingerEigval_zero_zero_one_of_kappa_eq hκ).2⟩

/-- Equality holds in `\lambda_1(B_{0,0}) \le \frac{1}{4\pi} \int_0^\ell \kappa^2 ds` if and only
if `γ` traces a circle in `ℝ²` of radius `1 / (2 \lambda_1(B_{0,0}))`. -/
theorem modeSchrodingerEigval_zero_zero_one_eq_iff_circle_radius (γ : GeneratingCurve) :
    modeSchrodingerEigval γ 0 0 1 =
      (1 / (4 * Real.pi)) * ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 ↔
      ∃ x₀ y₀ : ℝ, ∀ s : ℝ, (γ.xi s - x₀) ^ 2 + (γ.eta s - y₀) ^ 2 =
        (1 / (2 * modeSchrodingerEigval γ 0 0 1)) ^ 2 := by
  let lam := modeSchrodingerEigval γ 0 0 1
  have hlam_pos : 0 < lam := modeSchrodingerEigval_pos γ 0 0 0
  refine ⟨fun heq ↦ ?_, fun ⟨x₀, y₀, hrad⟩ ↦
    (modeSchrodingerEigval_zero_zero_one_eq_iff_isCircle γ).mpr
      ((GeneratingCurve.isCircle_iff_exists_circle_params γ).mpr
        ⟨x₀, y₀, 1 / (2 * lam), div_pos one_pos (mul_pos two_pos hlam_pos), hrad⟩)⟩
  have hκ := kappa_eq_two_mul_eigval_of_eq γ heq
  let c : ℝ := 2 * lam
  have hc_ne : c ≠ 0 := (mul_pos two_pos hlam_pos).ne'
  have hx_const (s : ℝ) : γ.xi s - c⁻¹ * γ.p s = γ.xi 0 - c⁻¹ * γ.p 0 :=
    is_const_of_deriv_eq_zero (γ.xi_differentiable.sub (γ.p_differentiable.const_mul c⁻¹))
      (fun t ↦ by
        have h := ((γ.xi_differentiable t).hasDerivAt.sub
          ((γ.p_differentiable t).hasDerivAt.const_mul c⁻¹)).deriv
        have hmul : c⁻¹ * (2 * lam * γ.q t) = γ.q t := by dsimp only [c]; field_simp [hc_ne]
        rw [← GeneratingCurve.q_apply, γ.frenet_p_eq t, hκ t, hmul, sub_self] at h; exact h) s 0
  have hy_const (s : ℝ) : γ.eta s + c⁻¹ * γ.q s = γ.eta 0 + c⁻¹ * γ.q 0 :=
    is_const_of_deriv_eq_zero (γ.eta_differentiable.add (γ.q_differentiable.const_mul c⁻¹))
      (fun t ↦ by
        have h := ((γ.eta_differentiable t).hasDerivAt.add
          ((γ.q_differentiable t).hasDerivAt.const_mul c⁻¹)).deriv
        have hmul : c⁻¹ * (-(2 * lam) * γ.p t) = -γ.p t := by dsimp only [c]; field_simp [hc_ne]
        rw [← GeneratingCurve.p_apply, γ.frenet_q_eq t, hκ t, hmul, add_neg_cancel] at h
        exact h) s 0
  refine ⟨γ.xi 0 - c⁻¹ * γ.p 0, γ.eta 0 + c⁻¹ * γ.q 0, fun s ↦ ?_⟩
  rw [show γ.xi s - (γ.xi 0 - c⁻¹ * γ.p 0) = c⁻¹ * γ.p s by linarith [hx_const s],
    show γ.eta s - (γ.eta 0 + c⁻¹ * γ.q 0) = -c⁻¹ * γ.q s by linarith [hy_const s]]
  calc (c⁻¹ * γ.p s) ^ 2 + (-c⁻¹ * γ.q s) ^ 2 = c⁻¹ ^ 2 * ((γ.p s) ^ 2 + (γ.q s) ^ 2) := by ring
    _ = (1 / (2 * lam)) ^ 2 := by rw [γ.unitSpeed_pq s, mul_one, one_div]

end Papers.arxiv_2110_06704
end
