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

public import Papers.arxiv_2110_06704.ReinhardtHypersurface
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Kohn Laplacian, Mode Reduction, and Fourier Decomposition

Formalizes Section 2 of Dall'Ara and Son (*An upper bound for the first positive eigenvalue of
the Kohn Laplacian on Reinhardt real hypersurfaces*, `arXiv:2110.06704v1`) under standard Lean
axioms: weighted spaces $L^2(\mathbb{R}/\ell\mathbb{Z}, \kappa\,ds)$ and $L^2(M, dV)$, CR
operators $Z_1$, $Z_{\bar 1}$, $\Box_b$, 1D Schr\"odinger operators $B_{m,l}$, integration by
parts, and the Fourier decomposition $L^2(M, dV) = \bigoplus_{m,l \in \mathbb{Z}} H_{m,l}$.

## Source correspondence & errata

`main.tex` (lines 185–313, zero errata):
* Fourier decomposition (`195–208`) -> `modeEmbed`, `modeSubspace`, `fourierModeProj`,
  `iSup_modeSubspace_closure_eq_top`.
* `prop:21` (`210–221`, `\label{e:boxform}`, `\label{kerB}`) -> `kohnLaplacian_fourierMode`,
  `kohnLaplacian_fourierMode_eq_zero_iff`, `kohnLaplacian_mode_mem_modeSubspace`.
* Frame & integration by parts (`227–304`) -> `kohnLaplacian_eq_factorized`,
  `integral_kohnLaplacian_mul_star`, `integral_modeSchrodinger_mul_star`.
-/

@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace

namespace Papers.arxiv_2110_06704
local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Measures and L² spaces on ℝ/ℓℤ and M -/

namespace GeneratingCurve
/-- Curvature function `κ` lifted to `AddCircle γ.ell`. -/
def kappaLift (γ : GeneratingCurve) : AddCircle γ.ell → ℝ := γ.kappa_periodic.lift
/-- Tangent component `p = η'` lifted to `AddCircle γ.ell`. -/
def pLift (γ : GeneratingCurve) : AddCircle γ.ell → ℝ := γ.p_periodic.lift
/-- Tangent component `q = ξ'` lifted to `AddCircle γ.ell`. -/
def qLift (γ : GeneratingCurve) : AddCircle γ.ell → ℝ := γ.q_periodic.lift
@[simp] theorem kappaLift_coe (γ : GeneratingCurve) (s : ℝ) :
    γ.kappaLift (s : AddCircle γ.ell) = γ.kappa s := rfl
@[simp] theorem pLift_coe (γ : GeneratingCurve) (s : ℝ) :
    γ.pLift (s : AddCircle γ.ell) = γ.p s := rfl
@[simp] theorem qLift_coe (γ : GeneratingCurve) (s : ℝ) :
    γ.qLift (s : AddCircle γ.ell) = γ.q s := rfl
theorem kappaLift_continuous (γ : GeneratingCurve) : Continuous γ.kappaLift :=
  γ.kappa_continuous.quotient_liftOn' _
theorem pLift_continuous (γ : GeneratingCurve) : Continuous γ.pLift :=
  γ.p_continuous.quotient_liftOn' _
theorem qLift_continuous (γ : GeneratingCurve) : Continuous γ.qLift :=
  γ.q_continuous.quotient_liftOn' _
theorem kappaLift_pos (γ : GeneratingCurve) (s : AddCircle γ.ell) : 0 < γ.kappaLift s := by
  induction s using QuotientAddGroup.induction_on with | H t => exact γ.kappa_pos t
theorem kappaLift_ne_zero (γ : GeneratingCurve) (s : AddCircle γ.ell) : γ.kappaLift s ≠ 0 :=
  (γ.kappaLift_pos s).ne'
theorem exists_kappa_bounds (γ : GeneratingCurve) : ∃ κmin κmax : ℝ, 0 < κmin ∧
    ∀ s : AddCircle γ.ell, κmin ≤ γ.kappaLift s ∧ γ.kappaLift s ≤ κmax := by
  obtain ⟨s₁, _, h₁⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty γ.kappaLift_continuous.continuousOn
  obtain ⟨s₂, _, h₂⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty γ.kappaLift_continuous.continuousOn
  exact ⟨γ.kappaLift s₁, γ.kappaLift s₂, γ.kappaLift_pos s₁,
    fun s ↦ ⟨h₁ (Set.mem_univ s), h₂ (Set.mem_univ s)⟩⟩
end GeneratingCurve
/-- Arc-length Lebesgue measure on `AddCircle T` of total mass `T`. -/
def circleLenMeasure (T : ℝ) [Fact (0 < T)] : Measure (AddCircle T) :=
  ENNReal.ofReal T • AddCircle.haarAddCircle
theorem circleLenMeasure_eq_volume (T : ℝ) [Fact (0 < T)] :
    circleLenMeasure T = (volume : Measure (AddCircle T)) :=
  (AddCircle.volume_eq_smul_haarAddCircle (T := T)).symm
instance isFiniteMeasure_circleLenMeasure (T : ℝ) [Fact (0 < T)] :
    IsFiniteMeasure (circleLenMeasure T) := by rw [circleLenMeasure_eq_volume]; infer_instance
instance neZero_circleLenMeasure (T : ℝ) [Fact (0 < T)] : NeZero (circleLenMeasure T) := by
  rw [circleLenMeasure_eq_volume]; infer_instance
@[simp] theorem circleLenMeasure_univ (T : ℝ) [Fact (0 < T)] :
    circleLenMeasure T Set.univ = ENNReal.ofReal T := by
  rw [circleLenMeasure, smul_apply, measure_univ, smul_eq_mul, mul_one]
theorem integral_circleLenMeasure_eq_intervalIntegral {T : ℝ} [Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : AddCircle T → E) :
    ∫ x : AddCircle T, f x ∂circleLenMeasure T = ∫ x in (0 : ℝ)..T, f (x : AddCircle T) := by
  rw [circleLenMeasure_eq_volume, ← AddCircle.intervalIntegral_preimage T 0 f, zero_add]
theorem integral_circleLenMeasure_eq_smul_haar {T : ℝ} [hT : Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : AddCircle T → E) :
    ∫ x : AddCircle T, f x ∂circleLenMeasure T =
      T • ∫ x : AddCircle T, f x ∂AddCircle.haarAddCircle := by
  rw [circleLenMeasure, integral_smul_measure, ENNReal.toReal_ofReal hT.out.le]
/-- Curvature-weighted arc-length measure `κ(s) ds` on `AddCircle γ.ell`. -/
def kappaMeasure (γ : GeneratingCurve) : Measure (AddCircle γ.ell) :=
  (circleLenMeasure γ.ell).withDensity (fun s ↦ ENNReal.ofReal (γ.kappaLift s))
theorem kappaMeasure_univ (γ : GeneratingCurve) :
    kappaMeasure γ Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [kappaMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (γ.kappaLift_continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun s ↦ (γ.kappaLift_pos s).le),
    circleLenMeasure_eq_volume]; exact congrArg ENNReal.ofReal γ.integral_addCircle_kappa
instance isFiniteMeasure_kappaMeasure (γ : GeneratingCurve) : IsFiniteMeasure (kappaMeasure γ) where
  measure_univ_lt_top := by rw [kappaMeasure_univ]; exact ENNReal.ofReal_lt_top
instance neZero_kappaMeasure (γ : GeneratingCurve) : NeZero (kappaMeasure γ) where
  out h0 := by
    have h := congrArg (fun μ : Measure (AddCircle γ.ell) ↦ μ Set.univ) h0
    rw [kappaMeasure_univ, FunLike.coe_zero, Pi.zero_apply, ENNReal.ofReal_eq_zero] at h
    linarith [Real.two_pi_pos]
theorem integral_kappaMeasure {γ : GeneratingCurve} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : AddCircle γ.ell → E) :
    ∫ s : AddCircle γ.ell, f s ∂kappaMeasure γ =
      ∫ s : AddCircle γ.ell, γ.kappaLift s • f s ∂circleLenMeasure γ.ell := by
  rw [kappaMeasure, integral_withDensity_eq_integral_toReal_smul
    γ.kappaLift_continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun s ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (γ.kappaLift_pos s).le])
theorem kappaMeasure_ac_circleLen (γ : GeneratingCurve) :
    kappaMeasure γ ≪ circleLenMeasure γ.ell := withDensity_absolutelyContinuous _ _
theorem circleLen_ac_kappaMeasure (γ : GeneratingCurve) :
    circleLenMeasure γ.ell ≪ kappaMeasure γ :=
  withDensity_absolutelyContinuous' γ.kappaLift_continuous.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun s ↦ (ENNReal.ofReal_pos.mpr (γ.kappaLift_pos s)).ne')
theorem ae_kappaMeasure_eq_circleLen (γ : GeneratingCurve) :
    ae (kappaMeasure γ) = ae (circleLenMeasure γ.ell) :=
  le_antisymm (kappaMeasure_ac_circleLen γ).ae_le (circleLen_ac_kappaMeasure γ).ae_le
private lemma kappa_measure_sandwich (γ : GeneratingCurve) : ∃ κmin κmax : ℝ, 0 < κmin ∧
    0 < κmax ∧ circleLenMeasure γ.ell ≤ ENNReal.ofReal κmin⁻¹ • kappaMeasure γ ∧
      kappaMeasure γ ≤ ENNReal.ofReal κmax • circleLenMeasure γ.ell := by
  obtain ⟨κmin, κmax, hκmin, hκ⟩ := γ.exists_kappa_bounds
  have hle : kappaMeasure γ ≤ ENNReal.ofReal κmax • circleLenMeasure γ.ell := by
    rw [kappaMeasure, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun s ↦ ENNReal.ofReal_le_ofReal (hκ s).2)
  have hge : ENNReal.ofReal κmin • circleLenMeasure γ.ell ≤ kappaMeasure γ := by
    rw [kappaMeasure, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun s ↦ ENNReal.ofReal_le_ofReal (hκ s).1)
  refine ⟨κmin, κmax, hκmin, lt_of_lt_of_le hκmin ((hκ 0).1.trans (hκ 0).2), ?_, hle⟩
  rw [show circleLenMeasure γ.ell = ENNReal.ofReal κmin⁻¹ • (ENNReal.ofReal κmin •
      circleLenMeasure γ.ell) by rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκmin.le),
      inv_mul_cancel₀ hκmin.ne', ENNReal.ofReal_one, one_smul]]
  exact Measure.le_iff.mpr fun s _ ↦ by simp only [smul_apply, smul_eq_mul]; gcongr; exact hge s
theorem memLp_kappaMeasure_iff (γ : GeneratingCurve) {f : AddCircle γ.ell → ℂ} {p : ℝ≥0∞} :
    MemLp f p (kappaMeasure γ) ↔ MemLp f p (circleLenMeasure γ.ell) := by
  obtain ⟨_, _, _, _, hge_inv, hle⟩ := kappa_measure_sandwich γ
  exact ⟨fun hf ↦ (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hge_inv,
    fun hf ↦ (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hle⟩
/-- Parameter 3-torus `(ℝ/ℓℤ) × (ℝ/2πℤ) × (ℝ/2πℤ)` for `reinhardtHypersurface γ`. -/
abbrev MParam (γ : GeneratingCurve) : Type :=
  AddCircle γ.ell × AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
/-- Volume measure `dV = κ(s) ds dx dy` on `MParam γ`. -/
def volumeMeasureM (γ : GeneratingCurve) : Measure (MParam γ) :=
  (kappaMeasure γ).prod ((circleLenMeasure (2 * Real.pi)).prod (circleLenMeasure (2 * Real.pi)))
/-- Unweighted product Lebesgue measure `ds dx dy` on `MParam γ`. -/
def baseMeasureM (γ : GeneratingCurve) : Measure (MParam γ) :=
  (circleLenMeasure γ.ell).prod
    ((circleLenMeasure (2 * Real.pi)).prod (circleLenMeasure (2 * Real.pi)))
instance isFiniteMeasure_volumeMeasureM (γ : GeneratingCurve) :
    IsFiniteMeasure (volumeMeasureM γ) := by rw [volumeMeasureM]; infer_instance
instance isFiniteMeasure_baseMeasureM (γ : GeneratingCurve) :
    IsFiniteMeasure (baseMeasureM γ) := by rw [baseMeasureM]; infer_instance
theorem volumeMeasureM_eq_withDensity (γ : GeneratingCurve) : volumeMeasureM γ =
    (baseMeasureM γ).withDensity (fun p ↦ ENNReal.ofReal (γ.kappaLift p.1)) := by
  rw [volumeMeasureM, kappaMeasure, prod_withDensity_left
    γ.kappaLift_continuous.measurable.ennreal_ofReal, baseMeasureM]
theorem volumeMeasureM_univ (γ : GeneratingCurve) :
    volumeMeasureM γ Set.univ = ENNReal.ofReal (8 * Real.pi ^ 3) := by
  rw [volumeMeasureM, ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ,
    Measure.prod_prod, kappaMeasure_univ, circleLenMeasure_univ,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
theorem integral_volumeMeasureM_inv_kappa (γ : GeneratingCurve) (h : MParam γ → ℂ) :
    ∫ p : MParam γ, ((γ.kappaLift p.1 : ℂ)⁻¹ * h p) ∂volumeMeasureM γ =
      ∫ p : MParam γ, h p ∂baseMeasureM γ := by
  rw [volumeMeasureM_eq_withDensity]; change ∫ p : MParam γ, _ ∂((baseMeasureM γ).withDensity
    (fun p ↦ ENNReal.ofReal ((γ.kappaLift ∘ Prod.fst) p))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (γ.kappaLift_continuous.comp
    continuous_fst).measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have hkpos := γ.kappaLift_pos p.1; dsimp only [Function.comp_def]
  rw [ENNReal.toReal_ofReal hkpos.le, Complex.real_smul, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hkpos.ne'), one_mul]
/-- Weighted Hilbert space `L²(ℝ/ℓℤ, κ(s) ds)`. -/
abbrev L2CircleKappa (γ : GeneratingCurve) : Type := MeasureTheory.Lp ℂ 2 (kappaMeasure γ)
/-- Volume Hilbert space `L²(M, dV)` on `MParam γ`. -/
abbrev L2M (γ : GeneratingCurve) : Type := MeasureTheory.Lp ℂ 2 (volumeMeasureM γ)
private lemma norm_toLp_le_of_measure_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {C : ℝ} (hC : 0 < C) (hle : μ ≤ ENNReal.ofReal C • ν)
    (f : Lp ℂ 2 ν) (hf : MemLp (⇑f) 2 μ) : ‖hf.toLp f‖ ≤ C ^ (1 / 2 : ℝ) * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp, ← ENNReal.toReal_ofReal
    (Real.rpow_nonneg hC.le (1 / 2 : ℝ)), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
    ((eLpNorm_mono_measure (⇑f) hle).trans_eq (by rw [eLpNorm_smul_measure_of_ne_zero
      (ENNReal.ofReal_pos.mpr hC).ne', ← ENNReal.ofReal_rpow_of_pos hC]; simp))
/-- Linear map casting `Lp ℂ 2` classes across mutually compatible measures. -/
def lpCast {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (hνμ : ν ≪ μ)
    (hmem : ∀ f : Lp ℂ 2 μ, MemLp (⇑f) 2 ν) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν where
  toFun f := (hmem f).toLp f
  map_add' f g := Lp.ext <| (((hmem (f + g)).coeFn_toLp.and ((hmem f).coeFn_toLp.and
    (hmem g).coeFn_toLp)).and ((hνμ.ae_eq (Lp.coeFn_add f g)).and
    (Lp.coeFn_add ((hmem f).toLp f) ((hmem g).toLp g)))).mono fun s ⟨⟨h1, h2, h3⟩, h4, h5⟩ ↦ by
    simp only [Pi.add_apply] at h4 h5; rw [h1, h4, h5, h2, h3]
  map_smul' c f := Lp.ext <| (((hmem (c • f)).coeFn_toLp.and (hmem f).coeFn_toLp).and
    ((hνμ.ae_eq (Lp.coeFn_smul c f)).and (Lp.coeFn_smul c ((hmem f).toLp f)))).mono
    fun s ⟨⟨h1, h2⟩, h3, h4⟩ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h3 h4 ⊢; rw [h1, h3, h4, h2]
/-- Continuous linear equivalence identifying `L2CircleKappa γ` with
`Lp ℂ 2 (circleLenMeasure γ.ell)`. -/
def L2CircleKappaEquiv (γ : GeneratingCurve) :
    L2CircleKappa γ ≃L[ℂ] Lp ℂ 2 (circleLenMeasure γ.ell) :=
  let m1 := fun f : L2CircleKappa γ ↦ (memLp_kappaMeasure_iff γ).mp (Lp.memLp f)
  let m2 := fun f : Lp ℂ 2 (circleLenMeasure γ.ell) ↦ (memLp_kappaMeasure_iff γ).mpr (Lp.memLp f)
  let toFun := lpCast (circleLen_ac_kappaMeasure γ) m1
  let invFun := lpCast (kappaMeasure_ac_circleLen γ) m2
  { toFun := toFun, invFun := invFun, map_add' := toFun.map_add, map_smul' := toFun.map_smul
    left_inv := fun f ↦ Lp.ext <| ((m2 (toFun f)).coeFn_toLp).trans
      ((kappaMeasure_ac_circleLen γ).ae_eq (m1 f).coeFn_toLp)
    right_inv := fun f ↦ Lp.ext <| ((m1 (invFun f)).coeFn_toLp).trans
      ((circleLen_ac_kappaMeasure γ).ae_eq (m2 f).coeFn_toLp)
    continuous_toFun := by
      obtain ⟨κmin, _, hκmin, _, hge_inv, _⟩ := kappa_measure_sandwich γ
      exact (toFun.mkContinuous (κmin⁻¹ ^ (1 / 2 : ℝ))
        fun f ↦ norm_toLp_le_of_measure_le (inv_pos.mpr hκmin) hge_inv f (m1 f)).continuous
    continuous_invFun := by
      obtain ⟨_, κmax, _, hκmax, _, hle⟩ := kappa_measure_sandwich γ
      exact (invFun.mkContinuous (κmax ^ (1 / 2 : ℝ))
        fun f ↦ norm_toLp_le_of_measure_le hκmax hle f (m2 f)).continuous }
/-! ### Part 2: Smooth periodic functions and CR differential operators -/

theorem periodic_deriv_complex {f : ℝ → ℂ} {T : ℝ} (hf : Differentiable ℝ f)
    (hper : Function.Periodic f T) : Function.Periodic (deriv f) T := fun s ↦ by
  have h := (hf (s + T)).hasDerivAt.scomp s ((hasDerivAt_id' s).add_const T)
  rw [one_smul, show (f ∘ fun x : ℝ ↦ x + T) = f from funext hper] at h; exact h.deriv.symm
lemma periodic_lift₂ {T₂ T₃ : ℝ} {α : Type*} (g : ℝ → ℝ → α)
    (h₂ : ∀ x y, g (x + T₂) y = g x y) (h₃ : ∀ x y, g x (y + T₃) = g x y)
    (y₀ : AddCircle T₃) : Function.Periodic (fun x ↦ Function.Periodic.lift (h₃ x) y₀) T₂ := by
  induction y₀ using QuotientAddGroup.induction_on with | H y => exact (h₂ · y)
lemma periodic_lift₁ {T₁ T₂ T₃ : ℝ} {α : Type*} (f : ℝ → ℝ → ℝ → α)
    (h₁ : ∀ s x y, f (s + T₁) x y = f s x y) (h₂ : ∀ s x y, f s (x + T₂) y = f s x y)
    (h₃ : ∀ s x y, f s x (y + T₃) = f s x y) (xy : AddCircle T₂ × AddCircle T₃) :
    Function.Periodic (fun s ↦
      Function.Periodic.lift (periodic_lift₂ (f s) (h₂ s) (h₃ s) xy.2) xy.1) T₁ := by
  rcases xy with ⟨x₀, y₀⟩; induction x₀ using QuotientAddGroup.induction_on with | H x =>
  induction y₀ using QuotientAddGroup.induction_on with | H y => exact (h₁ · x y)
/-- Lift a triply periodic function `ℝ → ℝ → ℝ → α` to `AddCircle T₁ × AddCircle T₂ ×
AddCircle T₃`. -/
def liftPeriodic3 {T₁ T₂ T₃ : ℝ} {α : Type*} (f : ℝ → ℝ → ℝ → α)
    (h₁ : ∀ s x y, f (s + T₁) x y = f s x y) (h₂ : ∀ s x y, f s (x + T₂) y = f s x y)
    (h₃ : ∀ s x y, f s x (y + T₃) = f s x y) : AddCircle T₁ × AddCircle T₂ × AddCircle T₃ → α :=
  fun p ↦ Function.Periodic.lift (periodic_lift₁ f h₁ h₂ h₃ p.2) p.1
@[simp] theorem liftPeriodic3_coe {T₁ T₂ T₃ : ℝ} {α : Type*} (f : ℝ → ℝ → ℝ → α)
    (h₁ : ∀ s x y, f (s + T₁) x y = f s x y) (h₂ : ∀ s x y, f s (x + T₂) y = f s x y)
    (h₃ : ∀ s x y, f s x (y + T₃) = f s x y) (s x y : ℝ) : liftPeriodic3 f h₁ h₂ h₃
      ((s : AddCircle T₁), (x : AddCircle T₂), (y : AddCircle T₃)) = f s x y := rfl
theorem continuous_liftPeriodic3 {T₁ T₂ T₃ : ℝ} {α : Type*} [TopologicalSpace α]
    (f : ℝ → ℝ → ℝ → α) (h₁ : ∀ s x y, f (s + T₁) x y = f s x y)
    (h₂ : ∀ s x y, f s (x + T₂) y = f s x y) (h₃ : ∀ s x y, f s x (y + T₃) = f s x y)
    (hf : Continuous (fun t : ℝ × ℝ × ℝ ↦ f t.1 t.2.1 t.2.2)) :
    Continuous (liftPeriodic3 f h₁ h₂ h₃) := by
  have hq : IsOpenQuotientMap (fun t : ℝ × ℝ × ℝ ↦
      ((t.1 : AddCircle T₁), (t.2.1 : AddCircle T₂), (t.2.2 : AddCircle T₃))) :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk)
  rw [← hq.continuous_comp_iff]; convert hf using 1; ext ⟨s, x, y⟩; rfl
@[elab_as_elim]
private lemma MParam.ind {γ : GeneratingCurve} {P : MParam γ → Prop}
    (h : ∀ s x y : ℝ, P ((s : AddCircle γ.ell), (x : AddCircle (2 * Real.pi)),
      (y : AddCircle (2 * Real.pi)))) (p : MParam γ) : P p := by
  rcases p with ⟨s, x, y⟩; induction s using QuotientAddGroup.induction_on with | H s =>
  induction x using QuotientAddGroup.induction_on with | H x =>
  induction y using QuotientAddGroup.induction_on with | H y => exact h s x y
/-- Smooth `ℓ`-periodic complex-valued function on `ℝ/ℓℤ`. -/
@[ext] structure SmoothPeriodic1D (γ : GeneratingCurve) where
  /-- Underlying function `ℝ → ℂ`. -/ toFun : ℝ → ℂ
  /-- Smoothness on `ℝ`. -/ contDiff : ContDiff ℝ ∞ toFun
  /-- `γ.ell`-periodicity. -/ periodic : Function.Periodic toFun γ.ell
namespace SmoothPeriodic1D
variable {γ : GeneratingCurve}
/-- Pointwise unary operation on `SmoothPeriodic1D γ`. -/
def unOp (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (u : SmoothPeriodic1D γ) : SmoothPeriodic1D γ :=
  ⟨fun s ↦ f (u.toFun s), hf.comp u.contDiff, fun s ↦ by simp [u.periodic s]⟩
/-- Pointwise binary operation on `SmoothPeriodic1D γ`. -/
def binOp (f : ℂ → ℂ → ℂ) (hf : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ f p.1 p.2))
    (u v : SmoothPeriodic1D γ) : SmoothPeriodic1D γ :=
  ⟨fun s ↦ f (u.toFun s) (v.toFun s), hf.comp (u.contDiff.prodMk v.contDiff),
    fun s ↦ by simp [u.periodic s, v.periodic s]⟩
theorem toFun_injective : Function.Injective (toFun : SmoothPeriodic1D γ → ℝ → ℂ) :=
  fun _ _ h ↦ SmoothPeriodic1D.ext h
instance : Zero (SmoothPeriodic1D γ) := ⟨⟨0, contDiff_const, fun _ ↦ rfl⟩⟩
instance : Add (SmoothPeriodic1D γ) := ⟨binOp (· + ·) (contDiff_fst.add contDiff_snd)⟩
instance : Neg (SmoothPeriodic1D γ) := ⟨unOp (-·) contDiff_neg⟩
instance : Sub (SmoothPeriodic1D γ) := ⟨binOp (· - ·) (contDiff_fst.sub contDiff_snd)⟩
instance : SMul ℕ (SmoothPeriodic1D γ) := ⟨fun n ↦ unOp ((n : ℂ) * ·)
  (contDiff_const.mul contDiff_id)⟩
instance : SMul ℤ (SmoothPeriodic1D γ) := ⟨fun n ↦ unOp ((n : ℂ) * ·)
  (contDiff_const.mul contDiff_id)⟩
instance : SMul ℂ (SmoothPeriodic1D γ) := ⟨fun c ↦ unOp (c * ·) (contDiff_const.mul contDiff_id)⟩
instance : AddCommGroup (SmoothPeriodic1D γ) :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ funext fun s ↦ (nsmul_eq_mul n (u.toFun s)).symm)
    (fun u n ↦ funext fun s ↦ (zsmul_eq_mul (u.toFun s) n).symm)
instance : Module ℂ (SmoothPeriodic1D γ) :=
  toFun_injective.module ℂ { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)
@[simp] theorem toFun_add (u v : SmoothPeriodic1D γ) : (u + v).toFun = u.toFun + v.toFun := rfl
@[simp] theorem toFun_smul (c : ℂ) (u : SmoothPeriodic1D γ) :
    (c • u).toFun = fun s ↦ c * u.toFun s := rfl
theorem differentiable (v : SmoothPeriodic1D γ) : Differentiable ℝ v.toFun :=
  v.contDiff.differentiable (by simp)
theorem continuous (v : SmoothPeriodic1D γ) : Continuous v.toFun := v.contDiff.continuous
/-- Derivative of `v : SmoothPeriodic1D γ`. -/
def deriv (v : SmoothPeriodic1D γ) : SmoothPeriodic1D γ :=
  ⟨_root_.deriv v.toFun, v.contDiff.deriv' (n := ∞),
    periodic_deriv_complex v.differentiable v.periodic⟩
@[simp] theorem toFun_deriv (v : SmoothPeriodic1D γ) : v.deriv.toFun = _root_.deriv v.toFun := rfl
/-- Lift of `v : SmoothPeriodic1D γ` to `AddCircle γ.ell`. -/
def lift (v : SmoothPeriodic1D γ) : AddCircle γ.ell → ℂ := v.periodic.lift
@[simp] theorem lift_coe (v : SmoothPeriodic1D γ) (s : ℝ) :
    v.lift (s : AddCircle γ.ell) = v.toFun s := rfl
theorem continuous_lift (v : SmoothPeriodic1D γ) : Continuous v.lift :=
  v.continuous.quotient_liftOn' _
@[simp] theorem lift_add (u v : SmoothPeriodic1D γ) (s : AddCircle γ.ell) : (u + v).lift s =
    u.lift s + v.lift s := by induction s using QuotientAddGroup.induction_on with | H _ => rfl
@[simp] theorem lift_smul (c : ℂ) (v : SmoothPeriodic1D γ) (s : AddCircle γ.ell) : (c • v).lift s =
    c * v.lift s := by induction s using QuotientAddGroup.induction_on with | H _ => rfl
/-- Embed `v : SmoothPeriodic1D γ` into `L2CircleKappa γ`. -/
def toLp (v : SmoothPeriodic1D γ) : L2CircleKappa γ :=
  (v.continuous_lift.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).toLp v.lift
theorem coeFn_toLp (v : SmoothPeriodic1D γ) :
    (v.toLp : AddCircle γ.ell → ℂ) =ᵐ[kappaMeasure γ] v.lift := MemLp.coeFn_toLp _
theorem toLp_add (u v : SmoothPeriodic1D γ) : (u + v).toLp = u.toLp + v.toLp := Lp.ext <| by
  filter_upwards [(u + v).coeFn_toLp, u.coeFn_toLp, v.coeFn_toLp, Lp.coeFn_add u.toLp v.toLp]
    with s h1 h2 h3 h4; simp only [Pi.add_apply] at h4; rw [h1, h4, h2, h3, lift_add]
theorem toLp_smul (c : ℂ) (v : SmoothPeriodic1D γ) : (c • v).toLp = c • v.toLp := Lp.ext <| by
  filter_upwards [(c • v).coeFn_toLp, v.coeFn_toLp, Lp.coeFn_smul c v.toLp] with s h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h3; rw [h1, h3, h2, lift_smul]
end SmoothPeriodic1D
/-- Derivative of `v : SmoothPeriodic1D γ` lifted to `AddCircle γ.ell`. -/
def derivLift {γ : GeneratingCurve} (v : SmoothPeriodic1D γ) : AddCircle γ.ell → ℂ := v.deriv.lift
@[simp] theorem derivLift_coe {γ : GeneratingCurve} (v : SmoothPeriodic1D γ) (s : ℝ) :
    derivLift v (s : AddCircle γ.ell) = deriv v.toFun s := rfl
theorem continuous_derivLift {γ : GeneratingCurve} (v : SmoothPeriodic1D γ) :
    Continuous (derivLift v) := v.deriv.continuous_lift
/-- Smooth triply periodic function on `(ℝ/ℓℤ) × (ℝ/2πℤ) × (ℝ/2πℤ) ≃ M`. -/
@[ext] structure SmoothPeriodicM (γ : GeneratingCurve) where
  /-- Underlying function `ℝ → ℝ → ℝ → ℂ`. -/ toFun : ℝ → ℝ → ℝ → ℂ
  /-- Smoothness on `ℝ × ℝ × ℝ`. -/
  contDiff : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ ↦ toFun t.1 t.2.1 t.2.2)
  /-- `γ.ell`-periodicity in `s`. -/ periodic_s : ∀ s x y, toFun (s + γ.ell) x y = toFun s x y
  /-- `2π`-periodicity in `x`. -/ periodic_x : ∀ s x y, toFun s (x + 2 * Real.pi) y = toFun s x y
  /-- `2π`-periodicity in `y`. -/ periodic_y : ∀ s x y, toFun s x (y + 2 * Real.pi) = toFun s x y
namespace SmoothPeriodicM
variable {γ : GeneratingCurve}
/-- Pointwise unary operation on `SmoothPeriodicM γ`. -/
def unOp (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (u : SmoothPeriodicM γ) : SmoothPeriodicM γ :=
  ⟨fun s x y ↦ f (u.toFun s x y), hf.comp u.contDiff, fun s x y ↦ by simp [u.periodic_s s x y],
    fun s x y ↦ by simp [u.periodic_x s x y], fun s x y ↦ by simp [u.periodic_y s x y]⟩
/-- Pointwise binary operation on `SmoothPeriodicM γ`. -/
def binOp (f : ℂ → ℂ → ℂ) (hf : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ f p.1 p.2))
    (u v : SmoothPeriodicM γ) : SmoothPeriodicM γ :=
  ⟨fun s x y ↦ f (u.toFun s x y) (v.toFun s x y), hf.comp (u.contDiff.prodMk v.contDiff),
    fun s x y ↦ by simp [u.periodic_s s x y, v.periodic_s s x y],
    fun s x y ↦ by simp [u.periodic_x s x y, v.periodic_x s x y],
    fun s x y ↦ by simp [u.periodic_y s x y, v.periodic_y s x y]⟩
theorem toFun_injective : Function.Injective (toFun : SmoothPeriodicM γ → ℝ → ℝ → ℝ → ℂ) :=
  fun _ _ h ↦ SmoothPeriodicM.ext h
instance : Zero (SmoothPeriodicM γ) :=
  ⟨⟨0, contDiff_const, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩
instance : Add (SmoothPeriodicM γ) := ⟨binOp (· + ·) (contDiff_fst.add contDiff_snd)⟩
instance : Neg (SmoothPeriodicM γ) := ⟨unOp (-·) contDiff_neg⟩
instance : Sub (SmoothPeriodicM γ) := ⟨binOp (· - ·) (contDiff_fst.sub contDiff_snd)⟩
instance : Mul (SmoothPeriodicM γ) := ⟨binOp (· * ·) (contDiff_fst.mul contDiff_snd)⟩
instance : SMul ℕ (SmoothPeriodicM γ) :=
  ⟨fun n ↦ unOp ((n : ℂ) * ·) (contDiff_const.mul contDiff_id)⟩
instance : SMul ℤ (SmoothPeriodicM γ) :=
  ⟨fun n ↦ unOp ((n : ℂ) * ·) (contDiff_const.mul contDiff_id)⟩
instance : SMul ℂ (SmoothPeriodicM γ) :=
  ⟨fun c ↦ unOp (c * ·) (contDiff_const.mul contDiff_id)⟩
instance : AddCommGroup (SmoothPeriodicM γ) :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ funext fun s ↦ funext fun x ↦ funext fun y ↦ (nsmul_eq_mul n (u.toFun s x y)).symm)
    (fun u n ↦ funext fun s ↦ funext fun x ↦ funext fun y ↦ (zsmul_eq_mul (u.toFun s x y) n).symm)
instance : Module ℂ (SmoothPeriodicM γ) :=
  toFun_injective.module ℂ { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)
@[simp] theorem toFun_add (u v : SmoothPeriodicM γ) (s x y : ℝ) :
    (u + v).toFun s x y = u.toFun s x y + v.toFun s x y := rfl
@[simp] theorem toFun_sub (u v : SmoothPeriodicM γ) (s x y : ℝ) :
    (u - v).toFun s x y = u.toFun s x y - v.toFun s x y := rfl
@[simp] theorem toFun_neg (u : SmoothPeriodicM γ) (s x y : ℝ) :
    (-u).toFun s x y = -u.toFun s x y := rfl
@[simp] theorem toFun_mul (u v : SmoothPeriodicM γ) (s x y : ℝ) :
    (u * v).toFun s x y = u.toFun s x y * v.toFun s x y := rfl
@[simp] theorem toFun_smul (c : ℂ) (u : SmoothPeriodicM γ) (s x y : ℝ) :
    (c • u).toFun s x y = c * u.toFun s x y := rfl
/-- Embed a smooth `γ.ell`-periodic 1D function (independent of `x, y`) into `SmoothPeriodicM γ`. -/
def ofTimeFun (γ : GeneratingCurve) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f γ.ell) : SmoothPeriodicM γ :=
  ⟨fun s _ _ ↦ f s, hf.comp contDiff_fst, fun s _ _ ↦ hp s, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
/-- Embed a smooth real `γ.ell`-periodic function into `SmoothPeriodicM γ`. -/
def ofTimeRealFun (γ : GeneratingCurve) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f γ.ell) : SmoothPeriodicM γ :=
  ofTimeFun γ (fun s ↦ (f s : ℂ)) (Complex.ofRealCLM.contDiff.comp hf)
    (fun s ↦ by simp [hp s])
/-- Lift of `u : SmoothPeriodicM γ` to `MParam γ`. -/
def lift (u : SmoothPeriodicM γ) : MParam γ → ℂ :=
  liftPeriodic3 u.toFun u.periodic_s u.periodic_x u.periodic_y
@[simp] theorem lift_coe (u : SmoothPeriodicM γ) (s x y : ℝ) : u.lift ((s : AddCircle γ.ell),
    (x : AddCircle (2 * Real.pi)), (y : AddCircle (2 * Real.pi))) = u.toFun s x y := rfl
theorem continuous_lift (u : SmoothPeriodicM γ) : Continuous u.lift :=
  continuous_liftPeriodic3 u.toFun u.periodic_s u.periodic_x u.periodic_y u.contDiff.continuous
@[simp] theorem lift_add (u v : SmoothPeriodicM γ) (p : MParam γ) : (u + v).lift p =
    u.lift p + v.lift p := by induction p using MParam.ind with | h _ _ _ => rfl
@[simp] theorem lift_mul (u v : SmoothPeriodicM γ) (p : MParam γ) : (u * v).lift p =
    u.lift p * v.lift p := by induction p using MParam.ind with | h _ _ _ => rfl
@[simp] theorem lift_smul (c : ℂ) (u : SmoothPeriodicM γ) (p : MParam γ) : (c • u).lift p =
    c * u.lift p := by induction p using MParam.ind with | h _ _ _ => rfl
/-- Embed `u : SmoothPeriodicM γ` into `L2M γ`. -/
def toLp (u : SmoothPeriodicM γ) : L2M γ :=
  (u.continuous_lift.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).toLp u.lift
theorem coeFn_toLp (u : SmoothPeriodicM γ) : (u.toLp : MParam γ → ℂ) =ᵐ[volumeMeasureM γ] u.lift :=
  MemLp.coeFn_toLp _
theorem toLp_add (u v : SmoothPeriodicM γ) : (u + v).toLp = u.toLp + v.toLp := Lp.ext <| by
  filter_upwards [(u + v).coeFn_toLp, u.coeFn_toLp, v.coeFn_toLp, Lp.coeFn_add u.toLp v.toLp]
    with p h1 h2 h3 h4; simp only [Pi.add_apply] at h4; rw [h1, h4, h2, h3, lift_add]
theorem toLp_smul (c : ℂ) (u : SmoothPeriodicM γ) : (c • u).toLp = c • u.toLp := Lp.ext <| by
  filter_upwards [(c • u).coeFn_toLp, u.coeFn_toLp, Lp.coeFn_smul c u.toLp] with p h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h3; rw [h1, h3, h2, lift_smul]
end SmoothPeriodicM
/-- Partial derivative `∂_s u(s, x, y)`. -/
def partialS (u : ℝ → ℝ → ℝ → ℂ) (s x y : ℝ) : ℂ := deriv (fun t ↦ u t x y) s
/-- Partial derivative `∂_x u(s, x, y)`. -/
def partialX (u : ℝ → ℝ → ℝ → ℂ) (s x y : ℝ) : ℂ := deriv (fun t ↦ u s t y) x
/-- Partial derivative `∂_y u(s, x, y)`. -/
def partialY (u : ℝ → ℝ → ℝ → ℂ) (s x y : ℝ) : ℂ := deriv (fun t ↦ u s x t) y
private lemma ne_zero_of_add_one_le {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n) : n ≠ 0 := by
  intro h; rw [h] at hmn; cases m <;> simp at hmn
private lemma hasDerivAt_coord {u : ℝ → ℝ → ℝ → ℂ} {g : ℝ → ℝ × ℝ × ℝ}
    {g' : ℝ →L[ℝ] ℝ × ℝ × ℝ} {t₀ : ℝ}
    (hu : DifferentiableAt ℝ (fun t : ℝ × ℝ × ℝ ↦ u t.1 t.2.1 t.2.2) (g t₀))
    (hg : HasFDerivAt g g' t₀) : HasDerivAt (fun t ↦ u (g t).1 (g t).2.1 (g t).2.2)
      (fderiv ℝ (fun t : ℝ × ℝ × ℝ ↦ u t.1 t.2.1 t.2.2) (g t₀) (g' 1)) t₀ :=
  (hu.hasFDerivAt.comp t₀ hg).hasDerivAt
theorem contDiff_partialS {u : ℝ → ℝ → ℝ → ℂ} {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n)
    (hu : ContDiff ℝ n (fun t : ℝ × ℝ × ℝ ↦ u t.1 t.2.1 t.2.2)) :
    ContDiff ℝ m (fun t : ℝ × ℝ × ℝ ↦ partialS u t.1 t.2.1 t.2.2) := by
  rw [show (fun t : ℝ × ℝ × ℝ ↦ partialS u t.1 t.2.1 t.2.2) = fun t ↦ (fderiv ℝ (fun p : ℝ ×
      ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) t) (1, 0, 0) from funext fun ⟨s, x, y⟩ ↦ by simpa [partialS]
    using (hasDerivAt_coord (hu.differentiable (ne_zero_of_add_one_le hmn) (s, x, y))
      ((hasDerivAt_id' s).prodMk ((hasDerivAt_const s x).prodMk (hasDerivAt_const s y)))).deriv]
  exact (hu.fderiv_right hmn).clm_apply contDiff_const
theorem contDiff_partialX {u : ℝ → ℝ → ℝ → ℂ} {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n)
    (hu : ContDiff ℝ n (fun t : ℝ × ℝ × ℝ ↦ u t.1 t.2.1 t.2.2)) :
    ContDiff ℝ m (fun t : ℝ × ℝ × ℝ ↦ partialX u t.1 t.2.1 t.2.2) := by
  rw [show (fun t : ℝ × ℝ × ℝ ↦ partialX u t.1 t.2.1 t.2.2) = fun t ↦ (fderiv ℝ (fun p : ℝ ×
      ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) t) (0, 1, 0) from funext fun ⟨s, x, y⟩ ↦ by simpa [partialX]
    using (hasDerivAt_coord (hu.differentiable (ne_zero_of_add_one_le hmn) (s, x, y))
      ((hasDerivAt_const x s).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)))).deriv]
  exact (hu.fderiv_right hmn).clm_apply contDiff_const
theorem contDiff_partialY {u : ℝ → ℝ → ℝ → ℂ} {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n)
    (hu : ContDiff ℝ n (fun t : ℝ × ℝ × ℝ ↦ u t.1 t.2.1 t.2.2)) :
    ContDiff ℝ m (fun t : ℝ × ℝ × ℝ ↦ partialY u t.1 t.2.1 t.2.2) := by
  rw [show (fun t : ℝ × ℝ × ℝ ↦ partialY u t.1 t.2.1 t.2.2) = fun t ↦ (fderiv ℝ (fun p : ℝ ×
      ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) t) (0, 0, 1) from funext fun ⟨s, x, y⟩ ↦ by simpa [partialY]
    using (hasDerivAt_coord (hu.differentiable (ne_zero_of_add_one_le hmn) (s, x, y))
      ((hasDerivAt_const y s).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)))).deriv]
  exact (hu.fderiv_right hmn).clm_apply contDiff_const
theorem differentiableAt_s_of_contDiff {f : ℝ → ℝ → ℝ → ℂ} (hf : ContDiff ℝ 1
    (fun t : ℝ × ℝ × ℝ ↦ f t.1 t.2.1 t.2.2)) (s x y : ℝ) : DifferentiableAt ℝ (fun t ↦ f t x y) s :=
  (hasDerivAt_coord (hf.differentiable one_ne_zero (s, x, y)) ((hasDerivAt_id' s).prodMk
    ((hasDerivAt_const s x).prodMk (hasDerivAt_const s y)))).differentiableAt
theorem differentiableAt_x_of_contDiff {f : ℝ → ℝ → ℝ → ℂ} (hf : ContDiff ℝ 1
    (fun t : ℝ × ℝ × ℝ ↦ f t.1 t.2.1 t.2.2)) (s x y : ℝ) : DifferentiableAt ℝ (fun t ↦ f s t y) x :=
  (hasDerivAt_coord (hf.differentiable one_ne_zero (s, x, y)) ((hasDerivAt_const x s).prodMk
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)))).differentiableAt
theorem differentiableAt_y_of_contDiff {f : ℝ → ℝ → ℝ → ℂ} (hf : ContDiff ℝ 1
    (fun t : ℝ × ℝ × ℝ ↦ f t.1 t.2.1 t.2.2)) (s x y : ℝ) : DifferentiableAt ℝ (fun t ↦ f s x t) y :=
  (hasDerivAt_coord (hf.differentiable one_ne_zero (s, x, y)) ((hasDerivAt_const y s).prodMk
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)))).differentiableAt
/-- Partial derivative `∂_s u` as a `SmoothPeriodicM γ`. -/
def SmoothPeriodicM.dS {γ : GeneratingCurve} (u : SmoothPeriodicM γ) : SmoothPeriodicM γ :=
  ⟨partialS u.toFun, contDiff_partialS (by simp) u.contDiff, fun s x y ↦ periodic_deriv_complex
    (fun t ↦ differentiableAt_s_of_contDiff (u.contDiff.of_le (by simp)) t x y)
    (u.periodic_s · x y) s, fun s x y ↦ by simp only [partialS, show (fun t ↦ u.toFun t
      (x + 2 * Real.pi) y) = fun t ↦ u.toFun t x y from funext (u.periodic_x · x y)],
    fun s x y ↦ by simp only [partialS, show (fun t ↦ u.toFun t x (y + 2 * Real.pi)) =
      fun t ↦ u.toFun t x y from funext (u.periodic_y · x y)]⟩
/-- Partial derivative `∂_x u` as a `SmoothPeriodicM γ`. -/
def SmoothPeriodicM.dX {γ : GeneratingCurve} (u : SmoothPeriodicM γ) : SmoothPeriodicM γ :=
  ⟨partialX u.toFun, contDiff_partialX (by simp) u.contDiff, fun s x y ↦ by simp only [partialX,
      show (fun t ↦ u.toFun (s + γ.ell) t y) = fun t ↦ u.toFun s t y from funext
      (u.periodic_s s · y)], fun s x y ↦ periodic_deriv_complex (fun t ↦
      differentiableAt_x_of_contDiff (u.contDiff.of_le (by simp)) s t y) (u.periodic_x s · y) x,
    fun s x y ↦ by simp only [partialX, show (fun t ↦ u.toFun s t (y + 2 * Real.pi)) =
      fun t ↦ u.toFun s t y from funext (u.periodic_y s · y)]⟩
/-- Partial derivative `∂_y u` as a `SmoothPeriodicM γ`. -/
def SmoothPeriodicM.dY {γ : GeneratingCurve} (u : SmoothPeriodicM γ) : SmoothPeriodicM γ :=
  ⟨partialY u.toFun, contDiff_partialY (by simp) u.contDiff, fun s x y ↦ by simp only [partialY,
      show (fun t ↦ u.toFun (s + γ.ell) x t) = fun t ↦ u.toFun s x t from funext
      (u.periodic_s s x ·)], fun s x y ↦ by simp only [partialY, show (fun t ↦ u.toFun s
      (x + 2 * Real.pi) t) = fun t ↦ u.toFun s x t from funext (u.periodic_x s x ·)],
    fun s x y ↦ periodic_deriv_complex (fun t ↦ differentiableAt_y_of_contDiff
      (u.contDiff.of_le (by simp)) s x t) (u.periodic_y s x ·) y⟩
/-- Normalized CR differential operator `Z₁ = (2κ)^{-1/2} (∂_s - i q ∂_x - i p ∂_y)`. -/
def Z1Op (γ : GeneratingCurve) (u : ℝ → ℝ → ℝ → ℂ) (s x y : ℝ) : ℂ :=
  ((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) * (partialS u s x y -
    Complex.I * (γ.q s : ℂ) * partialX u s x y - Complex.I * (γ.p s : ℂ) * partialY u s x y)
/-- Conjugate CR differential operator `Z₁̄ = (2κ)^{-1/2} (∂_s + i q ∂_x + i p ∂_y)`. -/
def Z1BarOp (γ : GeneratingCurve) (u : ℝ → ℝ → ℝ → ℂ) (s x y : ℝ) : ℂ :=
  ((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) * (partialS u s x y +
    Complex.I * (γ.q s : ℂ) * partialX u s x y + Complex.I * (γ.p s : ℂ) * partialY u s x y)
/-- Tanaka–Webster connection component `ω_{\bar 1}{}^{\bar 1}(Z₁) = -ω₁¹(Z₁)`. -/
def omegaBar11Z1 (γ : GeneratingCurve) (s : ℝ) : ℂ :=
  -((deriv γ.kappa s / Real.sqrt (8 * γ.kappa s ^ 3) : ℝ) : ℂ)
/-- Kohn Laplacian `□_b u = -(Z₁(Z₁̄ u) - ω_{\bar 1}{}^{\bar 1}(Z₁) Z₁̄ u)`. -/
def kohnLaplacian (γ : GeneratingCurve) (u : ℝ → ℝ → ℝ → ℂ) (s x y : ℝ) : ℂ :=
  -(Z1Op γ (Z1BarOp γ u) s x y - omegaBar11Z1 γ s * Z1BarOp γ u s x y)
private lemma sq_inv_sqrt_two_kappa (γ : GeneratingCurve) (s : ℝ) :
    ((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) * ((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) =
      ((2 * γ.kappa s)⁻¹ : ℂ) := by
  have hkpos := γ.kappa_pos s; norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
private lemma hasDerivAt_inv_sqrt_two_kappa (γ : GeneratingCurve) (s : ℝ) :
    HasDerivAt (fun t ↦ ((Real.sqrt (2 * γ.kappa t))⁻¹ : ℂ))
      ((-(deriv γ.kappa s / (Real.sqrt (2 * γ.kappa s) * (2 * γ.kappa s))) : ℝ) : ℂ) s := by
  have hkpos := γ.kappa_pos s
  have hinv := (((γ.kappa_differentiable s).hasDerivAt.const_mul 2).sqrt (by positivity)).inv
    (Real.sqrt_ne_zero'.mpr (by positivity))
  rw [show -((2 * deriv γ.kappa s) / (2 * Real.sqrt (2 * γ.kappa s))) /
      Real.sqrt (2 * γ.kappa s) ^ 2 = -(deriv γ.kappa s / (Real.sqrt (2 * γ.kappa s) *
      (2 * γ.kappa s))) by rw [Real.sq_sqrt (by positivity)]; field_simp
        [Real.sqrt_ne_zero'.mpr (by positivity), hkpos.ne']] at hinv
  simpa only [Pi.inv_apply, Complex.ofReal_inv] using hinv.ofReal_comp
/-- Factorization of the Kohn Laplacian for any `C²` function `u` on `ℝ³`. -/
theorem kohnLaplacian_eq_factorized (γ : GeneratingCurve) (u : ℝ → ℝ → ℝ → ℂ)
    (hu : ContDiff ℝ 2 (fun t : ℝ × ℝ × ℝ ↦ u t.1 t.2.1 t.2.2)) (s x y : ℝ) :
    kohnLaplacian γ u s x y = -((2 * γ.kappa s)⁻¹ : ℂ) *
      (partialS (fun s' x' y' ↦ partialS u s' x' y' +
          Complex.I * (γ.q s' : ℂ) * partialX u s' x' y' +
          Complex.I * (γ.p s' : ℂ) * partialY u s' x' y') s x y -
        Complex.I * (γ.q s : ℂ) * partialX (fun s' x' y' ↦ partialS u s' x' y' +
          Complex.I * (γ.q s' : ℂ) * partialX u s' x' y' +
          Complex.I * (γ.p s' : ℂ) * partialY u s' x' y') s x y -
        Complex.I * (γ.p s : ℂ) * partialY (fun s' x' y' ↦ partialS u s' x' y' +
          Complex.I * (γ.q s' : ℂ) * partialX u s' x' y' +
          Complex.I * (γ.p s' : ℂ) * partialY u s' x' y') s x y) := by
  let F : ℝ → ℝ → ℝ → ℂ := fun s' x' y' ↦ partialS u s' x' y' +
    Complex.I * (γ.q s' : ℂ) * partialX u s' x' y' + Complex.I * (γ.p s' : ℂ) * partialY u s' x' y'
  have hF_cd : ContDiff ℝ 1 (fun t : ℝ × ℝ × ℝ ↦ F t.1 t.2.1 t.2.2) :=
    ((contDiff_partialS le_rfl hu).add ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((γ.q_contDiff.of_le (by simp)).comp contDiff_fst))).mul (contDiff_partialX le_rfl hu))).add
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((γ.p_contDiff.of_le (by simp)).comp contDiff_fst))).mul (contDiff_partialY le_rfl hu))
  set sq : ℂ := ((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ)
  set dk : ℂ := ((-(deriv γ.kappa s / (Real.sqrt (2 * γ.kappa s) * (2 * γ.kappa s))) : ℝ) : ℂ)
  have hkpos := γ.kappa_pos s; have hconn : sq * dk - omegaBar11Z1 γ s * sq = 0 := by
    dsimp only [sq, dk, omegaBar11Z1]
    rw [show Real.sqrt (8 * γ.kappa s ^ 3) = 2 * γ.kappa s * Real.sqrt (2 * γ.kappa s) by
      rw [show 8 * γ.kappa s ^ 3 = (2 * γ.kappa s) ^ 2 * (2 * γ.kappa s) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]; norm_cast; ring
  rw [kohnLaplacian, Z1Op,
    show partialS (Z1BarOp γ u) s x y = dk * F s x y + sq * partialS F s x y from
      ((hasDerivAt_inv_sqrt_two_kappa γ s).mul
        (differentiableAt_s_of_contDiff hF_cd s x y).hasDerivAt).deriv,
    show partialX (Z1BarOp γ u) s x y = sq * partialX F s x y from
      ((differentiableAt_x_of_contDiff hF_cd s x y).hasDerivAt.const_mul _).deriv,
    show partialY (Z1BarOp γ u) s x y = sq * partialY F s x y from
      ((differentiableAt_y_of_contDiff hF_cd s x y).hasDerivAt.const_mul _).deriv]
  calc -(sq * (dk * F s x y + sq * partialS F s x y - Complex.I * (γ.q s : ℂ) *
          (sq * partialX F s x y) - Complex.I * (γ.p s : ℂ) * (sq * partialY F s x y)) -
        omegaBar11Z1 γ s * (sq * F s x y))
    _ = -((sq * dk - omegaBar11Z1 γ s * sq) * F s x y + (sq * sq) *
          (partialS F s x y - Complex.I * (γ.q s : ℂ) * partialX F s x y -
            Complex.I * (γ.p s : ℂ) * partialY F s x y)) := by ring
    _ = _ := by rw [hconn, zero_mul, zero_add, sq_inv_sqrt_two_kappa]; ring

/-! ### Part 3: Proposition prop:21 (Mode reduction, kernel, and integration by parts) -/

/-- Effective 1D Schr\"odinger potential `V_{m,l}(s) = (l p + m q)² + κ (l q - m p)`. -/
def potentialML (γ : GeneratingCurve) (m l : ℤ) (s : ℝ) : ℝ :=
  ((l : ℝ) * γ.p s + (m : ℝ) * γ.q s) ^ 2 + γ.kappa s * ((l : ℝ) * γ.q s - (m : ℝ) * γ.p s)
/-- 1D Schr\"odinger operator `B_{m,l} v = (2κ)⁻¹ (-v'' + V_{m,l} v)`. -/
def modeSchrodinger (γ : GeneratingCurve) (m l : ℤ) (v : ℝ → ℂ) (s : ℝ) : ℂ :=
  ((2 * γ.kappa s)⁻¹ : ℂ) * (-deriv (deriv v) s + (potentialML γ m l s : ℂ) * v s)
/-- Fourier mode ansatz `u(s, x, y) = v(s) e^{i (m x + l y)}`. -/
def fourierModeFun (m l : ℤ) (v : ℝ → ℂ) (s x y : ℝ) : ℂ :=
  v s * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (l : ℂ) * (y : ℂ)))
private lemma hasDerivAt_fourierModeFun_x (m l : ℤ) (v : ℝ → ℂ) (s x y : ℝ) :
    HasDerivAt (fun t ↦ fourierModeFun m l v s t y)
      (Complex.I * (m : ℂ) * fourierModeFun m l v s x y) x :=
  ((((((hasDerivAt_id' x).ofReal_comp.const_mul (m : ℂ)).add_const
    ((l : ℂ) * (y : ℂ))).const_mul Complex.I).cexp).const_mul (v s)).congr_deriv
    (by dsimp only [fourierModeFun]; simp only [Complex.ofReal_one]; ring)
private lemma hasDerivAt_fourierModeFun_y (m l : ℤ) (v : ℝ → ℂ) (s x y : ℝ) :
    HasDerivAt (fun t ↦ fourierModeFun m l v s x t)
      (Complex.I * (l : ℂ) * fourierModeFun m l v s x y) y :=
  ((((((hasDerivAt_id' y).ofReal_comp.const_mul (l : ℂ)).const_add
    ((m : ℂ) * (x : ℂ))).const_mul Complex.I).cexp).const_mul (v s)).congr_deriv
    (by dsimp only [fourierModeFun]; simp only [Complex.ofReal_one]; ring)
/-- Action of `Z₁̄` on a Fourier mode `v(s) e^{i(mx + ly)}`. -/
theorem Z1BarOp_fourierMode (γ : GeneratingCurve) (m l : ℤ) (v : ℝ → ℂ) {s : ℝ}
    (hv : DifferentiableAt ℝ v s) (x y : ℝ) :
    Z1BarOp γ (fourierModeFun m l v) s x y = ((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) *
      (deriv v s - (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s : ℝ) : ℂ) * v s) *
      Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (l : ℂ) * (y : ℂ))) := by
  rw [Z1BarOp, show partialS (fourierModeFun m l v) s x y = deriv v s * Complex.exp (Complex.I *
      ((m : ℂ) * (x : ℂ) + (l : ℂ) * (y : ℂ))) from (hv.hasDerivAt.mul_const _).deriv,
    show partialX (fourierModeFun m l v) s x y = _ from
      (hasDerivAt_fourierModeFun_x m l v s x y).deriv,
    show partialY (fourierModeFun m l v) s x y = _ from
      (hasDerivAt_fourierModeFun_y m l v s x y).deriv]
  dsimp only [fourierModeFun]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
theorem contDiff_fourierModeFun (m l : ℤ) {v : ℝ → ℂ} {n : WithTop ℕ∞} (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun t : ℝ × ℝ × ℝ ↦ fourierModeFun m l v t.1 t.2.1 t.2.2) :=
  (hv.comp contDiff_fst).mul ((contDiff_const.mul ((contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).of_le le_top)).add
    (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_snd.comp contDiff_snd)).of_le le_top)))).cexp)
/-- Action of `□_b` on a `C²` Fourier mode `u(s, x, y) = v(s) e^{i(mx + ly)}`. -/
theorem kohnLaplacian_fourierMode (γ : GeneratingCurve) (m l : ℤ) (v : ℝ → ℂ)
    (hv : ContDiff ℝ 2 v) (s x y : ℝ) :
    kohnLaplacian γ (fourierModeFun m l v) s x y = modeSchrodinger γ m l v s *
      Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (l : ℂ) * (y : ℂ))) := by
  rw [kohnLaplacian_eq_factorized γ _ (contDiff_fourierModeFun m l hv) s x y]
  let α : ℝ → ℝ := fun t ↦ (l : ℝ) * γ.p t + (m : ℝ) * γ.q t
  let w : ℝ → ℂ := fun t ↦ deriv v t - (α t : ℂ) * v t
  rw [show (fun s' x' y' ↦ partialS (fourierModeFun m l v) s' x' y' +
      Complex.I * (γ.q s' : ℂ) * partialX (fourierModeFun m l v) s' x' y' +
      Complex.I * (γ.p s' : ℂ) * partialY (fourierModeFun m l v) s' x' y') =
      fourierModeFun m l w from by
    ext s' x' y'
    rw [show partialS (fourierModeFun m l v) s' x' y' = deriv v s' * Complex.exp (Complex.I *
        ((m : ℂ) * (x' : ℂ) + (l : ℂ) * (y' : ℂ))) from
        ((hv.differentiable (by norm_num) s').hasDerivAt.mul_const _).deriv,
      show partialX (fourierModeFun m l v) s' x' y' = _ from
        (hasDerivAt_fourierModeFun_x m l v s' x' y').deriv,
      show partialY (fourierModeFun m l v) s' x' y' = _ from
        (hasDerivAt_fourierModeFun_y m l v s' x' y').deriv]
    dsimp only [fourierModeFun, w, α]; push_cast; ring_nf; simp only [Complex.I_sq]; ring]
  have hv1 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) v := hv
  have hα : HasDerivAt α (γ.kappa s * ((l : ℝ) * γ.q s - (m : ℝ) * γ.p s)) s :=
    ((((γ.p_differentiable s).hasDerivAt.const_mul (l : ℝ)).add
      ((γ.q_differentiable s).hasDerivAt.const_mul (m : ℝ))).congr_deriv
      (by rw [γ.frenet_p_eq s, γ.frenet_q_eq s]; ring))
  have hw : HasDerivAt w (deriv (deriv v) s - ((γ.kappa s * ((l : ℝ) * γ.q s -
      (m : ℝ) * γ.p s) : ℝ) : ℂ) * v s - (α s : ℂ) * deriv v s) s :=
    (((hv1.deriv').differentiable one_ne_zero s).hasDerivAt.sub (hα.ofReal_comp.mul
      (hv.differentiable (by norm_num) s).hasDerivAt)).congr_deriv (by push_cast; ring)
  rw [show partialS (fourierModeFun m l w) s x y = (deriv (deriv v) s - ((γ.kappa s * ((l : ℝ) *
        γ.q s - (m : ℝ) * γ.p s) : ℝ) : ℂ) * v s - (α s : ℂ) * deriv v s) *
        Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (l : ℂ) * (y : ℂ))) from
      (hw.mul_const _).deriv,
    show partialX (fourierModeFun m l w) s x y = _ from
      (hasDerivAt_fourierModeFun_x m l w s x y).deriv,
    show partialY (fourierModeFun m l w) s x y = _ from
      (hasDerivAt_fourierModeFun_y m l w s x y).deriv]
  dsimp only [fourierModeFun, w, modeSchrodinger, potentialML, α]; push_cast
  ring_nf; simp only [Complex.I_sq]; ring
/-- Fourier mode `v(s) e^{i(mx + ly)}` as a `SmoothPeriodicM γ`. -/
def SmoothPeriodicM.mode (γ : GeneratingCurve) (v : SmoothPeriodic1D γ) (m l : ℤ) :
    SmoothPeriodicM γ where
  toFun := fourierModeFun m l v.toFun; contDiff := contDiff_fourierModeFun m l v.contDiff
  periodic_s s x y := by simp only [fourierModeFun, v.periodic s]
  periodic_x s x y := by
    dsimp only [fourierModeFun]; rw [show Complex.I * ((m : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) +
        (l : ℂ) * (y : ℂ)) = Complex.I * ((m : ℂ) * (x : ℂ) + (l : ℂ) * (y : ℂ)) + (m : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  periodic_y s x y := by
    dsimp only [fourierModeFun]; rw [show Complex.I * ((m : ℂ) * (x : ℂ) + (l : ℂ) *
        ((y + 2 * Real.pi : ℝ) : ℂ)) = Complex.I * ((m : ℂ) * (x : ℂ) + (l : ℂ) * (y : ℂ)) +
        (l : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
/-- `modeSchrodinger γ m l v` as a `SmoothPeriodic1D γ`. -/
def SmoothPeriodic1D.modeSchrodinger (γ : GeneratingCurve) (m l : ℤ) (v : SmoothPeriodic1D γ) :
    SmoothPeriodic1D γ where
  toFun := _root_.Papers.arxiv_2110_06704.modeSchrodinger γ m l v.toFun
  contDiff := by
    have hk : ContDiff ℝ ∞ (fun s ↦ ((2 * γ.kappa s)⁻¹ : ℂ)) := by
      rw [show (fun s ↦ ((2 * γ.kappa s)⁻¹ : ℂ)) = Complex.ofRealCLM ∘ (fun s ↦
        (2 * γ.kappa s)⁻¹) from funext fun _ ↦ by simp [Complex.ofRealCLM_apply]]
      exact Complex.ofRealCLM.contDiff.comp (((contDiff_const (c := (2 : ℝ))).mul
        γ.kappa_contDiff).inv fun s ↦ mul_ne_zero two_ne_zero (γ.kappa_ne_zero s))
    have hpot : ContDiff ℝ ∞ (fun s ↦ (potentialML γ m l s : ℂ)) := by
      rw [show (fun s ↦ (potentialML γ m l s : ℂ)) = Complex.ofRealCLM ∘ potentialML γ m l
        from funext fun _ ↦ by simp [Complex.ofRealCLM_apply]]
      exact Complex.ofRealCLM.contDiff.comp ((((contDiff_const (c := (l : ℝ))).mul
        γ.p_contDiff).add ((contDiff_const (c := (m : ℝ))).mul γ.q_contDiff)).pow 2 |>.add
        (γ.kappa_contDiff.mul (((contDiff_const (c := (l : ℝ))).mul γ.q_contDiff).sub
          ((contDiff_const (c := (m : ℝ))).mul γ.p_contDiff))))
    exact hk.mul (v.deriv.deriv.contDiff.neg.add (hpot.mul v.contDiff))
  periodic s := by
    dsimp only [_root_.Papers.arxiv_2110_06704.modeSchrodinger, potentialML]
    have hd2 : _root_.deriv (_root_.deriv v.toFun) (s + γ.ell) =
        _root_.deriv (_root_.deriv v.toFun) s := v.deriv.deriv.periodic s
    rw [γ.kappa_periodic s, γ.p_periodic s, γ.q_periodic s, v.periodic s, hd2]
/-- Lifted 1D Schr\"odinger operator `B_{m,l} v` on `AddCircle γ.ell`. -/
def modeSchrodingerLift (γ : GeneratingCurve) (m l : ℤ) (v : SmoothPeriodic1D γ) :
    AddCircle γ.ell → ℂ := (v.modeSchrodinger γ m l).lift
@[simp] theorem modeSchrodingerLift_coe (γ : GeneratingCurve) (m l : ℤ)
    (v : SmoothPeriodic1D γ) (s : ℝ) :
    modeSchrodingerLift γ m l v (s : AddCircle γ.ell) = modeSchrodinger γ m l v.toFun s := rfl
/-- Coefficient `i q(s)` in `SmoothPeriodicM γ`. -/
def cQ (γ : GeneratingCurve) : SmoothPeriodicM γ := SmoothPeriodicM.ofTimeFun γ
  (fun s ↦ Complex.I * (γ.q s : ℂ)) (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    γ.q_contDiff)) (fun s ↦ by simp [γ.q_periodic s])
/-- Coefficient `i p(s)` in `SmoothPeriodicM γ`. -/
def cP (γ : GeneratingCurve) : SmoothPeriodicM γ := SmoothPeriodicM.ofTimeFun γ
  (fun s ↦ Complex.I * (γ.p s : ℂ)) (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    γ.p_contDiff)) (fun s ↦ by simp [γ.p_periodic s])
/-- Coefficient `(2 κ(s))^{-1/2}` in `SmoothPeriodicM γ`. -/
def cInvSqrt2K (γ : GeneratingCurve) : SmoothPeriodicM γ := SmoothPeriodicM.ofTimeRealFun γ
  (fun s ↦ (Real.sqrt (2 * γ.kappa s))⁻¹) (by exact ((ContDiff.sqrt ((contDiff_const (c :=
    (2 : ℝ))).mul γ.kappa_contDiff) fun s ↦ mul_ne_zero two_ne_zero (γ.kappa_ne_zero s)).inv
    fun s ↦ Real.sqrt_ne_zero'.mpr (mul_pos two_pos (γ.kappa_pos s))))
  (fun s ↦ by simp [γ.kappa_periodic s])
/-- Real connection coefficient `-κ'(s) / √(8 κ(s)³)` in `SmoothPeriodicM γ`. -/
def cOmega11 (γ : GeneratingCurve) : SmoothPeriodicM γ := SmoothPeriodicM.ofTimeRealFun γ
  (fun s ↦ -(deriv γ.kappa s / Real.sqrt (8 * γ.kappa s ^ 3))) (by exact
    (((γ.kappa_contDiff.deriv' (n := ∞)).div (ContDiff.sqrt ((contDiff_const (c := (8 : ℝ))).mul
      (γ.kappa_contDiff.pow 3)) fun s ↦ mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0)
      (pow_ne_zero 3 (γ.kappa_ne_zero s))) fun s ↦ Real.sqrt_ne_zero'.mpr
      (mul_pos (by norm_num : (0 : ℝ) < 8) (pow_pos (γ.kappa_pos s) 3))).neg)) (fun s ↦ by
    have h := (γ.kappa_differentiable (s + γ.ell)).hasDerivAt.scomp s
      ((hasDerivAt_id' s).add_const _)
    rw [one_smul, show (γ.kappa ∘ (· + γ.ell)) = γ.kappa from funext γ.kappa_periodic] at h
    simp only [γ.kappa_periodic s, h.deriv.symm])
/-- Unnormalized `(0, 1)` derivative `(∂_s + i q ∂_x + i p ∂_y) u` in `SmoothPeriodicM γ`. -/
def L1BarSmooth {γ : GeneratingCurve} (u : SmoothPeriodicM γ) : SmoothPeriodicM γ :=
  u.dS + cQ γ * u.dX + cP γ * u.dY
/-- `Z₁̄ u` as a `SmoothPeriodicM γ`. -/
def SmoothPeriodicM.z1Bar (γ : GeneratingCurve) (u : SmoothPeriodicM γ) : SmoothPeriodicM γ :=
  cInvSqrt2K γ * L1BarSmooth u
/-- Apply `□_b` to a `SmoothPeriodicM γ`. -/
def SmoothPeriodicM.kohnLaplacian (γ : GeneratingCurve) (u : SmoothPeriodicM γ) :
    SmoothPeriodicM γ :=
  (fun zb : SmoothPeriodicM γ ↦
    -(cInvSqrt2K γ * (zb.dS - cQ γ * zb.dX - cP γ * zb.dY) - cOmega11 γ * zb)) (u.z1Bar γ)
/-- Lifted `Z₁̄ u` on `MParam γ`. -/
def Z1BarOpLift (γ : GeneratingCurve) (u : SmoothPeriodicM γ) : MParam γ → ℂ := (u.z1Bar γ).lift
/-- Lifted `□_b u` on `MParam γ`. -/
def kohnLaplacianLift (γ : GeneratingCurve) (u : SmoothPeriodicM γ) : MParam γ → ℂ :=
  (u.kohnLaplacian γ).lift
@[simp] theorem Z1BarOpLift_coe (γ : GeneratingCurve) (u : SmoothPeriodicM γ) (s x y : ℝ) :
    Z1BarOpLift γ u ((s : AddCircle γ.ell), (x : AddCircle (2 * Real.pi)),
      (y : AddCircle (2 * Real.pi))) = Z1BarOp γ u.toFun s x y := by
  dsimp only [Z1BarOpLift, SmoothPeriodicM.lift_coe, SmoothPeriodicM.z1Bar,
    SmoothPeriodicM.toFun_mul, SmoothPeriodicM.toFun_add, SmoothPeriodicM.binOp, cInvSqrt2K, cQ,
    cP, L1BarSmooth, SmoothPeriodicM.ofTimeRealFun, SmoothPeriodicM.ofTimeFun, SmoothPeriodicM.dS,
    SmoothPeriodicM.dX, SmoothPeriodicM.dY, Z1BarOp]; simp only [Complex.ofReal_inv]
@[simp] theorem kohnLaplacianLift_coe (γ : GeneratingCurve) (u : SmoothPeriodicM γ) (s x y : ℝ) :
    kohnLaplacianLift γ u ((s : AddCircle γ.ell), (x : AddCircle (2 * Real.pi)),
      (y : AddCircle (2 * Real.pi))) = kohnLaplacian γ u.toFun s x y := by
  have hzb : (u.z1Bar γ).toFun = Z1BarOp γ u.toFun := funext fun a ↦ funext fun b ↦
    funext fun c ↦ Z1BarOpLift_coe γ u a b c
  dsimp only [kohnLaplacianLift, SmoothPeriodicM.lift_coe, SmoothPeriodicM.kohnLaplacian,
    SmoothPeriodicM.toFun_neg, SmoothPeriodicM.toFun_sub, SmoothPeriodicM.toFun_mul,
    SmoothPeriodicM.unOp, SmoothPeriodicM.binOp, cInvSqrt2K, cQ, cP, cOmega11,
    SmoothPeriodicM.ofTimeRealFun, SmoothPeriodicM.ofTimeFun, SmoothPeriodicM.dS,
    SmoothPeriodicM.dX, SmoothPeriodicM.dY, kohnLaplacian, Z1Op, omegaBar11Z1]
  rw [hzb]; simp only [Complex.ofReal_neg, Complex.ofReal_inv]
theorem continuous_Z1BarOpLift (γ : GeneratingCurve) (u : SmoothPeriodicM γ) :
    Continuous (Z1BarOpLift γ u) := (u.z1Bar γ).continuous_lift
theorem continuous_kohnLaplacianLift (γ : GeneratingCurve) (u : SmoothPeriodicM γ) :
    Continuous (kohnLaplacianLift γ u) := (u.kohnLaplacian γ).continuous_lift
private lemma integrable_baseM {γ : GeneratingCurve} (a b : SmoothPeriodicM γ) :
    Integrable (fun p : MParam γ ↦ a.lift p * starRingEnd ℂ (b.lift p)) (baseMeasureM γ) :=
  (a.continuous_lift.mul (Complex.continuous_conj.comp
    b.continuous_lift)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma integral_sub_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b c : α → ℂ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    ∫ p, (a p - b p - c p) ∂μ = (∫ p, a p ∂μ - ∫ p, b p ∂μ) - ∫ p, c p ∂μ :=
  (integral_sub (ha.sub hb) hc).trans (congrArg (· - _) (integral_sub ha hb))
private lemma intervalIntegral_mul_star_deriv_add {T : ℝ} {f g f' g' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hfc' : Continuous f') (hgc' : Continuous g') (hfp : Function.Periodic f T)
    (hgp : Function.Periodic g T) :
    ∫ t in (0 : ℝ)..T, (f' t * starRingEnd ℂ (g t) + f t * starRingEnd ℂ (g' t)) = 0 := by
  have hint : IntervalIntegrable
      (fun t ↦ f' t * starRingEnd ℂ (g t) + f t * starRingEnd ℂ (g' t)) volume 0 T :=
    ((hfc'.mul (Complex.continuous_conj.comp (continuous_iff_continuousAt.mpr fun t ↦
        (hg t).continuousAt))).add ((continuous_iff_continuousAt.mpr fun t ↦
      (hf t).continuousAt).mul (Complex.continuous_conj.comp hgc'))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ ((hf t).mul (hg t).star).congr_deriv (by simp)) hint]
  simpa using sub_eq_zero.mpr (congrArg₂ (· * starRingEnd ℂ ·) (hfp 0) (hgp 0))
private lemma intervalIntegral_const_mul_deriv_add {T : ℝ} {c₀ : ℂ} {c f g f' g' : ℝ → ℂ}
    (hc : ∀ t, c t = c₀) (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hfc' : Continuous f') (hgc' : Continuous g') (hfp : Function.Periodic f T)
    (hgp : Function.Periodic g T) : ∫ t in (0 : ℝ)..T, (c t * f' t * starRingEnd ℂ (g t) +
      c t * f t * starRingEnd ℂ (g' t)) = 0 := by
  rw [show (fun t ↦ c t * f' t * starRingEnd ℂ (g t) + c t * f t * starRingEnd ℂ (g' t)) =
      fun t ↦ c₀ * (f' t * starRingEnd ℂ (g t) + f t * starRingEnd ℂ (g' t)) from funext fun t ↦ by
        rw [hc t]; ring, intervalIntegral.integral_const_mul,
    intervalIntegral_mul_star_deriv_add hf hg hfc' hgc' hfp hgp, mul_zero]
private lemma integrable_slice_xy {γ : GeneratingCurve} (a b c d e : SmoothPeriodicM γ)
    (s : AddCircle γ.ell) :
    Integrable (fun xy : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        a.lift (s, xy) * b.lift (s, xy) * starRingEnd ℂ (d.lift (s, xy)) +
        a.lift (s, xy) * c.lift (s, xy) * starRingEnd ℂ (e.lift (s, xy)))
      ((circleLenMeasure (2 * Real.pi)).prod (circleLenMeasure (2 * Real.pi))) :=
  ((((a * b).continuous_lift.mul (Complex.continuous_conj.comp d.continuous_lift)).add
    ((a * c).continuous_lift.mul (Complex.continuous_conj.comp e.continuous_lift))).comp
    (continuous_const.prodMk continuous_id :
      Continuous (fun xy ↦ (s, xy)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) |>.congr (ae_of_all _ fun _ ↦ by simp)
private lemma integral_baseMeasureM_partialS_mul_star {γ : GeneratingCurve}
    (F φ : SmoothPeriodicM γ) :
    ∫ p : MParam γ, F.dS.lift p * starRingEnd ℂ (φ.lift p) ∂baseMeasureM γ =
      -∫ p : MParam γ, F.lift p * starRingEnd ℂ (φ.dS.lift p) ∂baseMeasureM γ := by
  have h1 := integrable_baseM F.dS φ; have h2 := integrable_baseM F φ.dS
  refine eq_neg_of_add_eq_zero_left ((integral_add h1 h2).symm.trans ?_)
  rw [baseMeasureM, integral_prod_symm (fun p : MParam γ ↦
    F.dS.lift p * starRingEnd ℂ (φ.lift p) + F.lift p * starRingEnd ℂ (φ.dS.lift p)) (h1.add h2)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ⟨x0, y0⟩ ↦ ?_)
  induction x0 using QuotientAddGroup.induction_on with | H x =>
  induction y0 using QuotientAddGroup.induction_on with | H y =>
  dsimp only; rw [integral_circleLenMeasure_eq_intervalIntegral]
  simp only [SmoothPeriodicM.lift_coe, SmoothPeriodicM.dS, partialS]
  exact intervalIntegral_mul_star_deriv_add
    (fun s ↦ (differentiableAt_s_of_contDiff (F.contDiff.of_le (by simp)) s x y).hasDerivAt)
    (fun s ↦ (differentiableAt_s_of_contDiff (φ.contDiff.of_le (by simp)) s x y).hasDerivAt)
    ((contDiff_partialS (m := 0) (by simp) F.contDiff).continuous.comp (continuous_id.prodMk
      (continuous_const (y := (x, y))))) ((contDiff_partialS (m := 0) (by simp)
      φ.contDiff).continuous.comp (continuous_id.prodMk (continuous_const (y := (x, y)))))
    (F.periodic_s · x y) (φ.periodic_s · x y)
private lemma integral_baseMeasureM_partialX_mul_star {γ : GeneratingCurve}
    (F φ c : SmoothPeriodicM γ) (hc : ∀ s x y, c.toFun s x y = c.toFun s 0 0) :
    ∫ p : MParam γ, c.lift p * F.dX.lift p * starRingEnd ℂ (φ.lift p) ∂baseMeasureM γ =
      -∫ p : MParam γ, c.lift p * F.lift p * starRingEnd ℂ (φ.dX.lift p) ∂baseMeasureM γ := by
  have h1 := integrable_baseM (c * F.dX) φ; have h2 := integrable_baseM (c * F) φ.dX
  simp only [SmoothPeriodicM.lift_mul] at h1 h2
  refine eq_neg_of_add_eq_zero_left ((integral_add h1 h2).symm.trans ?_)
  rw [baseMeasureM, integral_prod (fun p : MParam γ ↦ c.lift p * F.dX.lift p *
    starRingEnd ℂ (φ.lift p) + c.lift p * F.lift p * starRingEnd ℂ (φ.dX.lift p)) (h1.add h2)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun s0 ↦ ?_)
  induction s0 using QuotientAddGroup.induction_on with | H s =>
  dsimp only; rw [integral_prod_symm _ (integrable_slice_xy c F.dX F φ φ.dX s)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y0 ↦ ?_)
  induction y0 using QuotientAddGroup.induction_on with | H y =>
  dsimp only; rw [integral_circleLenMeasure_eq_intervalIntegral]
  simp only [SmoothPeriodicM.lift_coe, SmoothPeriodicM.dX, partialX]
  exact intervalIntegral_const_mul_deriv_add (fun x ↦ hc s x y)
    (fun x ↦ (differentiableAt_x_of_contDiff (F.contDiff.of_le (by simp)) s x y).hasDerivAt)
    (fun x ↦ (differentiableAt_x_of_contDiff (φ.contDiff.of_le (by simp)) s x y).hasDerivAt)
    ((contDiff_partialX (m := 0) (by simp) F.contDiff).continuous.comp (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))) ((contDiff_partialX (m := 0) (by simp)
      φ.contDiff).continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    (F.periodic_x s · y) (φ.periodic_x s · y)
private lemma integral_baseMeasureM_partialY_mul_star {γ : GeneratingCurve}
    (F φ c : SmoothPeriodicM γ) (hc : ∀ s x y, c.toFun s x y = c.toFun s 0 0) :
    ∫ p : MParam γ, c.lift p * F.dY.lift p * starRingEnd ℂ (φ.lift p) ∂baseMeasureM γ =
      -∫ p : MParam γ, c.lift p * F.lift p * starRingEnd ℂ (φ.dY.lift p) ∂baseMeasureM γ := by
  have h1 := integrable_baseM (c * F.dY) φ; have h2 := integrable_baseM (c * F) φ.dY
  simp only [SmoothPeriodicM.lift_mul] at h1 h2
  refine eq_neg_of_add_eq_zero_left ((integral_add h1 h2).symm.trans ?_)
  rw [baseMeasureM, integral_prod (fun p : MParam γ ↦ c.lift p * F.dY.lift p *
    starRingEnd ℂ (φ.lift p) + c.lift p * F.lift p * starRingEnd ℂ (φ.dY.lift p)) (h1.add h2)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun s0 ↦ ?_)
  induction s0 using QuotientAddGroup.induction_on with | H s =>
  dsimp only; rw [integral_prod _ (integrable_slice_xy c F.dY F φ φ.dY s)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x0 ↦ ?_)
  induction x0 using QuotientAddGroup.induction_on with | H x =>
  dsimp only; rw [integral_circleLenMeasure_eq_intervalIntegral]
  simp only [SmoothPeriodicM.lift_coe, SmoothPeriodicM.dY, partialY]
  exact intervalIntegral_const_mul_deriv_add (fun y ↦ hc s x y)
    (fun y ↦ (differentiableAt_y_of_contDiff (F.contDiff.of_le (by simp)) s x y).hasDerivAt)
    (fun y ↦ (differentiableAt_y_of_contDiff (φ.contDiff.of_le (by simp)) s x y).hasDerivAt)
    ((contDiff_partialY (m := 0) (by simp) F.contDiff).continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))) ((contDiff_partialY (m := 0) (by simp)
      φ.contDiff).continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    (F.periodic_y s x ·) (φ.periodic_y s x ·)
/-- Integration by parts for `□_b`:
`∫_M (□_b u) \overline{φ} dV = ∫_M (Z₁̄ u) \overline{Z₁̄ φ} dV`. -/
theorem integral_kohnLaplacian_mul_star (γ : GeneratingCurve) (u φ : SmoothPeriodicM γ) :
    ∫ p : MParam γ, kohnLaplacianLift γ u p * starRingEnd ℂ (φ.lift p) ∂volumeMeasureM γ =
      ∫ p : MParam γ, Z1BarOpLift γ u p * starRingEnd ℂ (Z1BarOpLift γ φ p) ∂volumeMeasureM γ := by
  let F := L1BarSmooth u; let G := L1BarSmooth φ
  have hLHS_pt (p : MParam γ) : kohnLaplacianLift γ u p * starRingEnd ℂ (φ.lift p) =
      (γ.kappaLift p.1 : ℂ)⁻¹ * (-(1 / 2 : ℂ) * (F.dS.lift p * starRingEnd ℂ (φ.lift p) -
        (cQ γ).lift p * F.dX.lift p * starRingEnd ℂ (φ.lift p) -
        (cP γ).lift p * F.dY.lift p * starRingEnd ℂ (φ.lift p))) := by
    induction p using MParam.ind with | h s x y =>
    simp only [kohnLaplacianLift_coe, SmoothPeriodicM.lift_coe, GeneratingCurve.kappaLift_coe]
    dsimp only [F, L1BarSmooth, SmoothPeriodicM.toFun_add, SmoothPeriodicM.toFun_mul,
      SmoothPeriodicM.binOp, SmoothPeriodicM.dS, SmoothPeriodicM.dX, SmoothPeriodicM.dY, cQ, cP,
      SmoothPeriodicM.ofTimeFun]
    rw [kohnLaplacian_eq_factorized γ u.toFun (u.contDiff.of_le (by simp)) s x y]
    change -((2 * γ.kappa s)⁻¹ : ℂ) * (partialS (L1BarSmooth u).toFun s x y - Complex.I *
      (γ.q s : ℂ) * partialX (L1BarSmooth u).toFun s x y - Complex.I * (γ.p s : ℂ) *
      partialY (L1BarSmooth u).toFun s x y) * starRingEnd ℂ (φ.toFun s x y) = _
    dsimp only [L1BarSmooth, SmoothPeriodicM.toFun_add, SmoothPeriodicM.toFun_mul,
      SmoothPeriodicM.binOp, SmoothPeriodicM.dS, SmoothPeriodicM.dX, SmoothPeriodicM.dY, cQ, cP,
      SmoothPeriodicM.ofTimeFun]; ring
  have hRHS_pt (p : MParam γ) : Z1BarOpLift γ u p * starRingEnd ℂ (Z1BarOpLift γ φ p) =
      (γ.kappaLift p.1 : ℂ)⁻¹ * ((1 / 2 : ℂ) * (F.lift p * starRingEnd ℂ (G.lift p))) := by
    induction p using MParam.ind with | h s x y =>
    simp only [Z1BarOpLift_coe, SmoothPeriodicM.lift_coe, GeneratingCurve.kappaLift_coe]
    change (((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) * (L1BarSmooth u).toFun s x y) *
      starRingEnd ℂ (((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) * (L1BarSmooth φ).toFun s x y) = _
    rw [map_mul, map_inv₀, Complex.conj_ofReal, show (((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) *
        (L1BarSmooth u).toFun s x y) * (((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) *
        starRingEnd ℂ ((L1BarSmooth φ).toFun s x y)) = (((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ) *
        ((Real.sqrt (2 * γ.kappa s))⁻¹ : ℂ)) * ((L1BarSmooth u).toFun s x y *
        starRingEnd ℂ ((L1BarSmooth φ).toFun s x y)) by ring, sq_inv_sqrt_two_kappa]
    dsimp only [F, G]; ring
  rw [integral_congr_ae (ae_of_all _ hLHS_pt), integral_volumeMeasureM_inv_kappa,
    integral_congr_ae (ae_of_all _ hRHS_pt), integral_volumeMeasureM_inv_kappa,
    integral_const_mul, integral_const_mul]
  have hIX := integrable_baseM (cQ γ * F.dX) φ; have hIY := integrable_baseM (cP γ * F.dY) φ
  have hJX := integrable_baseM (cQ γ * F) φ.dX; have hJY := integrable_baseM (cP γ * F) φ.dY
  simp only [SmoothPeriodicM.lift_mul] at hIX hIY hJX hJY
  have hG_int : ∫ p : MParam γ, F.lift p * starRingEnd ℂ (G.lift p) ∂baseMeasureM γ =
      ∫ p : MParam γ, (F.lift p * starRingEnd ℂ (φ.dS.lift p) - (cQ γ).lift p * F.lift p *
        starRingEnd ℂ (φ.dX.lift p) - (cP γ).lift p * F.lift p * starRingEnd ℂ (φ.dY.lift p))
      ∂baseMeasureM γ := integral_congr_ae (ae_of_all _ fun p ↦ by
    induction p using MParam.ind with | h s x y =>
    simp only [SmoothPeriodicM.lift_coe]
    dsimp only [G, L1BarSmooth, SmoothPeriodicM.toFun_add, SmoothPeriodicM.toFun_mul,
      SmoothPeriodicM.binOp, SmoothPeriodicM.dS, SmoothPeriodicM.dX, SmoothPeriodicM.dY, cQ, cP,
      SmoothPeriodicM.ofTimeFun]
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal]; ring)
  rw [integral_sub_sub (integrable_baseM F.dS φ) hIX hIY, hG_int,
    integral_sub_sub (integrable_baseM F φ.dS) hJX hJY, integral_baseMeasureM_partialS_mul_star F φ,
    integral_baseMeasureM_partialX_mul_star F φ (cQ γ) (fun _ _ _ ↦ rfl),
    integral_baseMeasureM_partialY_mul_star F φ (cP γ) (fun _ _ _ ↦ rfl)]; ring
private lemma inner_kohnLaplacian_eq (γ : GeneratingCurve) (u φ : SmoothPeriodicM γ) :
    ⟪(u.kohnLaplacian γ).toLp, φ.toLp⟫_ℂ = starRingEnd ℂ (∫ p : MParam γ,
      kohnLaplacianLift γ u p * starRingEnd ℂ (φ.lift p) ∂volumeMeasureM γ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_conj]
  exact integral_congr_ae (((u.kohnLaplacian γ).coeFn_toLp.and φ.coeFn_toLp).mono fun p
    ⟨h1, h2⟩ ↦ by simp only [RCLike.inner_apply', h1, h2, kohnLaplacianLift, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm])
theorem inner_kohnLaplacian_symm (γ : GeneratingCurve) (u φ : SmoothPeriodicM γ) :
    ⟪(u.kohnLaplacian γ).toLp, φ.toLp⟫_ℂ = ⟪u.toLp, (φ.kohnLaplacian γ).toLp⟫_ℂ := by
  have h2 : ⟪u.toLp, (φ.kohnLaplacian γ).toLp⟫_ℂ =
      ∫ p : MParam γ, kohnLaplacianLift γ φ p * starRingEnd ℂ (u.lift p) ∂volumeMeasureM γ := by
    rw [MeasureTheory.L2.inner_def]; exact integral_congr_ae ((u.coeFn_toLp.and
      (φ.kohnLaplacian γ).coeFn_toLp).mono fun p ⟨h1, h2⟩ ↦ by
        simp only [RCLike.inner_apply', h1, h2, kohnLaplacianLift, mul_comm])
  rw [inner_kohnLaplacian_eq, h2, integral_kohnLaplacian_mul_star, integral_kohnLaplacian_mul_star,
    ← integral_conj]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [mul_comm])
theorem kohnLaplacian_nonneg (γ : GeneratingCurve) (u : SmoothPeriodicM γ) :
    0 ≤ (⟪(u.kohnLaplacian γ).toLp, u.toLp⟫_ℂ).re := by
  rw [inner_kohnLaplacian_eq, Complex.conj_re, integral_kohnLaplacian_mul_star]
  have hint : Integrable (fun p : MParam γ ↦
      Z1BarOpLift γ u p * starRingEnd ℂ (Z1BarOpLift γ u p)) (volumeMeasureM γ) :=
    ((continuous_Z1BarOpLift γ u).mul (Complex.continuous_conj.comp
      (continuous_Z1BarOpLift γ u))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change 0 ≤ RCLike.re (∫ p : MParam γ, Z1BarOpLift γ u p * starRingEnd ℂ (Z1BarOpLift γ u p)
    ∂volumeMeasureM γ)
  rw [← integral_re hint]; exact integral_nonneg fun _ ↦ by
    rw [Complex.mul_conj]; simp [Complex.normSq_nonneg]
private lemma continuous_modeDerivDiff {γ : GeneratingCurve} (m l : ℤ)
    (v : SmoothPeriodic1D γ) : Continuous (fun s : AddCircle γ.ell ↦ derivLift v s -
      (((l : ℝ) * γ.pLift s + (m : ℝ) * γ.qLift s : ℝ) : ℂ) * v.lift s) :=
  (continuous_derivLift v).sub ((Complex.continuous_ofReal.comp ((continuous_const.mul
    γ.pLift_continuous).add (continuous_const.mul γ.qLift_continuous))).mul v.continuous_lift)
/-- Integration by parts for the 1D Schr\"odinger operator `B_{m,l}` on `SmoothPeriodic1D γ`. -/
theorem integral_modeSchrodinger_mul_star (γ : GeneratingCurve) (m l : ℤ)
    (v w : SmoothPeriodic1D γ) :
    ∫ s : AddCircle γ.ell, modeSchrodingerLift γ m l v s * starRingEnd ℂ (w.lift s)
        ∂kappaMeasure γ = (1 / 2 : ℂ) * ∫ s : AddCircle γ.ell,
        (derivLift v s - (((l : ℝ) * γ.pLift s + (m : ℝ) * γ.qLift s : ℝ) : ℂ) * v.lift s) *
          starRingEnd ℂ (derivLift w s - (((l : ℝ) * γ.pLift s + (m : ℝ) * γ.qLift s : ℝ) : ℂ) *
            w.lift s) ∂circleLenMeasure γ.ell := by
  rw [integral_kappaMeasure, integral_circleLenMeasure_eq_intervalIntegral,
    integral_circleLenMeasure_eq_intervalIntegral]
  simp only [Complex.real_smul, GeneratingCurve.kappaLift_coe, modeSchrodingerLift_coe,
    SmoothPeriodic1D.lift_coe, derivLift_coe, GeneratingCurve.pLift_coe, GeneratingCurve.qLift_coe]
  let α : ℝ → ℝ := fun s ↦ (l : ℝ) * γ.p s + (m : ℝ) * γ.q s
  let F : ℝ → ℂ := fun s ↦ deriv v.toFun s * starRingEnd ℂ (w.toFun s) -
    (α s : ℂ) * (v.toFun s * starRingEnd ℂ (w.toFun s))
  let F' : ℝ → ℂ := fun s ↦ deriv (deriv v.toFun) s * starRingEnd ℂ (w.toFun s) +
    deriv v.toFun s * starRingEnd ℂ (deriv w.toFun s) - ((γ.kappa s * ((l : ℝ) * γ.q s -
      (m : ℝ) * γ.p s) : ℝ) : ℂ) * (v.toFun s * starRingEnd ℂ (w.toFun s)) - (α s : ℂ) *
    (deriv v.toFun s * starRingEnd ℂ (w.toFun s) + v.toFun s * starRingEnd ℂ (deriv w.toFun s))
  have hF_deriv (s : ℝ) : HasDerivAt F (F' s) s := by
    have hα : HasDerivAt α (γ.kappa s * ((l : ℝ) * γ.q s - (m : ℝ) * γ.p s)) s :=
      ((((γ.p_differentiable s).hasDerivAt.const_mul (l : ℝ)).add ((γ.q_differentiable
        s).hasDerivAt.const_mul (m : ℝ))).congr_deriv
        (by rw [γ.frenet_p_eq s, γ.frenet_q_eq s]; ring))
    refine ((v.deriv.differentiable s).hasDerivAt.mul (w.differentiable s).hasDerivAt.star |>.sub
      (hα.ofReal_comp.mul ((v.differentiable s).hasDerivAt.mul
        (w.differentiable s).hasDerivAt.star))).congr_deriv ?_
    simp only [SmoothPeriodic1D.toFun_deriv, Pi.mul_apply, ← Complex.star_def, F']; ring
  have hF_cont : Continuous (deriv F) := by
    rw [show deriv F = F' from funext fun s ↦ (hF_deriv s).deriv]
    exact (((v.deriv.deriv.continuous.mul (Complex.continuous_conj.comp w.continuous)).add
        (v.deriv.continuous.mul (Complex.continuous_conj.comp w.deriv.continuous))).sub
      ((Complex.continuous_ofReal.comp (γ.kappa_continuous.mul ((continuous_const.mul
        γ.q_continuous).sub (continuous_const.mul γ.p_continuous)))).mul (v.continuous.mul
        (Complex.continuous_conj.comp w.continuous)))).sub ((Complex.continuous_ofReal.comp
      ((continuous_const.mul γ.p_continuous).add (continuous_const.mul γ.q_continuous))).mul
      ((v.deriv.continuous.mul (Complex.continuous_conj.comp w.continuous)).add (v.continuous.mul
        (Complex.continuous_conj.comp w.deriv.continuous))))
  have hftc : ∫ s in (0 : ℝ)..γ.ell, deriv F s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hF_deriv s).congr_deriv
        (hF_deriv s).deriv.symm) (hF_cont.intervalIntegrable 0 γ.ell), sub_eq_zero]
    have hd := v.deriv.periodic 0; have hw0 := w.periodic 0; have hv0 := v.periodic 0
    have hp0 := γ.p_periodic 0; have hq0 := γ.q_periodic 0
    rw [zero_add] at hd hw0 hv0 hp0 hq0; dsimp only [F, α]
    rw [← SmoothPeriodic1D.toFun_deriv, hd, hw0, hv0, hp0, hq0]
  have hLHS_int : IntervalIntegrable (fun s : ℝ ↦ (-deriv (deriv v.toFun) s +
      (potentialML γ m l s : ℂ) * v.toFun s) * starRingEnd ℂ (w.toFun s)) volume 0 γ.ell :=
    ((v.deriv.deriv.continuous.neg.add ((Complex.continuous_ofReal.comp (((continuous_const.mul
      γ.p_continuous).add (continuous_const.mul γ.q_continuous)).pow 2 |>.add
      (γ.kappa_continuous.mul ((continuous_const.mul γ.q_continuous).sub
        (continuous_const.mul γ.p_continuous))))).mul v.continuous)).mul
      (Complex.continuous_conj.comp w.continuous)).intervalIntegrable 0 γ.ell
  have hdiff_pt : (fun s : ℝ ↦ (-deriv (deriv v.toFun) s + (potentialML γ m l s : ℂ) * v.toFun s) *
        starRingEnd ℂ (w.toFun s) + deriv F s) = fun s ↦ (deriv v.toFun s - (α s : ℂ) * v.toFun s) *
        starRingEnd ℂ (deriv w.toFun s - (α s : ℂ) * w.toFun s) := funext fun s ↦ by
    rw [(hF_deriv s).deriv]; dsimp only [potentialML, α, F']
    simp only [map_sub, map_mul, Complex.conj_ofReal]; push_cast; ring
  rw [show (fun s : ℝ ↦ (γ.kappa s : ℂ) * (modeSchrodinger γ m l v.toFun s *
      starRingEnd ℂ (w.toFun s))) = fun s ↦ (1 / 2 : ℂ) * ((-deriv (deriv v.toFun) s +
        (potentialML γ m l s : ℂ) * v.toFun s) * starRingEnd ℂ (w.toFun s)) from funext fun s ↦ by
      dsimp only [modeSchrodinger]; field_simp [Complex.ofReal_ne_zero.mpr (γ.kappa_ne_zero s)],
    intervalIntegral.integral_const_mul, ← hdiff_pt,
    intervalIntegral.integral_add hLHS_int (hF_cont.intervalIntegrable 0 γ.ell), hftc, add_zero]
private lemma inner_modeSchrodinger_eq (γ : GeneratingCurve) (m l : ℤ) (v w : SmoothPeriodic1D γ) :
    ⟪(v.modeSchrodinger γ m l).toLp, w.toLp⟫_ℂ = starRingEnd ℂ (∫ s : AddCircle γ.ell,
      modeSchrodingerLift γ m l v s * starRingEnd ℂ (w.lift s) ∂kappaMeasure γ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_conj]
  exact integral_congr_ae (((v.modeSchrodinger γ m l).coeFn_toLp.and w.coeFn_toLp).mono
    fun s ⟨h1, h2⟩ ↦ by simp only [RCLike.inner_apply', h1, h2, modeSchrodingerLift, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm])
theorem inner_modeSchrodinger_symm (γ : GeneratingCurve) (m l : ℤ) (v w : SmoothPeriodic1D γ) :
    ⟪(v.modeSchrodinger γ m l).toLp, w.toLp⟫_ℂ = ⟪v.toLp, (w.modeSchrodinger γ m l).toLp⟫_ℂ := by
  have h2 : ⟪v.toLp, (w.modeSchrodinger γ m l).toLp⟫_ℂ = ∫ s : AddCircle γ.ell,
      modeSchrodingerLift γ m l w s * starRingEnd ℂ (v.lift s) ∂kappaMeasure γ := by
    rw [MeasureTheory.L2.inner_def]; exact integral_congr_ae ((v.coeFn_toLp.and
      (w.modeSchrodinger γ m l).coeFn_toLp).mono fun s ⟨h1, h2⟩ ↦ by
        simp only [RCLike.inner_apply', h1, h2, modeSchrodingerLift, mul_comm])
  rw [inner_modeSchrodinger_eq, h2, integral_modeSchrodinger_mul_star,
    integral_modeSchrodinger_mul_star, map_mul, show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by
      norm_num [map_ofNat], ← integral_conj]
  congr 1; exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [mul_comm])
theorem modeSchrodinger_nonneg (γ : GeneratingCurve) (m l : ℤ) (v : SmoothPeriodic1D γ) :
    0 ≤ (⟪(v.modeSchrodinger γ m l).toLp, v.toLp⟫_ℂ).re := by
  rw [inner_modeSchrodinger_eq, Complex.conj_re, integral_modeSchrodinger_mul_star]
  let D : AddCircle γ.ell → ℂ := fun s ↦
    derivLift v s - (((l : ℝ) * γ.pLift s + (m : ℝ) * γ.qLift s : ℝ) : ℂ) * v.lift s
  have hint : Integrable (fun s ↦ D s * starRingEnd ℂ (D s)) (circleLenMeasure γ.ell) :=
    ((continuous_modeDerivDiff m l v).mul (Complex.continuous_conj.comp
      (continuous_modeDerivDiff m l v))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Complex.mul_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, show ((1 / 2 : ℂ)).im = 0 by
    norm_num, zero_mul, sub_zero]
  change 0 ≤ (1 / 2 : ℝ) * RCLike.re (∫ s, D s * starRingEnd ℂ (D s) ∂circleLenMeasure γ.ell)
  rw [← integral_re hint]; exact mul_nonneg (by norm_num) (integral_nonneg fun s ↦ by
    rw [Complex.mul_conj]; simp [Complex.normSq_nonneg])
/-- Characterization of the kernel of `□_b` on Fourier modes: `□_b (v(s) e^{i(mx + ly)}) = 0`
if and only if `v(s) = C exp(l η(s) + m ξ(s))` for a constant `C : ℂ`. -/
theorem kohnLaplacian_fourierMode_eq_zero_iff (γ : GeneratingCurve) (m l : ℤ)
    (v : SmoothPeriodic1D γ) : (∀ s x y, kohnLaplacian γ (fourierModeFun m l v.toFun) s x y = 0) ↔
      ∃ C : ℂ, ∀ s, v.toFun s = C * Real.exp ((l : ℝ) * γ.eta s + (m : ℝ) * γ.xi s) := by
  constructor
  · intro hzero; have hLift0 (s : AddCircle γ.ell) : modeSchrodingerLift γ m l v s = 0 := by
      induction s using QuotientAddGroup.induction_on with | H t =>
      have h := hzero t 0 0
      rw [kohnLaplacian_fourierMode γ m l v.toFun (v.contDiff.of_le (by simp)) t 0 0] at h
      rw [modeSchrodingerLift_coe]; exact (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)
    let D : AddCircle γ.ell → ℂ := fun s ↦
      derivLift v s - (((l : ℝ) * γ.pLift s + (m : ℝ) * γ.qLift s : ℝ) : ℂ) * v.lift s
    have hIBP := integral_modeSchrodinger_mul_star γ m l v v
    rw [show ∫ s : AddCircle γ.ell, modeSchrodingerLift γ m l v s * starRingEnd ℂ (v.lift s)
        ∂kappaMeasure γ = 0 from by simp only [hLift0, zero_mul, integral_zero]] at hIBP
    have hD_cont := continuous_modeDerivDiff m l v
    have hD_int : Integrable (fun s ↦ D s * starRingEnd ℂ (D s)) (circleLenMeasure γ.ell) :=
      (hD_cont.mul (Complex.continuous_conj.comp hD_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintR0 : ∫ s : AddCircle γ.ell, Complex.normSq (D s) ∂circleLenMeasure γ.ell = 0 := by
      have hre := congrArg RCLike.re ((mul_eq_zero.mp hIBP.symm).resolve_left (by norm_num))
      rw [← integral_re hD_int] at hre; simpa [Complex.mul_conj] using hre
    have hnorm_cont := Complex.continuous_normSq.comp hD_cont
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Complex.normSq_nonneg _)
      (hnorm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hintR0
    have hD0 (s : ℝ) : deriv v.toFun s -
        (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s : ℝ) : ℂ) * v.toFun s = 0 := by
      rw [circleLenMeasure_eq_volume] at hae; simpa [D] using Complex.normSq_eq_zero.mp
        (congrFun ((hnorm_cont.ae_eq_iff_eq volume continuous_const).mp hae) (s : AddCircle γ.ell))
    let g : ℝ → ℂ := fun s ↦ v.toFun s * (Real.exp (-((l : ℝ) * γ.eta s + (m : ℝ) * γ.xi s)) : ℝ)
    have hg_deriv (s : ℝ) : HasDerivAt g 0 s := by
      refine ((v.differentiable s).hasDerivAt.mul ((((γ.eta_differentiable s).hasDerivAt.const_mul
        (l : ℝ)).add ((γ.xi_differentiable s).hasDerivAt.const_mul
          (m : ℝ))).neg.exp).ofReal_comp).congr_deriv ?_
      rw [sub_eq_zero.mp (hD0 s)]; push_cast; ring
    refine ⟨g 0, fun s ↦ ?_⟩
    have hmul := congrArg (· * (Real.exp ((l : ℝ) * γ.eta s + (m : ℝ) * γ.xi s) : ℂ))
      (is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
        (fun t ↦ (hg_deriv t).deriv) s 0)
    dsimp only [g] at hmul; rwa [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, mul_one] at hmul
  · rintro ⟨C, hC⟩ s x y
    have hderiv (t : ℝ) : deriv v.toFun t =
        (((l : ℝ) * γ.p t + (m : ℝ) * γ.q t : ℝ) : ℂ) * v.toFun t := by
      rw [congrArg (fun f ↦ deriv f t) (funext hC)]
      exact (((((γ.eta_differentiable t).hasDerivAt.const_mul (l : ℝ)).add
        ((γ.xi_differentiable t).hasDerivAt.const_mul (m : ℝ))).exp.ofReal_comp.const_mul
        C).congr_deriv (by
        change C * ↑(Real.exp ((l : ℝ) * γ.eta t + (m : ℝ) * γ.xi t) *
          ((l : ℝ) * deriv γ.eta t + (m : ℝ) * deriv γ.xi t)) = _
        rw [hC t, ← γ.p_apply t, ← γ.q_apply t]; push_cast; ring)).deriv
    have hZ1Bar : Z1BarOp γ (fourierModeFun m l v.toFun) = fun _ _ _ ↦ 0 := by
      ext s' x' y'; rw [Z1BarOp_fourierMode γ m l v.toFun (v.differentiable s') x' y',
        hderiv s', sub_self, mul_zero, zero_mul]
    rw [kohnLaplacian, hZ1Bar]; simp [Z1Op, partialS, partialX, partialY]

/-! ### Part 4: Orthogonal Fourier decomposition L²(M, dV) = ⊕_{m,l ∈ ℤ} H_{m,l} -/

/-- Pointwise representative `(2π)⁻¹ v(s) e^{i(mx + ly)}` for `modeEmbed γ m l v`. -/
def modeEmbedFun (γ : GeneratingCurve) (m l : ℤ) (v : L2CircleKappa γ) : MParam γ → ℂ :=
  fun p ↦ ((2 * Real.pi : ℂ)⁻¹) * (v p.1 *
    (fourier (T := 2 * Real.pi) m p.2.1 * fourier (T := 2 * Real.pi) l p.2.2))
private lemma aestronglyMeasurable_modeEmbedFun (γ : GeneratingCurve) (m l : ℤ)
    (v : L2CircleKappa γ) : AEStronglyMeasurable (modeEmbedFun γ m l v) (volumeMeasureM γ) :=
  aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable v).comp_fst.mul
    (((fourier m).continuous.comp (continuous_fst.comp continuous_snd)).aestronglyMeasurable.mul
      ((fourier l).continuous.comp (continuous_snd.comp continuous_snd)).aestronglyMeasurable))
private lemma eLpNorm_modeEmbedFun (γ : GeneratingCurve) (m l : ℤ) (v : L2CircleKappa γ) :
    eLpNorm (modeEmbedFun γ m l v) 2 (volumeMeasureM γ) = eLpNorm (⇑v) 2 (kappaMeasure γ) := by
  have hasm2 := Lp.aestronglyMeasurable v
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_modeEmbedFun γ m l v),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hasm2]; congr 1
  have hf1 (k : ℤ) (z : AddCircle (2 * Real.pi)) : ‖fourier (T := 2 * Real.pi) k z‖ₑ = 1 := by
    rw [fourier_apply, ← ofReal_norm, Circle.norm_coe, ENNReal.ofReal_one]
  have hc : ‖(2 * Real.pi : ℂ)⁻¹‖ₑ = (ENNReal.ofReal (2 * Real.pi))⁻¹ := by
    rw [eNorm_inv (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
      ← ofReal_norm, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        norm_cast; exact abs_of_pos Real.two_pi_pos]
  simp only [ENNReal.toReal_ofNat]
  simp_rw [show ∀ p : MParam γ, ‖modeEmbedFun γ m l v p‖ₑ ^ (2 : ℝ) =
      ((ENNReal.ofReal (2 * Real.pi))⁻¹) ^ (2 : ℝ) * ‖v p.1‖ₑ ^ (2 : ℝ) from fun p ↦ by
    dsimp only [modeEmbedFun]; rw [eNorm_mul, eNorm_mul, eNorm_mul, hc, hf1 m p.2.1, hf1 l p.2.2,
      mul_one, mul_one, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]]
  rw [volumeMeasureM, lintegral_prod _ (((hasm2.comp_fst).eNorm.pow_const (2 : ℝ)).const_mul _)]
  refine lintegral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only
  rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod, circleLenMeasure_univ, ← pow_two,
    ← ENNReal.rpow_natCast (ENNReal.ofReal (2 * Real.pi)) 2, Nat.cast_ofNat, mul_assoc,
    mul_comm (‖v s‖ₑ ^ (2 : ℝ)), ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.one_rpow, one_mul]
theorem memLp_modeEmbedFun (γ : GeneratingCurve) (m l : ℤ) (v : L2CircleKappa γ) :
    MemLp (modeEmbedFun γ m l v) 2 (volumeMeasureM γ) := by
  rw [memLp_iff, eLpNorm_modeEmbedFun]; exact Lp.eLpNorm_lt_top v
lemma ae_fst_M {γ : GeneratingCurve} {p : AddCircle γ.ell → Prop}
    (hp : ∀ᵐ s ∂kappaMeasure γ, p s) : ∀ᵐ q : MParam γ ∂volumeMeasureM γ, p q.1 :=
  (Measure.quasiMeasurePreserving_fst (μ := kappaMeasure γ)
    (ν := (circleLenMeasure (2 * Real.pi)).prod (circleLenMeasure (2 * Real.pi)))).ae hp
/-- Isometric embedding `H_{m,l} : L²(ℝ/ℓℤ, κ ds) →ₗᵢ[ℂ] L²(M, dV)` sending `v(s)` to
`(2π)⁻¹ v(s) e^{i(mx + ly)}`. -/
def modeEmbed (γ : GeneratingCurve) (m l : ℤ) : L2CircleKappa γ →ₗᵢ[ℂ] L2M γ where
  toFun v := (memLp_modeEmbedFun γ m l v).toLp (modeEmbedFun γ m l v)
  map_add' v w := Lp.ext <| ((((memLp_modeEmbedFun γ m l (v + w)).coeFn_toLp.and
    ((memLp_modeEmbedFun γ m l v).coeFn_toLp.and
      (memLp_modeEmbedFun γ m l w).coeFn_toLp)).and (ae_fst_M (Lp.coeFn_add v w))).and
    (Lp.coeFn_add ((memLp_modeEmbedFun γ m l v).toLp (modeEmbedFun γ m l v))
      ((memLp_modeEmbedFun γ m l w).toLp (modeEmbedFun γ m l w)))).mono
    fun p ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ ↦ by
      simp only [Pi.add_apply] at h4 h5; rw [h1, h5, h2, h3]; dsimp only [modeEmbedFun]; rw [h4]
      ring
  map_smul' c v := Lp.ext <| ((((memLp_modeEmbedFun γ m l (c • v)).coeFn_toLp.and
    (memLp_modeEmbedFun γ m l v).coeFn_toLp).and (ae_fst_M (Lp.coeFn_smul c v))).and
    (Lp.coeFn_smul c ((memLp_modeEmbedFun γ m l v).toLp (modeEmbedFun γ m l v)))).mono
    fun p ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ by
      simp only [Pi.smul_apply, RingHom.id_apply] at h3 h4 ⊢
      rw [h1, h4, h2]; dsimp only [modeEmbedFun]; rw [h3]; simp [smul_eq_mul]; ring
  norm_map' v := by
    change ‖((memLp_modeEmbedFun γ m l v).toLp (modeEmbedFun γ m l v))‖ = ‖v‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_modeEmbedFun γ m l v).coeFn_toLp,
      eLpNorm_modeEmbedFun]
theorem coeFn_modeEmbed (γ : GeneratingCurve) (m l : ℤ) (v : L2CircleKappa γ) :
    (modeEmbed γ m l v : MParam γ → ℂ) =ᵐ[volumeMeasureM γ] fun p ↦ ((2 * Real.pi : ℂ)⁻¹) *
      (v p.1 * (fourier (T := 2 * Real.pi) m p.2.1 * fourier (T := 2 * Real.pi) l p.2.2)) :=
  (memLp_modeEmbedFun γ m l v).coeFn_toLp
/-- Embedding a `SmoothPeriodic1D γ` via `modeEmbed` equals `(2π)⁻¹ • (mode v m l).toLp`. -/
theorem modeEmbed_toLp (γ : GeneratingCurve) (m l : ℤ) (v : SmoothPeriodic1D γ) :
    modeEmbed γ m l v.toLp = (2 * Real.pi : ℂ)⁻¹ • (SmoothPeriodicM.mode γ v m l).toLp :=
  Lp.ext <| (((coeFn_modeEmbed γ m l v.toLp).and (Lp.coeFn_smul (2 * Real.pi : ℂ)⁻¹
    (SmoothPeriodicM.mode γ v m l).toLp)).and ((SmoothPeriodicM.mode γ v m l).coeFn_toLp.and
      (ae_fst_M v.coeFn_toLp))).mono fun p ⟨⟨h1, h2⟩, h3, h4⟩ ↦ by
    dsimp only at h1 ⊢; simp only [Pi.smul_apply, smul_eq_mul] at h2; rw [h1, h2, h3, h4]
    induction p using MParam.ind with | h s x y =>
    simp only [SmoothPeriodic1D.lift_coe, SmoothPeriodicM.lift_coe, SmoothPeriodicM.mode,
      fourierModeFun]
    have hfour (k : ℤ) (t : ℝ) : fourier (T := 2 * Real.pi) k (t : AddCircle (2 * Real.pi)) =
        Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) := by
      rw [fourier_coe_apply]; congr 1
      field_simp [Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne']; push_cast; ring
    rw [hfour m x, hfour l y, ← Complex.exp_add]; ring_nf
/-- The Fourier mode subspace `H_{m,l} ⊂ L²(M, dV)` as the range of `modeEmbed γ m l`. -/
def modeSubspace (γ : GeneratingCurve) (m l : ℤ) : Submodule ℂ (L2M γ) :=
  LinearMap.range (modeEmbed γ m l).toLinearMap
theorem isClosed_modeSubspace (γ : GeneratingCurve) (m l : ℤ) :
    IsClosed (modeSubspace γ m l : Set (L2M γ)) :=
  (modeEmbed γ m l).isometry.isUniformInducing.isComplete_range.isClosed
instance instCompleteSpaceModeSubspace (γ : GeneratingCurve) (m l : ℤ) :
    CompleteSpace (modeSubspace γ m l) := (isClosed_modeSubspace γ m l).completeSpace_coe
private lemma integral_circleLenMeasure_fourier_eq_zero {T : ℝ} [Fact (0 < T)] {k : ℤ}
    (hk : k ≠ 0) : ∫ x : AddCircle T, fourier (T := T) k x ∂circleLenMeasure T = 0 := by
  rw [integral_circleLenMeasure_eq_smul_haar, Complex.real_smul,
    show ∫ x : AddCircle T, fourier (T := T) k x ∂AddCircle.haarAddCircle =
      fourierCoeff (fun _ : AddCircle T ↦ (1 : ℂ)) (-k) by simp [fourierCoeff, smul_eq_mul],
    fourierCoeff_const, Pi.single_apply]; simp [neg_ne_zero.mpr hk]
theorem inner_modeEmbed_eq_zero (γ : GeneratingCurve) {m₁ l₁ m₂ l₂ : ℤ}
    (hne : (m₁, l₁) ≠ (m₂, l₂)) (v₁ v₂ : L2CircleKappa γ) :
    ⟪modeEmbed γ m₁ l₁ v₁, modeEmbed γ m₂ l₂ v₂⟫_ℂ = 0 := by
  have hae : (fun p : MParam γ ↦ ⟪(modeEmbed γ m₁ l₁ v₁ : MParam γ → ℂ) p,
      (modeEmbed γ m₂ l₂ v₂ : MParam γ → ℂ) p⟫_ℂ) =ᵐ[volumeMeasureM γ] fun p : MParam γ ↦
      ((4 * Real.pi ^ 2 : ℂ)⁻¹ * (starRingEnd ℂ (v₁ p.1) * v₂ p.1)) *
      (fourier (T := 2 * Real.pi) (m₂ - m₁) p.2.1 * fourier (T := 2 * Real.pi) (l₂ - l₁) p.2.2) :=
    ((coeFn_modeEmbed γ m₁ l₁ v₁).and (coeFn_modeEmbed γ m₂ l₂ v₂)).mono fun p ⟨h1, h2⟩ ↦ by
      simp only [RCLike.inner_apply', h1, h2, map_mul, Complex.conj_inv, Complex.conj_ofReal,
        map_ofNat]; rw [← fourier_neg (n := m₁) (x := p.2.1), ← fourier_neg (n := l₁) (x := p.2.2),
        sub_eq_add_neg m₂ m₁, sub_eq_add_neg l₂ l₁, fourier_add, fourier_add]; ring
  rw [MeasureTheory.L2.inner_def, integral_congr_ae hae, volumeMeasureM, integral_prod_mul
      (f := fun s : AddCircle γ.ell ↦ (4 * Real.pi ^ 2 : ℂ)⁻¹ * (starRingEnd ℂ (v₁ s) * v₂ s))
      (g := fun xy : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        fourier (T := 2 * Real.pi) (m₂ - m₁) xy.1 * fourier (T := 2 * Real.pi) (l₂ - l₁) xy.2),
    integral_prod_mul (f := fourier (T := 2 * Real.pi) (m₂ - m₁))
      (g := fourier (T := 2 * Real.pi) (l₂ - l₁))]; by_cases hm : m₁ = m₂
  · rw [integral_circleLenMeasure_fourier_eq_zero (T := 2 * Real.pi)
      (sub_ne_zero.mpr fun h ↦ hne (Prod.ext hm h.symm)), mul_zero, mul_zero]
  · rw [integral_circleLenMeasure_fourier_eq_zero (T := 2 * Real.pi)
      (sub_ne_zero.mpr (Ne.symm hm)), zero_mul, mul_zero]
/-- Orthogonality of distinct Fourier mode subspaces `H_{m₁,l₁} ⟂ H_{m₂,l₂}`. -/
theorem orthogonal_modeSubspace (γ : GeneratingCurve) {m₁ l₁ m₂ l₂ : ℤ}
    (hne : (m₁, l₁) ≠ (m₂, l₂)) : modeSubspace γ m₁ l₁ ⟂ modeSubspace γ m₂ l₂ := by
  rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩
  exact inner_modeEmbed_eq_zero γ hne v₁ v₂
theorem orthogonalFamily_modeSubspace (γ : GeneratingCurve) :
    OrthogonalFamily ℂ (fun p : ℤ × ℤ ↦ ↥(modeSubspace γ p.1 p.2))
      (fun p ↦ (modeSubspace γ p.1 p.2).subtypeₗᵢ) :=
  OrthogonalFamily.of_pairwise fun _ _ hne ↦ orthogonal_modeSubspace γ hne
theorem disjoint_modeSubspace (γ : GeneratingCurve) {m₁ l₁ m₂ l₂ : ℤ}
    (hne : (m₁, l₁) ≠ (m₂, l₂)) : Disjoint (modeSubspace γ m₁ l₁) (modeSubspace γ m₂ l₂) :=
  (orthogonal_modeSubspace γ hne).disjoint
/-- Orthogonal Fourier mode projection `L²(M, dV) →L[ℂ] L²(ℝ/ℓℤ, κ ds)`. -/
def fourierModeProj (γ : GeneratingCurve) (m l : ℤ) : L2M γ →L[ℂ] L2CircleKappa γ :=
  (modeEmbed γ m l).toContinuousLinearMap.adjoint
theorem fourierModeProj_modeEmbed (γ : GeneratingCurve) (m l : ℤ) (v : L2CircleKappa γ) :
    fourierModeProj γ m l (modeEmbed γ m l v) = v := by
  apply ext_inner_left ℂ; intro w; rw [fourierModeProj, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, (modeEmbed γ m l).inner_map_map]
theorem modeEmbed_fourierModeProj (γ : GeneratingCurve) (m l : ℤ) (u : L2M γ) :
    modeEmbed γ m l (fourierModeProj γ m l u) = (modeSubspace γ m l).starProjection u := by
  symm; refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨_, rfl⟩ ?_
  rintro _ ⟨v, rfl⟩; rw [inner_sub_left, sub_eq_zero]
  change ⟪u, modeEmbed γ m l v⟫_ℂ = ⟪modeEmbed γ m l (fourierModeProj γ m l u), modeEmbed γ m l v⟫_ℂ
  rw [(modeEmbed γ m l).inner_map_map]
  exact (ContinuousLinearMap.adjoint_inner_left (modeEmbed γ m l).toContinuousLinearMap v u).symm
theorem fourierModeProj_ae_eq_integral (γ : GeneratingCurve) (m l : ℤ) (u : L2M γ) :
    (fourierModeProj γ m l u : AddCircle γ.ell → ℂ) =ᵐ[kappaMeasure γ] fun s ↦
      ((2 * Real.pi : ℂ)⁻¹) * ∫ xy : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
        fourier (T := 2 * Real.pi) (-m) xy.1 * fourier (T := 2 * Real.pi) (-l) xy.2 * u (s, xy)
        ∂((circleLenMeasure (2 * Real.pi)).prod (circleLenMeasure (2 * Real.pi))) := by
  let μ₂ := (circleLenMeasure (2 * Real.pi)).prod (circleLenMeasure (2 * Real.pi))
  let Pu : AddCircle γ.ell → ℂ := fun s ↦ ((2 * Real.pi : ℂ)⁻¹) *
    ∫ xy : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
      fourier (T := 2 * Real.pi) (-m) xy.1 * fourier (T := 2 * Real.pi) (-l) xy.2 * u (s, xy) ∂μ₂
  have hker_u_int : Integrable (fun p : MParam γ ↦ ((2 * Real.pi : ℂ)⁻¹) *
      (fourier (T := 2 * Real.pi) (-m) p.2.1 * fourier (T := 2 * Real.pi) (-l) p.2.2) * u p)
      (volumeMeasureM γ) :=
    ((Lp.memLp u).integrable one_le_two).bdd_mul (c := (2 * Real.pi)⁻¹)
      (continuous_const.mul (((fourier (-m)).continuous.comp (continuous_fst.comp
        continuous_snd)).mul ((fourier (-l)).continuous.comp (continuous_snd.comp
        continuous_snd)))).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [norm_mul, norm_mul, norm_inv, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
          norm_cast; exact abs_of_pos Real.two_pi_pos,
        fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one])
  refine ((Lp.memLp (fourierModeProj γ m l u)).integrable one_le_two).ae_eq_of_forall_setIntegral_eq
    (⇑(fourierModeProj γ m l u)) Pu ((hker_u_int.integral_prod_left (μ := kappaMeasure γ)
      (ν := μ₂)).congr (ae_of_all _ fun s ↦ by
      dsimp only [Pu]; rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring))) fun A hA _ ↦ ?_
  let v := MeasureTheory.indicatorConstLp 2 hA (measure_ne_top (kappaMeasure γ) A) (1 : ℂ)
  have hinner : ⟪modeEmbed γ m l v, u⟫_ℂ = ∫ p : MParam γ, A.indicator (fun _ ↦ (1 : ℂ)) p.1 *
      (((2 * Real.pi : ℂ)⁻¹) * (fourier (T := 2 * Real.pi) (-m) p.2.1 *
        fourier (T := 2 * Real.pi) (-l) p.2.2) * u p) ∂volumeMeasureM γ := by
    rw [MeasureTheory.L2.inner_def]
    exact integral_congr_ae (((coeFn_modeEmbed γ m l v).and (ae_fst_M
      (MeasureTheory.indicatorConstLp_coeFn (p := 2) (μ := kappaMeasure γ) (hs := hA)
        (hμs := measure_ne_top _ _) (c := (1 : ℂ))))).mono fun p ⟨h1, h2⟩ ↦ by
      simp only [RCLike.inner_apply', h1, map_mul, Complex.conj_inv, Complex.conj_ofReal, map_ofNat]
      rw [← fourier_neg (n := m) (x := p.2.1), ← fourier_neg (n := l) (x := p.2.2), h2]
      by_cases hp : p.1 ∈ A <;> simp [hp])
  have hind_int : Integrable (fun p : MParam γ ↦ A.indicator (fun _ ↦ (1 : ℂ)) p.1 *
      (((2 * Real.pi : ℂ)⁻¹) * (fourier (T := 2 * Real.pi) (-m) p.2.1 *
        fourier (T := 2 * Real.pi) (-l) p.2.2) * u p)) ((kappaMeasure γ).prod μ₂) :=
    hker_u_int.bdd_mul (c := 1) ((measurable_const.indicator hA).comp
      measurable_fst).aestronglyMeasurable (ae_of_all _ fun p ↦ by
        by_cases hp : p.1 ∈ A <;> simp [hp])
  rw [show ∫ s in A, (fourierModeProj γ m l u : AddCircle γ.ell → ℂ) s ∂kappaMeasure γ =
      ⟪modeEmbed γ m l v, u⟫_ℂ from by rw [← MeasureTheory.L2.inner_indicatorConstLp_one hA
        (measure_ne_top _ _), fourierModeProj, ContinuousLinearMap.adjoint_inner_right]; rfl,
    hinner]; change ∫ p : MParam γ, _ ∂((kappaMeasure γ).prod μ₂) = ∫ s in A, Pu s ∂kappaMeasure γ
  rw [integral_prod _ hind_int, ← integral_indicator (μ := kappaMeasure γ) hA]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); by_cases hs : s ∈ A
  · simp only [Set.indicator_of_mem hs, one_mul, Pu, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  · simp [Set.indicator_of_notMem hs]
/-- Completeness of the orthogonal Fourier decomposition:
`L²(M, dV) = \overline{⨁_{m,l ∈ ℤ} H_{m,l}}`. -/
theorem iSup_modeSubspace_closure_eq_top (γ : GeneratingCurve) :
    (⨆ p : ℤ × ℤ, modeSubspace γ p.1 p.2).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro f hf
  have hproj0 (m l : ℤ) : fourierModeProj γ m l f = 0 := by
    apply ext_inner_left ℂ; intro v; rw [fourierModeProj, ContinuousLinearMap.adjoint_inner_right,
      inner_zero_right]; exact (Submodule.mem_orthogonal _ _).mp hf _
      (le_iSup (fun p : ℤ × ℤ ↦ modeSubspace γ p.1 p.2) (m, l) ⟨v, rfl⟩)
  let μ₂ := (circleLenMeasure (2 * Real.pi)).prod (circleLenMeasure (2 * Real.pi))
  have hf_int : Integrable (⇑f) (volumeMeasureM γ) := (Lp.memLp f).integrable one_le_two
  have hae_ml (m l : ℤ) : ∀ᵐ s ∂kappaMeasure γ, ∫ xy : AddCircle (2 * Real.pi) ×
      AddCircle (2 * Real.pi), fourier (T := 2 * Real.pi) (-m) xy.1 *
      fourier (T := 2 * Real.pi) (-l) xy.2 * f (s, xy) ∂μ₂ = 0 :=
    ((fourierModeProj_ae_eq_integral γ m l f).and (Lp.coeFn_zero ℂ 2 (kappaMeasure γ))).mono
      fun s ⟨hs1, hs2⟩ ↦ by rw [hproj0 m l, hs2, Pi.zero_apply] at hs1; exact
        (mul_eq_zero.mp hs1.symm).resolve_left (inv_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hnorm_slice : ∀ᵐ s ∂kappaMeasure γ, ∫ xy : AddCircle (2 * Real.pi) ×
      AddCircle (2 * Real.pi), ‖f (s, xy)‖ ∂μ₂ = 0 := by
    filter_upwards [hf_int.prod_right_ae, ae_all_iff.mpr fun m ↦ ae_all_iff.mpr (hae_ml m)]
      with s hs_int hs_zero; let μh := (AddCircle.haarAddCircle (T := 2 * Real.pi)).prod
      (AddCircle.haarAddCircle (T := 2 * Real.pi))
    have hμ₂_eq : μ₂ = (ENNReal.ofReal (4 * Real.pi ^ 2)) • μh := by
      dsimp only [μ₂, μh, circleLenMeasure]; rw [Measure.prod_smul_left, Measure.prod_smul_right,
        smul_smul, ← ENNReal.ofReal_mul Real.two_pi_pos.le]; congr 2; ring
    have hs_haar : Integrable (fun xy ↦ f (s, xy)) μh := by
      have h' : Integrable (fun xy ↦ f (s, xy)) μ₂ := hs_int; rw [hμ₂_eq] at h'
      exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top).mp h'
    have hfc_zero (m l : ℤ) : ∫ xy : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
        fourier (T := 2 * Real.pi) (-m) xy.1 * fourier (T := 2 * Real.pi) (-l) xy.2 *
        f (s, xy) ∂μh = 0 := by
      have h0 := hs_zero m l; rw [hμ₂_eq, integral_smul_measure, ENNReal.toReal_ofReal
        (by positivity), Complex.real_smul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))
    have hx_ae_zero (l : ℤ) : ∀ᵐ x ∂AddCircle.haarAddCircle (T := 2 * Real.pi),
        fourierCoeff (fun y ↦ f (s, (x, y))) l = 0 := by
      have hker_l : Integrable (fun xy : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
          fourier (T := 2 * Real.pi) (-l) xy.2 * f (s, xy)) μh := hs_haar.bdd_mul (c := 1)
        ((fourier (-l)).continuous.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by simp [fourier_apply, Circle.norm_coe])
      refine (hker_l.integral_prod_left.ae_eq_zero_of_forall_fourierCoeff_eq_zero fun m ↦ ?_).mono
        fun x hx ↦ by simpa [fourierCoeff, smul_eq_mul] using hx
      have hker_ml : Integrable (fun xy : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
          fourier (T := 2 * Real.pi) (-m) xy.1 * (fourier (T := 2 * Real.pi) (-l) xy.2 *
            f (s, xy))) μh := hker_l.bdd_mul (c := 1)
        ((fourier (T := 2 * Real.pi) (-m)).continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by simp [fourier_apply, Circle.norm_coe])
      calc fourierCoeff (fun x ↦ ∫ y, fourier (T := 2 * Real.pi) (-l) y * f (s, (x, y))
            ∂AddCircle.haarAddCircle) m
        _ = ∫ x, fourier (T := 2 * Real.pi) (-m) x * (∫ y, fourier (T := 2 * Real.pi) (-l) y *
              f (s, (x, y)) ∂AddCircle.haarAddCircle) ∂AddCircle.haarAddCircle := by
            simp [fourierCoeff, smul_eq_mul]
        _ = ∫ xy, fourier (T := 2 * Real.pi) (-m) xy.1 * (fourier (T := 2 * Real.pi) (-l) xy.2 *
              f (s, xy)) ∂μh := by
            rw [integral_prod _ hker_ml]
            exact integral_congr_ae (ae_of_all _ fun _ ↦ (integral_const_mul _ _).symm)
        _ = 0 := by convert hfc_zero m l using 2; ext xy; ring
    rw [hμ₂_eq, integral_smul_measure, integral_prod _ hs_haar.norm,
      integral_eq_zero_of_ae (show ∀ᵐ x ∂AddCircle.haarAddCircle (T := 2 * Real.pi),
        ∫ y : AddCircle (2 * Real.pi), ‖f (s, (x, y))‖ ∂AddCircle.haarAddCircle = 0 from
        ((ae_all_iff.mpr hx_ae_zero).and hs_haar.prod_right_ae).mono fun x ⟨hx_fc, hx_int⟩ ↦
          integral_eq_zero_of_ae ((hx_int.ae_eq_zero_of_forall_fourierCoeff_eq_zero hx_fc).mono
            fun y hy ↦ by simp [hy])), smul_zero]
  exact Lp.ext (((integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hf_int.norm).mp
    (show ∫ p : MParam γ, ‖f p‖ ∂volumeMeasureM γ = 0 from by
      change ∫ p : MParam γ, ‖f p‖ ∂((kappaMeasure γ).prod μ₂) = 0
      rw [integral_prod _ hf_int.norm]; exact integral_eq_zero_of_ae hnorm_slice) |>.and
    (Lp.coeFn_zero ℂ 2 (volumeMeasureM γ))).mono fun p ⟨hp1, hp2⟩ ↦ by
      rw [hp2, Pi.zero_apply]; exact norm_eq_zero.mp hp1)
/-- Invariance of `H_{m,l}` under `□_b` on smooth mode functions `v(s) e^{i(mx + ly)}`. -/
theorem kohnLaplacian_mode_toLp (γ : GeneratingCurve) (m l : ℤ) (v : SmoothPeriodic1D γ) :
    ((SmoothPeriodicM.mode γ v m l).kohnLaplacian γ).toLp =
      (2 * Real.pi : ℂ) • modeEmbed γ m l (v.modeSchrodinger γ m l).toLp := by
  rw [modeEmbed_toLp, smul_smul, mul_inv_cancel₀
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), one_smul]
  refine Lp.ext ((((SmoothPeriodicM.mode γ v m l).kohnLaplacian γ).coeFn_toLp.and
    (SmoothPeriodicM.mode γ (v.modeSchrodinger γ m l) m l).coeFn_toLp).mono fun p ⟨h1, h2⟩ ↦ by
    rw [h1, h2]; induction p using MParam.ind with | h s x y =>
    change kohnLaplacianLift γ (SmoothPeriodicM.mode γ v m l) (↑s, ↑x, ↑y) =
      (SmoothPeriodicM.mode γ (v.modeSchrodinger γ m l) m l).lift (↑s, ↑x, ↑y)
    rw [kohnLaplacianLift_coe, SmoothPeriodicM.lift_coe]
    exact kohnLaplacian_fourierMode γ m l v.toFun (v.contDiff.of_le (by simp)) s x y)
theorem kohnLaplacian_mode_mem_modeSubspace (γ : GeneratingCurve) (m l : ℤ)
    (v : SmoothPeriodic1D γ) :
    ((SmoothPeriodicM.mode γ v m l).kohnLaplacian γ).toLp ∈ modeSubspace γ m l := by
  rw [kohnLaplacian_mode_toLp]; exact (modeSubspace γ m l).smul_mem _ ⟨_, rfl⟩
/-- Fourier exponential `t ↦ exp(2π i n t / ℓ)` as a `SmoothPeriodic1D γ`. -/
def fourierMode1D (γ : GeneratingCurve) (n : ℤ) : SmoothPeriodic1D γ where
  toFun t := Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) / (γ.ell : ℂ))
  contDiff := ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const (γ.ell : ℂ)).cexp
  periodic t := by
    have hell : (γ.ell : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr γ.ell_pos.ne'
    change Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((t + γ.ell : ℝ) : ℂ) / (γ.ell : ℂ)) = _
    rw [show 2 * Real.pi * Complex.I * (n : ℂ) * ((t + γ.ell : ℝ) : ℂ) / (γ.ell : ℂ) =
        2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) / (γ.ell : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) *
          Complex.I) by push_cast; field_simp [hell], Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
theorem fourierMode1D_lift (γ : GeneratingCurve) (n : ℤ) :
    (fourierMode1D γ n).lift = fourier (T := γ.ell) n := by
  ext s; induction s using QuotientAddGroup.induction_on with | H t =>
  rw [SmoothPeriodic1D.lift_coe, fourierMode1D, fourier_coe_apply]
theorem span_fourierMode1D_topologicalClosure_eq_top (γ : GeneratingCurve) :
    (Submodule.span ℂ (Set.range (fun n : ℤ ↦ (fourierMode1D γ n).toLp))).topologicalClosure =
      ⊤ := by
  have htop := (ContinuousMap.toLp_denseRange ℂ (kappaMeasure γ) ℂ (p := 2)
    ENNReal.ofNat_ne_top).topologicalClosure_map_submodule
    (span_fourier_closure_eq_top (T := γ.ell))
  rwa [← show Submodule.map (ContinuousMap.toLp (E := ℂ) 2 (kappaMeasure γ) ℂ).toLinearMap
      (Submodule.span ℂ (Set.range (fourier (T := γ.ell)))) =
      Submodule.span ℂ (Set.range (fun n : ℤ ↦ (fourierMode1D γ n).toLp)) by
    rw [Submodule.map_span, ← Set.range_comp]; exact congrArg (Submodule.span ℂ)
      (congrArg Set.range (funext fun n ↦ Lp.ext <|
        ((ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (μ := kappaMeasure γ)
          (fourier (T := γ.ell) n)).and (fourierMode1D γ n).coeFn_toLp).mono fun s ⟨h1, h2⟩ ↦ by
            change ((ContinuousMap.toLp (E := ℂ) 2 (kappaMeasure γ) ℂ) (fourier (T := γ.ell) n) :
              AddCircle γ.ell → ℂ) s = _; rw [h1, h2, fourierMode1D_lift]))]
/-- Any smooth triply periodic function whose `L²` class lies in `H_{m,l}` is mapped into
`H_{m,l}` by `□_b`. -/
theorem kohnLaplacian_mem_modeSubspace_of_mem (γ : GeneratingCurve) (m l : ℤ)
    (u : SmoothPeriodicM γ) (hu : u.toLp ∈ modeSubspace γ m l) :
    (u.kohnLaplacian γ).toLp ∈ modeSubspace γ m l := by
  have horth (p : ℤ × ℤ) (hne : p ≠ (m, l)) (g : L2M γ) (hg : g ∈ modeSubspace γ p.1 p.2) :
      ⟪g, (u.kohnLaplacian γ).toLp⟫_ℂ = 0 := by
    rcases hg with ⟨w, rfl⟩
    change ⟪(modeEmbed γ p.1 p.2).toContinuousLinearMap w, (u.kohnLaplacian γ).toLp⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right (modeEmbed γ p.1 p.2).toContinuousLinearMap w
      (u.kohnLaplacian γ).toLp, inner_eq_zero_symm]; have hcl := Submodule.orthogonal_closure
      (Submodule.span ℂ (Set.range (fun n : ℤ ↦ (fourierMode1D γ n).toLp)))
    rw [span_fourierMode1D_topologicalClosure_eq_top, Submodule.top_orthogonal_eq_bot] at hcl
    refine (show w ∈ (Submodule.span ℂ (Set.range (fun n : ℤ ↦ (fourierMode1D γ n).toLp)))ᗮᗮ by
      rw [← hcl, Submodule.bot_orthogonal_eq_top]; trivial) _ ?_
    rw [Submodule.mem_orthogonal]; intro z hz; induction hz using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨n, rfl⟩; rw [ContinuousLinearMap.adjoint_inner_right,
        LinearIsometry.coe_toContinuousLinearMap, modeEmbed_toLp, inner_smul_left,
        ← inner_kohnLaplacian_symm, (orthogonal_modeSubspace γ hne).inner_eq
          (kohnLaplacian_mode_mem_modeSubspace γ p.1 p.2 (fourierMode1D γ n)) hu, mul_zero]
    | zero => simp | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
  have htop := iSup_modeSubspace_closure_eq_top γ
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff] at htop
  rw [sub_eq_zero.mp (htop ((u.kohnLaplacian γ).toLp -
      (modeSubspace γ m l).starProjection (u.kohnLaplacian γ).toLp) (by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]; intro p
    rw [Submodule.mem_orthogonal]; intro g hg; by_cases heq : p = (m, l)
    · subst heq; rw [inner_eq_zero_symm]; exact Submodule.starProjection_inner_eq_zero _ _ hg
    · rw [inner_sub_right, horth p heq g hg, (orthogonal_modeSubspace γ heq).inner_eq hg
        (Submodule.starProjection_apply_mem _ _), sub_zero]))]
  exact Submodule.starProjection_apply_mem _ _
end Papers.arxiv_2110_06704
end
