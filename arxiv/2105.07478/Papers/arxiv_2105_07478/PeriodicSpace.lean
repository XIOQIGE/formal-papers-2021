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

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2105_07478.Defs

/-!
# Periodic State Space Decomposition and Delay Bifurcation Operators

This module constructs the Banach space `C_{2π}(ℝ)` of continuous `2π`-periodic real functions,
the two-dimensional harmonic subspace `X₁ = span{cos, sin}`, its Fourier-orthogonal closed
complement `X₂`, the topological direct-sum decomposition `C_{2π}(ℝ) = X₁ ⊕ X₂` (Lemma 4.3),
and the delay-averaging, nonlinear renewal, and Crandall-Rabinowitz desingularized operators `G`,
`F`, and `h` (`arXiv:2105.07478`, Section 4, under standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2105.07478».PeriodicCont`: canonical Banach space `C(AddCircle (2 * π), ℝ)`.
- `Papers.«arxiv-2105.07478».cosMode`, `sinMode`: fundamental harmonic modes `cos` and `sin`.
- `Papers.«arxiv-2105.07478».harmonicSubspace`, `harmonicComplement`: subspaces `X₁` and `X₂`.
- `Papers.«arxiv-2105.07478».harmonicProjCLM`, `complementProjCLM`: continuous projectors `P₁`
  and `P₂` onto `X₁` and `X₂`.
- `Papers.«arxiv-2105.07478».isCompl_harmonicSubspace_harmonicComplement`,
  `isTopCompl_harmonicSubspace_harmonicComplement`: state space decomposition `C_{2π}(ℝ) = X₁ ⊕ X₂`
  (Lemma 4.3).
- `Papers.«arxiv-2105.07478».delayAvgCLM`, `delayAvgMap`, `stieltjesDelayCLM`: linear and
  parameter-dependent delay operators `G` and `L_ω`.
- `Papers.«arxiv-2105.07478».periodicNonlinearMap`, `periodicLinearizedX`, `desingularizedMap`:
  nonlinear map `F`, its linearization `∂_x F`, and Crandall-Rabinowitz map `h`.

## Source correspondence

- Space `C_{2π}(ℝ)` and `F` (`main.tex:566-570`): `PeriodicCont`, `periodicNonlinearMap`.
- Delay map `G` and `L_ω` (`main.tex:580-583, 639-641`): `delayAvgMap`, `stieltjesDelayCLM`.
- Subspaces `X₁`, `X₂` and Lemma 4.3 (`main.tex:700-728`): `harmonicSubspace`,
  `harmonicComplement`, `isCompl_harmonicSubspace_harmonicComplement`,
  `isTopCompl_harmonicSubspace_harmonicComplement`.
- Projectors `P₁`, `P₂` (`main.tex:819`): `harmonicProjCLM`, `complementProjCLM`.
- Desingularized map `h` (`main.tex:731-741`): `desingularizedMap`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for Lemma 4.2.
-/

public section

namespace Papers.arxiv_2105_07478

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### 1. Continuous `2π`-periodic functions and harmonic modes -/

/-- Banach space `C_{2π}(ℝ)` of continuous `2π`-periodic real functions, represented canonically as
`C(AddCircle (2 * Real.pi), ℝ)` (`main.tex:566`). -/
abbrev PeriodicCont : Type := C(AddCircle (2 * Real.pi), ℝ)

/-- Lift a continuous `2π`-periodic function `g : ℝ → ℝ` to `PeriodicCont`. -/
noncomputable def ofPeriodicFun (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi)) : PeriodicCont :=
  ⟨AddCircle.liftIco (2 * Real.pi) 0 g,
    AddCircle.liftIco_zero_continuous (by simpa using (hg_per 0).symm) hg_cont.continuousOn⟩

@[simp]
theorem ofPeriodicFun_coe (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi)) (t : ℝ) :
    ofPeriodicFun g hg_cont hg_per (t : AddCircle (2 * Real.pi)) = g t := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊t / (2 * Real.pi)⌋
  have hk : t - k • (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := by
    simp only [k, zsmul_eq_mul, mem_Ico, sub_nonneg, sub_lt_iff_lt_add']
    exact ⟨(le_div_iff₀ h2pi).mp (Int.floor_le _),
      by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))]⟩
  have hq : ((t - k • (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) =
      (t : AddCircle (2 * Real.pi)) := by
    rw [QuotientAddGroup.eq]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    abel
  rw [← hq]
  change AddCircle.liftIco (2 * Real.pi) 0 g ↑(t - k • (2 * Real.pi)) = g t
  rw [AddCircle.liftIco_zero_coe_apply hk]
  exact hg_per.sub_zsmul_eq k

/-- Constant `2π`-periodic function `θ ↦ c`. -/
noncomputable def constPeriodic (c : ℝ) : PeriodicCont :=
  ContinuousMap.const (AddCircle (2 * Real.pi)) c

@[simp]
theorem constPeriodic_apply (c : ℝ) (θ : AddCircle (2 * Real.pi)) :
    constPeriodic c θ = c := by rfl

/-- Fundamental cosine mode `u₁(t) = cos t` in `C_{2π}(ℝ)` (`main.tex:740`). -/
noncomputable def cosMode : PeriodicCont :=
  ofPeriodicFun Real.cos Real.continuous_cos Real.cos_periodic

@[simp]
theorem cosMode_coe (t : ℝ) : cosMode (t : AddCircle (2 * Real.pi)) = Real.cos t :=
  ofPeriodicFun_coe _ _ _ t

/-- Companion sine mode `sin t` in `C_{2π}(ℝ)` (`main.tex:701`). -/
noncomputable def sinMode : PeriodicCont :=
  ofPeriodicFun Real.sin Real.continuous_sin Real.sin_periodic

@[simp]
theorem sinMode_coe (t : ℝ) : sinMode (t : AddCircle (2 * Real.pi)) = Real.sin t :=
  ofPeriodicFun_coe _ _ _ t

/-! ### 2. Subspaces `X₁`, `X₂` and Lemma 4.3 (`C_{2π}(ℝ) = X₁ ⊕ X₂`) -/

/-- Two-dimensional harmonic subspace `X₁ := span{cos, sin} ⊂ C_{2π}(ℝ)` (`main.tex:701`). -/
noncomputable def harmonicSubspace : Submodule ℝ PeriodicCont :=
  Submodule.span ℝ {cosMode, sinMode}

theorem harmonicSubspace_def : harmonicSubspace = Submodule.span ℝ {cosMode, sinMode} := by rfl

/-- Cosine Fourier functional `z ↦ ∫_0^{2π} z(t) cos t dt` on `C_{2π}(ℝ)`. -/
noncomputable def cosFourierCLM : PeriodicCont →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), z (t : AddCircle (2 * Real.pi)) * Real.cos t
      map_add' := fun z₁ z₂ ↦ by
        simp only [ContinuousMap.add_apply, add_mul]
        have hc1 := (z₁.continuous.comp continuous_quotient_mk').mul Real.continuous_cos
        have hc2 := (z₂.continuous.comp continuous_quotient_mk').mul Real.continuous_cos
        exact intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _)
      map_smul' := fun c z ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply,
          intervalIntegral.integral_const_mul] }
    (2 * Real.pi)
    (fun z ↦ by
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      calc ‖∫ t in (0 : ℝ)..(2 * Real.pi), z (t : AddCircle (2 * Real.pi)) * Real.cos t‖
          ≤ ‖z‖ * |2 * Real.pi - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg _)).trans
              (by simpa using ContinuousMap.norm_coe_le_norm z (t : AddCircle (2 * Real.pi)))
        _ = 2 * Real.pi * ‖z‖ := by rw [sub_zero, abs_of_nonneg h2pi, mul_comm])

@[simp]
theorem cosFourierCLM_apply (z : PeriodicCont) :
    cosFourierCLM z =
      ∫ t in (0 : ℝ)..(2 * Real.pi), z (t : AddCircle (2 * Real.pi)) * Real.cos t := by rfl

/-- Sine Fourier functional `z ↦ ∫_0^{2π} z(t) sin t dt` on `C_{2π}(ℝ)`. -/
noncomputable def sinFourierCLM : PeriodicCont →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), z (t : AddCircle (2 * Real.pi)) * Real.sin t
      map_add' := fun z₁ z₂ ↦ by
        simp only [ContinuousMap.add_apply, add_mul]
        have hs1 := (z₁.continuous.comp continuous_quotient_mk').mul Real.continuous_sin
        have hs2 := (z₂.continuous.comp continuous_quotient_mk').mul Real.continuous_sin
        exact intervalIntegral.integral_add (hs1.intervalIntegrable _ _)
          (hs2.intervalIntegrable _ _)
      map_smul' := fun c z ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply,
          intervalIntegral.integral_const_mul] }
    (2 * Real.pi)
    (fun z ↦ by
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      calc ‖∫ t in (0 : ℝ)..(2 * Real.pi), z (t : AddCircle (2 * Real.pi)) * Real.sin t‖
          ≤ ‖z‖ * |2 * Real.pi - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (abs_nonneg _)).trans
              (by simpa using ContinuousMap.norm_coe_le_norm z (t : AddCircle (2 * Real.pi)))
        _ = 2 * Real.pi * ‖z‖ := by rw [sub_zero, abs_of_nonneg h2pi, mul_comm])

@[simp]
theorem sinFourierCLM_apply (z : PeriodicCont) :
    sinFourierCLM z =
      ∫ t in (0 : ℝ)..(2 * Real.pi), z (t : AddCircle (2 * Real.pi)) * Real.sin t := by rfl

/-- Closed complementary subspace
`X₂ := {z ∈ C_{2π}(ℝ) : ∫_0^{2π} z(t) cos t dt = ∫_0^{2π} z(t) sin t dt = 0}` (`main.tex:705`). -/
noncomputable def harmonicComplement : Submodule ℝ PeriodicCont :=
  LinearMap.ker (cosFourierCLM.prod sinFourierCLM).toLinearMap

theorem harmonicComplement_def :
    harmonicComplement = LinearMap.ker (cosFourierCLM.prod sinFourierCLM).toLinearMap := by rfl

@[simp]
theorem mem_harmonicComplement_iff {z : PeriodicCont} :
    z ∈ harmonicComplement ↔ cosFourierCLM z = 0 ∧ sinFourierCLM z = 0 := by
  simp [harmonicComplement]

theorem isClosed_harmonicComplement : IsClosed (harmonicComplement : Set PeriodicCont) :=
  (cosFourierCLM.prod sinFourierCLM).isClosed_ker

theorem cosFourierCLM_cosMode : cosFourierCLM cosMode = Real.pi := by
  simp only [cosFourierCLM_apply, cosMode_coe]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ s / 2 + Real.sin (2 * s) / 4) (Real.cos t * Real.cos t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) ((1 : ℝ) / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s) / 4) (Real.cos (2 * t) * 2 / 4) t := by
      simpa [mul_comm] using
        ((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).div_const 4
    refine (h1.add h2).congr_deriv ?_
    rw [Real.cos_two_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.mul Real.continuous_cos).intervalIntegrable _ _)]
  have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 4
  simp [hsin]

theorem sinFourierCLM_sinMode : sinFourierCLM sinMode = Real.pi := by
  simp only [sinFourierCLM_apply, sinMode_coe]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ s / 2 - Real.sin (2 * s) / 4) (Real.sin t * Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) ((1 : ℝ) / 2) t := (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s) / 4) (Real.cos (2 * t) * 2 / 4) t := by
      simpa [mul_comm] using
        ((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).div_const 4
    refine (h1.sub h2).congr_deriv ?_
    have hsq : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq t]
    rw [Real.cos_two_mul', hsq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.mul Real.continuous_sin).intervalIntegrable _ _)]
  have hsin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 4
  simp [hsin]

theorem sinFourierCLM_cosMode : sinFourierCLM cosMode = 0 := by
  simp only [sinFourierCLM_apply, cosMode_coe]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ -(Real.cos s ^ 2 / 2)) (Real.cos t * Real.sin t) t := by
    intro t _
    have h := (((Real.hasDerivAt_cos t).pow 2).div_const 2).neg
    refine h.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
  simp

theorem cosFourierCLM_sinMode : cosFourierCLM sinMode = 0 := by
  rw [cosFourierCLM_apply]
  simp_rw [sinMode_coe, mul_comm (Real.sin _), ← cosMode_coe]
  exact sinFourierCLM_cosMode

/-- Continuous linear projector `P₁ : C_{2π}(ℝ) →L[ℝ] C_{2π}(ℝ)` onto `X₁` (`main.tex:819`). -/
noncomputable def harmonicProjCLM : PeriodicCont →L[ℝ] PeriodicCont :=
  ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) cosMode).comp
    (Real.pi⁻¹ • cosFourierCLM)) +
  ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) sinMode).comp
    (Real.pi⁻¹ • sinFourierCLM))

@[simp]
theorem harmonicProjCLM_apply (z : PeriodicCont) :
    harmonicProjCLM z =
      (Real.pi⁻¹ * cosFourierCLM z) • cosMode + (Real.pi⁻¹ * sinFourierCLM z) • sinMode := by
  rfl

theorem harmonicProjCLM_mem (z : PeriodicCont) : harmonicProjCLM z ∈ harmonicSubspace := by
  rw [harmonicProjCLM_apply, harmonicSubspace_def]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem harmonicProjCLM_eq_self_of_mem {x : PeriodicCont} (hx : x ∈ harmonicSubspace) :
    harmonicProjCLM x = x := by
  rw [harmonicSubspace_def] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y (rfl | rfl)
    · rw [harmonicProjCLM_apply, cosFourierCLM_cosMode, sinFourierCLM_cosMode,
        inv_mul_cancel₀ Real.pi_ne_zero, mul_zero, one_smul, zero_smul, add_zero]
    · rw [harmonicProjCLM_apply, cosFourierCLM_sinMode, sinFourierCLM_sinMode,
        mul_zero, inv_mul_cancel₀ Real.pi_ne_zero, zero_smul, one_smul, zero_add]
  · simp
  · intro u v _ _ hu hv
    rw [map_add, hu, hv]
  · intro c u _ hu
    rw [map_smul, hu]

/-- Continuous linear projector `P₂ = I - P₁ : C_{2π}(ℝ) →L[ℝ] C_{2π}(ℝ)` onto `X₂`
(`main.tex:819`). -/
noncomputable def complementProjCLM : PeriodicCont →L[ℝ] PeriodicCont :=
  ContinuousLinearMap.id ℝ PeriodicCont - harmonicProjCLM

@[simp]
theorem complementProjCLM_apply (z : PeriodicCont) :
    complementProjCLM z = z - harmonicProjCLM z := by rfl

theorem complementProjCLM_mem (z : PeriodicCont) : complementProjCLM z ∈ harmonicComplement := by
  rw [mem_harmonicComplement_iff, complementProjCLM_apply, harmonicProjCLM_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rw [map_sub, map_add, map_smul, map_smul, cosFourierCLM_cosMode, cosFourierCLM_sinMode]
    simp only [smul_eq_mul]
    field_simp
    ring
  · rw [map_sub, map_add, map_smul, map_smul, sinFourierCLM_cosMode, sinFourierCLM_sinMode]
    simp only [smul_eq_mul]
    field_simp
    ring

theorem isClosed_harmonicSubspace : IsClosed (harmonicSubspace : Set PeriodicCont) := by
  have hker : harmonicSubspace = LinearMap.ker complementProjCLM.toLinearMap := by
    ext z
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, complementProjCLM_apply,
      sub_eq_zero]
    exact ⟨fun hz ↦ (harmonicProjCLM_eq_self_of_mem hz).symm,
      fun hz ↦ hz ▸ harmonicProjCLM_mem z⟩
  rw [hker]
  exact complementProjCLM.isClosed_ker

/-- Algebraic state space decomposition `C_{2π}(ℝ) = X₁ ⊕ X₂` (Lemma 4.3,
`main.tex:708-712`). -/
theorem isCompl_harmonicSubspace_harmonicComplement :
    IsCompl harmonicSubspace harmonicComplement := by
  refine IsCompl.of_eq ?_ ?_
  · ext z
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hz1, hz2⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [mem_harmonicComplement_iff] at hz2
      have hself := harmonicProjCLM_eq_self_of_mem hz1
      rw [harmonicProjCLM_apply, hz2.1, hz2.2] at hself
      simpa using hself.symm
    · subst h
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · ext z
    simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
    refine ⟨harmonicProjCLM z, harmonicProjCLM_mem z, complementProjCLM z,
      complementProjCLM_mem z, ?_⟩
    simp [complementProjCLM_apply]

/-- Topological state space decomposition `C_{2π}(ℝ) = X₁ ⊕ X₂` as Banach subspaces
(Lemma 4.3, `main.tex:708-728`). -/
theorem isTopCompl_harmonicSubspace_harmonicComplement :
    Submodule.IsTopCompl harmonicSubspace harmonicComplement :=
  Submodule.isTopCompl_iff_isCompl_isClosed.mpr
    ⟨isCompl_harmonicSubspace_harmonicComplement,
      isClosed_harmonicSubspace, isClosed_harmonicComplement⟩

/-! ### 3. Delay averaging operator `G`, Stieltjes operator `L_ω`, `F`, and `h` -/

/-- Bounded linear delay averaging operator `x ↦ (θ ↦ ∫_0^∞ χ(l) x(θ - ω l) dl)` on `C_{2π}(ℝ)`. -/
noncomputable def delayAvgCLM (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume) (ω : ℝ) :
    PeriodicCont →L[ℝ] PeriodicCont :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun θ ↦ ∫ l in Ioi (0 : ℝ),
            fertilityKernel m b l * x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi))),
          by
            refine continuous_iff_continuousAt.mpr fun θ₀ ↦ ?_
            refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
              (fun l ↦ |fertilityKernel m b l| * ‖x‖) ?_ ?_ (hχ.norm.mul_const ‖x‖) ?_
            · exact Filter.Eventually.of_forall fun θ ↦
                hχ.aestronglyMeasurable.mul
                  ((x.continuous.comp
                    (continuous_const.sub
                      (continuous_quotient_mk'.comp (continuous_const.mul continuous_id))))
                    |>.aestronglyMeasurable)
            · exact Filter.Eventually.of_forall fun θ ↦ Filter.Eventually.of_forall fun l ↦ by
                simp only [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x _) (abs_nonneg _)
            · exact Filter.Eventually.of_forall fun l ↦ Tendsto.const_mul _ <|
                (x.continuous.tendsto _).comp ((continuous_id.sub continuous_const).tendsto θ₀)⟩
      map_add' := fun x₁ x₂ ↦ by
        ext θ
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
        have h1 : IntegrableOn
            (fun l ↦ fertilityKernel m b l * x₁ (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi))))
            (Ioi 0) volume := by
          refine (hχ.norm.mul_const ‖x₁‖).mono' ?_ ?_
          · exact hχ.aestronglyMeasurable.mul
              ((x₁.continuous.comp (continuous_const.sub
                (continuous_quotient_mk'.comp (continuous_const.mul continuous_id))))
                |>.aestronglyMeasurable)
          · exact Filter.Eventually.of_forall fun l ↦ by
              simp only [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x₁ _) (abs_nonneg _)
        have h2 : IntegrableOn
            (fun l ↦ fertilityKernel m b l * x₂ (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi))))
            (Ioi 0) volume := by
          refine (hχ.norm.mul_const ‖x₂‖).mono' ?_ ?_
          · exact hχ.aestronglyMeasurable.mul
              ((x₂.continuous.comp (continuous_const.sub
                (continuous_quotient_mk'.comp (continuous_const.mul continuous_id))))
                |>.aestronglyMeasurable)
          · exact Filter.Eventually.of_forall fun l ↦ by
              simp only [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x₂ _) (abs_nonneg _)
        exact integral_add h1 h2
      map_smul' := fun c x ↦ by
        ext θ
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc ∫ l in Ioi (0 : ℝ),
              fertilityKernel m b l * (c * x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi))))
            = ∫ l in Ioi (0 : ℝ),
                c * (fertilityKernel m b l * x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi)))) := by
              congr 1 with l; ring
          _ = c * ∫ l in Ioi (0 : ℝ),
                fertilityKernel m b l * x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi))) :=
              integral_const_mul c _ }
    (∫ l in Ioi (0 : ℝ), |fertilityKernel m b l|)
    (fun x ↦ by
      rw [ContinuousMap.norm_le _
        (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (norm_nonneg x))]
      intro θ
      calc ‖∫ l in Ioi (0 : ℝ),
              fertilityKernel m b l * x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi)))‖
          ≤ ∫ l in Ioi (0 : ℝ),
              ‖fertilityKernel m b l * x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi)))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ l in Ioi (0 : ℝ), |fertilityKernel m b l| * ‖x‖ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hχ.norm.mul_const ‖x‖) (Filter.Eventually.of_forall fun l ↦ ?_)
            simp only [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x _) (abs_nonneg _)
        _ = (∫ l in Ioi (0 : ℝ), |fertilityKernel m b l|) * ‖x‖ := integral_mul_const _ _)

@[simp]
theorem delayAvgCLM_apply (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume) (ω : ℝ) (x : PeriodicCont)
    (θ : AddCircle (2 * Real.pi)) :
    delayAvgCLM m b hχ ω x θ =
      ∫ l in Ioi (0 : ℝ),
        fertilityKernel m b l * x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi))) := by rfl

theorem delayAvgCLM_coe (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume) (ω : ℝ) (x : PeriodicCont) (t : ℝ) :
    delayAvgCLM m b hχ ω x (t : AddCircle (2 * Real.pi)) =
      ∫ l in Ioi (0 : ℝ),
        fertilityKernel m b l * x ((t - ω * l : ℝ) : AddCircle (2 * Real.pi)) := by
  simp [QuotientAddGroup.mk_sub]

/-- Delay averaging map `G : ℝ × C_{2π}(ℝ) → C_{2π}(ℝ)` defined by
`G(ω, x)(t) = ∫_0^∞ χ(l) x(t - ω l) dl` (Lemma 4.2, `main.tex:580-583`). -/
noncomputable def delayAvgMap (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume)
    (p : ℝ × PeriodicCont) : PeriodicCont :=
  delayAvgCLM m b hχ p.1 p.2

theorem delayAvgMap_def (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume) (p : ℝ × PeriodicCont) :
    delayAvgMap m b hχ p = delayAvgCLM m b hχ p.1 p.2 := by rfl

@[simp]
theorem delayAvgMap_apply (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume) (ω : ℝ) (x : PeriodicCont)
    (θ : AddCircle (2 * Real.pi)) :
    delayAvgMap m b hχ (ω, x) θ =
      ∫ l in Ioi (0 : ℝ),
        fertilityKernel m b l * x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi))) := by rfl

/-- Bounded linear Stieltjes delay operator `L_ω(x)(t) := ∫_0^∞ x(t - ω l) dμ_τ(l)` on `C_{2π}(ℝ)`
(`main.tex:639-641`). -/
noncomputable def stieltjesDelayCLM (m : ℝ) (b : ℝ → ℝ) (ω : ℝ) :
    PeriodicCont →L[ℝ] PeriodicCont :=
  let μ := halfLineStieltjesMeasure (ageWeightedKernel m b)
  have hfin : IsFiniteMeasure μ.variation :=
    isFiniteMeasure_variation_halfLineStieltjesMeasure (ageWeightedKernel m b)
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun θ ↦ ∫ᵛ l, x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi))) ∂•μ,
          VectorMeasure.continuous_of_dominated
            (bound := fun _ ↦ ‖x‖)
            (fun θ ↦ (x.continuous.comp (continuous_const.sub
              (continuous_quotient_mk'.comp (continuous_const.mul continuous_id))))
              |>.aestronglyMeasurable)
            (fun θ ↦ Filter.Eventually.of_forall fun l ↦ ContinuousMap.norm_coe_le_norm x _)
            (integrable_const ‖x‖)
            (Filter.Eventually.of_forall fun l ↦
              x.continuous.comp (continuous_id.sub continuous_const))⟩
      map_add' := fun x₁ x₂ ↦ by
        ext θ
        have hi1 : μ.Integrable (fun l ↦ x₁ (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi)))) :=
          ((integrable_const ‖x₁‖).mono'
            ((x₁.continuous.comp (continuous_const.sub
              (continuous_quotient_mk'.comp (continuous_const.mul continuous_id))))
              |>.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun _ ↦ ContinuousMap.norm_coe_le_norm x₁ _))
        have hi2 : μ.Integrable (fun l ↦ x₂ (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi)))) :=
          ((integrable_const ‖x₂‖).mono'
            ((x₂.continuous.comp (continuous_const.sub
              (continuous_quotient_mk'.comp (continuous_const.mul continuous_id))))
              |>.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun _ ↦ ContinuousMap.norm_coe_le_norm x₂ _))
        exact VectorMeasure.integral_fun_add hi1 hi2
      map_smul' := fun c x ↦ by
        ext θ
        simpa [smul_eq_mul] using
          VectorMeasure.integral_fun_smul (μ := μ)
            (B := ContinuousLinearMap.lsmul ℝ ℝ) c
            (fun l ↦ x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi)))) }
    (‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
      (halfLineStieltjesMeasure (ageWeightedKernel m b)).variation.real univ)
    (fun x ↦ by
      have hC : 0 ≤ (‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
          μ.variation.real univ) * ‖x‖ := by positivity
      rw [ContinuousMap.norm_le _ hC]
      intro θ
      have hbnd := VectorMeasure.norm_integral_le_of_norm_le_const (μ := μ)
        (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ))
        (f := fun l ↦ x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi)))) (C := ‖x‖)
        (Filter.Eventually.of_forall fun _ ↦ ContinuousMap.norm_coe_le_norm x _)
      simpa [mul_assoc, mul_left_comm, mul_comm] using hbnd)

@[simp]
theorem stieltjesDelayCLM_apply (m : ℝ) (b : ℝ → ℝ) (ω : ℝ) (x : PeriodicCont)
    (θ : AddCircle (2 * Real.pi)) :
    stieltjesDelayCLM m b ω x θ =
      ∫ᵛ l, x (θ - ((ω * l : ℝ) : AddCircle (2 * Real.pi)))
        ∂•(halfLineStieltjesMeasure (ageWeightedKernel m b)) := by rfl

theorem stieltjesDelayCLM_coe (m : ℝ) (b : ℝ → ℝ) (ω : ℝ) (x : PeriodicCont) (t : ℝ) :
    stieltjesDelayCLM m b ω x (t : AddCircle (2 * Real.pi)) =
      ∫ᵛ l, x ((t - ω * l : ℝ) : AddCircle (2 * Real.pi))
        ∂•(halfLineStieltjesMeasure (ageWeightedKernel m b)) := by
  simp [QuotientAddGroup.mk_sub]

/-- Nonlinear renewal operator `F : ℝ × ℝ × C_{2π}(ℝ) → C_{2π}(ℝ)` given by
`F(ω, ν, x)(t) = x(t) - f(ν, G(ω, x)(t))` (`main.tex:566-576`). -/
noncomputable def periodicNonlinearMap (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (q : ℝ × ℝ × PeriodicCont) : PeriodicCont :=
  let g := delayAvgCLM m b hχ q.1 q.2.2
  q.2.2 - ⟨fun θ ↦ f (q.2.1, g θ), hf.continuous.comp (continuous_const.prodMk g.continuous)⟩

@[simp]
theorem periodicNonlinearMap_apply (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) (ω ν : ℝ) (x : PeriodicCont)
    (θ : AddCircle (2 * Real.pi)) :
    periodicNonlinearMap m b hχ f hf (ω, ν, x) θ =
      x θ - f (ν, delayAvgCLM m b hχ ω x θ) := by rfl

/-- Linearized renewal operator `∂_x F(ω, ν, w) ∈ 𝓛(C_{2π}(ℝ))` given by
`x ↦ x - ∂_w f(ν, w) G(ω, x)` (`(4.5)`, `main.tex:682`). -/
noncomputable def periodicLinearizedX (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume)
    (f : ℝ × ℝ → ℝ) (ω ν w : ℝ) : PeriodicCont →L[ℝ] PeriodicCont :=
  ContinuousLinearMap.id ℝ PeriodicCont - partialW f ν w • delayAvgCLM m b hχ ω

@[simp]
theorem periodicLinearizedX_apply (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume)
    (f : ℝ × ℝ → ℝ) (ω ν w : ℝ) (x : PeriodicCont) :
    periodicLinearizedX m b hχ f ω ν w x =
      x - partialW f ν w • delayAvgCLM m b hχ ω x := by rfl

/-- Crandall-Rabinowitz desingularized bifurcation map
`h : ℝ × ((ℝ × ℝ) × X₂) → C_{2π}(ℝ)` (`main.tex:731-737`). -/
noncomputable def desingularizedMap (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) (wBar : ℝ → ℝ)
    (p : ℝ × ((ℝ × ℝ) × harmonicComplement)) : PeriodicCont :=
  let s := p.1
  let ω := p.2.1.1
  let ν := p.2.1.2
  let z := (p.2.2 : PeriodicCont)
  if s = 0 then
    periodicLinearizedX m b hχ f ω ν (wBar ν) (cosMode + z)
  else
    s⁻¹ • periodicNonlinearMap m b hχ f hf
      (ω, ν, constPeriodic (wBar ν) + s • (cosMode + z))

@[simp]
theorem desingularizedMap_zero (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) (wBar : ℝ → ℝ)
    (ω ν : ℝ) (z : harmonicComplement) :
    desingularizedMap m b hχ f hf wBar (0, ((ω, ν), z)) =
      periodicLinearizedX m b hχ f ω ν (wBar ν) (cosMode + (z : PeriodicCont)) := by
  simp [desingularizedMap]

theorem desingularizedMap_of_ne_zero (m : ℝ) (b : ℝ → ℝ)
    (hχ : IntegrableOn (fertilityKernel m b) (Ioi 0) volume)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) (wBar : ℝ → ℝ)
    {s : ℝ} (hs : s ≠ 0) (ω ν : ℝ) (z : harmonicComplement) :
    desingularizedMap m b hχ f hf wBar (s, ((ω, ν), z)) =
      s⁻¹ • periodicNonlinearMap m b hχ f hf
        (ω, ν, constPeriodic (wBar ν) + s • (cosMode + (z : PeriodicCont))) := by
  simp [desingularizedMap, hs]

end Papers.arxiv_2105_07478
