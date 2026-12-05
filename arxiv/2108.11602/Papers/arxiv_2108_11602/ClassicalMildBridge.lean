module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.TotalDuhamelBridge

import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Classical-to-Mild Bridge for the Nonlinear Poiseuille Transition Threshold

Classical PDE-to-Duhamel bridge from `IsPoiseuillePerturbationSolution` under
`IsPoiseuilleL2Regularity`, derivation of `IsPoiseuilleMildEnergySolution` and
`SatisfiesShearReynoldsEnergy`, and classical versions of Theorem 4.1 and Theorem 1.2 under
standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Classical PDE regularity bridge and nonlinear threshold theorems:
  `IsPoiseuilleL2Regularity`, `isPoiseuilleL2Regularity_iff`,
  `eq_duhamelMild_of_classical`, `isPoiseuilleMildEnergySolution_of_classical`,
  `theorem_4_1_classical`, `theorem_1_2_classical`

## Source correspondence

- Classical Poiseuille vorticity-stream system `\eqref{IVP Poiseuille}` and Theorems 4.1 / 1.2:
  `IsPoiseuilleL2Regularity`, `eq_duhamelMild_of_classical`,
  `isPoiseuilleMildEnergySolution_of_classical`, `theorem_4_1_classical`,
  `theorem_1_2_classical`
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### Classical PDE Bridge from `IsPoiseuillePerturbationSolution` -/

private lemma real_smul_modeL2 (c : ℝ) (w : ModeL2) : c • w = (c : ℂ) • w :=
  Lp.ext_iff.mpr <| by
    filter_upwards [Lp.coeFn_smul c w, Lp.coeFn_smul (c : ℂ) w] with y h1 h2
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]

private lemma integral_sq_eq_norm_sq_strip (f : StripL2) :
    ∫ z : PeriodicStrip, f z ^ 2 = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    change f z ^ 2 = f z * f z; exact sq (f z))

/-- Classical spatial $L^2$, $H^2$, $y^2$-weighted, and local time-dominated regularity predicate
for $(\omega, \psi, u)$ solving the Poiseuille vorticity-stream system. -/
def IsPoiseuilleL2Regularity (ω ψ : ℝ → PeriodicStrip → ℝ)
    (u : ℝ → PeriodicStrip → ℝ × ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t →
    MemLp (ω t) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialX (ω t)) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialY (ω t)) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialX (partialX (ω t))) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialY (partialY (ω t))) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (ψ t) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialX (ψ t)) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialY (ψ t)) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialX (partialX (ψ t))) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (partialY (partialY (ψ t))) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (fun z : PeriodicStrip ↦ z.2 ^ 2 * ω t z) 2 (volume : Measure PeriodicStrip) ∧
    MemLp (fun z : PeriodicStrip ↦ z.2 ^ 2 * partialX (ω t) z) 2
      (volume : Measure PeriodicStrip) ∧
    MemLp (fun z : PeriodicStrip ↦ (u t z).1) 2 (volume : Measure PeriodicStrip)) ∧
  (∀ T : ℝ, 0 ≤ T → ∃ G : PeriodicStrip → ℝ,
    MemLp G 2 (volume : Measure PeriodicStrip) ∧
    ∀ s ∈ Set.Icc 0 T, ∀ z : PeriodicStrip,
      |partialT ω s z| ≤ G z ∧ |partialX (ω s) z| ≤ G z ∧ |partialY (ω s) z| ≤ G z ∧
        |(u s z).1| ≤ G z)

/-- Characterization of `IsPoiseuilleL2Regularity`. -/
@[simp, grind =] lemma isPoiseuilleL2Regularity_iff (ω ψ : ℝ → PeriodicStrip → ℝ)
    (u : ℝ → PeriodicStrip → ℝ × ℝ) :
    IsPoiseuilleL2Regularity ω ψ u ↔
      (∀ t : ℝ, 0 ≤ t →
        MemLp (ω t) 2 (volume : Measure PeriodicStrip) ∧
        MemLp (partialX (ω t)) 2 (volume : Measure PeriodicStrip) ∧
        MemLp (partialY (ω t)) 2 (volume : Measure PeriodicStrip) ∧
        MemLp (partialX (partialX (ω t))) 2 (volume : Measure PeriodicStrip) ∧
        MemLp (partialY (partialY (ω t))) 2 (volume : Measure PeriodicStrip) ∧
        MemLp (ψ t) 2 (volume : Measure PeriodicStrip) ∧
        MemLp (partialX (ψ t)) 2 (volume : Measure PeriodicStrip) ∧
        MemLp (partialY (ψ t)) 2 (volume : Measure PeriodicStrip) ∧
        MemLp (partialX (partialX (ψ t))) 2 (volume : Measure PeriodicStrip) ∧
        MemLp (partialY (partialY (ψ t))) 2 (volume : Measure PeriodicStrip) ∧
        MemLp (fun z : PeriodicStrip ↦ z.2 ^ 2 * ω t z) 2 (volume : Measure PeriodicStrip) ∧
        MemLp (fun z : PeriodicStrip ↦ z.2 ^ 2 * partialX (ω t) z) 2
          (volume : Measure PeriodicStrip) ∧
        MemLp (fun z : PeriodicStrip ↦ (u t z).1) 2 (volume : Measure PeriodicStrip)) ∧
      (∀ T : ℝ, 0 ≤ T → ∃ G : PeriodicStrip → ℝ,
        MemLp G 2 (volume : Measure PeriodicStrip) ∧
        ∀ s ∈ Set.Icc 0 T, ∀ z : PeriodicStrip,
          |partialT ω s z| ≤ G z ∧ |partialX (ω s) z| ≤ G z ∧ |partialY (ω s) z| ≤ G z ∧
            |(u s z).1| ≤ G z) := by
  rfl

private lemma contDiff_liftTimeStrip_slice' {m : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → PeriodicStrip → E} (hF : ContDiff ℝ m (liftTimeStrip F))
    (t : ℝ) : ContDiff ℝ m (liftStrip (F t)) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

private lemma hasDerivAt_tSlice' {F : ℝ → PeriodicStrip → ℝ}
    (hF : ContDiff ℝ 2 (liftTimeStrip F)) (t : ℝ) (z : PeriodicStrip) :
    HasDerivAt (fun s : ℝ ↦ F s z) (partialT F t z) t := by
  rcases z with ⟨θ, y⟩; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hg : DifferentiableAt ℝ (liftTimeStrip F) (t, (x, y)) :=
    hF.differentiable two_ne_zero (t, (x, y))
  have hi : DifferentiableAt ℝ (fun s : ℝ ↦ (s, (x, y))) t :=
    differentiableAt_id.prodMk (differentiableAt_const (x, y))
  exact (hg.comp t hi).hasDerivAt

private lemma ae_stripModeCLM_toLp' {g : PeriodicStrip → ℝ}
    (hg : MemLp g 2 (volume : Measure PeriodicStrip)) (j : ℤ) :
    (stripModeCLM j (hg.toLp g) : ℝ → ℂ) =ᵐ[volume] xFourierCoeff (fun p ↦ (g p : ℂ)) j := by
  let u : PeriodicStrip → ℝ := hg.toLp g
  have h : u =ᵐ[volume] g := hg.coeFn_toLp
  rw [Measure.volume_eq_prod] at h
  have hslice : ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure Torus2Pi),
      u (x, y) = g (x, y) :=
    Measure.ae_ae_of_ae_prod
      ((QuasiMeasurePreserving.tendsto_ae Measure.measurePreserving_swap.quasiMeasurePreserving)
        |>.eventually h)
  filter_upwards [coeFn_stripModeCLM j (hg.toLp g), hslice] with y hy hx
  rw [hy, xFourierCoeff_eq_integral, xFourierCoeff_eq_integral]
  exact congrArg _ (integral_congr_ae (hx.mono fun x hxy ↦ by dsimp only [u] at hxy ⊢; rw [hxy]))

private lemma hasDerivAt_parametric_two_pi_complex' {G : ℝ → ℝ → ℂ}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), G s x)
      (∫ x in (0 : ℝ)..(2 * Real.pi), deriv (fun s : ℝ ↦ G s x) s₀) s₀ := by
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (x₀ := s₀) Filter.univ_mem (a := (0 : ℝ)) (b := 2 * Real.pi) hG.contDiffOn
  have hcont_d : Continuous (fun x : ℝ ↦ deriv (fun s : ℝ ↦ G s x) s₀) := by
    have heq : (fun x : ℝ ↦ deriv (fun s : ℝ ↦ G s x) s₀) =
        fun x : ℝ ↦ fderiv ℝ (Function.uncurry G) (s₀, x) (1, 0) := funext fun x ↦ by
      have hi : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) s₀ :=
        (hasDerivAt_id' s₀).prodMk (hasDerivAt_const s₀ x)
      exact ((hG.differentiable one_ne_zero (s₀, x)).hasFDerivAt.comp_hasDerivAt s₀ hi).deriv
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℂ (1, 0)).continuous.comp
      ((hG.fderiv_right (m := 0) (by simp)).continuous.comp
        (continuous_const.prodMk continuous_id))
  have hc : Continuous (fun x : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ G s x) s₀) := by
    rw [show (fun x : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ G s x) s₀) = fun x : ℝ ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (fun s : ℝ ↦ G s x) s₀)
      from funext fun _ ↦ ContinuousLinearMap.ext_ring (one_mul _).symm]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℂ 1).continuous.comp hcont_d
  have hd := hfd.hasDerivAt
  rwa [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ContinuousLinearMap.integral_apply hc.integrableOn_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hd

private lemma memModeH1_stripModeCLM_toLp {f : PeriodicStrip → ℝ}
    (hf_cd : ContDiff ℝ 1 (liftStrip f))
    (hf : MemLp f 2 (volume : Measure PeriodicStrip))
    (hfy : MemLp (partialY f) 2 (volume : Measure PeriodicStrip)) (j : ℤ) :
    MemModeH1 (stripModeCLM j (hf.toLp f)) := by
  refine ((memModeH1_iff_weakDeriv (v := stripModeCLM j (hfy.toLp (partialY f)))).mpr
    fun φ ↦ ?_).1
  let A : ℝ → ℂ := xFourierCoeff (fun p ↦ (f p : ℂ)) j
  let B : ℝ → ℂ := xFourierCoeff (fun p ↦ (partialY f p : ℂ)) j
  have hA_ae := ae_stripModeCLM_toLp' hf j
  have hB_ae := ae_stripModeCLM_toLp' hfy j
  have hA_d : ∀ y : ℝ, HasDerivAt A (B y) y := fun y₀ ↦ by
    let G : ℝ → ℝ → ℂ := fun y x ↦
      Complex.ofReal (liftStrip f (x, y)) * Complex.exp (-Complex.I * (j : ℂ) * Complex.ofReal x)
    have hG : ContDiff ℝ 1 (Function.uncurry G) :=
      (Complex.ofRealCLM.contDiff.comp (hf_cd.comp (contDiff_snd.prodMk contDiff_fst))).mul
        (Complex.contDiff_exp.comp (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp contDiff_snd)))
    have hslice_d : ∀ x : ℝ, deriv (fun y : ℝ ↦ G y x) y₀ =
        Complex.ofReal (partialY f ((x : Torus2Pi), y₀)) *
          Complex.exp (-Complex.I * (j : ℂ) * Complex.ofReal x) := fun x ↦ by
      have hy : HasDerivAt (fun y : ℝ ↦ f ((x : Torus2Pi), y))
          (partialY f ((x : Torus2Pi), y₀)) y₀ :=
        ((hf_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable
          one_ne_zero y₀).hasDerivAt
      exact (hy.ofReal_comp.mul_const _).deriv
    have hpar :=
      (hasDerivAt_parametric_two_pi_complex' hG y₀).const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
    have hA_eq : A = fun y ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ x in (0 : ℝ)..(2 * Real.pi), G y x :=
      funext fun y ↦ xFourierCoeff_eq_intervalIntegral (fun p ↦ (f p : ℂ)) j y
    have hB_eq : B y₀ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ x in (0 : ℝ)..(2 * Real.pi), deriv (fun y : ℝ ↦ G y x) y₀ := by
      rw [show B y₀ = _ from xFourierCoeff_eq_intervalIntegral (fun p ↦ (partialY f p : ℂ)) j y₀]
      simp only [hslice_d]
    rwa [← hA_eq, ← hB_eq] at hpar
  let u : ℝ → ℂ := fun y ↦ starRingEnd ℂ (A y)
  let u' : ℝ → ℂ := fun y ↦ starRingEnd ℂ (B y)
  let v : ℝ → ℂ := fun y ↦ φ y
  let v' : ℝ → ℂ := fun y ↦ deriv φ y
  have hu_m : MemLp u 2 volume := (Lp.memLp (modeConj (stripModeCLM j (hf.toLp f)))).ae_eq
    ((coeFn_modeConj _).trans (hA_ae.mono fun y hy ↦ by dsimp only [u]; rw [hy]))
  have hu'_m : MemLp u' 2 volume :=
    (Lp.memLp (modeConj (stripModeCLM j (hfy.toLp (partialY f))))).ae_eq
      ((coeFn_modeConj _).trans (hB_ae.mono fun y hy ↦ by dsimp only [u']; rw [hy]))
  have hv_m : MemLp v 2 volume := φ.memLp 2 volume
  have hv'_m : MemLp v' 2 volume := (SchwartzMap.derivCLM ℂ ℂ φ).memLp 2 volume
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ ↦ Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y (hA_d y))
    (fun y _ ↦ φ.hasDerivAt y)
    (hu_m.integrable_mul hv'_m) (hu'_m.integrable_mul hv_m) (hu_m.integrable_mul hv_m)
  rw [modeDerivY_schwartz φ, L2.inner_def, L2.inner_def]
  refine (integral_congr_ae ?_).trans (hibp.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hA_ae, (SchwartzMap.derivCLM ℂ ℂ φ).coeFn_toLp 2 volume] with y h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]; rfl
  · filter_upwards [hB_ae, φ.coeFn_toLp 2 volume] with y h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]; rfl

private lemma memModeY2_and_modeMulY2_toLp {f : PeriodicStrip → ℝ}
    (hf : MemLp f 2 (volume : Measure PeriodicStrip))
    (hf_y2 : MemLp (fun z : PeriodicStrip ↦ z.2 ^ 2 * f z) 2 (volume : Measure PeriodicStrip))
    (j : ℤ) :
    MemModeY2 (stripModeCLM j (hf.toLp f)) ∧
      modeMulY2 (stripModeCLM j (hf.toLp f)) =
        stripModeCLM j (hf_y2.toLp (fun z ↦ z.2 ^ 2 * f z)) := by
  have hae : (fun y : ℝ ↦ ((y : ℂ) ^ 2) * stripModeCLM j (hf.toLp f) y) =ᵐ[volume]
      (stripModeCLM j (hf_y2.toLp (fun z ↦ z.2 ^ 2 * f z)) : ℝ → ℂ) := by
    filter_upwards [ae_stripModeCLM_toLp' hf j, ae_stripModeCLM_toLp' hf_y2 j] with y h1 h2
    rw [h1, h2, xFourierCoeff_eq_integral, xFourierCoeff_eq_integral, mul_left_comm,
      ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; push_cast; ring)
  have hy2 : MemModeY2 (stripModeCLM j (hf.toLp f)) :=
    (memModeY2_iff _).mpr ((Lp.memLp _).ae_eq hae.symm)
  refine ⟨hy2, Lp.ext_iff.mpr ((coeFn_modeMulY2 hy2).trans hae)⟩

private lemma stripModeCLM_toLp_y2_partialX {ω : PeriodicStrip → ℝ}
    (hω_cd : ContDiff ℝ 1 (liftStrip ω))
    (hω : MemLp ω 2 (volume : Measure PeriodicStrip))
    (hω_y2 : MemLp (fun z : PeriodicStrip ↦ z.2 ^ 2 * ω z) 2 (volume : Measure PeriodicStrip))
    (hωx_y2 : MemLp (fun z : PeriodicStrip ↦ z.2 ^ 2 * partialX ω z) 2
      (volume : Measure PeriodicStrip)) (j : ℤ) :
    stripModeCLM j (hωx_y2.toLp (fun z ↦ z.2 ^ 2 * partialX ω z)) =
      (Complex.I * (j : ℂ)) • modeMulY2 (stripModeCLM j (hω.toLp ω)) := by
  let g : PeriodicStrip → ℝ := fun z ↦ z.2 ^ 2 * ω z
  have hg_cd : ContDiff ℝ 1 (liftStrip g) := ((contDiff_snd (𝕜 := ℝ)).pow 2).mul hω_cd
  have hpx_g : partialX g = fun z ↦ z.2 ^ 2 * partialX ω z := funext fun z ↦ by
    rcases z with ⟨θ, y⟩; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [partialX_coe, partialX_coe]
    have hd : HasDerivAt (fun x' : ℝ ↦ ω ((x' : Torus2Pi), y))
        (deriv (fun x' : ℝ ↦ ω ((x' : Torus2Pi), y)) x) x :=
      ((hω_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x).hasDerivAt
    simp [g]
  have hg_x : MemLp (partialX g) 2 volume := hpx_g ▸ hωx_y2
  have hto : hωx_y2.toLp (fun z ↦ z.2 ^ 2 * partialX ω z) = hg_x.toLp (partialX g) :=
    (MemLp.toLp_eq_toLp_iff hωx_y2 hg_x).mpr (Eventually.of_forall fun z ↦ by rw [hpx_g])
  rw [hto, stripModeCLM_toLp_partialX hg_cd hω_y2 hg_x j,
    (memModeY2_and_modeMulY2_toLp hω hω_y2 j).2]

private lemma continuousOn_toLp_of_dominated {f : ℝ → PeriodicStrip → ℝ} {T : ℝ}
    (hf_mem : ∀ t ∈ Set.Icc 0 T, MemLp (f t) 2 (volume : Measure PeriodicStrip))
    (hf_cont : ∀ z : PeriodicStrip, ContinuousOn (fun t : ℝ ↦ f t z) (Set.Icc 0 T))
    {G : PeriodicStrip → ℝ} (hG : MemLp G 2 (volume : Measure PeriodicStrip))
    (hdom : ∀ t ∈ Set.Icc 0 T, ∀ z : PeriodicStrip, |f t z| ≤ G z) :
    ContinuousOn (fun t : ℝ ↦ if ht : t ∈ Set.Icc 0 T then (hf_mem t ht).toLp (f t) else 0)
      (Set.Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro t t₀ ht
  let F : Set.Icc 0 T → StripL2 := fun r ↦ (hf_mem (r : ℝ) r.2).toLp (f (r : ℝ))
  have hF_eq : (Set.Icc 0 T).domRestrict
      (fun t ↦ if ht : t ∈ Set.Icc 0 T then (hf_mem t ht).toLp (f t) else 0) = F :=
    funext fun r ↦ by dsimp only [Set.domRestrict, F]; exact dite_eq_left r.2
  rw [hF_eq]
  have hnorm : Tendsto (fun n : ℕ ↦ ‖F (t n) - F t₀‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, ‖F (t n) - F t₀‖ ^ 2 =
        ∫ z : PeriodicStrip, (f (t n : ℝ) z - f (t₀ : ℝ) z) ^ 2 := fun n ↦ by
      rw [← integral_sq_eq_norm_sq_strip]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F (t n)) (F t₀), (hf_mem _ (t n).2).coeFn_toLp,
        (hf_mem _ t₀.2).coeFn_toLp] with z hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    simp_rw [heq]; conv_rhs => rw [← integral_zero (α := PeriodicStrip) (G := ℝ) (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ 4 * G z ^ 2)
      (fun n ↦ ((hf_mem _ (t n).2).aestronglyMeasurable.sub
        (hf_mem _ t₀.2).aestronglyMeasurable).pow 2)
      (hG.integrable_sq.const_mul 4) (fun n ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hab : |f (t n : ℝ) z - f (t₀ : ℝ) z| ≤ 2 * G z :=
          (abs_sub _ _).trans (by linarith [hdom _ (t n).2 z, hdom _ t₀.2 z])
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
        simpa only [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq)
      (Eventually.of_forall fun z ↦ by
        have hc : Continuous (fun r : Set.Icc 0 T ↦ f (r : ℝ) z) :=
          continuousOn_iff_continuous_domRestrict.mp (hf_cont z)
        have hlim := hc.continuousAt.tendsto.comp ht
        simpa only [Function.comp_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] using (hlim.sub_const (f (t₀ : ℝ) z)).pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hnorm

private lemma memLp_partialT_of_dominated {ω : ℝ → PeriodicStrip → ℝ}
    (hω_cd : ContDiff ℝ 2 (liftTimeStrip ω))
    (hω_mem : ∀ t : ℝ, 0 ≤ t → MemLp (ω t) 2 (volume : Measure PeriodicStrip))
    {T : ℝ} {G : PeriodicStrip → ℝ} (hG : MemLp G 2 (volume : Measure PeriodicStrip))
    (hdom : ∀ s ∈ Set.Icc 0 T, ∀ z : PeriodicStrip, |partialT ω s z| ≤ G z)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    MemLp (partialT ω t) 2 (volume : Measure PeriodicStrip) := by
  have hmeas : AEStronglyMeasurable (partialT ω t) volume := by
    let g : ℕ → PeriodicStrip → ℝ := fun n z ↦ (n + 1 : ℝ) * (ω (t + 1 / (n + 1 : ℝ)) z - ω t z)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := g) (fun n : ℕ ↦ ?_)
      (Eventually.of_forall fun z ↦ ?_)
    · have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have h1 := (hω_mem (t + 1 / (n + 1 : ℝ)) (by linarith [ht.1])).aestronglyMeasurable
      have h2 := (hω_mem t ht.1).aestronglyMeasurable
      exact (h1.sub h2).const_mul (n + 1 : ℝ)
    · have hslope : Tendsto (fun s : ℝ ↦ (s - t)⁻¹ * (ω s z - ω t z)) (𝓝[≠] t)
          (𝓝 (partialT ω t z)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_tSlice' hω_cd t z)).congr fun s ↦ by
          rw [slope_def_field, div_eq_inv_mul]
      have htend : Tendsto (fun n : ℕ ↦ t + 1 / (n + 1 : ℝ)) atTop (𝓝[≠] t) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
        simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
      refine (hslope.comp htend).congr fun n ↦ ?_
      dsimp only [Function.comp_def, g]
      rw [add_sub_cancel_left, one_div, inv_inv]
  exact hG.mono hmeas (Eventually.of_forall fun z ↦ by
    rw [Real.norm_eq_abs]; exact (hdom t ht z).trans (le_abs_self (G z)))

private lemma hasDerivWithinAt_toLp_of_dominated {ω : ℝ → PeriodicStrip → ℝ}
    (hω_cd : ContDiff ℝ 2 (liftTimeStrip ω))
    (hω_mem : ∀ t : ℝ, 0 ≤ t → MemLp (ω t) 2 (volume : Measure PeriodicStrip))
    {ωL2 : ℝ → StripL2} (hω_ae : ∀ t : ℝ, 0 ≤ t → (ωL2 t : PeriodicStrip → ℝ) =ᵐ[volume] ω t)
    {t : ℝ} (ht : 0 ≤ t) {G : PeriodicStrip → ℝ}
    (hG : MemLp G 2 (volume : Measure PeriodicStrip))
    (hdom : ∀ s ∈ Set.Icc 0 (t + 1), ∀ z : PeriodicStrip, |partialT ω s z| ≤ G z)
    (hdt : MemLp (partialT ω t) 2 (volume : Measure PeriodicStrip)) :
    HasDerivWithinAt ωL2 (hdt.toLp (partialT ω t)) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_seq_tendsto]
  intro u hu_lim
  have hev_in : ∀ᶠ n in atTop, u n ∈ (Set.Ici 0 \ {t}) ∩ Set.Iio (t + 1) :=
    Filter.Eventually.and (hu_lim self_mem_nhdsWithin)
      (hu_lim (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_in
  let v : ℕ → ℝ := fun n ↦ u (n + N)
  have hv_mem : ∀ n : ℕ, v n ∈ Set.Icc 0 (t + 1) ∧ v n ≠ t := fun n ↦ by
    have h := hN (n + N) (by omega)
    exact ⟨⟨h.1.1, h.2.le⟩, h.1.2⟩
  have hv_lim : Tendsto v atTop (𝓝[≠] t) :=
    (hu_lim.mono_right (nhdsWithin_mono t fun _ hx ↦ hx.2)).comp (tendsto_add_atTop_nat N)
  have heq : ∀ n : ℕ, ‖slope ωL2 t (v n) - hdt.toLp (partialT ω t)‖ ^ 2 =
      ∫ z : PeriodicStrip, ((v n - t)⁻¹ * (ω (v n) z - ω t z) - partialT ω t z) ^ 2 :=
    fun n ↦ by
      rw [← integral_sq_eq_norm_sq_strip]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (slope ωL2 t (v n)) (hdt.toLp (partialT ω t)),
        Lp.coeFn_smul (v n - t)⁻¹ (ωL2 (v n) - ωL2 t), Lp.coeFn_sub (ωL2 (v n)) (ωL2 t),
        hω_ae (v n) (hv_mem n).1.1, hω_ae t ht, hdt.coeFn_toLp] with z hsub hsm hsub2 h1 h2 h3
      rw [hsub, Pi.sub_apply, slope_def_module, hsm, Pi.smul_apply, smul_eq_mul, hsub2,
        Pi.sub_apply, h1, h2, h3]
  have hnorm : Tendsto (fun n : ℕ ↦ ‖slope ωL2 t (v n) - hdt.toLp (partialT ω t)‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [heq]; rw [← integral_zero (α := PeriodicStrip) (G := ℝ) (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ 4 * G z ^ 2) (fun n ↦ ?_)
      (hG.integrable_sq.const_mul 4) (fun n ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ ?_)
    · exact ((((hω_mem (v n) (hv_mem n).1.1).sub (hω_mem t ht)).const_mul
        (v n - t)⁻¹).sub hdt).aestronglyMeasurable.pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hmvt : |(v n - t)⁻¹ * (ω (v n) z - ω t z)| ≤ G z := by
        rcases lt_or_gt_of_ne (hv_mem n).2 with hlt | hgt
        · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ ω s z)
            (fun s : ℝ ↦ partialT ω s z) hlt
            (fun s _ ↦ (hasDerivAt_tSlice' hω_cd s z).continuousAt.continuousWithinAt)
            (fun s _ ↦ hasDerivAt_tSlice' hω_cd s z)
          rw [show (v n - t)⁻¹ * (ω (v n) z - ω t z) = (ω t z - ω (v n) z) / (t - v n) by
              field_simp [sub_ne_zero.mpr hlt.ne, sub_ne_zero.mpr hlt.ne.symm]; ring,
            ← hslope]
          exact hdom c ⟨(hv_mem n).1.1.trans hc.1.le, hc.2.le.trans (by linarith)⟩ z
        · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ ω s z)
            (fun s : ℝ ↦ partialT ω s z) hgt
            (fun s _ ↦ (hasDerivAt_tSlice' hω_cd s z).continuousAt.continuousWithinAt)
            (fun s _ ↦ hasDerivAt_tSlice' hω_cd s z)
          rw [← div_eq_inv_mul, ← hslope]
          exact hdom c ⟨ht.trans hc.1.le, hc.2.le.trans (hv_mem n).1.2⟩ z
      have hab : |(v n - t)⁻¹ * (ω (v n) z - ω t z) - partialT ω t z| ≤ 2 * G z :=
        (abs_sub _ _).trans (by linarith [hdom t ⟨ht, by linarith⟩ z])
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
      simpa only [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
    · have hslope : Tendsto (fun s : ℝ ↦ (s - t)⁻¹ * (ω s z - ω t z)) (𝓝[≠] t)
          (𝓝 (partialT ω t z)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_tSlice' hω_cd t z)).congr fun s ↦ by
          rw [slope_def_field, div_eq_inv_mul]
      simpa only [Function.comp_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] using ((hslope.comp hv_lim).sub_const (partialT ω t z)).pow 2
  rw [← tendsto_add_atTop_iff_nat N, tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun n : ℕ ↦
      Real.sqrt (‖slope ωL2 t (v n) - hdt.toLp (partialT ω t)‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

private lemma ae_totalForcing_eq {ω ψ : PeriodicStrip → ℝ} {u : PeriodicStrip → ℝ × ℝ}
    (hω_cd : ContDiff ℝ 1 (liftStrip ω)) (hψ_cd : ContDiff ℝ 2 (liftStrip ψ))
    (hlap : ∀ z : PeriodicStrip, ω z = laplacian2D ψ z)
    (hu_eq : ∀ z : PeriodicStrip, u z = perpGrad2D ψ z)
    (hω : MemLp ω 2 (volume : Measure PeriodicStrip))
    (hωx : MemLp (partialX ω) 2 (volume : Measure PeriodicStrip))
    (hωy : MemLp (partialY ω) 2 (volume : Measure PeriodicStrip))
    (hψ : MemLp ψ 2 (volume : Measure PeriodicStrip))
    (hψx : MemLp (partialX ψ) 2 (volume : Measure PeriodicStrip))
    (hψy : MemLp (partialY ψ) 2 (volume : Measure PeriodicStrip))
    (hψxx : MemLp (partialX (partialX ψ)) 2 (volume : Measure PeriodicStrip))
    (hψyy : MemLp (partialY (partialY ψ)) 2 (volume : Measure PeriodicStrip))
    (hu1 : MemLp (fun z : PeriodicStrip ↦ (u z).1) 2 (volume : Measure PeriodicStrip)) :
    (stripTotalNonlinearForcing (projZeroL2 (hu1.toLp (fun z ↦ (u z).1))) (hω.toLp ω) :
        PeriodicStrip → ℝ) =ᵐ[volume]
      fun z : PeriodicStrip ↦ -advect2D u ω z := by
  have hω_h1 := memStripH1_toLp hω_cd hω hωx hωy
  have hsh := toLp_shearVorticity_eq_neg_stripPartialY hψ_cd hlap hu_eq hω hu1
  have hu_s_inf : eLpNorm (projZeroL2 (hu1.toLp (fun z ↦ (u z).1))) ⊤ volume ≠ ⊤ :=
    eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero hsh.1 hsh.2.1
  have hinf : stripPairLinfty (stripVelNonzeroX (hω.toLp ω)) (stripVelNonzeroY (hω.toLp ω)) ≠ ⊤ :=
    stripPairLinfty_stripVelNonzero_ne_top_of_memStripH1 (memStripH1_projNonzeroL2 hω_h1)
  have hu1_eq : (fun z : PeriodicStrip ↦ (u z).1) = fun z ↦ (perpGrad2D ψ z).1 :=
    funext fun z ↦ congrArg Prod.fst (hu_eq z)
  have hu2_eq : (fun z : PeriodicStrip ↦ (u z).2) = fun z ↦ (perpGrad2D ψ z).2 :=
    funext fun z ↦ congrArg Prod.snd (hu_eq z)
  have hu2 : MemLp (fun z : PeriodicStrip ↦ (u z).2) 2 volume := by
    simpa only [hu2_eq, perpGrad2D_snd] using hψx
  have hvelX : projNonzeroL2 (hu1.toLp (fun z ↦ (u z).1)) = stripVelNonzeroX (hω.toLp ω) := by
    have h1 : hu1.toLp (fun z ↦ (u z).1) =
        (hu1_eq ▸ hu1).toLp (fun z ↦ (perpGrad2D ψ z).1) :=
      (MemLp.toLp_eq_toLp_iff hu1 (hu1_eq ▸ hu1)).mpr
        (Eventually.of_forall fun z ↦ congrFun hu1_eq z)
    rw [h1]
    exact projNonzeroL2_toLp_perpGrad2D_fst_eq_stripVelNonzeroX hψ_cd
      (fun z ↦ (hlap z).symm) hψ hψx hψy hψxx hψyy hω (hu1_eq ▸ hu1)
  have hvelY : projNonzeroL2 (hu2.toLp (fun z ↦ (u z).2)) = stripVelNonzeroY (hω.toLp ω) := by
    have h2 : hu2.toLp (fun z ↦ (u z).2) =
        (hu2_eq ▸ hu2).toLp (fun z ↦ (perpGrad2D ψ z).2) :=
      (MemLp.toLp_eq_toLp_iff hu2 (hu2_eq ▸ hu2)).mpr
        (Eventually.of_forall fun z ↦ congrFun hu2_eq z)
    rw [h2]
    exact projNonzeroL2_toLp_perpGrad2D_snd_eq_stripVelNonzeroY hψ_cd
      (fun z ↦ (hlap z).symm) hψ hψx hψy hψxx hψyy hω (hu2_eq ▸ hu2)
  have hwx : (stripPartialX (hω.toLp ω) : PeriodicStrip → ℝ) =ᵐ[volume] partialX ω := by
    rw [stripPartialX_toLp hω_cd hω hωx]; exact hωx.coeFn_toLp
  have hwy : (stripPartialY (hω.toLp ω) : PeriodicStrip → ℝ) =ᵐ[volume] partialY ω := by
    rw [stripPartialY_toLp hω_cd hω hωx hωy]; exact hωy.coeFn_toLp
  have hus : (projZeroL2 (hu1.toLp (fun z ↦ (u z).1)) : PeriodicStrip → ℝ) =ᵐ[volume]
      fun p ↦ (vecProjZero u p).1 := coeFn_projZeroL2_toLp hu1
  have hun1 : (stripVelNonzeroX (hω.toLp ω) : PeriodicStrip → ℝ) =ᵐ[volume]
      fun p ↦ (vecProjNonzero u p).1 := by
    rw [← hvelX]; exact coeFn_projNonzeroL2_toLp hu1
  have hun2 : (stripVelNonzeroY (hω.toLp ω) : PeriodicStrip → ℝ) =ᵐ[volume]
      fun p ↦ (vecProjNonzero u p).2 := by
    rw [← hvelY]; exact coeFn_projNonzeroL2_toLp hu2
  have hu_split : ∀ p : PeriodicStrip, (vecProjZero u p).2 = 0 := fun p ↦ by
    rw [vecProjZero_snd, show (fun q ↦ (u q).2) = partialX ψ from
      funext fun q ↦ by rw [hu_eq q, perpGrad2D_snd]]
    exact projZero_partialX_eq_zero_of_contDiff (hψ_cd.of_le one_le_two) p
  filter_upwards [Lp.coeFn_neg (stripMulLinftyL2 (projZeroL2 (hu1.toLp (fun z ↦ (u z).1)))
      (stripPartialX (projNonzeroL2 (hω.toLp ω))) + stripAdvectNonzero (hω.toLp ω)),
    Lp.coeFn_add (stripMulLinftyL2 (projZeroL2 (hu1.toLp (fun z ↦ (u z).1)))
      (stripPartialX (projNonzeroL2 (hω.toLp ω)))) (stripAdvectNonzero (hω.toLp ω)),
    coeFn_stripMulLinftyL2 hu_s_inf, coeFn_stripAdvectNonzero hinf,
    hus, hun1, hun2, hwx, hwy] with p hneg hadd hmul hadv hs hn1 hn2 hx hy
  rw [stripTotalNonlinearForcing_def, hneg, Pi.neg_apply, hadd, Pi.add_apply, hmul, hadv,
    stripPartialX_projNonzeroL2, hs, hn1, hn2, hx, hy, advect2D_def]
  have h1 : (vecProjZero u p).1 + (vecProjNonzero u p).1 = (u p).1 := by
    simpa only [Prod.fst_add] using congrArg Prod.fst (vecProjZero_add_vecProjNonzero u p)
  have h2 : (vecProjNonzero u p).2 = (u p).2 := by
    have hp := congrArg Prod.snd (vecProjZero_add_vecProjNonzero u p)
    rw [Prod.snd_add, hu_split p, zero_add] at hp; exact hp
  rw [← h1, h2]; ring

private lemma continuous_fderiv_time_slice {F : ℝ → PeriodicStrip → ℝ}
    (hF : ContDiff ℝ 2 (liftTimeStrip F)) (v : ℝ × (ℝ × ℝ)) (z : PeriodicStrip) :
    Continuous (fun s : ℝ ↦
      fderiv ℝ (liftTimeStrip F) (s, ((QuotientAddGroup.mk_surjective z.1).choose, z.2)) v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
    (((hF.of_le one_le_two).fderiv_right (m := 0) (by simp)).continuous.comp
      (continuous_id.prodMk continuous_const))

private lemma partialX_time_eq_fderiv {F : ℝ → PeriodicStrip → ℝ}
    (hF : ContDiff ℝ 2 (liftTimeStrip F)) (s : ℝ) (z : PeriodicStrip) :
    partialX (F s) z = fderiv ℝ (liftTimeStrip F)
      (s, ((QuotientAddGroup.mk_surjective z.1).choose, z.2)) (0, (1, 0)) := by
  let x := (QuotientAddGroup.mk_surjective z.1).choose
  have hx : (x : Torus2Pi) = z.1 := (QuotientAddGroup.mk_surjective z.1).choose_spec
  have hi : HasDerivAt (fun x' : ℝ ↦ (s, (x', z.2))) (0, (1, 0)) x :=
    (hasDerivAt_const x s).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x z.2))
  have hf : HasFDerivAt (liftTimeStrip F) (fderiv ℝ (liftTimeStrip F) (s, (x, z.2)))
      (s, (x, z.2)) :=
    (hF.differentiable two_ne_zero (s, (x, z.2))).hasFDerivAt
  have hd := hf.comp_hasDerivAt x hi
  have hz : z = ((x : Torus2Pi), z.2) := Prod.ext hx.symm rfl
  conv_lhs => rw [hz, partialX_coe]
  exact hd.deriv

private lemma partialY_time_eq_fderiv {F : ℝ → PeriodicStrip → ℝ}
    (hF : ContDiff ℝ 2 (liftTimeStrip F)) (s : ℝ) (z : PeriodicStrip) :
    partialY (F s) z = fderiv ℝ (liftTimeStrip F)
      (s, ((QuotientAddGroup.mk_surjective z.1).choose, z.2)) (0, (0, 1)) := by
  let x := (QuotientAddGroup.mk_surjective z.1).choose
  have hx : (x : Torus2Pi) = z.1 := (QuotientAddGroup.mk_surjective z.1).choose_spec
  have hi : HasDerivAt (fun y' : ℝ ↦ (s, (x, y'))) (0, (0, 1)) z.2 :=
    (hasDerivAt_const z.2 s).prodMk ((hasDerivAt_const z.2 x).prodMk (hasDerivAt_id' z.2))
  have hf : HasFDerivAt (liftTimeStrip F) (fderiv ℝ (liftTimeStrip F) (s, (x, z.2)))
      (s, (x, z.2)) :=
    (hF.differentiable two_ne_zero (s, (x, z.2))).hasFDerivAt
  have hd := hf.comp_hasDerivAt z.2 hi
  have hz : z = ((x : Torus2Pi), z.2) := Prod.ext hx.symm rfl
  conv_lhs => rw [hz, partialY_def]
  exact hd.deriv

private lemma continuousOn_totalNonlinearForcing_of_classical {ν : ℝ}
    {ω ψ : ℝ → PeriodicStrip → ℝ} {u : ℝ → PeriodicStrip → ℝ × ℝ} {ωL2 u_sL2 : ℝ → StripL2}
    (hsol : IsPoiseuillePerturbationSolution ν ω ψ u)
    (hreg : IsPoiseuilleL2Regularity ω ψ u)
    (hω_ae : ∀ t : ℝ, 0 ≤ t → (ωL2 t : PeriodicStrip → ℝ) =ᵐ[volume] ω t)
    (hu_s_ae : ∀ t : ℝ, 0 ≤ t →
      (u_sL2 t : PeriodicStrip → ℝ) =ᵐ[volume] fun z ↦ (vecProjZero (u t) z).1)
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun τ : ℝ ↦ stripTotalNonlinearForcing (u_sL2 τ) (ωL2 τ)) (Set.Icc 0 T) := by
  obtain ⟨hω_cd, hψ_cd, _, hlap, hu_eq⟩ := hsol
  obtain ⟨hmem, hdom_ex⟩ := hreg
  obtain ⟨G, hG, hdom⟩ := hdom_ex T hT
  have hωL2_eq : ∀ s : ℝ, (hs : 0 ≤ s) → ωL2 s = (hmem s hs).1.toLp (ω s) := fun s hs ↦
    Lp.ext_iff.mpr ((hω_ae s hs).trans (hmem s hs).1.coeFn_toLp.symm)
  have hu_sL2_eq : ∀ s : ℝ, (hs : 0 ≤ s) →
      u_sL2 s = projZeroL2 ((hmem s hs).2.2.2.2.2.2.2.2.2.2.2.2.toLp (fun z ↦ (u s z).1)) :=
    fun s hs ↦ Lp.ext_iff.mpr ((hu_s_ae s hs).trans
      (coeFn_projZeroL2_toLp (hmem s hs).2.2.2.2.2.2.2.2.2.2.2.2).symm)
  have hω_h1 : ∀ s : ℝ, (hs : 0 ≤ s) → MemStripH1 (ωL2 s) := fun s hs ↦ by
    rw [hωL2_eq s hs]
    exact memStripH1_toLp ((contDiff_liftTimeStrip_slice' hω_cd s).of_le one_le_two)
      (hmem s hs).1 (hmem s hs).2.1 (hmem s hs).2.2.1
  have hu_s_prop : ∀ s : ℝ, (hs : 0 ≤ s) →
      projNonzeroL2 (u_sL2 s) = 0 ∧ MemStripH1 (u_sL2 s) ∧
        stripPartialY (u_sL2 s) = -projZeroL2 (ωL2 s) := fun s hs ↦ by
    rw [hu_sL2_eq s hs, hωL2_eq s hs]
    exact toLp_shearVorticity_eq_neg_stripPartialY (contDiff_liftTimeStrip_slice' hψ_cd s)
      (hlap s hs) (hu_eq s hs) (hmem s hs).1 (hmem s hs).2.2.2.2.2.2.2.2.2.2.2.2
  have hω_cont : ContinuousOn ωL2 (Set.Icc 0 T) := by
    let G₀ : PeriodicStrip → ℝ := fun z ↦ |ω 0 z| + T * G z
    have hG₀ : MemLp G₀ 2 volume := ((hmem 0 le_rfl).1.abs).add (hG.const_mul T)
    have hω_dom : ∀ s ∈ Set.Icc 0 T, ∀ z : PeriodicStrip, |ω s z| ≤ G₀ z := fun s hs z ↦ by
      dsimp only [G₀]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · have hG0 : 0 ≤ G z := (abs_nonneg (partialT ω 0 z)).trans (hdom 0 hs z).1
        nlinarith
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ ω r z)
          (fun r : ℝ ↦ partialT ω r z) hs_pos
          (fun r _ ↦ (hasDerivAt_tSlice' hω_cd r z).continuousAt.continuousWithinAt)
          (fun r _ ↦ hasDerivAt_tSlice' hω_cd r z)
        have hdiff : ω s z - ω 0 z = s * partialT ω c z := by
          rw [hslope, sub_zero, mul_div_cancel₀ _ hs_pos.ne']
        have hbd : |ω s z - ω 0 z| ≤ T * G z := by
          rw [hdiff, abs_mul, abs_of_pos hs_pos]
          exact mul_le_mul hs.2 (hdom c ⟨hc.1.le, hc.2.le.trans hs.2⟩ z).1 (abs_nonneg _) hT
        linarith [abs_sub_abs_le_abs_sub (ω s z) (ω 0 z)]
    have hc := continuousOn_toLp_of_dominated (fun s hs ↦ (hmem s hs.1).1) (fun z ↦ by
      rcases z with ⟨θ, y⟩; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      exact (hω_cd.continuous.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (x, y)))).continuousOn)
      hG₀ hω_dom
    exact hc.congr fun s hs ↦ by dsimp only; rw [dite_eq_left hs, hωL2_eq s hs.1]
  have hωx_cont : ContinuousOn (fun s ↦ stripPartialX (ωL2 s)) (Set.Icc 0 T) := by
    have hc := continuousOn_toLp_of_dominated (fun s hs ↦ (hmem s hs.1).2.1)
      (fun z ↦ (continuous_fderiv_time_slice hω_cd (0, (1, 0)) z).continuousOn.congr fun s _ ↦
        partialX_time_eq_fderiv hω_cd s z)
      hG (fun s hs z ↦ (hdom s hs z).2.1)
    exact hc.congr fun s hs ↦ by
      dsimp only; rw [dite_eq_left hs, hωL2_eq s hs.1,
        stripPartialX_toLp ((contDiff_liftTimeStrip_slice' hω_cd s).of_le one_le_two)
          (hmem s hs.1).1 (hmem s hs.1).2.1]
  have hωy_cont : ContinuousOn (fun s ↦ stripPartialY (ωL2 s)) (Set.Icc 0 T) := by
    have hc := continuousOn_toLp_of_dominated (fun s hs ↦ (hmem s hs.1).2.2.1)
      (fun z ↦ (continuous_fderiv_time_slice hω_cd (0, (0, 1)) z).continuousOn.congr fun s _ ↦
        partialY_time_eq_fderiv hω_cd s z)
      hG (fun s hs z ↦ (hdom s hs z).2.2.1)
    exact hc.congr fun s hs ↦ by
      dsimp only; rw [dite_eq_left hs, hωL2_eq s hs.1,
        stripPartialY_toLp ((contDiff_liftTimeStrip_slice' hω_cd s).of_le one_le_two)
          (hmem s hs.1).1 (hmem s hs.1).2.1 (hmem s hs.1).2.2.1]
  have hu_s_cont : ContinuousOn u_sL2 (Set.Icc 0 T) := by
    have hc := continuousOn_toLp_of_dominated (fun s hs ↦ (hmem s hs.1).2.2.2.2.2.2.2.2.2.2.2.2)
      (fun z ↦ ((continuous_fderiv_time_slice hψ_cd (0, (0, 1)) z).neg.continuousOn).congr
        fun s hs ↦ by
          rw [Pi.neg_apply, hu_eq s hs.1 z, perpGrad2D_fst, partialY_time_eq_fderiv hψ_cd s z])
      hG (fun s hs z ↦ (hdom s hs z).2.2.2)
    exact (projZeroL2.continuous.comp_continuousOn hc).congr fun s hs ↦ by
      rw [Function.comp_apply, dite_eq_left hs, hu_sL2_eq s hs.1]
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let l := 𝓝[Set.Icc 0 T] t₀
  have hω_l : Tendsto (fun τ ↦ ‖ωL2 τ - ωL2 t₀‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hω_cont t₀ ht₀)
  have hωx_l : Tendsto (fun τ ↦ ‖stripPartialX (ωL2 τ) - stripPartialX (ωL2 t₀)‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hωx_cont t₀ ht₀)
  have hωy_l : Tendsto (fun τ ↦ ‖stripPartialY (ωL2 τ) - stripPartialY (ωL2 t₀)‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hωy_cont t₀ ht₀)
  have hus_l : Tendsto (fun τ ↦ ‖u_sL2 τ - u_sL2 t₀‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hu_s_cont t₀ ht₀)
  have hb₁ : Tendsto (fun τ ↦ ‖stripPartialX (projNonzeroL2 (ωL2 τ))‖) l
      (𝓝 ‖stripPartialX (ωL2 t₀)‖) := by
    simpa only [stripPartialX_projNonzeroL2] using (hωx_cont t₀ ht₀).norm.tendsto
  have hb₂ : Tendsto (fun τ ↦ ‖stripPartialX (projNonzeroL2 (ωL2 τ - ωL2 t₀))‖) l (𝓝 0) := by
    have heq : (fun τ ↦ ‖stripPartialX (projNonzeroL2 (ωL2 τ - ωL2 t₀))‖) =ᶠ[l]
        fun τ ↦ ‖stripPartialX (ωL2 τ) - stripPartialX (ωL2 t₀)‖ :=
      eventually_nhdsWithin_of_forall fun τ hτ ↦ by
        dsimp only
        rw [stripPartialX_projNonzeroL2,
          stripPartialX_sub (memStripH1x_of_memStripH1 (hω_h1 τ hτ.1))
            (memStripH1x_of_memStripH1 (hω_h1 t₀ ht₀.1))]
    exact hωx_l.congr' heq.symm
  have hgrad_sub : Tendsto (fun τ ↦ stripGradNormSq (ωL2 τ - ωL2 t₀)) l (𝓝 0) := by
    have heq : (fun τ ↦ stripGradNormSq (ωL2 τ - ωL2 t₀)) =ᶠ[l] fun τ ↦
        ‖stripPartialX (ωL2 τ) - stripPartialX (ωL2 t₀)‖ ^ 2 +
          ‖stripPartialY (ωL2 τ) - stripPartialY (ωL2 t₀)‖ ^ 2 :=
      eventually_nhdsWithin_of_forall fun τ hτ ↦ by
        dsimp only
        rw [stripGradNormSq_def,
          stripPartialX_sub (memStripH1x_of_memStripH1 (hω_h1 τ hτ.1))
            (memStripH1x_of_memStripH1 (hω_h1 t₀ ht₀.1)),
          stripPartialY_sub (hω_h1 τ hτ.1) (hω_h1 t₀ ht₀.1)]
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using
      ((hωx_l.pow 2).add (hωy_l.pow 2)).congr' heq.symm
  have hb₃ : Tendsto (fun τ ↦ Real.sqrt (stripGradNormSq (ωL2 τ))) l
      (𝓝 (Real.sqrt (stripGradNormSq (ωL2 t₀)))) := by
    have hgrad : Tendsto (fun τ ↦ stripGradNormSq (ωL2 τ)) l (𝓝 (stripGradNormSq (ωL2 t₀))) := by
      simp_rw [stripGradNormSq_def]
      exact ((hωx_cont t₀ ht₀).norm.tendsto.pow 2).add ((hωy_cont t₀ ht₀).norm.tendsto.pow 2)
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hgrad
  have hb₄ : Tendsto (fun τ ↦ Real.sqrt (stripGradNormSq (ωL2 τ - ωL2 t₀))) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hgrad_sub
  have ha₁ : Tendsto (fun τ ↦ (eLpNorm (u_sL2 τ - u_sL2 t₀) ⊤ volume).toReal) l (𝓝 0) := by
    have hsq : Tendsto (fun τ ↦ (eLpNorm (u_sL2 τ - u_sL2 t₀) ⊤ volume).toReal ^ 2) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using ((hus_l.mul hω_l).const_mul (2 * Real.pi)⁻¹))
        (Eventually.of_forall fun τ ↦ sq_nonneg _) (eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_)
      have hus_sub := eLpNorm_top_sq_le_of_projNonzeroL2_eq_zero
        (show projNonzeroL2 (u_sL2 τ - u_sL2 t₀) = 0 by
          rw [map_sub, (hu_s_prop τ hτ.1).1, (hu_s_prop t₀ ht₀.1).1, sub_self])
        (memStripH1_sub (hu_s_prop τ hτ.1).2.1 (hu_s_prop t₀ ht₀.1).2.1)
      have hdy : ‖stripPartialY (u_sL2 τ - u_sL2 t₀)‖ ≤ ‖ωL2 τ - ωL2 t₀‖ := by
        rw [stripPartialY_sub (hu_s_prop τ hτ.1).2.1 (hu_s_prop t₀ ht₀.1).2.1,
          (hu_s_prop τ hτ.1).2.2, (hu_s_prop t₀ ht₀.1).2.2, neg_sub_neg, ← map_sub]
        exact (norm_projZeroL2_apply_le _).trans_eq (norm_sub_rev _ _)
      rw [mul_assoc] at hus_sub
      exact hus_sub.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdy (norm_nonneg _)) (inv_nonneg.mpr Real.two_pi_pos.le))
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr
      fun τ ↦ Real.sqrt_sq ENNReal.toReal_nonneg
  have ha₃ : Tendsto (fun τ ↦
      (stripPairLinfty (stripVelNonzeroX (ωL2 τ - ωL2 t₀))
        (stripVelNonzeroY (ωL2 τ - ωL2 t₀))).toReal) l (𝓝 0) := by
    have hrpow : Tendsto (fun τ ↦
        biotSavartLinftyConst * ‖projNonzeroL2 (ωL2 τ - ωL2 t₀)‖ ^ ((3 : ℝ) / 4) *
          (stripGradNormSq (ωL2 τ - ωL2 t₀)) ^ ((1 : ℝ) / 8)) l (𝓝 0) := by
      have hnz : Tendsto (fun τ ↦ ‖projNonzeroL2 (ωL2 τ - ωL2 t₀)‖) l (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hω_l
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun τ ↦ by
            exact norm_projNonzeroL2_apply_le _)
      have hc1 : Continuous (fun x : ℝ ↦ x ^ ((3 : ℝ) / 4)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
      have hc2 : Continuous (fun x : ℝ ↦ x ^ ((1 : ℝ) / 8)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
      have h1 := hc1.continuousAt.tendsto.comp hnz
      have h2 := hc2.continuousAt.tendsto.comp hgrad_sub
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0),
        Real.zero_rpow (by norm_num : ((1 : ℝ) / 8) ≠ 0), mul_zero] using
        ((tendsto_const_nhds.mul h1).mul h2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_)
    have hsub_h1 := memStripH1_sub (hω_h1 τ hτ.1) (hω_h1 t₀ ht₀.1)
    have hle := stripPairLinfty_stripVelNonzero_le_of_memStripH1 (memStripH1_projNonzeroL2 hsub_h1)
    have hgsq : stripGradNormSq (projNonzeroL2 (ωL2 τ - ωL2 t₀)) ≤
        stripGradNormSq (ωL2 τ - ωL2 t₀) := by
      rw [stripGradNormSq_def, stripGradNormSq_def, stripPartialX_projNonzeroL2,
        ← projNonzeroL2_stripPartialY hsub_h1]
      exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (norm_projNonzeroL2_apply_le _) 2)
    refine hle.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (stripGradNormSq_nonneg _)
      hgsq (by norm_num))
      (mul_nonneg biotSavartLinftyConst_pos.le (Real.rpow_nonneg (norm_nonneg _) _)))
  have hsum : Tendsto (fun τ ↦
      (eLpNorm (u_sL2 τ - u_sL2 t₀) ⊤ volume).toReal * ‖stripPartialX (projNonzeroL2 (ωL2 τ))‖ +
      (eLpNorm (u_sL2 t₀) ⊤ volume).toReal * ‖stripPartialX (projNonzeroL2 (ωL2 τ - ωL2 t₀))‖ +
      (stripPairLinfty (stripVelNonzeroX (ωL2 τ - ωL2 t₀))
        (stripVelNonzeroY (ωL2 τ - ωL2 t₀))).toReal * Real.sqrt (stripGradNormSq (ωL2 τ)) +
      (stripPairLinfty (stripVelNonzeroX (ωL2 t₀)) (stripVelNonzeroY (ωL2 t₀))).toReal *
        Real.sqrt (stripGradNormSq (ωL2 τ - ωL2 t₀))) l (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      (((ha₁.mul hb₁).add (tendsto_const_nhds.mul hb₂)).add (ha₃.mul hb₃)).add
        (tendsto_const_nhds.mul hb₄)
  have hnorm_tot : Tendsto (fun τ ↦
      ‖stripTotalNonlinearForcing (u_sL2 τ) (ωL2 τ) -
        stripTotalNonlinearForcing (u_sL2 t₀) (ωL2 t₀)‖) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_)
    have hus1 : eLpNorm (u_sL2 τ) ⊤ volume ≠ ⊤ :=
      eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero (hu_s_prop τ hτ.1).1 (hu_s_prop τ hτ.1).2.1
    have hus2 : eLpNorm (u_sL2 t₀) ⊤ volume ≠ ⊤ :=
      eLpNorm_top_ne_top_of_projNonzeroL2_eq_zero (hu_s_prop t₀ ht₀.1).1 (hu_s_prop t₀ ht₀.1).2.1
    exact norm_stripTotalNonlinearForcing_sub_le hus1 hus2 (hω_h1 τ hτ.1) (hω_h1 t₀ ht₀.1)
  exact hnorm_tot

/-- Classical-to-Duhamel bridge for `IsPoiseuillePerturbationSolution` under
`IsPoiseuilleL2Regularity`: the `StripL2` lift $\omega_{L^2}$ equals `duhamelMild` with forcing
`stripTotalNonlinearForcing`. -/
theorem eq_duhamelMild_of_classical (ν : ℝ) (hν : 0 < ν)
    {ω ψ : ℝ → PeriodicStrip → ℝ} {u : ℝ → PeriodicStrip → ℝ × ℝ} {ωL2 u_sL2 : ℝ → StripL2}
    (hsol : IsPoiseuillePerturbationSolution ν ω ψ u)
    (hreg : IsPoiseuilleL2Regularity ω ψ u)
    (hω_ae : ∀ t : ℝ, 0 ≤ t → (ωL2 t : PeriodicStrip → ℝ) =ᵐ[volume] ω t)
    (hu_s_ae : ∀ t : ℝ, 0 ≤ t →
      (u_sL2 t : PeriodicStrip → ℝ) =ᵐ[volume] fun z ↦ (vecProjZero (u t) z).1)
    {t : ℝ} (ht : 0 ≤ t) :
    ωL2 t = duhamelMild ν hν (ωL2 0)
      (fun τ ↦ stripTotalNonlinearForcing (u_sL2 τ) (ωL2 τ)) t := by
  have ⟨hω_cd, hψ_cd, hpde, hlap, hu_eq⟩ := hsol
  have ⟨hmem, hdom_ex⟩ := hreg
  have hωL2_eq : ∀ s : ℝ, (hs : 0 ≤ s) → ωL2 s = (hmem s hs).1.toLp (ω s) := fun s hs ↦
    Lp.ext_iff.mpr ((hω_ae s hs).trans (hmem s hs).1.coeFn_toLp.symm)
  have hu_sL2_eq : ∀ s : ℝ, (hs : 0 ≤ s) →
      u_sL2 s = projZeroL2 ((hmem s hs).2.2.2.2.2.2.2.2.2.2.2.2.toLp (fun z ↦ (u s z).1)) :=
    fun s hs ↦ Lp.ext_iff.mpr ((hu_s_ae s hs).trans
      (coeFn_projZeroL2_toLp (hmem s hs).2.2.2.2.2.2.2.2.2.2.2.2).symm)
  refine eq_duhamelMild_of_mode_hasDerivWithinAt ν hν ?_ ?_ (fun T hT ↦
    continuousOn_totalNonlinearForcing_of_classical hsol hreg hω_ae hu_s_ae hT) ht
  · intro j s hs
    rw [mem_modePoiseuilleDomainSubmodule, memModePoiseuilleDomain_iff, hωL2_eq s hs]
    have hω_s := contDiff_liftTimeStrip_slice' hω_cd s
    have hω1 := hω_s.of_le one_le_two
    have hωy1 := contDiff_liftStrip_partialY (m := 1) hω_s
    have hH1 : MemModeH1 (stripModeCLM j ((hmem s hs).1.toLp (ω s))) :=
      (memStripH1_iff.mp (memStripH1_toLp hω1 (hmem s hs).1 (hmem s hs).2.1 (hmem s hs).2.2.1)).1 j
    have hdy_eq : modeDerivY (stripModeCLM j ((hmem s hs).1.toLp (ω s))) =
        stripModeCLM j ((hmem s hs).2.2.1.toLp (partialY (ω s))) := by
      rw [← stripModeCLM_stripPartialY (memStripH1_toLp hω1 (hmem s hs).1 (hmem s hs).2.1
        (hmem s hs).2.2.1) j, stripPartialY_toLp hω1 (hmem s hs).1 (hmem s hs).2.1
        (hmem s hs).2.2.1]
    have hH2 : MemModeH2 (stripModeCLM j ((hmem s hs).1.toLp (ω s))) :=
      memModeH2_iff_memModeH1_modeDerivY.mpr ⟨hH1, hdy_eq ▸ memModeH1_stripModeCLM_toLp hωy1
        (hmem s hs).2.2.1 (hmem s hs).2.2.2.2.1 j⟩
    exact ⟨hH2, fun _ ↦ (memModeY2_and_modeMulY2_toLp (hmem s hs).1
      (hmem s hs).2.2.2.2.2.2.2.2.2.2.1 j).1⟩
  · intro j s hs
    obtain ⟨G, hG, hdom_s⟩ := hdom_ex (s + 1) (by linarith)
    have hdt_mem := memLp_partialT_of_dominated hω_cd (fun r hr ↦ (hmem r hr).1) hG
      (fun s₁ hs₁ z ↦ (hdom_s s₁ hs₁ z).1) (⟨hs, by linarith⟩ : s ∈ Set.Icc 0 (s + 1))
    have hd_strip := hasDerivWithinAt_toLp_of_dominated hω_cd (fun r hr ↦ (hmem r hr).1)
      hω_ae hs hG (fun s₁ hs₁ z ↦ (hdom_s s₁ hs₁ z).1) hdt_mem
    have hd_mode : HasDerivWithinAt (fun r : ℝ ↦ stripModeCLM j (ωL2 r))
        (stripModeCLM j (hdt_mem.toLp (partialT ω s))) (Set.Ici 0) s :=
      (stripModeCLM j).hasFDerivAt.comp_hasDerivWithinAt s hd_strip
    have hω_s := contDiff_liftTimeStrip_slice' hω_cd s
    have hω1 := hω_s.of_le one_le_two
    have hψ_s := contDiff_liftTimeStrip_slice' hψ_cd s
    have hlap_ω : MemLp (laplacian2D (ω s)) 2 volume := by
      rw [show laplacian2D (ω s) = partialX (partialX (ω s)) + partialY (partialY (ω s)) from
        funext fun z ↦ laplacian2D_def (ω s) z]
      exact (hmem s hs).2.2.2.1.add (hmem s hs).2.2.2.2.1
    have hfae := ae_totalForcing_eq hω1 hψ_s (hlap s hs) (hu_eq s hs) (hmem s hs).1
      (hmem s hs).2.1 (hmem s hs).2.2.1 (hmem s hs).2.2.2.2.2.1 (hmem s hs).2.2.2.2.2.2.1
      (hmem s hs).2.2.2.2.2.2.2.1 (hmem s hs).2.2.2.2.2.2.2.2.1 (hmem s hs).2.2.2.2.2.2.2.2.2.1
      (hmem s hs).2.2.2.2.2.2.2.2.2.2.2.2
    have hrhs_eq : hdt_mem.toLp (partialT ω s) =
        ν • hlap_ω.toLp (laplacian2D (ω s)) -
          (hmem s hs).2.2.2.2.2.2.2.2.2.2.2.1.toLp (fun z ↦ z.2 ^ 2 * partialX (ω s) z) +
          (2 : ℝ) • (hmem s hs).2.2.2.2.2.2.1.toLp (partialX (ψ s)) +
          stripTotalNonlinearForcing (u_sL2 s) (ωL2 s) := by
      rw [hωL2_eq s hs, hu_sL2_eq s hs]
      refine Lp.ext_iff.mpr ?_
      filter_upwards [hdt_mem.coeFn_toLp,
        Lp.coeFn_add (ν • hlap_ω.toLp (laplacian2D (ω s)) -
          (hmem s hs).2.2.2.2.2.2.2.2.2.2.2.1.toLp (fun z ↦ z.2 ^ 2 * partialX (ω s) z) +
          (2 : ℝ) • (hmem s hs).2.2.2.2.2.2.1.toLp (partialX (ψ s)))
          (stripTotalNonlinearForcing
            (projZeroL2 ((hmem s hs).2.2.2.2.2.2.2.2.2.2.2.2.toLp (fun z ↦ (u s z).1)))
            ((hmem s hs).1.toLp (ω s))),
        Lp.coeFn_add (ν • hlap_ω.toLp (laplacian2D (ω s)) -
          (hmem s hs).2.2.2.2.2.2.2.2.2.2.2.1.toLp (fun z ↦ z.2 ^ 2 * partialX (ω s) z))
          ((2 : ℝ) • (hmem s hs).2.2.2.2.2.2.1.toLp (partialX (ψ s))),
        Lp.coeFn_sub (ν • hlap_ω.toLp (laplacian2D (ω s)))
          ((hmem s hs).2.2.2.2.2.2.2.2.2.2.2.1.toLp (fun z ↦ z.2 ^ 2 * partialX (ω s) z)),
        Lp.coeFn_smul ν (hlap_ω.toLp (laplacian2D (ω s))),
        Lp.coeFn_smul (2 : ℝ) ((hmem s hs).2.2.2.2.2.2.1.toLp (partialX (ψ s))),
        hlap_ω.coeFn_toLp,
        (hmem s hs).2.2.2.2.2.2.2.2.2.2.2.1.coeFn_toLp,
        (hmem s hs).2.2.2.2.2.2.1.coeFn_toLp, hfae] with z ht h1 h2 h3 h4 h5 hl hy2 hpx hnl
      rw [ht, h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.sub_apply, h4, Pi.smul_apply, smul_eq_mul,
        h5, Pi.smul_apply, smul_eq_mul, hl, hy2, hpx, hnl]
      linarith [hpde s hs z]
    have hmode_eq : stripModeCLM j (hdt_mem.toLp (partialT ω s)) =
        modePoiseuilleApply ν j (stripModeCLM j (ωL2 s)) +
          stripModeCLM j (stripTotalNonlinearForcing (u_sL2 s) (ωL2 s)) := by
      rw [hrhs_eq, map_add, map_add, map_sub, (stripModeCLM j).map_smul, (stripModeCLM j).map_smul,
        real_smul_modeL2, real_smul_modeL2, hωL2_eq s hs,
        stripModeCLM_toLp_eq_modeLaplacian hω_s (fun _ ↦ rfl) (hmem s hs).1 (hmem s hs).2.1
          (hmem s hs).2.2.1 (hmem s hs).2.2.2.1 (hmem s hs).2.2.2.2.1 hlap_ω j,
        stripModeCLM_toLp_y2_partialX hω1 (hmem s hs).1 (hmem s hs).2.2.2.2.2.2.2.2.2.2.1
          (hmem s hs).2.2.2.2.2.2.2.2.2.2.2.1 j]
      have hdx : stripModeCLM j ((hmem s hs).2.2.2.2.2.2.1.toLp (partialX (ψ s))) =
          modeStreamDx j (stripModeCLM j ((hmem s hs).1.toLp (ω s))) := by
        rw [stripModeCLM_toLp_partialX (hψ_s.of_le one_le_two) (hmem s hs).2.2.2.2.2.1
          (hmem s hs).2.2.2.2.2.2.1 j]
        by_cases hj : j = 0
        · subst hj; simp
        · rw [stripModeCLM_toLp_eq_invModeLaplacian hψ_s (fun z ↦ (hlap s hs z).symm)
            (hmem s hs).2.2.2.2.2.1 (hmem s hs).2.2.2.2.2.2.1 (hmem s hs).2.2.2.2.2.2.2.1
            (hmem s hs).2.2.2.2.2.2.2.2.1 (hmem s hs).2.2.2.2.2.2.2.2.2.1 (hmem s hs).1 hj]; rfl
      rw [hdx, modePoiseuilleApply_def]
      push_cast; rfl
    rwa [hmode_eq] at hd_mode

/-- Classical-to-mild-energy bridge: every `IsPoiseuillePerturbationSolution` satisfying
`IsPoiseuilleL2Regularity` induces an `IsPoiseuilleMildEnergySolution` satisfying
`SatisfiesShearReynoldsEnergy`. -/
theorem isPoiseuilleMildEnergySolution_of_classical (ν : ℝ) (hν : 0 < ν)
    {ω ψ : ℝ → PeriodicStrip → ℝ} {u : ℝ → PeriodicStrip → ℝ × ℝ} {ωL2 u_sL2 : ℝ → StripL2}
    (hsol : IsPoiseuillePerturbationSolution ν ω ψ u)
    (hreg : IsPoiseuilleL2Regularity ω ψ u)
    (hω_ae : ∀ t : ℝ, 0 ≤ t → (ωL2 t : PeriodicStrip → ℝ) =ᵐ[volume] ω t)
    (hu_s_ae : ∀ t : ℝ, 0 ≤ t →
      (u_sL2 t : PeriodicStrip → ℝ) =ᵐ[volume] fun z ↦ (vecProjZero (u t) z).1) :
    IsPoiseuilleMildEnergySolution ν hν ωL2 u_sL2 ∧ SatisfiesShearReynoldsEnergy ν ωL2 u_sL2 := by
  have hω_duhamel : ∀ t : ℝ, 0 ≤ t → ωL2 t = duhamelMild ν hν (ωL2 0)
      (fun τ ↦ stripTotalNonlinearForcing (u_sL2 τ) (ωL2 τ)) t := fun t ht ↦
    eq_duhamelMild_of_classical ν hν hsol hreg hω_ae hu_s_ae ht
  have hf_int : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun τ ↦ stripTotalNonlinearForcing (u_sL2 τ) (ωL2 τ)) (Set.Ioc 0 T) volume :=
    fun T hT ↦ (continuousOn_totalNonlinearForcing_of_classical hsol hreg hω_ae hu_s_ae
      hT).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hu_s_prop : ∀ t : ℝ, 0 ≤ t →
      projNonzeroL2 (u_sL2 t) = 0 ∧ MemStripH1 (u_sL2 t) ∧
        stripPartialY (u_sL2 t) = -projZeroL2 (ωL2 t) := fun t ht ↦ by
    have hωL2_eq : ωL2 t = (hreg.1 t ht).1.toLp (ω t) :=
      Lp.ext_iff.mpr ((hω_ae t ht).trans (hreg.1 t ht).1.coeFn_toLp.symm)
    have hu_sL2_eq : u_sL2 t =
        projZeroL2 ((hreg.1 t ht).2.2.2.2.2.2.2.2.2.2.2.2.toLp (fun z ↦ (u t z).1)) :=
      Lp.ext_iff.mpr ((hu_s_ae t ht).trans
        (coeFn_projZeroL2_toLp (hreg.1 t ht).2.2.2.2.2.2.2.2.2.2.2.2).symm)
    rw [hu_sL2_eq, hωL2_eq]
    exact toLp_shearVorticity_eq_neg_stripPartialY (contDiff_liftTimeStrip_slice' hsol.2.1 t)
      (hsol.2.2.2.1 t ht) (hsol.2.2.2.2 t ht) (hreg.1 t ht).1
      (hreg.1 t ht).2.2.2.2.2.2.2.2.2.2.2.2
  exact isPoiseuilleMildEnergySolution_and_reynolds_of_totalDuhamel ν hν hf_int hω_duhamel
    hu_s_prop

/-- Classical Theorem 4.1 (initial-data-only velocity-plus-vorticity sharp repair): for every
classical `IsPoiseuillePerturbationSolution` satisfying `IsPoiseuilleL2Regularity` whose
initial data satisfy $\|u_s(0)\|_{L^2} + \|\omega(0)\|_{L^2} \le \varepsilon_0
(1 + |\log \nu|^{1/2})^{-1} \nu^{2/3}$, the non-shear vorticity decays at the enhanced rate
$C_1 \exp(-c_1 \sqrt{\nu}\, t) \|\mathbb{P}_{\neq} \omega(0)\|_{L^2}$. -/
theorem theorem_4_1_classical :
    ∃ ε₀ C₁ c₁ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < C₁ ∧ 0 < c₁ ∧
      ∀ (ν : ℝ) (_hν0 : 0 < ν), ν < 1 →
        ∀ (ω ψ : ℝ → PeriodicStrip → ℝ) (u : ℝ → PeriodicStrip → ℝ × ℝ)
          (ωL2 u_sL2 : ℝ → StripL2),
          IsPoiseuillePerturbationSolution ν ω ψ u →
          IsPoiseuilleL2Regularity ω ψ u →
          (∀ t : ℝ, 0 ≤ t → (ωL2 t : PeriodicStrip → ℝ) =ᵐ[volume] ω t) →
          (∀ t : ℝ, 0 ≤ t →
            (u_sL2 t : PeriodicStrip → ℝ) =ᵐ[volume] fun z ↦ (vecProjZero (u t) z).1) →
          ‖u_sL2 0‖ + ‖ωL2 0‖ ≤ ε₀ * (1 + Real.sqrt |Real.log ν|)⁻¹ * ν ^ ((2 : ℝ) / 3) →
          ∀ t : ℝ, 0 ≤ t →
            ‖projNonzeroL2 (ωL2 t)‖ ≤ C₁ * Real.exp (-c₁ * Real.sqrt ν * t) *
              ‖projNonzeroL2 (ωL2 0)‖ := by
  obtain ⟨ε₀, C₁, c₁, hε, hε1, hC₁, hc₁, hmain⟩ := apriori_enhancedDissipation_of_reynolds_stress
  refine ⟨ε₀, C₁, c₁, hε, hε1, hC₁, hc₁,
    fun ν hν0 _hν1 ω ψ u ωL2 u_sL2 hsol hreg hω_ae hu_s_ae hinit t ht ↦ ?_⟩
  obtain ⟨hmild, hrey⟩ :=
    isPoiseuilleMildEnergySolution_of_classical ν hν0 hsol hreg hω_ae hu_s_ae
  exact hmain ν hν0 ωL2 u_sL2 hmild hrey hinit t ht

/-- Classical Theorem 1.2 (initial-data-only velocity-plus-vorticity sharp repair). -/
theorem theorem_1_2_classical :
    ∃ ε₀ C₁ c₁ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < C₁ ∧ 0 < c₁ ∧
      ∀ (ν : ℝ) (_hν0 : 0 < ν), ν < 1 →
        ∀ (ω ψ : ℝ → PeriodicStrip → ℝ) (u : ℝ → PeriodicStrip → ℝ × ℝ)
          (ωL2 u_sL2 : ℝ → StripL2),
          IsPoiseuillePerturbationSolution ν ω ψ u →
          IsPoiseuilleL2Regularity ω ψ u →
          (∀ t : ℝ, 0 ≤ t → (ωL2 t : PeriodicStrip → ℝ) =ᵐ[volume] ω t) →
          (∀ t : ℝ, 0 ≤ t →
            (u_sL2 t : PeriodicStrip → ℝ) =ᵐ[volume] fun z ↦ (vecProjZero (u t) z).1) →
          ‖u_sL2 0‖ + ‖ωL2 0‖ ≤ ε₀ * (1 + Real.sqrt |Real.log ν|)⁻¹ * ν ^ ((2 : ℝ) / 3) →
          ∀ t : ℝ, 0 ≤ t →
            ‖projNonzeroL2 (ωL2 t)‖ ≤ C₁ * Real.exp (-c₁ * Real.sqrt ν * t) *
              ‖projNonzeroL2 (ωL2 0)‖ :=
  theorem_4_1_classical

end Papers.arxiv_2108_11602
