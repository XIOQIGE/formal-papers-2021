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

public import Papers.arxiv_2105_07478.LinearizedInvertibility
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Hopf Bifurcation in Gurtin-MacCamy's Population Dynamics Model (Theorem 4.1)

Characteristic renewal reduction `(1.1) → (4.1)`, converse classical PDE `(1.1)` and global `C¹`
abstract Cauchy `(2.1)` reconstructions, normalized (`ω₀ = 1`) Crandall-Rabinowitz Hopf branch
with `C¹`-in-time bootstrap, frequency rescaling `ω₀ > 0 → 1`, and Theorem 4.1 of
`arXiv:2105.07478` (`main.tex:529-578, 937-948`, under standard Lean axioms).

## Main declarations

- `Papers.«arxiv-2105.07478».classicalPeriodicSolution_characteristic_eq`,
  `classicalBirthPeriodic`, `periodicNonlinearMap_eq_zero_of_classicalPeriodicSolution`:
  characteristic reduction `(1.1) → (4.1)`.
- `Papers.«arxiv-2105.07478».renewalDensity`, `renewalStateCurve`,
  `isClassicalPeriodicSolution_renewalDensity`, `isAbstractCauchySolution_renewalStateCurve`:
  converse reconstruction of `(1.1)` and `(2.1)`.
- `Papers.«arxiv-2105.07478».hopf_bifurcation_normalized`: `ω₀ = 1` bifurcation branch with `C¹`
  bootstrap on `X₂`.
- `Papers.«arxiv-2105.07478».memLp_rescaledFertility`, `isFertilityRegular_rescaled`,
  `charFun_rescaled`, `isHopfBifurcationPoint_rescaled`: time rescaling `ω₀ > 0 → 1`.
- `Papers.«arxiv-2105.07478».hopf_bifurcation_gurtin_maccamy`,
  `hopf_bifurcation_gurtin_maccamy_pos`: Theorem 4.1 and strict positivity.

## Source correspondence

- Characteristic reduction `(1.1) → (4.1)` (`main.tex:540-564`):
  `classicalPeriodicSolution_characteristic_eq`,
  `periodicNonlinearMap_eq_zero_of_classicalPeriodicSolution`,
  `isClassicalPeriodicSolution_renewalDensity`.
- Time rescaling `ω₀ > 0 → 1` (`main.tex:538`): `memLp_rescaledFertility`,
  `isFertilityRegular_rescaled`, `charFun_rescaled`, `isHopfBifurcationPoint_rescaled`.
- Implicit function theorem and Theorem 4.1 (`main.tex:533-535, 937-948`):
  `hopf_bifurcation_normalized`, `hopf_bifurcation_gurtin_maccamy`,
  `hopf_bifurcation_gurtin_maccamy_pos`.

## Formalization notes

- Reconstructing a classical `C¹` PDE solution `u(t, a) = w(ω(s)(t - a)) e^{-m a}` of `(1.1)`
  from a root `(ω(s), ν(s), z(s))` of `h = 0` in `ℝ × ℝ × X₂ ⊂ ℝ × ℝ × C_{2π}(ℝ)`
  (`main.tex:561-564, 937-946`) requires `t ↦ z(s)(t)` to be `C¹`, whereas `h` acts only on
  `C_{2π}(ℝ)`. We prove this directly in `hopf_bifurcation_normalized` via a difference-quotient
  `C¹` bootstrap on `X₂`.
-/

public section

namespace Papers.arxiv_2105_07478

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real

local instance instFactTwoPiPosHB : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private abbrev Circ := AddCircle (2 * Real.pi)
private noncomputable abbrev HC := harmonicComplement
private abbrev PC := PeriodicCont
private noncomputable abbrev SubDom := (ℝ × ℝ) × HC
private abbrev Ioi0 : Set ℝ := Ioi (0 : ℝ)

/-! ### 1. Characteristic Renewal Reduction (`(1.1) → (4.1)`) -/

/-- Characteristic representation along `t - a = const` for any classical periodic solution of
`(1.1)`: `u(t, a) = u(t - a, 0) e^{-m a}` for all `t ∈ ℝ` and `a ≥ 0`. -/
theorem classicalPeriodicSolution_characteristic_eq {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {ν P : ℝ} {u : ℝ → ℝ → ℝ} (hu : IsClassicalPeriodicSolution m b f ν P u) (t : ℝ)
    {a : ℝ} (ha : 0 ≤ a) : u t a = u (t - a) 0 * Real.exp (-m * a) := by
  rcases ha.eq_or_lt with rfl | ha_pos; · simp
  let U : ℝ × ℝ → ℝ := Function.uncurry u
  have hU_diff : Differentiable ℝ U := hu.contDiff.differentiable one_ne_zero
  let φ : ℝ → ℝ := fun s ↦ U (t - a + s, s) * Real.exp (m * s)
  have hφ_cont : Continuous φ :=
    (hu.contDiff.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hφ_deriv : ∀ s ∈ Ioo (0 : ℝ) a, HasDerivAt φ 0 s := fun s hs ↦ by
    let p : ℝ × ℝ := (t - a + s, s)
    have hp_fd : HasFDerivAt U (fderiv ℝ U p) p := (hU_diff p).hasFDerivAt
    have hd_t : deriv (fun r ↦ u r s) (t - a + s) = fderiv ℝ U p (1, 0) := by
      have hin : HasDerivAt (fun r : ℝ ↦ (r, s)) (1, 0) (t - a + s) := by
        simpa using ((hasDerivAt_id' (t - a + s)).hasFDerivAt.prodMk
          (hasFDerivAt_const s (t - a + s))).hasDerivAt
      exact (hp_fd.comp_hasDerivAt (t - a + s) hin).deriv
    have hd_a : deriv (u (t - a + s)) s = fderiv ℝ U p (0, 1) := by
      have hin : HasDerivAt (fun r ↦ (t - a + s, r)) (0, 1) s := by
        simpa using ((hasFDerivAt_const (t - a + s) s).prodMk
          (hasDerivAt_id' s).hasFDerivAt).hasDerivAt
      exact (hp_fd.comp_hasDerivAt s hin).deriv
    have hd_diag : HasDerivAt (fun r ↦ U (t - a + r, r)) (-m * u (t - a + s) s) s := by
      have hin : HasDerivAt (fun r ↦ (t - a + r, r)) (1, 1) s := by
        simpa using (((hasDerivAt_id' s).const_add (t - a)).hasFDerivAt.prodMk
          (hasDerivAt_id' s).hasFDerivAt).hasDerivAt
      refine (hp_fd.comp_hasDerivAt_of_eq s hin rfl).congr_deriv ?_
      rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp,
        map_add, ← hd_t, ← hd_a, hu.transport_eq (t - a + s) s hs.1]
    have hexp : HasDerivAt (fun r ↦ Real.exp (m * r)) (Real.exp (m * s) * m) s :=
      (((hasDerivAt_id' s).const_mul m).exp).congr_deriv (by ring)
    refine (hd_diag.fun_mul hexp).congr_deriv ?_
    change (-m * u (t - a + s) s) * Real.exp (m * s) +
      u (t - a + s) s * (Real.exp (m * s) * m) = 0
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha_pos hφ_deriv
    intervalIntegrable_const hφ_cont.continuousAt.continuousWithinAt
    hφ_cont.continuousAt.continuousWithinAt
  simp only [intervalIntegral.integral_zero] at hint
  have hval : u t a * Real.exp (m * a) = u (t - a) 0 := by
    simpa [φ, U, sub_add_cancel] using sub_eq_zero.mp hint.symm
  calc u t a = (u t a * Real.exp (m * a)) * Real.exp (-m * a) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ = u (t - a) 0 * Real.exp (-m * a) := by rw [hval]

/-- Rescaled `2π`-periodic birth trace `t ↦ u(t / ω, 0)` lifted to `PeriodicCont`. -/
noncomputable def classicalBirthPeriodic {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {ν ω : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalPeriodicSolution m b f ν (2 * Real.pi / ω) u) : PeriodicCont :=
  ofPeriodicFun (fun t ↦ u (t / ω) 0)
    (hu.contDiff.continuous.comp ((continuous_id.div_const ω).prodMk continuous_const))
    (fun t ↦ by dsimp only; rw [add_div, hu.periodic (t / ω) 0])

theorem classicalBirthPeriodic_def {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {ν ω : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalPeriodicSolution m b f ν (2 * Real.pi / ω) u) :
    classicalBirthPeriodic hu =
      ofPeriodicFun (fun t ↦ u (t / ω) 0)
        (hu.contDiff.continuous.comp ((continuous_id.div_const ω).prodMk continuous_const))
        (fun t ↦ by dsimp only; rw [add_div, hu.periodic (t / ω) 0]) := by rfl

@[simp]
theorem classicalBirthPeriodic_coe {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {ν ω : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalPeriodicSolution m b f ν (2 * Real.pi / ω) u) (t : ℝ) :
    classicalBirthPeriodic hu (t : AddCircle (2 * Real.pi)) = u (t / ω) 0 :=
  ofPeriodicFun_coe _ _ _ t

/-- Reduction of a classical `(2π / ω)`-periodic PDE solution `u` to a zero of
`periodicNonlinearMap`. -/
theorem periodicNonlinearMap_eq_zero_of_classicalPeriodicSolution {m : ℝ} {b : ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} {ν ω : ℝ} {u : ℝ → ℝ → ℝ}
    (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f) (hω : 0 < ω)
    (hu : IsClassicalPeriodicSolution m b f ν (2 * Real.pi / ω) u) :
    periodicNonlinearMap m b hreg.integrable_kernel f hf
      (ω, ν, classicalBirthPeriodic hu) = 0 := by
  ext θ; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [periodicNonlinearMap_apply, ContinuousMap.zero_apply, delayAvgCLM_coe,
    classicalBirthPeriodic_coe, sub_eq_zero]
  have hcongr : EqOn
      (fun l ↦ fertilityKernel m b l * classicalBirthPeriodic hu ((t - ω * l : ℝ) : Circ))
      (fun l ↦ b l * u (t / ω) l) Ioi0 := fun l hl ↦ by
    dsimp only
    rw [classicalBirthPeriodic_coe, show (t - ω * l) / ω = t / ω - l by field_simp [hω.ne'],
      fertilityKernel_apply, classicalPeriodicSolution_characteristic_eq hu (t / ω) hl.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]; exact hu.boundary_eq (t / ω)

/-! ### 2. Converse Renewal Reconstruction (`(4.1) → (1.1)` and `(2.1)`) -/

/-- Age-structured population density `u(t, a) = w(ω (t - a)) e^{-m a}` reconstructed from a
`2π`-periodic rescaled birth trace `w ∈ C_{2π}(ℝ)` and frequency `ω`. -/
noncomputable def renewalDensity (m ω : ℝ) (w : PeriodicCont) (t a : ℝ) : ℝ :=
  w ((ω * (t - a) : ℝ) : AddCircle (2 * Real.pi)) * Real.exp (-m * a)

theorem renewalDensity_def (m ω : ℝ) (w : PeriodicCont) :
    renewalDensity m ω w =
      fun t a ↦ w ((ω * (t - a) : ℝ) : AddCircle (2 * Real.pi)) * Real.exp (-m * a) := by rfl

@[simp]
theorem renewalDensity_apply (m ω : ℝ) (w : PeriodicCont) (t a : ℝ) :
    renewalDensity m ω w t a =
      w ((ω * (t - a) : ℝ) : AddCircle (2 * Real.pi)) * Real.exp (-m * a) := by rfl

private theorem integrableOn_exp_neg_mortality {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun a : ℝ ↦ Real.exp (-m * a)) Ioi0 volume := by
  rw [show (fun a : ℝ ↦ Real.exp (-m * a)) = fun a ↦ Real.exp (-(m * a)) from
    funext fun a ↦ by ring_nf]
  exact (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x)) 0 hm).mpr
    (by simpa using integrableOn_exp_neg_Ioi 0)

private theorem coe_add_two_pi (r : ℝ) : ((r + 2 * Real.pi : ℝ) : Circ) = (r : Circ) := by
  rw [QuotientAddGroup.eq]; exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by simp⟩

private theorem periodic_deriv_of_two_pi {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_per : Function.Periodic g (2 * Real.pi)) : Function.Periodic (deriv g) (2 * Real.pi) :=
  fun r ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ g (s + 2 * Real.pi)) (deriv g (r + 2 * Real.pi)) r :=
      (((hg_diff _).hasDerivAt.comp r ((hasDerivAt_id' r).add_const _)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
    rw [← hd.deriv, show (fun s : ℝ ↦ g (s + 2 * Real.pi)) = g from funext hg_per]

private theorem memLp_exp_bound {m : ℝ} (hm : 0 < m) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {C : ℝ} (hC : ∀ a, |φ a| ≤ C * Real.exp (-m * a)) : MemLp φ 1 halfLineMeasure :=
  memLp_one_iff_integrable.mpr (((integrableOn_exp_neg_mortality hm).const_mul C).mono'
    hφ.aestronglyMeasurable (Eventually.of_forall fun a ↦ by
      simpa only [Real.norm_eq_abs] using hC a))

private theorem renewalDensity_cont_age (m ω : ℝ) (w : PeriodicCont) (t : ℝ) :
    Continuous (renewalDensity m ω w t) :=
  (w.continuous.comp (continuous_quotient_mk'.comp
    (continuous_const.mul (continuous_const.sub continuous_id)))).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private theorem memLp_renewalDensity_age {m : ℝ} (ω : ℝ) (w : PeriodicCont) (hm : 0 < m)
    (t : ℝ) : MemLp (renewalDensity m ω w t) 1 halfLineMeasure :=
  memLp_exp_bound hm (renewalDensity_cont_age m ω w t) fun a ↦ by
    rw [renewalDensity_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm w _) (Real.exp_pos _).le

/-- Every `C¹` root `w` of `periodicNonlinearMap` with `ω > 0` and `m > 0` reconstructs a classical
`(2π / ω)`-periodic solution `renewalDensity m ω w` of the Gurtin-MacCamy PDE `(1.1)`. -/
theorem isClassicalPeriodicSolution_renewalDensity {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {ω ν : ℝ} {w : PeriodicCont}
    (hm : 0 < m) (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f) (hω : 0 < ω)
    (hroot : periodicNonlinearMap m b hreg.integrable_kernel f hf (ω, ν, w) = 0)
    (hw_c1 : ContDiff ℝ 1 (fun r : ℝ ↦ w (r : AddCircle (2 * Real.pi)))) :
    IsClassicalPeriodicSolution m b f ν (2 * Real.pi / ω) (renewalDensity m ω w) := by
  let g : ℝ → ℝ := fun r ↦ w (r : Circ)
  have hg_diff : Differentiable ℝ g := hw_c1.differentiable one_ne_zero
  refine
    { period_pos := div_pos (by positivity) hω
      contDiff := by
        have hfun : Function.uncurry (renewalDensity m ω w) =
            fun p : ℝ × ℝ ↦ g (ω * (p.1 - p.2)) * Real.exp (-m * p.2) := rfl
        rw [hfun]
        exact (hw_c1.comp (contDiff_const.mul (contDiff_fst.sub contDiff_snd))).mul
          (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))
      periodic := fun t a ↦ by
        simp only [renewalDensity_apply]
        rw [show ω * (t + 2 * Real.pi / ω - a) = ω * (t - a) + 2 * Real.pi by
          field_simp [hω.ne']; ring, coe_add_two_pi]
      integrable_age := fun t ↦ memLp_one_iff_integrable.mp (memLp_renewalDensity_age ω w hm t)
      transport_eq := fun t a _ ↦ ?_
      boundary_eq := fun t ↦ ?_ }
  · have hd_t : HasDerivAt (fun s ↦ renewalDensity m ω w s a)
        ((deriv g (ω * (t - a)) * ω) * Real.exp (-m * a)) t := by
      have hin : HasDerivAt (fun s ↦ ω * (s - a)) ω t := by
        simpa using ((hasDerivAt_id' t).sub_const a).const_mul ω
      exact (((hg_diff _).hasDerivAt.comp t hin).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).mul_const _
    have hd_a : HasDerivAt (renewalDensity m ω w t)
        ((deriv g (ω * (t - a)) * (-ω)) * Real.exp (-m * a) +
          g (ω * (t - a)) * (Real.exp (-m * a) * (-m))) a := by
      have hin : HasDerivAt (fun r ↦ ω * (t - r)) (-ω) a := by
        simpa using ((hasDerivAt_const a t).sub (hasDerivAt_id' a)).const_mul ω
      have hexp : HasDerivAt (fun r ↦ Real.exp (-m * r)) (Real.exp (-m * a) * (-m)) a :=
        (((hasDerivAt_id' a).const_mul (-m)).exp).congr_deriv (by ring)
      exact (((hg_diff _).hasDerivAt.comp a hin).fun_mul hexp).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hd_t.deriv, hd_a.deriv, renewalDensity_apply]; ring
  · have hpt := DFunLike.congr_fun hroot ((ω * t : ℝ) : Circ)
    rw [periodicNonlinearMap_apply, ContinuousMap.zero_apply, delayAvgCLM_coe, sub_eq_zero] at hpt
    simp only [renewalDensity_apply, sub_zero, mul_zero, Real.exp_zero, mul_one]
    rw [hpt]; congr 2
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
    rw [fertilityKernel_apply, show ω * t - ω * a = ω * (t - a) by ring]; ring

private theorem norm_toLp_one_halfLine_eq {g : ℝ → ℝ} (hg : MemLp g 1 halfLineMeasure) :
    ‖hg.toLp g‖ = ∫ a, |g a| ∂halfLineMeasure := by
  have hg_int := memLp_one_iff_integrable.mp hg
  rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hg_int.aestronglyMeasurable]
  simpa only [Real.norm_eq_abs] using
    (integral_norm_eq_lintegral_eNorm hg_int.aestronglyMeasurable).symm

private noncomputable def renewalAgeSobolev {m : ℝ} (ω : ℝ) {w : PeriodicCont} (hm : 0 < m)
    (hw_c1 : ContDiff ℝ 1 (fun r : ℝ ↦ w (r : AddCircle (2 * Real.pi)))) (t : ℝ) : AgeSobolev :=
  let g : ℝ → ℝ := fun r ↦ w (r : Circ)
  have hg_diff : Differentiable ℝ g := hw_c1.differentiable one_ne_zero
  have hg'_cont : Continuous (deriv g) := hw_c1.continuous_deriv le_rfl
  have hg'_per : Function.Periodic (deriv g) (2 * Real.pi) :=
    periodic_deriv_of_two_pi hg_diff fun s ↦ by dsimp only [g]; rw [coe_add_two_pi]
  let g'Per : PC := ofPeriodicFun (deriv g) hg'_cont hg'_per
  let df_t : ℝ → ℝ := fun a ↦
    (deriv g (ω * (t - a)) * (-ω) - m * g (ω * (t - a))) * Real.exp (-m * a)
  have hdf_cont : Continuous df_t :=
    ((hg'_cont.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_const |>.sub (continuous_const.mul
        (hw_c1.continuous.comp (continuous_const.mul (continuous_const.sub continuous_id)))))
      |>.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hdf_lp : MemLp df_t 1 halfLineMeasure :=
    memLp_exp_bound hm hdf_cont fun a ↦ by
      change |df_t a| ≤ (‖g'Per‖ * |ω| + |m| * ‖w‖) * Real.exp (-m * a)
      dsimp only [df_t]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h1 : |deriv g (ω * (t - a)) * (-ω)| ≤ ‖g'Per‖ * |ω| := by
        rw [abs_mul, abs_neg, ← ofPeriodicFun_coe (deriv g) hg'_cont hg'_per]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g'Per _) (abs_nonneg _)
      have h2 : |m * g (ω * (t - a))| ≤ |m| * ‖w‖ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm w _) (abs_nonneg _)
      linarith [abs_sub (deriv g (ω * (t - a)) * (-ω)) (m * g (ω * (t - a)))]
  have hderiv : ∀ a : ℝ, HasDerivAt (renewalDensity m ω w t) (df_t a) a := fun a ↦ by
    have hin : HasDerivAt (fun r ↦ ω * (t - r)) (-ω) a := by
      simpa using ((hasDerivAt_const a t).sub (hasDerivAt_id' a)).const_mul ω
    have hexp : HasDerivAt (fun r ↦ Real.exp (-m * r)) (Real.exp (-m * a) * (-m)) a :=
      (((hasDerivAt_id' a).const_mul (-m)).exp).congr_deriv (by ring)
    refine ((((hg_diff _).hasDerivAt.comp a hin).fun_mul hexp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [df_t, Function.comp_apply]; ring
  ageSobolevOfFTC (renewalDensity_cont_age m ω w t).continuousOn
    (memLp_renewalDensity_age ω w hm t) hdf_lp fun a b _ _ ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (hdf_cont.intervalIntegrable a b)).symm

/-- State-space trajectory `t ↦ v(t) ∈ X₀` associated to a `C¹` periodic renewal root `w`. -/
noncomputable def renewalStateCurve {m : ℝ} (ω : ℝ) {w : PeriodicCont} (hm : 0 < m)
    (hw_c1 : ContDiff ℝ 1 (fun r : ℝ ↦ w (r : AddCircle (2 * Real.pi)))) (t : ℝ) :
    StateSpaceZero :=
  stateSpaceZeroEquivLp.symm (TauCeti.W1p.value (renewalAgeSobolev ω hm hw_c1 t))

theorem renewalStateCurve_mem_domain {m : ℝ} (ω : ℝ) {w : PeriodicCont} (hm : 0 < m)
    (hw_c1 : ContDiff ℝ 1 (fun r : ℝ ↦ w (r : AddCircle (2 * Real.pi)))) (t : ℝ) :
    (renewalStateCurve ω hm hw_c1 t : StateSpace) ∈ (ageOperator m).domain := by
  rw [ageOperator_domain, mem_ageOperatorDomain_iff]
  exact ⟨renewalAgeSobolev ω hm hw_c1 t,
    (coe_stateSpaceZeroEquivLp_symm (TauCeti.W1p.value (renewalAgeSobolev ω hm hw_c1 t))).symm⟩

theorem value_renewalStateCurve_ae {m : ℝ} (ω : ℝ) {w : PeriodicCont} (hm : 0 < m)
    (hw_c1 : ContDiff ℝ 1 (fun r : ℝ ↦ w (r : AddCircle (2 * Real.pi)))) (t : ℝ) :
    (TauCeti.W1p.value (ageSobolevEquivDomain.symm ⟨(renewalStateCurve ω hm hw_c1 t : StateSpace),
      renewalStateCurve_mem_domain ω hm hw_c1 t⟩) : ℝ → ℝ) =ᵐ[halfLineMeasure]
      renewalDensity m ω w t := by
  have hsymm : ageSobolevEquivDomain.symm ⟨(renewalStateCurve ω hm hw_c1 t : StateSpace),
      renewalStateCurve_mem_domain ω hm hw_c1 t⟩ = renewalAgeSobolev ω hm hw_c1 t := by
    apply ageSobolevEquivDomain.injective; apply Subtype.ext
    rw [ageSobolevEquivDomain.apply_symm_apply, coe_ageSobolevEquivDomain]
    exact coe_stateSpaceZeroEquivLp_symm _
  rw [hsymm]; exact value_ageSobolevOfFTC_ae _ _ _ _

/-- Every `C¹` root `w` of `periodicNonlinearMap` with `ω > 0` and `m > 0` yields a global `C¹`
solution `renewalStateCurve ω hm hw_c1` of the abstract Cauchy problem `(2.1)` in `X₀`. -/
theorem isAbstractCauchySolution_renewalStateCurve {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {ω ν : ℝ} {w : PeriodicCont}
    (hm : 0 < m) (hreg : IsFertilityRegular m b)
    (hf : ContDiff ℝ 2 f) (hω : 0 < ω)
    (hroot : periodicNonlinearMap m b hreg.integrable_kernel f hf (ω, ν, w) = 0)
    (hw_c1 : ContDiff ℝ 1 (fun r : ℝ ↦ w (r : AddCircle (2 * Real.pi)))) :
    IsAbstractCauchySolution m b f ν (renewalStateCurve ω hm hw_c1) := by
  let g : ℝ → ℝ := fun r ↦ w (r : Circ)
  have hg_diff : Differentiable ℝ g := hw_c1.differentiable one_ne_zero
  have hg'_cont : Continuous (deriv g) := hw_c1.continuous_deriv le_rfl
  have hg'_per : Function.Periodic (deriv g) (2 * Real.pi) :=
    periodic_deriv_of_two_pi hg_diff fun s ↦ by dsimp only [g]; rw [coe_add_two_pi]
  let g'Per : PC := ofPeriodicFun (deriv g) hg'_cont hg'_per
  have hg'_le : ∀ r : ℝ, |deriv g r| ≤ ‖g'Per‖ := fun r ↦ by
    rw [← ofPeriodicFun_coe (deriv g) hg'_cont hg'_per]
    exact ContinuousMap.norm_coe_le_norm g'Per _
  let ut_lp : ℝ → Lp ℝ 1 halfLineMeasure :=
    fun t ↦ TauCeti.W1p.value (renewalAgeSobolev ω hm hw_c1 t)
  have hut_ae : ∀ t : ℝ, (ut_lp t : ℝ → ℝ) =ᵐ[halfLineMeasure] renewalDensity m ω w t :=
    fun t ↦ value_ageSobolevOfFTC_ae _ _ _ _
  let dut_fun : ℝ → ℝ → ℝ :=
    fun t a ↦ (deriv g (ω * (t - a)) * ω) * Real.exp (-m * a)
  have hdut_cont : ∀ t : ℝ, Continuous (dut_fun t) := fun t ↦
    ((hg'_cont.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_const).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hdut_mem : ∀ t : ℝ, MemLp (dut_fun t) 1 halfLineMeasure := fun t ↦
    memLp_exp_bound hm (hdut_cont t) fun a ↦ by
      dsimp only [dut_fun]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg'_le _) (abs_nonneg _))
        (Real.exp_pos _).le
  let dut_lp : ℝ → Lp ℝ 1 halfLineMeasure := fun t ↦ (hdut_mem t).toLp (dut_fun t)
  have hut_deriv : ∀ t : ℝ, HasDerivAt ut_lp (dut_lp t) t := fun t ↦ by
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
    let F_dq : ℝ → ℝ → ℝ := fun h a ↦
      |h⁻¹ * (renewalDensity m ω w (t + h) a - renewalDensity m ω w t a) - dut_fun t a|
    have hnorm_eq : ∀ᶠ h : ℝ in 𝓝[≠] 0,
        ‖h⁻¹ • (ut_lp (t + h) - ut_lp t) - dut_lp t‖ = ∫ a, F_dq h a ∂halfLineMeasure := by
      filter_upwards [self_mem_nhdsWithin] with h _
      have hfn_lp : MemLp (fun a ↦ h⁻¹ * (renewalDensity m ω w (t + h) a -
          renewalDensity m ω w t a) - dut_fun t a) 1 halfLineMeasure :=
        ((((memLp_renewalDensity_age ω w hm (t + h)).sub
          (memLp_renewalDensity_age ω w hm t)).const_mul h⁻¹).sub (hdut_mem t))
      have htoLp : h⁻¹ • (ut_lp (t + h) - ut_lp t) - dut_lp t = hfn_lp.toLp _ := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (h⁻¹ • (ut_lp (t + h) - ut_lp t)) (dut_lp t),
          Lp.coeFn_smul h⁻¹ (ut_lp (t + h) - ut_lp t),
          Lp.coeFn_sub (ut_lp (t + h)) (ut_lp t), hut_ae (t + h), hut_ae t,
          (hdut_mem t).coeFn_toLp, hfn_lp.coeFn_toLp] with a h1 h2 h3 h4 h5 h6 h7
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
        rw [h1, h2, h3, h4, h5, h6, h7]
      rw [htoLp, norm_toLp_one_halfLine_eq]
    have hlim : Tendsto (fun h ↦ ∫ a, F_dq h a ∂halfLineMeasure) (𝓝[≠] 0)
        (𝓝 (∫ a : ℝ, (0 : ℝ) ∂halfLineMeasure)) := by
      refine tendsto_integral_filter_of_dominated_convergence (F := F_dq)
        (fun a ↦ (2 * ‖g'Per‖ * |ω|) * Real.exp (-m * a))
        (Eventually.of_forall fun h ↦
          ((((renewalDensity_cont_age m ω w (t + h)).sub
            (renewalDensity_cont_age m ω w t)).const_mul h⁻¹).sub
            (hdut_cont t)).abs.aestronglyMeasurable)
        ?_ ((integrableOn_exp_neg_mortality hm).const_mul _) ?_
      · filter_upwards [self_mem_nhdsWithin] with h hh
        refine Eventually.of_forall fun a ↦ ?_
        have hh0 : h ≠ 0 := hh
        dsimp only [F_dq, dut_fun]; simp only [Real.norm_eq_abs, abs_abs, renewalDensity_apply]
        rw [show h⁻¹ * (w ((ω * (t + h - a) : ℝ) : Circ) * Real.exp (-m * a) -
              w ((ω * (t - a) : ℝ) : Circ) * Real.exp (-m * a)) -
              deriv g (ω * (t - a)) * ω * Real.exp (-m * a) =
            (h⁻¹ * (g (ω * (t + h - a)) - g (ω * (t - a))) - deriv g (ω * (t - a)) * ω) *
              Real.exp (-m * a) by dsimp only [g]; ring,
          abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hftc : g (ω * (t + h - a)) - g (ω * (t - a)) =
            h * ∫ r in (0 : ℝ)..1, deriv g (ω * (t - a) + r * (ω * h)) * ω := by
          have hd : ∀ r ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun s ↦ g (ω * (t - a) + s * (ω * h)))
                (deriv g (ω * (t - a) + r * (ω * h)) * (ω * h)) r := fun r _ ↦
            (((hg_diff _).hasDerivAt.comp r
              (by simpa using ((hasDerivAt_id' r).mul_const (ω * h)).const_add (ω * (t - a))))
              |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
          have hc : Continuous (fun r : ℝ ↦ deriv g (ω * (t - a) + r * (ω * h)) * (ω * h)) :=
            (hg'_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
              continuous_const
          have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
          simp only [zero_mul, add_zero, one_mul] at hi
          rw [show ω * (t + h - a) = ω * (t - a) + ω * h by ring, ← hi,
            ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [hftc, inv_mul_cancel_left₀ hh0]
        have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun r ↦ deriv g (ω * (t - a) + r * (ω * h)) * ω)
          (a := (0 : ℝ)) (b := 1) (C := ‖g'Per‖ * |ω|) fun r _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hg'_le _) (abs_nonneg _)
        rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hint_norm
        have hd_le : |deriv g (ω * (t - a)) * ω| ≤ ‖g'Per‖ * |ω| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg'_le _) (abs_nonneg _)
        linarith [abs_sub (∫ r in (0 : ℝ)..1, deriv g (ω * (t - a) + r * (ω * h)) * ω)
          (deriv g (ω * (t - a)) * ω)]
      · refine Eventually.of_forall fun a ↦ ?_
        have hd : HasDerivAt (fun s ↦ renewalDensity m ω w s a) (dut_fun t a) t :=
          (((hg_diff _).hasDerivAt.comp t <| by
            simpa using ((hasDerivAt_id' t).sub_const a).const_mul ω).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).mul_const _
        simpa only [F_dq, smul_eq_mul, sub_self, abs_zero] using
          ((hasDerivAt_iff_tendsto_slope_zero.mp hd).sub_const (dut_fun t a)).abs
    refine Tendsto.congr' (hnorm_eq.mono fun _ hh ↦ hh.symm) ?_
    simpa only [integral_zero] using hlim
  have hdut_cont_lp : Continuous dut_lp := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    let F_c : ℝ → ℝ → ℝ := fun t a ↦ |dut_fun t a - dut_fun t₀ a|
    have hnorm_eq : ∀ t : ℝ, ‖dut_lp t - dut_lp t₀‖ = ∫ a, F_c t a ∂halfLineMeasure := fun t ↦ by
      rw [← (hdut_mem t).toLp_sub (hdut_mem t₀), norm_toLp_one_halfLine_eq]; rfl
    simp_rw [hnorm_eq]
    have hlim : Tendsto (fun t ↦ ∫ a, F_c t a ∂halfLineMeasure) (𝓝 t₀)
        (𝓝 (∫ a : ℝ, (0 : ℝ) ∂halfLineMeasure)) :=
      tendsto_integral_filter_of_dominated_convergence (F := F_c)
        (fun a ↦ (2 * (‖g'Per‖ * |ω|)) * Real.exp (-m * a))
        (Eventually.of_forall fun t ↦ ((hdut_cont t).sub (hdut_cont t₀)).abs.aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ Eventually.of_forall fun a ↦ by
          dsimp only [F_c, dut_fun]; simp only [Real.norm_eq_abs, abs_abs]
          rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h1 : |deriv g (ω * (t - a)) * ω| ≤ ‖g'Per‖ * |ω| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg'_le _) (abs_nonneg _)
          have h2 : |deriv g (ω * (t₀ - a)) * ω| ≤ ‖g'Per‖ * |ω| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg'_le _) (abs_nonneg _)
          linarith [abs_sub (deriv g (ω * (t - a)) * ω) (deriv g (ω * (t₀ - a)) * ω)])
        ((integrableOn_exp_neg_mortality hm).const_mul _)
        (Eventually.of_forall fun a ↦ by
          have hc : Continuous (fun t ↦ F_c t a) :=
            ((((hg'_cont.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
              continuous_const).mul continuous_const).sub continuous_const).abs
          simpa [F_c] using hc.tendsto t₀)
    simpa only [integral_zero] using hlim
  have hut_c1 : ContDiff ℝ 1 ut_lp := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hut_deriv t).differentiableAt,
      by rwa [show deriv ut_lp = dut_lp from funext fun t ↦ (hut_deriv t).deriv]⟩
  have hcl := isClassicalPeriodicSolution_renewalDensity hm hreg hf hω hroot hw_c1
  refine { contDiff := stateSpaceZeroEquivLp.symm.toContinuousLinearEquiv.contDiff.comp hut_c1
           mem_domain := renewalStateCurve_mem_domain ω hm hw_c1
           deriv_eq := fun t ↦ ?_ }
  let embedCLM : Lp ℝ 1 halfLineMeasure →L[ℝ] StateSpace :=
    ((WithLp.prodContinuousLinearEquiv 1 ℝ ℝ (Lp ℝ 1 halfLineMeasure)).symm :
      ℝ × Lp ℝ 1 halfLineMeasure →L[ℝ] StateSpace).comp
      ((0 : Lp ℝ 1 halfLineMeasure →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))
  have hembed : (fun s ↦ (renewalStateCurve ω hm hw_c1 s : StateSpace)) = embedCLM ∘ ut_lp := by
    ext s : 1; dsimp only [renewalStateCurve, Function.comp_apply]
    rw [coe_stateSpaceZeroEquivLp_symm]; rfl
  rw [hembed, (embedCLM.hasFDerivAt.comp_hasDerivAt t (hut_deriv t)).deriv]
  have hdom_eq : (⟨(renewalStateCurve ω hm hw_c1 t : StateSpace),
      renewalStateCurve_mem_domain ω hm hw_c1 t⟩ : (ageOperator m).domain) =
      ageSobolevEquivDomain (renewalAgeSobolev ω hm hw_c1 t) :=
    Subtype.ext (by
      rw [coe_ageSobolevEquivDomain]; exact coe_stateSpaceZeroEquivLp_symm _)
  rw [hdom_eq, ageOperator_apply_equiv]
  apply (WithLp.equiv 1 _).injective; refine Prod.ext ?_ ?_
  · change (WithLp.toLp 1 ((0 : ℝ), dut_lp t)).fst =
      (WithLp.toLp 1 (-ageEval (renewalAgeSobolev ω hm hw_c1 t) 0,
        -TauCeti.W1p.gradient (renewalAgeSobolev ω hm hw_c1 t) -
          m • TauCeti.W1p.value (renewalAgeSobolev ω hm hw_c1 t)) +
        birthMap b f (ν, renewalStateCurve ω hm hw_c1 t)).fst
    simp only [WithLp.toLp_fst, WithLp.add_fst, birthMap_fst]
    have h0_eval : ageEval (renewalAgeSobolev ω hm hw_c1 t) 0 = renewalDensity m ω w t 0 :=
      ageEval_ageSobolevOfFTC _ _ _ _ le_rfl
    have hb_eq : birthIntegral b ((renewalStateCurve ω hm hw_c1 t : StateSpace).snd) =
        ∫ a in Ioi0, b a * renewalDensity m ω w t a := by
      have hsnd : (renewalStateCurve ω hm hw_c1 t : StateSpace).snd = ut_lp t := by
        dsimp only [renewalStateCurve]; rw [coe_stateSpaceZeroEquivLp_symm, WithLp.toLp_snd]
      rw [hsnd, birthIntegral_def]
      exact integral_congr_ae ((hut_ae t).mono fun a ha ↦ by dsimp only; rw [ha])
    rw [h0_eval, hb_eq, ← hcl.boundary_eq t]; ring
  · change (WithLp.toLp 1 ((0 : ℝ), dut_lp t)).snd =
      (WithLp.toLp 1 (-ageEval (renewalAgeSobolev ω hm hw_c1 t) 0,
        -TauCeti.W1p.gradient (renewalAgeSobolev ω hm hw_c1 t) -
          m • TauCeti.W1p.value (renewalAgeSobolev ω hm hw_c1 t)) +
        birthMap b f (ν, renewalStateCurve ω hm hw_c1 t)).snd
    simp only [WithLp.toLp_snd, WithLp.add_snd, birthMap_snd, add_zero]
    apply Lp.ext
    have hgrad_ae :
        (TauCeti.W1p.gradient (renewalAgeSobolev ω hm hw_c1 t) : ℝ → ℝ) =ᵐ[halfLineMeasure]
          fun a ↦ (deriv g (ω * (t - a)) * (-ω) - m * g (ω * (t - a))) * Real.exp (-m * a) :=
      gradient_ageSobolevOfFTC_ae _ _ _ _
    filter_upwards [(hdut_mem t).coeFn_toLp,
      Lp.coeFn_sub (-TauCeti.W1p.gradient (renewalAgeSobolev ω hm hw_c1 t))
        (m • TauCeti.W1p.value (renewalAgeSobolev ω hm hw_c1 t)),
      Lp.coeFn_neg (TauCeti.W1p.gradient (renewalAgeSobolev ω hm hw_c1 t)),
      Lp.coeFn_smul m (TauCeti.W1p.value (renewalAgeSobolev ω hm hw_c1 t)),
      hgrad_ae, hut_ae t] with a h1 h2 h3 h4 h5 h6
    have hval_a : (TauCeti.W1p.value (renewalAgeSobolev ω hm hw_c1 t) : ℝ → ℝ) a =
        renewalDensity m ω w t a := h6
    rw [h1, h2, Pi.sub_apply, h3, Pi.neg_apply, h4, Pi.smul_apply, smul_eq_mul, h5, hval_a]
    simp only [dut_fun, renewalDensity_apply, g]; ring

/-! ### 3. `C¹` Bootstrap and Normalized Hopf Bifurcation (`ω₀ = 1`) -/

private noncomputable def constPeriodicCLM : ℝ →L[ℝ] PC :=
  LinearMap.mkContinuous
    { toFun := constPeriodic
      map_add' := fun _ _ ↦ by ext; simp [constPeriodic_apply]
      map_smul' := fun _ _ ↦ by ext; simp [constPeriodic_apply] }
    1 (fun c ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg c)]
      exact fun θ ↦ by change |constPeriodic c θ| ≤ ‖c‖; rw [constPeriodic_apply, Real.norm_eq_abs])

private noncomputable def projHC : PC →L[ℝ] HC :=
  complementProjCLM.codRestrict HC complementProjCLM_mem

private theorem projHC_coe_mem {z : PC} (hz : z ∈ HC) : projHC z = ⟨z, hz⟩ := by
  ext θ; change complementProjCLM z θ = z θ
  rw [complementProjCLM_apply, harmonicProjCLM_apply, (mem_harmonicComplement_iff.mp hz).1,
    (mem_harmonicComplement_iff.mp hz).2]
  simp

private noncomputable def periodicShiftCLM (h : ℝ) : PC →L[ℝ] PC :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun θ ↦ x (θ + (h : Circ)),
        x.continuous.comp (continuous_id.add continuous_const)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg x)]
      exact fun _ ↦ ContinuousMap.norm_coe_le_norm x _)

@[simp]
private theorem periodicShiftCLM_apply (h : ℝ) (x : PC) (θ : Circ) :
    periodicShiftCLM h x θ = x (θ + (h : Circ)) := by rfl

private theorem periodicShiftCLM_mem_harmonicComplement (h : ℝ) {z : PC} (hz : z ∈ HC) :
    periodicShiftCLM h z ∈ HC := by
  rw [mem_harmonicComplement_iff] at hz ⊢
  have hshift_trig : ∀ trig : ℝ → ℝ, Continuous trig → Function.Periodic trig (2 * Real.pi) →
      (∫ t in (0 : ℝ)..(2 * Real.pi), periodicShiftCLM h z (t : Circ) * trig t) =
        ∫ u in (0 : ℝ)..(2 * Real.pi), z (u : Circ) * trig (u - h) := fun trig _ htp ↦ by
    let ψ : ℝ → ℝ := fun u ↦ z (u : Circ) * trig (u - h)
    have hψ_per : Function.Periodic ψ (2 * Real.pi) := fun u ↦ by
      dsimp only [ψ]
      rw [coe_add_two_pi, show u + 2 * Real.pi - h = (u - h) + 2 * Real.pi by ring, htp (u - h)]
    have hcongr : (fun t : ℝ ↦ periodicShiftCLM h z (t : Circ) * trig t) = fun t ↦ ψ (t + h) :=
      funext fun t ↦ by
        simp only [periodicShiftCLM_apply, ψ, ← QuotientAddGroup.mk_add, add_sub_cancel_right]
    rw [hcongr, intervalIntegral.integral_comp_add_right ψ h, zero_add,
      add_comm (2 * Real.pi) h, hψ_per.intervalIntegral_add_eq h 0, zero_add]
  have hzc : Continuous (fun u : ℝ ↦ z (u : Circ)) := z.continuous.comp continuous_quotient_mk'
  constructor
  · rw [cosFourierCLM_apply, hshift_trig Real.cos Real.continuous_cos Real.cos_periodic]
    have hc1 : Continuous (fun u : ℝ ↦ z (u : Circ) * Real.cos u * Real.cos h) :=
      (hzc.mul Real.continuous_cos).mul continuous_const
    have hs1 : Continuous (fun u : ℝ ↦ z (u : Circ) * Real.sin u * Real.sin h) :=
      (hzc.mul Real.continuous_sin).mul continuous_const
    have hsplit : (fun u : ℝ ↦ z (u : Circ) * Real.cos (u - h)) =
        fun u : ℝ ↦ z (u : Circ) * Real.cos u * Real.cos h +
          z (u : Circ) * Real.sin u * Real.sin h := funext fun u ↦ by rw [Real.cos_sub]; ring
    rw [hsplit, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        (hs1.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const (μ := volume),
      intervalIntegral.integral_mul_const (μ := volume),
      ← cosFourierCLM_apply, ← sinFourierCLM_apply, hz.1, hz.2]; ring
  · rw [sinFourierCLM_apply, hshift_trig Real.sin Real.continuous_sin Real.sin_periodic]
    have hs1 : Continuous (fun u : ℝ ↦ z (u : Circ) * Real.sin u * Real.cos h) :=
      (hzc.mul Real.continuous_sin).mul continuous_const
    have hc1 : Continuous (fun u : ℝ ↦ z (u : Circ) * Real.cos u * Real.sin h) :=
      (hzc.mul Real.continuous_cos).mul continuous_const
    have hsplit : (fun u : ℝ ↦ z (u : Circ) * Real.sin (u - h)) =
        fun u : ℝ ↦ z (u : Circ) * Real.sin u * Real.cos h -
          z (u : Circ) * Real.cos u * Real.sin h := funext fun u ↦ by rw [Real.sin_sub]; ring
    rw [hsplit, intervalIntegral.integral_sub (hs1.intervalIntegrable _ _)
        (hc1.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const (μ := volume),
      intervalIntegral.integral_mul_const (μ := volume),
      ← sinFourierCLM_apply, ← cosFourierCLM_apply, hz.1, hz.2]; ring

private theorem contDiff_uncurry_partialW_hb {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ partialW f p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ partialW f p.1 p.2) =
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ f := funext fun ⟨ν, w⟩ ↦ by
    rw [partialW_def, Function.comp_apply]
    have hin : HasDerivAt (fun y : ℝ ↦ (ν, y)) (0, 1) w := by
      simpa using ((hasFDerivAt_const ν w).prodMk (hasDerivAt_id' w).hasFDerivAt).hasDerivAt
    exact (((hf.differentiable (by decide)).differentiableAt).hasFDerivAt.comp_hasDerivAt w
      hin).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hf.fderiv_right (m := 1) (by decide))

private theorem hasDerivAt_f_snd_hb {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (ν w : ℝ) :
    HasDerivAt (fun y : ℝ ↦ f (ν, y)) (partialW f ν w) w :=
  partialW_def f ν w ▸
    (((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by decide)).differentiableAt).hasDerivAt

private noncomputable def secantSlopeMap {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (q : (ℝ × PC) × ℝ) : PC :=
  ⟨fun θ ↦ ∫ r in (0 : ℝ)..1,
      partialW f q.1.1 ((1 - r) * q.1.2 θ + r * q.1.2 (θ + (q.2 : Circ))),
    by
      have hc : Continuous (Function.uncurry fun (θ : Circ) (r : ℝ) ↦
          partialW f q.1.1 ((1 - r) * q.1.2 θ + r * q.1.2 (θ + (q.2 : Circ)))) :=
        (contDiff_uncurry_partialW_hb hf).continuous.comp <| continuous_const.prodMk <|
          (((continuous_const.sub continuous_snd).mul (q.1.2.continuous.comp continuous_fst)).add
            (continuous_snd.mul (q.1.2.continuous.comp (continuous_fst.add continuous_const))))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1⟩

private theorem continuous_secantSlopeMap {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (secantSlopeMap hf) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hc : Continuous (Function.uncurry
      fun (p : ((ℝ × PC) × ℝ) × Circ) (r : ℝ) ↦
        partialW f p.1.1.1 ((1 - r) * p.1.1.2 p.2 + r * p.1.1.2 (p.2 + (p.1.2 : Circ)))) := by
    have hY0 : Continuous (fun x : (((ℝ × PC) × ℝ) × Circ) × ℝ ↦ x.1.1.1.2 x.1.2) :=
      continuous_eval.comp (((continuous_snd.comp (continuous_fst.comp
        (continuous_fst.comp continuous_fst)))).prodMk (continuous_snd.comp continuous_fst))
    have hYh : Continuous
        (fun x : (((ℝ × PC) × ℝ) × Circ) × ℝ ↦ x.1.1.1.2 (x.1.2 + (x.1.1.2 : Circ))) :=
      continuous_eval.comp (((continuous_snd.comp (continuous_fst.comp
        (continuous_fst.comp continuous_fst)))).prodMk
          ((continuous_snd.comp continuous_fst).add
            (QuotientAddGroup.continuous_mk.comp
              (continuous_snd.comp (continuous_fst.comp continuous_fst)))))
    exact (contDiff_uncurry_partialW_hb hf).continuous.comp <|
      (continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk <|
        (((continuous_const.sub continuous_snd).mul hY0).add (continuous_snd.mul hYh))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1

private noncomputable def secantM {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f)
    (ω ν : ℝ) (Y : PC) (h : ℝ) : PC →L[ℝ] PC :=
  ((ContinuousLinearMap.mul ℝ PC) (secantSlopeMap hf ((ν, Y), h))).comp
    (delayAvgCLM m b hreg.integrable_kernel ω)

private noncomputable def secantErrPC {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {wBar : ℝ → ℝ} {ν₀ : ℝ}
    (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1)
    (ω ν : ℝ) (Y : PC) (h : ℝ) : PC →L[ℝ] PC :=
  let E₂ := complementLinearizedCLE hreg hHopf
  let E₂InvPC : PC →L[ℝ] PC := HC.subtypeL.comp (E₂.symm.toContinuousLinearMap.comp projHC)
  let L₀ : PC →L[ℝ] PC := periodicLinearizedX m b hreg.integrable_kernel f 1 ν₀ (wBar ν₀)
  E₂InvPC.comp ((L₀ - (ContinuousLinearMap.id ℝ PC - secantM hreg hf ω ν Y h)).comp
    complementProjCLM)

private theorem secantErrPC_apply {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {wBar : ℝ → ℝ} {ν₀ : ℝ}
    (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1)
    (ω ν : ℝ) (Y : PC) (h : ℝ) (x : PC) :
    secantErrPC hreg hf hHopf ω ν Y h x =
      ((complementLinearizedCLE hreg hHopf).symm (projHC
        ((periodicLinearizedX m b hreg.integrable_kernel f 1 ν₀ (wBar ν₀) -
          (ContinuousLinearMap.id ℝ PC - secantM hreg hf ω ν Y h))
            (complementProjCLM x))) : PC) := by rfl

private theorem norm_pc_mul_clm_le (A : PC) (T : PC →L[ℝ] PC) (x : PC) :
    ‖A * T (complementProjCLM x)‖ ≤ ‖A‖ * ‖T‖ * ‖complementProjCLM‖ * ‖x‖ := by
  have hnonneg : 0 ≤ ‖A‖ * ‖T‖ * ‖complementProjCLM‖ * ‖x‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _))
      (ContinuousLinearMap.opNorm_nonneg _)) (norm_nonneg _)
  rw [ContinuousMap.norm_le _ hnonneg]
  intro θ
  calc |A θ * T (complementProjCLM x) θ|
      = |A θ| * |T (complementProjCLM x) θ| := abs_mul _ _
    _ ≤ ‖A‖ * ‖T (complementProjCLM x)‖ :=
        mul_le_mul (ContinuousMap.norm_coe_le_norm A θ)
          (ContinuousMap.norm_coe_le_norm (T (complementProjCLM x)) θ)
          (abs_nonneg _) (norm_nonneg _)
    _ ≤ ‖A‖ * (‖T‖ * (‖complementProjCLM‖ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (complementProjCLM.le_opNorm x) (ContinuousLinearMap.opNorm_nonneg _))) (norm_nonneg _)
    _ = ‖A‖ * ‖T‖ * ‖complementProjCLM‖ * ‖x‖ := by ring

private theorem norm_secantErrPC_sub_zero_le {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {wBar : ℝ → ℝ} {ν₀ : ℝ}
    (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) (ω ν : ℝ) (Y : PC) (h : ℝ) :
    ‖secantErrPC hreg hf hHopf ω ν Y h - secantErrPC hreg hf hHopf ω ν Y 0‖ ≤
      ‖HC.subtypeL.comp ((complementLinearizedCLE hreg hHopf).symm.toContinuousLinearMap.comp
        projHC)‖ * ‖complementProjCLM‖ * ‖delayAvgCLM m b hreg.integrable_kernel ω‖ *
        ‖secantSlopeMap hf ((ν, Y), h) - secantSlopeMap hf ((ν, Y), 0)‖ := by
  let E₂InvPC : PC →L[ℝ] PC :=
    HC.subtypeL.comp ((complementLinearizedCLE hreg hHopf).symm.toContinuousLinearMap.comp projHC)
  let Gω : PC →L[ℝ] PC := delayAvgCLM m b hreg.integrable_kernel ω
  let dA : PC := secantSlopeMap hf ((ν, Y), h) - secantSlopeMap hf ((ν, Y), 0)
  have hnonneg : 0 ≤ ‖E₂InvPC‖ * ‖complementProjCLM‖ * ‖Gω‖ * ‖dA‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
      (ContinuousLinearMap.opNorm_nonneg _)) (ContinuousLinearMap.opNorm_nonneg _))
      (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun x ↦ ?_
  have heq : (secantErrPC hreg hf hHopf ω ν Y h - secantErrPC hreg hf hHopf ω ν Y 0) x =
      E₂InvPC (dA * Gω (complementProjCLM x)) := by
    rw [sub_apply, secantErrPC_apply, secantErrPC_apply]
    change E₂InvPC _ - E₂InvPC _ = _
    rw [← map_sub]; congr 1; ext θ; simp [secantM, dA, Gω]; ring
  rw [heq]
  calc ‖E₂InvPC (dA * Gω (complementProjCLM x))‖
      ≤ ‖E₂InvPC‖ * ‖dA * Gω (complementProjCLM x)‖ := E₂InvPC.le_opNorm _
    _ ≤ ‖E₂InvPC‖ * (‖dA‖ * ‖Gω‖ * ‖complementProjCLM‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_pc_mul_clm_le dA Gω x) (ContinuousLinearMap.opNorm_nonneg _)
    _ = ‖E₂InvPC‖ * ‖complementProjCLM‖ * ‖Gω‖ * ‖dA‖ * ‖x‖ := by ring

private theorem norm_secantErrPC_zero_le {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {wBar : ℝ → ℝ} {ν₀ : ℝ}
    (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) (ω ν : ℝ) (Y : PC) :
    ‖secantErrPC hreg hf hHopf ω ν Y 0‖ ≤
      ‖HC.subtypeL.comp ((complementLinearizedCLE hreg hHopf).symm.toContinuousLinearMap.comp
        projHC)‖ * ‖complementProjCLM‖ *
        (‖secantSlopeMap hf ((ν, Y), 0) -
            secantSlopeMap hf ((ν₀, constPeriodic (wBar ν₀)), 0)‖ *
          ‖delayAvgCLM m b hreg.integrable_kernel ω‖ +
         ‖secantSlopeMap hf ((ν₀, constPeriodic (wBar ν₀)), 0)‖ *
          ‖delayAvgCLM m b hreg.integrable_kernel ω -
            delayAvgCLM m b hreg.integrable_kernel 1‖) := by
  let E₂InvPC : PC →L[ℝ] PC :=
    HC.subtypeL.comp ((complementLinearizedCLE hreg hHopf).symm.toContinuousLinearMap.comp projHC)
  let A : PC := secantSlopeMap hf ((ν, Y), 0)
  let A₀ : PC := secantSlopeMap hf ((ν₀, constPeriodic (wBar ν₀)), 0)
  let G : PC →L[ℝ] PC := delayAvgCLM m b hreg.integrable_kernel ω
  let G₀ : PC →L[ℝ] PC := delayAvgCLM m b hreg.integrable_kernel 1
  have hcrit : ContinuousLinearMap.id ℝ PC - secantM hreg hf 1 ν₀ (constPeriodic (wBar ν₀)) 0 =
      periodicLinearizedX m b hreg.integrable_kernel f 1 ν₀ (wBar ν₀) := by
    have hslope : A₀ = constPeriodic (partialW f ν₀ (wBar ν₀)) := by
      ext θ
      change (∫ r in (0 : ℝ)..1, partialW f ν₀ ((1 - r) * constPeriodic (wBar ν₀) θ +
        r * constPeriodic (wBar ν₀) (θ + ((0 : ℝ) : Circ)))) =
        constPeriodic (partialW f ν₀ (wBar ν₀)) θ
      simp only [QuotientAddGroup.mk_zero, add_zero, constPeriodic_apply]
      simp_rw [show ∀ r : ℝ, (1 - r) * wBar ν₀ + r * wBar ν₀ = wBar ν₀ from fun _ ↦ by ring]
      simp
    ext z τ; simp [secantM, hslope, A₀, periodicLinearizedX_apply]
  have hnonneg : 0 ≤ ‖E₂InvPC‖ * ‖complementProjCLM‖ * (‖A - A₀‖ * ‖G‖ + ‖A₀‖ * ‖G - G₀‖) :=
    mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
      (ContinuousLinearMap.opNorm_nonneg _))
      (add_nonneg (mul_nonneg (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _))
        (mul_nonneg (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)))
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun x ↦ ?_
  have heq : secantErrPC hreg hf hHopf ω ν Y 0 x =
      E₂InvPC ((A - A₀) * G (complementProjCLM x) + A₀ * (G - G₀) (complementProjCLM x)) := by
    rw [secantErrPC_apply, ← hcrit]
    change E₂InvPC _ = _; congr 1; ext θ; simp [secantM, A, A₀, G, G₀]; ring
  rw [heq]
  calc ‖E₂InvPC ((A - A₀) * G (complementProjCLM x) + A₀ * (G - G₀) (complementProjCLM x))‖
      ≤ ‖E₂InvPC‖ *
          ‖(A - A₀) * G (complementProjCLM x) + A₀ * (G - G₀) (complementProjCLM x)‖ :=
        E₂InvPC.le_opNorm _
    _ ≤ ‖E₂InvPC‖ *
          (‖(A - A₀) * G (complementProjCLM x)‖ + ‖A₀ * (G - G₀) (complementProjCLM x)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (ContinuousLinearMap.opNorm_nonneg _)
    _ ≤ ‖E₂InvPC‖ * (‖A - A₀‖ * ‖G‖ * ‖complementProjCLM‖ * ‖x‖ +
          ‖A₀‖ * ‖G - G₀‖ * ‖complementProjCLM‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (norm_pc_mul_clm_le (A - A₀) G x) (norm_pc_mul_clm_le A₀ (G - G₀) x))
          (ContinuousLinearMap.opNorm_nonneg _)
    _ = ‖E₂InvPC‖ * ‖complementProjCLM‖ * (‖A - A₀‖ * ‖G‖ + ‖A₀‖ * ‖G - G₀‖) * ‖x‖ := by ring

private noncomputable def dqCosMap (h : ℝ) : PC :=
  ⟨fun θ ↦ ∫ r in (0 : ℝ)..1, -sinMode (θ + ((r * h : ℝ) : Circ)),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((sinMode.continuous.comp (continuous_fst.add
        (QuotientAddGroup.continuous_mk.comp (continuous_snd.mul continuous_const)))).neg) 0 1⟩

private theorem continuous_dqCosMap : Continuous dqCosMap := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hc : Continuous (Function.uncurry fun (p : ℝ × Circ) (r : ℝ) ↦
      -sinMode (p.2 + ((r * p.1 : ℝ) : Circ))) :=
    (sinMode.continuous.comp ((continuous_snd.comp continuous_fst).add
      (QuotientAddGroup.continuous_mk.comp
        (continuous_snd.mul (continuous_fst.comp continuous_fst))))).neg
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1

private theorem dqCosMap_eq_diffQuot {h : ℝ} (hh : h ≠ 0) :
    dqCosMap h = h⁻¹ • (periodicShiftCLM h cosMode - cosMode) := by
  ext θ; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  change (∫ r in (0 : ℝ)..1, -sinMode ((t : Circ) + ((r * h : ℝ) : Circ))) =
    h⁻¹ * (cosMode ((t : Circ) + (h : Circ)) - cosMode (t : Circ))
  simp_rw [← QuotientAddGroup.mk_add, sinMode_coe, cosMode_coe]
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.cos (t + s * h)) (-Real.sin (t + r * h) * h) r := fun r _ ↦ by
    have hin : HasDerivAt (fun s : ℝ ↦ t + s * h) h r := by
      simpa using ((hasDerivAt_id' r).mul_const h).const_add t
    exact (((Real.hasDerivAt_cos (t + r * h)).comp r hin).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
  have hc : Continuous (fun r : ℝ ↦ -Real.sin (t + r * h) * h) :=
    ((Real.continuous_sin.comp (continuous_const.add (continuous_id.mul continuous_const))).neg)
      |>.mul continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  simp only [zero_mul, add_zero, one_mul] at hi
  rw [← hi, intervalIntegral.integral_mul_const, mul_comm _ h, inv_mul_cancel_left₀ hh]

/-- Difference-quotient `C¹` bootstrap in time for small-amplitude periodic renewal roots. -/
private theorem contDiff_coe_of_renewalRoot_near_crit {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {wBar : ℝ → ℝ} {ν₀ : ℝ}
    (hreg : IsFertilityRegular m b) (hf : ContDiff ℝ 2 f)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) {s ω ν : ℝ} {z : HC} (hs : s ≠ 0)
    (hroot : periodicNonlinearMap m b hreg.integrable_kernel f hf
      (ω, ν, constPeriodic (wBar ν) + s • (cosMode + (z : PC))) = 0)
    (hsmall : ‖secantErrPC hreg hf hHopf ω ν
      (delayAvgCLM m b hreg.integrable_kernel ω
        (constPeriodic (wBar ν) + s • (cosMode + (z : PC)))) 0‖ ≤ 1 / 2) :
    ContDiff ℝ 1 (fun r : ℝ ↦ (z : PC) (r : Circ)) := by
  let hχ := hreg.integrable_kernel
  let w : PC := constPeriodic (wBar ν) + s • (cosMode + (z : PC))
  let Y : PC := delayAvgCLM m b hχ ω w
  let E₂ := complementLinearizedCLE hreg hHopf
  let E₂InvPC : PC →L[ℝ] PC := HC.subtypeL.comp (E₂.symm.toContinuousLinearMap.comp projHC)
  let R : ℝ → (PC →L[ℝ] PC) := secantErrPC hreg hf hHopf ω ν Y
  have hR_sub_eq : ∀ (h : ℝ) (u : HC), (u : PC) - R h (u : PC) =
      (E₂.symm (projHC ((ContinuousLinearMap.id ℝ PC - secantM hreg hf ω ν Y h) (u : PC))) :
        PC) := fun h u ↦ by
    have hp : complementProjCLM (u : PC) = (u : PC) := by
      rw [complementProjCLM_apply, harmonicProjCLM_apply, (mem_harmonicComplement_iff.mp u.2).1,
        (mem_harmonicComplement_iff.mp u.2).2]
      simp
    rw [secantErrPC_apply, hp, sub_apply]
    have hL₀ : projHC (periodicLinearizedX m b hχ f 1 ν₀ (wBar ν₀) u) = E₂ u := by
      rw [← coe_complementLinearizedCLE_apply hreg hHopf u]
      exact projHC_coe_mem (E₂ u).2
    rw [map_sub, hL₀, map_sub, E₂.symm_apply_apply u, Submodule.coe_sub]; ring
  obtain ⟨u₀, hu₀⟩ :=
    isUnit_one_sub_of_norm_lt_one (R := PC →L[ℝ] PC) (lt_of_le_of_lt hsmall (by norm_num))
  let rhs : ℝ → HC := fun h ↦
    -projHC ((ContinuousLinearMap.id ℝ PC - secantM hreg hf ω ν Y h) (dqCosMap h))
  let ζ : PC := (↑u₀⁻¹ : PC →L[ℝ] PC) (E₂.symm (rhs 0))
  have hζ_eq : (1 - R 0) ζ = (E₂.symm (rhs 0) : PC) := by
    rw [← hu₀]; exact ContinuousLinearMap.ext_iff.mp u₀.val_inv (E₂.symm (rhs 0))
  let y_dq : ℝ → HC := fun h ↦
    ⟨h⁻¹ • (periodicShiftCLM h (z : PC) - (z : PC)),
      HC.smul_mem h⁻¹ (HC.sub_mem (periodicShiftCLM_mem_harmonicComplement h z.2) z.2)⟩
  have hy_eq : ∀ {h : ℝ}, h ≠ 0 →
      projHC ((ContinuousLinearMap.id ℝ PC - secantM hreg hf ω ν Y h) (y_dq h : PC)) = rhs h :=
    fun {h} hh ↦ by
      have hw_eq : ∀ θ : Circ, w θ = f (ν, Y θ) := fun θ ↦ by
        have h0 := DFunLike.congr_fun hroot θ
        rw [periodicNonlinearMap_apply, ContinuousMap.zero_apply] at h0; exact sub_eq_zero.mp h0
      have hsec : ∀ θ : Circ, w (θ + (h : Circ)) - w θ =
          secantSlopeMap hf ((ν, Y), h) θ * (Y (θ + (h : Circ)) - Y θ) := fun θ ↦ by
        rw [hw_eq (θ + (h : Circ)), hw_eq θ]
        let dY : ℝ := Y (θ + (h : Circ)) - Y θ
        have hd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ ↦ f (ν, Y θ + τ * dY))
            (partialW f ν ((1 - r) * Y θ + r * Y (θ + (h : Circ))) * dY) r := fun r _ ↦ by
          have hin : HasDerivAt (fun τ : ℝ ↦ Y θ + τ * dY) dY r := by
            simpa using ((hasDerivAt_id' r).mul_const dY).const_add (Y θ)
          have hpt : Y θ + r * dY = (1 - r) * Y θ + r * Y (θ + (h : Circ)) := by
            dsimp only [dY]; ring
          rw [← hpt]
          exact ((hasDerivAt_f_snd_hb hf ν _).comp r hin).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        have hc : Continuous (fun r : ℝ ↦
            partialW f ν ((1 - r) * Y θ + r * Y (θ + (h : Circ))) * dY) :=
          ((contDiff_uncurry_partialW_hb hf).continuous.comp (continuous_const.prodMk
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)))).mul continuous_const
        have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
        simp only [zero_mul, add_zero, one_mul, show Y θ + dY = Y (θ + (h : Circ)) by
          dsimp only [dY]; ring] at hi
        rw [← hi, intervalIntegral.integral_mul_const]; rfl
      have hshift_c : periodicShiftCLM h (constPeriodic (wBar ν)) = constPeriodic (wBar ν) := by
        ext; simp [periodicShiftCLM_apply, constPeriodic_apply]
      have hdw : h⁻¹ • (periodicShiftCLM h w - w) = s • (dqCosMap h + (y_dq h : PC)) := by
        rw [dqCosMap_eq_diffQuot hh]; ext θ
        simp only [w, y_dq, map_add, map_smul, hshift_c, ContinuousMap.smul_apply,
          ContinuousMap.sub_apply, ContinuousMap.add_apply, smul_eq_mul]; ring
      have hdY : h⁻¹ • (periodicShiftCLM h Y - Y) =
          s • delayAvgCLM m b hχ ω (dqCosMap h + (y_dq h : PC)) := by
        have hcomm :
            periodicShiftCLM h Y - Y = delayAvgCLM m b hχ ω (periodicShiftCLM h w - w) := by
          rw [map_sub]; ext θ
          simp [Y, delayAvgCLM_apply, periodicShiftCLM_apply, sub_add_eq_add_sub]
        rw [hcomm, ← (delayAvgCLM m b hχ ω).map_smul, hdw, (delayAvgCLM m b hχ ω).map_smul]
      have hlin_zero : (ContinuousLinearMap.id ℝ PC - secantM hreg hf ω ν Y h)
          (dqCosMap h + (y_dq h : PC)) = 0 := by
        ext θ
        have hmul := congrArg (fun v : ℝ ↦ h⁻¹ * v) (hsec θ)
        rw [show h⁻¹ * (secantSlopeMap hf ((ν, Y), h) θ * (Y (θ + (h : Circ)) - Y θ)) =
          secantSlopeMap hf ((ν, Y), h) θ * (h⁻¹ * (Y (θ + (h : Circ)) - Y θ)) by ring] at hmul
        have hdw_θ := DFunLike.congr_fun hdw θ; have hdY_θ := DFunLike.congr_fun hdY θ
        simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, periodicShiftCLM_apply,
          smul_eq_mul] at hdw_θ hdY_θ
        rw [hdw_θ, hdY_θ] at hmul
        have hcancel : (dqCosMap h + (y_dq h : PC)) θ =
            secantSlopeMap hf ((ν, Y), h) θ *
              delayAvgCLM m b hχ ω (dqCosMap h + (y_dq h : PC)) θ :=
          mul_left_cancel₀ hs (by linear_combination hmul)
        change (dqCosMap h + (y_dq h : PC)) θ - secantSlopeMap hf ((ν, Y), h) θ *
          delayAvgCLM m b hχ ω (dqCosMap h + (y_dq h : PC)) θ = 0
        linarith
      have hp_zero := congrArg projHC hlin_zero
      rw [map_add, map_add, map_zero, add_comm] at hp_zero
      exact eq_neg_of_add_eq_zero_left hp_zero
  have hR_lim : Tendsto (fun h : ℝ ↦ ‖R h - R 0‖) (𝓝 0) (𝓝 0) := by
    let C_err : ℝ := ‖E₂InvPC‖ * ‖complementProjCLM‖ * ‖delayAvgCLM m b hχ ω‖
    have hslope_lim : Tendsto (fun h : ℝ ↦
        ‖secantSlopeMap hf ((ν, Y), h) - secantSlopeMap hf ((ν, Y), 0)‖) (𝓝 0) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_secantSlopeMap hf).comp
        (continuous_const.prodMk continuous_id)).continuousAt
    exact squeeze_zero (fun _ ↦ ContinuousLinearMap.opNorm_nonneg _)
      (fun h ↦ norm_secantErrPC_sub_zero_le hreg hf hHopf ω ν Y h)
      (by simpa using hslope_lim.const_mul C_err)
  have hrhs_cont : Continuous rhs := by
    have hslope_c : Continuous (fun h : ℝ ↦ secantSlopeMap hf ((ν, Y), h)) :=
      (continuous_secantSlopeMap hf).comp (continuous_const.prodMk continuous_id)
    have hG_c : Continuous (fun h : ℝ ↦ delayAvgCLM m b hχ ω (dqCosMap h)) :=
      (delayAvgCLM m b hχ ω).continuous.comp continuous_dqCosMap
    have heq : (fun h : ℝ ↦ (ContinuousLinearMap.id ℝ PC - secantM hreg hf ω ν Y h)
        (dqCosMap h)) = fun h ↦ dqCosMap h -
          secantSlopeMap hf ((ν, Y), h) * delayAvgCLM m b hχ ω (dqCosMap h) :=
      funext fun h ↦ by ext θ; simp [secantM]
    have hL_c : Continuous (fun h : ℝ ↦
        (ContinuousLinearMap.id ℝ PC - secantM hreg hf ω ν Y h) (dqCosMap h)) := by
      rw [heq]; exact continuous_dqCosMap.sub (hslope_c.mul hG_c)
    exact (projHC.continuous.comp hL_c).neg
  have hR_le : ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖R h‖ ≤ 3 / 4 := by
    have hev : ∀ᶠ h : ℝ in 𝓝 0, ‖R h - R 0‖ < 1 / 4 :=
      hR_lim.eventually (gt_mem_nhds (by norm_num))
    refine nhdsWithin_le_nhds (hev.mono fun h hh ↦ ?_)
    have htri : ‖R h‖ ≤ ‖R 0‖ + ‖R h - R 0‖ := by simpa using norm_add_le (R 0) (R h - R 0)
    linarith
  have hy_tendsto : Tendsto (fun h ↦ (y_dq h : PC)) (𝓝[≠] 0) (𝓝 ζ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let upper : ℝ → ℝ := fun h ↦ 4 * (‖E₂InvPC‖ * ‖rhs h - rhs 0‖ + ‖R h - R 0‖ * ‖ζ‖)
    have hup_tend : Tendsto upper (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun h ↦ ‖rhs h - rhs 0‖) (𝓝 0) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hrhs_cont.continuousAt
      have ht : Tendsto upper (𝓝 0) (𝓝 (4 * (‖E₂InvPC‖ * 0 + 0 * ‖ζ‖))) :=
        ((h1.const_mul ‖E₂InvPC‖).add (hR_lim.mul_const ‖ζ‖)).const_mul 4
      simpa using ht.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hup_tend
    filter_upwards [self_mem_nhdsWithin, hR_le] with h hh hRh
    have hh0 : h ≠ 0 := hh
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hid : (1 - R h) ((y_dq h : PC) - ζ) =
        (E₂.symm (rhs h - rhs 0) : PC) + (R h - R 0) ζ := by
      have hy_R : (1 - R h) (y_dq h : PC) = (E₂.symm (rhs h) : PC) := by
        change (y_dq h : PC) - R h (y_dq h : PC) = _; rw [hR_sub_eq h (y_dq h), hy_eq hh0]
      have hsub1 : (1 - R h) ((y_dq h : PC) - ζ) =
          (1 - R h) (y_dq h : PC) - (1 - R 0) ζ + (R h - R 0) ζ := by
        have h1 : ∀ (T : PC →L[ℝ] PC) (u : PC), (1 - T) u = u - T u := fun _ _ ↦ rfl
        have h2 : (R h - R 0) ζ = R h ζ - R 0 ζ := rfl
        rw [h1, h1, h1, h2, map_sub]; abel
      rw [hsub1, hy_R, hζ_eq, map_sub, Submodule.coe_sub]
    have hlb : (1 / 4 : ℝ) * ‖(y_dq h : PC) - ζ‖ ≤ ‖(1 - R h) ((y_dq h : PC) - ζ)‖ := by
      have htri := norm_sub_norm_le ((y_dq h : PC) - ζ) (R h ((y_dq h : PC) - ζ))
      have hop := (R h).le_opNorm ((y_dq h : PC) - ζ) |>.trans
        (mul_le_mul_of_nonneg_right hRh (norm_nonneg _))
      change (1 / 4 : ℝ) * ‖(y_dq h : PC) - ζ‖ ≤ ‖(y_dq h : PC) - ζ - R h ((y_dq h : PC) - ζ)‖
      linarith
    have hdiff_pc : (E₂.symm (rhs h - rhs 0) : PC) = E₂InvPC ((rhs h - rhs 0 : HC) : PC) := by
      change (E₂.symm (rhs h - rhs 0) : PC) =
        (E₂.symm (projHC ((rhs h - rhs 0 : HC) : PC)) : PC)
      rw [projHC_coe_mem (rhs h - rhs 0).2]
    have hub : ‖(E₂.symm (rhs h - rhs 0) : PC) + (R h - R 0) ζ‖ ≤
        ‖E₂InvPC‖ * ‖rhs h - rhs 0‖ + ‖R h - R 0‖ * ‖ζ‖ :=
      (norm_add_le _ _).trans (add_le_add
        (by rw [hdiff_pc]; exact E₂InvPC.le_opNorm _) ((R h - R 0).le_opNorm ζ))
    rw [hid] at hlb; dsimp only [upper]; linarith
  let g : ℝ → ℝ := fun r ↦ (z : PC) (r : Circ)
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (ζ (r : Circ)) r := fun r ↦ by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine ((ContinuousMap.evalCLM ℝ (r : Circ)).continuous.tendsto ζ |>.comp hy_tendsto).congr
      fun h ↦ ?_
    simp only [Function.comp_apply, ContinuousMap.evalCLM_apply, y_dq, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, periodicShiftCLM_apply, ← QuotientAddGroup.mk_add]; rfl
  exact contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hg_deriv r).differentiableAt,
    by rw [show deriv g = fun r : ℝ ↦ ζ (r : Circ) from funext fun r ↦ (hg_deriv r).deriv]
       exact ζ.continuous.comp continuous_quotient_mk'⟩

/-- Normalized (`ω₀ = 1`) Hopf bifurcation theorem on `C_{2π}(ℝ)` with `C¹`-in-time bootstrap. -/
theorem hopf_bifurcation_normalized {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {wBar : ℝ → ℝ} {ν₀ : ℝ}
    (hm : 0 < m) (hb : MemLp b ⊤ halfLineMeasure) (hf : ContDiff ℝ 2 f)
    (hreg : IsFertilityRegular m b) (hEq : IsEquilibriumBranch f I wBar)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ 1) :
    ∃ (δ : ℝ) (ω₁ ν : ℝ → ℝ) (z : ℝ → harmonicComplement),
      0 < δ ∧ ContDiffOn ℝ 1 ω₁ (Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 ν (Ioo (-δ) δ) ∧
      ContDiffOn ℝ 1 z (Ioo (-δ) δ) ∧ ω₁ 0 = 1 ∧ ν 0 = ν₀ ∧ z 0 = 0 ∧
      ∀ s ∈ Ioo (-δ) δ, 0 < ω₁ s ∧ ν s ∈ I ∧
        periodicNonlinearMap m b hreg.integrable_kernel f hf
          (ω₁ s, ν s, constPeriodic (wBar (ν s)) + s • (cosMode + (z s : PeriodicCont))) = 0 ∧
        ContDiff ℝ 1 (fun r : ℝ ↦ (z s : PeriodicCont) (r : AddCircle (2 * Real.pi))) := by
  have : CompleteSpace HC := isClosed_harmonicComplement.completeSpace_coe
  let hχ := hreg.integrable_kernel; let H := desingularizedMap m b hχ f hf wBar
  let u₀ : ℝ × SubDom := (0, ((1, ν₀), 0))
  have hcdf : ContDiffAt ℝ 1 H u₀ :=
    contDiffAt_desingularizedMap hreg hf hEq one_ne_zero hHopf.mem_interval
  have hinr : HasFDerivAt (fun q : SubDom ↦ ((0 : ℝ), q))
      (ContinuousLinearMap.inr ℝ ℝ SubDom) ((1, ν₀), 0) :=
    (ContinuousLinearMap.inr ℝ ℝ SubDom).hasFDerivAt
  have hfderiv_eq : fderiv ℝ H u₀ ∘L ContinuousLinearMap.inr ℝ ℝ SubDom =
      desingularizedLinearizedCLM m b hχ f wBar ν₀ :=
    (((hcdf.differentiableAt one_ne_zero).hasFDerivAt.comp ((1, ν₀), 0) hinr).unique
      (hasFDerivAt_desingularizedMap_snd hreg hf hEq hHopf.mem_interval))
  have hif₂ : (fderiv ℝ H u₀ ∘L ContinuousLinearMap.inr ℝ ℝ SubDom).IsInvertible := by
    rw [hfderiv_eq]; exact isInvertible_desingularizedLinearizedCLM hm hb hf hreg hEq hHopf
  let ψ : ℝ → SubDom := hcdf.implicitFunction one_ne_zero hif₂
  have hψ0 : ψ 0 = ((1, ν₀), 0) := hcdf.implicitFunction_apply_self one_ne_zero hif₂
  have hψ_c1_0 : ContDiffAt ℝ 1 ψ 0 := hcdf.contDiffAt_implicitFunction one_ne_zero hif₂
  have hψ_cont0 : ContinuousAt ψ 0 := hψ_c1_0.continuousAt
  let ω₁ : ℝ → ℝ := fun s ↦ (ψ s).1.1
  let ν : ℝ → ℝ := fun s ↦ (ψ s).1.2
  let z : ℝ → HC := fun s ↦ (ψ s).2
  have hω₁0 : ω₁ 0 = 1 := congrArg (fun q : SubDom ↦ q.1.1) hψ0
  have hν0 : ν 0 = ν₀ := congrArg (fun q : SubDom ↦ q.1.2) hψ0
  have hz0 : z 0 = 0 := congrArg Prod.snd hψ0
  have hω_cont0 : ContinuousAt ω₁ 0 :=
    (continuous_fst.comp continuous_fst).continuousAt.comp hψ_cont0
  have hν_cont0 : ContinuousAt ν 0 :=
    (continuous_snd.comp continuous_fst).continuousAt.comp hψ_cont0
  have hz_cont0 : ContinuousAt z 0 := continuous_snd.continuousAt.comp hψ_cont0
  let wCurve : ℝ → PC := fun s ↦ constPeriodic (wBar (ν s)) + s • (cosMode + (z s : PC))
  let YCurve : ℝ → PC := fun s ↦ delayAvgMap m b hχ (ω₁ s, wCurve s)
  have hwCurve0 : wCurve 0 = constPeriodic (wBar ν₀) := by simp [wCurve, hν0, hz0]
  have hYCurve0 : YCurve 0 = constPeriodic (wBar ν₀) := by
    simp [YCurve, delayAvgMap_def, hω₁0, hwCurve0, delayAvgCLM_constPeriodic hreg]
  have hwCurve_cont0 : ContinuousAt wCurve 0 := by
    have hwBar_cont0 : ContinuousAt (wBar ∘ ν) 0 :=
      (hEq.contDiffOn_wBar.continuousOn.continuousAt
        (hEq.isOpen_interval.mem_nhds (hν0.symm ▸ hHopf.mem_interval))).comp hν_cont0
    exact (constPeriodicCLM.continuous.continuousAt.comp hwBar_cont0).add
      (continuousAt_id.smul (continuousAt_const.add
        (HC.subtypeL.continuous.continuousAt.comp hz_cont0)))
  have hYCurve_cont0 : ContinuousAt YCurve 0 :=
    (continuous_delayAvgMap hreg).continuousAt.comp (hω_cont0.prodMk hwCurve_cont0)
  let errOp : ℝ → (PC →L[ℝ] PC) := fun s ↦ secantErrPC hreg hf hHopf (ω₁ s) (ν s) (YCurve s) 0
  have hev_all : ∀ᶠ s : ℝ in 𝓝 0,
      ContDiffAt ℝ 1 ψ s ∧ H (s, ψ s) = 0 ∧ 0 < ω₁ s ∧ ν s ∈ I ∧ ‖errOp s‖ ≤ 1 / 2 := by
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, ContDiffAt ℝ 1 ψ s := hψ_c1_0.eventually (by decide)
    have h2 : ∀ᶠ s : ℝ in 𝓝 0, H (s, ψ s) = 0 := by
      filter_upwards [hcdf.eventually_apply_implicitFunction one_ne_zero hif₂] with s hs
      have hroot0 : H u₀ = 0 := desingularizedMap_root hreg hf hHopf
      change H (s, ψ s) = H u₀ at hs; rwa [hroot0] at hs
    have h3 : ∀ᶠ s : ℝ in 𝓝 0, 0 < ω₁ s :=
      hω_cont0.eventually (isOpen_Ioi.mem_nhds (by rw [hω₁0]; exact zero_lt_one))
    have h4 : ∀ᶠ s : ℝ in 𝓝 0, ν s ∈ I :=
      hν_cont0.eventually (hEq.isOpen_interval.mem_nhds (by rw [hν0]; exact hHopf.mem_interval))
    have h5 : ∀ᶠ s : ℝ in 𝓝 0, ‖errOp s‖ ≤ 1 / 2 := by
      let c₀ : PC := constPeriodic (wBar ν₀)
      let A₀ : PC := secantSlopeMap hf ((ν₀, c₀), 0)
      let G₀ : PC →L[ℝ] PC := delayAvgCLM m b hχ 1
      let M_E₂ : ℝ := ‖HC.subtypeL.comp
        ((complementLinearizedCLE hreg hHopf).symm.toContinuousLinearMap.comp projHC)‖ *
        ‖complementProjCLM‖
      have hA_lim : Tendsto (fun s : ℝ ↦
          ‖secantSlopeMap hf ((ν s, YCurve s), 0) - A₀‖) (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt (fun s : ℝ ↦ secantSlopeMap hf ((ν s, YCurve s), 0)) 0 :=
          (continuous_secantSlopeMap hf).continuousAt.comp
            ((hν_cont0.prodMk hYCurve_cont0).prodMk continuousAt_const)
        simpa [A₀, c₀, hν0, hYCurve0] using tendsto_iff_norm_sub_tendsto_zero.mp hc
      have hG_lim : Tendsto (fun s : ℝ ↦
          ‖delayAvgCLM m b hχ (ω₁ s) - G₀‖) (𝓝 0) (𝓝 0) :=
        ((tendsto_iff_norm_sub_tendsto_zero (E := PC →L[ℝ] PC)).mp
          ((continuousOn_delayAvgCLM hreg).continuousAt (isOpen_Ioi.mem_nhds zero_lt_one))).comp
            (show Tendsto ω₁ (𝓝 0) (𝓝 1) from hω₁0 ▸ hω_cont0.tendsto)
      let bound : ℝ → ℝ := fun s ↦
        M_E₂ * (‖secantSlopeMap hf ((ν s, YCurve s), 0) - A₀‖ *
          (‖delayAvgCLM m b hχ (ω₁ s) - G₀‖ + ‖G₀‖) +
          ‖A₀‖ * ‖delayAvgCLM m b hχ (ω₁ s) - G₀‖)
      have hbound_lim : Tendsto bound (𝓝 0) (𝓝 0) := by
        have ht : Tendsto bound (𝓝 0)
            (𝓝 (M_E₂ * ((0 : ℝ) * ((0 : ℝ) + ‖G₀‖) + ‖A₀‖ * (0 : ℝ)))) :=
          ((hA_lim.mul (hG_lim.add tendsto_const_nhds)).add
            (tendsto_const_nhds.mul hG_lim)).const_mul M_E₂
        simpa using ht
      refine (hbound_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
        fun s hs ↦ ?_
      have htri : ‖delayAvgCLM m b hχ (ω₁ s)‖ ≤ ‖delayAvgCLM m b hχ (ω₁ s) - G₀‖ + ‖G₀‖ := by
        simpa using norm_add_le (delayAvgCLM m b hχ (ω₁ s) - G₀) G₀
      have hmul_le := mul_le_mul_of_nonneg_left htri
        (norm_nonneg (secantSlopeMap hf ((ν s, YCurve s), 0) - A₀))
      exact ((norm_secantErrPC_zero_le hreg hf hHopf (ω₁ s) (ν s) (YCurve s)).trans
        (mul_le_mul_of_nonneg_left (add_le_add hmul_le le_rfl) (by positivity))).trans hs.le
    filter_upwards [h1, h2, h3, h4, h5] with s hs1 hs2 hs3 hs4 hs5
    exact ⟨hs1, hs2, hs3, hs4, hs5⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  have hIoo_ball : ∀ {s : ℝ}, s ∈ Ioo (-δ) δ → s ∈ Metric.ball (0 : ℝ) δ := fun {s} hs ↦ by
    rw [Real.ball_zero_eq_Ioo]; exact hs
  have hψ_on : ContDiffOn ℝ 1 ψ (Ioo (-δ) δ) :=
    fun s hs ↦ (hball s (hIoo_ball hs)).1.contDiffWithinAt
  refine ⟨δ, ω₁, ν, z, hδ_pos,
    (contDiff_fst.comp contDiff_fst).comp_contDiffOn hψ_on,
    (contDiff_snd.comp contDiff_fst).comp_contDiffOn hψ_on,
    contDiff_snd.comp_contDiffOn hψ_on, hω₁0, hν0, hz0, fun s hs ↦ ?_⟩
  obtain ⟨_, hHs, hωs, hνs, herrs⟩ := hball s (hIoo_ball hs)
  have hroot_s : periodicNonlinearMap m b hχ f hf (ω₁ s, ν s, wCurve s) = 0 := by
    by_cases hs0 : s = 0
    · subst hs0; ext θ
      rw [hwCurve0, periodicNonlinearMap_apply, ContinuousMap.zero_apply,
        delayAvgCLM_constPeriodic hreg, constPeriodic_apply, sub_eq_zero, hν0]
      exact hEq.fixedPoint_eq ν₀ hHopf.mem_interval
    · have hdes := desingularizedMap_of_ne_zero m b hχ f hf wBar hs0 (ω₁ s) (ν s) (z s)
      have hHs' : desingularizedMap m b hχ f hf wBar (s, ((ω₁ s, ν s), z s)) = 0 := hHs
      rw [hdes] at hHs'; simpa [wCurve, inv_eq_zero, hs0] using hHs'
  refine ⟨hωs, hνs, hroot_s, ?_⟩
  by_cases hs0 : s = 0
  · subst hs0; rw [hz0]; exact contDiff_const
  · exact contDiff_coe_of_renewalRoot_near_crit hreg hf hHopf hs0 hroot_s
      (by simpa [errOp, YCurve, wCurve, delayAvgMap_def] using herrs)

/-! ### 4. Frequency Rescaling (`ω₀ > 0 → 1`) and Main Theorem 4.1 -/

private theorem integral_Ioi_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω₀ : ℝ} (hω₀ : 0 < ω₀) (g : ℝ → E) :
    (∫ l in Ioi0, ω₀⁻¹ • g (l / ω₀)) = ∫ a in Ioi0, g a := by
  have hdiv : (fun l : ℝ ↦ ω₀⁻¹ • g (l / ω₀)) = fun l ↦ ω₀⁻¹ • g (ω₀⁻¹ * l) :=
    funext fun l ↦ by rw [div_eq_inv_mul]
  rw [hdiv, integral_smul, integral_comp_mul_left_Ioi g 0 (inv_pos.mpr hω₀), inv_inv, mul_zero,
    smul_smul, inv_mul_cancel₀ hω₀.ne', one_smul]

private theorem fertilityKernel_rescaled {m ω₀ : ℝ} {b : ℝ → ℝ} (l : ℝ) :
    fertilityKernel (m / ω₀) (fun a ↦ ω₀⁻¹ * b (a / ω₀)) l =
      ω₀⁻¹ * fertilityKernel m b (l / ω₀) := by
  simp only [fertilityKernel_apply]
  rw [show -(m / ω₀) * l = -m * (l / ω₀) by ring]; ring

private theorem ageWeightedKernel_rescaled {m ω₀ : ℝ} {b : ℝ → ℝ} (hω₀ : 0 < ω₀) (l : ℝ) :
    ageWeightedKernel (m / ω₀) (fun a ↦ ω₀⁻¹ * b (a / ω₀)) l =
      ageWeightedKernel m b (l / ω₀) := by
  rw [ageWeightedKernel_def, fertilityKernel_rescaled, ageWeightedKernel_def]
  field_simp [hω₀.ne']

/-- Time-rescaled `L^∞` fertility rate `a ↦ ω₀⁻¹ b(a / ω₀)` remains in `L^∞(0, ∞)`. -/
theorem memLp_rescaledFertility {b : ℝ → ℝ} {ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hb : MemLp b ⊤ halfLineMeasure) :
    MemLp (fun a ↦ ω₀⁻¹ * b (a / ω₀)) ⊤ halfLineMeasure := by
  let c : ℝ := ω₀⁻¹; have hc : 0 < c := inv_pos.mpr hω₀
  have hbe_int : IntegrableOn (fun x : ℝ ↦ b x * Real.exp (-x)) Ioi0 volume :=
    MemLp.integrable_mul hb (memLp_one_iff_integrable.mpr (integrableOn_exp_neg_Ioi 0))
  have hcomp_int : IntegrableOn (fun a ↦ b (c * a) * Real.exp (-(c * a))) Ioi0 volume :=
    (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ b x * Real.exp (-x)) 0 hc).mpr
      (by simpa using hbe_int)
  have hmeas : AEStronglyMeasurable (fun a : ℝ ↦ b (a / ω₀)) halfLineMeasure := by
    have hexp_c : Continuous (fun a : ℝ ↦ Real.exp (c * a)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    refine (hcomp_int.aestronglyMeasurable.mul hexp_c.aestronglyMeasurable).congr ?_
    refine Eventually.of_forall fun a ↦ ?_
    change b (c * a) * Real.exp (-(c * a)) * Real.exp (c * a) = b (a / ω₀)
    rw [div_eq_inv_mul, mul_assoc, ← Real.exp_add]; simp [c]
  let C : ℝ := (eLpNorm b ⊤ halfLineMeasure).toReal
  have hb_le : ∀ᵐ x ∂halfLineMeasure, |b x| ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := b) (μ := halfLineMeasure)] with x hx
    rw [← eLpNorm_exponent_top hb.aestronglyMeasurable] at hx
    simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.toReal_mono hb.eLpNorm_ne_top hx
  let g_exc : ℝ → ℝ := fun x ↦ max (|b x| - C) 0 * Real.exp (-x)
  have hg_ae0 : g_exc =ᵐ[halfLineMeasure] 0 :=
    hb_le.mono fun x hx ↦ by simp [g_exc, max_eq_right (sub_nonpos.mpr hx)]
  have hg_int : IntegrableOn g_exc Ioi0 volume :=
    (integrable_zero ℝ ℝ halfLineMeasure).congr hg_ae0.symm
  have hg_comp_int : IntegrableOn (fun a ↦ g_exc (c * a)) Ioi0 volume :=
    (integrableOn_Ioi_comp_mul_left_iff g_exc 0 hc).mpr (by simpa using hg_int)
  have hg_comp_int_zero : ∫ a in Ioi0, g_exc (c * a) = 0 := by
    rw [integral_comp_mul_left_Ioi g_exc 0 hc, mul_zero, ← halfLineMeasure_eq,
      integral_eq_zero_of_ae hg_ae0, smul_zero]
  have hg_comp_ae0 : (fun a ↦ g_exc (c * a)) =ᵐ[halfLineMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun _ ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) hg_comp_int).mp hg_comp_int_zero
  have hb_comp_le : ∀ᵐ a ∂halfLineMeasure, ‖b (a / ω₀)‖ ≤ C := by
    filter_upwards [hg_comp_ae0] with a ha
    dsimp only [g_exc, c, Pi.zero_apply] at ha
    have hmax0 : max (|b (ω₀⁻¹ * a)| - C) 0 = 0 :=
      (mul_eq_zero.mp ha).resolve_right (Real.exp_pos _).ne'
    have hle : |b (ω₀⁻¹ * a)| - C ≤ 0 := by
      simpa [hmax0] using le_max_left (|b (ω₀⁻¹ * a)| - C) 0
    rw [div_eq_inv_mul, Real.norm_eq_abs]; linarith
  exact (memLp_top_of_bound hmeas C hb_comp_le).const_mul ω₀⁻¹

/-- Preservation of Assumption 3.2 (`IsFertilityRegular`) under frequency rescaling
`ω₀ > 0 → 1`. -/
theorem isFertilityRegular_rescaled {m ω₀ : ℝ} {b : ℝ → ℝ} (hω₀ : 0 < ω₀)
    (hreg : IsFertilityRegular m b) :
    IsFertilityRegular (m / ω₀) (fun a ↦ ω₀⁻¹ * b (a / ω₀)) where
  integrable_kernel := by
    have heq : fertilityKernel (m / ω₀) (fun a ↦ ω₀⁻¹ * b (a / ω₀)) =
        fun l ↦ ω₀⁻¹ * fertilityKernel m b (ω₀⁻¹ * l) :=
      funext fun l ↦ by rw [fertilityKernel_rescaled, div_eq_inv_mul]
    rw [heq]
    exact (((integrableOn_Ioi_comp_mul_left_iff (fertilityKernel m b) 0
      (inv_pos.mpr hω₀)).mpr (by simpa using hreg.integrable_kernel)).const_mul ω₀⁻¹)
  integral_kernel_eq_one := by
    simp_rw [fertilityKernel_rescaled]
    exact (integral_Ioi_rescale hω₀ (fertilityKernel m b)).trans hreg.integral_kernel_eq_one
  rightContinuous_ageWeighted a ha := by
    change ContinuousWithinAt (fun l ↦ ageWeightedKernel (m / ω₀)
      (fun x ↦ ω₀⁻¹ * b (x / ω₀)) l) (Ici a) a
    rw [show (fun l ↦ ageWeightedKernel (m / ω₀) (fun x ↦ ω₀⁻¹ * b (x / ω₀)) l) =
        (ageWeightedKernel m b) ∘ (fun l : ℝ ↦ l / ω₀) from
      funext (ageWeightedKernel_rescaled hω₀)]
    exact (hreg.rightContinuous_ageWeighted (a / ω₀) (div_nonneg ha hω₀.le)).comp
      (f := fun l : ℝ ↦ l / ω₀) (continuous_id.div_const ω₀).continuousWithinAt
      (fun _ hl ↦ div_le_div_of_nonneg_right hl hω₀.le)
  bv_ageWeighted := by
    rw [isBoundedVariationHalfLine_iff]
    refine lt_of_le_of_lt (iSup₂_le fun a ha ↦ ?_)
      (isBoundedVariationHalfLine_iff.mp hreg.bv_ageWeighted)
    have heq : ageWeightedKernel (m / ω₀) (fun x ↦ ω₀⁻¹ * b (x / ω₀)) =
        (ageWeightedKernel m b) ∘ (fun l ↦ l / ω₀) :=
      funext (ageWeightedKernel_rescaled hω₀)
    have hmono : MonotoneOn (fun l : ℝ ↦ l / ω₀) (Icc 0 a) :=
      fun _ _ _ _ hxy ↦ div_le_div_of_nonneg_right hxy hω₀.le
    have himg : (fun l : ℝ ↦ l / ω₀) '' Icc 0 a = Icc 0 (a / ω₀) := by
      ext y; simp only [mem_image, mem_Icc]
      refine ⟨fun ⟨x, ⟨hx0, hxa⟩, hxy⟩ ↦ hxy ▸ ⟨div_nonneg hx0 hω₀.le,
        div_le_div_of_nonneg_right hxa hω₀.le⟩,
        fun ⟨hy0, hya⟩ ↦ ⟨ω₀ * y, ⟨mul_nonneg hω₀.le hy0, by rwa [← le_div_iff₀' hω₀]⟩,
          mul_div_cancel_left₀ y hω₀.ne'⟩⟩
    rw [pointwiseVariation_eq_eVariationOn_Icc, heq,
      eVariationOn.comp_eq_of_monotoneOn (ageWeightedKernel m b) _ hmono, himg,
      ← pointwiseVariation_eq_eVariationOn_Icc]
    exact le_biSup (pointwiseVariation (ageWeightedKernel m b)) (div_pos ha hω₀)

/-- Characteristic function identity under frequency rescaling:
`Δ_{m/ω₀, b'}(ν, z) = Δ_{m, b}(ν, ω₀ z)`. -/
theorem charFun_rescaled {m ω₀ : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {wBar : ℝ → ℝ}
    (hω₀ : 0 < ω₀) (ν : ℝ) (z : ℂ) :
    charFun (m / ω₀) (fun a ↦ ω₀⁻¹ * b (a / ω₀)) f wBar ν z =
      charFun m b f wBar ν ((ω₀ : ℂ) * z) := by
  rw [charFun_def, charFun_def]; congr 2
  let g : ℝ → ℂ := fun a ↦ (b a : ℂ) * Complex.exp (-(((m : ℂ) + (ω₀ : ℂ) * z) * (a : ℂ)))
  have hcongr : (fun l : ℝ ↦ (((ω₀⁻¹ * b (l / ω₀) : ℝ) : ℂ) *
      Complex.exp (-((((m / ω₀ : ℝ) : ℂ) + z) * (l : ℂ))))) =
      fun l ↦ ω₀⁻¹ • g (l / ω₀) := funext fun l ↦ by
    have hωC : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₀.ne'
    dsimp only [g]
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
    congr 2; push_cast; congr 1; field_simp [hωC]
  rw [hcongr]; exact integral_Ioi_rescale hω₀ g

/-- Preservation of Assumption 3.7 (`IsHopfBifurcationPoint`) under frequency rescaling from
`ω₀ > 0` to `1`. -/
theorem isHopfBifurcationPoint_rescaled {m ω₀ : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {wBar : ℝ → ℝ} {ν₀ : ℝ}
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ ω₀) :
    IsHopfBifurcationPoint (m / ω₀) (fun a ↦ ω₀⁻¹ * b (a / ω₀)) f I wBar ν₀ 1 := by
  have hω₀ := hHopf.omega_pos
  have hωC : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₀.ne'
  have hdiff_z : DifferentiableAt ℂ (charFun m b f wBar ν₀) ((ω₀ : ℂ) * Complex.I) := by
    by_contra hnd; exact hHopf.simple_root (deriv_zero_of_not_differentiableAt hnd)
  have hderiv_z : deriv (charFun (m / ω₀) (fun a ↦ ω₀⁻¹ * b (a / ω₀)) f wBar ν₀)
      (((1 : ℝ) : ℂ) * Complex.I) =
      deriv (charFun m b f wBar ν₀) ((ω₀ : ℂ) * Complex.I) * (ω₀ : ℂ) := by
    have heq : charFun (m / ω₀) (fun a ↦ ω₀⁻¹ * b (a / ω₀)) f wBar ν₀ =
        fun z : ℂ ↦ charFun m b f wBar ν₀ ((ω₀ : ℂ) * z) := funext (charFun_rescaled hω₀ ν₀)
    have hin : HasDerivAt (fun z : ℂ ↦ (ω₀ : ℂ) * z) (ω₀ : ℂ) (((1 : ℝ) : ℂ) * Complex.I) := by
      simpa using (hasDerivAt_id' (((1 : ℝ) : ℂ) * Complex.I)).const_mul (ω₀ : ℂ)
    have hd : HasDerivAt (fun z : ℂ ↦ charFun m b f wBar ν₀ ((ω₀ : ℂ) * z))
        (deriv (charFun m b f wBar ν₀) ((ω₀ : ℂ) * Complex.I) * (ω₀ : ℂ))
        (((1 : ℝ) : ℂ) * Complex.I) :=
      HasDerivAt.comp_of_eq (((1 : ℝ) : ℂ) * Complex.I) hdiff_z.hasDerivAt hin (by simp)
    rw [heq, hd.deriv]
  have hderiv_nu : deriv (fun ν : ℝ ↦
      charFun (m / ω₀) (fun a ↦ ω₀⁻¹ * b (a / ω₀)) f wBar ν (((1 : ℝ) : ℂ) * Complex.I)) ν₀ =
      deriv (fun ν : ℝ ↦ charFun m b f wBar ν ((ω₀ : ℂ) * Complex.I)) ν₀ := by
    congr 1; ext ν; rw [charFun_rescaled hω₀]; simp
  refine { mem_interval := hHopf.mem_interval
           omega_pos := zero_lt_one
           charFun_eq_zero := by rw [charFun_rescaled hω₀]; simpa using hHopf.charFun_eq_zero
           nonresonance := fun k hk ↦ by
             rw [charFun_rescaled hω₀]
             simpa [mul_left_comm, mul_assoc] using hHopf.nonresonance k hk
           simple_root := by rw [hderiv_z]; exact mul_ne_zero hHopf.simple_root hωC
           transversality := ?_ }
  rw [hderiv_nu, hderiv_z, star_mul']
  have hre : ((deriv (fun ν : ℝ ↦ charFun m b f wBar ν ((ω₀ : ℂ) * Complex.I)) ν₀) *
      (star (deriv (charFun m b f wBar ν₀) ((ω₀ : ℂ) * Complex.I)) * star (ω₀ : ℂ))).re =
      ω₀ * ((deriv (fun ν : ℝ ↦ charFun m b f wBar ν ((ω₀ : ℂ) * Complex.I)) ν₀) *
        star (deriv (charFun m b f wBar ν₀) ((ω₀ : ℂ) * Complex.I))).re := by
    rw [Complex.star_def, Complex.conj_ofReal, mul_comm _ (ω₀ : ℂ), ← mul_assoc,
      mul_comm _ (ω₀ : ℂ), mul_assoc, Complex.re_ofReal_mul]
  rw [hre]; exact mul_ne_zero hω₀.ne' hHopf.transversality

private theorem cosFourierCLM_constPeriodic (c : ℝ) : cosFourierCLM (constPeriodic c) = 0 := by
  rw [cosFourierCLM_apply]
  simp only [constPeriodic_apply, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_sin t)
    (Real.continuous_cos.intervalIntegrable _ _)]
  simp

/-- **Theorem 4.1** of Ducrot-Kang-Magal: existence of a `C¹` local Hopf
bifurcation branch `(ν(s), ω(s), u(s), v(s))` of nontrivial classical `(2π / ω(s))`-periodic PDE
solutions of `(1.1)` and global `C¹` abstract Cauchy solutions of `(2.1)` bifurcating from the
equilibrium `ū_{ν₀}` at `(ν₀, ω₀)`. -/
theorem hopf_bifurcation_gurtin_maccamy {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {wBar : ℝ → ℝ} {ν₀ ω₀ : ℝ}
    (hm : 0 < m) (hb : MemLp b ⊤ halfLineMeasure) (hf : ContDiff ℝ 2 f)
    (hreg : IsFertilityRegular m b) (hEq : IsEquilibriumBranch f I wBar)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ ω₀) :
    ∃ (δ : ℝ) (ν ω : ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) (v : ℝ → ℝ → StateSpaceZero),
      0 < δ ∧ (ContDiffOn ℝ 1 ν (Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 ω (Ioo (-δ) δ)) ∧
      (ν 0 = ν₀ ∧ ω 0 = ω₀) ∧
      (∀ s ∈ Ioo (-δ) δ, ν s ∈ I ∧ 0 < ω s ∧
        IsClassicalPeriodicSolution m b f (ν s) (2 * Real.pi / ω s) (u s) ∧
        ∃ hv : IsAbstractCauchySolution m b f (ν s) (v s),
          ∀ t, (TauCeti.W1p.value (ageSobolevEquivDomain.symm
            ⟨(v s t : StateSpace), hv.mem_domain t⟩) : ℝ → ℝ) =ᵐ[halfLineMeasure] u s t) ∧
      (∀ t, ∀ a ≥ 0, u 0 t a = equilibriumDensity m wBar ν₀ a) ∧
      (∀ s ∈ Ioo (-δ) δ, s ≠ 0 → ¬ ∃ c : ℝ, ∀ t, u s t 0 = c) ∧
      (0 < wBar ν₀ → ∀ s ∈ Ioo (-δ) δ, ∀ t a, 0 < u s t a) := by
  have hω₀ := hHopf.omega_pos
  let m' : ℝ := m / ω₀
  let b' : ℝ → ℝ := fun a ↦ ω₀⁻¹ * b (a / ω₀)
  have hm' : 0 < m' := div_pos hm hω₀
  have hb' : MemLp b' ⊤ halfLineMeasure := memLp_rescaledFertility hω₀ hb
  have hreg' : IsFertilityRegular m' b' := isFertilityRegular_rescaled hω₀ hreg
  have hHopf' := isHopfBifurcationPoint_rescaled hHopf
  obtain ⟨δ₁, ω₁, ν, z, hδ₁, hω₁_c1, hν_c1, hz_c1, hω₁0, hν0, hz0, hbranch⟩ :=
    hopf_bifurcation_normalized hm' hb' hf hreg' hEq hHopf'
  let ω : ℝ → ℝ := fun s ↦ ω₀ * ω₁ s
  let wCurve : ℝ → PC := fun s ↦ constPeriodic (wBar (ν s)) + s • (cosMode + (z s : PC))
  have hw_root : ∀ s ∈ Ioo (-δ₁) δ₁,
      periodicNonlinearMap m b hreg.integrable_kernel f hf (ω s, ν s, wCurve s) = 0 := by
    intro s hs
    have hdelay_eq : delayAvgCLM m b hreg.integrable_kernel (ω s) (wCurve s) =
        delayAvgCLM m' b' hreg'.integrable_kernel (ω₁ s) (wCurve s) := by
      ext θ; rw [delayAvgCLM_apply, delayAvgCLM_apply]
      have hcongr : (fun l : ℝ ↦ fertilityKernel m' b' l *
          wCurve s (θ - ((ω₁ s * l : ℝ) : Circ))) =
          fun l ↦ ω₀⁻¹ • (fertilityKernel m b (l / ω₀) *
            wCurve s (θ - ((ω s * (l / ω₀) : ℝ) : Circ))) := funext fun l ↦ by
        dsimp only [m', b', ω]
        rw [fertilityKernel_rescaled, smul_eq_mul,
          show (ω₀ * ω₁ s) * (l / ω₀) = ω₁ s * l by field_simp [hω₀.ne']]; ring
      change _ = ∫ l in Ioi0, _
      rw [hcongr]; exact (integral_Ioi_rescale hω₀ _).symm
    ext θ
    rw [periodicNonlinearMap_apply, hdelay_eq, ← periodicNonlinearMap_apply m' b'
      hreg'.integrable_kernel f hf, (hbranch s hs).2.2.1, ContinuousMap.zero_apply]
  let wSafe : ℝ → PC := fun s ↦ by
    classical exact if s ∈ Ioo (-δ₁) δ₁ then wCurve s else constPeriodic 0
  have hwSafe_c1 : ∀ s : ℝ, ContDiff ℝ 1 (fun r : ℝ ↦ wSafe s (r : Circ)) := fun s ↦ by
    classical
    dsimp only [wSafe]
    split_ifs with hs
    · have hcos_c1 : ContDiff ℝ 1 (fun r : ℝ ↦ cosMode (r : Circ)) := by
        simp_rw [cosMode_coe]; exact Real.contDiff_cos
      have hfun : (fun r : ℝ ↦ wCurve s (r : Circ)) =
          fun r : ℝ ↦ wBar (ν s) + s * (cosMode (r : Circ) + (z s : PC) (r : Circ)) :=
        funext fun r ↦ by
          simp only [wCurve, ContinuousMap.add_apply, constPeriodic_apply, ContinuousMap.smul_apply,
            smul_eq_mul, cosMode_coe]
      rw [hfun]
      exact contDiff_const.add (contDiff_const.mul (hcos_c1.add (hbranch s hs).2.2.2))
    · simp only [constPeriodic_apply]; exact contDiff_const
  let u : ℝ → ℝ → ℝ → ℝ := fun s ↦ renewalDensity m (ω s) (wSafe s)
  let v : ℝ → ℝ → StateSpaceZero := fun s ↦ renewalStateCurve (ω s) hm (hwSafe_c1 s)
  have hwSafe_eq : ∀ {s : ℝ}, s ∈ Ioo (-δ₁) δ₁ → wSafe s = wCurve s := fun {s} hs ↦ by
    classical simp only [wSafe, hs, ↓reduceIte]
  have hexists_δ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧
      (0 < wBar ν₀ → ∀ s ∈ Ioo (-δ) δ, ∀ θ : Circ, 0 < wCurve s θ) := by
    by_cases hw_pos : 0 < wBar ν₀
    · have h0_mem : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨by linarith, hδ₁⟩
      have hν_cont0 := hν_c1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0_mem)
      have hz_cont0 := hz_c1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0_mem)
      have hwBar_cont0 : ContinuousAt (wBar ∘ ν) 0 :=
        (hEq.contDiffOn_wBar.continuousOn.continuousAt
          (hEq.isOpen_interval.mem_nhds (hν0.symm ▸ hHopf.mem_interval))).comp hν_cont0
      have hw_cont0 : ContinuousAt wCurve 0 :=
        (constPeriodicCLM.continuous.continuousAt.comp hwBar_cont0).add
          (continuousAt_id.smul (continuousAt_const.add
            (HC.subtypeL.continuous.continuousAt.comp hz_cont0)))
      have hw0 : wCurve 0 = constPeriodic (wBar ν₀) := by simp [wCurve, hν0, hz0]
      have hev_pos : ∀ᶠ s : ℝ in 𝓝 0, ‖wCurve s - constPeriodic (wBar ν₀)‖ < wBar ν₀ / 2 := by
        have hlim : Tendsto (fun s ↦ ‖wCurve s - wCurve 0‖) (𝓝 0) (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hw_cont0
        rw [hw0] at hlim; exact hlim.eventually (gt_mem_nhds (half_pos hw_pos))
      obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp hev_pos
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min_le_left _ _, fun _ s hs θ ↦ ?_⟩
      have hs₂ : s ∈ Metric.ball (0 : ℝ) δ₂ := by
        rw [Real.ball_zero_eq_Ioo]
        exact ⟨(neg_le_neg (min_le_right δ₁ δ₂)).trans_lt hs.1,
          hs.2.trans_le (min_le_right δ₁ δ₂)⟩
      have hlt := (ContinuousMap.norm_coe_le_norm (wCurve s - constPeriodic (wBar ν₀)) θ).trans_lt
        (hball₂ s hs₂)
      simp only [ContinuousMap.sub_apply, constPeriodic_apply, Real.norm_eq_abs] at hlt
      linarith [(abs_lt.mp hlt).1]
    · exact ⟨δ₁, hδ₁, le_rfl, fun h ↦ absurd h hw_pos⟩
  obtain ⟨δ, hδ_pos, hδ_le, hpos_δ⟩ := hexists_δ
  have hsub : Ioo (-δ) δ ⊆ Ioo (-δ₁) δ₁ := Ioo_subset_Ioo (neg_le_neg hδ_le) hδ_le
  refine ⟨δ, ν, ω, u, v, hδ_pos, ⟨hν_c1.mono hsub, (contDiffOn_const.mul hω₁_c1).mono hsub⟩,
    ⟨hν0, by simp [ω, hω₁0]⟩, fun s hs ↦ ?_, fun t a _ ↦ ?_, fun s hs hs_ne ⟨c, hc⟩ ↦ ?_,
    fun hw_pos s hs t a ↦ ?_⟩
  · have hs₁ := hsub hs; have hωs : 0 < ω s := mul_pos hω₀ (hbranch s hs₁).1
    have hroot_safe : periodicNonlinearMap m b hreg.integrable_kernel f hf
        (ω s, ν s, wSafe s) = 0 := by rw [hwSafe_eq hs₁]; exact hw_root s hs₁
    refine ⟨(hbranch s hs₁).2.1, hωs,
      isClassicalPeriodicSolution_renewalDensity hm hreg hf hωs hroot_safe (hwSafe_c1 s),
      isAbstractCauchySolution_renewalStateCurve hm hreg hf hωs hroot_safe (hwSafe_c1 s),
      fun t ↦ value_renewalStateCurve_ae (ω s) hm (hwSafe_c1 s) t⟩
  · dsimp only [u]; rw [hwSafe_eq ⟨by linarith, hδ₁⟩]
    simp [wCurve, hν0, hz0, renewalDensity_apply, equilibriumDensity_apply]
  · have hs₁ := hsub hs; have hωs : 0 < ω s := mul_pos hω₀ (hbranch s hs₁).1
    have hw_const : wCurve s = constPeriodic c := by
      ext θ; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have ht := hc (r / ω s); dsimp only [u] at ht
      rw [hwSafe_eq hs₁, renewalDensity_apply, sub_zero, mul_zero, Real.exp_zero, mul_one,
        mul_div_cancel₀ r hωs.ne'] at ht
      simpa using ht
    have hcf := congrArg cosFourierCLM hw_const
    rw [cosFourierCLM_constPeriodic] at hcf
    simp only [wCurve, map_add, map_smul, cosFourierCLM_constPeriodic, cosFourierCLM_cosMode,
      (mem_harmonicComplement_iff.mp (z s).2).1, add_zero, zero_add, smul_eq_mul] at hcf
    exact mul_ne_zero hs_ne Real.pi_ne_zero hcf
  · dsimp only [u]; rw [hwSafe_eq (hsub hs), renewalDensity_apply]
    exact mul_pos (hpos_δ hw_pos s hs _) (Real.exp_pos _)

/-- Biological positivity corollary of Theorem 4.1 when the critical equilibrium birth rate
`w̄_{ν₀}` is strictly positive. -/
theorem hopf_bifurcation_gurtin_maccamy_pos {m : ℝ} {b : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {wBar : ℝ → ℝ} {ν₀ ω₀ : ℝ}
    (hm : 0 < m) (hb : MemLp b ⊤ halfLineMeasure) (hf : ContDiff ℝ 2 f)
    (hreg : IsFertilityRegular m b) (hEq : IsEquilibriumBranch f I wBar)
    (hHopf : IsHopfBifurcationPoint m b f I wBar ν₀ ω₀) (hw₀ : 0 < wBar ν₀) :
    ∃ (δ : ℝ) (ν ω : ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ),
      0 < δ ∧ ContDiffOn ℝ 1 ν (Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 ω (Ioo (-δ) δ) ∧
      ν 0 = ν₀ ∧ ω 0 = ω₀ ∧
      (∀ s ∈ Ioo (-δ) δ, ν s ∈ I ∧ 0 < ω s ∧
        IsClassicalPeriodicSolution m b f (ν s) (2 * Real.pi / ω s) (u s) ∧
        ∀ t a, 0 < u s t a) ∧
      (∀ t, ∀ a ≥ 0, u 0 t a = equilibriumDensity m wBar ν₀ a) ∧
      (∀ s ∈ Ioo (-δ) δ, s ≠ 0 → ¬ ∃ c : ℝ, ∀ t, u s t 0 = c) := by
  obtain ⟨δ, ν, ω, u, _, hδ, ⟨hν_c1, hω_c1⟩, ⟨hν0, hω0⟩, hsol, heq0, hnonconst, hpos⟩ :=
    hopf_bifurcation_gurtin_maccamy hm hb hf hreg hEq hHopf
  exact ⟨δ, ν, ω, u, hδ, hν_c1, hω_c1, hν0, hω0,
    fun s hs ↦ ⟨(hsol s hs).1, (hsol s hs).2.1, (hsol s hs).2.2.1, hpos hw₀ s hs⟩,
    heq0, hnonconst⟩

end Papers.arxiv_2105_07478
