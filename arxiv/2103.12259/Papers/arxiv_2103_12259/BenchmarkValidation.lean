module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Menon, Xiaoyu Song, "A stabilized
   computational nonlocal poromechanics model for dynamic analysis of saturated porous media",
   arXiv:2103.12259v1, https://arxiv.org/abs/2103.12259. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2103_12259.ConstitutiveModels
public import Papers.arxiv_2103_12259.NonlocalKinematics
public import Papers.arxiv_2103_12259.StabilizationParameters

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Loading Profiles, Shear Strain, and Joint Intended-Domain Witnesses

Formalizes in Lean under standard Lean axioms Sections 4.2–4.4 of Shashank Menon and Xiaoyu Song,
*A stabilized computational nonlocal poromechanics model for dynamic analysis of saturated porous
media* (`arXiv:2103.12259v1`):

- Equivalent shear strain `equivShearStrain` (identified with `Elasticity.vonMisesStrain` and
  Hooke-coupled to `equivShearStress`).
- Section 4.2.2 harmonic loading profile (`harmonicLoad`, `benchmarkHarmonicLoad`) and Section 4.3
  continuous half-sine strip-footing pulse load with exact impulse (`heavisideCutoff`,
  `stripPulseLoad`, `continuous_stripPulseLoad`, `integral_stripPulseLoad`).
- Benchmark physical parameter constants for Examples 1–3 and joint intended-domain witnesses
  (`example1_instantaneous_joint_benchmark`, `example1_harmonic_joint_benchmark`,
  `example2_joint_benchmark`, `example3_joint_continuum_camClay_witness`) linking Sections 2.1–2.3
  and Section 4.

## Main declarations

- **Shear strain & benchmark loads**: `equivShearStrain`, `equivShearStrain_eq_vonMisesStrain`,
  `equivShearStress_elasticEffectiveStress`, `harmonicLoad`, `benchmarkHarmonicLoad`,
  `benchmarkHarmonicLoad_periodic`, `benchmarkHarmonicLoad_bounds`, `heavisideCutoff`,
  `stripPulseLoad`, `continuous_stripPulseLoad`, `integral_stripPulseLoad`.
- **Joint intended-domain benchmark witnesses**: `example1_instantaneous_joint_benchmark`,
  `example1_harmonic_joint_benchmark`, `example2_joint_benchmark`,
  `example3_joint_continuum_camClay_witness`.

## Source correspondence

- Section 4.2 (`\label{Example_1}`, lines 726–803): `harmonicLoad`,
  `benchmarkHarmonicLoad`, Example 1 parameters, `example1_instantaneous_joint_benchmark`, and
  `example1_harmonic_joint_benchmark`.
- Section 4.3 (`\label{Example_2}`, lines 804–860): `heavisideCutoff`, `stripPulseLoad`,
  `continuous_stripPulseLoad`, `integral_stripPulseLoad`, Example 2 parameters, and
  `example2_joint_benchmark`.
- Section 4.4 (lines 862–972): `equivShearStrain`, Example 3 parameters, and
  `example3_joint_continuum_camClay_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_12259

open MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Sections 4.2–4.4: Equivalent Shear Strain and Benchmark Loading Profiles -/

/-- Equivalent shear strain $\varepsilon_s = \sqrt{\frac{2}{3}}\,\|\boldsymbol{\varepsilon} -
\frac{1}{3}\mathrm{tr}(\boldsymbol{\varepsilon})\boldsymbol{1}\|_{\mathrm{F}}$ used in Section 4.4
strain-localization contours. -/
def equivShearStrain (ε : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (2 / 3) * ‖ε - (1 / 3 : ℝ) • ε.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖

theorem equivShearStrain_def (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    equivShearStrain ε =
      Real.sqrt (2 / 3) * ‖ε - (1 / 3 : ℝ) • ε.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)‖ := rfl

/-- Identification of `equivShearStrain` with `Elasticity.vonMisesStrain` on `Fin 3`. -/
theorem equivShearStrain_eq_vonMisesStrain (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    equivShearStrain ε = Elasticity.vonMisesStrain ε := by
  have hdev : ε - (1 / 3 : ℝ) • ε.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Elasticity.deviatoric ε := by
    rw [Elasticity.deviatoric_def, Fintype.card_fin]; congr 1; norm_num
  have hcard : (((Fintype.card (Fin 3) : ℝ) - 1) / (Fintype.card (Fin 3) : ℝ)) = (2 / 3 : ℝ) := by
    rw [Fintype.card_fin]; norm_num
  rw [equivShearStrain_def, hdev, Elasticity.vonMisesStrain_def, hcard,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

theorem equivShearStrain_nonneg (ε : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ equivShearStrain ε :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

@[simp, grind =] theorem equivShearStrain_zero :
    equivShearStrain (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by simp [equivShearStrain_def]

@[simp, grind =] theorem equivShearStrain_smul_one (c : ℝ) :
    equivShearStrain (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
  rw [equivShearStrain_eq_vonMisesStrain, Elasticity.vonMisesStrain_def,
    Elasticity.deviatoric_smul, Elasticity.deviatoric_one, smul_zero, norm_zero]
  simp

@[simp, grind =] theorem equivShearStrain_one :
    equivShearStrain (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  simpa only [one_smul] using equivShearStrain_smul_one 1

theorem equivShearStrain_add_smul_one (ε : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    equivShearStrain (ε + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = equivShearStrain ε := by
  rw [equivShearStrain_eq_vonMisesStrain, equivShearStrain_eq_vonMisesStrain,
    Elasticity.vonMisesStrain_def, Elasticity.vonMisesStrain_def,
    Elasticity.deviatoric_add_smul_one]

theorem equivShearStrain_conj_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    equivShearStrain (Q * ε * Qᵀ) = equivShearStrain ε := by
  rw [equivShearStrain_eq_vonMisesStrain, equivShearStrain_eq_vonMisesStrain,
    Elasticity.vonMisesStrain_def, Elasticity.vonMisesStrain_def,
    Elasticity.deviatoric_conj_orthogonal hQ, Elasticity.frobenius_norm_conj_orthogonal hQ]

/-- Exact linear-elastic Hooke proportionality $q(\mathcal{C}^e : \boldsymbol{\varepsilon}^e) =
3 \mu^e \varepsilon_s(\boldsymbol{\varepsilon}^e)$ for symmetric elastic strain and
$\mu^e \ge 0$. -/
theorem equivShearStress_elasticEffectiveStress {Ke μe : ℝ} (hμe : 0 ≤ μe)
    {εe : Matrix (Fin 3) (Fin 3) ℝ} (hε : εe.IsSymm) :
    equivShearStress (elasticEffectiveStress Ke μe εe) = 3 * μe * equivShearStrain εe := by
  have hsym : (elasticEffectiveStress Ke μe εe).IsSymm := isSymm_elasticEffectiveStress Ke μe εe
  have hdev : Elasticity.deviatoric εe =
      εe - (1 / 3 : ℝ) • εe.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Elasticity.deviatoric_def, Fintype.card_fin]; congr 1; norm_num
  have hsqrt : (2 : ℝ) * Real.sqrt (3 / 2) = 3 * Real.sqrt (2 / 3) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hconst : Real.sqrt (3 / 2) * (2 * μe) = 3 * μe * Real.sqrt (2 / 3) := by
    calc Real.sqrt (3 / 2) * (2 * μe) = (2 * Real.sqrt (3 / 2)) * μe := by ring
      _ = (3 * Real.sqrt (2 / 3)) * μe := by rw [hsqrt]
      _ = 3 * μe * Real.sqrt (2 / 3) := by ring
  rw [equivShearStress_eq_of_isSymm hsym, deviatoric_elasticEffectiveStress Ke μe hε, norm_smul,
    Real.norm_of_nonneg (by linarith), equivShearStrain_def, ← hdev]
  calc Real.sqrt (3 / 2) * (2 * μe * ‖Elasticity.deviatoric εe‖)
      = (Real.sqrt (3 / 2) * (2 * μe)) * ‖Elasticity.deviatoric εe‖ := by ring
    _ = (3 * μe * Real.sqrt (2 / 3)) * ‖Elasticity.deviatoric εe‖ := by rw [hconst]
    _ = 3 * μe * (Real.sqrt (2 / 3) * ‖Elasticity.deviatoric εe‖) := by ring

/-- Section 4.2.2 sinusoidal harmonic load profile $f(t) = 160 [1 - \cos(\omega t)]$. -/
def harmonicLoad (ω t : ℝ) : ℝ := 160 * (1 - Real.cos (ω * t))

theorem harmonicLoad_def (ω t : ℝ) : harmonicLoad ω t = 160 * (1 - Real.cos (ω * t)) := rfl

@[simp, grind =] theorem harmonicLoad_zero (ω : ℝ) : harmonicLoad ω 0 = 0 := by
  simp [harmonicLoad_def]

theorem contDiff_harmonicLoad (ω : ℝ) : ContDiff ℝ ⊤ (harmonicLoad ω) := by
  unfold harmonicLoad
  exact contDiff_const.mul
    (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

theorem hasDerivAt_harmonicLoad (ω t : ℝ) :
    HasDerivAt (harmonicLoad ω) (160 * ω * Real.sin (ω * t)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hfun : HasDerivAt (fun s : ℝ ↦ 160 * (1 - Real.cos (ω * s)))
      (160 * (0 - -Real.sin (ω * t) * ω)) t :=
    ((hasDerivAt_const t 1).sub ((Real.hasDerivAt_cos _).comp t harg)).const_mul 160
  exact hfun.congr_deriv (by ring)

theorem harmonicLoad_bounds (ω t : ℝ) : 0 ≤ harmonicLoad ω t ∧ harmonicLoad ω t ≤ 320 := by
  rw [harmonicLoad_def]
  exact ⟨by linarith [Real.cos_le_one (ω * t)], by linarith [Real.neg_one_le_cos (ω * t)]⟩

/-- Benchmark harmonic load profile of Example 1 (Section 4.2.2) with $\omega = 20\pi$. -/
def benchmarkHarmonicLoad (t : ℝ) : ℝ := harmonicLoad (20 * Real.pi) t

theorem benchmarkHarmonicLoad_def (t : ℝ) :
    benchmarkHarmonicLoad t = harmonicLoad (20 * Real.pi) t := rfl

@[simp, grind =] theorem benchmarkHarmonicLoad_zero : benchmarkHarmonicLoad 0 = 0 :=
  harmonicLoad_zero (20 * Real.pi)

theorem contDiff_benchmarkHarmonicLoad : ContDiff ℝ ⊤ benchmarkHarmonicLoad :=
  contDiff_harmonicLoad (20 * Real.pi)

theorem hasDerivAt_benchmarkHarmonicLoad (t : ℝ) :
    HasDerivAt benchmarkHarmonicLoad (3200 * Real.pi * Real.sin (20 * Real.pi * t)) t :=
  (hasDerivAt_harmonicLoad (20 * Real.pi) t).congr_deriv (by ring)

theorem benchmarkHarmonicLoad_periodic (t : ℝ) :
    benchmarkHarmonicLoad (t + (1 / 10 : ℝ)) = benchmarkHarmonicLoad t := by
  rw [benchmarkHarmonicLoad_def, benchmarkHarmonicLoad_def, harmonicLoad_def, harmonicLoad_def]
  have harg : 20 * Real.pi * (t + (1 / 10 : ℝ)) = 20 * Real.pi * t + 2 * Real.pi := by ring
  rw [harg, Real.cos_add_two_pi]

theorem benchmarkHarmonicLoad_bounds (t : ℝ) :
    0 ≤ benchmarkHarmonicLoad t ∧ benchmarkHarmonicLoad t ≤ 320 :=
  harmonicLoad_bounds (20 * Real.pi) t

theorem benchmarkHarmonicLoad_peak : benchmarkHarmonicLoad (1 / 20 : ℝ) = 320 := by
  rw [benchmarkHarmonicLoad_def, harmonicLoad_def, show 20 * Real.pi * (1 / 20 : ℝ) = Real.pi by
    ring, Real.cos_pi]
  norm_num

/-- Cutoff function $\mathbb{H}(t_0, t)$ equal to $1$ for $t \le t_0$ and $0$ for $t > t_0$. -/
def heavisideCutoff (t₀ t : ℝ) : ℝ := if t ≤ t₀ then 1 else 0

theorem heavisideCutoff_def (t₀ t : ℝ) : heavisideCutoff t₀ t = if t ≤ t₀ then 1 else 0 := rfl

@[simp, grind =] theorem heavisideCutoff_of_le {t₀ t : ℝ} (ht : t ≤ t₀) :
    heavisideCutoff t₀ t = 1 := by simp [heavisideCutoff_def, ht]

@[simp, grind =] theorem heavisideCutoff_of_gt {t₀ t : ℝ} (ht : t₀ < t) :
    heavisideCutoff t₀ t = 0 := by simp [heavisideCutoff_def, not_le_of_gt ht]

theorem heavisideCutoff_nonneg (t₀ t : ℝ) : 0 ≤ heavisideCutoff t₀ t := by
  rw [heavisideCutoff_def]; split_ifs <;> norm_num

theorem heavisideCutoff_le_one (t₀ t : ℝ) : heavisideCutoff t₀ t ≤ 1 := by
  rw [heavisideCutoff_def]; split_ifs <;> norm_num

/-- Section 4.3 strip-footing half-sine pulse load
$f(t) = 2500 \sin(25\pi t) \mathbb{H}(0.04, t)$. -/
def stripPulseLoad (t : ℝ) : ℝ :=
  2500 * Real.sin (25 * Real.pi * t) * heavisideCutoff (1 / 25 : ℝ) t

theorem stripPulseLoad_def (t : ℝ) :
    stripPulseLoad t = 2500 * Real.sin (25 * Real.pi * t) * heavisideCutoff (1 / 25 : ℝ) t := rfl

theorem stripPulseLoad_of_le {t : ℝ} (ht : t ≤ 1 / 25) :
    stripPulseLoad t = 2500 * Real.sin (25 * Real.pi * t) := by
  rw [stripPulseLoad_def, heavisideCutoff_of_le ht, mul_one]

theorem stripPulseLoad_of_gt {t : ℝ} (ht : 1 / 25 < t) : stripPulseLoad t = 0 := by
  rw [stripPulseLoad_def, heavisideCutoff_of_gt ht, mul_zero]

@[simp, grind =] theorem stripPulseLoad_zero : stripPulseLoad 0 = 0 := by
  rw [stripPulseLoad_of_le (by norm_num), mul_zero, Real.sin_zero, mul_zero]

theorem stripPulseLoad_cutoff : stripPulseLoad (1 / 25 : ℝ) = 0 := by
  rw [stripPulseLoad_of_le le_rfl, show 25 * Real.pi * (1 / 25 : ℝ) = Real.pi by ring,
    Real.sin_pi, mul_zero]

/-- Continuity of `stripPulseLoad` on all of $\mathbb{R}$ (in particular across $t = 0.04$). -/
theorem continuous_stripPulseLoad : Continuous stripPulseLoad := by
  let g : ℝ → ℝ := fun t ↦ 2500 * Real.sin (25 * Real.pi * t)
  have hg_cont : Continuous g :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ (1 / 25 : ℝ) with hlt | rfl | hgt
  · exact hg_cont.continuousAt.congr
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun t ht ↦
        (stripPulseLoad_of_le (le_of_lt ht)).symm)
  · have hg0 : g (1 / 25 : ℝ) = 0 := by
      dsimp [g]; rw [show 25 * Real.pi * (1 / 25 : ℝ) = Real.pi by ring, Real.sin_pi, mul_zero]
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousAt_iff.mp hg_cont.continuousAt) ε hε
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    rw [stripPulseLoad_cutoff, dist_zero_right]
    by_cases hle : t ≤ 1 / 25
    · rw [stripPulseLoad_of_le hle]; simpa only [hg0, dist_zero_right] using hδ ht
    · rw [stripPulseLoad_of_gt (lt_of_not_ge hle), norm_zero]; exact hε
  · exact continuousAt_const.congr
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun t ht ↦
        (stripPulseLoad_of_gt ht).symm)

theorem stripPulseLoad_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ stripPulseLoad t := by
  by_cases hle : t ≤ 1 / 25
  · rw [stripPulseLoad_of_le hle]
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos]))
  · rw [stripPulseLoad_of_gt (lt_of_not_ge hle)]

theorem stripPulseLoad_le (t : ℝ) : stripPulseLoad t ≤ 2500 := by
  by_cases hle : t ≤ 1 / 25
  · rw [stripPulseLoad_of_le hle]; nlinarith [Real.sin_le_one (25 * Real.pi * t)]
  · rw [stripPulseLoad_of_gt (lt_of_not_ge hle)]; norm_num

theorem stripPulseLoad_peak : stripPulseLoad (1 / 50 : ℝ) = 2500 := by
  rw [stripPulseLoad_of_le (by norm_num),
    show 25 * Real.pi * (1 / 50 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]

/-- Exact total impulse $\int_0^{1/5} f(t)\,\mathrm{d}t = \frac{200}{\pi}$ of `stripPulseLoad`. -/
theorem integral_stripPulseLoad :
    ∫ t in (0 : ℝ)..(1 / 5 : ℝ), stripPulseLoad t = 200 / Real.pi := by
  have hint1 : IntervalIntegrable stripPulseLoad (volume : Measure ℝ) 0 (1 / 25 : ℝ) :=
    continuous_stripPulseLoad.intervalIntegrable (0 : ℝ) (1 / 25 : ℝ)
  have hint2 : IntervalIntegrable stripPulseLoad (volume : Measure ℝ) (1 / 25 : ℝ) (1 / 5 : ℝ) :=
    continuous_stripPulseLoad.intervalIntegrable (1 / 25 : ℝ) (1 / 5 : ℝ)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have htail : ∫ t in (1 / 25 : ℝ)..(1 / 5 : ℝ), stripPulseLoad t = 0 := by
    have heq : Set.EqOn stripPulseLoad (fun _ ↦ (0 : ℝ))
        (Set.uIcc (1 / 25 : ℝ) (1 / 5 : ℝ)) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (1 / 25 : ℝ) ≤ 1 / 5)] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact stripPulseLoad_cutoff
      · exact stripPulseLoad_of_gt hlt
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hhead : ∫ t in (0 : ℝ)..(1 / 25 : ℝ), stripPulseLoad t = 200 / Real.pi := by
    have heq : Set.EqOn stripPulseLoad (fun t ↦ 2500 * Real.sin (25 * Real.pi * t))
        (Set.uIcc (0 : ℝ) (1 / 25 : ℝ)) := fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 25)] at ht
      exact stripPulseLoad_of_le ht.2
    let F : ℝ → ℝ := fun t ↦ -(100 / Real.pi) * Real.cos (25 * Real.pi * t)
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 25 : ℝ),
        HasDerivAt F (2500 * Real.sin (25 * Real.pi * t)) t := fun t _ ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ 25 * Real.pi * s) (25 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (25 * Real.pi)
      have hcos := ((Real.hasDerivAt_cos _).comp t harg).const_mul (-(100 / Real.pi))
      refine hcos.congr_deriv ?_
      field_simp [Real.pi_ne_zero]; ring
    have hcont : IntervalIntegrable (fun t ↦ 2500 * Real.sin (25 * Real.pi * t))
        (volume : Measure ℝ) (0 : ℝ) (1 / 25 : ℝ) :=
      (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
    dsimp [F]
    rw [show 25 * Real.pi * (1 / 25 : ℝ) = Real.pi by ring, mul_zero,
      Real.cos_pi, Real.cos_zero]
    ring
  rw [hhead, htail, add_zero]

/-! ### Section 4: Physical Benchmark Parameter Constants & Joint Witnesses -/

/-- Example 1 (instantaneous load) solid skeleton bulk modulus $K = 2.1 \times 10^5$ kPa. -/
def ex1InstBulkModulus : ℝ := 2.1e5
/-- Example 1 (instantaneous load) solid skeleton shear modulus $\mu_s = 9.8 \times 10^4$ kPa. -/
def ex1InstShearModulus : ℝ := 9.8e4
/-- Example 1 (instantaneous load) intrinsic solid density $\rho_s = 1884$ kg/m$^3$. -/
def ex1InstSolidDensity : ℝ := 1884
/-- Example 1 (instantaneous load) initial porosity $\phi_0 = 0.48$. -/
def ex1InstPorosity : ℝ := 0.48
/-- Example 1 (instantaneous load) fluid bulk modulus $K_w = 2.2 \times 10^6$ kPa. -/
def ex1InstFluidBulkModulus : ℝ := 2.2e6
/-- Example 1 (instantaneous load) intrinsic water density $\rho_w = 1000$ kg/m$^3$. -/
def ex1InstFluidDensity : ℝ := 1000
/-- Example 1 (instantaneous load) hydraulic conductivity $k_w = 3.55 \times 10^{-5}$ m/s. -/
def ex1InstHydrCond : ℝ := 3.55e-5
/-- Example 1 (instantaneous load) uniform grid spacing $\Delta x = 0.04$ m. -/
def ex1InstSpacing : ℝ := 0.04
/-- Example 1 (instantaneous load) peridynamic horizon $\delta = 2.05 \Delta x$. -/
def ex1InstHorizon : ℝ := 2.05 * ex1InstSpacing

/-- Examples 1 (harmonic) and 2 solid skeleton bulk modulus $K = 1.22 \times 10^4$ kPa. -/
def ex1HarmEx2BulkModulus : ℝ := 1.22e4
/-- Examples 1 (harmonic) and 2 solid skeleton shear modulus $\mu_s = 5.62 \times 10^3$ kPa. -/
def ex1HarmEx2ShearModulus : ℝ := 5.62e3
/-- Examples 1 (harmonic) and 2 intrinsic solid density $\rho_s = 2000$ kg/m$^3$. -/
def ex1HarmEx2SolidDensity : ℝ := 2000
/-- Examples 1 (harmonic) and 2 initial porosity $\phi_0 = 0.33$. -/
def ex1HarmEx2Porosity : ℝ := 0.33
/-- Examples 1 (harmonic) and 2 fluid bulk modulus $K_w = 2.2 \times 10^6$ kPa. -/
def ex1HarmEx2FluidBulkModulus : ℝ := 2.2e6
/-- Examples 1 (harmonic) and 2 intrinsic water density $\rho_w = 1000$ kg/m$^3$. -/
def ex1HarmEx2FluidDensity : ℝ := 1000
/-- Examples 1 (harmonic) and 2 hydraulic conductivity $k_w = 10^{-2}$ m/s. -/
def ex1HarmEx2HydrCond : ℝ := 1e-2
/-- Example 1 (harmonic load) uniform grid spacing $\Delta x = 0.04$ m. -/
def ex1HarmSpacing : ℝ := 0.04
/-- Example 1 (harmonic load) peridynamic horizon $\delta = 2.05 \Delta x$. -/
def ex1HarmHorizon : ℝ := 2.05 * ex1HarmSpacing
/-- Example 2 (strip footing) uniform grid spacing $\Delta x = 0.05$ m. -/
def ex2Spacing : ℝ := 0.05
/-- Example 2 (strip footing) peridynamic horizon $\delta = 2.05 \Delta x$. -/
def ex2Horizon : ℝ := 2.05 * ex2Spacing

/-- Example 3 (strain localization) intrinsic solid density $\rho_s = 2000$ kg/m$^3$. -/
def ex3SolidDensity : ℝ := 2000
/-- Example 3 (strain localization) intrinsic water density $\rho_w = 1000$ kg/m$^3$. -/
def ex3FluidDensity : ℝ := 1000
/-- Example 3 (strain localization) initial porosity $\phi_0 = 0.3$. -/
def ex3Porosity : ℝ := 0.3
/-- Example 3 (strain localization) solid skeleton bulk modulus $K = 2.5 \times 10^4$ kPa. -/
def ex3BulkModulus : ℝ := 2.5e4
/-- Example 3 (strain localization) solid skeleton shear modulus $\mu_s = 1.154 \times 10^4$ kPa. -/
def ex3ShearModulus : ℝ := 1.154e4
/-- Example 3 initial preconsolidation pressure $p_{c0} = -250$ kPa. -/
def ex3InitPreconsolidation : ℝ := -250
/-- Example 3 initial isotropic effective stress tensor $-100\,\boldsymbol{1}$ kPa. -/
def ex3InitEffectiveStress : Matrix (Fin 3) (Fin 3) ℝ := (-100 : ℝ) • 1
/-- Example 3 Modified Cam-Clay swelling index $\kappa = 0.03$. -/
def ex3SwellingIndex : ℝ := 0.03
/-- Example 3 Modified Cam-Clay compression index $\lambda = 0.10$. -/
def ex3CompressionIndex : ℝ := 0.10
/-- Example 3 Modified Cam-Clay critical state line slope $M = 1.0$. -/
def ex3CriticalStateSlope : ℝ := 1
/-- Example 3 (strain localization) fluid bulk modulus $K_w = 2.0 \times 10^5$ kPa. -/
def ex3FluidBulkModulus : ℝ := 2.0e5
/-- Example 3 (strain localization) hydraulic conductivity $k_w = 3 \times 10^{-5}$ m/s. -/
def ex3HydrCond : ℝ := 3e-5
/-- Example 3 (coarse discretization) uniform grid spacing $\Delta x = 0.3$ m. -/
def ex3Spacing : ℝ := 0.3
/-- Example 3 (coarse discretization) peridynamic horizon $\delta = 2.05 \Delta x$. -/
def ex3Horizon : ℝ := 2.05 * ex3Spacing
/-- Example 3 stabilization parameter $G = 0.025$. -/
def ex3StabParam : ℝ := 0.025

/-- Joint continuum intended-domain benchmark theorem for Example 1 (instantaneous load). -/
theorem example1_instantaneous_joint_benchmark :
    let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let δ := ex1InstHorizon
    let C := micromodulus3D ex1InstBulkModulus δ
    let Kp := microConductivity3D ex1InstHydrCond δ
    0 < mixtureDensity ex1InstSolidDensity ex1InstFluidDensity ex1InstPorosity ∧
      (shapeTensor ω δ).PosDef ∧ IsUnit (shapeTensor ω δ).det ∧ 0 < influenceMoment ω δ ∧
      0 < C ∧ 0 < Kp ∧
      (∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ,
        0 < proportionalBeta 1 C ω δ ξ ∧ 0 < proportionalLambda 1 Kp ω δ ξ) ∧
      (∀ ε : Matrix (Fin 3) (Fin 3) ℝ, ε.IsSymm → ε ≠ 0 →
        0 < ⟪elasticEffectiveStress ex1InstBulkModulus ex1InstShearModulus ε, ε⟫_ℝ) := by
  intro ω δ C Kp
  have hδ : 0 < δ := by dsimp [δ, ex1InstHorizon, ex1InstSpacing]; norm_num
  have hω_cont : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ) := continuousOn_const
  have hω_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, 0 < ω ξ := fun _ _ ↦ zero_lt_one
  have hω₀ : 0 < influenceMoment ω δ := influenceMoment_pos hδ hω_cont hω_pos
  have hC : 0 < C := micromodulus3D_pos (by dsimp [ex1InstBulkModulus]; norm_num) hδ
  have hKp : 0 < Kp := microConductivity3D_pos (by dsimp [ex1InstHydrCond]; norm_num) hδ
  refine ⟨mixtureDensity_pos (by dsimp [ex1InstSolidDensity]; norm_num)
      (by dsimp [ex1InstFluidDensity]; norm_num)
      ⟨by dsimp [ex1InstPorosity]; norm_num, by dsimp [ex1InstPorosity]; norm_num⟩,
    posDef_shapeTensor hδ hω_cont hω_pos, isUnit_det_shapeTensor hδ hω_cont hω_pos, hω₀, hC, hKp,
    fun _ _ ↦ ⟨proportionalBeta_pos zero_lt_one hC hω₀ zero_lt_one,
      proportionalLambda_pos zero_lt_one hKp hω₀ zero_lt_one⟩,
    fun ε hε hne ↦ frobenius_inner_elasticEffectiveStress_pos
      (by dsimp [ex1InstBulkModulus]; norm_num) (by dsimp [ex1InstShearModulus]; norm_num) hε hne⟩

/-- Joint continuum intended-domain benchmark theorem for Example 1 (sinusoidal harmonic load,
Section 4.2.2): verifies positive mixture density, invertible positive-definite shape tensor,
positive 3D micromodulus and micro-conductivity, two-phase stabilization positivity, strict
positive definiteness of the elastic correspondence law, and harmonic load smoothness/bounds. -/
theorem example1_harmonic_joint_benchmark :
    let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let δ := ex1HarmHorizon
    let C := micromodulus3D ex1HarmEx2BulkModulus δ
    let Kp := microConductivity3D ex1HarmEx2HydrCond δ
    0 < mixtureDensity ex1HarmEx2SolidDensity ex1HarmEx2FluidDensity ex1HarmEx2Porosity ∧
      (shapeTensor ω δ).PosDef ∧ IsUnit (shapeTensor ω δ).det ∧ 0 < C ∧ 0 < Kp ∧
      (∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ,
        0 < proportionalBeta 1 C ω δ ξ ∧ 0 < proportionalLambda 1 Kp ω δ ξ) ∧
      (∀ ε : Matrix (Fin 3) (Fin 3) ℝ, ε.IsSymm → ε ≠ 0 →
        0 < ⟪elasticEffectiveStress ex1HarmEx2BulkModulus ex1HarmEx2ShearModulus ε, ε⟫_ℝ) ∧
      (ContDiff ℝ ⊤ benchmarkHarmonicLoad ∧
        ∀ t : ℝ, 0 ≤ benchmarkHarmonicLoad t ∧ benchmarkHarmonicLoad t ≤ 320) := by
  intro ω δ C Kp
  have hδ : 0 < δ := by dsimp [δ, ex1HarmHorizon, ex1HarmSpacing]; norm_num
  have hω_cont : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ) := continuousOn_const
  have hω_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, 0 < ω ξ := fun _ _ ↦ zero_lt_one
  have hω₀ : 0 < influenceMoment ω δ := influenceMoment_pos hδ hω_cont hω_pos
  have hC : 0 < C := micromodulus3D_pos (by dsimp [ex1HarmEx2BulkModulus]; norm_num) hδ
  have hKp : 0 < Kp := microConductivity3D_pos (by dsimp [ex1HarmEx2HydrCond]; norm_num) hδ
  refine ⟨mixtureDensity_pos (by dsimp [ex1HarmEx2SolidDensity]; norm_num)
      (by dsimp [ex1HarmEx2FluidDensity]; norm_num)
      ⟨by dsimp [ex1HarmEx2Porosity]; norm_num, by dsimp [ex1HarmEx2Porosity]; norm_num⟩,
    posDef_shapeTensor hδ hω_cont hω_pos, isUnit_det_shapeTensor hδ hω_cont hω_pos, hC, hKp,
    fun _ _ ↦ ⟨proportionalBeta_pos zero_lt_one hC hω₀ zero_lt_one,
      proportionalLambda_pos zero_lt_one hKp hω₀ zero_lt_one⟩,
    fun ε hε hne ↦ frobenius_inner_elasticEffectiveStress_pos
      (by dsimp [ex1HarmEx2BulkModulus]; norm_num)
      (by dsimp [ex1HarmEx2ShearModulus]; norm_num) hε hne,
    contDiff_benchmarkHarmonicLoad, benchmarkHarmonicLoad_bounds⟩

/-- Joint continuum intended-domain benchmark theorem for Example 2 (strip footing). -/
theorem example2_joint_benchmark :
    let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let δ := ex2Horizon
    let C := micromodulus3D ex1HarmEx2BulkModulus δ
    let Kp := microConductivity3D ex1HarmEx2HydrCond δ
    0 < mixtureDensity ex1HarmEx2SolidDensity ex1HarmEx2FluidDensity ex1HarmEx2Porosity ∧
      (shapeTensor ω δ).PosDef ∧ IsUnit (shapeTensor ω δ).det ∧ 0 < C ∧ 0 < Kp ∧
      (∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ,
        0 < proportionalBeta 0.05 C ω δ ξ ∧ 0 < proportionalLambda 0.05 Kp ω δ ξ) ∧
      (∀ ε : Matrix (Fin 3) (Fin 3) ℝ, ε.IsSymm → ε ≠ 0 →
        0 < ⟪elasticEffectiveStress ex1HarmEx2BulkModulus ex1HarmEx2ShearModulus ε, ε⟫_ℝ) ∧
      (Continuous stripPulseLoad ∧
        ∫ t in (0 : ℝ)..(1 / 5 : ℝ), stripPulseLoad t = 200 / Real.pi) := by
  intro ω δ C Kp
  have hδ : 0 < δ := by dsimp [δ, ex2Horizon, ex2Spacing]; norm_num
  have hω_cont : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ) := continuousOn_const
  have hω_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, 0 < ω ξ := fun _ _ ↦ zero_lt_one
  have hω₀ : 0 < influenceMoment ω δ := influenceMoment_pos hδ hω_cont hω_pos
  have hC : 0 < C := micromodulus3D_pos (by dsimp [ex1HarmEx2BulkModulus]; norm_num) hδ
  have hKp : 0 < Kp := microConductivity3D_pos (by dsimp [ex1HarmEx2HydrCond]; norm_num) hδ
  refine ⟨mixtureDensity_pos (by dsimp [ex1HarmEx2SolidDensity]; norm_num)
      (by dsimp [ex1HarmEx2FluidDensity]; norm_num)
      ⟨by dsimp [ex1HarmEx2Porosity]; norm_num, by dsimp [ex1HarmEx2Porosity]; norm_num⟩,
    posDef_shapeTensor hδ hω_cont hω_pos, isUnit_det_shapeTensor hδ hω_cont hω_pos, hC, hKp,
    fun _ _ ↦ ⟨proportionalBeta_pos (by norm_num) hC hω₀ zero_lt_one,
      proportionalLambda_pos (by norm_num) hKp hω₀ zero_lt_one⟩,
    fun ε hε hne ↦ frobenius_inner_elasticEffectiveStress_pos
      (by dsimp [ex1HarmEx2BulkModulus]; norm_num)
      (by dsimp [ex1HarmEx2ShearModulus]; norm_num) hε hne,
    continuous_stripPulseLoad, integral_stripPulseLoad⟩

/-- Comprehensive joint intended-domain witness theorem for Example 3 on
`EuclideanSpace ℝ (Fin 3)` and `Matrix (Fin 3) (Fin 3) ℝ`, connecting Sections 2.1, 2.2, 2.3, and 4:
mixture density `1700 > 0`, invertible positive-definite shape tensor, positive 3D micromodulus and
micro-conductivity, elimination of all nonzero continuous solid and fluid zero-energy modes, and an
initial isotropic stress inside the convex Cam-Clay domain on the overconsolidated dilative side. -/
theorem example3_joint_continuum_camClay_witness :
    let ω : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let δ := ex3Horizon
    let C := micromodulus3D ex3BulkModulus δ
    let Kp := microConductivity3D ex3HydrCond δ
    let β := proportionalBeta ex3StabParam C ω δ
    let lam := proportionalLambda ex3StabParam Kp ω δ
    let σBar₀ : Matrix (Fin 3) (Fin 3) ℝ := (-100 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (mixtureDensity 2000 1000 (3 / 10) = 1700 ∧
        0 < mixtureDensity ex3SolidDensity ex3FluidDensity ex3Porosity) ∧
      ((shapeTensor ω δ).PosDef ∧ IsUnit (shapeTensor ω δ).det ∧ 0 < influenceMoment ω δ) ∧
      (0 < C ∧ 0 < Kp ∧
        (∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, 0 < β ξ ∧ 0 < lam ξ) ∧
        (∀ dY : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
          ContinuousOn dY (closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ) →
          nonlocalDefGrad ω δ dY = 0 →
          (∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, dY ξ ≠ 0) →
          0 < solidStabEnergy ω δ β dY) ∧
        (∀ dΦ : EuclideanSpace ℝ (Fin 3) → ℝ,
          ContinuousOn dΦ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ) →
          nonlocalPressGrad ω δ dΦ = 0 →
          (∃ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, dΦ ξ ≠ 0) →
          0 < fluidStabDissipation ω δ lam dΦ)) ∧
      (σBar₀.IsSymm ∧ effectiveMeanStress σBar₀ = -100 ∧ equivShearStress σBar₀ = 0 ∧
        camClayYieldTensor σBar₀ 1 (-250) = -15000 ∧ camClayYieldTensor σBar₀ 1 (-250) < 0 ∧
        -250 / 2 < effectiveMeanStress σBar₀ ∧
        (∀ γDot : ℝ, 0 < γDot →
          0 < (camClayPlasticStrainRate γDot σBar₀ ex3CriticalStateSlope
            ex3InitPreconsolidation).trace ∧
          0 < preconsolidationRate ex3InitPreconsolidation ex3CompressionIndex ex3SwellingIndex
            (camClayPlasticStrainRate γDot σBar₀ ex3CriticalStateSlope
              ex3InitPreconsolidation))) := by
  intro ω δ C Kp β lam σBar₀
  have hδ : 0 < δ := by dsimp [δ, ex3Horizon, ex3Spacing]; norm_num
  have hω_cont : ContinuousOn ω (closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ) := continuousOn_const
  have hω_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, 0 < ω ξ := fun _ _ ↦ zero_lt_one
  have hω₀ : 0 < influenceMoment ω δ := influenceMoment_pos hδ hω_cont hω_pos
  have hG : 0 < ex3StabParam := by dsimp [ex3StabParam]; norm_num
  have hC : 0 < C := micromodulus3D_pos (by dsimp [ex3BulkModulus]; norm_num) hδ
  have hKp : 0 < Kp := microConductivity3D_pos (by dsimp [ex3HydrCond]; norm_num) hδ
  have hβ_cont : ContinuousOn β (closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ) := by
    change ContinuousOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦
      (ex3StabParam * C / influenceMoment ω δ) * 1) (closedBall 0 δ)
    exact continuousOn_const
  have hlam_cont : ContinuousOn lam (closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ) := by
    change ContinuousOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦
      (ex3StabParam * Kp / influenceMoment ω δ) * 1) (closedBall 0 δ)
    exact continuousOn_const
  have hβ_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, 0 < β ξ := fun _ _ ↦
    proportionalBeta_pos hG hC hω₀ zero_lt_one
  have hlam_pos : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, 0 < lam ξ := fun _ _ ↦
    proportionalLambda_pos hG hKp hω₀ zero_lt_one
  have hmix_eq : mixtureDensity 2000 1000 (3 / 10) = 1700 := by
    rw [mixtureDensity_def]; norm_num
  have hmix_pos : 0 < mixtureDensity ex3SolidDensity ex3FluidDensity ex3Porosity := by
    rw [mixtureDensity_def, ex3SolidDensity, ex3FluidDensity, ex3Porosity]; norm_num
  have hσ_symm : σBar₀.IsSymm := Matrix.isSymm_one.smul (-100 : ℝ)
  have hp_val : effectiveMeanStress σBar₀ = -100 := effectiveMeanStress_smul_one (-100)
  have hq_val : equivShearStress σBar₀ = 0 := equivShearStress_smul_one (-100)
  have hy_val : camClayYieldTensor σBar₀ 1 (-250) = -15000 := by
    rw [camClayYieldTensor_smul_one]; norm_num
  refine ⟨⟨hmix_eq, hmix_pos⟩,
    ⟨posDef_shapeTensor hδ hω_cont hω_pos, isUnit_det_shapeTensor hδ hω_cont hω_pos, hω₀⟩,
    ⟨hC, hKp, fun ξ hξ ↦ ⟨hβ_pos ξ hξ, hlam_pos ξ hξ⟩,
      fun dY hdY_cont hzem hne ↦ solidStabEnergy_pos_of_zeroEnergyMode hβ_cont hβ_pos hdY_cont
        hzem hne,
      fun dΦ hdΦ_cont hzem hne ↦ fluidStabDissipation_pos_of_zeroEnergyMode hlam_cont hlam_pos
        hdΦ_cont hzem hne⟩,
    ⟨hσ_symm, hp_val, hq_val, hy_val, by linarith, by linarith, fun γDot hγ ↦ ?_⟩⟩
  exact camClay_overconsolidated_dilative_regime
    (by dsimp [ex3InitPreconsolidation]; norm_num)
    (by dsimp [ex3InitPreconsolidation]; linarith [hp_val])
    hγ (by dsimp [ex3SwellingIndex, ex3CompressionIndex]; norm_num)

end Papers.arxiv_2103_12259

end
