module

/- Source paper attribution (adapted work):
   Title: On self-gravitating polytropic elastic balls
   Author: Simone Calogero
   Source: https://arxiv.org/abs/2104.11126 (arXiv:2104.11126; DOI 10.1007/s00023-022-01205-w)
   Copyright: Copyright (c) 2021 Simone Calogero (retained under license)
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
   Adapted work: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original author is implied. -/

public import Papers.arxiv_2104_11126.Constitutive
public import Papers.arxiv_2104_11126.Defs
public import Papers.arxiv_2104_11126.DynamicalEquiv
public import Papers.arxiv_2104_11126.PolytropicBase
public import Papers.arxiv_2104_11126.PolytropicODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Static Self-Gravitating Elastic Balls: General Theory, Regularity, and Truncation

Formalization of Section 2.6 (`\label{remstatic}`, lines 1210–1325) of Simone Calogero,
*On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`), together with the bridge
between the general static elastic equilibrium system `\eqref{staticsystem}` and the polytropic
radial ODE `\eqref{deltastat}` in `PolytropicODE.lean`.

## Main declarations

* **Static equilibrium equations and polytropic bridge**:
  `IsGeneralStaticEq`, `isSelfGravitatingBall_static_iff`, `IsStaticElasticSol`,
  `IsStronglyRegularStaticElasticSol`, `IsMaximalStaticElasticSol`,
  `isGeneralStaticEq_iff_isStaticElasticSol`, `aHat_poly`, `bHat_poly`, `bHat_poly_mul_sub`,
  `isStaticElasticSol_poly_iff`, `isStronglyRegularStaticElasticSol_poly_iff`,
  `isMaximalStaticElasticSol_poly_iff`.
* **Center regularity, monotonicity, and shear sign (Lemma `\label{propostatic}` (i)–(iii))**:
  `IsStaticElasticSol.stronglyRegular_and_secondDeriv`,
  `IsStaticElasticSol.deriv_abs_le_mul_on_Ioo`, `IsStaticElasticSol.contDiffOn_two`,
  `IsStaticElasticSol.lt_avgDensityStatic_and_deriv_neg`, `IsStaticElasticSol.pRad_le_pTan`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Papers.arxiv_2104_11126

/-! ### 1. Static Equilibrium Equations and Polytropic ODE Bridge -/

section StaticEquations

private lemma isOpen_posProd : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  isOpen_Ioi.prod isOpen_Ioi

private lemma diffAt_uncurry_pos {f : ℝ → ℝ → ℝ} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    DifferentiableAt ℝ (Function.uncurry f) (δ, η) :=
  (hf.differentiableOn (by positivity) (δ, η) ⟨hδ, hη⟩).differentiableAt
    (isOpen_posProd.mem_nhds ⟨hδ, hη⟩)

private lemma hasDerivAt_uncurry_comp {f : ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {t a b : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (g₁ t, g₂ t))
    (h₁ : HasDerivAt g₁ a t) (h₂ : HasDerivAt g₂ b t) :
    HasDerivAt (fun s ↦ f (g₁ s) (g₂ s))
      (a * partialDelta f (g₁ t) (g₂ t) + b * partialEta f (g₁ t) (g₂ t)) t := by
  have hcur : HasDerivAt (fun s ↦ (g₁ s, g₂ s)) (a, b) t := h₁.prodMk h₂
  have hfd := hf.hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (g₁ s, g₂ s)) t hcur
  refine hfd.congr_deriv ?_
  have hv : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialDelta_eq_fderiv hf, ← partialEta_eq_fderiv hf]

private lemma uniqueDiffOn_staticInterval {R : WithTop ℝ} : UniqueDiffOn ℝ (staticInterval R) := by
  cases R with
  | top => simpa using uniqueDiffOn_Ici (0 : ℝ)
  | coe R₀ => simpa using uniqueDiffOn_Ico (0 : ℝ) R₀

private lemma exists_pos_lt_of_pos_withTop {R : WithTop ℝ} (hR : 0 < R) :
    ∃ r₀ > (0 : ℝ), (r₀ : WithTop ℝ) < R := by
  cases R with
  | top => exact ⟨1, zero_lt_one, WithTop.coe_lt_top 1⟩
  | coe R₀ =>
    have hR₀ : (0 : ℝ) < R₀ := by exact_mod_cast hR
    exact ⟨R₀ / 2, half_pos hR₀, WithTop.coe_lt_coe.mpr (half_lt_self hR₀)⟩

private lemma tendsto_nhdsGT_zero_of_continuousOn_Icc {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ContinuousOn f (Set.Icc 0 a)) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  have hnhds : 𝓝[Set.Ioo 0 a] (0 : ℝ) = 𝓝[>] 0 := by
    rw [← Set.Ioi_inter_Iio, Set.inter_comm,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds ha))]
  exact ((hf 0 ⟨le_rfl, ha.le⟩).tendsto.mono_left
    (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)).mono_left hnhds.ge

/-- General static self-gravitating equilibrium equation `\label{generalstatic}`
(`Polytropic_prestressed12.tex`, line 1215) on `(0, R)`. -/
def IsGeneralStaticEq (G R : ℝ) (rho pRad pTan : ℝ → ℝ) : Prop :=
  ∀ r ∈ Set.Ioo 0 R,
    deriv pRad r = (2 / r) * (pTan r - pRad r) -
      G * rho r * (4 * Real.pi * ∫ s in (0 : ℝ)..r, rho s * s ^ 2) / r ^ 2

/-- Defining equation for `IsGeneralStaticEq`. -/
theorem isGeneralStaticEq_def (G R : ℝ) (rho pRad pTan : ℝ → ℝ) :
    IsGeneralStaticEq G R rho pRad pTan ↔
      ∀ r ∈ Set.Ioo 0 R,
        deriv pRad r = (2 / r) * (pTan r - pRad r) -
          G * rho r * (4 * Real.pi * ∫ s in (0 : ℝ)..r, rho s * s ^ 2) / r ^ 2 := Iff.rfl

/-- Time-independent fields with zero velocity and constant radius `R` satisfy
`IsSelfGravitatingBall` on `[0, T]` (`T > 0`) iff they satisfy `IsGeneralStaticEq`
(`Polytropic_prestressed12.tex`, lines 1213–1216). -/
theorem isSelfGravitatingBall_static_iff {G T R : ℝ} (hT : 0 < T) (rho pRad pTan : ℝ → ℝ) :
    IsSelfGravitatingBall G T (fun _ ↦ R) (fun _ r ↦ rho r) (fun _ r ↦ pRad r)
        (fun _ r ↦ pTan r) (fun _ _ ↦ 0) ↔ IsGeneralStaticEq G R rho pRad pTan := by
  have hdw : ∀ (c : ℝ) {t : ℝ}, t ∈ Set.Icc 0 T → derivWithin (fun _ : ℝ ↦ c) (Set.Icc 0 T) t = 0 :=
    fun c _ ht ↦ (hasDerivWithinAt_const _ (Set.Icc 0 T) c).derivWithin (uniqueDiffOn_Icc hT _ ht)
  rw [isSelfGravitatingBall_def, isBallMotionEq_def, isGeneralStaticEq_def]
  refine ⟨fun h r hr ↦ ?_, fun h t ht r hr ↦ ?_⟩
  · have h0 := (h 0 ⟨le_rfl, hT.le⟩ r hr).2
    simp only [hdw 0 ⟨le_rfl, hT.le⟩, deriv_const, mul_zero, add_zero, newtonianForce_def,
      enclosedMass_def] at h0
    linarith [show rho r * (-G * (4 * Real.pi * ∫ s in (0 : ℝ)..r, rho s * s ^ 2) / r ^ 2) =
      -(G * rho r * (4 * Real.pi * ∫ s in (0 : ℝ)..r, rho s * s ^ 2) / r ^ 2) by ring]
  · refine ⟨by simp [hdw (rho r) ht, deriv_const], ?_⟩
    have hr_eq := h r hr
    simp only [hdw 0 ht, deriv_const, mul_zero, add_zero, newtonianForce_def, enclosedMass_def]
    linarith [show rho r * (-G * (4 * Real.pi * ∫ s in (0 : ℝ)..r, rho s * s ^ 2) / r ^ 2) =
      -(G * rho r * (4 * Real.pi * ∫ s in (0 : ℝ)..r, rho s * s ^ 2) / r ^ 2) by ring]

/-- Regular solution `δ` of the general static elastic equilibrium ODE `\label{staticsystem}`
(`Polytropic_prestressed12.tex`, lines 1222–1238) on `[0, R)`. -/
def IsStaticElasticSol (G K : ℝ) (pRadHat pTanHat : ℝ → ℝ → ℝ) (R : WithTop ℝ) (δ : ℝ → ℝ) :
    Prop :=
  0 < R ∧ ContinuousOn δ (staticInterval R) ∧ ContDiffOn ℝ 1 δ (staticIntervalOpen R) ∧
  (∀ r ∈ staticInterval R, 0 < δ r) ∧
  ∀ r ∈ staticIntervalOpen R,
    aHat pRadHat (δ r) (avgDensityStatic δ r) * deriv δ r =
      (bHat pRadHat pTanHat (δ r) (avgDensityStatic δ r) / r) * (avgDensityStatic δ r - δ r) -
        (4 * Real.pi * G / 3) * K ^ 2 * r * avgDensityStatic δ r * δ r

/-- Defining equation for `IsStaticElasticSol`. -/
theorem isStaticElasticSol_def (G K : ℝ) (pRadHat pTanHat : ℝ → ℝ → ℝ) (R : WithTop ℝ)
    (δ : ℝ → ℝ) :
    IsStaticElasticSol G K pRadHat pTanHat R δ ↔
      0 < R ∧ ContinuousOn δ (staticInterval R) ∧ ContDiffOn ℝ 1 δ (staticIntervalOpen R) ∧
      (∀ r ∈ staticInterval R, 0 < δ r) ∧
      ∀ r ∈ staticIntervalOpen R,
        aHat pRadHat (δ r) (avgDensityStatic δ r) * deriv δ r =
          (bHat pRadHat pTanHat (δ r) (avgDensityStatic δ r) / r) * (avgDensityStatic δ r - δ r) -
            (4 * Real.pi * G / 3) * K ^ 2 * r * avgDensityStatic δ r * δ r := Iff.rfl

/-- Strongly regular solution of `\label{staticsystem}` on `[0, R)` (`δ ∈ C¹([0, R))` with
`lim_{r → 0⁺} δ'(r) = 0`, line 1238). -/
def IsStronglyRegularStaticElasticSol (G K : ℝ) (pRadHat pTanHat : ℝ → ℝ → ℝ) (R : WithTop ℝ)
    (δ : ℝ → ℝ) : Prop :=
  IsStaticElasticSol G K pRadHat pTanHat R δ ∧ ContDiffOn ℝ 1 δ (staticInterval R) ∧
  Tendsto (deriv δ) (𝓝[>] 0) (𝓝 0)

/-- Defining equation for `IsStronglyRegularStaticElasticSol`. -/
theorem isStronglyRegularStaticElasticSol_def (G K : ℝ) (pRadHat pTanHat : ℝ → ℝ → ℝ)
    (R : WithTop ℝ) (δ : ℝ → ℝ) :
    IsStronglyRegularStaticElasticSol G K pRadHat pTanHat R δ ↔
      IsStaticElasticSol G K pRadHat pTanHat R δ ∧ ContDiffOn ℝ 1 δ (staticInterval R) ∧
      Tendsto (deriv δ) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Maximal strongly regular solution of `\label{staticsystem}` with central value `δc` on
`[0, R_max)`. -/
def IsMaximalStaticElasticSol (G K : ℝ) (pRadHat pTanHat : ℝ → ℝ → ℝ) (δc : ℝ)
    (R_max : WithTop ℝ) (δ : ℝ → ℝ) : Prop :=
  IsStronglyRegularStaticElasticSol G K pRadHat pTanHat R_max δ ∧ δ 0 = δc ∧
  ∀ (R' : WithTop ℝ) (δ' : ℝ → ℝ),
    IsStaticElasticSol G K pRadHat pTanHat R' δ' → δ' 0 = δc →
      R' ≤ R_max ∧ Set.EqOn δ' δ (staticInterval R')

/-- Defining equation for `IsMaximalStaticElasticSol`. -/
theorem isMaximalStaticElasticSol_def (G K : ℝ) (pRadHat pTanHat : ℝ → ℝ → ℝ) (δc : ℝ)
    (R_max : WithTop ℝ) (δ : ℝ → ℝ) :
    IsMaximalStaticElasticSol G K pRadHat pTanHat δc R_max δ ↔
      IsStronglyRegularStaticElasticSol G K pRadHat pTanHat R_max δ ∧ δ 0 = δc ∧
      ∀ (R' : WithTop ℝ) (δ' : ℝ → ℝ),
        IsStaticElasticSol G K pRadHat pTanHat R' δ' → δ' 0 = δc →
          R' ≤ R_max ∧ Set.EqOn δ' δ (staticInterval R') := Iff.rfl

/-- Positivity of `δ 0` for a regular static elastic solution. -/
theorem IsStaticElasticSol.pos_zero {G K : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ} {R : WithTop ℝ}
    {δ : ℝ → ℝ} (h : IsStaticElasticSol G K pRadHat pTanHat R δ) : 0 < δ 0 :=
  h.2.2.2.1 0 (zero_mem_staticInterval h.1)

/-- Positivity of `avgDensityStatic δ` on `staticInterval R` for a regular static solution. -/
theorem IsStaticElasticSol.avgDensityStatic_pos {G K : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    {R : WithTop ℝ} {δ : ℝ → ℝ} (h : IsStaticElasticSol G K pRadHat pTanHat R δ)
    {r : ℝ} (hr : r ∈ staticInterval R) : 0 < avgDensityStatic δ r :=
  Papers.arxiv_2104_11126.avgDensityStatic_pos h.2.1 h.2.2.2.1 hr

/-- Continuity of `avgDensityStatic δ` on `staticInterval R` for a regular static solution. -/
theorem IsStaticElasticSol.continuousOn_avgDensityStatic {G K : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    {R : WithTop ℝ} {δ : ℝ → ℝ} (h : IsStaticElasticSol G K pRadHat pTanHat R δ) :
    ContinuousOn (avgDensityStatic δ) (staticInterval R) :=
  Papers.arxiv_2104_11126.continuousOn_avgDensityStatic h.2.1

/-- Radial derivative of `avgDensityStatic δ` on `staticIntervalOpen R`. -/
theorem IsStaticElasticSol.hasDerivAt_avgDensityStatic {G K : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    {R : WithTop ℝ} {δ : ℝ → ℝ} (h : IsStaticElasticSol G K pRadHat pTanHat R δ)
    {r : ℝ} (hr : r ∈ staticIntervalOpen R) :
    HasDerivAt (avgDensityStatic δ) (-(3 / r) * (avgDensityStatic δ r - δ r)) r :=
  Papers.arxiv_2104_11126.hasDerivAt_avgDensityStatic h.2.1 hr

/-- Differentiability of `δ` at interior points of `staticIntervalOpen R`. -/
theorem IsStaticElasticSol.differentiableAt_open {G K : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    {R : WithTop ℝ} {δ : ℝ → ℝ} (h : IsStaticElasticSol G K pRadHat pTanHat R δ)
    {r : ℝ} (hr : r ∈ staticIntervalOpen R) : DifferentiableAt ℝ δ r :=
  (h.2.2.1.differentiableOn one_ne_zero r hr).differentiableAt
    ((isOpen_staticIntervalOpen R).mem_nhds hr)

/-- Restricting a regular static elastic solution to a smaller positive radius `R' ≤ R`. -/
theorem IsStaticElasticSol.mono {G K : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ} {R R' : WithTop ℝ}
    {δ : ℝ → ℝ} (h : IsStaticElasticSol G K pRadHat pTanHat R δ) (hR' : 0 < R') (hle : R' ≤ R) :
    IsStaticElasticSol G K pRadHat pTanHat R' δ :=
  ⟨hR', h.2.1.mono (staticInterval_mono hle),
    h.2.2.1.mono (fun _ hr ↦ ⟨hr.1, lt_of_lt_of_le hr.2 hle⟩),
    fun _ hr ↦ h.2.2.2.1 _ (staticInterval_mono hle hr),
    fun _ hr ↦ h.2.2.2.2 _ ⟨hr.1, lt_of_lt_of_le hr.2 hle⟩⟩

/-- Congruence of `IsStaticElasticSol` for functions agreeing on `staticInterval R`. -/
theorem IsStaticElasticSol.congr {G K : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ} {R : WithTop ℝ}
    {δ δ' : ℝ → ℝ} (h : IsStaticElasticSol G K pRadHat pTanHat R δ)
    (heq : Set.EqOn δ' δ (staticInterval R)) :
    IsStaticElasticSol G K pRadHat pTanHat R δ' := by
  have heqO := heq.mono (staticIntervalOpen_subset_staticInterval R)
  have hη := avgDensityStatic_congr heq
  refine ⟨h.1, h.2.1.congr heq, h.2.2.1.congr heqO,
    fun r hr ↦ by rw [heq hr]; exact h.2.2.2.1 r hr, fun r hr ↦ ?_⟩
  have hrm := staticIntervalOpen_subset_staticInterval R hr
  have hev : δ' =ᶠ[𝓝 r] δ :=
    eventually_of_mem ((isOpen_staticIntervalOpen R).mem_nhds hr) fun _ hs ↦ heqO hs
  have hd : deriv δ' r = deriv δ r := hev.deriv_eq
  rw [heq hrm, hη hrm, hd]
  exact h.2.2.2.2 r hr

/-- Equivalence between `\label{generalstatic}` and `\label{staticsystem}` for an elastic
constitutive function on `[0, R)` (`Polytropic_prestressed12.tex`, lines 1221–1226). -/
theorem isGeneralStaticEq_iff_isStaticElasticSol {G K P κ ν R : ℝ}
    {pRadHat pTanHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRadHat pTanHat) (hR : 0 < R)
    (hcont : ContinuousOn δ (Set.Ico 0 R)) (hc1 : ContDiffOn ℝ 1 δ (Set.Ioo 0 R))
    (hpos : ∀ r ∈ Set.Ico 0 R, 0 < δ r) :
    IsGeneralStaticEq G R (fun r ↦ K * δ r)
        (fun r ↦ P + pRadHat (δ r) (avgDensityStatic δ r))
        (fun r ↦ P + pTanHat (δ r) (avgDensityStatic δ r)) ↔
      IsStaticElasticSol G K pRadHat pTanHat R δ := by
  have hcont' : ContinuousOn δ (staticInterval (R : WithTop ℝ)) := by simpa using hcont
  have hc1' : ContDiffOn ℝ 1 δ (staticIntervalOpen (R : WithTop ℝ)) := by simpa using hc1
  have hpos' : ∀ r ∈ staticInterval (R : WithTop ℝ), 0 < δ r := by simpa using hpos
  rw [isGeneralStaticEq_def, isStaticElasticSol_def]
  have hpt : ∀ r ∈ Set.Ioo 0 R,
      (deriv (fun s ↦ P + pRadHat (δ s) (avgDensityStatic δ s)) r =
        (2 / r) * ((P + pTanHat (δ r) (avgDensityStatic δ r)) -
          (P + pRadHat (δ r) (avgDensityStatic δ r))) -
        G * (K * δ r) * (4 * Real.pi * ∫ s in (0 : ℝ)..r, (K * δ s) * s ^ 2) / r ^ 2) ↔
      (aHat pRadHat (δ r) (avgDensityStatic δ r) * deriv δ r =
        (bHat pRadHat pTanHat (δ r) (avgDensityStatic δ r) / r) * (avgDensityStatic δ r - δ r) -
          (4 * Real.pi * G / 3) * K ^ 2 * r * avgDensityStatic δ r * δ r) := fun r hr ↦ by
    have hrO : r ∈ staticIntervalOpen (R : WithTop ℝ) := by simpa using hr
    have hrM := staticIntervalOpen_subset_staticInterval _ hrO
    have hδp : 0 < δ r := hpos' r hrM
    have hηp : 0 < avgDensityStatic δ r := avgDensityStatic_pos hcont' hpos' hrM
    have hδd : DifferentiableAt ℝ δ r :=
      (hc1.differentiableOn one_ne_zero r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)
    have hdp : deriv (fun s ↦ P + pRadHat (δ s) (avgDensityStatic δ s)) r =
        aHat pRadHat (δ r) (avgDensityStatic δ r) * deriv δ r -
          3 * partialEta pRadHat (δ r) (avgDensityStatic δ r) *
            ((avgDensityStatic δ r - δ r) / r) := by
      have hd := (hasDerivAt_uncurry_comp
        (diffAt_uncurry_pos (by norm_num) hel.contDiffOn_pRad hδp hηp)
        hδd.hasDerivAt (hasDerivAt_avgDensityStatic hcont' hrO)).const_add P
      rw [hd.deriv, aHat_def]; ring
    have hgrav : G * (K * δ r) * (4 * Real.pi * ∫ s in (0 : ℝ)..r, (K * δ s) * s ^ 2) / r ^ 2 =
        (4 * Real.pi * G / 3) * K ^ 2 * r * avgDensityStatic δ r * δ r := by
      have hint : (∫ s in (0 : ℝ)..r, (K * δ s) * s ^ 2) = K * ∫ s in (0 : ℝ)..r, δ s * s ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hint, avgDensityStatic_of_pos δ hr.1]; field_simp [hr.1.ne']
    have hshear : (2 / r) * ((P + pTanHat (δ r) (avgDensityStatic δ r)) -
          (P + pRadHat (δ r) (avgDensityStatic δ r))) +
        3 * partialEta pRadHat (δ r) (avgDensityStatic δ r) * ((avgDensityStatic δ r - δ r) / r) =
        (bHat pRadHat pTanHat (δ r) (avgDensityStatic δ r) / r) * (avgDensityStatic δ r - δ r) := by
      by_cases hEq : δ r = avgDensityStatic δ r
      · rw [hEq, bHat_diag, hel.pRad_diag_eq_pTan hηp]; simp
      · rw [bHat_of_ne hEq]
        have hne : avgDensityStatic δ r - δ r ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
        field_simp [hr.1.ne', hne]; ring
    rw [hdp, hgrav]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨fun h ↦ ⟨WithTop.coe_lt_coe.mpr hR, hcont', hc1', hpos', fun r hr ↦
      (hpt r (by simpa using hr)).1 (h r (by simpa using hr))⟩,
    fun h r hr ↦ (hpt r hr).2 (h.2.2.2.2 r (by simpa using hr))⟩

/-- Explicit wave-speed coefficient `\widehat{a}` for the polytropic model. -/
theorem aHat_poly {κ ν γ β δ η : ℝ} (hβ : β ≠ 0) (hδ : 0 < δ) (hη : 0 < η) :
    aHat (polyPRad κ ν γ β) δ η =
      3 * κ * ((1 - ν) / (1 + ν)) * (δ / η) ^ (β - 1) * η ^ (γ - 1) := by
  rw [aHat_def, partialDelta_polyPRad hβ hδ hη]

private lemma hasDerivAt_polyPRad_eta {κ ν γ β δ η : ℝ} (h : polyAdmissible ν γ β)
    (hδ : 0 < δ) (hη : 0 < η) :
    HasDerivAt (polyPRad κ ν γ β δ)
      (κ * (3 * (γ - β) * (1 - ν) / (β * (1 + ν)) * (δ / η) ^ β -
        3 * γ * (1 - ν) / (β * (1 + ν)) + 1) * η ^ (γ - 1)) η := by
  have h1ν : 1 + ν ≠ 0 := by linarith [h.1]
  have h1mν : 1 - ν ≠ 0 := by linarith [h.2.1]
  have hγ := h.2.2.1.ne'; have hβ := h.2.2.2.1; have hηne := hη.ne'
  have hypos : 0 < δ / η := div_pos hδ hη
  have hy : HasDerivAt (fun t ↦ δ / t) (-(δ / η ^ 2)) η := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hηne).const_mul δ
  have hder := ((((hy.rpow_const (Or.inl hypos.ne') (p := β)).sub_const
    (polyBoundaryShear ν γ β ^ β)).fun_mul (Real.hasDerivAt_rpow_const (Or.inl hηne) (p := γ)))
    |>.const_mul (3 * (1 - ν) / (β * (1 + ν))) |>.sub_const (1 / γ)).const_mul κ
  refine (hder.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp [polyPRad_def, mul_assoc])).congr_deriv ?_
  have hy_mul : (δ / η) ^ (β - 1) * (δ / η) = (δ / η) ^ β := by
    rw [← Real.rpow_add_one hypos.ne', sub_add_cancel]
  have hη_mul : η ^ (γ - 1) * η = η ^ γ := by rw [← Real.rpow_add_one hηne, sub_add_cancel]
  have hterm1 : -(δ / η ^ 2) * β * (δ / η) ^ (β - 1) * η ^ γ =
      -β * (δ / η) ^ β * η ^ (γ - 1) := by rw [← hη_mul, ← hy_mul]; field_simp [hηne]
  rw [hterm1, polyBoundaryShear_rpow_eq h]; field_simp [h1ν, h1mν, hγ, hβ, hηne]; ring

/-- Explicit shear coefficient `\widehat{b}` for the polytropic model off the diagonal
(`\label{abpol}`, `Polytropic_prestressed12.tex`, line 1710). -/
theorem bHat_poly {κ ν γ β δ η : ℝ} (h : polyAdmissible ν γ β) (hδ : 0 < δ) (hη : 0 < η)
    (hne : δ ≠ η) :
    bHat (polyPRad κ ν γ β) (polyPTan κ ν γ β) δ η =
      9 * κ * ((1 - ν) / (1 + ν)) * (β - γ) * (1 - δ / η)⁻¹ * polyB β (δ / η) * η ^ (γ - 1) := by
  have h1ν : 1 + ν ≠ 0 := by linarith [h.1]
  have hβ := h.2.2.2.1; have hηne := hη.ne'; have hypos : 0 < δ / η := div_pos hδ hη
  have hyne : δ / η ≠ 1 := fun heq ↦ hne ((div_eq_one_iff_eq hηne).mp heq)
  have h1sub : 1 - δ / η ≠ 0 := sub_ne_zero.mpr (Ne.symm hyne)
  rw [bHat_of_ne hne, mul_div_assoc, polyPTan_sub_polyPRad_div hη (Ne.symm hne),
    partialEta_eq_of_hasDerivAt (hasDerivAt_polyPRad_eta (κ := κ) h hδ hη), polyQ_def,
    ite_eq_right hyne]
  by_cases h1 : β = 1
  · subst h1; rw [ite_eq_left rfl, polyB_def, ite_eq_left rfl, Real.rpow_one]
    field_simp [h1ν, h1sub]; ring
  · have hm : β - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [ite_eq_right h1, polyB_def, ite_eq_right h1, Real.rpow_add hypos, Real.rpow_one]
    field_simp [h1ν, hβ, hm, h1sub]; ring

/-- Product identity `bHat(δ, η) * (η - δ)` for the polytropic model, valid for all `δ, η > 0`
including the diagonal `δ = η`. -/
theorem bHat_poly_mul_sub {κ ν γ β δ η : ℝ} (h : polyAdmissible ν γ β) (hδ : 0 < δ) (hη : 0 < η) :
    bHat (polyPRad κ ν γ β) (polyPTan κ ν γ β) δ η * (η - δ) =
      9 * κ * ((1 - ν) / (1 + ν)) * (β - γ) * polyB β (δ / η) * η ^ γ := by
  by_cases hEq : δ = η
  · subst hEq; simp [div_self hδ.ne']
  · have hηne := hη.ne'
    have h1sub : 1 - δ / η ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hEq ((div_eq_one_iff_eq hηne).mp heq.symm)
    have hη_mul : η ^ (γ - 1) * η = η ^ γ := by rw [← Real.rpow_add_one hηne, sub_add_cancel]
    rw [bHat_poly h hδ hη hEq, ← hη_mul]
    have : η - δ = η * (1 - δ / η) := by field_simp [hηne]
    rw [this]; field_simp [h1sub]

/-- Equivalence between `IsStaticElasticSol` for the polytropic constitutive function and
`IsPolyRadialSol` with `α = 0` and `θ = polyTheta G K κ ν`. -/
theorem isStaticElasticSol_poly_iff {G K κ ν γ β : ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hκ : 0 < κ) (h : polyAdmissible ν γ β) :
    IsStaticElasticSol G K (polyPRad κ ν γ β) (polyPTan κ ν γ β) R δ ↔
      IsPolyRadialSol γ β (polyTheta G K κ ν) 0 R δ := by
  have h1ν : 0 < 1 + ν := by linarith [h.1]
  have h1mν : 0 < 1 - ν := by linarith [h.2.1]
  have hβ := h.2.2.2.1
  rw [isStaticElasticSol_def, isPolyRadialSol_def]
  have hode : ∀ {r : ℝ}, ContinuousOn δ (staticInterval R) →
      ContDiffOn ℝ 1 δ (staticIntervalOpen R) → (∀ s ∈ staticInterval R, 0 < δ s) →
      r ∈ staticIntervalOpen R →
      ((aHat (polyPRad κ ν γ β) (δ r) (avgDensityStatic δ r) * deriv δ r =
        (bHat (polyPRad κ ν γ β) (polyPTan κ ν γ β) (δ r) (avgDensityStatic δ r) / r) *
          (avgDensityStatic δ r - δ r) -
        (4 * Real.pi * G / 3) * K ^ 2 * r * avgDensityStatic δ r * δ r) ↔
      HasDerivAt δ (polyRadialRHS γ β (polyTheta G K κ ν) 0 r (δ r) (avgDensityStatic δ r)) r) := by
    intro r hcont hc1 hpos hr
    have hrm := staticIntervalOpen_subset_staticInterval R hr
    have hδp : 0 < δ r := hpos r hrm
    have hηp : 0 < avgDensityStatic δ r := avgDensityStatic_pos hcont hpos hrm
    have hdiff : DifferentiableAt ℝ δ r :=
      (hc1.differentiableOn one_ne_zero r hr).differentiableAt
        ((isOpen_staticIntervalOpen R).mem_nhds hr)
    have ha_pos : 0 < aHat (polyPRad κ ν γ β) (δ r) (avgDensityStatic δ r) := by
      rw [aHat_def]; exact partialDelta_polyPRad_pos hκ h hδp hηp
    have hdiv_eq :
        ((bHat (polyPRad κ ν γ β) (polyPTan κ ν γ β) (δ r) (avgDensityStatic δ r) / r) *
          (avgDensityStatic δ r - δ r) -
          (4 * Real.pi * G / 3) * K ^ 2 * r * avgDensityStatic δ r * δ r) /
          aHat (polyPRad κ ν γ β) (δ r) (avgDensityStatic δ r) =
        polyRadialRHS γ β (polyTheta G K κ ν) 0 r (δ r) (avgDensityStatic δ r) := by
      rw [div_mul_eq_mul_div, bHat_poly_mul_sub h hδp hηp, aHat_poly hβ hδp hηp,
        polyRadialRHS_static hηp, polyTheta_def]
      have hy : 0 < δ r / avgDensityStatic δ r := div_pos hδp hηp
      have hpy : ((δ r / avgDensityStatic δ r) ^ (β - 1))⁻¹ =
          (δ r / avgDensityStatic δ r) ^ (1 - β) := by rw [← Real.rpow_neg hy.le, neg_sub]
      have hpη1 : avgDensityStatic δ r ^ γ / avgDensityStatic δ r ^ (γ - 1) =
          avgDensityStatic δ r := by
        rw [← Real.rpow_sub hηp, show γ - (γ - 1) = 1 by ring, Real.rpow_one]
      have hpη2 : avgDensityStatic δ r / avgDensityStatic δ r ^ (γ - 1) =
          avgDensityStatic δ r ^ (2 - γ) := by
        calc avgDensityStatic δ r / avgDensityStatic δ r ^ (γ - 1)
            = avgDensityStatic δ r ^ (1 : ℝ) / avgDensityStatic δ r ^ (γ - 1) := by
              rw [Real.rpow_one]
          _ = avgDensityStatic δ r ^ (1 - (γ - 1)) := (Real.rpow_sub hηp _ _).symm
          _ = avgDensityStatic δ r ^ (2 - γ) := by ring_nf
      have hc0 : 3 * κ * ((1 - ν) / (1 + ν)) ≠ 0 := by positivity
      have hy0 : (δ r / avgDensityStatic δ r) ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
      have hη0 : avgDensityStatic δ r ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hηp _).ne'
      rw [← hpy, ← hpη2]
      have hmid : (9 * κ * ((1 - ν) / (1 + ν)) * (β - γ) * polyB β (δ r / avgDensityStatic δ r) *
            avgDensityStatic δ r ^ γ / r -
          4 * Real.pi * G / 3 * K ^ 2 * r * avgDensityStatic δ r * δ r) /
          (3 * κ * ((1 - ν) / (1 + ν)) * (δ r / avgDensityStatic δ r) ^ (β - 1) *
            avgDensityStatic δ r ^ (γ - 1)) =
          ((δ r / avgDensityStatic δ r) ^ (β - 1))⁻¹ *
            (3 * (β - γ) / r * polyB β (δ r / avgDensityStatic δ r) *
              (avgDensityStatic δ r ^ γ / avgDensityStatic δ r ^ (γ - 1)) -
            4 * Real.pi * G * K ^ 2 / (9 * κ) * ((1 + ν) / (1 - ν)) * r *
              (avgDensityStatic δ r / avgDensityStatic δ r ^ (γ - 1)) * δ r) := by
        field_simp [hc0, hy0, hη0, hκ.ne', h1ν.ne', h1mν.ne', hr.1.ne']; ring
      rw [hmid, hpη1]
    exact ⟨fun heq ↦ (show deriv δ r =
          polyRadialRHS γ β (polyTheta G K κ ν) 0 r (δ r) (avgDensityStatic δ r) by
        rw [← hdiv_eq, ← heq, mul_div_cancel_left₀ _ ha_pos.ne']) ▸ hdiff.hasDerivAt,
      fun hder ↦ by rw [hder.deriv, ← hdiv_eq, mul_div_cancel₀ _ ha_pos.ne']⟩
  exact ⟨fun ⟨hR, hc, hc1, hp, heq⟩ ↦
      ⟨hR, hc, hc1, hp, fun r hr ↦ (hode hc hc1 hp hr).1 (heq r hr)⟩,
    fun ⟨hR, hc, hc1, hp, hder⟩ ↦
      ⟨hR, hc, hc1, hp, fun r hr ↦ (hode hc hc1 hp hr).2 (hder r hr)⟩⟩

/-- Equivalence between `IsStronglyRegularStaticElasticSol` for the polytropic model and
`IsStronglyRegularPolyRadialSol`. -/
theorem isStronglyRegularStaticElasticSol_poly_iff {G K κ ν γ β : ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hκ : 0 < κ) (h : polyAdmissible ν γ β) :
    IsStronglyRegularStaticElasticSol G K (polyPRad κ ν γ β) (polyPTan κ ν γ β) R δ ↔
      IsStronglyRegularPolyRadialSol γ β (polyTheta G K κ ν) 0 R δ := by
  rw [isStronglyRegularStaticElasticSol_def, isStronglyRegularPolyRadialSol_def,
    isStaticElasticSol_poly_iff hκ h]

/-- Equivalence between `IsMaximalStaticElasticSol` for the polytropic model and
`IsMaximalPolyRadialSol`. -/
theorem isMaximalStaticElasticSol_poly_iff {G K κ ν γ β δc : ℝ} {R_max : WithTop ℝ} {δ : ℝ → ℝ}
    (hκ : 0 < κ) (h : polyAdmissible ν γ β) :
    IsMaximalStaticElasticSol G K (polyPRad κ ν γ β) (polyPTan κ ν γ β) δc R_max δ ↔
      IsMaximalPolyRadialSol γ β (polyTheta G K κ ν) 0 δc R_max δ := by
  rw [isMaximalStaticElasticSol_def, isMaximalPolyRadialSol_def,
    isStronglyRegularStaticElasticSol_poly_iff hκ h]
  simp_rw [isStaticElasticSol_poly_iff hκ h]

end StaticEquations

/-! ### 2. Lemma `\label{propostatic}`: Regularity, Monotonicity, and Shear Stress -/

section PropoStatic

private lemma hasDerivAt_integral_zero_of_continuousOn_Ioo {f : ℝ → ℝ} {a r : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 a)) (hr : r ∈ Set.Ioo 0 a) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    ((hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    ((hf.mono Set.Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2))

private def staticElasticNum (pRadHat pTanHat : ℝ → ℝ → ℝ) (δ η : ℝ) : ℝ :=
  2 * (pTanHat δ η - pRadHat δ η) + 3 * (η - δ) * partialEta pRadHat δ η

private lemma staticElasticNum_eq_bHat_mul {κ ν : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRadHat pTanHat) {δ η : ℝ} (hδ : 0 < δ) (_hη : 0 < η) :
    staticElasticNum pRadHat pTanHat δ η = bHat pRadHat pTanHat δ η * (η - δ) := by
  rw [staticElasticNum]
  by_cases hEq : δ = η
  · subst hEq; rw [bHat_diag, hel.pRad_diag_eq_pTan hδ]; simp
  · rw [bHat_of_ne hEq]
    have hne : η - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
    field_simp [hne]

private lemma contDiffOn_staticElasticNum {κ ν : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRadHat pTanHat) :
    ContDiffOn ℝ 1 (Function.uncurry (staticElasticNum pRadHat pTanHat))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hpR1 : ContDiffOn ℝ 1 (Function.uncurry pRadHat) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    hel.contDiffOn_pRad.of_le (by norm_num)
  have hpT1 : ContDiffOn ℝ 1 (Function.uncurry pTanHat) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    hel.contDiffOn_pTan.of_le (by norm_num)
  have hpe : ContDiffOn ℝ 1 (Function.uncurry (partialEta pRadHat)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    contDiffOn_partialEta (n := 1) hel.contDiffOn_pRad
  exact ((contDiffOn_const.mul (hpT1.sub hpR1)).add
    ((contDiffOn_const.mul (contDiffOn_snd.sub contDiffOn_fst)).mul hpe)).congr fun _ _ ↦ rfl

private lemma partial_staticElasticNum_diag {κ ν : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRadHat pTanHat) {s : ℝ} (hs : 0 < s) :
    partialDelta (staticElasticNum pRadHat pTanHat) s s = 0 ∧
      partialEta (staticElasticNum pRadHat pTanHat) s s = 0 := by
  let D : ℝ → ℝ → ℝ := fun x y ↦ pTanHat x y - pRadHat x y
  have hDat := diffAt_uncurry_pos (f := D) (n := 2) (by norm_num)
    ((hel.contDiffOn_pTan.sub hel.contDiffOn_pRad).congr fun _ _ ↦ rfl) hs hs
  have hDdiag : HasDerivAt (fun x ↦ D x x) (partialDelta D s s + partialEta D s s) s := by
    simpa [one_mul] using hasDerivAt_uncurry_comp hDat (hasDerivAt_id s) (hasDerivAt_id s)
  have hDsum : partialDelta D s s + partialEta D s s = 0 := by
    have hD0 : (fun x ↦ D x x) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with x hx; simp [D, hel.pRad_diag_eq_pTan hx]
    rw [← hDdiag.deriv, hD0.deriv_eq, deriv_const]
  have hpe_at := diffAt_uncurry_pos le_rfl
    (contDiffOn_partialEta (n := 1) hel.contDiffOn_pRad) hs hs
  have hpeD : partialEta D s s = partialEta pTanHat s s - partialEta pRadHat s s := by
    have h1 := hasDerivAt_uncurry_comp
      (diffAt_uncurry_pos (by norm_num) hel.contDiffOn_pTan hs hs)
      (hasDerivAt_const s s) (hasDerivAt_id s)
    have h2 := hasDerivAt_uncurry_comp
      (diffAt_uncurry_pos (by norm_num) hel.contDiffOn_pRad hs hs)
      (hasDerivAt_const s s) (hasDerivAt_id s)
    rw [partialEta_def]; simpa [D] using (h1.fun_sub h2).deriv
  have hlin := hel.partialEta_diag_add_two_mul hs
  refine ⟨?_, ?_⟩
  · have hd1 : HasDerivAt (fun x ↦ D x s) (partialDelta D s s) s := by
      simpa using hasDerivAt_uncurry_comp hDat (hasDerivAt_id s) (hasDerivAt_const s s)
    have hd2 : HasDerivAt (fun x ↦ partialEta pRadHat x s) (partialDelta (partialEta pRadHat) s s)
        s := by simpa using hasDerivAt_uncurry_comp hpe_at (hasDerivAt_id s) (hasDerivAt_const s s)
    rw [partialDelta_eq_of_hasDerivAt (f := staticElasticNum pRadHat pTanHat)
      ((hd1.const_mul 2).add
        ((((hasDerivAt_const s s).sub (hasDerivAt_id s)).const_mul 3).mul hd2))]
    simp only [Pi.sub_apply, id_eq]; linarith
  · have he1 : HasDerivAt (fun y ↦ D s y) (partialEta D s s) s := by
      simpa using hasDerivAt_uncurry_comp hDat (hasDerivAt_const s s) (hasDerivAt_id s)
    have he2 : HasDerivAt (fun y ↦ partialEta pRadHat s y) (partialEta (partialEta pRadHat) s s)
        s := by simpa using hasDerivAt_uncurry_comp hpe_at (hasDerivAt_const s s) (hasDerivAt_id s)
    rw [partialEta_eq_of_hasDerivAt (f := staticElasticNum pRadHat pTanHat)
      ((he1.const_mul 2).add ((((hasDerivAt_id s).sub_const s).const_mul 3).mul he2))]
    simp only [id_eq]; linarith

private lemma abs_le_of_linear_deriv_bound_bootstrap {v δ : ℝ → ℝ} {r₁ C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hv_cont : ContinuousOn v (Set.Icc 0 r₁)) (hv0 : v 0 = 0)
    (hw_der : ∀ s ∈ Set.Ioo 0 r₁, HasDerivAt (fun x ↦ x ^ 3 * v x) (-(s ^ 3 * deriv δ s)) s)
    (hδ_bdd : ∀ s ∈ Set.Ioo 0 r₁, |deriv δ s| ≤ |v s| / s + C₁ * s)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 r₁) : |v r| ≤ (3 * C₁ / 10) * r ^ 2 := by
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hr.1.le⟩
    (hv_cont.mono (Set.Icc_subset_Icc_right hr.2)).abs
  set M : ℝ := |v s₀|
  have hMr : |v r| ≤ M := hmax ⟨hr.1.le, le_rfl⟩
  rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀pos
  · rw [show M = 0 by simp [M, hv0]] at hMr; exact hMr.trans (by positivity)
  · let w : ℝ → ℝ := fun x ↦ x ^ 3 * v x
    let φ : ℝ → ℝ := fun x ↦ M * x ^ 3 / 3 + C₁ * x ^ 5 / 5
    have hφ_der : ∀ s : ℝ, HasDerivAt φ (M * s ^ 2 + C₁ * s ^ 4) s := fun s ↦
      ((((hasDerivAt_pow 3 s).const_mul M).div_const 3).congr_deriv (by ring)).add
        ((((hasDerivAt_pow 5 s).const_mul C₁).div_const 5).congr_deriv (by ring))
    have hbw : ∀ s ∈ Set.Ioo 0 s₀, |-(s ^ 3 * deriv δ s)| ≤ M * s ^ 2 + C₁ * s ^ 4 := fun s hs ↦ by
      have hv_le : |v s| ≤ M := hmax ⟨hs.1.le, hs.2.le.trans hs₀.2⟩
      rw [abs_neg, abs_mul, abs_of_pos (pow_pos hs.1 3)]
      have h1 := mul_le_mul_of_nonneg_left
        (hδ_bdd s ⟨hs.1, lt_of_lt_of_le hs.2 (hs₀.2.trans hr.2)⟩) (pow_nonneg hs.1.le 3)
      have h2 : s ^ 3 * (|v s| / s + C₁ * s) ≤ s ^ 3 * (M / s + C₁ * s) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (div_le_div_of_nonneg_right hv_le hs.1.le) (le_refl (C₁ * s)))
          (pow_nonneg hs.1.le 3)
      linarith [show s ^ 3 * (M / s + C₁ * s) = M * s ^ 2 + C₁ * s ^ 4 by field_simp [hs.1.ne']]
    have hmono : ∀ (sgn : ℝ), |sgn| = 1 → MonotoneOn (fun x ↦ φ x + sgn * w x) (Set.Icc 0 s₀) :=
      fun sgn hsgn ↦ monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s₀)
        ((continuous_iff_continuousAt.mpr fun x ↦ (hφ_der x).continuousAt).continuousOn.add
          (continuousOn_const.mul ((continuous_id.pow 3).continuousOn.mul
            (hv_cont.mono (Set.Icc_subset_Icc_right (hs₀.2.trans hr.2))))))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact ((hφ_der s).add ((hw_der s ⟨hs.1, lt_of_lt_of_le hs.2 (hs₀.2.trans hr.2)⟩).const_mul
            sgn)).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hsb : |sgn * -(s ^ 3 * deriv δ s)| ≤ M * s ^ 2 + C₁ * s ^ 4 := by
            rw [abs_mul, hsgn, one_mul]; exact hbw s hs
          linarith [(abs_le.mp hsb).1])
    have h1 := hmono 1 (by norm_num) ⟨le_rfl, hs₀pos.le⟩ ⟨hs₀pos.le, le_rfl⟩ hs₀pos.le
    have h2 := hmono (-1) (by norm_num) ⟨le_rfl, hs₀pos.le⟩ ⟨hs₀pos.le, le_rfl⟩ hs₀pos.le
    simp only [φ, w, hv0, mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
      zero_div, add_zero, one_mul, neg_one_mul] at h1 h2
    have hw_le : s₀ ^ 3 * M ≤ M * s₀ ^ 3 / 3 + C₁ * s₀ ^ 5 / 5 := by
      simpa [M, abs_mul, abs_of_pos (pow_pos hs₀pos 3)] using
        (abs_le.mpr ⟨by linarith, by linarith⟩ : |s₀ ^ 3 * v s₀| ≤ _)
    have hdiv : M ≤ M / 3 + (C₁ / 5) * s₀ ^ 2 := le_of_mul_le_mul_left (by
      linarith [show s₀ ^ 3 * (M / 3 + (C₁ / 5) * s₀ ^ 2) =
        M * s₀ ^ 3 / 3 + C₁ * s₀ ^ 5 / 5 by ring]) (pow_pos hs₀pos 3)
    have hs₀_sq : s₀ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [hr.1]) hs₀.2
    exact hMr.trans (by nlinarith)

private lemma tendsto_uncurry_pos {f : ℝ → ℝ → ℝ} {l : Filter ℝ} {p : ℝ → ℝ × ℝ} {δ₀ η₀ : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hδ : 0 < δ₀) (hη : 0 < η₀) (hp : Tendsto p l (𝓝 (δ₀, η₀))) :
    Tendsto (fun r ↦ f (p r).1 (p r).2) l (𝓝 (f δ₀ η₀)) :=
  (hf.continuousAt (isOpen_posProd.mem_nhds (x := (δ₀, η₀)) ⟨hδ, hη⟩)).tendsto.comp hp

private lemma avgDensityStatic_sub_zero_eq {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hcont : ContinuousOn δ (staticInterval R)) {r : ℝ} (hr : r ∈ staticIntervalOpen R) :
    avgDensityStatic δ r - δ 0 = (3 / r ^ 3) * ∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2 := by
  have hIcc : Set.Icc 0 r ⊆ staticInterval R := icc_subset_staticInterval ⟨hr.1.le, hr.2⟩
  have hi1 : IntervalIntegrable (fun s ↦ δ s * s ^ 2) volume 0 r :=
    ((hcont.mono hIcc).mul (continuousOn_id.pow 2)).intervalIntegrable_of_Icc hr.1.le
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ δ 0 * s ^ 2) volume 0 r :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 r
  have hsub : ∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2 =
      (∫ s in (0 : ℝ)..r, δ s * s ^ 2) - δ 0 * (r ^ 3 / 3) := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [hsub, avgDensityStatic_of_pos δ hr.1]; field_simp [hr.1.ne']

private lemma tendsto_avgDensityStatic_sub_div_pow {R : WithTop ℝ} {δ : ℝ → ℝ} {k : ℕ} {M : ℝ}
    (hR : 0 < R) (hcont : ContinuousOn δ (staticInterval R))
    (hlim : Tendsto (fun r ↦ (δ r - δ 0) / r ^ k) (𝓝[>] 0) (𝓝 M)) :
    Tendsto (fun r ↦ (avgDensityStatic δ r - δ 0) / r ^ k) (𝓝[>] 0)
      (𝓝 (3 * (M / ((k + 3 : ℕ) : ℝ)))) := by
  obtain ⟨rₐ, hrₐpos, hrₐR⟩ := exists_pos_lt_of_pos_withTop hR
  have hIcc : Set.Icc 0 rₐ ⊆ staticInterval R := icc_subset_staticInterval ⟨hrₐpos.le, hrₐR⟩
  have hid0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hfc : ContinuousOn (fun s ↦ (δ s - δ 0) * s ^ 2) (Set.Icc 0 rₐ) :=
    ((hcont.mono hIcc).sub continuousOn_const).mul (continuousOn_id.pow 2)
  have hFcont : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2) (Set.Icc 0 rₐ) :=
    Set.uIcc_of_le hrₐpos.le ▸ intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le hrₐpos.le]; exact hfc.integrableOn_Icc)
  have hF0 : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsGT_zero_of_continuousOn_Icc hrₐpos hFcont
  have hG0 : Tendsto (fun r : ℝ ↦ r ^ (k + 3)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero _)] using hid0.pow (k + 3)
  have hlh := HasDerivAt.lhopital_zero_right_on_Ioo hrₐpos
    (f' := fun r ↦ (δ r - δ 0) * r ^ 2) (g' := fun r ↦ ((k + 3 : ℕ) : ℝ) * r ^ (k + 2))
    (fun r hr ↦ hasDerivAt_integral_zero_of_continuousOn_Ioo hfc hr)
    (fun r _ ↦ by simpa [Nat.add_sub_cancel] using hasDerivAt_pow (k + 3) r)
    (fun r hr ↦ by have hp := hr.1; positivity) hF0 hG0
    ((hlim.div_const ((k + 3 : ℕ) : ℝ)).congr' (eventually_of_mem self_mem_nhdsWithin fun r
      (hr : 0 < r) ↦ by
      have hc : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only; rw [pow_add r k 2]; field_simp [hr.ne', hc]))
  have hev : (fun r ↦ (avgDensityStatic δ r - δ 0) / r ^ k) =ᶠ[𝓝[>] 0]
      fun r ↦ 3 * ((∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2) / r ^ (k + 3)) := by
    filter_upwards [Ioo_mem_nhdsGT hrₐpos] with r hr
    rw [avgDensityStatic_sub_zero_eq hcont
      ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hrₐR.le⟩, pow_add r k 3]
    field_simp [hr.1.ne']
  exact (hlh.const_mul 3).congr' hev.symm

private lemma contDiffOn_avgDensityStatic_open {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hcont : ContinuousOn δ (staticInterval R)) {U : Set ℝ} (hU : IsOpen U)
    (hU_sub : U ⊆ staticIntervalOpen R) :
    ContDiffOn ℝ 1 (avgDensityStatic δ) U := by
  rw [contDiffOn_one_iff_derivWithin hU.uniqueDiffOn]
  refine ⟨fun r hr ↦ (hasDerivAt_avgDensityStatic hcont (hU_sub hr)).differentiableAt
    |>.differentiableWithinAt, ?_⟩
  have hcont' : ContinuousOn (fun r ↦ -(3 / r) * (avgDensityStatic δ r - δ r)) U :=
    ((continuousOn_const.div continuousOn_id fun r hr ↦ (hU_sub hr).1.ne').neg).mul
      (((continuousOn_avgDensityStatic hcont).sub hcont).mono
        (hU_sub.trans (staticIntervalOpen_subset_staticInterval R)))
  refine hcont'.congr fun r hr ↦ ?_
  rw [derivWithin_of_isOpen hU hr, (hasDerivAt_avgDensityStatic hcont (hU_sub hr)).deriv]

private lemma contDiffOn_one_staticInterval_of_tendsto_deriv {R : WithTop ℝ} {f : ℝ → ℝ}
    (hR : 0 < R) (hcont : ContinuousOn f (staticInterval R))
    (hc1 : ContDiffOn ℝ 1 f (staticIntervalOpen R))
    (hderiv0 : Tendsto (deriv f) (𝓝[>] 0) (𝓝 0)) :
    ContDiffOn ℝ 1 f (staticInterval R) := by
  obtain ⟨rₐ, hrₐpos, hrₐR⟩ := exists_pos_lt_of_pos_withTop hR
  have hIcc : Set.Icc 0 rₐ ⊆ staticInterval R := icc_subset_staticInterval ⟨hrₐpos.le, hrₐR⟩
  have hdiff : ∀ r ∈ staticIntervalOpen R, DifferentiableAt ℝ f r := fun r hr ↦
    (hc1.differentiableOn one_ne_zero r hr).differentiableAt
      ((isOpen_staticIntervalOpen R).mem_nhds hr)
  have hid0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hf0 : Tendsto (fun r ↦ f r - f 0) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsGT_zero_of_continuousOn_Icc hrₐpos (hcont.mono hIcc)).sub_const (f 0)
  have hslope0 : Tendsto (fun r ↦ (f r - f 0) / r) (𝓝[>] 0) (𝓝 0) :=
    HasDerivAt.lhopital_zero_right_on_Ioo hrₐpos (f' := deriv f) (g' := fun _ ↦ 1)
      (fun r hr ↦ (hdiff r ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hrₐR.le⟩
        |>.hasDerivAt).sub_const (f 0))
      (fun r _ ↦ hasDerivAt_id' r) (fun _ _ ↦ one_ne_zero) hf0 hid0 (by simpa using hderiv0)
  have hhd0 : HasDerivWithinAt f 0 (staticInterval R) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hsub : staticInterval R \ {0} ⊆ Set.Ioi 0 := fun r hr ↦
      lt_of_le_of_ne hr.1.1 (Ne.symm hr.2)
    exact (hslope0.mono_left (nhdsWithin_mono _ hsub)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun r _ ↦ by rw [slope_def_field, sub_zero])
  have hdw : ∀ r ∈ staticIntervalOpen R, derivWithin f (staticInterval R) r = deriv f r :=
    fun r hr ↦ (hdiff r hr).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_staticInterval r (staticIntervalOpen_subset_staticInterval R hr))
  rw [contDiffOn_one_iff_derivWithin uniqueDiffOn_staticInterval]
  refine ⟨fun r hr ↦ (eq_or_lt_of_le hr.1).elim (fun h ↦ h ▸ hhd0.differentiableWithinAt)
      fun hrp ↦ (hdiff r ⟨hrp, hr.2⟩).differentiableWithinAt, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hrp
  · refine continuousWithinAt_zero_of_tendsto_nhdsGT ?_
    rw [hhd0.derivWithin (uniqueDiffOn_staticInterval 0 (zero_mem_staticInterval hR))]
    exact hderiv0.congr' (eventually_of_mem (Ioo_mem_nhdsGT hrₐpos) fun s hs ↦
      (hdw s ⟨hs.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs.2) hrₐR.le⟩).symm)
  · have hrO : r ∈ staticIntervalOpen R := ⟨hrp, hr.2⟩
    have hcO := ((contDiffOn_one_iff_derivWithin (isOpen_staticIntervalOpen R).uniqueDiffOn).mp
      hc1).2
    have hev : derivWithin f (staticInterval R) =ᶠ[𝓝 r] derivWithin f (staticIntervalOpen R) :=
      eventually_of_mem ((isOpen_staticIntervalOpen R).mem_nhds hrO) fun s hs ↦ by
        rw [hdw s hs, derivWithin_of_isOpen (isOpen_staticIntervalOpen R) hs]
    exact ((hcO.continuousAt ((isOpen_staticIntervalOpen R).mem_nhds hrO)).congr
      hev.symm).continuousWithinAt

private lemma second_order_of_deriv_div_tendsto {R : WithTop ℝ} {δ : ℝ → ℝ} {L : ℝ} (hR : 0 < R)
    (hcont : ContinuousOn δ (staticInterval R)) (hc1 : ContDiffOn ℝ 1 δ (staticIntervalOpen R))
    (hderiv_div : Tendsto (fun r ↦ deriv δ r / r) (𝓝[>] 0) (𝓝 L)) :
    ContDiffOn ℝ 1 δ (staticInterval R) ∧
    Tendsto (deriv δ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r ↦ (δ r - δ 0) / r ^ 2) (𝓝[>] 0) (𝓝 (L / 2)) ∧
    Tendsto (fun r ↦ (avgDensityStatic δ r - δ 0) / r ^ 2) (𝓝[>] 0) (𝓝 ((3 / 10) * L)) ∧
    Tendsto (fun r ↦ deriv (avgDensityStatic δ) r / r) (𝓝[>] 0) (𝓝 ((3 / 5) * L)) := by
  let η : ℝ → ℝ := avgDensityStatic δ
  obtain ⟨rₐ, hrₐpos, hrₐR⟩ := exists_pos_lt_of_pos_withTop hR
  have hIcc_sub : Set.Icc 0 rₐ ⊆ staticInterval R := icc_subset_staticInterval ⟨hrₐpos.le, hrₐR⟩
  have hdiff : ∀ r ∈ staticIntervalOpen R, DifferentiableAt ℝ δ r := fun r hr ↦
    (hc1.differentiableOn one_ne_zero r hr).differentiableAt
      ((isOpen_staticIntervalOpen R).mem_nhds hr)
  have hid0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hderiv_zero : Tendsto (deriv δ) (𝓝[>] 0) (𝓝 0) := by
    have hev : deriv δ =ᶠ[𝓝[>] 0] fun r ↦ r * (deriv δ r / r) :=
      eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ (mul_div_cancel₀ _ hr.ne').symm
    simpa using (hid0.mul hderiv_div).congr' hev.symm
  have hδ0_t : Tendsto (fun r ↦ δ r - δ 0) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsGT_zero_of_continuousOn_Icc hrₐpos (hcont.mono hIcc_sub)).sub_const
      (δ 0)
  have hdelta_quad : Tendsto (fun r ↦ (δ r - δ 0) / r ^ 2) (𝓝[>] 0) (𝓝 (L / 2)) :=
    HasDerivAt.lhopital_zero_right_on_Ioo hrₐpos (f' := deriv δ) (g' := fun r ↦ 2 * r)
      (fun r hr ↦ (hdiff r ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hrₐR.le⟩
        |>.hasDerivAt).sub_const (δ 0))
      (fun r _ ↦ by simpa using hasDerivAt_pow 2 r) (fun r hr ↦ by have hp := hr.1; positivity)
      hδ0_t (by simpa using hid0.pow 2)
      ((hderiv_div.div_const 2).congr' (eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ by ring))
  have heta_quad : Tendsto (fun r ↦ (η r - δ 0) / r ^ 2) (𝓝[>] 0) (𝓝 ((3 / 10) * L)) :=
    (show 3 * (L / 2 / ((2 + 3 : ℕ) : ℝ)) = (3 / 10) * L by norm_num; ring) ▸
      tendsto_avgDensityStatic_sub_div_pow (k := 2) hR hcont hdelta_quad
  have heta_deriv_div : Tendsto (fun r ↦ deriv η r / r) (𝓝[>] 0) (𝓝 ((3 / 5) * L)) := by
    have hev : (fun r ↦ deriv η r / r) =ᶠ[𝓝[>] 0]
        fun r ↦ 3 * ((δ r - δ 0) / r ^ 2 - (η r - δ 0) / r ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT hrₐpos] with r hr
      rw [(hasDerivAt_avgDensityStatic hcont ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2)
        hrₐR.le⟩).deriv]
      dsimp only [η]; field_simp [hr.1.ne']; ring
    exact (show 3 * (L / 2 - (3 / 10) * L) = (3 / 5) * L by ring) ▸
      ((hdelta_quad.sub heta_quad).const_mul 3).congr' hev.symm
  exact ⟨contDiffOn_one_staticInterval_of_tendsto_deriv hR hcont hc1 hderiv_zero,
    hderiv_zero, hdelta_quad, heta_quad, heta_deriv_div⟩

private lemma staticElasticSol_first_order {G K κ ν : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    {R : WithTop ℝ} {δ : ℝ → ℝ} (hel : IsElasticConstitutive κ ν pRadHat pTanHat)
    (hsol : IsStaticElasticSol G K pRadHat pTanHat R δ) (ha0 : aHat pRadHat (δ 0) (δ 0) ≠ 0) :
    let L := -(4 * Real.pi * G / 3) * K ^ 2 * δ 0 ^ 2 / aHat pRadHat (δ 0) (δ 0)
    IsStronglyRegularStaticElasticSol G K pRadHat pTanHat R δ ∧
    (∃ r₁ > (0 : ℝ), (r₁ : WithTop ℝ) < R ∧
      ∀ r ∈ Set.Icc (0 : ℝ) r₁, aHat pRadHat (δ r) (avgDensityStatic δ r) ≠ 0) ∧
    Tendsto (fun r ↦ deriv δ r / r) (𝓝[>] 0) (𝓝 L) ∧
    Tendsto (fun r ↦ (δ r - δ 0) / r ^ 2) (𝓝[>] 0) (𝓝 (L / 2)) ∧
    Tendsto (fun r ↦ (avgDensityStatic δ r - δ 0) / r ^ 2) (𝓝[>] 0) (𝓝 ((3 / 10) * L)) ∧
    Tendsto (fun r ↦ deriv (avgDensityStatic δ) r / r) (𝓝[>] 0) (𝓝 ((3 / 5) * L)) := by
  dsimp only
  let η : ℝ → ℝ := avgDensityStatic δ; let v : ℝ → ℝ := fun r ↦ η r - δ r
  let A : ℝ → ℝ := fun r ↦ aHat pRadHat (δ r) (η r)
  let B : ℝ → ℝ := fun r ↦ bHat pRadHat pTanHat (δ r) (η r)
  let c : ℝ := (4 * Real.pi * G / 3) * K ^ 2
  let L : ℝ := -(4 * Real.pi * G / 3) * K ^ 2 * δ 0 ^ 2 / aHat pRadHat (δ 0) (δ 0)
  have hA0 : A 0 = aHat pRadHat (δ 0) (δ 0) := by simp [A, η]
  have hA0_ne : A 0 ≠ 0 := hA0 ▸ ha0
  obtain ⟨rₐ, hrₐpos, hrₐR⟩ := exists_pos_lt_of_pos_withTop hsol.1
  have hIcc_sub : Set.Icc 0 rₐ ⊆ staticInterval R := icc_subset_staticInterval ⟨hrₐpos.le, hrₐR⟩
  have hA_cont : ContinuousOn A (Set.Icc 0 rₐ) :=
    hel.contDiffOn_aHat.continuousOn.comp
      ((hsol.2.1.mono hIcc_sub).prodMk (hsol.continuousOn_avgDensityStatic.mono hIcc_sub))
      fun r hr ↦ ⟨hsol.2.2.2.1 r (hIcc_sub hr), hsol.avgDensityStatic_pos (hIcc_sub hr)⟩
  have hA_tend : Tendsto (fun r ↦ A r) (𝓝[>] 0) (𝓝 (A 0)) :=
    tendsto_nhdsGT_zero_of_continuousOn_Icc hrₐpos hA_cont
  have hpair_tend : Tendsto (fun r ↦ (δ r, η r)) (𝓝[>] 0) (𝓝 (δ 0, δ 0)) :=
    (tendsto_nhdsGT_zero_of_continuousOn_Icc hrₐpos (hsol.2.1.mono hIcc_sub)).prodMk_nhds (by
      simpa [η] using tendsto_nhdsGT_zero_of_continuousOn_Icc hrₐpos
        (hsol.continuousOn_avgDensityStatic.mono hIcc_sub))
  have hB_tend : Tendsto (fun r ↦ B r) (𝓝[>] 0) (𝓝 0) :=
    (hel.tendsto_bHat_diag_uncurry hsol.pos_zero).comp hpair_tend
  have hBA_tend : Tendsto (fun r ↦ B r / A r) (𝓝[>] 0) (𝓝 0) :=
    ((zero_div (A 0)) ▸ hB_tend.div hA_tend hA0_ne).congr fun _ ↦ rfl
  obtain ⟨d₁, hd₁, hA_nz⟩ := Metric.mem_nhdsWithin_iff.mp
    (hA_tend.eventually (isOpen_ne.mem_nhds hA0_ne))
  obtain ⟨d₂, hd₂, hBA_le⟩ := Metric.mem_nhdsWithin_iff.mp
    (hBA_tend.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let r₁ : ℝ := min (min (d₁ / 2) (d₂ / 2)) rₐ
  have hr₁pos : 0 < r₁ := lt_min (lt_min (half_pos hd₁) (half_pos hd₂)) hrₐpos
  have hr₁R : (r₁ : WithTop ℝ) < R :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr (min_le_right _ _)) hrₐR
  have hIcc1 : Set.Icc 0 r₁ ⊆ Set.Icc 0 rₐ := Set.Icc_subset_Icc_right (min_le_right _ _)
  have hA_nz1 : ∀ r ∈ Set.Icc (0 : ℝ) r₁, A r ≠ 0 := fun r hr ↦
    (eq_or_lt_of_le hr.1).elim (fun h ↦ h ▸ hA0_ne) fun hrp ↦ hA_nz ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hrp]
      exact hr.2.trans_lt (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
        (half_lt_self hd₁)), hrp⟩
  have hBA_bdd1 : ∀ r ∈ Set.Ioo (0 : ℝ) r₁, |B r / A r| ≤ 1 := fun r hr ↦ by
    have hlt : dist (B r / A r) 0 < 1 := hBA_le ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
        (half_lt_self hd₂)), hr.1⟩
    rw [Real.dist_eq, sub_zero] at hlt; exact hlt.le
  have hG_cont : ContinuousOn (fun r ↦ -c * η r * δ r / A r) (Set.Icc 0 r₁) :=
    (((continuousOn_const.mul (hsol.continuousOn_avgDensityStatic.mono (hIcc1.trans hIcc_sub))).mul
      (hsol.2.1.mono (hIcc1.trans hIcc_sub))).div (hA_cont.mono hIcc1) hA_nz1)
  obtain ⟨C₁₀, hC₁₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
  set C₁ : ℝ := max C₁₀ 1
  have hδ'_eq : ∀ r ∈ Set.Ioo (0 : ℝ) r₁,
      deriv δ r = (B r / A r) * (v r / r) + (-c * η r * δ r / A r) * r := fun r hr ↦ by
    have hAnz := hA_nz1 r ⟨hr.1.le, hr.2.le⟩
    have hdiv := congrArg (fun x ↦ x / A r) (hsol.2.2.2.2 r
      ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hr₁R.le⟩)
    rw [mul_div_cancel_left₀ _ hAnz] at hdiv
    rw [hdiv]; dsimp only [B, A, v, c, η]; field_simp [hAnz, hr.1.ne']; ring
  have hw_der : ∀ s ∈ Set.Ioo (0 : ℝ) r₁,
      HasDerivAt (fun x ↦ x ^ 3 * v x) (-(s ^ 3 * deriv δ s)) s := fun s hs ↦ by
    have hsO : s ∈ staticIntervalOpen R :=
      ⟨hs.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs.2) hr₁R.le⟩
    refine ((hasDerivAt_pow 3 s).mul ((hsol.hasDerivAt_avgDensityStatic hsO).sub
      (hsol.differentiableAt_open hsO).hasDerivAt)).congr_deriv ?_
    simp only [Pi.sub_apply]; field_simp [hs.1.ne']; ring
  have hδ_bdd : ∀ s ∈ Set.Ioo (0 : ℝ) r₁, |deriv δ s| ≤ |v s| / s + C₁ * s := fun s hs ↦ by
    rw [hδ'_eq s hs]
    have h1 := mul_le_mul_of_nonneg_right (hBA_bdd1 s hs) (div_nonneg (abs_nonneg (v s)) hs.1.le)
    have h2 := mul_le_mul_of_nonneg_right ((hC₁₀ s ⟨hs.1.le, hs.2.le⟩).trans (le_max_left C₁₀ 1))
      hs.1.le
    rw [Real.norm_eq_abs] at h2
    calc |(B s / A s) * (v s / s) + (-c * η s * δ s / A s) * s|
        ≤ |B s / A s| * (|v s| / s) + |-c * η s * δ s / A s| * s := by
          simpa [abs_mul, abs_div (v s) s, abs_of_pos hs.1] using
            abs_add_le ((B s / A s) * (v s / s)) ((-c * η s * δ s / A s) * s)
      _ ≤ |v s| / s + C₁ * s := by linarith
  have hv_quad : ∀ r ∈ Set.Ioc (0 : ℝ) r₁, |v r| ≤ (3 * C₁ / 10) * r ^ 2 := fun r hr ↦
    abs_le_of_linear_deriv_bound_bootstrap (le_trans zero_le_one (le_max_right _ _))
      ((hsol.continuousOn_avgDensityStatic.sub hsol.2.1).mono (hIcc1.trans hIcc_sub))
      (by simp) hw_der hδ_bdd hr
  have hG0 : -c * η 0 * δ 0 / A 0 = L := by
    dsimp only [L, c, η]; rw [avgDensityStatic_zero, hA0]; ring
  have hBAv_tend : Tendsto (fun r ↦ (B r / A r) * (v r / r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r ↦ |B r / A r| * (3 * C₁ / 10)) ?_
      (by simpa using (hBA_tend.abs.mul_const (3 * C₁ / 10)))
    filter_upwards [Ioo_mem_nhdsGT hr₁pos] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_div (v r), abs_of_pos (sq_pos_of_pos hr.1)]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (sq_pos_of_pos hr.1)).mpr (hv_quad r ⟨hr.1, hr.2.le⟩)) (abs_nonneg _)
  have hderiv_div : Tendsto (fun r ↦ deriv δ r / r) (𝓝[>] 0) (𝓝 L) := by
    have hev : (fun r ↦ deriv δ r / r) =ᶠ[𝓝[>] 0]
        fun r ↦ (B r / A r) * (v r / r ^ 2) + (-c * η r * δ r / A r) := by
      filter_upwards [Ioo_mem_nhdsGT hr₁pos] with r hr; rw [hδ'_eq r hr]; field_simp [hr.1.ne']
    have hGt := hG0 ▸ tendsto_nhdsGT_zero_of_continuousOn_Icc hr₁pos hG_cont
    simpa using (hBAv_tend.add hGt).congr' hev.symm
  obtain ⟨hC1, hderiv_zero, hdelta_quad, heta_quad, heta_deriv_div⟩ :=
    second_order_of_deriv_div_tendsto hsol.1 hsol.2.1 hsol.2.2.1 hderiv_div
  exact ⟨⟨hsol, hC1, hderiv_zero⟩, ⟨r₁, hr₁pos, hr₁R, hA_nz1⟩,
    hderiv_div, hdelta_quad, heta_quad, heta_deriv_div⟩

private lemma staticElasticSol_deriv_contDiffOn_open {G K κ ν : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    {R : WithTop ℝ} {δ : ℝ → ℝ} (hel : IsElasticConstitutive κ ν pRadHat pTanHat)
    (hsol : IsStaticElasticSol G K pRadHat pTanHat R δ) {U : Set ℝ} (hU : IsOpen U)
    (hU_sub : U ⊆ staticIntervalOpen R)
    (ha_nz : ∀ r ∈ U, aHat pRadHat (δ r) (avgDensityStatic δ r) ≠ 0) :
    ContDiffOn ℝ 1 (deriv δ) U := by
  let η : ℝ → ℝ := avgDensityStatic δ
  have hδ_c1 : ContDiffOn ℝ 1 δ U := hsol.2.2.1.mono hU_sub
  have hη_c1 : ContDiffOn ℝ 1 η U := contDiffOn_avgDensityStatic_open hsol.2.1 hU hU_sub
  have hpair_mem : ∀ r ∈ U, (δ r, η r) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := fun r hr ↦
    ⟨hsol.2.2.2.1 r (staticIntervalOpen_subset_staticInterval R (hU_sub hr)),
      hsol.avgDensityStatic_pos (staticIntervalOpen_subset_staticInterval R (hU_sub hr))⟩
  have hN_c1 : ContDiffOn ℝ 1 (fun r ↦ staticElasticNum pRadHat pTanHat (δ r) (η r)) U :=
    (contDiffOn_staticElasticNum hel).comp (hδ_c1.prodMk hη_c1) hpair_mem
  have hA_c1 : ContDiffOn ℝ 1 (fun r ↦ aHat pRadHat (δ r) (η r)) U :=
    hel.contDiffOn_aHat.comp (hδ_c1.prodMk hη_c1) hpair_mem
  have hrhs_c1 : ContDiffOn ℝ 1 (fun r ↦
      (staticElasticNum pRadHat pTanHat (δ r) (η r) / r -
        (4 * Real.pi * G / 3) * K ^ 2 * r * η r * δ r) / aHat pRadHat (δ r) (η r)) U :=
    ((hN_c1.div contDiffOn_id fun r hr ↦ (hU_sub hr).1.ne').sub
      ((((contDiffOn_const.mul contDiffOn_id).mul hη_c1).mul hδ_c1))).div hA_c1 ha_nz
  refine hrhs_c1.congr fun r hr ↦ ?_
  have hrO := hU_sub hr; have hrm := staticIntervalOpen_subset_staticInterval R hrO
  have hN := staticElasticNum_eq_bHat_mul hel (hsol.2.2.2.1 r hrm) (hsol.avgDensityStatic_pos hrm)
  have hdiv := congrArg (fun x ↦ x / aHat pRadHat (δ r) (η r)) (hsol.2.2.2.2 r hrO)
  rw [mul_div_cancel_left₀ _ (ha_nz r hr)] at hdiv; rw [hdiv, hN]; ring

private lemma tendsto_quot_deriv {f f' g g' : ℝ → ℝ} {l : Filter ℝ} {a a' b b' : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hf' : Tendsto f' l (𝓝 a'))
    (hg : Tendsto g l (𝓝 b)) (hg' : Tendsto g' l (𝓝 b')) (hb : b ≠ 0) :
    Tendsto (fun r ↦ (f' r * g r - f r * g' r) / g r ^ 2) l (𝓝 ((a' * b - a * b') / b ^ 2)) :=
  (((hf'.mul hg).sub (hf.mul hg')).div (hg.pow 2) (pow_ne_zero 2 hb)).congr fun _ ↦ rfl

private lemma staticElasticSol_second_deriv_limit {G K κ ν : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    {R : WithTop ℝ} {δ : ℝ → ℝ} {L : ℝ} (hel : IsElasticConstitutive κ ν pRadHat pTanHat)
    (hsol : IsStaticElasticSol G K pRadHat pTanHat R δ)
    (ha0 : aHat pRadHat (δ 0) (δ 0) ≠ 0) {r₁ : ℝ} (hr₁pos : 0 < r₁) (hr₁R : (r₁ : WithTop ℝ) < R)
    (hA_nz1 : ∀ r ∈ Set.Icc (0 : ℝ) r₁, aHat pRadHat (δ r) (avgDensityStatic δ r) ≠ 0)
    (hL : L = -(4 * Real.pi * G / 3) * K ^ 2 * δ 0 ^ 2 / aHat pRadHat (δ 0) (δ 0))
    (hderiv_div : Tendsto (fun r ↦ deriv δ r / r) (𝓝[>] 0) (𝓝 L))
    (hdelta_quad : Tendsto (fun r ↦ (δ r - δ 0) / r ^ 2) (𝓝[>] 0) (𝓝 (L / 2)))
    (heta_quad : Tendsto (fun r ↦ (avgDensityStatic δ r - δ 0) / r ^ 2) (𝓝[>] 0)
      (𝓝 ((3 / 10) * L)))
    (heta_deriv_div : Tendsto (fun r ↦ deriv (avgDensityStatic δ) r / r) (𝓝[>] 0)
      (𝓝 ((3 / 5) * L))) :
    Tendsto (deriv (deriv δ)) (𝓝[>] 0) (𝓝 L) := by
  set η : ℝ → ℝ := avgDensityStatic δ
  set N : ℝ → ℝ → ℝ := staticElasticNum pRadHat pTanHat
  set c : ℝ := (4 * Real.pi * G / 3) * K ^ 2
  have hδ0 : 0 < δ 0 := hsol.pos_zero
  have hIcc1 : Set.Icc 0 r₁ ⊆ staticInterval R := icc_subset_staticInterval ⟨hr₁pos.le, hr₁R⟩
  have hIoo1 : Set.Ioo 0 r₁ ⊆ staticIntervalOpen R := fun r hr ↦
    ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hr₁R.le⟩
  have hN_c1 := contDiffOn_staticElasticNum hel
  have hδt := tendsto_nhdsGT_zero_of_continuousOn_Icc hr₁pos (hsol.2.1.mono hIcc1)
  have hηt : Tendsto η (𝓝[>] 0) (𝓝 (δ 0)) := by
    simpa [η] using tendsto_nhdsGT_zero_of_continuousOn_Icc hr₁pos
      (hsol.continuousOn_avgDensityStatic.mono hIcc1)
  have hpair : Tendsto (fun r ↦ (δ r, η r)) (𝓝[>] 0) (𝓝 (δ 0, δ 0)) := hδt.prodMk_nhds hηt
  have hid0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hderiv_zero : Tendsto (deriv δ) (𝓝[>] 0) (𝓝 0) := by
    have ht := (hid0.mul hderiv_div).congr'
      (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ mul_div_cancel₀ _ hr.ne')
    rwa [zero_mul] at ht
  have heta'_zero : Tendsto (deriv η) (𝓝[>] 0) (𝓝 0) := by
    have ht := (hid0.mul heta_deriv_div).congr'
      (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ mul_div_cancel₀ _ hr.ne')
    rwa [zero_mul] at ht
  have hA_tend : Tendsto (fun r ↦ aHat pRadHat (δ r) (η r)) (𝓝[>] 0)
      (𝓝 (aHat pRadHat (δ 0) (δ 0))) :=
    tendsto_uncurry_pos hel.contDiffOn_aHat.continuousOn hδ0 hδ0 hpair
  have hdN_tend : Tendsto (fun r ↦ partialDelta N (δ r) (η r)) (𝓝[>] 0) (𝓝 0) := by
    have ht := tendsto_uncurry_pos (contDiffOn_partialDelta (n := 0) hN_c1).continuousOn hδ0 hδ0
      hpair
    rwa [(partial_staticElasticNum_diag hel hδ0).1] at ht
  have heN_tend : Tendsto (fun r ↦ partialEta N (δ r) (η r)) (𝓝[>] 0) (𝓝 0) := by
    have ht := tendsto_uncurry_pos (contDiffOn_partialEta (n := 0) hN_c1).continuousOn hδ0 hδ0 hpair
    rwa [(partial_staticElasticNum_diag hel hδ0).2] at ht
  have hdA_tend := tendsto_uncurry_pos
    (contDiffOn_partialDelta (n := 0) hel.contDiffOn_aHat).continuousOn hδ0 hδ0 hpair
  have heA_tend := tendsto_uncurry_pos
    (contDiffOn_partialEta (n := 0) hel.contDiffOn_aHat).continuousOn hδ0 hδ0 hpair
  have hv_sq_tend : Tendsto (fun r ↦ (η r - δ r) / r ^ 2) (𝓝[>] 0) (𝓝 (-(1 / 5) * L)) := by
    have ht := (heta_quad.sub hdelta_quad).congr'
      (Eventually.of_forall fun r ↦ show (η r - δ 0) / r ^ 2 - (δ r - δ 0) / r ^ 2 =
        (η r - δ r) / r ^ 2 by ring)
    rwa [show (3 / 10) * L - L / 2 = -(1 / 5) * L by ring] at ht
  have hN_div_sq : Tendsto (fun r ↦ N (δ r) (η r) / r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun r ↦ bHat pRadHat pTanHat (δ r) (η r) * ((η r - δ r) / r ^ 2)) =ᶠ[𝓝[>] 0]
        fun r ↦ N (δ r) (η r) / r ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT hr₁pos] with r hr
      have hrm : r ∈ staticInterval R := hIcc1 ⟨hr.1.le, hr.2.le⟩
      dsimp only [N, η]
      rw [staticElasticNum_eq_bHat_mul hel (hsol.2.2.2.1 r hrm) (hsol.avgDensityStatic_pos hrm)]
      ring
    have ht := (((hel.tendsto_bHat_diag_uncurry hδ0).comp hpair).mul hv_sq_tend).congr' hev
    rwa [zero_mul] at ht
  let F : ℝ → ℝ := fun r ↦ N (δ r) (η r) / r - c * r * η r * δ r
  let F' : ℝ → ℝ := fun r ↦ (partialDelta N (δ r) (η r) * (deriv δ r / r) +
      partialEta N (δ r) (η r) * (deriv η r / r) - N (δ r) (η r) / r ^ 2) -
      c * (η r * δ r + r * (deriv η r * δ r + η r * deriv δ r))
  let A : ℝ → ℝ := fun r ↦ aHat pRadHat (δ r) (η r)
  let A' : ℝ → ℝ := fun r ↦ partialDelta (aHat pRadHat) (δ r) (η r) * deriv δ r +
      partialEta (aHat pRadHat) (δ r) (η r) * deriv η r
  have hF_eq : ∀ r ∈ Set.Ioo (0 : ℝ) r₁, A r * deriv δ r = F r := fun r hr ↦ by
    have hrO := hIoo1 hr; have hrm := staticIntervalOpen_subset_staticInterval R hrO
    change aHat pRadHat (δ r) (η r) * deriv δ r = _
    rw [hsol.2.2.2.2 r hrO]; dsimp only [F, N, c, η]
    rw [staticElasticNum_eq_bHat_mul hel (hsol.2.2.2.1 r hrm) (hsol.avgDensityStatic_pos hrm)]; ring
  have hF_tend : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have ht := (hA_tend.mul hderiv_zero).congr'
      (eventually_of_mem (Ioo_mem_nhdsGT hr₁pos) fun r hr ↦ hF_eq r hr)
    rwa [mul_zero] at ht
  have hA'_tend : Tendsto A' (𝓝[>] 0) (𝓝 0) := by
    have ht := (hdA_tend.mul hderiv_zero).add (heA_tend.mul heta'_zero)
    rwa [mul_zero, mul_zero, add_zero] at ht
  have hF'_tend : Tendsto F' (𝓝[>] 0) (𝓝 (-c * δ 0 ^ 2)) := by
    have h1 := ((hdN_tend.mul hderiv_div).add (heN_tend.mul heta_deriv_div)).sub hN_div_sq
    rw [zero_mul, zero_mul, add_zero, sub_zero] at h1
    have h2 := ((hηt.mul hδt).add (hid0.mul ((heta'_zero.mul hδt).add
      (hηt.mul hderiv_zero)))).const_mul c
    rw [show c * (δ 0 * δ 0 + 0 * (0 * δ 0 + δ 0 * 0)) = c * δ 0 ^ 2 by ring] at h2
    have ht := h1.sub h2
    rwa [show (0 : ℝ) - c * δ 0 ^ 2 = -c * δ 0 ^ 2 by ring] at ht
  have hδ''_eq : ∀ r ∈ Set.Ioo (0 : ℝ) r₁,
      deriv (deriv δ) r = (F' r * A r - F r * A' r) / A r ^ 2 := fun r hr ↦ by
    have hrO := hIoo1 hr; have hrm := staticIntervalOpen_subset_staticInterval R hrO
    have hδp : 0 < δ r := hsol.2.2.2.1 r hrm; have hηp : 0 < η r := hsol.avgDensityStatic_pos hrm
    have hδd := (hsol.differentiableAt_open hrO).hasDerivAt
    have hηd : HasDerivAt η (deriv η r) r :=
      (hsol.hasDerivAt_avgDensityStatic hrO).deriv ▸ hsol.hasDerivAt_avgDensityStatic hrO
    have hNd := hasDerivAt_uncurry_comp (diffAt_uncurry_pos le_rfl hN_c1 hδp hηp) hδd hηd
    have hAd := hasDerivAt_uncurry_comp (diffAt_uncurry_pos le_rfl hel.contDiffOn_aHat hδp hηp)
      hδd hηd
    have hNdiv : HasDerivAt (fun s ↦ N (δ s) (η s) / s)
        (partialDelta N (δ r) (η r) * (deriv δ r / r) +
          partialEta N (δ r) (η r) * (deriv η r / r) - N (δ r) (η r) / r ^ 2) r :=
      (hNd.fun_div (hasDerivAt_id' r) hr.1.ne').congr_deriv (by field_simp [hr.1.ne']; ring)
    have hgrav : HasDerivAt (fun s ↦ c * s * η s * δ s)
        (c * (η r * δ r + r * (deriv η r * δ r + η r * deriv δ r))) r :=
      ((((hasDerivAt_id' r).const_mul c).fun_mul hηd).fun_mul hδd).congr_deriv (by ring)
    have hquot : HasDerivAt (fun s ↦ F s / A s) ((F' r * A r - F r * A' r) / A r ^ 2) r :=
      ((hNdiv.fun_sub hgrav).fun_div hAd (hA_nz1 r ⟨hr.1.le, hr.2.le⟩)).congr_deriv
        (by dsimp only [F, F', A, A']; ring)
    have hev : deriv δ =ᶠ[𝓝 r] fun s ↦ F s / A s := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      rw [← hF_eq s hs, mul_div_cancel_left₀ _ (hA_nz1 s ⟨hs.1.le, hs.2.le⟩)]
    exact hev.deriv_eq.trans hquot.deriv
  have hlim : (-c * δ 0 ^ 2 * aHat pRadHat (δ 0) (δ 0) - 0 * 0) /
      aHat pRadHat (δ 0) (δ 0) ^ 2 = L := by rw [hL]; dsimp only [c]; field_simp [ha0]; ring
  have hq := tendsto_quot_deriv hF_tend hF'_tend hA_tend hA'_tend ha0
  rw [hlim] at hq
  exact hq.congr' (eventually_of_mem (Ioo_mem_nhdsGT hr₁pos) fun r hr ↦ (hδ''_eq r hr).symm)

private lemma contDiffOn_two_Ico_of_deriv_tendsto {δ : ℝ → ℝ} {r₁ L : ℝ} (hr₁pos : 0 < r₁)
    (hdiff_open : ∀ r ∈ Set.Ioo (0 : ℝ) r₁, DifferentiableAt ℝ δ r)
    (hC1_Ioo : ContDiffOn ℝ 1 (deriv δ) (Set.Ioo 0 r₁))
    (hdelta_quad : Tendsto (fun r ↦ (δ r - δ 0) / r ^ 2) (𝓝[>] 0) (𝓝 (L / 2)))
    (hderiv_div : Tendsto (fun r ↦ deriv δ r / r) (𝓝[>] 0) (𝓝 L))
    (hδ''_tend : Tendsto (deriv (deriv δ)) (𝓝[>] 0) (𝓝 L)) :
    ContDiffOn ℝ 2 δ (Set.Ico 0 r₁) := by
  have hid0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hsubI : Set.Ico 0 r₁ \ {0} ⊆ Set.Ioi 0 := fun r hr ↦ lt_of_le_of_ne hr.1.1 (Ne.symm hr.2)
  have hdw_eq : ∀ r ∈ Set.Ioo (0 : ℝ) r₁, derivWithin δ (Set.Ico 0 r₁) r = deriv δ r := fun r hr ↦
    (hdiff_open r hr).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ico 0 r₁ r ⟨hr.1.le, hr.2⟩)
  have hdw_ev : ∀ s ∈ Set.Ioo (0 : ℝ) r₁, derivWithin δ (Set.Ico 0 r₁) =ᶠ[𝓝 s] deriv δ :=
    fun _ hs ↦ eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun x hx ↦ hdw_eq x hx
  have hdw2_eq : ∀ s ∈ Set.Ioo (0 : ℝ) r₁,
      derivWithin (derivWithin δ (Set.Ico 0 r₁)) (Set.Ico 0 r₁) s = deriv (deriv δ) s :=
    fun s hs ↦ by
      have hd := (hC1_Ioo.differentiableOn one_ne_zero s hs).differentiableAt
        (Ioo_mem_nhds hs.1 hs.2)
      rw [(hd.congr_of_eventuallyEq (hdw_ev s hs)).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ico 0 r₁ s ⟨hs.1.le, hs.2⟩), (hdw_ev s hs).deriv_eq]
  have hdw0 : HasDerivWithinAt δ 0 (Set.Ico 0 r₁) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    exact ((show Tendsto (fun r : ℝ ↦ r * ((δ r - δ 0) / r ^ 2)) (𝓝[>] 0) (𝓝 0) by
      simpa using hid0.mul hdelta_quad).mono_left (nhdsWithin_mono _ hsubI)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ by
        have hrp : 0 < r := hsubI hr; rw [slope_def_field, sub_zero]; field_simp [hrp.ne'])
  have hdw_at0 : derivWithin δ (Set.Ico 0 r₁) 0 = 0 :=
    hdw0.derivWithin (uniqueDiffOn_Ico 0 r₁ 0 ⟨le_rfl, hr₁pos⟩)
  have hdw2_0 : HasDerivWithinAt (derivWithin δ (Set.Ico 0 r₁)) L (Set.Ico 0 r₁) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    exact (hderiv_div.mono_left (nhdsWithin_mono _ hsubI)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ by
        rw [slope_def_field, hdw_eq r ⟨hsubI hr, hr.1.2⟩, hdw_at0, sub_zero, sub_zero])
  have hC1_dw : ContDiffOn ℝ 1 (derivWithin δ (Set.Ico 0 r₁)) (Set.Ico 0 r₁) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico 0 r₁)]
    refine ⟨fun r hr ↦ (eq_or_lt_of_le hr.1).elim (fun h ↦ h ▸ hdw2_0.differentiableWithinAt)
      fun hrp ↦ ((hC1_Ioo.differentiableOn one_ne_zero r ⟨hrp, hr.2⟩).differentiableAt
        (Ioo_mem_nhds hrp hr.2) |>.congr_of_eventuallyEq (hdw_ev r ⟨hrp, hr.2⟩))
        |>.differentiableWithinAt, fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr.1 with rfl | hrp
    · have hval : derivWithin (derivWithin δ (Set.Ico 0 r₁)) (Set.Ico 0 r₁) 0 = L :=
        hdw2_0.derivWithin (uniqueDiffOn_Ico 0 r₁ 0 ⟨le_rfl, hr₁pos⟩)
      have htend := hδ''_tend.congr' (eventually_of_mem (Ioo_mem_nhdsGT hr₁pos) fun s hs ↦
        (hdw2_eq s hs).symm)
      have hsub : Set.Ico 0 r₁ ⊆ insert (0 : ℝ) (Set.Ioi 0) := fun x hx ↦
        (eq_or_lt_of_le hx.1).elim (fun h ↦ Or.inl h.symm) Or.inr
      refine (tendsto_sup.mpr ⟨tendsto_pure_nhds _ 0, hval.symm ▸ htend⟩).mono_left ?_
      rw [← nhdsWithin_insert]; exact nhdsWithin_mono 0 hsub
    · have hcontO := ((contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mp hC1_Ioo).2
      have hev : derivWithin (derivWithin δ (Set.Ico 0 r₁)) (Set.Ico 0 r₁) =ᶠ[𝓝 r]
          derivWithin (deriv δ) (Set.Ioo 0 r₁) :=
        eventually_of_mem (Ioo_mem_nhds hrp hr.2) fun s hs ↦ by
          rw [hdw2_eq s hs, derivWithin_of_isOpen isOpen_Ioo hs]
      exact ((hcontO.continuousAt (Ioo_mem_nhds hrp hr.2)).congr hev.symm).continuousWithinAt
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 r₁)]
  exact ⟨fun r hr ↦ (eq_or_lt_of_le hr.1).elim (fun h ↦ h ▸ hdw0.differentiableWithinAt)
      fun hrp ↦ (hdiff_open r ⟨hrp, hr.2⟩).differentiableWithinAt,
    fun h ↦ absurd h (by simp), hC1_dw⟩

/-- Lemma `\label{propostatic}`(i) (`Polytropic_prestressed12.tex`, lines 1251–1254):
if `\widehat{a}(δ(0), δ(0)) ≠ 0`, then `δ` is strongly regular, satisfies a local linear
derivative bound `|δ'(r)| ≤ C r` near `0`, is `C²` on `[0, r₁)` for some `r₁ > 0`, and obeys the
exact center second-derivative limits `δ''(0) = -(4πG/3) K² δ(0)² / \widehat{a}(δ(0), δ(0))` and
`η''(0) = (3 / 5) δ''(0)`. -/
theorem IsStaticElasticSol.stronglyRegular_and_secondDeriv {G K κ ν : ℝ}
    {pRadHat pTanHat : ℝ → ℝ → ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRadHat pTanHat)
    (hsol : IsStaticElasticSol G K pRadHat pTanHat R δ)
    (ha0 : aHat pRadHat (δ 0) (δ 0) ≠ 0) :
    let L := -(4 * Real.pi * G / 3) * K ^ 2 * δ 0 ^ 2 / aHat pRadHat (δ 0) (δ 0)
    IsStronglyRegularStaticElasticSol G K pRadHat pTanHat R δ ∧
    (∃ r₁ > (0 : ℝ), (r₁ : WithTop ℝ) < R ∧ r₁ ≤ 1 ∧ ∃ C > (0 : ℝ),
      ∀ r ∈ Set.Ioo (0 : ℝ) r₁, |deriv δ r| ≤ C * r) ∧
    (∃ r₁ > (0 : ℝ), (r₁ : WithTop ℝ) < R ∧ ContDiffOn ℝ 2 δ (Set.Ico 0 r₁)) ∧
    Tendsto (fun r ↦ deriv δ r / r) (𝓝[>] 0) (𝓝 L) ∧
    Tendsto (fun r ↦ deriv (avgDensityStatic δ) r / r) (𝓝[>] 0) (𝓝 ((3 / 5) * L)) ∧
    Tendsto (deriv (deriv δ)) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨hsr, ⟨r₁, hr₁pos, hr₁R, hA_nz1⟩, hderiv_div, hdelta_quad, heta_quad, heta_deriv_div⟩ :=
    staticElasticSol_first_order hel hsol ha0
  have hδ''_tend := staticElasticSol_second_deriv_limit hel hsol ha0 hr₁pos hr₁R hA_nz1 rfl
    hderiv_div hdelta_quad heta_quad heta_deriv_div
  have hIoo1_sub : Set.Ioo 0 r₁ ⊆ staticIntervalOpen R := fun r hr ↦
    ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hr₁R.le⟩
  have hC2 : ContDiffOn ℝ 2 δ (Set.Ico 0 r₁) :=
    contDiffOn_two_Ico_of_deriv_tendsto hr₁pos
      (fun r hr ↦ hsol.differentiableAt_open (hIoo1_sub hr))
      (staticElasticSol_deriv_contDiffOn_open hel hsol isOpen_Ioo hIoo1_sub
        fun r hr ↦ hA_nz1 r ⟨hr.1.le, hr.2.le⟩)
      hdelta_quad hderiv_div hδ''_tend
  set L : ℝ := -(4 * Real.pi * G / 3) * K ^ 2 * δ 0 ^ 2 / aHat pRadHat (δ 0) (δ 0)
  have hlin : ∃ r₂ > (0 : ℝ), (r₂ : WithTop ℝ) < R ∧ r₂ ≤ 1 ∧ ∃ C > (0 : ℝ),
      ∀ r ∈ Set.Ioo (0 : ℝ) r₂, |deriv δ r| ≤ C * r := by
    obtain ⟨d, hd, hcl⟩ := Metric.tendsto_nhdsWithin_nhds.mp hderiv_div 1 zero_lt_one
    refine ⟨min (min d 1) r₁, lt_min (lt_min hd zero_lt_one) hr₁pos,
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (min_le_right _ _)) hr₁R,
      (min_le_left _ _).trans (min_le_right _ _), |L| + 1, by positivity, fun r hr ↦ ?_⟩
    have hdist : dist r 0 < d := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact lt_of_lt_of_le hr.2 ((min_le_left _ _).trans (min_le_left _ _))
    have habs : |deriv δ r / r - L| < 1 := by simpa [Real.dist_eq] using hcl hr.1 hdist
    have hdiv_le : |deriv δ r / r| ≤ |L| + 1 := by
      calc |deriv δ r / r| = |(deriv δ r / r - L) + L| := by ring_nf
        _ ≤ |deriv δ r / r - L| + |L| := abs_add_le _ _
        _ ≤ |L| + 1 := by linarith
    rwa [abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1] at hdiv_le
  exact ⟨hsr, hlin, ⟨r₁, hr₁pos, hr₁R, hC2⟩, hderiv_div, heta_deriv_div, hδ''_tend⟩

/-- Linear derivative bound `|δ'(r)| ≤ C r` on any interval `(0, r₂)` with `r₂ < R`
(Lemma `\label{propostatic}`(i)). -/
theorem IsStaticElasticSol.deriv_abs_le_mul_on_Ioo {G K κ ν : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    {R : WithTop ℝ} {δ : ℝ → ℝ} (hel : IsElasticConstitutive κ ν pRadHat pTanHat)
    (hsol : IsStaticElasticSol G K pRadHat pTanHat R δ)
    (ha0 : aHat pRadHat (δ 0) (δ 0) ≠ 0) {r₂ : ℝ} (hr₂R : (r₂ : WithTop ℝ) < R) :
    ∃ C > (0 : ℝ), ∀ r ∈ Set.Ioo (0 : ℝ) r₂, |deriv δ r| ≤ C * r := by
  obtain ⟨r₁, hr₁pos, _, _, C₁, hC₁pos, hbdd₁⟩ :=
    (hsol.stronglyRegular_and_secondDeriv hel ha0).2.1
  rcases le_or_gt r₂ r₁ with hle | hlt
  · exact ⟨C₁, hC₁pos, fun r hr ↦ hbdd₁ r ⟨hr.1, lt_of_lt_of_le hr.2 hle⟩⟩
  · have hsub : Set.Icc (r₁ / 2) r₂ ⊆ staticIntervalOpen R := fun r hr ↦
      ⟨lt_of_lt_of_le (half_pos hr₁pos) hr.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hr.2) hr₂R⟩
    have hcO := ((contDiffOn_one_iff_derivWithin (isOpen_staticIntervalOpen R).uniqueDiffOn).mp
      hsol.2.2.1).2
    have hcont : ContinuousOn (fun r ↦ deriv δ r / r) (Set.Icc (r₁ / 2) r₂) :=
      ((hcO.mono hsub).congr fun r hr ↦
        (derivWithin_of_isOpen (isOpen_staticIntervalOpen R) (hsub hr)).symm).div
        continuousOn_id fun r hr ↦ (lt_of_lt_of_le (half_pos hr₁pos) hr.1).ne'
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁pos (le_max_left _ _), fun r hr ↦ ?_⟩
    rcases lt_or_ge r r₁ with h1 | h2
    · exact (hbdd₁ r ⟨hr.1, h1⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1.le)
    · have hmem : r ∈ Set.Icc (r₁ / 2) r₂ := ⟨by linarith, hr.2.le⟩
      have hdiv : |deriv δ r / r| ≤ C₂ := hC₂ r hmem
      rw [abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1] at hdiv
      exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.1.le)

/-- Global `C²` regularity on `[0, R)` when `\widehat{a}(δ(r), η(r)) ≠ 0` everywhere on `[0, R)`
(Lemma `\label{propostatic}`(i)). -/
theorem IsStaticElasticSol.contDiffOn_two {G K κ ν : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    {R : WithTop ℝ} {δ : ℝ → ℝ} (hel : IsElasticConstitutive κ ν pRadHat pTanHat)
    (hsol : IsStaticElasticSol G K pRadHat pTanHat R δ)
    (ha : ∀ r ∈ staticInterval R, aHat pRadHat (δ r) (avgDensityStatic δ r) ≠ 0) :
    ContDiffOn ℝ 2 δ (staticInterval R) := by
  have ha0 : aHat pRadHat (δ 0) (δ 0) ≠ 0 := by
    simpa [avgDensityStatic_zero] using ha 0 (zero_mem_staticInterval hsol.1)
  obtain ⟨r₁, hr₁pos, hr₁R, hC2_loc⟩ := (hsol.stronglyRegular_and_secondDeriv hel ha0).2.2.1
  have hC1_open : ContDiffOn ℝ 1 (deriv δ) (staticIntervalOpen R) :=
    staticElasticSol_deriv_contDiffOn_open hel hsol (isOpen_staticIntervalOpen R) Subset.rfl
      fun r hr ↦ ha r (staticIntervalOpen_subset_staticInterval R hr)
  have hC2_open : ContDiffOn ℝ 2 δ (staticIntervalOpen R) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen (isOpen_staticIntervalOpen R)]
    exact ⟨hsol.2.2.1.differentiableOn one_ne_zero, fun h ↦ absurd h (by simp), hC1_open⟩
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hrp
  · have hnhds : Set.Ico (0 : ℝ) r₁ ∈ 𝓝[staticInterval R] (0 : ℝ) :=
      mem_of_superset (inter_mem_nhdsWithin (staticInterval R) (Iio_mem_nhds hr₁pos))
        fun s hs ↦ ⟨hs.1.1, hs.2⟩
    exact (hC2_loc 0 ⟨le_rfl, hr₁pos⟩).mono_of_mem_nhdsWithin hnhds
  · exact (hC2_open.contDiffAt
      ((isOpen_staticIntervalOpen R).mem_nhds ⟨hrp, hr.2⟩)).contDiffWithinAt

/-- Lemma `\label{propostatic}`(ii) (`Polytropic_prestressed12.tex`, line 1264):
if `G > 0`, `K > 0`, and `\widehat{a}(d, d) > 0` for all `d > 0`, then `δ(r) < η(r)` and
`η'(r) < 0` for all `r ∈ (0, R)`. -/
theorem IsStaticElasticSol.lt_avgDensityStatic_and_deriv_neg {G K κ ν : ℝ}
    {pRadHat pTanHat : ℝ → ℝ → ℝ} {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRadHat pTanHat) (hG : 0 < G) (hK : 0 < K)
    (hadiag : ∀ d > 0, 0 < aHat pRadHat d d)
    (hsol : IsStaticElasticSol G K pRadHat pTanHat R δ) :
    ∀ r ∈ staticIntervalOpen R, δ r < avgDensityStatic δ r ∧ deriv (avgDensityStatic δ) r < 0 := by
  let η : ℝ → ℝ := avgDensityStatic δ
  let v : ℝ → ℝ := fun r ↦ η r - δ r
  have ha0_pos : 0 < aHat pRadHat (δ 0) (δ 0) := hadiag (δ 0) hsol.pos_zero
  have hreg := hsol.stronglyRegular_and_secondDeriv hel ha0_pos.ne'
  set L : ℝ := -(4 * Real.pi * G / 3) * K ^ 2 * δ 0 ^ 2 / aHat pRadHat (δ 0) (δ 0)
  have hL_neg : L < 0 := by
    dsimp only [L]
    have hnum : 0 < (4 * Real.pi * G / 3) * K ^ 2 * δ 0 ^ 2 := by
      have hδ0 := hsol.pos_zero; positivity
    have : -(4 * Real.pi * G / 3) * K ^ 2 * δ 0 ^ 2 =
        -((4 * Real.pi * G / 3) * K ^ 2 * δ 0 ^ 2) := by ring
    rw [this, neg_div]
    exact neg_neg_of_pos (div_pos hnum ha0_pos)
  have hv_quad : Tendsto (fun r ↦ v r / r ^ 2) (𝓝[>] 0) (𝓝 (-(1 / 5) * L)) := by
    obtain ⟨rₐ, hrₐ, hrₐR⟩ := exists_pos_lt_of_pos_withTop hsol.1
    have hev : (fun r ↦ v r / r ^ 2) =ᶠ[𝓝[>] 0] fun r ↦ -(deriv η r / r) / 3 := by
      filter_upwards [Ioo_mem_nhdsGT hrₐ] with r hr
      rw [(hsol.hasDerivAt_avgDensityStatic ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2)
        hrₐR.le⟩).deriv]
      dsimp only [η, v]; field_simp [hr.1.ne']
    have hlim : -((3 / 5) * L) / 3 = -(1 / 5) * L := by ring
    exact (hlim ▸ (hreg.2.2.2.2.1.neg.div_const 3)).congr' hev.symm
  have hpos_lim : 0 < -(1 / 5) * L := by linarith
  obtain ⟨ε₀, hε₀, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    (hv_quad.eventually (Ioi_mem_nhds hpos_lim))
  have hv_pos : ∀ r ∈ staticIntervalOpen R, 0 < v r := fun r hr ↦ by
    by_contra hle; push Not at hle
    let a : ℝ := min (ε₀ / 2) (r / 2)
    have ha_pos : 0 < a := lt_min (half_pos hε₀) (half_pos hr.1)
    have har : a < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr.1)
    let S : Set ℝ := {s ∈ Set.Icc a r | v s ≤ 0}
    have hv_Icc : ContinuousOn v (Set.Icc a r) :=
      (hsol.continuousOn_avgDensityStatic.sub hsol.2.1).mono fun s hs ↦
        ⟨ha_pos.le.trans hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) hr.2⟩
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hv_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (fun _ hs ↦ hs.1)
    obtain ⟨r₀, hr₀S, hr₀min⟩ := hS_comp.exists_isMinOn ⟨r, ⟨har.le, le_rfl⟩, hle⟩ continuousOn_id
    have hr₀O : r₀ ∈ staticIntervalOpen R :=
      ⟨ha_pos.trans_le hr₀S.1.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hr₀S.1.2) hr.2⟩
    have hv_gt_left : ∀ s ∈ Set.Ioo 0 r₀, 0 < v s := fun s hs ↦ by
      by_cases hsa : s < a
      · have hsB : s ∈ Metric.ball 0 ε₀ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
          exact hsa.trans (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀))
        exact (div_pos_iff_of_pos_right (sq_pos_of_pos hs.1)).mp (hsmall ⟨hsB, hs.1⟩)
      · push Not at hsa; by_contra hsle; push Not at hsle
        have hmin : r₀ ≤ s := hr₀min ⟨⟨hsa, hs.2.le.trans hr₀S.1.2⟩, hsle⟩
        linarith [hs.2]
    have hv_r₀_ge : 0 ≤ v r₀ := ge_of_tendsto
      ((((hsol.continuousOn_avgDensityStatic.sub hsol.2.1).mono
        (staticIntervalOpen_subset_staticInterval R)).continuousAt
        ((isOpen_staticIntervalOpen R).mem_nhds hr₀O)).tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hr₀O.1) fun s hs ↦ (hv_gt_left s hs).le)
    have hv_r₀_eq : v r₀ = 0 := le_antisymm hr₀S.2 hv_r₀_ge
    have hδ_eq_η : δ r₀ = η r₀ := by dsimp only [v] at hv_r₀_eq; linarith
    have hηpos : 0 < η r₀ := hsol.avgDensityStatic_pos
      (staticIntervalOpen_subset_staticInterval R hr₀O)
    have ha_r₀ : 0 < aHat pRadHat (η r₀) (η r₀) := hadiag (η r₀) hηpos
    have hode := hsol.2.2.2.2 r₀ hr₀O
    change aHat pRadHat (δ r₀) (η r₀) * deriv δ r₀ =
      (bHat pRadHat pTanHat (δ r₀) (η r₀) / r₀) * (η r₀ - δ r₀) -
        (4 * Real.pi * G / 3) * K ^ 2 * r₀ * η r₀ * δ r₀ at hode
    rw [hδ_eq_η, sub_self, mul_zero, zero_sub] at hode
    have hδ'_eq : deriv δ r₀ =
        -((4 * Real.pi * G / 3) * K ^ 2 * r₀ * η r₀ ^ 2 / aHat pRadHat (η r₀) (η r₀)) := by
      have hdiv := congrArg (fun x ↦ x / aHat pRadHat (η r₀) (η r₀)) hode
      rw [mul_div_cancel_left₀ _ ha_r₀.ne'] at hdiv
      rw [hdiv]; ring
    have hv_der : HasDerivAt v (-deriv δ r₀) r₀ := by
      refine ((hsol.hasDerivAt_avgDensityStatic hr₀O).sub
        (hsol.differentiableAt_open hr₀O).hasDerivAt).congr_deriv ?_
      change -(3 / r₀) * (η r₀ - δ r₀) - deriv δ r₀ = -deriv δ r₀
      rw [hδ_eq_η]; ring
    have hv'_pos : 0 < -deriv δ r₀ := by
      rw [hδ'_eq, neg_neg]
      have hr₀p : 0 < r₀ := hr₀O.1; positivity
    have hv'_le : -deriv δ r₀ ≤ 0 := by
      have hsub : Set.Iio r₀ ⊆ ({r₀} : Set ℝ)ᶜ := fun _ hs ↦ ne_of_lt hs
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hv_der).mono_left (nhdsWithin_mono r₀ hsub)
      exact le_of_tendsto hsl <| Filter.mem_of_superset (Ioo_mem_nhdsLT hr₀O.1) fun s hs ↦ by
        change slope v r₀ s ≤ 0; rw [slope_def_field, hv_r₀_eq, sub_zero]
        exact (div_neg_of_pos_of_neg (hv_gt_left s hs) (sub_neg.mpr hs.2)).le
    linarith
  intro r hr
  have hvpos : 0 < v r := hv_pos r hr
  refine ⟨by dsimp only [v] at hvpos; linarith, ?_⟩
  rw [(hsol.hasDerivAt_avgDensityStatic hr).deriv]
  have h3r : 0 < 3 / r := div_pos (by norm_num) hr.1
  dsimp only [η, v] at hvpos ⊢; nlinarith

/-- Lemma `\label{propostatic}`(iii) (`Polytropic_prestressed12.tex`, line 1265):
under the hypotheses of part (ii) together with the weak Baker–Ericksen inequality,
`pRadHat (δ r) (avgDensityStatic δ r) ≤ pTanHat (δ r) (avgDensityStatic δ r)` for all
`r ∈ [0, R)`. -/
theorem IsStaticElasticSol.pRad_le_pTan {G K κ ν : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ}
    {R : WithTop ℝ} {δ : ℝ → ℝ} (hel : IsElasticConstitutive κ ν pRadHat pTanHat)
    (hG : 0 < G) (hK : 0 < K) (hadiag : ∀ d > 0, 0 < aHat pRadHat d d)
    (hBE : SatisfiesWeakBakerEricksen pRadHat pTanHat)
    (hsol : IsStaticElasticSol G K pRadHat pTanHat R δ) :
    ∀ r ∈ staticInterval R,
      pRadHat (δ r) (avgDensityStatic δ r) ≤ pTanHat (δ r) (avgDensityStatic δ r) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hrp
  · rw [avgDensityStatic_zero]; exact (hel.pRad_diag_eq_pTan hsol.pos_zero).le
  · have hlt := (hsol.lt_avgDensityStatic_and_deriv_neg hel hG hK hadiag r ⟨hrp, hr.2⟩).1
    exact (satisfiesWeakBakerEricksen_iff_le hel).mp hBE (δ r) (hsol.2.2.2.1 r hr)
      (avgDensityStatic δ r) hlt.le

end PropoStatic

end Papers.arxiv_2104_11126
