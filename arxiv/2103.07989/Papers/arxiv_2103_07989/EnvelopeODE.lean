module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2103_07989.EndemicContinuum

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Reduced Upper-Envelope Planar SIR ODE, Global Stability, and Focus Crossing

Formalization of the reduced planar ODE driven by the upper reproduction envelope `R̂⁰(I)`
(`\label{r0model'}`) from §3.5 and Appendix 6.4 of Dmitrii Rachinskii and Samiha Rouf
(`arXiv:2103.07989v1`), under standard Lean axioms:

- Reduced vector field `envelopeSIRField`, equilibria `E_*` and unique positive equilibrium `E₀`,
  local Lipschitz regularity, globally Lipschitz `clampedEnvelopeSIRField` agreeing on
  `[-1, 2] × [-1, 2]`, positive invariance (`closedPosQuadrant`, `openPosQuadrant`, `sirSimplex`),
  and global forward well-posedness.
- FTC differentiability of `R̂⁰`, `envelopeSIRJacobian`, unconditional saddle instability at `E_*`,
  focus/node predicates (`IsEnvelopeFocus`, `IsEnvelopeNode`) with eigenvalue characterizations,
  and uniform-density focus/node witnesses.
- Unconditional global Lyapunov stability (`endemicContinuumEq_zero_isLyapunovStable`,
  `endemicContinuumEq_zero_isGloballyAsymptoticallyStableIn_openPosQuadrant`) for `0 < ρ < 1`.
- Focus first-crossing theorem (`exists_nullcline_crossing_of_isEnvelopeFocus`, Appendix 6.4,
  line 1058) with strict `I`-monotonicity up to crossing and overshoot `E₀.1 < (x t_M).1`.

## Source correspondence & errata

- Source: `Paper_copy.tex` (`arXiv:2103.07989v1`), §3.5 and
  Appendix 6.4 (`\label{r0model'}`, line 1058). No source discrepancies in this submodule.
-/

public section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2103_07989

/-! ### 1. Reduced Upper-Envelope SIR Vector Field and Equilibria (`\label{r0model'}`) -/

section FieldAndEquilibria

/-- Reduced planar SIR vector field driven by the upper reproduction envelope `R̂⁰(I)`:
`I' = R̂⁰(I) S I - I`, `S' = -R̂⁰(I) S I - ρ S + ρ` (`\label{r0model'}`). -/
noncomputable def envelopeSIRField (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  normSIRField (upperEnvelopeR0 Rnat Rint q p.1) ρ p

theorem envelopeSIRField_def (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    envelopeSIRField Rnat Rint ρ q p = normSIRField (upperEnvelopeR0 Rnat Rint q p.1) ρ p := by rfl

@[simp, grind =]
theorem envelopeSIRField_fst (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (envelopeSIRField Rnat Rint ρ q p).1 =
      upperEnvelopeR0 Rnat Rint q p.1 * p.2 * p.1 - p.1 := by rfl

@[simp, grind =]
theorem envelopeSIRField_snd (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (envelopeSIRField Rnat Rint ρ q p).2 =
      -upperEnvelopeR0 Rnat Rint q p.1 * p.2 * p.1 - ρ * p.2 + ρ := by rfl

/-- The infection-free state `E_* = (0, 1)` is an equilibrium of `envelopeSIRField`. -/
theorem envelopeSIRField_infectionFreeEq (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) :
    envelopeSIRField Rnat Rint ρ q infectionFreeEq = 0 := by
  rw [envelopeSIRField_def, normSIRField_infectionFreeEq]

private lemma endemicContinuumEq_zero_rels {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
    E₀.1 = endemicContinuumI hRint hR hρ hρ₁ hq 0 ∧ E₀.2 = 1 / upperEnvelopeR0 Rnat Rint q E₀.1 ∧
      E₀.2 = 1 - E₀.1 / ρ ∧ E₀.1 + ρ * E₀.2 = ρ ∧ upperEnvelopeR0 Rnat Rint q E₀.1 * E₀.2 = 1 := by
  intro E₀; have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hfst := endemicContinuumEq_fst hRint hR hρ hρ₁ hq h0
  have hS0 : E₀.2 = 1 / upperEnvelopeR0 Rnat Rint q E₀.1 := by
    dsimp [E₀]; rw [endemicContinuumEq_snd, endemicContinuumR0_def, thetaEnvelopeR0_zero, ← hfst]
  have hSsub : E₀.2 = 1 - E₀.1 / ρ := by
    dsimp [E₀]; rw [endemicContinuumEq_snd_eq_sub_div hRint hR hρ hρ₁ hq h0, ← hfst]
  have hR0 : 0 < upperEnvelopeR0 Rnat Rint q E₀.1 := by
    linarith [envelopeR0_bounds hR.le hq E₀.1]
  exact ⟨hfst, hS0, hSsub, by rw [hSsub]; field_simp [hρ.ne']; ring,
    by rw [hS0]; exact mul_one_div_cancel hR0.ne'⟩

/-- `E₀ = endemicContinuumEq ... 0` lies in `openPosQuadrant`. -/
theorem endemicContinuumEq_zero_mem_openPosQuadrant {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    endemicContinuumEq hRint hR hρ hρ₁ hq 0 ∈ openPosQuadrant := by
  have hr := endemicContinuumEq_zero_rels hRint hR hρ hρ₁ hq
  have hIoo := endemicContinuumI_mem_Ioo hRint hR hρ hρ₁ hq ⟨le_rfl, zero_le_one⟩
  have hb := envelopeR0_bounds hR.le hq (endemicContinuumEq hRint hR hρ hρ₁ hq 0).1
  rw [mem_openPosQuadrant_iff, hr.1, hr.2.1]; exact ⟨hIoo.1, div_pos zero_lt_one (by linarith)⟩

/-- `E₀ = endemicContinuumEq ... 0` lies in `sirSimplex`. -/
theorem endemicContinuumEq_zero_mem_sirSimplex {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    endemicContinuumEq hRint hR hρ hρ₁ hq 0 ∈ sirSimplex := by
  set E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
  have hr := endemicContinuumEq_zero_rels hRint hR hρ hρ₁ hq
  have hpos := mem_openPosQuadrant_iff.mp <|
    endemicContinuumEq_zero_mem_openPosQuadrant hRint hR hρ hρ₁ hq
  rw [mem_sirSimplex_iff]
  exact ⟨hpos.1.le, hpos.2.le, by
    linarith [(le_div_iff₀ hρ).mpr (by nlinarith [hpos.1] : E₀.1 * ρ ≤ E₀.1), hr.2.2.1]⟩

/-- `E₀ = endemicContinuumEq ... 0` is an equilibrium of `envelopeSIRField`, and is the unique
equilibrium of `envelopeSIRField` in `openPosQuadrant`. -/
theorem envelopeSIRField_endemicContinuumEq_zero {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
    envelopeSIRField Rnat Rint ρ q E₀ = 0 ∧
      ∀ p ∈ openPosQuadrant, envelopeSIRField Rnat Rint ρ q p = 0 ↔ p = E₀ := by
  intro E₀; have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hr := endemicContinuumEq_zero_rels hRint hR hρ hρ₁ hq
  have hE₀_zero : envelopeSIRField Rnat Rint ρ q E₀ = 0 := by
    ext <;> simp only [envelopeSIRField_fst, envelopeSIRField_snd, Prod.fst_zero, Prod.snd_zero]
    · linear_combination E₀.1 * hr.2.2.2.2
    · linear_combination -E₀.1 * hr.2.2.2.2 - hr.2.2.2.1
  refine ⟨hE₀_zero, fun p hp ↦ ⟨fun hpz ↦ ?_, fun hpeq ↦ hpeq ▸ hE₀_zero⟩⟩
  rw [mem_openPosQuadrant_iff] at hp
  have hz1 : upperEnvelopeR0 Rnat Rint q p.1 * p.2 * p.1 - p.1 = 0 := by
    simpa using congrArg Prod.fst hpz
  have hz2 : -upperEnvelopeR0 Rnat Rint q p.1 * p.2 * p.1 - ρ * p.2 + ρ = 0 := by
    simpa using congrArg Prod.snd hpz
  set R_p := upperEnvelopeR0 Rnat Rint q p.1
  have hRp : 1 < R_p := by linarith [envelopeR0_bounds hR.le hq p.1]
  have hRS : R_p * p.2 = 1 := by
    linarith [(mul_eq_zero.mp (show (R_p * p.2 - 1) * p.1 = 0 by linarith)).resolve_right hp.1.ne']
  have hp2 : p.2 = 1 / R_p := by field_simp [(zero_lt_one.trans hRp).ne']; linarith
  have hp1 : p.1 = (1 - 1 / R_p) * ρ := by rw [← hp2]; linarith [hRS, hz2]
  have hp1_eq : p.1 = endemicContinuumI hRint hR hρ hρ₁ hq 0 :=
    (endemicContinuumI_eq_iff hRint hR hρ hρ₁ hq h0
      ⟨hp.1.le, by nlinarith [div_pos zero_lt_one (zero_lt_one.trans hRp)]⟩).mpr
      (by rw [endemicBalanceFn_def, thetaEnvelopeR0_zero]; dsimp [R_p] at hp1; linarith)
  exact Prod.ext (hp1_eq.trans hr.1.symm)
    (by dsimp [E₀, R_p] at hp2 ⊢
        rw [endemicContinuumEq_snd, endemicContinuumR0_def, thetaEnvelopeR0_zero, ← hp1_eq, hp2])

end FieldAndEquilibria

/-! ### 2. Regularity, Clamped Global Vector Field, Invariance, and Well-Posedness -/

section RegularityAndWellPosedness

private noncomputable def envBallLip (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (B : ℝ) : ℝ :=
  |Rnat - Rint| * preisachSup q * B ^ 2 + 2 * (|Rnat| + |Rnat - Rint|) * B + 1 + |ρ|

private lemma dist_envelopeSIRField_le_on_closedBall (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {B : ℝ} (hB : 0 ≤ B) {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ closedBall (0 : ℝ × ℝ) B) (hp₂ : p₂ ∈ closedBall (0 : ℝ × ℝ) B) :
    dist (envelopeSIRField Rnat Rint ρ q p₁) (envelopeSIRField Rnat Rint ρ q p₂) ≤
      envBallLip Rnat Rint ρ q B * dist p₁ p₂ := by
  rw [mem_closedBall_zero_iff] at hp₁ hp₂
  have h11 : |p₁.1| ≤ B := (le_max_left _ _).trans hp₁
  have h12 : |p₁.2| ≤ B := (le_max_right _ _).trans hp₁
  have h22 : |p₂.2| ≤ B := (le_max_right _ _).trans hp₂
  have hd1 : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := le_max_left _ _
  have hd2 : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := le_max_right _ _
  set R₁ := upperEnvelopeR0 Rnat Rint q p₁.1; set R₂ := upperEnvelopeR0 Rnat Rint q p₂.1
  have hR_bd : |R₂| ≤ |Rnat| + |Rnat - Rint| := by
    have hu0 := setIntegral_preisachUpperSubtriangle_nonneg hq p₂.1
    have hu1 : ∫ α in preisachUpperSubtriangle p₂.1, q α ≤ 1 := by
      linarith [setIntegral_partition_preisachTriangle hq p₂.1,
        setIntegral_preisachMiddleRect_nonneg hq p₂.1,
        setIntegral_preisachLowerSubtriangle_nonneg hq p₂.1]
    dsimp [R₂]; rw [upperEnvelopeR0_def]
    have hab := abs_sub Rnat ((Rnat - Rint) * ∫ α in preisachUpperSubtriangle p₂.1, q α)
    rw [abs_mul, abs_of_nonneg hu0] at hab; nlinarith [abs_nonneg (Rnat - Rint)]
  have hsup := hq.preisachSup_nonneg
  have hprod : |R₁ * p₁.2 * p₁.1 - R₂ * p₂.2 * p₂.1| ≤
      (|Rnat - Rint| * preisachSup q * B ^ 2 + 2 * (|Rnat| + |Rnat - Rint|) * B) * dist p₁ p₂ := by
    have t1 : |(R₁ - R₂) * (p₁.2 * p₁.1)| ≤ |Rnat - Rint| * preisachSup q * B ^ 2 * dist p₁ p₂ := by
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul (abs_upperEnvelopeR0_sub_le Rnat Rint hq p₁.1 p₂.1)
        (by nlinarith [abs_nonneg p₁.2, abs_nonneg p₁.1] : |p₁.2| * |p₁.1| ≤ B ^ 2)
        (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hd1
        (by positivity : 0 ≤ |Rnat - Rint| * preisachSup q * B ^ 2)
      linarith
    have t2 : |R₂ * p₁.1 * (p₁.2 - p₂.2)| ≤ (|Rnat| + |Rnat - Rint|) * B * dist p₁ p₂ := by
      rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul hR_bd h11 (abs_nonneg _) (by positivity))
        hd2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have t3 : |R₂ * p₂.2 * (p₁.1 - p₂.1)| ≤ (|Rnat| + |Rnat - Rint|) * B * dist p₁ p₂ := by
      rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul hR_bd h22 (abs_nonneg _) (by positivity))
        hd1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [show R₁ * p₁.2 * p₁.1 - R₂ * p₂.2 * p₂.1 =
      (R₁ - R₂) * (p₁.2 * p₁.1) + R₂ * p₁.1 * (p₁.2 - p₂.2) + R₂ * p₂.2 * (p₁.1 - p₂.1) by ring]
    linarith [abs_add_le ((R₁ - R₂) * (p₁.2 * p₁.1) + R₂ * p₁.1 * (p₁.2 - p₂.2))
      (R₂ * p₂.2 * (p₁.1 - p₂.1)),
      abs_add_le ((R₁ - R₂) * (p₁.2 * p₁.1)) (R₂ * p₁.1 * (p₁.2 - p₂.2))]
  change max |(envelopeSIRField Rnat Rint ρ q p₁).1 - (envelopeSIRField Rnat Rint ρ q p₂).1|
    |(envelopeSIRField Rnat Rint ρ q p₁).2 - (envelopeSIRField Rnat Rint ρ q p₂).2| ≤ _
  refine max_le ?_ ?_
  · rw [envelopeSIRField_fst, envelopeSIRField_fst,
      show (R₁ * p₁.2 * p₁.1 - p₁.1) - (R₂ * p₂.2 * p₂.1 - p₂.1) =
        (R₁ * p₁.2 * p₁.1 - R₂ * p₂.2 * p₂.1) - (p₁.1 - p₂.1) by ring]
    dsimp [envBallLip]
    nlinarith [abs_sub (R₁ * p₁.2 * p₁.1 - R₂ * p₂.2 * p₂.1) (p₁.1 - p₂.1),
      abs_nonneg ρ, dist_nonneg (x := p₁) (y := p₂)]
  · rw [envelopeSIRField_snd, envelopeSIRField_snd,
      show (-R₁ * p₁.2 * p₁.1 - ρ * p₁.2 + ρ) - (-R₂ * p₂.2 * p₂.1 - ρ * p₂.2 + ρ) =
        -(R₁ * p₁.2 * p₁.1 - R₂ * p₂.2 * p₂.1) - ρ * (p₁.2 - p₂.2) by ring]
    have ha := abs_sub (-(R₁ * p₁.2 * p₁.1 - R₂ * p₂.2 * p₂.1)) (ρ * (p₁.2 - p₂.2))
    rw [abs_neg, abs_mul] at ha; dsimp [envBallLip]
    nlinarith [mul_le_mul_of_nonneg_left hd2 (abs_nonneg ρ), dist_nonneg (x := p₁) (y := p₂)]

/-- `envelopeSIRField` is locally Lipschitz on `ℝ × ℝ`. -/
theorem locallyLipschitz_envelopeSIRField (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) : LocallyLipschitz (envelopeSIRField Rnat Rint ρ q) := fun x ↦ by
  let B : ℝ := ‖x‖ + 1; have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsup := hq.preisachSup_nonneg
  exact ⟨⟨envBallLip Rnat Rint ρ q B, by dsimp [envBallLip]; positivity⟩,
    closedBall 0 B, closedBall_mem_nhds_of_mem (by rw [mem_ball_zero_iff]; dsimp [B]; linarith),
    LipschitzOnWith.of_dist_le_mul fun _ hx _ hy ↦
      dist_envelopeSIRField_le_on_closedBall Rnat Rint ρ hq hB hx hy⟩

/-- `envelopeSIRField` is locally Lipschitz on every subset `Ω ⊆ ℝ × ℝ`. -/
theorem locallyLipschitzOn_envelopeSIRField (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) (Ω : Set (ℝ × ℝ)) :
    LocallyLipschitzOn Ω (envelopeSIRField Rnat Rint ρ q) :=
  (locallyLipschitz_envelopeSIRField Rnat Rint ρ hq).locallyLipschitzOn

/-- `envelopeSIRField` is continuous on `ℝ × ℝ`. -/
theorem continuous_envelopeSIRField (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) : Continuous (envelopeSIRField Rnat Rint ρ q) :=
  (locallyLipschitz_envelopeSIRField Rnat Rint ρ hq).continuous

/-- Globally Lipschitz clamped extension of `envelopeSIRField` clamping both coordinates to
`[-1, 2]`, agreeing with `envelopeSIRField` on `[-1, 2] × [-1, 2]` (which contains `sirSimplex` in
its interior) so `TauCeti.flowOfLipschitz` supplies two-sided global trajectories. -/
noncomputable def clampedEnvelopeSIRField (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  envelopeSIRField Rnat Rint ρ q (max (-1) (min 2 p.1), max (-1) (min 2 p.2))

theorem clampedEnvelopeSIRField_def (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    clampedEnvelopeSIRField Rnat Rint ρ q p =
      envelopeSIRField Rnat Rint ρ q (max (-1) (min 2 p.1), max (-1) (min 2 p.2)) := by rfl

/-- Explicit global Lipschitz constant for `clampedEnvelopeSIRField` on `ℝ × ℝ`. -/
noncomputable def clampedEnvelopeSIRLipConst (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) : ℝ≥0 :=
  ⟨max (envBallLip Rnat Rint ρ q 2) 0, le_max_right _ _⟩

/-- `clampedEnvelopeSIRField` is globally Lipschitz on `ℝ × ℝ`. -/
theorem lipschitzWith_clampedEnvelopeSIRField (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) :
    LipschitzWith (clampedEnvelopeSIRLipConst Rnat Rint ρ q)
      (clampedEnvelopeSIRField Rnat Rint ρ q) := by
  have hcl : ∀ u v : ℝ, |max (-1 : ℝ) (min 2 u) - max (-1 : ℝ) (min 2 v)| ≤ |u - v| := fun u v ↦ by
    have hm := abs_min_sub_min_le_max (2 : ℝ) u 2 v
    have hM := abs_max_sub_max_le_max (-1 : ℝ) (min 2 u) (-1) (min 2 v)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (u - v))] at hm
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min 2 u - min 2 v))] at hM; exact hM.trans hm
  refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
  have hc_mem : ∀ p : ℝ × ℝ, (max (-1 : ℝ) (min 2 p.1), max (-1 : ℝ) (min 2 p.2)) ∈
      closedBall (0 : ℝ × ℝ) 2 := fun p ↦ by
    rw [mem_closedBall_zero_iff]
    have hbd : ∀ u : ℝ, |max (-1 : ℝ) (min 2 u)| ≤ 2 := fun u ↦ abs_le.mpr
      ⟨by linarith [le_max_left (-1 : ℝ) (min 2 u)], max_le (by norm_num) (min_le_left 2 u)⟩
    exact max_le (hbd p.1) (hbd p.2)
  have hsup := hq.preisachSup_nonneg
  have hnn : 0 ≤ envBallLip Rnat Rint ρ q 2 := by dsimp [envBallLip]; positivity
  rw [show (clampedEnvelopeSIRLipConst Rnat Rint ρ q : ℝ) = envBallLip Rnat Rint ρ q 2 from
    max_eq_left hnn]
  exact (dist_envelopeSIRField_le_on_closedBall Rnat Rint ρ hq (by norm_num) (hc_mem p₁)
    (hc_mem p₂)).trans (mul_le_mul_of_nonneg_left (max_le ((hcl p₁.1 p₂.1).trans (le_max_left _ _))
      ((hcl p₁.2 p₂.2).trans (le_max_right _ _))) hnn)

/-- `clampedEnvelopeSIRField` coincides with `envelopeSIRField` on `[-1, 2] × [-1, 2]`. -/
theorem clampedEnvelopeSIRField_eq_of_mem_Icc_prod (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2) :
    clampedEnvelopeSIRField Rnat Rint ρ q p = envelopeSIRField Rnat Rint ρ q p := by
  rw [clampedEnvelopeSIRField_def, min_eq_right hp.1.2, max_eq_right hp.1.1,
    min_eq_right hp.2.2, max_eq_right hp.2.1]

/-- `clampedEnvelopeSIRField` coincides with `envelopeSIRField` on `sirSimplex`. -/
theorem clampedEnvelopeSIRField_eq_of_mem_sirSimplex (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ sirSimplex) :
    clampedEnvelopeSIRField Rnat Rint ρ q p = envelopeSIRField Rnat Rint ρ q p := by
  rw [mem_sirSimplex_iff] at hp
  exact clampedEnvelopeSIRField_eq_of_mem_Icc_prod Rnat Rint ρ q
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma envelope_fst_eq_mul_exp_of_Icc {Rnat Rint ρ T : ℝ} {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (envelopeSIRField Rnat Rint ρ q) univ x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t).1 = x₀.1 * Real.exp (∫ s in 0..t, (upperEnvelopeR0 Rnat Rint q (x s).1 * (x s).2 - 1)) :=
  by
  have hg : ContinuousOn (fun s ↦ upperEnvelopeR0 Rnat Rint q (x s).1 * (x s).2 - 1) (Icc 0 T) :=
    (((continuous_upperEnvelopeR0 Rnat Rint hq).comp continuous_fst).comp_continuousOn
      hx.continuousOn |>.mul (continuous_snd.comp_continuousOn hx.continuousOn)).sub
      continuousOn_const
  simpa [smul_eq_mul, hx.apply_zero, mul_comm] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg
      (fun u hu ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
        (hx.hasDerivWithinAt hu)).congr_deriv (by simp; ring)) ⟨le_rfl, hx.nonneg⟩ ht

private lemma envelope_localSol_nonneg {Rnat Rint ρ T : ℝ} (hRint : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ : 0 ≤ ρ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx₀ : x₀ ∈ closedPosQuadrant)
    (hx : ODE.IsLocalForwardODESol (envelopeSIRField Rnat Rint ρ q) univ x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t ∈ closedPosQuadrant := by
  rw [mem_closedPosQuadrant_iff] at hx₀ ⊢
  refine ⟨by rw [envelope_fst_eq_mul_exp_of_Icc hq hx ht]; positivity [hx₀.1], ?_⟩
  by_contra hnot; push Not at hnot
  let Sset : Set ℝ := {s ∈ Icc 0 t | 0 ≤ (x s).2}
  have hx_sub : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono (Icc_subset_Icc_right ht.2)
  have hS_cl : IsClosed Sset :=
    (continuous_snd.comp_continuousOn hx_sub).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let t₀ := sSup Sset
  have ht₀ : t₀ ∈ Sset :=
    hS_cl.csSup_mem ⟨0, ⟨⟨le_rfl, ht.1⟩, by rw [hx.apply_zero]; exact hx₀.2⟩⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀.1.2 (fun h ↦ by linarith [h ▸ ht₀.2])
  have hSn_gt : ∀ r ∈ Ioc t₀ t, (x r).2 ≤ 0 := fun r hr ↦ by
    by_contra hpos
    exact not_le_of_gt hr.1 (le_csSup ⟨t, fun _ h ↦ h.1.2⟩
      ⟨⟨ht₀.1.1.trans hr.1.le, hr.2⟩, (not_le.mp hpos).le⟩)
  have hS₀ : (x t₀).2 = 0 := le_antisymm (by
    have hcont : ContinuousWithinAt (fun r ↦ (x r).2) (Ioc t₀ t) t₀ :=
      (continuous_snd.comp_continuousOn hx_sub t₀ ht₀.1).mono
        fun r hr ↦ ⟨ht₀.1.1.trans hr.1.le, hr.2⟩
    have : (𝓝[Ioc t₀ t] t₀).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall hSn_gt)) ht₀.2
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -(x s).2)
    (V' := fun s ↦ upperEnvelopeR0 Rnat Rint q (x s).1 * (x s).2 * (x s).1 + ρ * (x s).2 - ρ)
    (a := t₀) (b := t) (lam := 0)
    ((continuous_snd.comp_continuousOn hx_sub).neg.mono fun _ hs ↦ ⟨ht₀.1.1.trans hs.1, hs.2⟩)
    (fun s hs ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici ⟨ht₀.1.1.trans hs.1, hs.2.trans_le ht.2⟩)).neg.congr_deriv
      (by simp; ring))
    (fun s hs ↦ by
      have hIs : 0 ≤ (x s).1 := by
        rw [envelope_fst_eq_mul_exp_of_Icc hq hx ⟨ht₀.1.1.trans hs.1, hs.2.le.trans ht.2⟩]
        exact mul_nonneg hx₀.1 (Real.exp_pos _).le
      have hRs : 0 ≤ upperEnvelopeR0 Rnat Rint q (x s).1 := by
        linarith [envelopeR0_bounds hR hq (x s).1]
      have hSs : (x s).2 ≤ 0 :=
        hs.1.eq_or_lt.elim (fun h ↦ h ▸ hS₀.le) fun h ↦ hSn_gt s ⟨h, hs.2.le⟩
      linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hRs hSs) hIs,
        mul_nonpos_of_nonneg_of_nonpos hρ hSs]) ⟨ht₀_lt.le, le_rfl⟩
  simp only [hS₀, neg_zero, zero_mul] at hgr; linarith

private lemma envelope_localSol_pos {Rnat Rint ρ T : ℝ} (hRint : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ : 0 ≤ ρ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx₀ : x₀ ∈ openPosQuadrant)
    (hx : ODE.IsLocalForwardODESol (envelopeSIRField Rnat Rint ρ q) univ x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t ∈ openPosQuadrant := by
  have hx₀' := mem_openPosQuadrant_iff.mp hx₀
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_fst.comp_continuousOn hx.continuousOn)).bddAbove
  let M : ℝ := Rnat * max M₀ 0 + ρ
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -(x s).2)
    (V' := fun s ↦ upperEnvelopeR0 Rnat Rint q (x s).1 * (x s).2 * (x s).1 + ρ * (x s).2 - ρ)
    (a := 0) (b := T) (lam := M) (continuous_snd.comp_continuousOn hx.continuousOn).neg
    (fun s hs ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs)).neg.congr_deriv (by simp; ring))
    (fun s hs ↦ by
      have hnn := mem_closedPosQuadrant_iff.mp <| envelope_localSol_nonneg hRint hR hρ hq
        (openPosQuadrant_subset_closedPosQuadrant hx₀) hx (Ico_subset_Icc_self hs)
      have hprod : upperEnvelopeR0 Rnat Rint q (x s).1 * (x s).1 ≤ Rnat * max M₀ 0 :=
        (mul_le_mul_of_nonneg_right (envelopeR0_bounds hR hq (x s).1).2.2 hnn.1).trans
          (mul_le_mul_of_nonneg_left
            ((hM₀ ⟨s, Ico_subset_Icc_self hs, rfl⟩).trans (le_max_left M₀ 0)) (hRint.trans hR))
      linarith [mul_le_mul_of_nonneg_right (show upperEnvelopeR0 Rnat Rint q (x s).1 * (x s).1 +
        ρ ≤ M by dsimp [M]; linarith) hnn.2]) ht
  rw [hx.apply_zero] at hgr; rw [mem_openPosQuadrant_iff]
  exact ⟨by rw [envelope_fst_eq_mul_exp_of_Icc hq hx ht]; exact mul_pos hx₀'.1 (Real.exp_pos _),
    by linarith [mul_pos hx₀'.2 (Real.exp_pos (-(M * (t - 0))))]⟩

private lemma envelope_localSol_sum_sub_le {Rnat Rint ρ T C m : ℝ} {q : ℝ × ℝ → ℝ}
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (envelopeSIRField Rnat Rint ρ q) univ x₀ T x)
    (hle : ∀ s ∈ Ico 0 T, -(x s).1 - ρ * (x s).2 + ρ ≤ -m * ((x s).1 + (x s).2 - C))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t).1 + (x t).2 - C ≤ (x₀.1 + x₀.2 - C) * Real.exp (-(m * (t - 0))) := by
  simpa only [hx.apply_zero] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ (x s).1 + (x s).2 - C) (V' := fun s ↦ -(x s).1 - ρ * (x s).2 + ρ)
    (((continuous_fst.comp_continuousOn hx.continuousOn).add
      (continuous_snd.comp_continuousOn hx.continuousOn)).sub continuousOn_const)
    (fun s hs ↦ ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt_Ici hs)).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt_Ici hs))).sub_const C).congr_deriv (by simp; ring)) hle ht

private lemma envelope_localSol_mem_sirSimplex {Rnat Rint ρ T : ℝ} (hRint : 0 ≤ Rint)
    (hR : Rint ≤ Rnat) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ} (hx₀ : x₀ ∈ sirSimplex)
    (hx : ODE.IsLocalForwardODESol (envelopeSIRField Rnat Rint ρ q) univ x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t ∈ sirSimplex := by
  have hnn := mem_closedPosQuadrant_iff.mp <| envelope_localSol_nonneg hRint hR hρ0 hq
    (sirSimplex_subset_closedPosQuadrant hx₀) hx ht
  have hgr := envelope_localSol_sum_sub_le (C := 1) (m := ρ) hx (fun s hs ↦ by
    have hnn_s := mem_closedPosQuadrant_iff.mp <| envelope_localSol_nonneg hRint hR hρ0 hq
      (sirSimplex_subset_closedPosQuadrant hx₀) hx (Ico_subset_Icc_self hs)
    linarith [mul_nonneg (sub_nonneg.mpr hρ1) hnn_s.1]) ht
  rw [mem_sirSimplex_iff] at hx₀ ⊢
  exact ⟨hnn.1, hnn.2, by
    linarith [mul_nonpos_of_nonpos_of_nonneg (show x₀.1 + x₀.2 - 1 ≤ 0 by linarith)
      (Real.exp_pos (-(ρ * (t - 0)))).le]⟩

private lemma envelope_localSol_sum_le {Rnat Rint ρ T : ℝ} (hRint : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ : 0 < ρ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx₀ : x₀ ∈ closedPosQuadrant)
    (hx : ODE.IsLocalForwardODESol (envelopeSIRField Rnat Rint ρ q) univ x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t).1 + (x t).2 ≤ max (x₀.1 + x₀.2) (ρ / min 1 ρ) := by
  let m : ℝ := min 1 ρ; have hm_pos : 0 < m := lt_min zero_lt_one hρ
  have hgr := envelope_localSol_sum_sub_le (C := ρ / m) (m := m) hx (fun s hs ↦ by
    have hnn := mem_closedPosQuadrant_iff.mp <|
      envelope_localSol_nonneg hRint hR hρ.le hq hx₀ hx (Ico_subset_Icc_self hs)
    have hρm : m * (ρ / m) = ρ := mul_div_cancel₀ ρ hm_pos.ne'
    linarith [mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) ρ) hnn.1,
      mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) ρ) hnn.2]) ht
  have hexp_le1 : Real.exp (-(m * (t - 0))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hm_pos])
  rcases le_total (x₀.1 + x₀.2) (ρ / m) with hle | hge
  · rw [max_eq_right hle]
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
      (Real.exp_pos (-(m * (t - 0)))).le]
  · rw [max_eq_left hge]
    linarith [(mul_le_mul_of_nonneg_left hexp_le1 (sub_nonneg.mpr hge)).trans_eq (mul_one _)]

private lemma isCompact_subSimplex (M : ℝ) :
    IsCompact {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ M} := by
  have heq : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ M} =
      closedPosQuadrant ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ M} := by ext p; simp; tauto
  refine Metric.isCompact_of_isClosed_isBounded (heq ▸ isClosed_closedPosQuadrant.inter
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ) |>.mpr ⟨max M 0, fun p hp ↦ by
      rw [mem_closedBall_zero_iff]; change max |p.1| |p.2| ≤ max M 0
      rw [abs_of_nonneg hp.1, abs_of_nonneg hp.2.1]
      exact max_le (by linarith [hp.2.1, hp.2.2, le_max_left M 0])
        (by linarith [hp.1, hp.2.2, le_max_left M 0])⟩)

/-- Positive invariance of `closedPosQuadrant` for `envelopeSIRField`. -/
theorem isPositivelyInvariant_envelopeSIRField_closedPosQuadrant {Rnat Rint ρ : ℝ}
    (hRint : 0 ≤ Rint) (hR : Rint ≤ Rnat) (hρ : 0 ≤ ρ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    ODE.IsPositivelyInvariant (envelopeSIRField Rnat Rint ρ q) closedPosQuadrant :=
  fun _ hx hx0 _ ht ↦ envelope_localSol_nonneg hRint hR hρ hq hx0 (hx.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- Positive invariance of `openPosQuadrant` for `envelopeSIRField`. -/
theorem isPositivelyInvariant_envelopeSIRField_openPosQuadrant {Rnat Rint ρ : ℝ}
    (hRint : 0 ≤ Rint) (hR : Rint ≤ Rnat) (hρ : 0 ≤ ρ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    ODE.IsPositivelyInvariant (envelopeSIRField Rnat Rint ρ q) openPosQuadrant :=
  fun _ hx hx0 _ ht ↦ envelope_localSol_pos hRint hR hρ hq hx0 (hx.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- Positive invariance of `sirSimplex` for `envelopeSIRField`. -/
theorem isPositivelyInvariant_envelopeSIRField_sirSimplex {Rnat Rint ρ : ℝ} (hRint : 0 ≤ Rint)
    (hR : Rint ≤ Rnat) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    ODE.IsPositivelyInvariant (envelopeSIRField Rnat Rint ρ q) sirSimplex :=
  fun _ hx hx0 _ ht ↦
    envelope_localSol_mem_sirSimplex hRint hR hρ0 hρ1 hq hx0 (hx.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- Global forward existence and uniqueness for `envelopeSIRField` on `sirSimplex`. -/
theorem existsUnique_globalForwardODESol_envelopeSIRField_sirSimplex {Rnat Rint ρ : ℝ}
    (hRint : 0 ≤ Rint) (hR : Rint ≤ Rnat) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ sirSimplex) :
    ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (envelopeSIRField Rnat Rint ρ q) sirSimplex x₀ x ∧
      ∀ y, ODE.IsGlobalForwardODESol (envelopeSIRField Rnat Rint ρ q) sirSimplex x₀ y →
        EqOn y x (Ici 0) :=
  let ⟨x, hx, hxK, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_envelopeSIRField Rnat Rint ρ hq univ) isCompact_sirSimplex (subset_univ _)
    hx₀ fun _ _ _ hx _ ht ↦ envelope_localSol_mem_sirSimplex hRint hR hρ0 hρ1 hq hx₀ hx ht
  ⟨x, ⟨hx.apply_zero, hxK, hx.2.2⟩, fun y hy ↦ huniq y (hy.mono_domain (subset_univ _))⟩

/-- Global forward existence and uniqueness for `envelopeSIRField` on `openPosQuadrant`. -/
theorem existsUnique_globalForwardODESol_envelopeSIRField_openPosQuadrant {Rnat Rint ρ : ℝ}
    (hRint : 0 ≤ Rint) (hR : Rint ≤ Rnat) (hρ : 0 < ρ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ openPosQuadrant) :
    ∃ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (envelopeSIRField Rnat Rint ρ q) openPosQuadrant x₀ x ∧
      ∀ y, ODE.IsGlobalForwardODESol (envelopeSIRField Rnat Rint ρ q) openPosQuadrant x₀ y →
        EqOn y x (Ici 0) := by
  have hx₀c := openPosQuadrant_subset_closedPosQuadrant hx₀
  have hx₀' := mem_closedPosQuadrant_iff.mp hx₀c
  obtain ⟨x, hx, _, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_envelopeSIRField Rnat Rint ρ hq univ)
    (isCompact_subSimplex (max (x₀.1 + x₀.2) (ρ / min 1 ρ))) (subset_univ _)
    ⟨hx₀'.1, hx₀'.2, le_max_left _ _⟩ fun _ _ z hz t ht ↦
      let h := mem_closedPosQuadrant_iff.mp (envelope_localSol_nonneg hRint hR hρ.le hq hx₀c hz ht)
      ⟨h.1, h.2, envelope_localSol_sum_le hRint hR hρ hq hx₀c hz ht⟩
  exact ⟨x, ⟨hx.apply_zero, fun t ht ↦ isPositivelyInvariant_envelopeSIRField_openPosQuadrant
      hRint hR hρ.le hq x (by simpa only [hx.apply_zero] using hx)
      (by rw [hx.apply_zero]; exact hx₀) t ht, hx.2.2⟩,
    fun y hy ↦ huniq y (hy.mono_domain (subset_univ _))⟩

end RegularityAndWellPosedness

/-! ### 3. Envelope FTC Differentiability, Jacobian, Saddle at `E_*`, and Focus/Node at `E₀` -/

section LinearizationAndClassification

/-- Fundamental Theorem of Calculus differentiability criterion for `upperEnvelopeR0`: at any
`I ∈ (0, 1)` where `y ↦ ∫ x in 0..y, q (x, y)` is continuous, `R̂⁰` has derivative
`-(Rnat - Rint) * ∫ x in 0..I, q (x, I)`. -/
theorem hasDerivAt_upperEnvelopeR0_of_continuousAt_slice (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) {I : ℝ} (hI : I ∈ Ioo 0 1)
    (hslice : ContinuousAt (fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, q (x, y)) I) :
    HasDerivAt (upperEnvelopeR0 Rnat Rint q)
      (-(Rnat - Rint) * ∫ x in (0 : ℝ)..I, q (x, I)) I := by
  let g : ℝ → ℝ := fun y ↦ ∫ x in (0 : ℝ)..y, q (x, y)
  let g_ind : ℝ → ℝ := fun y ↦ ∫ x : ℝ, (preisachTriangle.indicator q) (x, y)
  have hint_prod : Integrable (preisachTriangle.indicator q)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff measurableSet_preisachTriangle).mpr hq.integrableOn
  have hg_eq : ∀ y ∈ Ioc (0 : ℝ) 1, g y = g_ind y := fun y hy ↦ by
    dsimp [g, g_ind]
    rw [intervalIntegral.integral_of_le hy.1.le, ← MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ico]
    congr 1; ext x
    by_cases hx : x ∈ Ico (0 : ℝ) y
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (⟨hx.1, hx.2, hy.2⟩ : _ ∈ preisachTriangle)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (fun hm : (x, y) ∈ preisachTriangle ↦ hx ⟨hm.1, hm.2.1⟩)]
  have hg_ind_int : Integrable g_ind volume := hint_prod.integral_prod_right
  have hg_iInt : IntervalIntegrable g volume 0 I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hI.1.le).mpr <| hg_ind_int.integrableOn.congr_fun
      (fun y hy ↦ (hg_eq y ⟨hy.1, hy.2.trans hI.2.le⟩).symm) measurableSet_Ioc
  have hg_smeas : StronglyMeasurableAtFilter g (𝓝 I) :=
    ⟨Ioo 0 1, Ioo_mem_nhds hI.1 hI.2, hg_ind_int.aestronglyMeasurable.restrict.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ (hg_eq y ⟨hy.1, hy.2.le⟩).symm)⟩
  refine ((((intervalIntegral.integral_hasDerivAt_right hg_iInt hg_smeas hslice).const_mul
    (Rnat - Rint)).const_sub Rnat).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hI.1 hI.2] with u hu
  exact upperEnvelopeR0_eq_iteratedIntegral Rnat Rint hq hu

/-- Whenever `q` is continuous on `[0, 1] × [0, 1]`, `upperEnvelopeR0` is differentiable at every
`I ∈ (0, 1)` with derivative `-(Rnat - Rint) * ∫ x in 0..I, q (x, I)`. -/
theorem hasDerivAt_upperEnvelopeR0_of_continuousOn (Rnat Rint : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) (hq_cont : ContinuousOn q (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {I : ℝ} (hI : I ∈ Ioo 0 1) :
    HasDerivAt (upperEnvelopeR0 Rnat Rint q)
      (-(Rnat - Rint) * ∫ x in (0 : ℝ)..I, q (x, I)) I := by
  refine hasDerivAt_upperEnvelopeR0_of_continuousAt_slice Rnat Rint hq hI ?_
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hq_cont).isBounded.exists_norm_le
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hq_cont) (ε / 2) (half_pos hε)
  have hM1 : 0 < max M 0 + 1 := by positivity
  let δ := min (min δ₁ (ε / (2 * (max M 0 + 1)))) (min I (1 - I))
  refine ⟨δ, lt_min (lt_min hδ₁ (div_pos hε (by positivity))) (lt_min hI.1 (sub_pos.mpr hI.2)),
    fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hδ_I : δ ≤ min I (1 - I) := min_le_right _ _
  have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(abs_lt.mp hy).1, hδ_I, min_le_left I (1 - I)],
    by linarith [(abs_lt.mp hy).2, hδ_I, min_le_right I (1 - I)]⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI01 : I ∈ Icc (0 : ℝ) 1 := ⟨hI.1.le, hI.2.le⟩
  have hInt : ∀ z ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun x ↦ q (x, z)) volume a b := fun z hz a ha b hb ↦
    (hq_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx ↦ ⟨uIcc_subset_Icc ha hb hx, hz⟩)).intervalIntegrable
  have hsplit : (∫ x in (0 : ℝ)..y, q (x, y)) - (∫ x in (0 : ℝ)..I, q (x, I)) =
      (∫ x in (0 : ℝ)..I, (q (x, y) - q (x, I))) + ∫ x in I..y, q (x, y) := by
    linarith [intervalIntegral.integral_sub (hInt y hy01 0 h01 I hI01) (hInt I hI01 0 h01 I hI01),
      intervalIntegral.integral_add_adjacent_intervals
        (hInt y hy01 0 h01 I hI01) (hInt y hy01 I hI01 y hy01)]
  have hb1 : |∫ x in (0 : ℝ)..I, (q (x, y) - q (x, I))| ≤ ε / 2 := by
    have hpt : ∀ x ∈ uIoc (0 : ℝ) I, ‖q (x, y) - q (x, I)‖ ≤ ε / 2 := fun x hx ↦ by
      rw [uIoc_of_le hI.1.le] at hx
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans hI.2.le⟩
      have hdist := hδ_uc (x, y) ⟨hx01, hy01⟩ (x, I) ⟨hx01, hI01⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        exact hy.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq] at hdist; simpa only [Real.norm_eq_abs] using hdist.le
    calc |∫ x in (0 : ℝ)..I, (q (x, y) - q (x, I))|
        ≤ (ε / 2) * |I - 0| := by
          simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ (ε / 2) * 1 := by rw [sub_zero, abs_of_pos hI.1]; gcongr; exact hI.2.le
      _ = ε / 2 := mul_one _
  have hb2 : |∫ x in I..y, q (x, y)| < ε / 2 := by
    have hpt : ∀ x ∈ uIoc I y, ‖q (x, y)‖ ≤ max M 0 + 1 := fun x hx ↦ by
      have hx01 := uIcc_subset_Icc hI01 hy01 (uIoc_subset_uIcc hx)
      have hqm := hM (q (x, y)) ⟨(x, y), ⟨hx01, hy01⟩, rfl⟩
      linarith [le_max_left M 0]
    calc |∫ x in I..y, q (x, y)| ≤ (max M 0 + 1) * |y - I| := by
          simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ < (max M 0 + 1) * (ε / (2 * (max M 0 + 1))) :=
          mul_lt_mul_of_pos_left (hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hM1
      _ = ε / 2 := by field_simp [hM1.ne']
  rw [hsplit]
  linarith [abs_add_le (∫ x in (0 : ℝ)..I, (q (x, y) - q (x, I))) (∫ x in I..y, q (x, y))]

/-- Exact derivative of `upperEnvelopeR0` on `(0, 1)` for `uniformPreisachDensity`. -/
theorem hasDerivAt_upperEnvelopeR0_uniform (Rnat Rint : ℝ) {I : ℝ} (hI : I ∈ Ioo 0 1) :
    HasDerivAt (upperEnvelopeR0 Rnat Rint uniformPreisachDensity) (-2 * (Rnat - Rint) * I) I := by
  refine (hasDerivAt_upperEnvelopeR0_of_continuousOn Rnat Rint isPreisachDensity_uniform
    continuousOn_const hI).congr_deriv ?_
  simp [intervalIntegral.integral_const]; ring

/-- Differentiability of `upperEnvelopeR0` on `(0, 1)` for `truncatedGaussianDensity` (`0 < σ`). -/
theorem hasDerivAt_upperEnvelopeR0_truncatedGaussian (Rnat Rint Inat Iint : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {I : ℝ} (hI : I ∈ Ioo 0 1) :
    HasDerivAt (upperEnvelopeR0 Rnat Rint (truncatedGaussianDensity Inat Iint σ))
      (-(Rnat - Rint) * ∫ x in (0 : ℝ)..I, truncatedGaussianDensity Inat Iint σ (x, I)) I := by
  have hcont : Continuous (truncatedGaussianDensity Inat Iint σ) := by
    rw [show truncatedGaussianDensity Inat Iint σ = fun α : ℝ × ℝ ↦
      (truncatedGaussianNorm Inat Iint σ)⁻¹ *
        Real.exp (-((α.1 - Inat) ^ 2 + (α.2 - Iint) ^ 2) / (2 * σ ^ 2)) from rfl]
    fun_prop
  exact hasDerivAt_upperEnvelopeR0_of_continuousOn Rnat Rint
    (isPreisachDensity_truncatedGaussian Inat Iint hσ) hcont.continuousOn hI

/-- Jacobian matrix of `envelopeSIRField Rnat Rint ρ q` at `p = (I, S)`. -/
noncomputable def envelopeSIRJacobian (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then deriv (upperEnvelopeR0 Rnat Rint q) p.1 * p.2 * p.1 +
          upperEnvelopeR0 Rnat Rint q p.1 * p.2 - 1
      else upperEnvelopeR0 Rnat Rint q p.1 * p.1)
    else
      (if j = 0 then -deriv (upperEnvelopeR0 Rnat Rint q) p.1 * p.2 * p.1 -
          upperEnvelopeR0 Rnat Rint q p.1 * p.2
      else -upperEnvelopeR0 Rnat Rint q p.1 * p.1 - ρ)

theorem envelopeSIRJacobian_def (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    envelopeSIRJacobian Rnat Rint ρ q p =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then deriv (upperEnvelopeR0 Rnat Rint q) p.1 * p.2 * p.1 +
              upperEnvelopeR0 Rnat Rint q p.1 * p.2 - 1
          else upperEnvelopeR0 Rnat Rint q p.1 * p.1)
        else
          (if j = 0 then -deriv (upperEnvelopeR0 Rnat Rint q) p.1 * p.2 * p.1 -
              upperEnvelopeR0 Rnat Rint q p.1 * p.2
          else -upperEnvelopeR0 Rnat Rint q p.1 * p.1 - ρ) := by rfl

@[simp, grind =]
theorem envelopeSIRJacobian_00 (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    envelopeSIRJacobian Rnat Rint ρ q p 0 0 =
      deriv (upperEnvelopeR0 Rnat Rint q) p.1 * p.2 * p.1 +
        upperEnvelopeR0 Rnat Rint q p.1 * p.2 - 1 := by rfl

@[simp, grind =]
theorem envelopeSIRJacobian_01 (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    envelopeSIRJacobian Rnat Rint ρ q p 0 1 = upperEnvelopeR0 Rnat Rint q p.1 * p.1 := by rfl

@[simp, grind =]
theorem envelopeSIRJacobian_10 (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    envelopeSIRJacobian Rnat Rint ρ q p 1 0 =
      -deriv (upperEnvelopeR0 Rnat Rint q) p.1 * p.2 * p.1 -
        upperEnvelopeR0 Rnat Rint q p.1 * p.2 := by rfl

@[simp, grind =]
theorem envelopeSIRJacobian_11 (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    envelopeSIRJacobian Rnat Rint ρ q p 1 1 = -upperEnvelopeR0 Rnat Rint q p.1 * p.1 - ρ := by rfl

/-- Fréchet differentiability of `envelopeSIRField` at any `p` where `upperEnvelopeR0` is
differentiable at `p.1`. -/
theorem hasFDerivAt_envelopeSIRField (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (upperEnvelopeR0 Rnat Rint q) p.1) :
    HasFDerivAt (envelopeSIRField Rnat Rint ρ q)
      (ODE.prodMatrixCLM (envelopeSIRJacobian Rnat Rint ρ q p)) p := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hprod := ((hd.hasDerivAt.comp_hasFDerivAt p h1).mul h2).mul h1
  rw [show envelopeSIRField Rnat Rint ρ q = fun x : ℝ × ℝ ↦
      (upperEnvelopeR0 Rnat Rint q x.1 * x.2 * x.1 - x.1,
        -(upperEnvelopeR0 Rnat Rint q x.1 * x.2 * x.1) - ρ * x.2 + ρ) from
    funext fun x ↦ Prod.ext (envelopeSIRField_fst Rnat Rint ρ q x)
      (by rw [envelopeSIRField_snd]; ring)]
  exact ((hprod.sub h1).prodMk ((hprod.neg.sub (h2.const_mul ρ)).add_const ρ)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by ext <;> simp <;> ring)

/-- At `infectionFreeEq = (0, 1)`, `envelopeSIRJacobian` coincides with `normSIRJacobian Rnat ρ`
for every `IsPreisachDensity q`. -/
theorem envelopeSIRJacobian_infectionFreeEq (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) :
    envelopeSIRJacobian Rnat Rint ρ q infectionFreeEq = normSIRJacobian Rnat ρ infectionFreeEq := by
  have hd0 := (hasDerivAt_upperEnvelopeR0_zero Rnat Rint hq).deriv
  ext i j; fin_cases i <;> fin_cases j <;> simp [normSIRJacobian_def, hd0]

/-- Unconditional saddle instability of `infectionFreeEq = (0, 1)` for `envelopeSIRField` when
`1 < Rnat`, `0 < ρ`, and `IsPreisachDensity q`. -/
theorem infectionFreeEq_envelope_saddle {Rnat Rint ρ : ℝ} (hRnat : 1 < Rnat) (hρ : 0 < ρ)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    let J := envelopeSIRJacobian Rnat Rint ρ q infectionFreeEq
    HasFDerivAt (envelopeSIRField Rnat Rint ρ q) (ODE.prodMatrixCLM J) infectionFreeEq ∧
      J.det = -(Rnat - 1) * ρ ∧ J.det < 0 ∧
      ODE.IsPlanarCharRoot (J 0 0) (J 0 1) (J 1 0) (J 1 1) (Rnat - 1) ∧
      ODE.IsPlanarCharRoot (J 0 0) (J 0 1) (J 1 0) (J 1 1) (-ρ) ∧
      ¬ ODE.IsLyapunovStable (envelopeSIRField Rnat Rint ρ q) infectionFreeEq := by
  intro J
  have hf' := hasFDerivAt_envelopeSIRField Rnat Rint ρ q (p := infectionFreeEq)
    (by simpa using (hasDerivAt_upperEnvelopeR0_zero Rnat Rint hq).differentiableAt)
  have hJ_eq : J = normSIRJacobian Rnat ρ infectionFreeEq :=
    envelopeSIRJacobian_infectionFreeEq Rnat Rint ρ hq
  have hdet_eq : J.det = -(Rnat - 1) * ρ := by rw [hJ_eq, normSIRJacobian_infectionFreeEq_det]
  have hdet_neg : J.det < 0 := by rw [hdet_eq]; nlinarith
  have hsad := infectionFreeEq_saddle_of_one_lt hRnat hρ
  obtain ⟨K, U, hU, hKU⟩ := locallyLipschitz_envelopeSIRField Rnat Rint ρ hq infectionFreeEq
  exact ⟨hf', hdet_eq, hdet_neg, by rw [hJ_eq]; exact hsad.2.1, by rw [hJ_eq]; exact hsad.2.2.1,
    ODE.not_isLyapunovStable_of_hasFDerivAt_det_neg_of_locallyLipschitz
      (envelopeSIRField_infectionFreeEq Rnat Rint ρ q) ⟨U, hU, K, hKU⟩ hf' hdet_neg⟩

/-- Trace, determinant, and local asymptotic stability of `envelopeSIRField` at `E₀` whenever
`upperEnvelopeR0` is differentiable at `E₀.1`. -/
theorem endemicContinuumEq_zero_hurwitz_and_locallyStable {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hd : DifferentiableAt ℝ (upperEnvelopeR0 Rnat Rint q)
      (endemicContinuumEq hRint hR hρ hρ₁ hq 0).1) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
    let J := envelopeSIRJacobian Rnat Rint ρ q E₀
    deriv (upperEnvelopeR0 Rnat Rint q) E₀.1 ≤ 0 ∧ J.trace < 0 ∧ 0 < J.det ∧
      ODE.IsLocallyAsymptoticallyStable (envelopeSIRField Rnat Rint ρ q) E₀ := by
  intro E₀ J
  have hR' : deriv (upperEnvelopeR0 Rnat Rint q) E₀.1 ≤ 0 :=
    (antitone_upperEnvelopeR0 hR.le hq).deriv_nonpos
  have hr := endemicContinuumEq_zero_rels hRint hR hρ hρ₁ hq
  have hE₀_pos := mem_openPosQuadrant_iff.mp <|
    endemicContinuumEq_zero_mem_openPosQuadrant hRint hR hρ hρ₁ hq
  set R_star := upperEnvelopeR0 Rnat Rint q E₀.1
  have hR_pos : 0 < R_star := by linarith [envelopeR0_bounds hR.le hq E₀.1]
  have hterm : deriv (upperEnvelopeR0 Rnat Rint q) E₀.1 * E₀.2 * E₀.1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hR' hE₀_pos.2.le) hE₀_pos.1.le
  have htr : J.trace < 0 := by
    have : J.trace = deriv (upperEnvelopeR0 Rnat Rint q) E₀.1 * E₀.2 * E₀.1 +
        (R_star * E₀.2 - 1) - R_star * E₀.1 - ρ := by simp [J, Matrix.trace_fin_two]; ring
    rw [this, hr.2.2.2.2, sub_self]; nlinarith [mul_pos hR_pos hE₀_pos.1]
  have hdet : 0 < J.det := by
    have : J.det = R_star * E₀.1 + ρ * (1 - R_star * E₀.2) -
        ρ * (deriv (upperEnvelopeR0 Rnat Rint q) E₀.1 * E₀.2 * E₀.1) := by
      simp [J, Matrix.det_fin_two]; ring
    rw [this, hr.2.2.2.2, sub_self, mul_zero, add_zero]; nlinarith [mul_pos hR_pos hE₀_pos.1]
  exact ⟨hR', htr, hdet, ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (envelopeSIRField_endemicContinuumEq_zero hRint hR hρ hρ₁ hq).1
    (hasFDerivAt_envelopeSIRField Rnat Rint ρ q hd) htr hdet⟩

/-- Focus predicate at `E₀`: `upperEnvelopeR0` is differentiable at `E₀.1` and
`(envelopeSIRJacobian ... E₀).trace ^ 2 < 4 * det`. -/
def IsEnvelopeFocus {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) : Prop :=
  let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
  DifferentiableAt ℝ (upperEnvelopeR0 Rnat Rint q) E₀.1 ∧
    (envelopeSIRJacobian Rnat Rint ρ q E₀).trace ^ 2 <
      4 * (envelopeSIRJacobian Rnat Rint ρ q E₀).det

theorem isEnvelopeFocus_def {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    IsEnvelopeFocus hRint hR hρ hρ₁ hq =
      (let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
       DifferentiableAt ℝ (upperEnvelopeR0 Rnat Rint q) E₀.1 ∧
         (envelopeSIRJacobian Rnat Rint ρ q E₀).trace ^ 2 <
           4 * (envelopeSIRJacobian Rnat Rint ρ q E₀).det) := by rfl

/-- Node predicate at `E₀`: `upperEnvelopeR0` is differentiable at `E₀.1` and
`4 * det < (envelopeSIRJacobian ... E₀).trace ^ 2`. -/
def IsEnvelopeNode {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) : Prop :=
  let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
  DifferentiableAt ℝ (upperEnvelopeR0 Rnat Rint q) E₀.1 ∧
    4 * (envelopeSIRJacobian Rnat Rint ρ q E₀).det <
      (envelopeSIRJacobian Rnat Rint ρ q E₀).trace ^ 2

theorem isEnvelopeNode_def {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    IsEnvelopeNode hRint hR hρ hρ₁ hq =
      (let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
       DifferentiableAt ℝ (upperEnvelopeR0 Rnat Rint q) E₀.1 ∧
         4 * (envelopeSIRJacobian Rnat Rint ρ q E₀).det <
           (envelopeSIRJacobian Rnat Rint ρ q E₀).trace ^ 2) := by rfl

/-- Eigenvalue characterization of `IsEnvelopeFocus`: non-real complex-conjugate eigenvalues with
strictly negative real part. -/
theorem isEnvelopeFocus_iff_charpoly {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
    IsEnvelopeFocus hRint hR hρ hρ₁ hq ↔
      DifferentiableAt ℝ (upperEnvelopeR0 Rnat Rint q) E₀.1 ∧
        ∀ μ : ℂ, ((envelopeSIRJacobian Rnat Rint ρ q E₀).map Complex.ofReal).charpoly.eval μ = 0 →
          μ.re < 0 ∧ μ.im ≠ 0 := by
  intro E₀; rw [isEnvelopeFocus_def]; refine and_congr_right fun hd ↦ ?_
  have hhur := endemicContinuumEq_zero_hurwitz_and_locallyStable hRint hR hρ hρ₁ hq hd
  let J := envelopeSIRJacobian Rnat Rint ρ q E₀
  refine ⟨fun hdisc μ hμ ↦ ?_, fun heig ↦ ?_⟩
  · have hf := ODE.charpoly_finTwo_stableFocus hhur.2.1 hdisc
    rcases (hf.2.2.2.2.2.2 μ).mp hμ with rfl | rfl
    · exact ⟨hf.2.1, hf.2.2.2.1⟩
    · exact ⟨hf.2.2.1, hf.2.2.2.2.1⟩
  · rcases ODE.charpoly_finTwo_hurwitz_trichotomy hhur.2.1 hhur.2.2.1 with
      ⟨hlt, _⟩ | ⟨_, r₁, _, _, _, hr₁⟩ | ⟨_, hr⟩
    · exact hlt
    · exact False.elim ((heig (r₁ : ℂ) ((hr₁ (r₁ : ℂ)).mpr (Or.inl rfl))).2 rfl)
    · exact False.elim ((heig ((J.trace / 2 : ℝ) : ℂ) ((hr _).mpr rfl)).2 rfl)

/-- Eigenvalue characterization of `IsEnvelopeNode`: two distinct strictly negative real
eigenvalues. -/
theorem isEnvelopeNode_iff_charpoly {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
    IsEnvelopeNode hRint hR hρ hρ₁ hq ↔
      DifferentiableAt ℝ (upperEnvelopeR0 Rnat Rint q) E₀.1 ∧
        ∃ r₁ r₂ : ℝ, r₂ < r₁ ∧ r₁ < 0 ∧ ∀ μ : ℂ,
          ((envelopeSIRJacobian Rnat Rint ρ q E₀).map Complex.ofReal).charpoly.eval μ = 0 ↔
            μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ) := by
  intro E₀; rw [isEnvelopeNode_def]; refine and_congr_right fun hd ↦ ?_
  have hhur := endemicContinuumEq_zero_hurwitz_and_locallyStable hRint hR hρ hρ₁ hq hd
  let J := envelopeSIRJacobian Rnat Rint ρ q E₀
  refine ⟨fun hdisc ↦ ?_, fun ⟨r₁, r₂, hr_lt, _, hroots⟩ ↦ ?_⟩
  · have hn := ODE.charpoly_finTwo_stableNode hhur.2.1 hhur.2.2.1 hdisc
    exact ⟨(J.trace + Real.sqrt (J.trace ^ 2 - 4 * J.det)) / 2,
      (J.trace - Real.sqrt (J.trace ^ 2 - 4 * J.det)) / 2, hn.1, hn.2.1, hn.2.2.2⟩
  · rcases ODE.charpoly_finTwo_hurwitz_trichotomy hhur.2.1 hhur.2.2.1 with
      ⟨_, ω, hω, hf⟩ | ⟨hgt, _⟩ | ⟨_, hdeg⟩
    · rcases (hf (r₁ : ℂ)).mp ((hroots (r₁ : ℂ)).mpr (Or.inl rfl)) with h1 | h2
      · have := congrArg Complex.im h1; simp at this; linarith
      · have := congrArg Complex.im h2; simp at this; linarith
    · exact hgt
    · have h1 := (hdeg (r₁ : ℂ)).mp ((hroots (r₁ : ℂ)).mpr (Or.inl rfl))
      have h2 := (hdeg (r₂ : ℂ)).mp ((hroots (r₂ : ℂ)).mpr (Or.inr rfl))
      linarith [Complex.ofReal_injective (h1.trans h2.symm)]

/-- Intended-domain focus witness: `uniformPreisachDensity` with `Rnat = 3`, `Rint = 2`,
`ρ = 1 / 20` satisfies `IsEnvelopeFocus`. -/
theorem isEnvelopeFocus_uniform_witness :
    IsEnvelopeFocus (Rnat := 3) (Rint := 2) (ρ := 1 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) isPreisachDensity_uniform := by
  have hRint : (1 : ℝ) < 2 := by norm_num
  have hR : (2 : ℝ) < 3 := by norm_num
  have hρ : (0 : ℝ) < 1 / 20 := by norm_num
  have hρ₁ : (1 / 20 : ℝ) ≤ 1 := by norm_num
  set E₀ := endemicContinuumEq hRint hR hρ hρ₁ isPreisachDensity_uniform 0
  have hr := endemicContinuumEq_zero_rels hRint hR hρ hρ₁ isPreisachDensity_uniform
  have hI_oo : E₀.1 ∈ Ioo (0 : ℝ) 1 :=
    hr.1 ▸ endemicContinuumI_mem_Ioo hRint hR hρ hρ₁ isPreisachDensity_uniform ⟨le_rfl, zero_le_one⟩
  have hd_at := hasDerivAt_upperEnvelopeR0_uniform 3 2 hI_oo
  refine ⟨hd_at.differentiableAt, ?_⟩
  have hsb := endemicContinuumI_strict_bounds hRint hR hρ hρ₁ isPreisachDensity_uniform
    ⟨le_rfl, zero_le_one⟩
  rw [← hr.1, endemicEq_fst, endemicEq_fst] at hsb
  set R_star := upperEnvelopeR0 3 2 uniformPreisachDensity E₀.1
  have hRb := envelopeR0_bounds hR.le isPreisachDensity_uniform E₀.1
  have hR_lo : 2 ≤ R_star := hRb.1.trans hRb.2.1
  have hS_pos : 0 < E₀.2 := by rw [hr.2.1]; exact div_pos zero_lt_one (by linarith)
  have hS_hi : E₀.2 ≤ 1 / 2 := by rw [hr.2.1]; exact one_div_le_one_div_of_le (by norm_num) hR_lo
  have hderiv : deriv (upperEnvelopeR0 3 2 uniformPreisachDensity) E₀.1 = -2 * E₀.1 := by
    rw [hd_at.deriv]; ring
  set J := envelopeSIRJacobian 3 2 (1 / 20) uniformPreisachDensity E₀
  have htr : J.trace = -2 * E₀.1 * E₀.2 * E₀.1 - R_star * E₀.1 - 1 / 20 := by
    have : J.trace = -2 * E₀.1 * E₀.2 * E₀.1 + (R_star * E₀.2 - 1) - R_star * E₀.1 - 1 / 20 := by
      simp [J, Matrix.trace_fin_two, hderiv]; ring
    linarith [hr.2.2.2.2]
  have hdet : J.det = R_star * E₀.1 + (1 / 10) * E₀.1 * E₀.2 * E₀.1 := by
    have : J.det = R_star * E₀.1 + (1 / 20) * (1 - R_star * E₀.2) +
        (1 / 10) * E₀.1 * E₀.2 * E₀.1 := by simp [J, Matrix.det_fin_two, hderiv]; ring
    linarith [hr.2.2.2.2]
  have hcub_nn : 0 ≤ E₀.1 * E₀.2 * E₀.1 := mul_nonneg (mul_nonneg hI_oo.1.le hS_pos.le) hI_oo.1.le
  have hcub_hi : E₀.1 * E₀.2 * E₀.1 ≤ 1 / 1800 :=
    (mul_le_mul (mul_le_mul (by linarith [hsb.2] : E₀.1 ≤ 1 / 30) hS_hi hS_pos.le (by norm_num))
      (by linarith [hsb.2] : E₀.1 ≤ 1 / 30) hI_oo.1.le (by norm_num)).trans (by norm_num)
  have htr_abs : -1 / 5 < J.trace ∧ J.trace < 1 / 5 :=
    ⟨by nlinarith [hRb.2.2, hsb.2], by nlinarith [hsb.1]⟩
  nlinarith [hsb.1, hR_lo]

/-- Intended-domain node witness: `uniformPreisachDensity` with `Rnat = 5 / 4`, `Rint = 9 / 8`,
`ρ = 9 / 10` satisfies `IsEnvelopeNode`. -/
theorem isEnvelopeNode_uniform_witness :
    IsEnvelopeNode (Rnat := 5 / 4) (Rint := 9 / 8) (ρ := 9 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) isPreisachDensity_uniform := by
  have hRint : (1 : ℝ) < 9 / 8 := by norm_num
  have hR : (9 / 8 : ℝ) < 5 / 4 := by norm_num
  have hρ : (0 : ℝ) < 9 / 10 := by norm_num
  have hρ₁ : (9 / 10 : ℝ) ≤ 1 := by norm_num
  set E₀ := endemicContinuumEq hRint hR hρ hρ₁ isPreisachDensity_uniform 0
  have hr := endemicContinuumEq_zero_rels hRint hR hρ hρ₁ isPreisachDensity_uniform
  have hI_oo : E₀.1 ∈ Ioo (0 : ℝ) 1 :=
    hr.1 ▸ endemicContinuumI_mem_Ioo hRint hR hρ hρ₁ isPreisachDensity_uniform ⟨le_rfl, zero_le_one⟩
  have hd_at := hasDerivAt_upperEnvelopeR0_uniform (5 / 4) (9 / 8) hI_oo
  refine ⟨hd_at.differentiableAt, ?_⟩
  have hsb := endemicContinuumI_strict_bounds hRint hR hρ hρ₁ isPreisachDensity_uniform
    ⟨le_rfl, zero_le_one⟩
  rw [← hr.1, endemicEq_fst, endemicEq_fst] at hsb
  set R_star := upperEnvelopeR0 (5 / 4) (9 / 8) uniformPreisachDensity E₀.1
  have hRb := envelopeR0_bounds hR.le isPreisachDensity_uniform E₀.1
  have hR_lo : 9 / 8 ≤ R_star := hRb.1.trans hRb.2.1
  have hS_pos : 0 < E₀.2 := by rw [hr.2.1]; exact div_pos zero_lt_one (by linarith)
  have hS_hi : E₀.2 ≤ 8 / 9 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 9 / 8) hR_lo, hr.2.1]
  have hRI : R_star * E₀.1 = (R_star - 1) * (9 / 10) := by
    linear_combination R_star * hr.2.2.2.1 - (9 / 10) * hr.2.2.2.2
  have hderiv : deriv (upperEnvelopeR0 (5 / 4) (9 / 8) uniformPreisachDensity) E₀.1 =
      -(1 / 4) * E₀.1 := by rw [hd_at.deriv]; ring
  set J := envelopeSIRJacobian (5 / 4) (9 / 8) (9 / 10) uniformPreisachDensity E₀
  have htr : J.trace = -(1 / 4) * E₀.1 * E₀.2 * E₀.1 - (R_star - 1) * (9 / 10) - 9 / 10 := by
    have : J.trace = -(1 / 4) * E₀.1 * E₀.2 * E₀.1 + (R_star * E₀.2 - 1) -
        R_star * E₀.1 - 9 / 10 := by simp [J, Matrix.trace_fin_two, hderiv]; ring
    linarith [hr.2.2.2.2, hRI]
  have hdet : J.det = (R_star - 1) * (9 / 10) + (9 / 40) * E₀.1 * E₀.2 * E₀.1 := by
    have : J.det = R_star * E₀.1 + (9 / 10) * (1 - R_star * E₀.2) +
        (9 / 40) * E₀.1 * E₀.2 * E₀.1 := by simp [J, Matrix.det_fin_two, hderiv]; ring
    linarith [hr.2.2.2.2, hRI]
  have hcub_nn : 0 ≤ E₀.1 * E₀.2 * E₀.1 := mul_nonneg (mul_nonneg hI_oo.1.le hS_pos.le) hI_oo.1.le
  have hcub : E₀.1 * E₀.2 * E₀.1 ≤ (9 / 50) * (8 / 9) * (9 / 50) :=
    mul_le_mul (mul_le_mul (by linarith [hsb.2]) hS_hi hS_pos.le (by norm_num))
      (by linarith [hsb.2]) hI_oo.1.le (by norm_num)
  nlinarith [hRb.2.2, show J.trace ≤ -(81 / 80) by linarith]

end LinearizationAndClassification

/-! ### 4. Unconditional Global Asymptotic Stability of `E₀` in `openPosQuadrant` (`0 < ρ < 1`) -/

section GlobalLyapunovStability

private noncomputable def envPotential (Rnat Rint : ℝ) (q : ℝ × ℝ → ℝ) (I₀ I : ℝ) : ℝ :=
  ∫ u in I₀..I, (u - I₀) / (u * upperEnvelopeR0 Rnat Rint q u)

private lemma envPotential_integrand_cont {Rnat Rint : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (I₀ : ℝ) :
    ContinuousOn (fun u ↦ (u - I₀) / (u * upperEnvelopeR0 Rnat Rint q u)) (Ioi 0) := fun u hu ↦ by
  have hRpos : 0 < upperEnvelopeR0 Rnat Rint q u := by linarith [envelopeR0_bounds hR.le hq u]
  exact ((continuousAt_id.sub continuousAt_const).div
    (continuousAt_id.mul (continuous_upperEnvelopeR0 Rnat Rint hq).continuousAt)
    (mul_pos hu hRpos).ne').continuousWithinAt

private lemma envPotential_hasDerivAt {Rnat Rint : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {I₀ I : ℝ} (hI₀ : 0 < I₀) (hI : 0 < I) :
    HasDerivAt (envPotential Rnat Rint q I₀) ((I - I₀) / (I * upperEnvelopeR0 Rnat Rint q I)) I :=
  have hc := envPotential_integrand_cont hRint hR hq I₀
  intervalIntegral.integral_hasDerivAt_right
    (hc.mono fun _ hu ↦ lt_of_lt_of_le (lt_min hI₀ hI) (Set.mem_Icc.mp hu).1).intervalIntegrable
    ⟨Ioi 0, Ioi_mem_nhds hI, hc.aestronglyMeasurable measurableSet_Ioi⟩
    (hc.continuousAt (Ioi_mem_nhds hI))

private lemma envPotential_lower_bound {Rnat Rint : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {I₀ I M : ℝ}
    (hI₀ : 0 < I₀) (hI : 0 < I) (hI₀M : I₀ ≤ M) (hIM : I ≤ M) :
    (I - I₀) ^ 2 / (2 * M * Rnat) ≤ envPotential Rnat Rint q I₀ I := by
  have hM : 0 < M := hI₀.trans_le hI₀M; have hRnat : 0 < Rnat := by linarith
  have hc := envPotential_integrand_cont hRint hR hq I₀
  have hlin_int : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ (u - I₀) / (M * Rnat)) volume a b :=
    fun a b ↦ (by fun_prop : Continuous fun u ↦ (u - I₀) / (M * Rnat)).intervalIntegrable a b
  have hlin_val : ∫ u in I₀..I, (u - I₀) / (M * Rnat) = (I - I₀) ^ 2 / (2 * M * Rnat) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
      ((((hasDerivAt_id' u).sub_const I₀).pow 2).div_const (2 * M * Rnat)).congr_deriv
        (by field_simp [hM.ne', hRnat.ne']; ring)) (hlin_int I₀ I)]; simp
  have hφ_int : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable
      (fun u ↦ (u - I₀) / (u * upperEnvelopeR0 Rnat Rint q u)) volume a b := fun a b ha hb ↦
    (hc.mono fun _ hu ↦ lt_of_lt_of_le (lt_min ha hb) (Set.mem_Icc.mp hu).1).intervalIntegrable
  rcases le_total I₀ I with hle | hge
  · rw [← hlin_val, envPotential]
    refine intervalIntegral.integral_mono_on hle (hlin_int I₀ I) (hφ_int I₀ I hI₀ hI) fun u hu ↦ ?_
    have hRu := envelopeR0_bounds hR.le hq u
    have hden : 0 < u * upperEnvelopeR0 Rnat Rint q u := mul_pos (hI₀.trans_le hu.1) (by linarith)
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hu.1) hden
      (mul_le_mul (hu.2.trans hIM) hRu.2.2 (by linarith) hM.le)
  · have hneg_val : ∫ u in I..I₀, (I₀ - u) / (M * Rnat) = (I - I₀) ^ 2 / (2 * M * Rnat) := by
      rw [show (fun u ↦ (I₀ - u) / (M * Rnat)) = fun u ↦ -((u - I₀) / (M * Rnat)) from
        funext fun _ ↦ by ring, intervalIntegral.integral_neg, intervalIntegral.integral_symm I₀ I,
        neg_neg, hlin_val]
    rw [← hneg_val, envPotential, intervalIntegral.integral_symm I I₀,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hge
      ((by fun_prop : Continuous fun u ↦ (I₀ - u) / (M * Rnat)).intervalIntegrable I I₀)
      (hφ_int I I₀ hI hI₀).neg fun u hu ↦ ?_
    have hRu := envelopeR0_bounds hR.le hq u
    rw [show -((u - I₀) / (u * upperEnvelopeR0 Rnat Rint q u)) =
      (I₀ - u) / (u * upperEnvelopeR0 Rnat Rint q u) by ring]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hu.2) (mul_pos (hI.trans_le hu.1) (by linarith))
      (mul_le_mul (hu.2.trans hI₀M) hRu.2.2 (by linarith) hM.le)

private lemma envLyapunov_hasDerivWithinAt {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {x : ℝ → ℝ × ℝ} {t : ℝ} (ht_pos : x t ∈ openPosQuadrant)
    (hxd : HasDerivWithinAt x (envelopeSIRField Rnat Rint ρ q (x t)) (Ici t) t) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
    HasDerivWithinAt
      (fun s ↦ (((x s).1 - E₀.1) + ((x s).2 - E₀.2)) ^ 2 / (2 * (1 - ρ)) +
        envPotential Rnat Rint q E₀.1 (x s).1)
      (-((ρ / (1 - ρ)) * (((x t).1 - E₀.1) + ((x t).2 - E₀.2)) ^ 2 + ((x t).1 - E₀.1) ^ 2 -
        ((x t).1 - E₀.1) *
          (1 / upperEnvelopeR0 Rnat Rint q E₀.1 - 1 / upperEnvelopeR0 Rnat Rint q (x t).1)))
      (Ici t) t := by
  intro E₀; have hr := endemicContinuumEq_zero_rels hRint hR hρ hρ₁.le hq
  have hE₀_pos := mem_openPosQuadrant_iff.mp <|
    endemicContinuumEq_zero_mem_openPosQuadrant hRint hR hρ hρ₁.le hq
  have hxt := mem_openPosQuadrant_iff.mp ht_pos
  have hI_d := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hxd
  have hS_d := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hxd
  have hR_pos : 0 < upperEnvelopeR0 Rnat Rint q (x t).1 := by
    linarith [envelopeR0_bounds hR.le hq (x t).1]
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  refine (((((hI_d.sub_const E₀.1).add (hS_d.sub_const E₀.2)).pow 2).div_const (2 * (1 - ρ))).add
    ((envPotential_hasDerivAt hRint hR hq hE₀_pos.1 hxt.1).comp_hasDerivWithinAt t hI_d)
    ).congr_deriv ?_
  have hsum : (envelopeSIRField Rnat Rint ρ q (x t)).1 + (envelopeSIRField Rnat Rint ρ q (x t)).2 =
      -ρ * (((x t).1 - E₀.1) + ((x t).2 - E₀.2)) - (1 - ρ) * ((x t).1 - E₀.1) := by
    rw [envelopeSIRField_fst, envelopeSIRField_snd]; linear_combination -hr.2.2.2.1
  have hΦ : ((x t).1 - E₀.1) / ((x t).1 * upperEnvelopeR0 Rnat Rint q (x t).1) *
      (envelopeSIRField Rnat Rint ρ q (x t)).1 =
      ((x t).1 - E₀.1) * ((x t).2 - 1 / upperEnvelopeR0 Rnat Rint q (x t).1) := by
    rw [envelopeSIRField_fst]; field_simp [hxt.1.ne', hR_pos.ne']
  change (2 : ℝ) * (((x t).1 - E₀.1) + ((x t).2 - E₀.2)) ^ (2 - 1) *
      ((envelopeSIRField Rnat Rint ρ q (x t)).1 + (envelopeSIRField Rnat Rint ρ q (x t)).2) /
      (2 * (1 - ρ)) + ((x t).1 - E₀.1) / ((x t).1 * upperEnvelopeR0 Rnat Rint q (x t).1) *
      (envelopeSIRField Rnat Rint ρ q (x t)).1 = _
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, hsum, hΦ, ← hr.2.1]; field_simp [h1ρ]; ring

private lemma envDissipation_ge {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (p : ℝ × ℝ) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
    (ρ / (1 - ρ)) * ((p.1 - E₀.1) + (p.2 - E₀.2)) ^ 2 + (p.1 - E₀.1) ^ 2 ≤
      (ρ / (1 - ρ)) * ((p.1 - E₀.1) + (p.2 - E₀.2)) ^ 2 + (p.1 - E₀.1) ^ 2 -
        (p.1 - E₀.1) * (1 / upperEnvelopeR0 Rnat Rint q E₀.1 -
          1 / upperEnvelopeR0 Rnat Rint q p.1) := by
  intro E₀; have hanti := antitone_upperEnvelopeR0 hR.le hq
  have hR0 : 0 < upperEnvelopeR0 Rnat Rint q E₀.1 := by linarith [envelopeR0_bounds hR.le hq E₀.1]
  have hRp : 0 < upperEnvelopeR0 Rnat Rint q p.1 := by linarith [envelopeR0_bounds hR.le hq p.1]
  have hterm : (p.1 - E₀.1) *
      (1 / upperEnvelopeR0 Rnat Rint q E₀.1 - 1 / upperEnvelopeR0 Rnat Rint q p.1) ≤ 0 := by
    rcases le_total E₀.1 p.1 with hle | hge
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle)
        (sub_nonpos.mpr (one_div_le_one_div_of_le hRp (hanti hle)))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge)
        (sub_nonneg.mpr (one_div_le_one_div_of_le hR0 (hanti hge)))
  linarith

/-- Unconditional Lyapunov stability of `E₀` for `envelopeSIRField` whenever `1 < Rint < Rnat`,
`0 < ρ < 1`, and `IsPreisachDensity q`. -/
theorem endemicContinuumEq_zero_isLyapunovStable {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    ODE.IsLyapunovStable (envelopeSIRField Rnat Rint ρ q)
      (endemicContinuumEq hRint hR hρ hρ₁.le hq 0) := by
  set E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
  have hE₀_pos := mem_openPosQuadrant_iff.mp <|
    endemicContinuumEq_zero_mem_openPosQuadrant hRint hR hρ hρ₁.le hq
  have hE₀1 : 0 < E₀.1 := hE₀_pos.1; have hRnat : 0 < Rnat := by linarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  refine ⟨(envelopeSIRField_endemicContinuumEq_zero hRint hR hρ hρ₁.le hq).1, fun ε hε ↦ ?_⟩
  let r : ℝ := min ε (min (E₀.1 / 2) (E₀.2 / 2))
  have hr : 0 < r := lt_min hε (lt_min (half_pos hE₀1) (half_pos hE₀_pos.2))
  have hball_open : ∀ p ∈ closedBall E₀ r, p ∈ openPosQuadrant ∧ p.1 ≤ 2 * E₀.1 := fun p hp ↦ by
    rw [mem_closedBall, dist_eq_norm] at hp
    have h1 : |p.1 - E₀.1| ≤ E₀.1 / 2 :=
      ((le_max_left _ _).trans hp).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : |p.2 - E₀.2| ≤ E₀.2 / 2 :=
      ((le_max_right _ _).trans hp).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_le] at h1 h2; rw [mem_openPosQuadrant_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  let V : ℝ × ℝ → ℝ := fun p ↦
    ((p.1 - E₀.1) + (p.2 - E₀.2)) ^ 2 / (2 * (1 - ρ)) + envPotential Rnat Rint q E₀.1 p.1
  let c₁ : ℝ := 1 / (4 * E₀.1 * Rnat); let c₂ : ℝ := 1 / (2 * (1 - ρ))
  let c_low : ℝ := 1 / (2 * (1 / c₁ + 1 / c₂))
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hclow : 0 < c_low := by dsimp [c_low]; positivity
  have hV_low : ∀ p ∈ closedBall E₀ r, c_low * ‖p - E₀‖ ^ 2 ≤ V p := fun p hp ↦ by
    have hpo := hball_open p hp
    have hΦ := envPotential_lower_bound hRint hR hq hE₀1
      (mem_openPosQuadrant_iff.mp hpo.1).1 (by linarith) hpo.2
    have hVge : c₂ * ((p.1 - E₀.1) + (p.2 - E₀.2)) ^ 2 + c₁ * (p.1 - E₀.1) ^ 2 ≤ V p := by
      have h1 : (p.1 - E₀.1) ^ 2 / (2 * (2 * E₀.1) * Rnat) = c₁ * (p.1 - E₀.1) ^ 2 := by
        dsimp [c₁]; ring
      have h2 : ((p.1 - E₀.1) + (p.2 - E₀.2)) ^ 2 / (2 * (1 - ρ)) =
          c₂ * ((p.1 - E₀.1) + (p.2 - E₀.2)) ^ 2 := by dsimp [c₂]; ring
      dsimp [V]; linarith
    have ha_sq : (p.1 - E₀.1) ^ 2 ≤ (1 / c₁) * V p := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₁]
      nlinarith [sq_nonneg ((p.1 - E₀.1) + (p.2 - E₀.2))]
    have hu_sq : ((p.1 - E₀.1) + (p.2 - E₀.2)) ^ 2 ≤ (1 / c₂) * V p := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₂]; nlinarith [sq_nonneg (p.1 - E₀.1)]
    have hVnn : 0 ≤ V p := by
      nlinarith [sq_nonneg (p.1 - E₀.1), sq_nonneg ((p.1 - E₀.1) + (p.2 - E₀.2))]
    have hnorm_sq : ‖p - E₀‖ ^ 2 ≤ 2 * (1 / c₁ + 1 / c₂) * V p := by
      change (max |p.1 - E₀.1| |p.2 - E₀.2|) ^ 2 ≤ _
      rcases max_cases |p.1 - E₀.1| |p.2 - E₀.2| with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, sq_abs]; nlinarith [div_pos zero_lt_one hc₂]
      · rw [hm, sq_abs]; nlinarith [sq_nonneg ((p.1 - E₀.1) + (p.2 - E₀.2) + (p.1 - E₀.1))]
    dsimp [c_low]; rw [one_div, inv_mul_le_iff₀ (by positivity)]; exact hnorm_sq
  have hV_cont : ∀ p ∈ openPosQuadrant, ContinuousAt V p := fun p hp ↦
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦ ((q.1 - E₀.1) + (q.2 - E₀.2)) ^ 2 / (2 * (1 - ρ))
      ).continuousAt.add ((envPotential_hasDerivAt hRint hR hq hE₀1
        (mem_openPosQuadrant_iff.mp hp).1).continuousAt.comp continuousAt_fst)
  obtain ⟨δ₀, hδ₀, hδ₀_V⟩ := Metric.continuousAt_iff.mp
    (hV_cont E₀ (mem_openPosQuadrant_iff.mpr hE₀_pos)) (c_low * r ^ 2) (by positivity)
  refine ⟨min δ₀ r, lt_min hδ₀ hr, fun T hT x hx hinit t ht ↦ ?_⟩
  have hlt_r : ‖x t - E₀‖ < r := by
    by_contra hge; push Not at hge
    let Sset : Set ℝ := {s ∈ Icc 0 t | r ≤ ‖x s - E₀‖}
    have hx_sub : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono (Icc_subset_Icc_right ht.2)
    let t₁ := sInf Sset
    have ht₁_mem : t₁ ∈ Sset :=
      (((hx_sub.sub continuousOn_const).norm).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici).csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ by
      linarith [show r ≤ ‖x 0 - E₀‖ from h ▸ ht₁_mem.2, hinit.trans_le (min_le_right δ₀ r)]
    have hlt_before : ∀ s ∈ Ico 0 t₁, ‖x s - E₀‖ < r := fun s hs ↦ by
      by_contra hnot; push Not at hnot
      exact not_le_of_gt hs.2
        (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hnot⟩)
    have hle_on : ∀ s ∈ Icc 0 t₁, x s ∈ closedBall E₀ r := fun s hs ↦ by
      rw [mem_closedBall, dist_eq_norm]
      rcases hs.2.eq_or_lt with rfl | hlt
      · have : (𝓝[Ico 0 t₁] t₁).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]; infer_instance
        have hcont : ContinuousWithinAt (fun u ↦ ‖x u - E₀‖) (Ico 0 t₁) t₁ :=
          ((hx_sub.sub continuousOn_const).norm t₁ ht₁_mem.1).mono
            fun u hu ↦ ⟨hu.1, hu.2.le.trans ht₁_mem.1.2⟩
        exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun u hu ↦ (hlt_before u hu).le)
      · exact (hlt_before s ⟨hs.1, hlt⟩).le
    have hdec := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ V (x s)) (lam := 0)
      (fun s hs ↦ (hV_cont (x s) (hball_open (x s) (hle_on s hs)).1).comp_continuousWithinAt
        ((hx_sub.mono (Icc_subset_Icc_right ht₁_mem.1.2)) s hs))
      (fun s hs ↦ envLyapunov_hasDerivWithinAt hRint hR hρ hρ₁ hq
        (hball_open (x s) (hle_on s (Ico_subset_Icc_self hs))).1
        (hx.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le (ht₁_mem.1.2.trans ht.2)⟩))
      (fun s _ ↦ by
        simp only [zero_mul, neg_zero]
        have : 0 ≤ (ρ / (1 - ρ)) * (((x s).1 - E₀.1) + ((x s).2 - E₀.2)) ^ 2 +
            ((x s).1 - E₀.1) ^ 2 := by positivity
        linarith [envDissipation_ge hRint hR hρ hρ₁ hq (x s)]) ⟨ht₁_mem.1.1, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hdec
    have hV0_lt : V (x 0) < c_low * r ^ 2 := by
      have h0 := hδ₀_V (by rw [dist_eq_norm]; exact hinit.trans_le (min_le_left δ₀ r))
      rw [Real.dist_eq, show V E₀ = 0 by simp [V, envPotential], sub_zero] at h0
      exact (le_abs_self _).trans_lt h0
    have hVt₁_ge : c_low * r ^ 2 ≤ V (x t₁) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ht₁_mem.2 2) hclow.le).trans
        (hV_low (x t₁) (hle_on t₁ ⟨ht₁_mem.1.1, le_rfl⟩))
    linarith
  exact hlt_r.trans_le (min_le_left _ _)

/-- **Global asymptotic stability of `E₀` in `openPosQuadrant`**: for `1 < Rint < Rnat`,
`0 < ρ < 1`, and `IsPreisachDensity q`, `E₀ = endemicContinuumEq ... 0` is globally asymptotically
stable in `openPosQuadrant` for `envelopeSIRField`. -/
theorem endemicContinuumEq_zero_isGloballyAsymptoticallyStableIn_openPosQuadrant
    {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    ODE.IsGloballyAsymptoticallyStableIn (envelopeSIRField Rnat Rint ρ q) openPosQuadrant
      (endemicContinuumEq hRint hR hρ hρ₁.le hq 0) := by
  set E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
  refine ⟨endemicContinuumEq_zero_mem_openPosQuadrant hRint hR hρ hρ₁.le hq,
    endemicContinuumEq_zero_isLyapunovStable hRint hR hρ hρ₁ hq, fun x hx hx0 ↦ ?_⟩
  have hE₀1 : 0 < E₀.1 := (mem_openPosQuadrant_iff.mp <|
    endemicContinuumEq_zero_mem_openPosQuadrant hRint hR hρ hρ₁.le hq).1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hx_open := isPositivelyInvariant_envelopeSIRField_openPosQuadrant
    (by linarith) hR.le hρ.le hq x hx hx0
  let M : ℝ := max ((x 0).1 + (x 0).2) (ρ / min 1 ρ)
  let K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ M}
  have hK_comp : IsCompact K := isCompact_subSimplex M
  have hx_K : ∀ t ≥ 0, x t ∈ K := fun t ht ↦
    ⟨(mem_openPosQuadrant_iff.mp (hx_open t ht)).1.le,
     (mem_openPosQuadrant_iff.mp (hx_open t ht)).2.le,
     envelope_localSol_sum_le (by linarith) hR.le hρ hq
       (openPosQuadrant_subset_closedPosQuadrant hx0) (hx.restrict_Icc ht) ⟨ht, le_rfl⟩⟩
  let V : ℝ × ℝ → ℝ := fun p ↦
    ((p.1 - E₀.1) + (p.2 - E₀.2)) ^ 2 / (2 * (1 - ρ)) + envPotential Rnat Rint q E₀.1 p.1
  let D : ℝ × ℝ → ℝ := fun p ↦
    (ρ / (1 - ρ)) * ((p.1 - E₀.1) + (p.2 - E₀.2)) ^ 2 + (p.1 - E₀.1) ^ 2 -
      (p.1 - E₀.1) * (1 / upperEnvelopeR0 Rnat Rint q E₀.1 - 1 / upperEnvelopeR0 Rnat Rint q p.1)
  have hV_nn : ∀ t ≥ 0, 0 ≤ V (x t) := fun t ht ↦ by
    have hM' : E₀.1 ≤ max M E₀.1 := le_max_right _ _
    have hΦ := envPotential_lower_bound hRint hR hq hE₀1
      (mem_openPosQuadrant_iff.mp (hx_open t ht)).1 hM'
      ((by linarith [(hx_K t ht).2.1, (hx_K t ht).2.2] : (x t).1 ≤ M).trans (le_max_left _ _))
    have hMpos : 0 < max M E₀.1 := hE₀1.trans_le hM'; have hRpos : 0 < Rnat := by linarith
    have h1 : 0 ≤ ((x t).1 - E₀.1) ^ 2 / (2 * max M E₀.1 * Rnat) := by positivity
    have h2 : 0 ≤ (((x t).1 - E₀.1) + ((x t).2 - E₀.2)) ^ 2 / (2 * (1 - ρ)) := by positivity
    dsimp [V]; linarith
  have hV_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ V (x s)) (-D (x t)) (Ici t) t := fun t ht ↦
    envLyapunov_hasDerivWithinAt hRint hR hρ hρ₁ hq (hx_open t ht) (hx.hasDerivWithinAt_Ici ht)
  have hVx_cont : ContinuousOn (fun t ↦ V (x t)) (Ici 0) := fun t ht ↦
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((p.1 - E₀.1) + (p.2 - E₀.2)) ^ 2 / (2 * (1 - ρ))
      ).continuousAt.add ((envPotential_hasDerivAt hRint hR hq hE₀1
        (mem_openPosQuadrant_iff.mp (hx_open t ht)).1).continuousAt.comp continuousAt_fst)
      ).comp_continuousWithinAt (hx.continuousOn t ht)
  have hVx_anti : AntitoneOn (fun t ↦ V (x t)) (Ici 0) := fun s hs _ _ hst ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun r ↦ V (x r))
      (V' := fun r ↦ -D (x r)) (a := s) (lam := 0) (hVx_cont.mono fun _ hr ↦ hs.trans hr)
      (fun r hr ↦ hV_deriv r (hs.trans hr))
      (fun r _ ↦ by
        have : 0 ≤ (ρ / (1 - ρ)) * (((x r).1 - E₀.1) + ((x r).2 - E₀.2)) ^ 2 +
            ((x r).1 - E₀.1) ^ 2 := by positivity
        simpa using (show -D (x r) ≤ 0 by linarith [envDissipation_ge hRint hR hρ hρ₁ hq (x r)]))
      hst
  let L : ℝ := sInf ((fun t ↦ V (x t)) '' Ici 0)
  have hV_lim : Tendsto (fun t ↦ V (x t)) atTop (𝓝 L) := by
    have hbdd : BddBelow ((fun t ↦ V (x t)) '' Ici 0) := ⟨0, fun _ ⟨t, ht, hvt⟩ ↦ hvt ▸ hV_nn t ht⟩
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt
      (⟨V (x 0), 0, le_rfl, rfl⟩ : ((fun t ↦ V (x t)) '' Ici (0 : ℝ)).Nonempty)
      (lt_add_of_pos_right L hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩; have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd ⟨s, hs0, rfl⟩))]
    linarith [hVx_anti hT0 hs0 ((le_max_left T 0).trans hs)]
  obtain ⟨C, hC⟩ :=
    (hK_comp.image (continuous_envelopeSIRField Rnat Rint ρ hq)).isBounded.exists_norm_le
  have hx_uc : UniformContinuousOn x (Ici 0) := Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ by
    have hCpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    refine ⟨ε / max C 1, div_pos hε hCpos, fun t ht s hs hts ↦ ?_⟩
    have hlip : ‖x t - x s‖ ≤ C * |t - s| := by
      simpa only [Real.norm_eq_abs] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr ↦ hx.hasDerivWithinAt hr)
          (fun r hr ↦ hC (envelopeSIRField Rnat Rint ρ q (x r)) ⟨x r, hx_K r hr, rfl⟩) hs ht
    rw [dist_eq_norm] at hts ⊢
    calc ‖x t - x s‖ ≤ max C 1 * |t - s| :=
        hlip.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))
      _ < max C 1 * (ε / max C 1) := by gcongr; simpa [Real.norm_eq_abs] using hts
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  have hD_cont : Continuous D := by
    have hinv : Continuous fun p : ℝ × ℝ ↦ 1 / upperEnvelopeR0 Rnat Rint q p.1 :=
      continuous_const.div ((continuous_upperEnvelopeR0 Rnat Rint hq).comp continuous_fst)
        fun p ↦ by linarith [envelopeR0_bounds hR.le hq p.1]
    dsimp [D]; fun_prop
  have hD_lim : Tendsto (fun t ↦ D (x t)) atTop (𝓝 0) := by
    simpa using (ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hVx_cont hV_lim
      hV_deriv ((hK_comp.uniformContinuousOn_of_continuous hD_cont.neg.continuousOn).comp
        hx_uc fun t ht ↦ hx_K t ht)).neg
  have hsq_lim : ∀ {g : ℝ → ℝ} {c : ℝ}, (∀ t ≥ (0 : ℝ), (g t) ^ 2 ≤ c * D (x t)) →
      Tendsto g atTop (𝓝 0) := fun {g c} hle ↦ by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds (x := c).mul hD_lim)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun _ _ ↦ sq_nonneg _)
        (eventually_ge_atTop (0 : ℝ) |>.mono hle))
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0)
  have hI0 : Tendsto (fun t ↦ (x t).1 - E₀.1) atTop (𝓝 0) := hsq_lim (c := 1) fun t _ ↦ by
    have : 0 ≤ (ρ / (1 - ρ)) * (((x t).1 - E₀.1) + ((x t).2 - E₀.2)) ^ 2 := by positivity
    dsimp [D]; linarith [envDissipation_ge hRint hR hρ hρ₁ hq (x t)]
  have hU0 : Tendsto (fun t ↦ ((x t).1 - E₀.1) + ((x t).2 - E₀.2)) atTop (𝓝 0) :=
    hsq_lim (c := (1 - ρ) / ρ) fun t _ ↦ by
      have h1 : ((1 - ρ) / ρ) * ((ρ / (1 - ρ)) * (((x t).1 - E₀.1) + ((x t).2 - E₀.2)) ^ 2) =
          (((x t).1 - E₀.1) + ((x t).2 - E₀.2)) ^ 2 := by field_simp [hρ.ne', h1ρ.ne']
      linarith [mul_le_mul_of_nonneg_left (show (ρ / (1 - ρ)) *
        (((x t).1 - E₀.1) + ((x t).2 - E₀.2)) ^ 2 ≤ D (x t) by
          dsimp [D]; nlinarith [sq_nonneg ((x t).1 - E₀.1),
            envDissipation_ge hRint hR hρ hρ₁ hq (x t)]) (div_nonneg h1ρ.le hρ.le)]
  have hI_lim : Tendsto (fun t ↦ (x t).1) atTop (𝓝 E₀.1) := by
    simpa using hI0.add (tendsto_const_nhds (x := E₀.1))
  have hS_lim : Tendsto (fun t ↦ (x t).2) atTop (𝓝 E₀.2) := by
    simpa using (by simpa using hU0.sub hI0 : Tendsto (fun t ↦ (x t).2 - E₀.2) atTop (𝓝 0)).add
      (tendsto_const_nhds (x := E₀.2))
  simpa using hI_lim.prodMk_nhds hS_lim

end GlobalLyapunovStability

/-! ### 5. Focus First-Crossing Theorem (Appendix 6.4, line 1058) -/

section FocusNullclineCrossing

/-- **Focus first-crossing theorem** (Appendix 6.4, line 1058): when `1 < Rint < Rnat`,
`0 < ρ < 1`, `IsPreisachDensity q`, and `E₀` is a focus (`IsEnvelopeFocus`), every forward
solution `x` of `envelopeSIRField` starting in `openPosQuadrant` strictly above the
`I`-nullcline `S = 1 / R̂⁰(I)` hits that nullcline at a first crossing time `t_M > 0`, with `I(s)`
strictly increasing on `[0, t_M]`, and with `E₀.1 < (x t_M).1` whenever `x 0` lies on or above the
line `E_* E₀` (`1 - x₀.1 / ρ ≤ x₀.2`). -/
theorem exists_nullcline_crossing_of_isEnvelopeFocus {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq) {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (envelopeSIRField Rnat Rint ρ q) univ x₀ x)
    (hx0 : x₀ ∈ openPosQuadrant) (habove : 1 / upperEnvelopeR0 Rnat Rint q x₀.1 < x₀.2) :
    ∃ tM > 0, (∀ s ∈ Ico 0 tM, 1 / upperEnvelopeR0 Rnat Rint q (x s).1 < (x s).2) ∧
      (x tM).2 = 1 / upperEnvelopeR0 Rnat Rint q (x tM).1 ∧
      StrictMonoOn (fun s ↦ (x s).1) (Icc 0 tM) ∧
      (1 - x₀.1 / ρ ≤ x₀.2 → (endemicContinuumEq hRint hR hρ hρ₁.le hq 0).1 < (x tM).1) := by
  set E₀ := endemicContinuumEq hRint hR hρ hρ₁.le hq 0
  have hx_open : ∀ t ≥ 0, x t ∈ openPosQuadrant :=
    isPositivelyInvariant_envelopeSIRField_openPosQuadrant (by linarith) hR.le hρ.le hq x
      (by simpa only [hx.apply_zero] using hx) (by rw [hx.apply_zero]; exact hx0)
  have hx_lim : Tendsto x atTop (𝓝 E₀) :=
    (endemicContinuumEq_zero_isGloballyAsymptoticallyStableIn_openPosQuadrant
      hRint hR hρ hρ₁ hq).2.2 x (by simpa only [hx.apply_zero] using hx)
      (by rw [hx.apply_zero]; exact hx0)
  have hI_pos_of_above : ∀ s ≥ 0, 1 / upperEnvelopeR0 Rnat Rint q (x s).1 < (x s).2 →
      0 < (envelopeSIRField Rnat Rint ρ q (x s)).1 := fun s hs hab ↦ by
    have hIs := (mem_openPosQuadrant_iff.mp (hx_open s hs)).1
    have hRs : 0 < upperEnvelopeR0 Rnat Rint q (x s).1 := by
      linarith [envelopeR0_bounds hR.le hq (x s).1]
    have hRS := mul_lt_mul_of_pos_left hab hRs
    rw [mul_one_div_cancel hRs.ne'] at hRS; rw [envelopeSIRField_fst]; nlinarith
  have hex : ∃ t > 0, (x t).2 ≤ 1 / upperEnvelopeR0 Rnat Rint q (x t).1 := by
    by_contra hall; push Not at hall
    have hall0 : ∀ t ≥ 0, 1 / upperEnvelopeR0 Rnat Rint q (x t).1 < (x t).2 := fun t ht ↦
      ht.eq_or_lt.elim (fun h ↦ by rw [← h, hx.apply_zero]; exact habove) (hall t)
    have hI_mono : StrictMonoOn (fun s ↦ (x s).1) (Ici 0) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
        (continuous_fst.comp_continuousOn hx.continuousOn)
        (fun t ht ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          (hx.hasDerivAt (by rwa [interior_Ici] at ht))).hasDerivWithinAt)
        (fun t ht ↦ by rw [interior_Ici] at ht; simpa using hI_pos_of_above t ht.le (hall0 t ht.le))
    have hu_neg : ∀ t ≥ 0, (x t).1 - E₀.1 < 0 := fun t ht ↦ by
      have hlt := hI_mono (mem_Ici.mpr ht) (mem_Ici.mpr (by linarith)) (by linarith : t < t + 1)
      have hle : (x (t + 1)).1 ≤ E₀.1 := ge_of_tendsto
        (continuous_fst.continuousAt.tendsto.comp hx_lim) (eventually_ge_atTop (t + 1) |>.mono
          fun s hs ↦ hI_mono.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hs)
      linarith
    rw [isEnvelopeFocus_def] at hfoc
    let J := envelopeSIRJacobian Rnat Rint ρ q E₀
    have hf' := hasFDerivAt_envelopeSIRField Rnat Rint ρ q hfoc.1
    have hf0 := (envelopeSIRField_endemicContinuumEq_zero hRint hR hρ hρ₁.le hq).1
    let a := J 0 0; let b := J 0 1; let c := J 1 0; let d := J 1 1
    have hb_pos : 0 < b := by
      have hE₀1 := (mem_openPosQuadrant_iff.mp <|
        endemicContinuumEq_zero_mem_openPosQuadrant hRint hR hρ hρ₁.le hq).1
      dsimp [b, J]; rw [envelopeSIRJacobian_01]
      exact mul_pos (by linarith [envelopeR0_bounds hR.le hq E₀.1]) hE₀1
    have hΔ_pos : 0 < 4 * b * (-c) - (a - d) ^ 2 := by
      have : 4 * b * (-c) - (a - d) ^ 2 = 4 * J.det - J.trace ^ 2 := by
        simp [a, b, c, d, Matrix.det_fin_two, Matrix.trace_fin_two]; ring
      linarith [hfoc.2]
    have hnc_pos : 0 < -c := by nlinarith [sq_nonneg (a - d)]
    have hbc_pos : 0 < b - c := by linarith
    let η : ℝ := min (b / 2) ((4 * b * (-c) - (a - d) ^ 2) / (8 * (b - c)))
    have hη_pos : 0 < η := lt_min (half_pos hb_pos) (div_pos hΔ_pos (by positivity))
    have hη_b : η < b := (min_le_left _ _).trans_lt (half_lt_self hb_pos)
    have hquad : ∀ w : ℝ, η * (1 + w ^ 2) ≤ b * w ^ 2 + (a - d) * w - c := fun w ↦ by
      have hη_le : 4 * η * (b - c) ≤ (4 * b * (-c) - (a - d) ^ 2) / 2 := by
        have h1 := mul_le_mul_of_nonneg_left (min_le_right (b / 2)
          ((4 * b * (-c) - (a - d) ^ 2) / (8 * (b - c)))) (by positivity : 0 ≤ 4 * (b - c))
        have h2 : 4 * (b - c) * ((4 * b * (-c) - (a - d) ^ 2) / (8 * (b - c))) =
            (4 * b * (-c) - (a - d) ^ 2) / 2 := by field_simp [hbc_pos.ne']; ring
        linarith
      have hdisc_pos : 0 < 4 * (b - η) * (-c - η) - (a - d) ^ 2 := by nlinarith [sq_nonneg η]
      have h4 : 0 ≤ 4 * (b - η) * ((b - η) * w ^ 2 + (a - d) * w + (-c - η)) := by
        rw [show 4 * (b - η) * ((b - η) * w ^ 2 + (a - d) * w + (-c - η)) =
          (2 * (b - η) * w + (a - d)) ^ 2 + (4 * (b - η) * (-c - η) - (a - d) ^ 2) by ring]
        nlinarith [sq_nonneg (2 * (b - η) * w + (a - d))]
      nlinarith
    obtain ⟨δ, hδ, hδ_o⟩ := Metric.eventually_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) (by positivity : 0 < η / 4))
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hx_lim δ hδ
    let T₁ : ℝ := max T₀ 1
    let w : ℝ → ℝ := fun t ↦ ((x t).2 - E₀.2) / ((x t).1 - E₀.1)
    let θ : ℝ → ℝ := fun t ↦ Real.arctan (w t) + (η / 2) * t
    have hθ_d : ∀ t ≥ T₁, ∃ dθ : ℝ, HasDerivAt θ dθ t ∧ dθ ≤ 0 := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans ht)
      have hu : (x t).1 - E₀.1 < 0 := hu_neg t ht_pos.le
      have hxt := hx.hasDerivAt ht_pos
      have hw_d := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt).sub_const
        E₀.2).div (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hxt).sub_const
          E₀.1) hu.ne
      have hlin : HasDerivAt (fun s ↦ (η / 2) * s) (η / 2) t := by
        simpa using (hasDerivAt_id' t).const_mul (η / 2)
      refine ⟨_, ((Real.hasDerivAt_arctan (w t)).comp t hw_d).add hlin, ?_⟩
      set u := (x t).1 - E₀.1; set v := (x t).2 - E₀.2
      set r := envelopeSIRField Rnat Rint ρ q (x t) - ODE.prodMatrixCLM J (u, v)
      have hr_le : ‖r‖ ≤ (η / 4) * ‖(u, v)‖ := by
        have hpair : (u, v) = x t - E₀ := Prod.ext rfl rfl; rw [hpair]
        simpa only [hf0, sub_zero, r, hpair] using
          hδ_o (y := x t) (hT₀ t ((le_max_left T₀ 1).trans ht))
      have hrem_abs : |r.2 * u - v * r.1| ≤ (η / 2) * (u ^ 2 + v ^ 2) := by
        have hnsq : ‖(u, v)‖ ^ 2 ≤ u ^ 2 + v ^ 2 := by
          change (max |u| |v|) ^ 2 ≤ u ^ 2 + v ^ 2
          rcases max_cases |u| |v| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
            nlinarith [sq_nonneg u, sq_nonneg v]
        have h1 : |r.2 * u| ≤ ‖r‖ * ‖(u, v)‖ := by
          rw [abs_mul]; exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (abs_nonneg _)
            (norm_nonneg _)
        have h2 : |v * r.1| ≤ ‖r‖ * ‖(u, v)‖ := by
          rw [abs_mul, mul_comm]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _)
            (abs_nonneg _) (norm_nonneg _)
        nlinarith [abs_sub (r.2 * u) (v * r.1), norm_nonneg (u, v)]
      have hnum : (envelopeSIRField Rnat Rint ρ q (x t)).2 * u -
          v * (envelopeSIRField Rnat Rint ρ q (x t)).1 =
          -(b * v ^ 2 + (a - d) * u * v - c * u ^ 2) + (r.2 * u - v * r.1) := by
        have hde : envelopeSIRField Rnat Rint ρ q (x t) = ODE.prodMatrixCLM J (u, v) + r := by
          dsimp [r]; abel
        have hf1 : (envelopeSIRField Rnat Rint ρ q (x t)).1 = a * u + b * v + r.1 := by
          simpa [a, b] using congrArg Prod.fst hde
        have hf2 : (envelopeSIRField Rnat Rint ρ q (x t)).2 = c * u + d * v + r.2 := by
          simpa [c, d] using congrArg Prod.snd hde
        rw [hf1, hf2]; ring
      have hq_u : η * (u ^ 2 + v ^ 2) ≤ b * v ^ 2 + (a - d) * u * v - c * u ^ 2 := by
        have hq' := mul_le_mul_of_nonneg_left (hquad (v / u)) (sq_nonneg u)
        have h1 : u ^ 2 * (η * (1 + (v / u) ^ 2)) = η * (u ^ 2 + v ^ 2) := by field_simp [hu.ne]
        have h2 : u ^ 2 * (b * (v / u) ^ 2 + (a - d) * (v / u) - c) =
            b * v ^ 2 + (a - d) * u * v - c * u ^ 2 := by field_simp [hu.ne]
        linarith
      have hnum_le : (envelopeSIRField Rnat Rint ρ q (x t)).2 * u -
          v * (envelopeSIRField Rnat Rint ρ q (x t)).1 ≤ -(η / 2) * (u ^ 2 + v ^ 2) := by
        linarith [(abs_le.mp hrem_abs).2]
      have hw_le : ((envelopeSIRField Rnat Rint ρ q (x t)).2 * u -
          v * (envelopeSIRField Rnat Rint ρ q (x t)).1) / u ^ 2 ≤ -(η / 2) * (1 + (v / u) ^ 2) := by
        rw [div_le_iff₀ (sq_pos_of_ne_zero hu.ne)]
        linarith [show -(η / 2) * (1 + (v / u) ^ 2) * u ^ 2 = -(η / 2) * (u ^ 2 + v ^ 2) by
          field_simp [hu.ne]]
      have hdiv : 1 / (1 + (v / u) ^ 2) *
          (((envelopeSIRField Rnat Rint ρ q (x t)).2 * u -
            v * (envelopeSIRField Rnat Rint ρ q (x t)).1) / u ^ 2) ≤ -(η / 2) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < 1 + (v / u) ^ 2)]; linarith
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply, w]
      dsimp only [u, v] at hdiv; linarith
    have hθ_anti : AntitoneOn θ (Ici T₁) := antitoneOn_of_deriv_nonpos (convex_Ici T₁)
      (fun t ht ↦ (hθ_d t ht).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hθ_d t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        obtain ⟨_, hdθ, hle⟩ := hθ_d t (interior_subset ht); rw [hdθ.deriv]; exact hle
    let t_bad : ℝ := T₁ + (2 / η) * (Real.arctan (w T₁) + Real.pi / 2 + 1)
    have ht_bad : T₁ ≤ t_bad := by
      have harg : 0 < Real.arctan (w T₁) + Real.pi / 2 + 1 := by
        linarith [Real.neg_pi_div_two_lt_arctan (w T₁)]
      have hshift : 0 < (2 / η) * (Real.arctan (w T₁) + Real.pi / 2 + 1) := by positivity
      dsimp [t_bad]; linarith
    have hle := hθ_anti le_rfl ht_bad ht_bad; dsimp [θ] at hle
    have hval : (η / 2) * (t_bad - T₁) = Real.arctan (w T₁) + Real.pi / 2 + 1 := by
      dsimp [t_bad]; field_simp [hη_pos.ne']; ring
    linarith [Real.neg_pi_div_two_lt_arctan (w t_bad)]
  obtain ⟨t₁, ht₁_pos, ht₁_le⟩ := hex
  let g : ℝ → ℝ := fun s ↦ 1 / upperEnvelopeR0 Rnat Rint q (x s).1 - (x s).2
  have hg_cont : ContinuousOn g (Icc 0 t₁) :=
    (continuousOn_const.div (((continuous_upperEnvelopeR0 Rnat Rint hq).comp continuous_fst
      ).comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)) fun s _ ↦ by
        dsimp only [Function.comp_apply]; linarith [envelopeR0_bounds hR.le hq (x s).1]).sub
      (continuous_snd.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
  let Sset : Set ℝ := {s ∈ Icc 0 t₁ | 0 ≤ g s}; let tM := sInf Sset
  have htM_mem : tM ∈ Sset := (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    ).csInf_mem ⟨t₁, ⟨ht₁_pos.le, le_rfl⟩, sub_nonneg.mpr ht₁_le⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have htM_pos : 0 < tM := lt_of_le_of_ne htM_mem.1.1 fun h ↦ by
    have : 0 ≤ g 0 := h ▸ htM_mem.2; dsimp [g] at this; rw [hx.apply_zero] at this; linarith
  have hbelow : ∀ s ∈ Ico 0 tM, 1 / upperEnvelopeR0 Rnat Rint q (x s).1 < (x s).2 := fun s hs ↦ by
    by_contra hnot; push Not at hnot
    exact not_le_of_gt hs.2
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htM_mem.1.2⟩, sub_nonneg.mpr hnot⟩)
  have hcross : (x tM).2 = 1 / upperEnvelopeR0 Rnat Rint q (x tM).1 := by
    have : (𝓝[Ico 0 tM] tM).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT htM_pos]; infer_instance
    have hcont : ContinuousWithinAt g (Ico 0 tM) tM :=
      (hg_cont tM htM_mem.1).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans htM_mem.1.2⟩
    have hg0 : g tM = 0 := le_antisymm (le_of_tendsto hcont (eventually_nhdsWithin_of_forall
      fun s hs ↦ by dsimp [g]; linarith [hbelow s hs])) htM_mem.2
    dsimp [g] at hg0; linarith
  have hI_mono : StrictMonoOn (fun s ↦ (x s).1) (Icc 0 tM) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 tM)
      (continuous_fst.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
      (fun s hs ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        (hx.hasDerivAt (by rw [interior_Icc] at hs; exact hs.1))).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; simpa using hI_pos_of_above s hs.1.le (hbelow s ⟨hs.1.le, hs.2⟩))
  refine ⟨tM, htM_pos, hbelow, hcross, hI_mono, fun hline ↦ ?_⟩
  let H : ℝ → ℝ := fun s ↦ ((x s).1 + ρ * (x s).2 - ρ) * Real.exp (ρ * s)
  have hH_mono : StrictMonoOn H (Icc 0 tM) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s ↦
        (1 - ρ) * (envelopeSIRField Rnat Rint ρ q (x s)).1 * Real.exp (ρ * s))
      (convex_Icc 0 tM)
      ((((continuous_fst.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)).add
          (continuousOn_const.mul (continuous_snd.comp_continuousOn
            (hx.continuousOn.mono Icc_subset_Ici_self)))).sub continuousOn_const).mul
        (Continuous.continuousOn (by fun_prop)))
      (fun s hs ↦ by
        rw [interior_Icc] at hs; have hxs := hx.hasDerivAt hs.1
        have hI' := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hxs
        have hS' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hxs
        have hexp : HasDerivAt (fun u ↦ Real.exp (ρ * u)) (ρ * Real.exp (ρ * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id' s).const_mul ρ).exp
        exact ((((hI'.add (hS'.const_mul ρ)).sub_const ρ).mul hexp).congr_deriv (by
          simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            envelopeSIRField_fst, envelopeSIRField_snd, Pi.add_apply, Function.comp_apply]
          ring)).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact mul_pos (mul_pos (sub_pos.mpr hρ₁)
          (hI_pos_of_above s hs.1.le (hbelow s ⟨hs.1.le, hs.2⟩))) (Real.exp_pos _))
  have hH0_nn : 0 ≤ H 0 := by
    dsimp [H]; rw [hx.apply_zero, mul_zero, Real.exp_zero, mul_one]
    have := mul_le_mul_of_nonneg_left hline hρ.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hρ.ne'] at this; linarith
  have hHtM_pos : 0 < (x tM).1 + ρ * (x tM).2 - ρ := pos_of_mul_pos_left
    (lt_of_le_of_lt hH0_nn (hH_mono ⟨le_rfl, htM_pos.le⟩ ⟨htM_pos.le, le_rfl⟩ htM_pos))
    (Real.exp_pos _).le
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hE₀_fst := endemicContinuumEq_fst hRint hR hρ hρ₁.le hq h0
  rcases le_or_gt (x tM).1 1 with hle1 | hgt1
  · have hf_pos : 0 < endemicBalanceFn Rnat Rint ρ q 0 (x tM).1 := by
      rw [endemicBalanceFn_def, thetaEnvelopeR0_zero, ← hcross]; linarith
    have hf_0 := (endemicContinuumI_spec hRint hR hρ hρ₁.le hq h0).2
    by_contra hnot; push Not at hnot
    linarith [(strictMonoOn_endemicBalanceFn_I hRint hR hρ.le hq h0).monotoneOn
      ⟨(mem_openPosQuadrant_iff.mp (hx_open tM htM_pos.le)).1.le, hle1⟩
      (endemicContinuumI_spec hRint hR hρ hρ₁.le hq h0).1 (hE₀_fst ▸ hnot)]
  · exact ((endemicContinuumI_mem_Ioo hRint hR hρ hρ₁.le hq h0).2.trans hgt1).trans_eq' hE₀_fst.symm

end FocusNullclineCrossing

end Papers.arxiv_2103_07989
