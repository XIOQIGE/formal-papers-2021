module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Rozanova, Ilnar Manapov, "Mean field
   game equations with underlying jump-diffusion process", arXiv:2108.00244 (v1),
   https://arxiv.org/abs/2108.00244, DOI: https://doi.org/10.1063/5.0100745. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2108_00244.HjbRiccati
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import PaperLib.Analysis.ODE.Riccati
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Inhomogeneous
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Analysis.ODE.SecondOrder
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Expectation Trajectory ODE, Robin Boundary Value Problem, and Closed-Form Regimes

Formalization under standard Lean axioms of the second-order linear boundary value problem for
controlled jump-diffusion state expectations, global `C²` well-posedness and singularity
cancellation across Riccati blowups, feedback-linearized reductions, and closed-form regimes
(`a > 0`, `a < 0`, `a = 0`) from Section 2.1 of Olga Rozanova and Ilnar Manapov, *"Mean field
game equations with underlying jump-diffusion process"*, `arXiv:2108.00244v1`.

## Formalization notes (`arXiv:2108.00244v1`)

1. Eq. `(15)` and Eq. `(17)` omit `exp (2 * ∫ τ in 0..t, A τ)`
   multiplying `E(0) = x₀` (and prose in the proof of Theorem 2 prints `λ / k` instead of
   `λ M`).
2. For `a > 0`, `B(t)` prints `-b / √(2a) * tan θ` (and `+b * AT`) instead of `+b / √(2a) * tan θ`
   (and `-b * AT`), and Eq. `(18)` omits `x₀` and has sign discrepancies.
3. For `a < 0`, displays print `+√(-2a) * (T - t)` and `-a + 2 AT^2` instead of
   `-√(-2a) * (T - t)` and `-a - 2 AT^2` alongside sign discrepancies in `B(t)` and `E(T)`.

## Main declarations

* `Papers.arxiv_2108_00244.expectationTrajectory`,
  `Papers.arxiv_2108_00244.hasDerivWithinAt_expectationTrajectory`,
  `Papers.arxiv_2108_00244.theorem2_expectation_ode_and_bvp`: integrating-factor representation
  and second-order linear boundary value problem on `[0, T]`.
* `Papers.arxiv_2108_00244.expectation_robin_bvp_global_and_match`: global `C²` existence,
  interval uniqueness, and Riccati singularity cancellation across blowups.
* `Papers.arxiv_2108_00244.feedbackZeroStiffnessSol`,
  `Papers.arxiv_2108_00244.feedbackUndampedSol`,
  `Papers.arxiv_2108_00244.corollary1_feedback_linear_ode`: closed-form feedback reductions.
* `Papers.arxiv_2108_00244.posCaseAngle`, `Papers.arxiv_2108_00244.posCaseRiccatiA`,
  `Papers.arxiv_2108_00244.posCaseRiccatiB`,
  `Papers.arxiv_2108_00244.posCaseTerminalExpectation`,
  `Papers.arxiv_2108_00244.posCaseExpectation`,
  `Papers.arxiv_2108_00244.posCase_blowup_horizon_iff`,
  `Papers.arxiv_2108_00244.posCase_solves_riccati_and_B`,
  `Papers.arxiv_2108_00244.posCase_terminalExpectation_eq`,
  `Papers.arxiv_2108_00244.posCaseTerminalExpectation_zero_time`,
  `Papers.arxiv_2108_00244.posCaseTerminalExpectation_symm_jumps`,
  `Papers.arxiv_2108_00244.posCaseExpectation_wiener_and_jump_amplitude`: trigonometric regime
  (`a > 0`), Brownian-noise invariance, and asymmetric-jump oscillation amplitude monotonicity.
* `Papers.arxiv_2108_00244.negCaseAngle`, `Papers.arxiv_2108_00244.negCaseRiccatiA`,
  `Papers.arxiv_2108_00244.negCaseRiccatiB`,
  `Papers.arxiv_2108_00244.negCaseTerminalExpectation`,
  `Papers.arxiv_2108_00244.negCaseExpectation`,
  `Papers.arxiv_2108_00244.negCase_solves_riccati_and_B`,
  `Papers.arxiv_2108_00244.negCase_terminalExpectation_eq`,
  `Papers.arxiv_2108_00244.negCaseTerminalExpectation_zero_time`,
  `Papers.arxiv_2108_00244.negCaseTerminalExpectation_tendsto`,
  `Papers.arxiv_2108_00244.negCase_interior_convergence`: hyperbolic regime (`a < 0`) and
  turnpike boundary-layer convergence as `T → ∞`.
* `Papers.arxiv_2108_00244.zeroCaseRiccatiA`,
  `Papers.arxiv_2108_00244.zeroCase_nonvanishing_iff_all_nonneg`,
  `Papers.arxiv_2108_00244.zeroCase_nonvanishing_iff_lt_inv`,
  `Papers.arxiv_2108_00244.zeroCase_solves_riccati`,
  `Papers.arxiv_2108_00244.zeroCase_expectation_quadratic`: degenerate regime (`a = 0`).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2108_00244

private theorem hasDerivAt_const_add_trig (c₁ c₂ c₃ ω t : ℝ) : HasDerivAt (fun s ↦ c₁ + c₂ *
    Real.cos (ω * s) + c₃ * Real.sin (ω * s)) (-ω * c₂ * Real.sin (ω * t) + ω * c₃ * Real.cos (ω *
    t)) t := by
  have harg : HasDerivAt (fun s ↦ ω * s) ω t := (by simpa using (hasDerivAt_id t).const_mul ω)
  exact (((hasDerivAt_const t c₁).add (harg.cos.const_mul c₂)).add
    (harg.sin.const_mul c₃)).congr_deriv (by ring)

private theorem hasDerivAt_const_add_hyp (c₁ c₂ c₃ κ t : ℝ) : HasDerivAt (fun s ↦ c₁ + c₂ *
    Real.cosh (κ * s) + c₃ * Real.sinh (κ * s)) (κ * c₂ * Real.sinh (κ * t) + κ * c₃ * Real.cosh (κ
    * t)) t := by
  have harg : HasDerivAt (fun s ↦ κ * s) κ t := (by simpa using (hasDerivAt_id t).const_mul κ)
  exact (((hasDerivAt_const t c₁).add (harg.cosh.const_mul c₂)).add
    (harg.sinh.const_mul c₃)).congr_deriv (by ring)

private theorem hasDerivAt_quad (c₀ c₁ c₂ t : ℝ) :
    HasDerivAt (fun s ↦ c₀ + c₁ * s - (1 / 2) * c₂ * s ^ 2) (c₁ - c₂ * t) t :=
  (((hasDerivAt_const t c₀).add ((hasDerivAt_id t).const_mul c₁)).sub
    ((hasDerivAt_pow 2 t).const_mul ((1 / 2) * c₂))).congr_deriv (by simp only [mul_one]; ring)

private theorem tendsto_exp_neg_mul {κ : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ}
    (hu : Filter.Tendsto u Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun T ↦ Real.exp (-κ * u T)) Filter.atTop (nhds 0) :=
  (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.Tendsto.const_mul_atTop hκ hu)).congr
    fun T ↦ by dsimp only [Function.comp_apply]; congr 1; ring

private theorem hasDerivAt_trig_riccatiB {θ : ℝ → ℝ} {θ' c₁ c₂ c₃ t : ℝ} (hθ : HasDerivAt θ θ' t)
    (hcos : Real.cos (θ t) ≠ 0) : HasDerivAt (fun s ↦ c₁ * (Real.tan ∘ θ) s + c₂ * (((fun y ↦
    (Real.cos y)⁻¹) ∘ θ) s) - c₃) (c₁ * ((1 / Real.cos (θ t) ^ 2) * θ') + c₂ * (-(-Real.sin (θ t) *
    θ') / Real.cos (θ t) ^ 2)) t := ((((Real.hasDerivAt_tan hcos).comp t hθ).const_mul c₁).add
    ((((Real.hasDerivAt_cos (θ t)).comp t hθ).inv hcos).const_mul c₂)).sub_const c₃

private theorem hasDerivAt_hyp_riccatiB {θ : ℝ → ℝ} {θ' c₁ c₂ c₃ t : ℝ} (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ c₁ * (Real.tanh ∘ θ) s + c₂ * (((fun y ↦ (Real.cosh y)⁻¹) ∘ θ) s) - c₃) (c₁
    * ((1 / Real.cosh (θ t) ^ 2) * θ') + c₂ * (-Real.tanh (θ t) * (Real.cosh (θ t))⁻¹ * θ')) t :=
    ((((Real.hasDerivAt_tanh (θ t)).comp t hθ).const_mul c₁).add (((Real.hasDerivAt_inv_cosh (θ
    t)).comp t hθ).const_mul c₂)).sub_const c₃

/-! ### 1. Expectation Trajectory and Second-Order BVP -/

/-- State expectation trajectory `E(t)` generated by `(A, B)`, `lam`, `M`, and `x₀`. -/
noncomputable def expectationTrajectory (A B : ℝ → ℝ) (lam M x₀ t : ℝ) : ℝ := Real.exp (2 * ∫ τ in
    0..t, A τ) * x₀ + ∫ η in 0..t, Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * M)

/-- Explicit defining formula for `expectationTrajectory`. -/
theorem expectationTrajectory_def (A B : ℝ → ℝ) (lam M x₀ t : ℝ) : expectationTrajectory A B lam M
    x₀ t = Real.exp (2 * ∫ τ in 0..t, A τ) * x₀ + ∫ η in 0..t, Real.exp (2 * ∫ τ in η..t, A τ) * (B
    η + lam * M) := rfl

/-- At `t = 0`, `expectationTrajectory` equals `x₀`. -/
@[simp, grind =] theorem expectationTrajectory_zero (A B : ℝ → ℝ) (lam M x₀ : ℝ) :
    expectationTrajectory A B lam M x₀ 0 = x₀ := by simp [expectationTrajectory_def]

private theorem continuous_projIcc_comp {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f
    (Set.Icc a b)) : Continuous (fun u : ℝ ↦ f (Set.projIcc a b hab u)) := hf.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _

private theorem hasDerivWithinAt_anchoredExpectation {A B : ℝ → ℝ} {lam M y₀ t₀ T : ℝ}
    (ht₀T : t₀ ≤ T) (hA : ContinuousOn A (Set.Icc t₀ T)) (hB : ContinuousOn B (Set.Icc t₀ T)) :
    let F : ℝ → ℝ := fun t ↦ Real.exp (2 * ∫ τ in t₀..t, A τ) * y₀ +
      ∫ η in t₀..t, Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * M);
    F t₀ = y₀ ∧ ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt F (2 * A t * F t + B t + lam * M) (Set.Icc t₀ T) t := by
  intro F; refine ⟨by simp [F], fun t ht ↦ ?_⟩
  set AExt := fun u ↦ A (Set.projIcc t₀ T ht₀T u); set BExt := fun u ↦ B (Set.projIcc t₀ T ht₀T u)
  have hAExt := continuous_projIcc_comp ht₀T hA; have hBExt := continuous_projIcc_comp ht₀T hB
  set IExt := fun s ↦ ∫ u in t₀..s, AExt u
  have hI_d := fun s ↦ (hAExt.integral_hasStrictDerivAt t₀ s).hasDerivAt
  set g := fun η ↦ Real.exp (-2 * IExt η) * (BExt η + lam * M)
  have hg_c : Continuous g := (continuous_const.mul (continuous_iff_continuousAt.mpr
    fun s ↦ (hI_d s).continuousAt)).rexp.mul (hBExt.add continuous_const)
  set JExt := fun s ↦ ∫ η in t₀..s, g η
  have hJ_d := fun s ↦ (hg_c.integral_hasStrictDerivAt t₀ s).hasDerivAt
  set FExt := fun s ↦ Real.exp (2 * IExt s) * (y₀ + JExt s)
  have hFExt_d : ∀ s, HasDerivAt FExt (2 * AExt s * FExt s + BExt s + lam * M) s := fun s ↦ by
    refine (((hI_d s).const_mul 2).exp.mul ((hasDerivAt_const s y₀).add (hJ_d s))).congr_deriv ?_
    have hc : Real.exp (2 * IExt s) * Real.exp (-2 * IExt s) = 1 :=
      (by rw [← Real.exp_add, show 2 * IExt s + -2 * IExt s = 0 by ring, Real.exp_zero])
    dsimp only [FExt, g, Pi.add_apply]; linear_combination (BExt s + lam * M) * hc
  have hEqOn : Set.EqOn FExt F (Set.Icc t₀ T) := fun s hs ↦ by
    have hsub := Set.ordConnected_Icc.uIcc_subset ⟨le_rfl, ht₀T⟩ hs
    have hIs : IExt s = ∫ τ in t₀..s, A τ := intervalIntegral.integral_congr
      fun τ hτ ↦ (by simp only [AExt, Set.projIcc_of_mem ht₀T (hsub hτ)])
    have hInt : (∫ η in t₀..s, Real.exp (2 * IExt s) * g η) =
        ∫ η in t₀..s, Real.exp (2 * ∫ τ in η..s, A τ) * (B η + lam * M) :=
      intervalIntegral.integral_congr fun η hη ↦ by
        have hηm := hsub hη; have hsub2 := Set.ordConnected_Icc.uIcc_subset hηm hs
        have hIηs : (∫ τ in η..s, A τ) = IExt s - IExt η := by
          have hc : (∫ τ in η..s, A τ) = ∫ τ in η..s, AExt τ := intervalIntegral.integral_congr
            fun τ hτ ↦ (by simp only [AExt, Set.projIcc_of_mem ht₀T (hsub2 hτ)])
          dsimp only [IExt]; rw [← intervalIntegral.integral_add_adjacent_intervals
            (hAExt.intervalIntegrable t₀ η) (hAExt.intervalIntegrable η s), hc]; ring
        dsimp only [g, BExt]; rw [Set.projIcc_of_mem ht₀T hηm, ← mul_assoc,
          show Real.exp (2 * IExt s) * Real.exp (-2 * IExt η) = Real.exp (2 * ∫ τ in η..s, A τ)
            from by rw [hIηs, ← Real.exp_add]; congr 1; ring]
    dsimp only [FExt, F, JExt]
    rw [mul_add, ← intervalIntegral.integral_const_mul (Real.exp (2 * IExt s)) g, hInt, hIs]
  refine ((hFExt_d t).hasDerivWithinAt.congr hEqOn.symm (hEqOn ht).symm).congr_deriv ?_
  simp only [AExt, BExt, Set.projIcc_of_mem ht₀T ht, hEqOn ht]

/-- First-order linear ODE satisfied by `expectationTrajectory` on `[0, T]` (`0 ≤ T`). -/
theorem hasDerivWithinAt_expectationTrajectory {A B : ℝ → ℝ} {lam M x₀ T : ℝ} (hT : 0 ≤ T) (hA :
    ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T)) : ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt (expectationTrajectory A B lam M x₀) (2 * A t * expectationTrajectory A B lam
    M x₀ t + B t + lam * M) (Set.Icc 0 T) t := (hasDerivWithinAt_anchoredExpectation hT hA hB).2

/-- Second-order boundary value problem for the expectation trajectory on `[0, T]` (`0 ≤ T`). -/
theorem theorem2_expectation_ode_and_bvp {lam M M₂ δ T AT BT CT x₀ : ℝ}
    (hT : 0 ≤ T) {a b c A B C : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc 0 T)) (hb : ContinuousOn b (Set.Icc 0 T))
    (hsys : SatisfiesRiccatiSystem lam M M₂ δ T a b c AT BT CT A B C) :
    let E := expectationTrajectory A B lam M x₀; E 0 = x₀ ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt E (2 * A t * E t + B t + lam * M) (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ 2 * A s * E s + B s + lam * M)
      (-2 * a t * E t - b t) (Set.Icc 0 T) t) ∧
    ContinuousOn (fun t ↦ -2 * a t * E t - b t) (Set.Icc 0 T) ∧
    2 * A T * E T + B T + lam * M = 2 * AT * E T + BT + lam * M ∧
    E T = Real.exp (2 * ∫ τ in 0..T, A τ) * x₀ +
      ∫ η in 0..T, Real.exp (2 * ∫ τ in η..T, A τ) * (B η + lam * M) := by
  intro E; rw [satisfiesRiccatiSystem_iff] at hsys; rcases hsys with ⟨hode, hAT, hBT, _⟩
  have hE_d := hasDerivWithinAt_expectationTrajectory (lam := lam) (M := M) (x₀ := x₀) hT
    (fun t ht ↦ (hode t ht).1.continuousWithinAt) (fun t ht ↦ (hode t ht).2.1.continuousWithinAt)
  refine ⟨expectationTrajectory_zero A B lam M x₀, hE_d, fun t ht ↦
    ((((hode t ht).1.const_mul 2).mul (hE_d t ht)).add (hode t ht).2.1).add_const
      (lam * M) |>.congr_deriv (by ring),
    ((continuousOn_const.mul ha).mul (fun t ht ↦ (hE_d t ht).continuousWithinAt)).sub hb,
    by rw [hAT, hBT], rfl⟩

/-! ### 2. Global Robin BVP Well-Posedness and Singularity Cancellation -/

private noncomputable def homSin (a t : ℝ) : ℝ := if 0 < a then Real.sin (Real.sqrt (2 * a) * t) /
    Real.sqrt (2 * a) else if a < 0 then Real.sinh (Real.sqrt (-2 * a) * t) / Real.sqrt (-2 * a)
    else t

private noncomputable def homCos (a t : ℝ) : ℝ := if 0 < a then Real.cos (Real.sqrt (2 * a) * t)
    else if a < 0 then Real.cosh (Real.sqrt (-2 * a) * t) else 1

private theorem homSin_zero (a : ℝ) : homSin a 0 = 0 := by dsimp only [homSin]; split_ifs <;> simp
private theorem homCos_zero (a : ℝ) : homCos a 0 = 1 := by dsimp only [homCos]; split_ifs <;> simp

private theorem hasDerivAt_homSin (a t : ℝ) : HasDerivAt (homSin a) (homCos a t) t := by
  by_cases ha1 : 0 < a
  · have hω := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * a)).ne'
    exact ((hasDerivAt_const_add_trig 0 0 (1 / √(2 * a)) √(2 * a) t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [homSin, ha1, ↓reduceIte]; ring)).congr_deriv
      (by simp only [homCos, ha1, ↓reduceIte]; field_simp [hω]; ring)
  · by_cases ha2 : a < 0
    · have hκ : √(-(2 * a)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      exact ((hasDerivAt_const_add_hyp 0 0 (1 / √(-(2 * a))) √(-(2 * a)) t).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by
          simp only [homSin, ha1, ha2, ↓reduceIte, show -2 * a = -(2 * a) by ring];
              ring)).congr_deriv
        (by simp only [homCos, ha1, ha2, ↓reduceIte, show -2 * a = -(2 * a) by ring]
            field_simp [hκ]; ring)
    · exact ((hasDerivAt_id t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [homSin, ha1, ha2, ↓reduceIte, id_eq])).congr_deriv
        (by simp only [homCos, ha1, ha2, ↓reduceIte])

private theorem hasDerivAt_homCos (a t : ℝ) : HasDerivAt (homCos a) (-2 * a * homSin a t) t := by
  by_cases ha1 : 0 < a
  · have hω := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * a)).ne'
    exact ((hasDerivAt_const_add_trig 0 1 0 √(2 * a) t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [homCos, ha1, ↓reduceIte]; ring)).congr_deriv
      (by simp only [homSin, ha1, ↓reduceIte]; field_simp [hω]; rw [Real.sq_sqrt (by positivity)];
          ring)
  · by_cases ha2 : a < 0
    · have hκ : √(-(2 * a)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      exact ((hasDerivAt_const_add_hyp 0 1 0 √(-(2 * a)) t).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by
          simp only [homCos, ha1, ha2, ↓reduceIte, show -2 * a = -(2 * a) by ring];
              ring)).congr_deriv
        (by simp only [homSin, ha1, ha2, ↓reduceIte, show -2 * a = -(2 * a) by ring]
            field_simp [hκ]; rw [Real.sq_sqrt (by linarith)]; ring)
    · have ha0 : a = 0 := le_antisymm (not_lt.mp ha1) (not_lt.mp ha2)
      exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall
        fun s ↦ by simp only [homCos, ha1, ha2, ↓reduceIte])).congr_deriv (by rw [ha0]; ring)

private theorem hom_robin_denom_ne_zero {a AT T : ℝ} (hT : 0 ≤ T) (hnonres : (0 < a → Real.cos
    (Real.sqrt (2 * a) * T) - (2 * AT / Real.sqrt (2 * a)) * Real.sin (Real.sqrt (2 * a) * T) ≠ 0)
    ∧ (a < 0 → AT ≤ Real.sqrt (-a / 2)) ∧ (a = 0 → 2 * AT * T ≠ 1)) : homCos a T - 2 * AT * homSin
    a T ≠ 0 := by
  dsimp only [homCos, homSin]; split_ifs with ha1 ha2
  · convert hnonres.1 ha1 using 1; ring
  · set κ := Real.sqrt (-2 * a); have hκ : 0 < κ := Real.sqrt_pos.mpr (by linarith)
    have hcosh := Real.cosh_pos (κ * T); have htanh_nn := Real.tanh_nonneg (mul_nonneg hκ.le hT)
    have hhalf : Real.sqrt (-a / 2) = κ / 2 := (by rw [show κ = Real.sqrt (-2 * a) from rfl,
      show -2 * a = 4 * (-a / 2) by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; ring)
    have hAT : 2 * AT / κ ≤ 1 := (div_le_one hκ).mpr (by linarith [hhalf ▸ hnonres.2.1 ha2])
    have hprod_lt : (2 * AT / κ) * Real.tanh (κ * T) < 1 := by
      rcases le_or_gt (2 * AT / κ) 0 with hneg | hpos
      · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hneg htanh_nn) zero_lt_one
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hAT htanh_nn)
          (by simpa using Real.tanh_lt_one (κ * T))
    rw [show Real.cosh (κ * T) - 2 * AT * (Real.sinh (κ * T) / κ) = Real.cosh (κ * T) * (1 - (2 *
      AT / κ) * Real.tanh (κ * T)) from by rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcosh.ne',
      hκ.ne']]
    exact mul_ne_zero hcosh.ne' (sub_ne_zero.mpr hprod_lt.ne')
  · exact fun heq ↦ hnonres.2.2 (le_antisymm (not_lt.mp ha1) (not_lt.mp ha2)) (by linarith)

private theorem second_order_hom_eq_of_Icc {a t₀ T : ℝ} {d d' : ℝ → ℝ} (hd : ∀ t ∈ Set.Icc t₀ T,
    HasDerivWithinAt d (d' t) (Set.Icc t₀ T) t) (hd' : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt d' (-2
    * a * d t) (Set.Icc t₀ T) t) (hd0 : d t₀ = 0) : ∀ t ∈ Set.Icc t₀ T, d t = d' t₀ * homSin a (t -
    t₀) ∧ d' t = d' t₀ * homCos a (t - t₀) := by
  intro t ht; set w := fun s ↦ d s - d' t₀ * homSin a (s - t₀)
  set w' := fun s ↦ d' s - d' t₀ * homCos a (s - t₀)
  have hw : ∀ s ∈ Set.Icc t₀ T, HasDerivWithinAt w (w' s) (Set.Icc t₀ T) s := fun s hs ↦ by
    have hsub : HasDerivAt (fun u ↦ u - t₀) 1 s := (by simpa using (hasDerivAt_id s).sub_const t₀)
    exact ((hd s hs).sub ((((hasDerivAt_homSin a (s - t₀)).comp s hsub).congr_deriv
      (mul_one _)).const_mul (d' t₀)).hasDerivWithinAt).congr (fun _ _ ↦ rfl) rfl
  have hw' : ∀ s ∈ Set.Icc t₀ T, HasDerivWithinAt w' (-2 * a * w s) (Set.Icc t₀ T) s :=
    fun s hs ↦ by
      have hsub : HasDerivAt (fun u ↦ u - t₀) 1 s := (by simpa using (hasDerivAt_id s).sub_const t₀)
      have hcos : HasDerivAt (homCos a ∘ fun u ↦ u - t₀) (-2 * a * homSin a (s - t₀)) s :=
        ((hasDerivAt_homCos a (s - t₀)).comp s hsub).congr_deriv (mul_one _)
      exact (((hd' s hs).sub (hcos.const_mul (d' t₀)).hasDerivWithinAt).congr
        (fun _ _ ↦ rfl) rfl).congr_deriv (by dsimp only [w]; ring)
  have hbound : ∀ s ∈ Set.Icc t₀ T, ‖-2 * a * w s‖ ≤ |2 * a| * ‖w s‖ := fun s _ ↦ (by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      show |-2 * a| = |2 * a| from by rw [show -2 * a = -(2 * a) by ring, abs_neg]])
  have hmax := TauCeti.max_norm_le_exp_of_second_order hw hw' hbound ht
  rw [show w t₀ = 0 from by simp [w, hd0, homSin_zero],
    show w' t₀ = 0 from by simp [w', homCos_zero], norm_zero, max_self, zero_mul] at hmax
  exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp ((le_max_left _ _).trans hmax)),
    sub_eq_zero.mp (norm_le_zero_iff.mp ((le_max_right _ _).trans hmax))⟩

private theorem hom_robin_zero_of_Icc {a AT t₀ T : ℝ} {d d' : ℝ → ℝ} (ht₀T : t₀ ≤ T) (hden : homCos
    a (T - t₀) - 2 * AT * homSin a (T - t₀) ≠ 0) (hd : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt d (d'
    t) (Set.Icc t₀ T) t) (hd' : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt d' (-2 * a * d t) (Set.Icc t₀
    T) t) (hd0 : d t₀ = 0) (hdT' : d' T = 2 * AT * d T) : Set.EqOn d 0 (Set.Icc t₀ T) ∧ Set.EqOn d'
    0 (Set.Icc t₀ T) := by
  have hhom := second_order_hom_eq_of_Icc hd hd' hd0; obtain ⟨hdT, hd'T⟩ := hhom T ⟨ht₀T, le_rfl⟩
  have hzero : d' t₀ * (homCos a (T - t₀) - 2 * AT * homSin a (T - t₀)) = 0 := by
    calc d' t₀ * (homCos a (T - t₀) - 2 * AT * homSin a (T - t₀))
        = d' t₀ * homCos a (T - t₀) - 2 * AT * (d' t₀ * homSin a (T - t₀)) := by ring
      _ = d' T - 2 * AT * d T := by rw [← hdT, ← hd'T]
      _ = 0 := by rw [hdT']; ring
  have hd'0 : d' t₀ = 0 := (mul_eq_zero.mp hzero).resolve_right hden
  exact ⟨fun t ht ↦ by simpa [hd'0] using (hhom t ht).1,
    fun t ht ↦ by simpa [hd'0] using (hhom t ht).2⟩

private theorem contDiff_two_of_hasDerivAt {y v w : ℝ → ℝ}
    (hy : ∀ t : ℝ, HasDerivAt y (v t) t) (hv : ∀ t : ℝ, HasDerivAt v (w t) t)
    (hw : Continuous w) : ContDiff ℝ 2 y :=
  (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mpr ⟨fun t ↦ (hy t).differentiableAt,
    fun h ↦ absurd h (by decide), by
      rw [show deriv y = v from funext fun t ↦ (hy t).deriv]
      exact contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hv t).differentiableAt,
        by rw [show deriv v = w from funext fun t ↦ (hv t).deriv]; exact hw⟩⟩

private theorem exists_global_oscillator_ivp (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (y₀ v₀ t₀ : ℝ)
    : ∃ y v : ℝ → ℝ, ContDiff ℝ 2 y ∧ y t₀ = y₀ ∧ v t₀ = v₀ ∧ (∀ t : ℝ, HasDerivAt y (v t) t) ∧ (∀
    t : ℝ, HasDerivAt v (-2 * a * y t - f t) t) := by
  let M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    ((-2 * a) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  obtain ⟨z, ⟨hz0, hz⟩, _⟩ := M.existsUnique_hasDerivAt_add
    ((continuous_const (y := (0 : ℝ))).prodMk hf.neg) (y₀, v₀) t₀
  let y := fun t ↦ (z t).1; let v := fun t ↦ (z t).2
  have hy : ∀ t, HasDerivAt y (v t) t := fun t ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz t)).congr_deriv
      (by dsimp only [v]; simp [M])
  have hv : ∀ t, HasDerivAt v (-2 * a * y t - f t) t := fun t ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz t)).congr_deriv
      (by dsimp only [y]; simp [M, sub_eq_add_neg])
  exact ⟨y, v, contDiff_two_of_hasDerivAt hy hv (((continuous_const (y := -2 * a)).mul
    (continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt)).sub hf),
    congrArg Prod.fst hz0, congrArg Prod.snd hz0, hy, hv⟩

private theorem hom_robin_backward_ne_zero {a AT t₀ T : ℝ} (ht₀T : t₀ ≤ T) {A : ℝ → ℝ} (hA : ∀ t ∈
    Set.Icc t₀ T, HasDerivWithinAt A (-a - 2 * A t ^ 2) (Set.Icc t₀ T) t) (hAT : A T = AT) : homCos
    a (T - t₀) - 2 * AT * homSin a (T - t₀) ≠ 0 := by
  have hA_c : ContinuousOn A (Set.Icc t₀ T) := fun t ht ↦ (hA t ht).continuousWithinAt
  set u := fun t ↦ homCos a (T - t) - 2 * AT * homSin a (T - t)
  set u' := fun t ↦ 2 * a * homSin a (T - t) + 2 * AT * homCos a (T - t)
  have hu_d : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt u (u' t) (Set.Icc t₀ T) t := fun t _ ↦ by
    have hsub := ((hasDerivAt_id t).const_sub T).congr_deriv (zero_sub (1 : ℝ)).symm
    exact (((hasDerivAt_homCos a (T - t)).comp t hsub).sub (((hasDerivAt_homSin a (T - t)).comp t
      hsub).const_mul (2 * AT))).hasDerivWithinAt.congr_deriv (by dsimp only [u']; ring)
  have hu'_d : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt u' (-2 * a * u t) (Set.Icc t₀ T) t :=
    fun t _ ↦ by
      have hsub := ((hasDerivAt_id t).const_sub T).congr_deriv (zero_sub (1 : ℝ)).symm
      exact ((((hasDerivAt_homSin a (T - t)).comp t hsub).const_mul (2 * a)).add
          (((hasDerivAt_homCos
        a (T - t)).comp t hsub).const_mul (2 * AT))).hasDerivWithinAt.congr_deriv
        (by dsimp only [u]; ring)
  set w := fun t ↦ u' t - 2 * A t * u t
  have hw_d : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt w ((-2 * A t) • w t) (Set.Icc t₀ T) t :=
    fun t ht ↦ ((hu'_d t ht).sub (((hA t ht).const_mul 2).mul (hu_d t ht))).congr_deriv
      (by simp only [w, smul_eq_mul]; ring)
  have hT_mem : T ∈ Set.Icc t₀ T := ⟨ht₀T, le_rfl⟩
  have hw_zero : ∀ t ∈ Set.Icc t₀ T, w t = 0 := fun t ht ↦ by
    have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
      Set.ordConnected_Icc (continuousOn_const.mul hA_c) hw_d hT_mem ht
    rwa [show w T = 0 by simp only [w, u, u', sub_self, homSin_zero, homCos_zero, hAT]; ring,
      smul_zero] at hsol
  have hu_ode : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt u ((2 * A t) • u t) (Set.Icc t₀ T) t :=
    fun t ht ↦ (hu_d t ht).congr_deriv
        (by have := hw_zero t ht; simp only [w, smul_eq_mul] at *; linarith)
  have hut₀ := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    Set.ordConnected_Icc (continuousOn_const.mul hA_c) hu_ode hT_mem ⟨le_rfl, ht₀T⟩
  rw [show u T = 1 by simp [u, homSin_zero, homCos_zero], smul_eq_mul, mul_one] at hut₀
  rw [show homCos a (T - t₀) - 2 * AT * homSin a (T - t₀) = u t₀ from rfl, hut₀]
  exact (Real.exp_pos _).ne'

/-- Global `C²` existence, interval uniqueness, and Riccati singularity cancellation for the
constant-`a` Robin BVP `E''(t) + 2 a E(t) = -b(t)`, `E(0) = x₀`, `E'(T) = 2 AT E(T) + BT + lam *
M`. -/
theorem expectation_robin_bvp_global_and_match {a lam M AT BT x₀ T : ℝ} (hT : 0 ≤ T) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Set.Icc 0 T)) (hnonres : (0 < a → Real.cos (Real.sqrt (2 * a) * T) - (2 *
    AT / Real.sqrt (2 * a)) * Real.sin (Real.sqrt (2 * a) * T) ≠ 0) ∧ (a < 0 → AT ≤ Real.sqrt (-a /
    2)) ∧ (a = 0 → 2 * AT * T ≠ 1)) : ∃ E E' : ℝ → ℝ, ContDiff ℝ 2 E ∧ (∀ t : ℝ, HasDerivAt E (E'
    t) t) ∧ (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt E' (-2 * a * E t - b t) (Set.Icc 0 T) t) ∧ E 0 =
    x₀ ∧ E' T = 2 * AT * E T + BT + lam * M ∧ (∀ F F' : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt
    F (F' t) (Set.Icc 0 T) t) → (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt F' (-2 * a * F t - b t)
    (Set.Icc 0 T) t) → F 0 = x₀ → F' T = 2 * AT * F T + BT + lam * M → Set.EqOn F E (Set.Icc 0 T) ∧
    Set.EqOn F' E' (Set.Icc 0 T)) ∧ (∀ t₀ ∈ Set.Icc 0 T, ∀ A B : ℝ → ℝ, (∀ t ∈ Set.Icc t₀ T,
    HasDerivWithinAt A (-a - 2 * A t ^ 2) (Set.Icc t₀ T) t) → (∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt
    B (-2 * A t * B t - 2 * lam * M * A t - b t) (Set.Icc t₀ T) t) → A T = AT → B T = BT → ∀ t ∈
    Set.Icc t₀ T, E t = Real.exp (2 * ∫ τ in t₀..t, A τ) * E t₀ + ∫ η in t₀..t, Real.exp (2 * ∫ τ
    in η..t, A τ) * (B η + lam * M)) := by
  set bExt := fun u ↦ b (Set.projIcc 0 T hT u); have hbExt := continuous_projIcc_comp hT hb
  obtain ⟨yp, vp, _, hyp0, _, hyp_d, hvp_d⟩ := exists_global_oscillator_ivp a hbExt x₀ 0 0
  set denom := homCos a T - 2 * AT * homSin a T
  have hdenom : denom ≠ 0 := hom_robin_denom_ne_zero hT hnonres
  set c := ((BT + lam * M) - (vp T - 2 * AT * yp T)) / denom
  set E := fun t ↦ yp t + c * homSin a t; set E' := fun t ↦ vp t + c * homCos a t
  have hE_d : ∀ t, HasDerivAt E (E' t) t := fun t ↦ (hyp_d t).add ((hasDerivAt_homSin a t).const_mul
      c)
  have hE'_d : ∀ t, HasDerivAt E' (-2 * a * E t - bExt t) t := fun t ↦
    ((hvp_d t).add ((hasDerivAt_homCos a t).const_mul c)).congr_deriv (by dsimp only [E]; ring)
  have hE_cd2 : ContDiff ℝ 2 E := contDiff_two_of_hasDerivAt hE_d hE'_d (((continuous_const
    (y := -2 * a)).mul (continuous_iff_continuousAt.mpr fun t ↦ (hE_d t).continuousAt)).sub hbExt)
  have hE'_Icc : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt E' (-2 * a * E t - b t) (Set.Icc 0 T) t :=
    fun t ht ↦ (hE'_d t).hasDerivWithinAt.congr_deriv
        (by simp only [bExt, Set.projIcc_of_mem hT ht])
  have hE0 : E 0 = x₀ := (by simp [E, hyp0, homSin_zero])
  have hET : E' T = 2 * AT * E T + BT + lam * M := by
    have hcalc : E' T - 2 * AT * E T = (vp T - 2 * AT * yp T) + c * denom :=
      (by dsimp only [E, E', denom]; ring)
    linarith [div_mul_cancel₀ ((BT + lam * M) - (vp T - 2 * AT * yp T)) hdenom]
  refine ⟨E, E', hE_cd2, hE_d, hE'_Icc, hE0, hET, ?_, ?_⟩
  · intro F F' hF hF' hF0 hFT
    have hz := hom_robin_zero_of_Icc hT (by simpa [denom] using hdenom)
      (fun t ht ↦ ((hF t ht).sub (hE_d t).hasDerivWithinAt).congr_deriv (by simp [Pi.sub_apply]))
      (fun t ht ↦ ((hF' t ht).sub (hE'_Icc t ht)).congr_deriv (by simp [Pi.sub_apply]; ring))
      (by simp [hF0, hE0]) (by simp [Pi.sub_apply, hFT, hET]; ring)
    exact ⟨fun t ht ↦ sub_eq_zero.mp (hz.1 ht), fun t ht ↦ sub_eq_zero.mp (hz.2 ht)⟩
  · intro t₀ ht₀ A B hA hB hAT hBT
    have hsub : Set.Icc t₀ T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht₀.1 le_rfl
    obtain ⟨hFt₀, hF_d⟩ := hasDerivWithinAt_anchoredExpectation ht₀.2
      (fun t ht ↦ (hA t ht).continuousWithinAt) (fun t ht ↦ (hB t ht).continuousWithinAt)
    set F := fun t ↦ Real.exp (2 * ∫ τ in t₀..t, A τ) * E t₀ +
      ∫ η in t₀..t, Real.exp (2 * ∫ τ in η..t, A τ) * (B η + lam * M)
    set F' := fun t ↦ 2 * A t * F t + B t + lam * M
    have hF'_d : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt F' (-2 * a * F t - b t) (Set.Icc t₀ T) t :=
      fun t ht ↦ ((((hA t ht).const_mul 2).mul (hF_d t ht)).add (hB t ht)).add_const
        (lam * M) |>.congr_deriv (by ring)
    have hz := hom_robin_zero_of_Icc ht₀.2 (hom_robin_backward_ne_zero ht₀.2 hA hAT)
      (fun t ht ↦ ((hF_d t ht).sub (hE_d t).hasDerivWithinAt).congr_deriv
          (by simp [Pi.sub_apply, F']))
      (fun t ht ↦ ((hF'_d t ht).sub ((hE'_Icc t (hsub ht)).mono hsub)).congr_deriv
        (by simp [Pi.sub_apply]; ring))
      (sub_eq_zero.mpr hFt₀) (by simp [Pi.sub_apply, F', hAT, hBT, hET]; ring)
    intro t ht; exact (sub_eq_zero.mp (hz.1 ht)).symm

/-! ### 3. Feedback Linear Second-Order ODE -/

/-- Closed-form general solution to `E''(t) + b₂ E'(t) = -b₀` with `E(0) = x₀` and `E'(0) = v₀`. -/
noncomputable def feedbackZeroStiffnessSol (b₀ b₂ x₀ v₀ t : ℝ) : ℝ := if b₂ = 0 then x₀ + v₀ * t -
    (1 / 2) * b₀ * t ^ 2 else x₀ - (b₀ / b₂) * t + ((v₀ + b₀ / b₂) / b₂) * (1 - Real.exp (-b₂ * t))

/-- Explicit defining formula for `feedbackZeroStiffnessSol`. -/
theorem feedbackZeroStiffnessSol_def (b₀ b₂ x₀ v₀ t : ℝ) : feedbackZeroStiffnessSol b₀ b₂ x₀ v₀ t =
    if b₂ = 0 then x₀ + v₀ * t - (1 / 2) * b₀ * t ^ 2 else x₀ - (b₀ / b₂) * t + ((v₀ + b₀ / b₂) /
    b₂) * (1 - Real.exp (-b₂ * t)) := rfl

/-- Closed-form general solution to `E''(t) + k E(t) = -b₀` with `E(0) = x₀` and `E'(0) = v₀`. -/
noncomputable def feedbackUndampedSol (k b₀ x₀ v₀ t : ℝ) : ℝ := if 0 < k then -(b₀ / k) + (x₀ + b₀
    / k) * Real.cos (Real.sqrt k * t) + (v₀ / Real.sqrt k) * Real.sin (Real.sqrt k * t) else if k <
    0 then -(b₀ / k) + (x₀ + b₀ / k) * Real.cosh (Real.sqrt (-k) * t) + (v₀ / Real.sqrt (-k)) *
    Real.sinh (Real.sqrt (-k) * t) else x₀ + v₀ * t - (1 / 2) * b₀ * t ^ 2

/-- Explicit defining formula for `feedbackUndampedSol`. -/
theorem feedbackUndampedSol_def (k b₀ x₀ v₀ t : ℝ) : feedbackUndampedSol k b₀ x₀ v₀ t = if 0 < k
    then -(b₀ / k) + (x₀ + b₀ / k) * Real.cos (Real.sqrt k * t) + (v₀ / Real.sqrt k) * Real.sin
    (Real.sqrt k * t) else if k < 0 then -(b₀ / k) + (x₀ + b₀ / k) * Real.cosh (Real.sqrt (-k) * t)
    + (v₀ / Real.sqrt (-k)) * Real.sinh (Real.sqrt (-k) * t) else x₀ + v₀ * t - (1 / 2) * b₀ * t ^
    2 := rfl

private noncomputable def feedbackZeroStiffnessDeriv (b₀ b₂ v₀ t : ℝ) : ℝ := if b₂ = 0 then v₀ - b₀
    * t else -(b₀ / b₂) + (v₀ + b₀ / b₂) * Real.exp (-b₂ * t)

private noncomputable def feedbackUndampedDeriv (k b₀ x₀ v₀ t : ℝ) : ℝ := if 0 < k then -Real.sqrt
    k * (x₀ + b₀ / k) * Real.sin (Real.sqrt k * t) + v₀ * Real.cos (Real.sqrt k * t) else if k < 0
    then Real.sqrt (-k) * (x₀ + b₀ / k) * Real.sinh (Real.sqrt (-k) * t) + v₀ * Real.cosh
    (Real.sqrt (-k) * t) else v₀ - b₀ * t

private theorem feedbackZeroStiffnessSol_ode (b₀ b₂ x₀ v₀ : ℝ) : feedbackZeroStiffnessSol b₀ b₂ x₀
    v₀ 0 = x₀ ∧ feedbackZeroStiffnessDeriv b₀ b₂ v₀ 0 = v₀ ∧ (∀ t : ℝ, HasDerivAt
    (feedbackZeroStiffnessSol b₀ b₂ x₀ v₀) (feedbackZeroStiffnessDeriv b₀ b₂ v₀ t) t) ∧ (∀ t : ℝ,
    HasDerivAt (feedbackZeroStiffnessDeriv b₀ b₂ v₀) (-b₂ * feedbackZeroStiffnessDeriv b₀ b₂ v₀ t -
    b₀) t) := by
  by_cases hb₂ : b₂ = 0
  · subst hb₂
    have h1 : feedbackZeroStiffnessSol b₀ 0 x₀ v₀ = fun t ↦ x₀ + v₀ * t - (1 / 2) * b₀ * t ^ 2 :=
      funext fun t ↦ (by simp [feedbackZeroStiffnessSol])
    have h2 : feedbackZeroStiffnessDeriv b₀ 0 v₀ = fun t ↦ v₀ - b₀ * t :=
      funext fun t ↦ (by simp [feedbackZeroStiffnessDeriv])
    rw [h1, h2]; refine ⟨by ring, by ring, fun t ↦ hasDerivAt_quad x₀ v₀ b₀ t, fun t ↦
      ((hasDerivAt_const t v₀).sub ((hasDerivAt_id t).const_mul b₀)).congr_deriv
        (by simp only [mul_one]; ring)⟩
  · have h1 : feedbackZeroStiffnessSol b₀ b₂ x₀ v₀ = fun t ↦ x₀ - (b₀ / b₂) * t +
        ((v₀ + b₀ / b₂) / b₂) * (1 - Real.exp (-b₂ * t)) :=
      funext fun t ↦ (by simp [feedbackZeroStiffnessSol, hb₂])
    have h2 : feedbackZeroStiffnessDeriv b₀ b₂ v₀ = fun t ↦ -(b₀ / b₂) +
        (v₀ + b₀ / b₂) * Real.exp (-b₂ * t) :=
      funext fun t ↦ (by simp [feedbackZeroStiffnessDeriv, hb₂])
    rw [h1, h2]; refine ⟨by simp, by simp, fun t ↦ ?_, fun t ↦ ?_⟩
    · refine (((hasDerivAt_const t x₀).sub ((hasDerivAt_id t).const_mul (b₀ / b₂))).add
        (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (-b₂)).exp).const_mul
          ((v₀ + b₀ / b₂) / b₂))).congr_deriv
              (by simp only [id_eq, mul_one]; field_simp [hb₂]; ring)
    · refine ((hasDerivAt_const t (-(b₀ / b₂))).add (((hasDerivAt_id t).const_mul
        (-b₂)).exp.const_mul (v₀ + b₀ / b₂))).congr_deriv
            (by simp only [id_eq, mul_one]; field_simp [hb₂]; ring)

private theorem feedbackUndampedSol_ode (k b₀ x₀ v₀ : ℝ) : feedbackUndampedSol k b₀ x₀ v₀ 0 = x₀ ∧
    feedbackUndampedDeriv k b₀ x₀ v₀ 0 = v₀ ∧ (∀ t : ℝ, HasDerivAt (feedbackUndampedSol k b₀ x₀ v₀)
    (feedbackUndampedDeriv k b₀ x₀ v₀ t) t) ∧ (∀ t : ℝ, HasDerivAt (feedbackUndampedDeriv k b₀ x₀
    v₀) (-k * feedbackUndampedSol k b₀ x₀ v₀ t - b₀) t) := by
  by_cases hk1 : 0 < k
  · have hω := (Real.sqrt_pos.mpr hk1).ne'
    have h1 : feedbackUndampedSol k b₀ x₀ v₀ = fun t ↦ -(b₀ / k) + (x₀ + b₀ / k) *
        Real.cos (Real.sqrt k * t) + (v₀ / Real.sqrt k) * Real.sin (Real.sqrt k * t) :=
      funext fun t ↦ (by simp [feedbackUndampedSol, hk1])
    have h2 : feedbackUndampedDeriv k b₀ x₀ v₀ = fun t ↦ 0 + v₀ * Real.cos (Real.sqrt k * t) +
        (-Real.sqrt k * (x₀ + b₀ / k)) * Real.sin (Real.sqrt k * t) :=
      funext fun t ↦ (by simp [feedbackUndampedDeriv, hk1]; ring)
    rw [h1, h2]; refine ⟨by simp, by simp, fun t ↦ ?_, fun t ↦ ?_⟩
    · exact (hasDerivAt_const_add_trig (-(b₀ / k)) (x₀ + b₀ / k) (v₀ / Real.sqrt k)
        (Real.sqrt k) t).congr_deriv (by field_simp [hω]; ring)
    · exact (hasDerivAt_const_add_trig 0 v₀ (-Real.sqrt k * (x₀ + b₀ / k)) (Real.sqrt k)
        t).congr_deriv (by field_simp [hk1.ne', hω]; rw [Real.sq_sqrt hk1.le]; ring)
  · by_cases hk2 : k < 0
    · have hκ := (Real.sqrt_pos.mpr (neg_pos.mpr hk2)).ne'
      have h1 : feedbackUndampedSol k b₀ x₀ v₀ = fun t ↦ -(b₀ / k) + (x₀ + b₀ / k) *
          Real.cosh (Real.sqrt (-k) * t) + (v₀ / Real.sqrt (-k)) * Real.sinh (Real.sqrt (-k) * t) :=
        funext fun t ↦ (by simp [feedbackUndampedSol, hk1, hk2])
      have h2 : feedbackUndampedDeriv k b₀ x₀ v₀ = fun t ↦ 0 + v₀ * Real.cosh (Real.sqrt (-k) * t) +
          (Real.sqrt (-k) * (x₀ + b₀ / k)) * Real.sinh (Real.sqrt (-k) * t) :=
        funext fun t ↦ (by simp [feedbackUndampedDeriv, hk1, hk2]; ring)
      rw [h1, h2]; refine ⟨by simp, by simp, fun t ↦ ?_, fun t ↦ ?_⟩
      · exact (hasDerivAt_const_add_hyp (-(b₀ / k)) (x₀ + b₀ / k) (v₀ / Real.sqrt (-k))
          (Real.sqrt (-k)) t).congr_deriv (by field_simp [hκ]; ring)
      · exact (hasDerivAt_const_add_hyp 0 v₀ (Real.sqrt (-k) * (x₀ + b₀ / k)) (Real.sqrt (-k))
          t).congr_deriv (by field_simp [hk2.ne, hκ]; rw [Real.sq_sqrt (neg_pos.mpr hk2).le]; ring)
    · have hk0 : k = 0 := le_antisymm (not_lt.mp hk1) (not_lt.mp hk2)
      have h1 : feedbackUndampedSol k b₀ x₀ v₀ = fun t ↦ x₀ + v₀ * t - (1 / 2) * b₀ * t ^ 2 :=
        funext fun t ↦ (by simp [feedbackUndampedSol, hk1, hk2])
      have h2 : feedbackUndampedDeriv k b₀ x₀ v₀ = fun t ↦ v₀ - b₀ * t :=
        funext fun t ↦ (by simp [feedbackUndampedDeriv, hk1, hk2])
      rw [h1, h2, hk0]; refine ⟨by ring, by ring, fun t ↦ hasDerivAt_quad x₀ v₀ b₀ t, fun t ↦
        ((hasDerivAt_const t v₀).sub ((hasDerivAt_id t).const_mul b₀)).congr_deriv
          (by simp only [mul_one]; ring)⟩

/-- Feedback linear second-order ODE reduction: when `b(t) = b₀ + b₁ E(t) + b₂ E'(t)`, `E'' + b₂ E'
+ (2a + b₁) E = -b₀` on `[0, T]`, and `E` coincides on `[0, T]` with `feedbackZeroStiffnessSol`
when `2a + b₁ = 0` and with `feedbackUndampedSol` when `b₂ = 0`. -/
theorem corollary1_feedback_linear_ode {a b₀ b₁ b₂ T : ℝ} (hT : 0 ≤ T) {E E' : ℝ → ℝ} (hE : ∀ t ∈
    Set.Icc 0 T, HasDerivWithinAt E (E' t) (Set.Icc 0 T) t) (hE' : ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt E' (-2 * a * E t - (b₀ + b₁ * E t + b₂ * E' t)) (Set.Icc 0 T) t) : (∀ t ∈
    Set.Icc 0 T, HasDerivWithinAt E' (-b₂ * E' t - (2 * a + b₁) * E t - b₀) (Set.Icc 0 T) t) ∧ (2 *
    a + b₁ = 0 → ∀ t ∈ Set.Icc 0 T, E t = feedbackZeroStiffnessSol b₀ b₂ (E 0) (E' 0) t) ∧ (b₂ = 0
    → ∀ t ∈ Set.Icc 0 T, E t = feedbackUndampedSol (2 * a + b₁) b₀ (E 0) (E' 0) t) := by
  have hode : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt E' (-b₂ * E' t - (2 * a + b₁) * E t - b₀) (Set.Icc 0 T) t :=
    fun t ht ↦ (hE' t ht).congr_deriv (by ring)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  refine ⟨hode, fun hstiff t ht ↦ ?_, fun hdamp t ht ↦ ?_⟩
  · obtain ⟨hS0, hS'0, hS_d, hS'_d⟩ := feedbackZeroStiffnessSol_ode b₀ b₂ (E 0) (E' 0)
    have hdiff' : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun u ↦ E' u - feedbackZeroStiffnessDeriv b₀ b₂ (E' 0) u)
          ((-b₂) • (E' s - feedbackZeroStiffnessDeriv b₀ b₂ (E' 0) s)) (Set.Icc 0 T) s :=
      fun s hs ↦ ((hode s hs).sub (hS'_d s).hasDerivWithinAt).congr_deriv
        (by rw [hstiff]; simp only [smul_eq_mul]; ring)
    have hE'S' : ∀ s ∈ Set.Icc 0 T, E' s = feedbackZeroStiffnessDeriv b₀ b₂ (E' 0) s :=
      fun s hs ↦ by
        have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
          Set.ordConnected_Icc continuousOn_const hdiff' h0_mem hs
        rwa [hS'0, sub_self, smul_zero, sub_eq_zero] at hsol
    have hdiff : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (fun u ↦ E u - feedbackZeroStiffnessSol b₀ b₂
        (E 0) (E' 0) u) 0 (Set.Icc 0 T) s :=
      fun s hs ↦ ((hE s hs).sub (hS_d s).hasDerivWithinAt).congr_deriv
          (by rw [hE'S' s hs, sub_self])
    have hb := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff (C := 0) (fun _ _ ↦ norm_zero.le) h0_mem ht
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero, hS0, sub_self, sub_eq_zero] at hb
  · obtain ⟨hU0, hU'0, hU_d, hU'_d⟩ := feedbackUndampedSol_ode (2 * a + b₁) b₀ (E 0) (E' 0)
    have hhom := second_order_hom_eq_of_Icc (a := a + b₁ / 2)
      (d := fun u ↦ E u - feedbackUndampedSol (2 * a + b₁) b₀ (E 0) (E' 0) u)
      (d' := fun u ↦ E' u - feedbackUndampedDeriv (2 * a + b₁) b₀ (E 0) (E' 0) u)
      (fun s hs ↦ (hE s hs).sub (hU_d s).hasDerivWithinAt)
      (fun s hs ↦ ((hode s hs).sub (hU'_d s).hasDerivWithinAt).congr_deriv (by rw [hdamp]; ring))
      (sub_eq_zero.mpr hU0.symm) t ht
    have h := hhom.1; rwa [hU'0, sub_self, zero_mul, sub_eq_zero] at h

/-! ### 4. Unified Quadratic-Regime Algebraic Identities -/

private theorem quad_alg_riccatiA {σ s c sa s2 : ℝ} (hc : c ≠ 0) (hs2 : s2 ≠ 0) (hσ : σ ^ 2 = 1)
    (hpyth : c ^ 2 + σ * s ^ 2 = 1) (hs2_sq : s2 ^ 2 = 2) : (sa / s2) * ((1 / c ^ 2) * -(σ * s2 *
    sa)) = -(σ * sa ^ 2) - 2 * ((sa / s2) * (s / c)) ^ 2 := by
  have hc_sq : c ^ 2 = 1 - σ * s ^ 2 := eq_sub_of_add_eq hpyth
  field_simp [hc, hs2]; ring_nf; rw [hc_sq]; ring_nf; rw [hs2_sq, hσ]; ring

private theorem quad_alg_riccatiB {σ b lam M AT BT s c sa s2 sd : ℝ}
    (hc : c ≠ 0) (hsa : sa ≠ 0) (hs2 : s2 ≠ 0) (hsd : sd ≠ 0)
    (hσ : σ ^ 2 = 1) (hpyth : c ^ 2 + σ * s ^ 2 = 1) (hs2_sq : s2 ^ 2 = 2) :
    let A := (sa / s2) * (s / c);
    let B := (σ * b / (s2 * sa)) * (s / c) + ((sa ^ 2 * BT - σ * b * AT) / (sa * sd * c)) -
      (1 - sa / (sd * c)) * (lam * M);
    (σ * b / (s2 * sa)) * ((1 / c ^ 2) * -(σ * s2 * sa)) +
        ((sa ^ 2 * BT - σ * b * AT) / (sa * sd) + lam * M * (sa / sd)) *
          (-(s2 * sa * s / c ^ 2)) =
      -2 * A * B - 2 * lam * M * A - b := by
  have hc_sq : c ^ 2 = 1 - σ * s ^ 2 := eq_sub_of_add_eq hpyth
  have hs3 : s2 ^ 3 = 2 * s2 := by linear_combination s2 * hs2_sq
  field_simp [hc, hsa, hs2, hsd]; ring_nf; rw [hs2_sq, hs3, hc_sq, hσ]; ring

private theorem quad_alg_B_terminal {σ b lam M AT BT sa s2 sd : ℝ} (hsa : sa ≠ 0) (hs2 : s2 ≠ 0)
    (hsd : sd ≠ 0) : (σ * b / (s2 * sa)) * ((s2 / sa) * AT) + ((sa ^ 2 * BT - σ * b * AT) / ((sa *
    sd) * (sa / sd))) - (1 - sa / (sd * (sa / sd))) * (lam * M) = BT := by
  field_simp [hsa, hs2, hsd]; ring

private theorem quad_alg_expectation0 {σ b lam M AT BT x₀ s₀ c₀ sa s2 sd : ℝ}
    (hc₀ : c₀ ≠ 0) (hsa : sa ≠ 0) (hs2 : s2 ≠ 0) (hsd : sd ≠ 0)
    (hσ : σ ^ 2 = 1) (hs2_sq : s2 ^ 2 = 2) (hsd_sq : sd ^ 2 = sa ^ 2 + σ * 2 * AT ^ 2) :
    let C := BT + lam * M;
    let ET := ((σ * b + 2 * sa ^ 2 * x₀) / (2 * (sa * sd) * c₀)) +
      ((-b * AT + σ * sa ^ 2 * C) / (s2 * sa * (sa ^ 2 + σ * 2 * AT ^ 2))) * (s₀ / c₀) -
      (σ * (b + 2 * AT * C)) / (2 * (sa ^ 2 + σ * 2 * AT ^ 2));
    let cosα := sa / sd; let sinα := (s2 * AT) / sd;
    ET * (c₀ * cosα + σ * s₀ * sinα) -
        ((2 * AT * ET + C) / (s2 * sa)) * (σ * (s₀ * cosα - c₀ * sinα)) -
        (b / (2 * σ * sa ^ 2)) * (1 - (c₀ * cosα + σ * s₀ * sinα)) = x₀ := by
  have hσ_ne : σ ≠ 0 := fun h ↦ by rw [h] at hσ; norm_num at hσ
  have hσ3 : σ ^ 3 = σ := by linear_combination σ * hσ
  have hs3 : s2 ^ 3 = 2 * s2 := by linear_combination s2 * hs2_sq
  rw [← hsd_sq]
  have hd3 : sd ^ 3 = (sa ^ 2 + σ * 2 * AT ^ 2) * sd := by linear_combination sd * hsd_sq
  field_simp [hc₀, hsa, hs2, hsd, hσ_ne]
  ring_nf; simp only [hs2_sq, hs3, hsd_sq, hd3, hσ, hσ3]; ring_nf; rw [hσ]; ring

/-! ### 5. Closed-Form Solutions for `a > 0` -/

/-- Phase angle `arctan (√(2 / a) * AT) + √(2 * a) * (T - t)` for `a > 0`. -/
noncomputable def posCaseAngle (a AT T t : ℝ) : ℝ := Real.arctan (Real.sqrt (2 / a) * AT) +
    Real.sqrt (2 * a) * (T - t)

/-- Explicit defining formula for `posCaseAngle`. -/
theorem posCaseAngle_def (a AT T t : ℝ) : posCaseAngle a AT T t = Real.arctan (Real.sqrt (2 / a) *
    AT) + Real.sqrt (2 * a) * (T - t) := rfl

/-- At `t = T`, `posCaseAngle a AT T T` equals `arctan (√(2 / a) * AT)`. -/
@[simp, grind =] theorem posCaseAngle_self (a AT T : ℝ) :
    posCaseAngle a AT T T = Real.arctan (Real.sqrt (2 / a) * AT) := by simp [posCaseAngle_def]

/-- Closed-form Riccati coefficient `A(t)` for `a > 0`. -/
noncomputable def posCaseRiccatiA (a AT T t : ℝ) : ℝ := Real.sqrt (a / 2) * Real.tan (posCaseAngle
    a AT T t)

/-- Explicit defining formula for `posCaseRiccatiA`. -/
theorem posCaseRiccatiA_def (a AT T t : ℝ) : posCaseRiccatiA a AT T t = Real.sqrt (a / 2) *
    Real.tan (posCaseAngle a AT T t) := rfl

/-- Closed-form linear coefficient `B(t)` for `a > 0`. -/
noncomputable def posCaseRiccatiB (a b lam M AT BT T t : ℝ) : ℝ := (b / Real.sqrt (2 * a)) *
    Real.tan (posCaseAngle a AT T t) + ((a * BT - b * AT) / (Real.sqrt (a * (a + 2 * AT ^ 2)) *
    Real.cos (posCaseAngle a AT T t))) - (1 - Real.sqrt a / (Real.sqrt (a + 2 * AT ^ 2) * Real.cos
    (posCaseAngle a AT T t))) * (lam * M)

/-- Explicit defining formula for `posCaseRiccatiB`. -/
theorem posCaseRiccatiB_def (a b lam M AT BT T t : ℝ) : posCaseRiccatiB a b lam M AT BT T t = (b /
    Real.sqrt (2 * a)) * Real.tan (posCaseAngle a AT T t) + ((a * BT - b * AT) / (Real.sqrt (a * (a
    + 2 * AT ^ 2)) * Real.cos (posCaseAngle a AT T t))) - (1 - Real.sqrt a / (Real.sqrt (a + 2 * AT
    ^ 2) * Real.cos (posCaseAngle a AT T t))) * (lam * M) := rfl

/-- Closed-form terminal expectation `E(T)` for `a > 0`. -/
noncomputable def posCaseTerminalExpectation (a b lam M AT BT x₀ T : ℝ) : ℝ := ((b + 2 * a * x₀) /
    (2 * Real.sqrt (a * (a + 2 * AT ^ 2)) * Real.cos (posCaseAngle a AT T 0))) + ((-b * AT + a *
    (BT + lam * M)) / (Real.sqrt (2 * a) * (a + 2 * AT ^ 2))) * Real.tan (posCaseAngle a AT T 0) -
    (b + 2 * AT * (BT + lam * M)) / (2 * (a + 2 * AT ^ 2))

/-- Explicit defining formula for `posCaseTerminalExpectation`. -/
theorem posCaseTerminalExpectation_def (a b lam M AT BT x₀ T : ℝ) : posCaseTerminalExpectation a b
    lam M AT BT x₀ T = ((b + 2 * a * x₀) / (2 * Real.sqrt (a * (a + 2 * AT ^ 2)) * Real.cos
    (posCaseAngle a AT T 0))) + ((-b * AT + a * (BT + lam * M)) / (Real.sqrt (2 * a) * (a + 2 * AT
    ^ 2))) * Real.tan (posCaseAngle a AT T 0) - (b + 2 * AT * (BT + lam * M)) / (2 * (a + 2 * AT ^
    2)) := rfl

/-- Closed-form expectation trajectory `E(t)` for `a > 0`. -/
noncomputable def posCaseExpectation (a b lam M AT BT x₀ T t : ℝ) : ℝ :=
  let ET := posCaseTerminalExpectation a b lam M AT BT x₀ T;
  ET * Real.cos (Real.sqrt (2 * a) * (T - t)) - ((2 * AT * ET + BT + lam * M) / Real.sqrt (2 * a))
      * Real.sin (Real.sqrt (2 * a) * (T - t)) - (b / (2 * a)) * (1 - Real.cos (Real.sqrt (2 * a) *
      (T - t)))

/-- Explicit defining formula for `posCaseExpectation`. -/
theorem posCaseExpectation_def (a b lam M AT BT x₀ T t : ℝ) : posCaseExpectation a b lam M AT BT x₀
    T t = let ET :=
  posCaseTerminalExpectation a b lam M AT BT x₀ T;
  ET * Real.cos (Real.sqrt (2 * a) * (T - t)) - ((2 * AT * ET + BT + lam * M) / Real.sqrt (2 * a))
      * Real.sin (Real.sqrt (2 * a) * (T - t)) - (b / (2 * a)) * (1 - Real.cos (Real.sqrt (2 * a) *
      (T - t))) := rfl

private noncomputable def posCaseExpectationDeriv (a b lam M AT BT x₀ T t : ℝ) : ℝ :=
  let ET := posCaseTerminalExpectation a b lam M AT BT x₀ T;
  ET * Real.sqrt (2 * a) * Real.sin (Real.sqrt (2 * a) * (T - t)) + (2 * AT * ET + BT + lam * M) *
      Real.cos (Real.sqrt (2 * a) * (T - t)) + (b * Real.sqrt (2 * a) / (2 * a)) * Real.sin
      (Real.sqrt (2 * a) * (T - t))

private theorem posCase_trig_alpha {a : ℝ} (ha : 0 < a) (AT : ℝ) :
    let α := Real.arctan (Real.sqrt (2 / a) * AT);
    Real.tan α = Real.sqrt (2 / a) * AT ∧
    Real.cos α = Real.sqrt a / Real.sqrt (a + 2 * AT ^ 2) ∧
    Real.sin α = (Real.sqrt 2 * AT) / Real.sqrt (a + 2 * AT ^ 2) := by
  have hsa := (Real.sqrt_pos.mpr ha).ne'
  have hsd := (Real.sqrt_pos.mpr (by positivity : 0 < a + 2 * AT ^ 2)).ne'
  have hsqrt_1x : Real.sqrt (1 + (Real.sqrt (2 / a) * AT) ^ 2) =
      Real.sqrt (a + 2 * AT ^ 2) / Real.sqrt a := by
    rw [show 1 + (Real.sqrt (2 / a) * AT) ^ 2 = (a + 2 * AT ^ 2) / a by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [ha.ne']]
    exact Real.sqrt_div (by positivity) a
  refine ⟨Real.tan_arctan _, ?_, ?_⟩
  · rw [Real.cos_arctan, hsqrt_1x]; field_simp [hsa, hsd]
  · rw [Real.sin_arctan, hsqrt_1x, Real.sqrt_div zero_le_two]; field_simp [hsa, hsd]

/-- Blowup-free horizon characterization for `a > 0` and `0 ≤ T`. -/
theorem posCase_blowup_horizon_iff {a AT T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) : (∀ t ∈ Set.Icc 0 T,
    posCaseAngle a AT T t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ↔ T < (1 / Real.sqrt (2 * a)) *
    (Real.pi / 2 - Real.arctan (Real.sqrt (2 / a) * AT)) := by
  have hω : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.mpr (by positivity); constructor
  · intro hmem; have h0 := (hmem 0 ⟨le_rfl, hT⟩).2
    rw [posCaseAngle_def, sub_zero] at h0; rw [one_div_mul_eq_div, lt_div_iff₀' hω]; linarith
  · intro hlt t ht; rw [one_div_mul_eq_div, lt_div_iff₀' hω] at hlt
    have h1 : Real.arctan (Real.sqrt (2 / a) * AT) ≤ posCaseAngle a AT T t := by
      rw [posCaseAngle_def]; exact le_add_of_nonneg_right (mul_nonneg hω.le (sub_nonneg.mpr ht.2))
    have h2 : Real.sqrt (2 * a) * (T - t) ≤ Real.sqrt (2 * a) * T :=
      mul_le_mul_of_nonneg_left (sub_le_self T ht.1) hω.le
    exact ⟨lt_of_lt_of_le (Real.neg_pi_div_two_lt_arctan _) h1,
      by rw [posCaseAngle_def]; linarith⟩

/-- Under `0 < a`, `0 ≤ T`, and the blowup-horizon bound, `posCaseRiccatiA` and `posCaseRiccatiB`
solve the coupled Riccati–linear ODEs on `[0, T]` with terminal values `AT` and `BT`. -/
theorem posCase_solves_riccati_and_B {a b lam M AT BT T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) (hhor : T <
    (1 / Real.sqrt (2 * a)) * (Real.pi / 2 - Real.arctan (Real.sqrt (2 / a) * AT))) : (∀ t ∈
    Set.Icc 0 T, HasDerivWithinAt (posCaseRiccatiA a AT T) (-a - 2 * (posCaseRiccatiA a AT T t) ^
    2) (Set.Icc 0 T) t) ∧ (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (posCaseRiccatiB a b lam M AT BT T)
    (-2 * posCaseRiccatiA a AT T t * posCaseRiccatiB a b lam M AT BT T t - 2 * lam * M *
    posCaseRiccatiA a AT T t - b) (Set.Icc 0 T) t) ∧ posCaseRiccatiA a AT T T = AT ∧
    posCaseRiccatiB a b lam M AT BT T T = BT := by
  have hIoo := (posCase_blowup_horizon_iff ha hT).mpr hhor
  have hsa := (Real.sqrt_pos.mpr ha).ne'; have hs2 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsd := (Real.sqrt_pos.mpr (by positivity : 0 < a + 2 * AT ^ 2)).ne'
  have hω_eq := Real.sqrt_mul zero_le_two a; have ha2_eq := Real.sqrt_div ha.le 2
  have hprod_eq := Real.sqrt_mul ha.le (a + 2 * AT ^ 2)
  have hθ_d : ∀ t, HasDerivAt (posCaseAngle a AT T) (-Real.sqrt (2 * a)) t := fun t ↦
    ((hasDerivAt_const t (Real.arctan (Real.sqrt (2 / a) * AT))).add
      (((hasDerivAt_id t).const_sub T).const_mul (Real.sqrt (2 * a)))).congr_deriv (by ring)
  have hA_d : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (posCaseRiccatiA a AT T)
      (-a - 2 * (posCaseRiccatiA a AT T t) ^ 2) (Set.Icc 0 T) t := fun t ht ↦ by
    have hcos := (Real.cos_pos_of_mem_Ioo (hIoo t ht)).ne'
    refine (((Real.hasDerivAt_tan hcos).comp t (hθ_d t)).const_mul
      (Real.sqrt (a / 2))).hasDerivWithinAt.congr_deriv ?_
    rw [posCaseRiccatiA_def, Real.tan_eq_sin_div_cos, hω_eq, ha2_eq]
    have h := quad_alg_riccatiA (σ := 1) (s := Real.sin (posCaseAngle a AT T t))
      (c := Real.cos (posCaseAngle a AT T t)) (sa := Real.sqrt a) hcos hs2 (one_pow 2)
      (by simp) (Real.sq_sqrt zero_le_two)
    simp only [one_mul, Real.sq_sqrt ha.le] at h; convert h using 1
  have hB_d : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (posCaseRiccatiB a b lam M AT BT T)
      (-2 * posCaseRiccatiA a AT T t * posCaseRiccatiB a b lam M AT BT T t -
        2 * lam * M * posCaseRiccatiA a AT T t - b) (Set.Icc 0 T) t := fun t ht ↦ by
    have hcos := (Real.cos_pos_of_mem_Ioo (hIoo t ht)).ne'
    have hd := hasDerivAt_trig_riccatiB (c₁ := b / Real.sqrt (2 * a)) (c₂ := (a * BT - b * AT) /
        Real.sqrt (a * (a + 2 * AT ^ 2)) + lam * M * (Real.sqrt a / Real.sqrt (a + 2 * AT ^ 2)))
        (c₃ := lam * M) (hθ_d t) hcos
    refine (hd.hasDerivWithinAt.congr
      (fun s _ ↦ by rw [posCaseRiccatiB_def]; dsimp only [Function.comp_apply]; ring)
      (by rw [posCaseRiccatiB_def]; dsimp only [Function.comp_apply]; ring)).congr_deriv ?_
    rw [posCaseRiccatiA_def, posCaseRiccatiB_def, Real.tan_eq_sin_div_cos, hω_eq, ha2_eq, hprod_eq]
    have h := quad_alg_riccatiB (σ := 1) (s := Real.sin (posCaseAngle a AT T t))
      (c := Real.cos (posCaseAngle a AT T t)) (b := b) (lam := lam) (M := M) (AT := AT)
      (BT := BT) (sa := Real.sqrt a) hcos hsa hs2 hsd (one_pow 2)
      (by simp) (Real.sq_sqrt zero_le_two)
    simp only [one_mul, Real.sq_sqrt ha.le] at h; convert h using 2; ring
  obtain ⟨htanα, hcosα, _⟩ := posCase_trig_alpha ha AT; refine ⟨hA_d, hB_d, ?_, ?_⟩
  · rw [posCaseRiccatiA_def, posCaseAngle_self, htanα, ha2_eq, Real.sqrt_div zero_le_two]
    field_simp [hsa, hs2]
  · rw [posCaseRiccatiB_def, posCaseAngle_self, htanα, hcosα, hω_eq,
      Real.sqrt_div zero_le_two, hprod_eq]
    have h := quad_alg_B_terminal (σ := 1) (b := b) (lam := lam) (M := M) (AT := AT) (BT := BT)
      (sa := Real.sqrt a) hsa hs2 hsd
    simpa [Real.sq_sqrt ha.le] using h

private theorem posCaseExpectation_ode_and_zero {a b lam M AT BT x₀ T : ℝ} (ha : 0 < a) (hcos0 :
    Real.cos (posCaseAngle a AT T 0) ≠ 0) : posCaseExpectation a b lam M AT BT x₀ T 0 = x₀ ∧
    posCaseExpectation a b lam M AT BT x₀ T T = posCaseTerminalExpectation a b lam M AT BT x₀ T ∧
    posCaseExpectationDeriv a b lam M AT BT x₀ T T = 2 * AT * posCaseExpectation a b lam M AT BT x₀
    T T + BT + lam * M ∧ (∀ t : ℝ, HasDerivAt (posCaseExpectation a b lam M AT BT x₀ T)
    (posCaseExpectationDeriv a b lam M AT BT x₀ T t) t) ∧ (∀ t : ℝ, HasDerivAt
    (posCaseExpectationDeriv a b lam M AT BT x₀ T) (-2 * a * posCaseExpectation a b lam M AT BT x₀
    T t - b) t) := by
  set ET := posCaseTerminalExpectation a b lam M AT BT x₀ T
  set ω := Real.sqrt (2 * a); have hω : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hω_sq : ω ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hω_cu : ω ^ 3 = 2 * a * ω := (by linear_combination ω * hω_sq)
  have hET_val : posCaseExpectation a b lam M AT BT x₀ T T = ET :=
    (by simp [posCaseExpectation_def, ET, sub_self])
  have hE'T_val : posCaseExpectationDeriv a b lam M AT BT x₀ T T =
      2 * AT * posCaseExpectation a b lam M AT BT x₀ T T + BT + lam * M := by
    dsimp only [posCaseExpectationDeriv]; rw [hET_val]
    simp only [sub_self, mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add, add_zero]; rfl
  have hE_d : ∀ t, HasDerivAt (posCaseExpectation a b lam M AT BT x₀ T)
      (posCaseExpectationDeriv a b lam M AT BT x₀ T t) t := fun t ↦ by
    have hsub := ((hasDerivAt_id t).const_sub T).const_mul ω
    refine (((hasDerivAt_const t ET).mul hsub.cos).sub
      (hsub.sin.const_mul ((2 * AT * ET + BT + lam * M) / ω))).sub
      (((hasDerivAt_const t (1 : ℝ)).sub hsub.cos).const_mul (b / (2 * a))) |>.congr_deriv ?_
    dsimp only [posCaseExpectationDeriv, ET, ω]; simp only [id_eq, zero_mul, zero_add]
    field_simp [hω.ne']; ring
  have hE'_d : ∀ t, HasDerivAt (posCaseExpectationDeriv a b lam M AT BT x₀ T)
      (-2 * a * posCaseExpectation a b lam M AT BT x₀ T t - b) t := fun t ↦ by
    have hsub := ((hasDerivAt_id t).const_sub T).const_mul ω
    refine ((hsub.sin.const_mul (ET * ω)).add (hsub.cos.const_mul (2 * AT * ET + BT + lam *
        M))).add (hsub.sin.const_mul (b * ω / (2 * a))) |>.congr_deriv ?_
    dsimp only [posCaseExpectation, ET]; simp only [id_eq]; change _ = -2 * a *
      (ET * Real.cos (ω * (T - t)) - ((2 * AT * ET + BT + lam * M) / ω) * Real.sin (ω * (T - t)) -
        (b / (2 * a)) * (1 - Real.cos (ω * (T - t)))) - b
    field_simp [ha.ne', hω.ne']; ring_nf; rw [hω_sq, hω_cu]; ring
  have hE0 : posCaseExpectation a b lam M AT BT x₀ T 0 = x₀ := by
    obtain ⟨_, hcosα, hsinα⟩ := posCase_trig_alpha ha AT
    have hsa := (Real.sqrt_pos.mpr ha).ne'; have hs2 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsd := (Real.sqrt_pos.mpr (by positivity : 0 < a + 2 * AT ^ 2)).ne'
    rw [posCaseExpectation_def, show Real.sqrt (2 * a) * (T - 0) =
        posCaseAngle a AT T 0 - Real.arctan (Real.sqrt (2 / a) * AT) from
        by rw [posCaseAngle_def]; ring,
      Real.cos_sub, Real.sin_sub, posCaseTerminalExpectation_def, Real.tan_eq_sin_div_cos,
      hcosα, hsinα, Real.sqrt_mul zero_le_two a, Real.sqrt_mul ha.le _]
    have h := quad_alg_expectation0 (σ := 1) (b := b) (lam := lam) (M := M) (AT := AT) (BT := BT)
      (x₀ := x₀) (s₀ := Real.sin (posCaseAngle a AT T 0)) (sa := Real.sqrt a)
      hcos0 hsa hs2 hsd (one_pow 2) (Real.sq_sqrt zero_le_two)
      (by rw [Real.sq_sqrt ha.le, Real.sq_sqrt (by positivity)]; ring)
    simp only [one_mul, Real.sq_sqrt ha.le] at h; convert h using 1; ring
  exact ⟨hE0, hET_val, hE'T_val, hE_d, hE'_d⟩

/-- Closed-form terminal expectation and trajectory characterization for `a > 0`. -/
theorem posCase_terminalExpectation_eq {a b lam M AT BT x₀ T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) (hcos0
    : Real.cos (posCaseAngle a AT T 0) ≠ 0) {E E' : ℝ → ℝ} (hE : ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt E (E' t) (Set.Icc 0 T) t) (hE' : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt E' (-2 *
    a * E t - b) (Set.Icc 0 T) t) (hE0 : E 0 = x₀) (hET : E' T = 2 * AT * E T + BT + lam * M) : (∀
    t ∈ Set.Icc 0 T, E t = posCaseExpectation a b lam M AT BT x₀ T t) ∧ E T =
    posCaseTerminalExpectation a b lam M AT BT x₀ T ∧ (T < (1 / Real.sqrt (2 * a)) * (Real.pi / 2 -
    Real.arctan (Real.sqrt (2 / a) * AT)) → ∀ t ∈ Set.Icc 0 T, E t = expectationTrajectory
    (posCaseRiccatiA a AT T) (posCaseRiccatiB a b lam M AT BT T) lam M x₀ t) := by
  have hnonres : (0 < a → Real.cos (Real.sqrt (2 * a) * T) -
        (2 * AT / Real.sqrt (2 * a)) * Real.sin (Real.sqrt (2 * a) * T) ≠ 0) ∧
      (a < 0 → AT ≤ Real.sqrt (-a / 2)) ∧ (a = 0 → 2 * AT * T ≠ 1) := by
    refine ⟨fun _ hzero ↦ hcos0 ?_, fun hlt ↦ absurd ha hlt.asymm, fun heq ↦ absurd heq ha.ne'⟩
    obtain ⟨_, hcosα, hsinα⟩ := posCase_trig_alpha ha AT
    rw [show posCaseAngle a AT T 0 =
        Real.arctan (Real.sqrt (2 / a) * AT) + Real.sqrt (2 * a) * T by simp [posCaseAngle_def],
      Real.cos_add, hcosα, hsinα, Real.sqrt_mul zero_le_two a]
    have hsa := (Real.sqrt_pos.mpr ha).ne'; have hs2 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsd := (Real.sqrt_pos.mpr (by positivity : 0 < a + 2 * AT ^ 2)).ne'
    have hrew : Real.sqrt a / Real.sqrt (a + 2 * AT ^ 2) * Real.cos (Real.sqrt (2 * a) * T) -
        Real.sqrt 2 * AT / Real.sqrt (a + 2 * AT ^ 2) * Real.sin (Real.sqrt (2 * a) * T) =
        (Real.sqrt a / Real.sqrt (a + 2 * AT ^ 2)) * (Real.cos (Real.sqrt (2 * a) * T) -
          (2 * AT / (Real.sqrt 2 * Real.sqrt a)) * Real.sin (Real.sqrt (2 * a) * T)) := by
      field_simp [hsa, hs2, hsd]; rw [mul_sub]
      linear_combination -AT * Real.sin (Real.sqrt (a * 2) * T) * Real.sq_sqrt zero_le_two
    rw [← Real.sqrt_mul zero_le_two a, hrew, ← Real.sqrt_mul zero_le_two a, hzero, mul_zero]
  obtain ⟨G, _, _, _, _, hG0, _, huniq, hmatch⟩ :=
    expectation_robin_bvp_global_and_match (a := a) (lam := lam) (M := M) (AT := AT) (BT := BT)
      (x₀ := x₀) hT (b := fun _ ↦ b) continuousOn_const hnonres
  obtain ⟨hP0, hPT, hP'T, hPd, hP'd⟩ := posCaseExpectation_ode_and_zero (b := b) (lam := lam)
    (M := M) (x₀ := x₀) ha hcos0
  have hEP := (huniq (posCaseExpectation a b lam M AT BT x₀ T)
    (posCaseExpectationDeriv a b lam M AT BT x₀ T) (fun t _ ↦ (hPd t).hasDerivWithinAt)
    (fun t _ ↦ (hP'd t).hasDerivWithinAt) hP0 hP'T).1
  have hEG := (huniq E E' hE hE' hE0 hET).1
  refine ⟨fun t ht ↦ (hEG ht).trans (hEP ht).symm,
    (hEG ⟨hT, le_rfl⟩).trans ((hEP ⟨hT, le_rfl⟩).symm.trans hPT), fun hhor t ht ↦ ?_⟩
  obtain ⟨hA, hB, hAT, hBT⟩ := posCase_solves_riccati_and_B (b := b) (lam := lam) (M := M)
    (BT := BT) ha hT hhor
  have hm := hmatch 0 ⟨le_rfl, hT⟩ (posCaseRiccatiA a AT T) (posCaseRiccatiB a b lam M AT BT T)
    hA hB hAT hBT t ht
  rw [hG0] at hm; exact (hEG ht).trans hm

/-- Zero-horizon evaluation for `a > 0`: `posCaseTerminalExpectation a b lam M AT BT x₀ 0 = x₀`. -/
theorem posCaseTerminalExpectation_zero_time {a b lam M AT BT x₀ : ℝ} (ha : 0 < a) :
    posCaseTerminalExpectation a b lam M AT BT x₀ 0 = x₀ := by
  have hcos : Real.cos (posCaseAngle a AT 0 0) ≠ 0 :=
    (by rw [posCaseAngle_self]; exact (Real.cos_arctan_pos _).ne')
  obtain ⟨h0, hT, _⟩ := posCaseExpectation_ode_and_zero (b := b) (lam := lam) (M := M)
    (x₀ := x₀) ha hcos
  exact hT.symm.trans h0

/-- Symmetric-jump invariance for `a > 0`: when `M = 0`, `posCaseTerminalExpectation` is
independent of `lam`. -/
theorem posCaseTerminalExpectation_symm_jumps {a b lam₁ lam₂ M AT BT x₀ T : ℝ} (hM : M = 0) :
    posCaseTerminalExpectation a b lam₁ M AT BT x₀ T = posCaseTerminalExpectation a b lam₂ M AT BT
    x₀ T := by
  simp [posCaseTerminalExpectation_def, hM]

/-- Wiener-noise invariance and asymmetric jump-amplitude dependence for `a > 0`:
1. `posCaseExpectation` and `expectationTrajectory` depend only on `(a, b, lam, M, AT, BT, x₀, T)`
   and have zero dependence on the Brownian diffusion coefficient `δ` (since the `(A, B)` equations
   in `SatisfiesRiccatiSystem` do not involve `δ`).
2. `posCaseExpectation` decomposes as the equilibrium `-b / (2 * a)` plus an oscillatory term whose
   squared amplitude relative to `-b / (2 * a)` at `AT = 0, BT = 0, x₀ = -b / (2 * a)` equals
   `((lam * M) ^ 2 / (2 * a)) * (tan (posCaseAngle a 0 T 0) ^ 2 + 1)`, strictly increasing in
   `|lam * M|`. -/
theorem posCaseExpectation_wiener_and_jump_amplitude {a b lam M AT BT x₀ T : ℝ} (ha : 0 < a) :
    (∀ t : ℝ, posCaseExpectation a b lam M AT BT x₀ T t = -(b / (2 * a)) +
      (posCaseTerminalExpectation a b lam M AT BT x₀ T + b / (2 * a)) *
        Real.cos (Real.sqrt (2 * a) * (T - t)) -
      ((2 * AT * posCaseTerminalExpectation a b lam M AT BT x₀ T + BT + lam * M) /
        Real.sqrt (2 * a)) * Real.sin (Real.sqrt (2 * a) * (T - t))) ∧
    (∀ M₁ lam₁ lam₂ : ℝ, M₁ = 0 →
      posCaseExpectation a b lam₁ M₁ AT BT x₀ T = posCaseExpectation a b lam₂ M₁ AT BT x₀ T) ∧
    (∀ l₁ l₂ M₁ M₂ : ℝ, |l₁ * M₁| < |l₂ * M₂| →
      let ampSq := fun l m : ℝ ↦
        (posCaseTerminalExpectation a b l m 0 0 (-b / (2 * a)) T + b / (2 * a)) ^ 2 +
        ((2 * 0 * posCaseTerminalExpectation a b l m 0 0 (-b / (2 * a)) T + 0 + l * m) /
          Real.sqrt (2 * a)) ^ 2
      ampSq l₁ M₁ < ampSq l₂ M₂) := by
  refine ⟨fun t ↦ ?_, fun M₁ lam₁ lam₂ hM ↦ ?_, fun l₁ l₂ M₁ M₂ hlt ↦ ?_⟩
  · rw [posCaseExpectation_def]; ring
  · ext t; simp [posCaseExpectation_def, posCaseTerminalExpectation_def, hM]
  · intro ampSq
    have ha_ne : a ≠ 0 := ha.ne'
    have hs2a : Real.sqrt (2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
    have htrig : ∀ (l m : ℝ),
        posCaseTerminalExpectation a b l m 0 0 (-b / (2 * a)) T + b / (2 * a) =
          (l * m / Real.sqrt (2 * a)) * Real.tan (posCaseAngle a 0 T 0) := fun l m ↦ by
      rw [posCaseTerminalExpectation_def]
      field_simp [ha_ne]
      ring
    have hamp_eq : ∀ l m : ℝ,
        ampSq l m = ((l * m) ^ 2 / (2 * a)) * (Real.tan (posCaseAngle a 0 T 0) ^ 2 + 1) := by
      intro l m
      dsimp only [ampSq]
      rw [htrig l m]
      simp only [mul_zero, zero_mul, zero_add]
      rw [mul_pow, div_pow, hs2a]
      ring
    have hfac_pos : 0 < (Real.tan (posCaseAngle a 0 T 0) ^ 2 + 1) / (2 * a) := by positivity
    rw [hamp_eq l₁ M₁, hamp_eq l₂ M₂]
    have hsq : (l₁ * M₁) ^ 2 < (l₂ * M₂) ^ 2 := sq_lt_sq.mpr hlt
    have h1 : ((l₁ * M₁) ^ 2 / (2 * a)) * (Real.tan (posCaseAngle a 0 T 0) ^ 2 + 1) =
        (l₁ * M₁) ^ 2 * ((Real.tan (posCaseAngle a 0 T 0) ^ 2 + 1) / (2 * a)) := by ring
    have h2 : ((l₂ * M₂) ^ 2 / (2 * a)) * (Real.tan (posCaseAngle a 0 T 0) ^ 2 + 1) =
        (l₂ * M₂) ^ 2 * ((Real.tan (posCaseAngle a 0 T 0) ^ 2 + 1) / (2 * a)) := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_right hsq hfac_pos

/-! ### 6. Closed-Form Solutions and Asymptotics for `a < 0` -/

/-- Hyperbolic phase `artanh (√(2 / (-a)) * AT) - √(-2 * a) * (T - t)` for `a < 0`. -/
noncomputable def negCaseAngle (a AT T t : ℝ) : ℝ := Real.artanh (Real.sqrt (2 / (-a)) * AT) -
    Real.sqrt (-2 * a) * (T - t)

/-- Explicit defining formula for `negCaseAngle`. -/
theorem negCaseAngle_def (a AT T t : ℝ) : negCaseAngle a AT T t = Real.artanh (Real.sqrt (2 / (-a))
    * AT) - Real.sqrt (-2 * a) * (T - t) := rfl

/-- At `t = T`, `negCaseAngle a AT T T` reduces to `artanh (√(2 / (-a)) * AT)`. -/
@[simp, grind =] theorem negCaseAngle_self (a AT T : ℝ) :
    negCaseAngle a AT T T = Real.artanh (Real.sqrt (2 / (-a)) * AT) := by simp [negCaseAngle_def]

/-- Closed-form Riccati coefficient `A(t)` for `a < 0`. -/
noncomputable def negCaseRiccatiA (a AT T t : ℝ) : ℝ := Real.sqrt (-a / 2) * Real.tanh
    (negCaseAngle a AT T t)

/-- Explicit defining formula for `negCaseRiccatiA`. -/
theorem negCaseRiccatiA_def (a AT T t : ℝ) : negCaseRiccatiA a AT T t = Real.sqrt (-a / 2) *
    Real.tanh (negCaseAngle a AT T t) := rfl

/-- Closed-form linear coefficient `B(t)` for `a < 0`. -/
noncomputable def negCaseRiccatiB (a b lam M AT BT T t : ℝ) : ℝ := -(b / Real.sqrt (-2 * a)) *
    Real.tanh (negCaseAngle a AT T t) + ((b * AT - a * BT) / (Real.sqrt (-a * (-a - 2 * AT ^ 2)) *
    Real.cosh (negCaseAngle a AT T t))) - (1 - Real.sqrt (-a) / (Real.sqrt (-a - 2 * AT ^ 2) *
    Real.cosh (negCaseAngle a AT T t))) * (lam * M)

/-- Explicit defining formula for `negCaseRiccatiB`. -/
theorem negCaseRiccatiB_def (a b lam M AT BT T t : ℝ) : negCaseRiccatiB a b lam M AT BT T t = -(b /
    Real.sqrt (-2 * a)) * Real.tanh (negCaseAngle a AT T t) + ((b * AT - a * BT) / (Real.sqrt (-a *
    (-a - 2 * AT ^ 2)) * Real.cosh (negCaseAngle a AT T t))) - (1 - Real.sqrt (-a) / (Real.sqrt (-a
    - 2 * AT ^ 2) * Real.cosh (negCaseAngle a AT T t))) * (lam * M) := rfl

/-- Closed-form terminal expectation `E(T)` for `a < 0`. -/
noncomputable def negCaseTerminalExpectation (a b lam M AT BT x₀ T : ℝ) : ℝ := ((-b - 2 * a * x₀) /
    (2 * Real.sqrt (-a * (-a - 2 * AT ^ 2)) * Real.cosh (negCaseAngle a AT T 0))) - ((b * AT - a *
    (BT + lam * M)) / (Real.sqrt (-2 * a) * (-a - 2 * AT ^ 2))) * Real.tanh (negCaseAngle a AT T 0)
    + (b + 2 * AT * (BT + lam * M)) / (2 * (-a - 2 * AT ^ 2))

/-- Explicit defining formula for `negCaseTerminalExpectation`. -/
theorem negCaseTerminalExpectation_def (a b lam M AT BT x₀ T : ℝ) : negCaseTerminalExpectation a b
    lam M AT BT x₀ T = ((-b - 2 * a * x₀) / (2 * Real.sqrt (-a * (-a - 2 * AT ^ 2)) * Real.cosh
    (negCaseAngle a AT T 0))) - ((b * AT - a * (BT + lam * M)) / (Real.sqrt (-2 * a) * (-a - 2 * AT
    ^ 2))) * Real.tanh (negCaseAngle a AT T 0) + (b + 2 * AT * (BT + lam * M)) / (2 * (-a - 2 * AT
    ^ 2)) := rfl

/-- Closed-form expectation trajectory `E(t)` for `a < 0`. -/
noncomputable def negCaseExpectation (a b lam M AT BT x₀ T t : ℝ) : ℝ :=
  let ET := negCaseTerminalExpectation a b lam M AT BT x₀ T;
  ET * Real.cosh (Real.sqrt (-2 * a) * (T - t)) - ((2 * AT * ET + BT + lam * M) / Real.sqrt (-2 *
      a)) * Real.sinh (Real.sqrt (-2 * a) * (T - t)) - (b / (2 * a)) * (1 - Real.cosh (Real.sqrt
      (-2 * a) * (T - t)))

/-- Explicit defining formula for `negCaseExpectation`. -/
theorem negCaseExpectation_def (a b lam M AT BT x₀ T t : ℝ) : negCaseExpectation a b lam M AT BT x₀
    T t = let ET :=
  negCaseTerminalExpectation a b lam M AT BT x₀ T;
  ET * Real.cosh (Real.sqrt (-2 * a) * (T - t)) - ((2 * AT * ET + BT + lam * M) / Real.sqrt (-2 *
      a)) * Real.sinh (Real.sqrt (-2 * a) * (T - t)) - (b / (2 * a)) * (1 - Real.cosh (Real.sqrt
      (-2 * a) * (T - t))) := rfl

private noncomputable def negCaseExpectationDeriv (a b lam M AT BT x₀ T t : ℝ) : ℝ :=
  let ET := negCaseTerminalExpectation a b lam M AT BT x₀ T;
  -ET * Real.sqrt (-2 * a) * Real.sinh (Real.sqrt (-2 * a) * (T - t)) + (2 * AT * ET + BT + lam *
      M) * Real.cosh (Real.sqrt (-2 * a) * (T - t)) - (b * Real.sqrt (-2 * a) / (2 * a)) *
      Real.sinh (Real.sqrt (-2 * a) * (T - t))

private theorem negCase_hyp_alpha {a : ℝ} (ha : a < 0) (AT : ℝ) (hAT : |AT| < Real.sqrt (-a / 2)) :
    let u := Real.sqrt (2 / (-a)) * AT; let α := Real.artanh u;
    u ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < -a - 2 * AT ^ 2 ∧ Real.tanh α = u ∧
    Real.cosh α = Real.sqrt (-a) / Real.sqrt (-a - 2 * AT ^ 2) ∧
    Real.sinh α = (Real.sqrt 2 * AT) / Real.sqrt (-a - 2 * AT ^ 2) := by
  intro u α; have hma : 0 < -a := neg_pos.mpr ha; have hu_abs : |u| < 1 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmul : Real.sqrt (2 / (-a)) * Real.sqrt (-a / 2) = 1 :=
      (by rw [← Real.sqrt_mul (by positivity), show (2 / (-a)) * (-a / 2) = 1 from
        by field_simp [ha.ne], Real.sqrt_one])
    calc Real.sqrt (2 / (-a)) * |AT| < Real.sqrt (2 / (-a)) * Real.sqrt (-a / 2) :=
          mul_lt_mul_of_pos_left hAT (Real.sqrt_pos.mpr (by positivity))
      _ = 1 := hmul
  have hu_mem : u ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hu_abs
  have hden_pos : 0 < -a - 2 * AT ^ 2 := by
    have h1 := sq_lt_sq' (by linarith [abs_nonneg AT]) hAT
    rw [sq_abs, Real.sq_sqrt (by positivity)] at h1; linarith
  have hsm := (Real.sqrt_pos.mpr hma).ne'; have hsd := (Real.sqrt_pos.mpr hden_pos).ne'
  have hsqrt_1u : Real.sqrt (1 - u ^ 2) = Real.sqrt (-a - 2 * AT ^ 2) / Real.sqrt (-a) := (by
    rw [show 1 - u ^ 2 = (-a - 2 * AT ^ 2) / (-a) from by
      dsimp only [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [ha.ne]; ring,
      Real.sqrt_div hden_pos.le])
  refine ⟨hu_mem, hden_pos, Real.tanh_artanh hu_mem, ?_, ?_⟩
  · rw [Real.cosh_artanh hu_mem, hsqrt_1u]; field_simp [hsm, hsd]
  · rw [Real.sinh_artanh hu_mem, hsqrt_1u]; dsimp only [u]; rw [Real.sqrt_div zero_le_two]
    field_simp [hsm, hsd]

/-- Under `a < 0` and `|AT| < √(-a / 2)`, `negCaseRiccatiA` and `negCaseRiccatiB` solve the coupled
Riccati–linear ODEs on `[0, T]` with terminal values `AT` and `BT`. -/
theorem negCase_solves_riccati_and_B {a b lam M AT BT T : ℝ} (ha : a < 0) (hAT : |AT| < Real.sqrt
    (-a / 2)) : (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (negCaseRiccatiA a AT T) (-a - 2 *
    (negCaseRiccatiA a AT T t) ^ 2) (Set.Icc 0 T) t) ∧ (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt
    (negCaseRiccatiB a b lam M AT BT T) (-2 * negCaseRiccatiA a AT T t * negCaseRiccatiB a b lam M
    AT BT T t - 2 * lam * M * negCaseRiccatiA a AT T t - b) (Set.Icc 0 T) t) ∧ negCaseRiccatiA a AT
    T T = AT ∧ negCaseRiccatiB a b lam M AT BT T T = BT := by
  have hma : 0 < -a := neg_pos.mpr ha
  obtain ⟨_, hden_pos, htanhα, hcoshα, _⟩ := negCase_hyp_alpha ha AT hAT
  have hsm := (Real.sqrt_pos.mpr hma).ne'; have hs2 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsd := (Real.sqrt_pos.mpr hden_pos).ne'
  have hκ_eq : Real.sqrt (-2 * a) = Real.sqrt 2 * Real.sqrt (-a) :=
    (by rw [show -2 * a = 2 * (-a) by ring, Real.sqrt_mul zero_le_two (-a)])
  have ha2_eq := Real.sqrt_div hma.le 2; have hprod_eq := Real.sqrt_mul hma.le (-a - 2 * AT ^ 2)
  have hθ_d : ∀ t, HasDerivAt (negCaseAngle a AT T) (Real.sqrt (-2 * a)) t := fun t ↦
    ((hasDerivAt_const t (Real.artanh (Real.sqrt (2 / (-a)) * AT))).sub
      (((hasDerivAt_id t).const_sub T).const_mul (Real.sqrt (-2 * a)))).congr_deriv (by ring)
  have hA_d : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (negCaseRiccatiA a AT T)
      (-a - 2 * (negCaseRiccatiA a AT T t) ^ 2) (Set.Icc 0 T) t := fun t _ ↦ by
    refine (((Real.hasDerivAt_tanh _).comp t (hθ_d t)).const_mul
      (Real.sqrt (-a / 2))).hasDerivWithinAt.congr_deriv ?_
    rw [negCaseRiccatiA_def, Real.tanh_eq_sinh_div_cosh, hκ_eq, ha2_eq]
    have h := quad_alg_riccatiA (σ := -1) (s := Real.sinh (negCaseAngle a AT T t))
      (c := Real.cosh (negCaseAngle a AT T t)) (sa := Real.sqrt (-a))
      (Real.cosh_pos _).ne' hs2 (by norm_num)
      (by simpa [sub_eq_add_neg] using Real.cosh_sq_sub_sinh_sq _) (Real.sq_sqrt zero_le_two)
    simpa [Real.sq_sqrt hma.le] using h
  have hB_d : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (negCaseRiccatiB a b lam M AT BT T)
      (-2 * negCaseRiccatiA a AT T t * negCaseRiccatiB a b lam M AT BT T t -
        2 * lam * M * negCaseRiccatiA a AT T t - b) (Set.Icc 0 T) t := fun t _ ↦ by
    have hd := hasDerivAt_hyp_riccatiB (c₁ := -(b / Real.sqrt (-2 * a))) (c₂ := (b * AT - a * BT) /
        Real.sqrt (-a * (-a - 2 * AT ^ 2)) + lam * M * (Real.sqrt (-a) / Real.sqrt (-a - 2 * AT ^
        2))) (c₃ := lam * M) (hθ_d t)
    refine (hd.hasDerivWithinAt.congr
      (fun s _ ↦ by rw [negCaseRiccatiB_def]; dsimp only [Function.comp_apply]; ring)
      (by rw [negCaseRiccatiB_def]; dsimp only [Function.comp_apply]; ring)).congr_deriv ?_
    rw [negCaseRiccatiA_def, negCaseRiccatiB_def, hκ_eq, ha2_eq, hprod_eq]
    have h := quad_alg_riccatiB (σ := -1) (s := Real.sinh (negCaseAngle a AT T t))
      (c := Real.cosh (negCaseAngle a AT T t)) (b := b) (lam := lam) (M := M) (AT := AT)
      (BT := BT) (sa := Real.sqrt (-a)) (Real.cosh_pos _).ne' hsm hs2 hsd (by norm_num)
      (by simpa [sub_eq_add_neg] using Real.cosh_sq_sub_sinh_sq _) (Real.sq_sqrt zero_le_two)
    rw [Real.tanh_eq_sinh_div_cosh]; rw [Real.sq_sqrt hma.le] at h; convert h using 2 <;> ring
  refine ⟨hA_d, hB_d, ?_, ?_⟩
  · rw [negCaseRiccatiA_def, negCaseAngle_self, htanhα, ha2_eq, Real.sqrt_div zero_le_two]
    field_simp [hsm, hs2]
  · rw [negCaseRiccatiB_def, negCaseAngle_self, htanhα, hcoshα, hκ_eq,
      Real.sqrt_div zero_le_two, hprod_eq]
    have h := quad_alg_B_terminal (σ := -1) (b := b) (lam := lam) (M := M) (AT := AT) (BT := BT)
      (sa := Real.sqrt (-a)) hsm hs2 hsd
    rw [Real.sq_sqrt hma.le] at h; convert h using 1; ring

private theorem negCaseExpectation_ode_and_zero {a b lam M AT BT x₀ T : ℝ} (ha : a < 0) (hAT : |AT|
    < Real.sqrt (-a / 2)) : negCaseExpectation a b lam M AT BT x₀ T 0 = x₀ ∧ negCaseExpectation a b
    lam M AT BT x₀ T T = negCaseTerminalExpectation a b lam M AT BT x₀ T ∧ negCaseExpectationDeriv
    a b lam M AT BT x₀ T T = 2 * AT * negCaseExpectation a b lam M AT BT x₀ T T + BT + lam * M ∧ (∀
    t : ℝ, HasDerivAt (negCaseExpectation a b lam M AT BT x₀ T) (negCaseExpectationDeriv a b lam M
    AT BT x₀ T t) t) ∧ (∀ t : ℝ, HasDerivAt (negCaseExpectationDeriv a b lam M AT BT x₀ T) (-2 * a
    * negCaseExpectation a b lam M AT BT x₀ T t - b) t) := by
  have hma : 0 < -a := neg_pos.mpr ha; set ET := negCaseTerminalExpectation a b lam M AT BT x₀ T
  set κ := Real.sqrt (-2 * a); have hκ : 0 < κ := Real.sqrt_pos.mpr (by linarith)
  have hκ_sq : κ ^ 2 = -2 * a := Real.sq_sqrt (by linarith)
  have hET_val : negCaseExpectation a b lam M AT BT x₀ T T = ET :=
    (by simp [negCaseExpectation_def, ET, sub_self])
  have hE'T_val : negCaseExpectationDeriv a b lam M AT BT x₀ T T =
      2 * AT * negCaseExpectation a b lam M AT BT x₀ T T + BT + lam * M := by
    dsimp only [negCaseExpectationDeriv]; rw [hET_val]
    simp only [sub_self, mul_zero, Real.sinh_zero, Real.cosh_zero, mul_one, zero_add, sub_zero]; rfl
  have hE_d : ∀ t, HasDerivAt (negCaseExpectation a b lam M AT BT x₀ T)
      (negCaseExpectationDeriv a b lam M AT BT x₀ T t) t := fun t ↦ by
    have hsub := ((hasDerivAt_id t).const_sub T).const_mul κ
    refine (((hasDerivAt_const t ET).mul hsub.cosh).sub
      (hsub.sinh.const_mul ((2 * AT * ET + BT + lam * M) / κ))).sub
      (((hasDerivAt_const t (1 : ℝ)).sub hsub.cosh).const_mul (b / (2 * a))) |>.congr_deriv ?_
    dsimp only [negCaseExpectationDeriv, ET]; simp only [id_eq, zero_mul, zero_add]
    change _ = -ET * κ * Real.sinh (κ * (T - t)) + (2 * AT * ET + BT + lam * M) * Real.cosh (κ * (T
        - t)) - (b * κ / (2 * a)) * Real.sinh (κ * (T - t))
    field_simp [hκ.ne']; ring
  have hE'_d : ∀ t, HasDerivAt (negCaseExpectationDeriv a b lam M AT BT x₀ T)
      (-2 * a * negCaseExpectation a b lam M AT BT x₀ T t - b) t := fun t ↦ by
    have hsub := ((hasDerivAt_id t).const_sub T).const_mul κ
    refine (((hsub.sinh.const_mul (-ET * κ)).add (hsub.cosh.const_mul (2 * AT * ET + BT + lam *
        M))).sub (hsub.sinh.const_mul (b * κ / (2 * a)))).congr_deriv ?_
    dsimp only [negCaseExpectation, ET]; simp only [id_eq]; change _ = -2 * a *
      (ET * Real.cosh (κ * (T - t)) - ((2 * AT * ET + BT + lam * M) / κ) * Real.sinh (κ * (T - t)) -
        (b / (2 * a)) * (1 - Real.cosh (κ * (T - t)))) - b
    have hκ2 : κ ^ 2 = -2 * a := hκ_sq; have hκ_div : (2 : ℝ) * a / κ = -κ := by
      rw [show (2 : ℝ) * a = -(κ ^ 2) by linarith [hκ2]]; field_simp [hκ.ne']
    have h1 : b * κ / (2 * a) * (Real.cosh (κ * (T - t)) * (κ * -1)) =
        b * Real.cosh (κ * (T - t)) := by
      rw [show b * κ / (2 * a) * (Real.cosh (κ * (T - t)) * (κ * -1)) =
        -(b * Real.cosh (κ * (T - t)) * (κ ^ 2 / (2 * a))) by ring, hκ2]
      field_simp [ha.ne]
    have h2 : -ET * κ * (Real.cosh (κ * (T - t)) * (κ * -1)) + (2 * AT * ET + BT + lam * M) *
        (Real.sinh (κ * (T - t)) * (κ * -1)) = -2 * a * (ET * Real.cosh (κ * (T - t)) - ((2 * AT *
        ET + BT + lam * M) / κ) * Real.sinh (κ * (T - t))) := by
      rw [show -2 * a * (ET * Real.cosh (κ * (T - t)) - ((2 * AT * ET + BT + lam * M) / κ) *
        Real.sinh (κ * (T - t))) = (-2 * a) * (ET * Real.cosh (κ * (T - t))) + (2 * AT * ET + BT +
        lam * M) * ((2 * a / κ) * Real.sinh (κ * (T - t))) by ring, ← hκ2, hκ_div]; ring
    rw [h1, h2, show -2 * a * (ET * Real.cosh (κ * (T - t)) - ((2 * AT * ET + BT + lam * M) / κ) *
      Real.sinh (κ * (T - t)) - b / (2 * a) * (1 - Real.cosh (κ * (T - t)))) - b =
      -2 * a * (ET * Real.cosh (κ * (T - t)) - ((2 * AT * ET + BT + lam * M) / κ) *
        Real.sinh (κ * (T - t))) - b * Real.cosh (κ * (T - t)) +
        (2 * a / (2 * a) - 1) * (b * (1 - Real.cosh (κ * (T - t)))) by ring,
      div_self (mul_ne_zero two_ne_zero ha.ne)]; ring
  have hE0 : negCaseExpectation a b lam M AT BT x₀ T 0 = x₀ := by
    obtain ⟨_, hden_pos, _, hcoshα, hsinhα⟩ := negCase_hyp_alpha ha AT hAT
    have hsm := (Real.sqrt_pos.mpr hma).ne'; have hs2 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsd := (Real.sqrt_pos.mpr hden_pos).ne'
    rw [negCaseExpectation_def, show Real.sqrt (-2 * a) * (T - 0) =
        Real.artanh (Real.sqrt (2 / (-a)) * AT) - negCaseAngle a AT T 0 from
        by rw [negCaseAngle_def]; ring,
      Real.cosh_sub, Real.sinh_sub, negCaseTerminalExpectation_def, Real.tanh_eq_sinh_div_cosh,
      hcoshα, hsinhα, show Real.sqrt (-2 * a) = Real.sqrt 2 * Real.sqrt (-a) from
        by rw [show -2 * a = 2 * (-a) by ring, Real.sqrt_mul zero_le_two (-a)],
      Real.sqrt_mul hma.le _]
    have h := quad_alg_expectation0 (σ := -1) (b := b) (lam := lam) (M := M) (AT := AT) (BT := BT)
      (x₀ := x₀) (s₀ := Real.sinh (negCaseAngle a AT T 0)) (c₀ := Real.cosh (negCaseAngle a AT T 0))
      (sa := Real.sqrt (-a)) (Real.cosh_pos _).ne' hsm hs2 hsd (by norm_num)
      (Real.sq_sqrt zero_le_two) (by rw [Real.sq_sqrt hma.le, Real.sq_sqrt hden_pos.le]; ring)
    have h1 : (-1 : ℝ) * b = -b := by ring
    have h2 : (-1 : ℝ) * (-a) = a := by ring
    have h3 : (2 : ℝ) * -1 * (-a) = 2 * a := by ring
    have h5 : (-1 : ℝ) * 2 = -2 := by ring
    rw [Real.sq_sqrt hma.le, h1, h2, h3, h5] at h; convert h using 1; ring
  exact ⟨hE0, hET_val, hE'T_val, hE_d, hE'_d⟩

/-- Closed-form terminal expectation and trajectory characterization for `a < 0`. -/
theorem negCase_terminalExpectation_eq {a b lam M AT BT x₀ T : ℝ} (ha : a < 0) (hAT : |AT| <
    Real.sqrt (-a / 2)) (hT : 0 ≤ T) {E E' : ℝ → ℝ} (hE : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt E (E'
    t) (Set.Icc 0 T) t) (hE' : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt E' (-2 * a * E t - b) (Set.Icc 0
    T) t) (hE0 : E 0 = x₀) (hET : E' T = 2 * AT * E T + BT + lam * M) : (∀ t ∈ Set.Icc 0 T, E t =
    negCaseExpectation a b lam M AT BT x₀ T t) ∧ (∀ t ∈ Set.Icc 0 T, E t = expectationTrajectory
    (negCaseRiccatiA a AT T) (negCaseRiccatiB a b lam M AT BT T) lam M x₀ t) ∧ E T =
    negCaseTerminalExpectation a b lam M AT BT x₀ T := by
  have hnonres : (0 < a → Real.cos (Real.sqrt (2 * a) * T) - (2 * AT / Real.sqrt (2 * a)) *
      Real.sin (Real.sqrt (2 * a) * T) ≠ 0) ∧ (a < 0 → AT ≤ Real.sqrt (-a / 2)) ∧ (a = 0 → 2 * AT *
      T ≠ 1) := ⟨fun hgt ↦ absurd ha hgt.asymm, fun _ ↦ (le_abs_self AT).trans hAT.le, fun heq ↦
      absurd heq ha.ne⟩
  obtain ⟨G, _, _, _, _, hG0, _, huniq, hmatch⟩ :=
    expectation_robin_bvp_global_and_match (a := a) (lam := lam) (M := M) (AT := AT) (BT := BT)
      (x₀ := x₀) hT (b := fun _ ↦ b) continuousOn_const hnonres
  obtain ⟨hN0, hNT, hN'T, hNd, hN'd⟩ := negCaseExpectation_ode_and_zero (b := b) (lam := lam)
    (M := M) (x₀ := x₀) ha hAT
  have hEN := (huniq (negCaseExpectation a b lam M AT BT x₀ T)
    (negCaseExpectationDeriv a b lam M AT BT x₀ T) (fun t _ ↦ (hNd t).hasDerivWithinAt)
    (fun t _ ↦ (hN'd t).hasDerivWithinAt) hN0 hN'T).1
  have hEG := (huniq E E' hE hE' hE0 hET).1
  obtain ⟨hA, hB, hAT_eq, hBT_eq⟩ := negCase_solves_riccati_and_B (b := b) (lam := lam) (M := M)
    (BT := BT) (T := T) ha hAT
  refine ⟨fun t ht ↦ (hEG ht).trans (hEN ht).symm, fun t ht ↦ ?_,
    (hEG ⟨hT, le_rfl⟩).trans ((hEN ⟨hT, le_rfl⟩).symm.trans hNT)⟩
  have hm := hmatch 0 ⟨le_rfl, hT⟩ (negCaseRiccatiA a AT T) (negCaseRiccatiB a b lam M AT BT T)
    hA hB hAT_eq hBT_eq t ht
  rw [hG0] at hm; exact (hEG ht).trans hm

/-- Zero-horizon evaluation for `a < 0`: `negCaseTerminalExpectation a b lam M AT BT x₀ 0 = x₀`. -/
theorem negCaseTerminalExpectation_zero_time {a b lam M AT BT x₀ : ℝ} (ha : a < 0) (hAT : |AT| <
    Real.sqrt (-a / 2)) : negCaseTerminalExpectation a b lam M AT BT x₀ 0 = x₀ := by
  obtain ⟨h0, hT, _⟩ := negCaseExpectation_ode_and_zero (b := b) (lam := lam) (M := M)
    (x₀ := x₀) ha hAT
  exact hT.symm.trans h0

/-- Large-horizon convergence of the terminal expectation for `a < 0` and `|AT| < √(-a / 2)` as `T
→ ∞`, specializing to `-b / (2 * a)` when `AT = 0` and `BT + lam * M = 0`. -/
theorem negCaseTerminalExpectation_tendsto {a b lam M AT BT x₀ : ℝ}
    (ha : a < 0) (hAT : |AT| < Real.sqrt (-a / 2)) :
    let E_inf := (b + Real.sqrt (-2 * a) * (BT + lam * M)) /
      (2 * Real.sqrt (-a) * (Real.sqrt (-a) - Real.sqrt 2 * AT));
    Filter.Tendsto (fun T : ℝ ↦ negCaseTerminalExpectation a b lam M AT BT x₀ T)
      Filter.atTop (nhds E_inf) ∧
    (AT = 0 → BT + lam * M = 0 → E_inf = -b / (2 * a)) := by
  intro E_inf; have hma : 0 < -a := neg_pos.mpr ha
  obtain ⟨_, hden_pos, _, _, _⟩ := negCase_hyp_alpha ha AT hAT
  have hκ : 0 < Real.sqrt (-2 * a) := Real.sqrt_pos.mpr (by linarith)
  have hθ : Filter.Tendsto (fun T : ℝ ↦ negCaseAngle a AT T 0) Filter.atTop Filter.atBot :=
    (((tendsto_const_nhds (x := Real.artanh (Real.sqrt (2 / (-a)) * AT))).add_atBot
      (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hκ Filter.tendsto_id))).congr
        fun T ↦ by dsimp only [Function.comp_apply, id_eq, negCaseAngle]; ring)
  have hcosh_inv := tendsto_inv_atTop_zero.comp (Real.tendsto_cosh_atBot.comp hθ)
  have htanh := Real.tendsto_tanh_atBot.comp hθ
  set c₁ := (-b - 2 * a * x₀) / (2 * Real.sqrt (-a * (-a - 2 * AT ^ 2)))
  set c₂ := (b * AT - a * (BT + lam * M)) / (Real.sqrt (-2 * a) * (-a - 2 * AT ^ 2))
  set c₃ := (b + 2 * AT * (BT + lam * M)) / (2 * (-a - 2 * AT ^ 2))
  have hlim : Filter.Tendsto (fun T : ℝ ↦ negCaseTerminalExpectation a b lam M AT BT x₀ T)
      Filter.atTop (nhds (c₁ * 0 - c₂ * (-1) + c₃)) := by
    rw [show (fun T : ℝ ↦ negCaseTerminalExpectation a b lam M AT BT x₀ T) =
        fun T ↦ c₁ * (Real.cosh (negCaseAngle a AT T 0))⁻¹ -
          c₂ * Real.tanh (negCaseAngle a AT T 0) + c₃ from
        funext fun T ↦ (by rw [negCaseTerminalExpectation_def]; dsimp only [c₁, c₂, c₃]; ring)]
    exact ((tendsto_const_nhds.mul hcosh_inv).sub
      (tendsto_const_nhds.mul htanh)).add tendsto_const_nhds
  refine ⟨?_, ?_⟩
  · set sm := Real.sqrt (-a); have hsm : 0 < sm := Real.sqrt_pos.mpr hma
    have hsm_sq : sm ^ 2 = -a := Real.sq_sqrt hma.le
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have heq_lim : c₁ * 0 - c₂ * (-1) + c₃ = E_inf := by
      rw [mul_zero]; change 0 - c₂ * (-1) + c₃ = (b + Real.sqrt (-2 * a) * (BT + lam * M)) /
        (2 * sm * (sm - Real.sqrt 2 * AT))
      have hden_poly : -a - 2 * AT ^ 2 = (sm - Real.sqrt 2 * AT) * (sm + Real.sqrt 2 * AT) :=
        (by rw [← hsm_sq, show (2 : ℝ) * AT ^ 2 = Real.sqrt 2 ^ 2 * AT ^ 2 from by rw [hs2_sq]];
            ring)
      have hpos_prod : 0 < (sm - Real.sqrt 2 * AT) * (sm + Real.sqrt 2 * AT) :=
        (by rw [← hden_poly]; exact hden_pos)
      have hsub := left_ne_zero_of_mul hpos_prod.ne'
      have hadd := right_ne_zero_of_mul hpos_prod.ne'; dsimp only [c₂, c₃]
      rw [zero_sub, mul_neg_one, neg_neg, show Real.sqrt (-2 * a) = Real.sqrt 2 * sm from
        by rw [show -2 * a = 2 * (-a) by ring, Real.sqrt_mul zero_le_two (-a)],
        hden_poly, mul_comm (Real.sqrt 2) AT]
      rw [mul_comm (Real.sqrt 2) AT] at hsub hadd
      field_simp [hsm.ne', hsub, hadd]; rw [show a = -sm ^ 2 from by linarith [hsm_sq]]
      have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := (by linear_combination Real.sqrt 2 * hs2_sq)
      ring_nf; rw [hs2_sq, h3]; ring
    rwa [heq_lim] at hlim
  · rintro rfl hB0; dsimp only [E_inf]
    rw [hB0, mul_zero, add_zero, mul_zero, sub_zero, mul_assoc, Real.mul_self_sqrt hma.le]; ring

private theorem negCaseExpectation_two_point {a b lam M AT BT x₀ T t : ℝ}
    (ha : a < 0) (hAT : |AT| < Real.sqrt (-a / 2)) (hT : 0 < T) :
    let κ := Real.sqrt (-2 * a);
    let ET := negCaseTerminalExpectation a b lam M AT BT x₀ T;
    negCaseExpectation a b lam M AT BT x₀ T t =
      -(b / (2 * a)) + (x₀ + b / (2 * a)) * (Real.sinh (κ * (T - t)) / Real.sinh (κ * T)) +
        (ET + b / (2 * a)) * (Real.sinh (κ * t) / Real.sinh (κ * T)) := by
  intro κ ET; have hκ : 0 < κ := Real.sqrt_pos.mpr (by linarith)
  have hsinhT : Real.sinh (κ * T) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hκ hT)).ne'
  obtain ⟨hE0, _⟩ := negCaseExpectation_ode_and_zero (b := b) (lam := lam) (M := M)
    (AT := AT) (BT := BT) (x₀ := x₀) (T := T) ha hAT
  have h0_eq : (ET + b / (2 * a)) * Real.cosh (κ * T) -
      ((2 * AT * ET + BT + lam * M) / κ) * Real.sinh (κ * T) = x₀ + b / (2 * a) := by
    have h := hE0; rw [negCaseExpectation_def, sub_zero] at h; dsimp only [ET, κ] at h ⊢; linarith
  have hvel : (2 * AT * ET + BT + lam * M) / κ =
      ((ET + b / (2 * a)) * Real.cosh (κ * T) - (x₀ + b / (2 * a))) / Real.sinh (κ * T) :=
    eq_div_of_mul_eq hsinhT (by linarith)
  rw [negCaseExpectation_def]; dsimp only [ET] at hvel ⊢
  change ET * Real.cosh (κ * (T - t)) - ((2 * AT * ET + BT + lam * M) / κ) * Real.sinh (κ * (T -
      t)) - (b / (2 * a)) * (1 - Real.cosh (κ * (T - t))) = _
  rw [hvel, show κ * (T - t) = κ * T - κ * t from by ring, Real.cosh_sub, Real.sinh_sub]
  field_simp [hsinhT]; ring_nf
  have hpyth : Real.cosh (κ * T) ^ 2 = 1 + Real.sinh (κ * T) ^ 2 :=
    (by linarith [Real.cosh_sq_sub_sinh_sq (κ * T)])
  rw [hpyth]; ring

private theorem tendsto_sinh_sub_div_sinh_of_exp {κ L : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ} (hu_top :
    Filter.Tendsto (fun T ↦ T - u T) Filter.atTop Filter.atTop) (hu_exp : Filter.Tendsto (fun T ↦
    Real.exp (-κ * u T)) Filter.atTop (nhds L)) : Filter.Tendsto (fun T ↦ Real.sinh (κ * (T - u T))
    / Real.sinh (κ * T)) Filter.atTop (nhds L) := by
  have he_sub := tendsto_exp_neg_mul hκ hu_top
  have he_T : Filter.Tendsto (fun T ↦ Real.exp (-κ * T)) Filter.atTop (nhds 0) :=
    (tendsto_exp_neg_mul hκ Filter.tendsto_id).congr fun T ↦ rfl
  have he_2T : Filter.Tendsto (fun T ↦ Real.exp (-2 * κ * T)) Filter.atTop (nhds 0) :=
    (tendsto_exp_neg_mul (by linarith : 0 < 2 * κ) Filter.tendsto_id).congr
      fun T ↦ (by dsimp only [id_eq]; congr 1; ring)
  have hlim : Filter.Tendsto
      (fun T ↦ (Real.exp (-κ * u T) - Real.exp (-κ * T) * Real.exp (-κ * (T - u T))) /
        (1 - Real.exp (-2 * κ * T))) Filter.atTop (nhds L) := by
    convert ((hu_exp.sub (he_T.mul he_sub)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub he_2T) (by norm_num)) using 2
    ring
  refine hlim.congr' ?_; filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T _
  have h1 : Real.exp (κ * T) ≠ 0 := (Real.exp_pos _).ne'; rw [Real.sinh_eq, Real.sinh_eq]
  have hid : (Real.exp (κ * (T - u T)) - Real.exp (-(κ * (T - u T)))) / 2 /
      ((Real.exp (κ * T) - Real.exp (-(κ * T))) / 2) =
      (Real.exp (κ * (T - u T)) / Real.exp (κ * T) -
        Real.exp (-(κ * (T - u T))) / Real.exp (κ * T)) /
        (1 - Real.exp (-(κ * T)) / Real.exp (κ * T)) := (by field_simp [h1])
  rw [hid, show Real.exp (κ * (T - u T)) / Real.exp (κ * T) = Real.exp (-κ * u T) from
      (by rw [← Real.exp_sub]; congr 1; ring),
    show Real.exp (-(κ * (T - u T))) / Real.exp (κ * T) =
      Real.exp (-κ * T) * Real.exp (-κ * (T - u T)) from
      (by rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring),
    show Real.exp (-(κ * T)) / Real.exp (κ * T) = Real.exp (-2 * κ * T) from
      (by rw [← Real.exp_sub]; congr 1; ring)]

private theorem negCase_tendsto_of_ratios {a b lam M AT BT x₀ L : ℝ} (ha : a < 0) (hAT : |AT| <
    Real.sqrt (-a / 2)) {r₁ r₂ : ℝ → ℝ} (hr₁ : Filter.Tendsto r₁ Filter.atTop (nhds L)) (hr₂ :
    Filter.Tendsto r₂ Filter.atTop (nhds 0)) : Filter.Tendsto (fun T ↦ -(b / (2 * a)) + (x₀ + b /
    (2 * a)) * r₁ T + (negCaseTerminalExpectation a b lam M AT BT x₀ T + b / (2 * a)) * r₂ T)
    Filter.atTop (nhds (-b / (2 * a) + (x₀ + b / (2 * a)) * L)) := by
  have hET := (negCaseTerminalExpectation_tendsto (a := a) (b := b) (lam := lam) (M := M)
    (AT := AT) (BT := BT) (x₀ := x₀) ha hAT).1
  convert ((tendsto_const_nhds.add (tendsto_const_nhds.mul hr₁)).add
    ((hET.add tendsto_const_nhds).mul hr₂)) using 2
  ring

/-- Interior boundary-layer convergence for `a < 0` and `|AT| < √(-a / 2)` as `T → ∞`, both along
diverging schedules `t(T) → ∞`, `T - t(T) → ∞` (limit `-b / (2 * a)`) and at fixed `t₀`. -/
theorem negCase_interior_convergence {a b lam M AT BT x₀ : ℝ} (ha : a < 0) (hAT : |AT| < Real.sqrt
    (-a / 2)) : (∀ t : ℝ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop → Filter.Tendsto (fun T ↦
    T - t T) Filter.atTop Filter.atTop → Filter.Tendsto (fun T ↦ negCaseExpectation a b lam M AT BT
    x₀ T (t T)) Filter.atTop (nhds (-b / (2 * a)))) ∧ (∀ t₀ : ℝ, Filter.Tendsto (fun T ↦
    negCaseExpectation a b lam M AT BT x₀ T t₀) Filter.atTop (nhds (-b / (2 * a) + (x₀ + b / (2 *
    a)) * Real.exp (-Real.sqrt (-2 * a) * t₀)))) := by
  have hκ := Real.sqrt_pos.mpr (by linarith : 0 < -2 * a); refine ⟨fun t ht1 ht2 ↦ ?_, fun t₀ ↦ ?_⟩
  · have hr1 := tendsto_sinh_sub_div_sinh_of_exp hκ ht2 (tendsto_exp_neg_mul hκ ht1)
    have hr2 : Filter.Tendsto (fun T ↦ Real.sinh (Real.sqrt (-2 * a) * t T) / Real.sinh
        (Real.sqrt (-2 * a) * T)) Filter.atTop (nhds 0) :=
      (tendsto_sinh_sub_div_sinh_of_exp hκ (by simpa using ht1)
        (tendsto_exp_neg_mul hκ ht2)).congr fun T ↦ by ring_nf
    have hlim := negCase_tendsto_of_ratios (b := b) (lam := lam) (M := M) (AT := AT) (BT := BT)
      (x₀ := x₀) ha hAT hr1 hr2
    rw [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_; filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    exact (negCaseExpectation_two_point ha hAT hT).symm
  · have htop : Filter.Tendsto (fun T : ℝ ↦ T - t₀) Filter.atTop Filter.atTop :=
      (Filter.Tendsto.atTop_add Filter.tendsto_id (tendsto_const_nhds (x := -t₀))).congr
        fun T ↦ (sub_eq_add_neg T t₀).symm
    have hr1 := tendsto_sinh_sub_div_sinh_of_exp hκ htop
      (tendsto_const_nhds (x := Real.exp (-Real.sqrt (-2 * a) * t₀)))
    have hsinh_top : Filter.Tendsto (fun T : ℝ ↦ Real.sinh (Real.sqrt (-2 * a) * T))
        Filter.atTop Filter.atTop := by
      have h1 := Filter.Tendsto.const_mul_atTop hκ Filter.tendsto_id
      refine ((Real.tendsto_exp_atTop.comp h1).atTop_add
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).neg).atTop_div_const zero_lt_two |>.congr
        fun T ↦ by dsimp only [Function.comp_apply, id_eq]; rw [Real.sinh_eq, sub_eq_add_neg]
    have hr2 : Filter.Tendsto (fun T ↦ Real.sinh (Real.sqrt (-2 * a) * t₀) / Real.sinh
        (Real.sqrt (-2 * a) * T)) Filter.atTop (nhds 0) := by
      have hm := (tendsto_const_nhds (x := Real.sinh (Real.sqrt (-2 * a) * t₀))).mul
        (tendsto_inv_atTop_zero.comp hsinh_top)
      rw [mul_zero] at hm; exact hm.congr fun T ↦ (div_eq_mul_inv _ _).symm
    refine (negCase_tendsto_of_ratios (b := b) (lam := lam) (M := M) (AT := AT) (BT := BT)
      (x₀ := x₀) ha hAT hr1 hr2).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    exact (negCaseExpectation_two_point ha hAT hT).symm

/-! ### 7. Closed-Form Solutions for `a = 0` -/

/-- Rational Riccati profile `AT / (1 - 2 * AT * (T - t))` for `a = 0`. -/
noncomputable def zeroCaseRiccatiA (AT T t : ℝ) : ℝ := AT / (1 - 2 * AT * (T - t))

/-- Explicit defining formula for `zeroCaseRiccatiA`. -/
theorem zeroCaseRiccatiA_def (AT T t : ℝ) : zeroCaseRiccatiA AT T t = AT / (1 - 2 * AT * (T - t))
    := rfl

/-- At `t = T`, `zeroCaseRiccatiA AT T T` equals `AT`. -/
@[simp, grind =] theorem zeroCaseRiccatiA_self (AT T : ℝ) : zeroCaseRiccatiA AT T T = AT := by
  simp [zeroCaseRiccatiA_def]

/-- Global non-blowup criterion for `a = 0`: `1 - 2 * AT * (T - t) ≠ 0` holds for every horizon `T
≥ 0` and every `t ∈ [0, T]` if and only if `AT ≤ 0`. -/
theorem zeroCase_nonvanishing_iff_all_nonneg (AT : ℝ) : (∀ T : ℝ, 0 ≤ T → ∀ t ∈ Set.Icc 0 T, 1 - 2
    * AT * (T - t) ≠ 0) ↔ AT ≤ 0 := by
  constructor
  · intro h; by_contra hlt; rw [not_le] at hlt
    have hT : 0 ≤ 1 / (2 * AT) := (by positivity)
    exact h (1 / (2 * AT)) hT 0 ⟨le_rfl, hT⟩ (by field_simp [hlt.ne']; ring)
  · intro hAT T _ t ht
    have hle : 2 * AT * (T - t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr ht.2)
    linarith

/-- Finite blowup horizon criterion for `a = 0` and `0 < AT`: `1 - 2 * AT * (T - t) ≠ 0` holds for
all `t ∈ [0, T]` if and only if `T < 1 / (2 * AT)`. -/
theorem zeroCase_nonvanishing_iff_lt_inv {AT T : ℝ} (hAT : 0 < AT) : (∀ t ∈ Set.Icc 0 T, 1 - 2 * AT
    * (T - t) ≠ 0) ↔ T < 1 / (2 * AT) := by
  constructor
  · intro h; by_contra hle; rw [not_lt] at hle
    have hinv_pos : 0 < 1 / (2 * AT) := (by positivity)
    exact h (T - 1 / (2 * AT)) ⟨by linarith, by linarith⟩ (by field_simp [hAT.ne']; ring)
  · intro hlt t ht
    have h1 : 2 * AT * T < 1 := (lt_div_iff₀' (by positivity : 0 < 2 * AT)).mp hlt
    have h2 : 2 * AT * (T - t) ≤ 2 * AT * T :=
      mul_le_mul_of_nonneg_left (sub_le_self T ht.1) (by positivity)
    linarith

/-- Whenever `1 - 2 * AT * (T - t) ≠ 0` on `[0, T]`, `zeroCaseRiccatiA AT T` solves `A' = -2 * A ^
2` on `[0, T]` with terminal value `AT`. -/
theorem zeroCase_solves_riccati {AT T : ℝ} (hden : ∀ t ∈ Set.Icc 0 T, 1 - 2 * AT * (T - t) ≠ 0) :
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (zeroCaseRiccatiA AT T) (-(0 : ℝ) - 2 * (zeroCaseRiccatiA
    AT T t) ^ 2) (Set.Icc 0 T) t) ∧ zeroCaseRiccatiA AT T T = AT := by
  refine ⟨fun t ht ↦ ?_, zeroCaseRiccatiA_self AT T⟩; have hne := hden t ht
  have hd : HasDerivAt (fun s ↦ 1 - 2 * AT * (T - s)) (2 * AT) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub
      (((hasDerivAt_id t).const_sub T).const_mul (2 * AT))).congr_deriv (by ring)
  refine ((hasDerivAt_const t AT).div hd hne).hasDerivWithinAt.congr_deriv ?_
  rw [zeroCaseRiccatiA_def]; field_simp [hne]; ring

/-- Quadratic trajectory for `a = 0`: any solution `(E, E')` to `E'' = -b` on `[0, T]` (`0 ≤ T`)
with `E(0) = x₀` and `E'(0) = v₀` satisfies `E'(t) = v₀ - b * t` and `E(t) = x₀ + v₀ * t - (1 / 2)
* b * t ^ 2` for all `t ∈ [0, T]`. -/
theorem zeroCase_expectation_quadratic {b x₀ v₀ T : ℝ} (hT : 0 ≤ T) {E E' : ℝ → ℝ} (hE : ∀ t ∈
    Set.Icc 0 T, HasDerivWithinAt E (E' t) (Set.Icc 0 T) t) (hE' : ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt E' (-b) (Set.Icc 0 T) t) (hE0 : E 0 = x₀) (hE'0 : E' 0 = v₀) : ∀ t ∈ Set.Icc 0
    T, E' t = v₀ - b * t ∧ E t = x₀ + v₀ * t - (1 / 2) * b * t ^ 2 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hE'_eq : ∀ t ∈ Set.Icc 0 T, E' t = v₀ - b * t := fun t ht ↦ by
    have hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (fun u ↦ E' u - (v₀ - b * u)) 0 (Set.Icc 0 T) s :=
      fun s hs ↦ ((hE' s hs).sub (((hasDerivAt_const s v₀).sub ((hasDerivAt_id s).const_mul
        b)).congr_deriv (by simp only [mul_one]; ring)).hasDerivWithinAt).congr_deriv (sub_self
            (-b))
    have hb := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd (C := 0) (fun _ _ ↦ norm_zero.le) h0_mem ht
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero, hE'0, mul_zero, sub_zero, sub_self, sub_eq_zero]
        at hb
  intro t ht; refine ⟨hE'_eq t ht, ?_⟩
  have hd : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (fun u ↦ E u - (x₀ + v₀ * u - (1 / 2) * b * u ^ 2))
      0 (Set.Icc 0 T) s := fun s hs ↦
    ((hE s hs).sub (hasDerivAt_quad x₀ v₀ b s).hasDerivWithinAt).congr_deriv
        (by rw [hE'_eq s hs, sub_self])
  have hb := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (C := 0) (fun _ _ ↦ norm_zero.le) h0_mem ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hE0] at hb
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, sub_self, sub_eq_zero] at hb
  exact hb

end Papers.arxiv_2108_00244

end
