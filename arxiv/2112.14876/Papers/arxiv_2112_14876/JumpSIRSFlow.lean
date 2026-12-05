module

public import Papers.arxiv_2112_14876.CompensatedPoissonSLLN
public import Papers.arxiv_2112_14876.Deterministic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stochastic SIRS Jump-Flow Construction and Pathwise Integral Equations

This module constructs the canonical piecewise-deterministic jump solution `sirJumpSol` for the
Lévy-jump-perturbed COVID-19 SIRS system (`arXiv:2112.14876`, Section 4, `\label{CV-stoch}`) and
proves its regularity and pathwise integral formulation:

1. **Jump-flow building blocks and compensated integral equations**:
   `effRate`, `jumpUpdate`, `prevJumpTime`, `safeFlow`, `jumpStateSeq`, `sirJumpSol`, and
   `IsJumpSIRSIntegralSol`.
2. **Global measurability and causality**: `measurable_jumpStateSeq`, `measurable_sirJumpSol`,
   `sirJumpSol_zero`, and `sirJumpSol_restrict_Ioc`.
3. **Orthant invariance, population law, regularity, and pathwise solution**:
   `jumpStateSeq_mem_nonnegOrthant3`, `jumpStateSeq_mem_posOrthant3`,
   `IsSimpleJumpMeasure.sirJumpSol_mem_nonnegOrthant3`,
   `IsSimpleJumpMeasure.sirJumpSol_mem_posOrthant3`,
   `IsSimpleJumpMeasure.totalPop_sirJumpSol_eq`,
   `IsSimpleJumpMeasure.tendsto_sirJumpSol_nhdsLT`,
   `IsSimpleJumpMeasure.leftLim_sirJumpSol_jumpTime`,
   `IsSimpleJumpMeasure.ae_continuousAt_sirJumpSol`, and
   `IsSimpleJumpMeasure.isJumpSIRSIntegralSol_sirJumpSol`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_14876

/-! ### 1. Effective Rate, Jump Update Map, and Jump-Flow Construction -/

section JumpFlowDefs

/-- Effective inter-jump transmission rate `ξ - ∫ u, ε u ∂ν` obtained after subtracting the
Poisson compensator drift from `p.ξ`. -/
def effRate {Z : Type*} [MeasurableSpace Z] (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ) : ℝ :=
  p.ξ - ∫ u, ε u ∂ν

/-- Defining equation for `effRate`. -/
theorem effRate_def {Z : Type*} [MeasurableSpace Z] (p : SIRParams) (ν : Measure Z)
    (ε : Z → ℝ) :
    effRate p ν ε = p.ξ - ∫ u, ε u ∂ν := rfl

/-- Instantaneous jump map at mark `u` for `\label{CV-stoch}`:
`(S, I, R) ↦ (S - ε u * S * I, I + ε u * S * I, R)`. -/
def jumpUpdate {Z : Type*} (ε : Z → ℝ) (u : Z) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sirVec (x 0 - ε u * x 0 * x 1) (x 1 + ε u * x 0 * x 1) (x 2)

/-- Defining equation for `jumpUpdate`. -/
theorem jumpUpdate_def {Z : Type*} (ε : Z → ℝ) (u : Z) (x : Fin 3 → ℝ) :
    jumpUpdate ε u x = sirVec (x 0 - ε u * x 0 * x 1) (x 1 + ε u * x 0 * x 1) (x 2) := rfl

@[simp]
theorem jumpUpdate_zero {Z : Type*} (ε : Z → ℝ) (u : Z) (x : Fin 3 → ℝ) :
    jumpUpdate ε u x 0 = x 0 - ε u * x 0 * x 1 := rfl

@[simp]
theorem jumpUpdate_one {Z : Type*} (ε : Z → ℝ) (u : Z) (x : Fin 3 → ℝ) :
    jumpUpdate ε u x 1 = x 1 + ε u * x 0 * x 1 := rfl

@[simp]
theorem jumpUpdate_two {Z : Type*} (ε : Z → ℝ) (u : Z) (x : Fin 3 → ℝ) :
    jumpUpdate ε u x 2 = x 2 := rfl

/-- Total population is conserved across every jump (`ΔS + ΔI + ΔR = 0`). -/
@[simp]
theorem totalPop_jumpUpdate {Z : Type*} (ε : Z → ℝ) (u : Z) (x : Fin 3 → ℝ) :
    totalPop (jumpUpdate ε u x) = totalPop x := by
  simp only [totalPop_def, jumpUpdate_zero, jumpUpdate_one, jumpUpdate_two]
  ring

/-- `jumpUpdate ε u` preserves `nonnegOrthant3` whenever `|ε u| ≤ B`, `0 ≤ B`, `B * M < 1`,
and `totalPop x ≤ M`. -/
theorem jumpUpdate_mem_nonnegOrthant3 {Z : Type*} {ε : Z → ℝ} {B M : ℝ}
    (hB_nn : 0 ≤ B) (hBM : B * M < 1) (hε_bd : ∀ u, |ε u| ≤ B)
    {x : Fin 3 → ℝ} (hx_nn : x ∈ nonnegOrthant3) (hxM : totalPop x ≤ M) (u : Z) :
    jumpUpdate ε u x ∈ nonnegOrthant3 := by
  have hx0 : 0 ≤ x 0 := hx_nn 0
  have hx1 : 0 ≤ x 1 := hx_nn 1
  have hx2 : 0 ≤ x 2 := hx_nn 2
  have hx0_le : x 0 ≤ M := (coord_le_totalPop_of_mem_nonnegOrthant3 hx_nn 0).trans hxM
  have hx1_le : x 1 ≤ M := (coord_le_totalPop_of_mem_nonnegOrthant3 hx_nn 1).trans hxM
  have hεu : -B ≤ ε u ∧ ε u ≤ B := abs_le.mp (hε_bd u)
  have h1S : 0 < 1 - ε u * x 1 := by
    have hmul : ε u * x 1 ≤ B * M := mul_le_mul hεu.2 hx1_le hx1 hB_nn
    linarith
  have h1I : 0 < 1 + ε u * x 0 := by
    have hmul : -(B * M) ≤ ε u * x 0 := by nlinarith
    linarith
  intro i
  fin_cases i
  · change 0 ≤ x 0 - ε u * x 0 * x 1
    rw [show x 0 - ε u * x 0 * x 1 = x 0 * (1 - ε u * x 1) by ring]
    exact mul_nonneg hx0 h1S.le
  · change 0 ≤ x 1 + ε u * x 0 * x 1
    rw [show x 1 + ε u * x 0 * x 1 = x 1 * (1 + ε u * x 0) by ring]
    exact mul_nonneg hx1 h1I.le
  · exact hx2

/-- `jumpUpdate ε u` preserves `posOrthant3` whenever `|ε u| ≤ B`, `0 ≤ B`, `B * M < 1`,
and `totalPop x ≤ M`. -/
theorem jumpUpdate_mem_posOrthant3 {Z : Type*} {ε : Z → ℝ} {B M : ℝ}
    (hB_nn : 0 ≤ B) (hBM : B * M < 1) (hε_bd : ∀ u, |ε u| ≤ B)
    {x : Fin 3 → ℝ} (hx_pos : x ∈ posOrthant3) (hxM : totalPop x ≤ M) (u : Z) :
    jumpUpdate ε u x ∈ posOrthant3 := by
  have hx_nn : x ∈ nonnegOrthant3 := posOrthant3_subset_nonnegOrthant3 hx_pos
  have hx0 : 0 < x 0 := hx_pos 0
  have hx1 : 0 < x 1 := hx_pos 1
  have hx2 : 0 < x 2 := hx_pos 2
  have hx0_le : x 0 ≤ M := (coord_le_totalPop_of_mem_nonnegOrthant3 hx_nn 0).trans hxM
  have hx1_le : x 1 ≤ M := (coord_le_totalPop_of_mem_nonnegOrthant3 hx_nn 1).trans hxM
  have hεu : -B ≤ ε u ∧ ε u ≤ B := abs_le.mp (hε_bd u)
  have h1S : 0 < 1 - ε u * x 1 := by
    have hmul : ε u * x 1 ≤ B * M := mul_le_mul hεu.2 hx1_le hx1.le hB_nn
    linarith
  have h1I : 0 < 1 + ε u * x 0 := by
    have hmul : -(B * M) ≤ ε u * x 0 := by nlinarith
    linarith
  intro i
  fin_cases i
  · change 0 < x 0 - ε u * x 0 * x 1
    rw [show x 0 - ε u * x 0 * x 1 = x 0 * (1 - ε u * x 1) by ring]
    exact mul_pos hx0 h1S
  · change 0 < x 1 + ε u * x 0 * x 1
    rw [show x 1 + ε u * x 0 * x 1 = x 1 * (1 + ε u * x 0) by ring]
    exact mul_pos hx1 h1I
  · exact hx2

variable {Z : Type*} [MeasurableSpace Z]

/-- Left endpoint time of the `k`-th inter-jump interval (`0` for `k = 0`, `jumpTime μ (k - 1)`
for `k ≥ 1`). -/
def prevJumpTime (μ : Measure (ℝ≥0 × Z)) : ℕ → ℝ
  | 0 => 0
  | k + 1 => jumpTime μ k

@[simp]
theorem prevJumpTime_zero (μ : Measure (ℝ≥0 × Z)) : prevJumpTime μ 0 = 0 := rfl

@[simp]
theorem prevJumpTime_succ (μ : Measure (ℝ≥0 × Z)) (k : ℕ) :
    prevJumpTime μ (k + 1) = jumpTime μ k := rfl

@[fun_prop]
theorem measurable_prevJumpTime (k : ℕ) :
    Measurable (fun μ : Measure (ℝ≥0 × Z) ↦ prevJumpTime μ k) := by
  cases k with
  | zero => exact measurable_const
  | succ k => exact measurable_jumpTime k

/-- Guarded ODE flow step: evaluates `sirFlowWith p ξEff x (max t 0)` on `nonnegOrthant3` and
returns `x` elsewhere so measurability holds globally without unfolding `sirFlowWith`. -/
def safeFlow (p : SIRParams) (ξEff : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := by
  classical
  exact if x ∈ nonnegOrthant3 then sirFlowWith p ξEff x (max t 0) else x

private lemma safeFlow_eq {p : SIRParams} {ξEff : ℝ} {x : Fin 3 → ℝ} {t : ℝ}
    (hx : x ∈ nonnegOrthant3) (ht : 0 ≤ t) :
    safeFlow p ξEff x t = sirFlowWith p ξEff x t := by
  classical
  change (if x ∈ nonnegOrthant3 then sirFlowWith p ξEff x (max t 0) else x) = _
  rw [ite_eq_left hx, max_eq_left ht]

/-- Post-jump state sequence at jump indices `0, 1, 2, ...` (`jumpStateSeq p ν ε x₀ μ 0 = x₀`). -/
def jumpStateSeq [StandardBorelSpace Z] (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ)
    (x₀ : Fin 3 → ℝ) (μ : Measure (ℝ≥0 × Z)) : ℕ → Fin 3 → ℝ
  | 0 => x₀
  | k + 1 =>
    let xMinus := safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k)
      (jumpTime μ k - prevJumpTime μ k)
    (jumpMark μ k).elim xMinus (fun u ↦ jumpUpdate ε u xMinus)

@[simp]
theorem jumpStateSeq_zero [StandardBorelSpace Z] (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ)
    (x₀ : Fin 3 → ℝ) (μ : Measure (ℝ≥0 × Z)) :
    jumpStateSeq p ν ε x₀ μ 0 = x₀ := rfl

theorem jumpStateSeq_succ [StandardBorelSpace Z] (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ)
    (x₀ : Fin 3 → ℝ) (μ : Measure (ℝ≥0 × Z)) (k : ℕ) :
    jumpStateSeq p ν ε x₀ μ (k + 1) =
      let xMinus := safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k)
        (jumpTime μ k - prevJumpTime μ k)
      (jumpMark μ k).elim xMinus (fun u ↦ jumpUpdate ε u xMinus) := rfl

/-- Canonical piecewise-deterministic jump solution of `\label{CV-stoch}` driven by `μ` from
initial state `x₀`. -/
def sirJumpSol [StandardBorelSpace Z] (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ)
    (μ : Measure (ℝ≥0 × Z)) (x₀ : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  let n := jumpCount μ t.toNNReal
  safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ n) (t - prevJumpTime μ n)

/-- Defining equation for `sirJumpSol`. -/
theorem sirJumpSol_def [StandardBorelSpace Z] (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ)
    (μ : Measure (ℝ≥0 × Z)) (x₀ : Fin 3 → ℝ) (t : ℝ) :
    sirJumpSol p ν ε μ x₀ t =
      let n := jumpCount μ t.toNNReal
      safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ n) (t - prevJumpTime μ n) := rfl

/-- Pathwise compensated Poisson integral equations (`\label{CV-stoch}`) for a trajectory
`X : ℝ → Fin 3 → ℝ` driven by `μ`. -/
def IsJumpSIRSIntegralSol (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ)
    (μ : Measure (ℝ≥0 × Z)) (x₀ : Fin 3 → ℝ) (X : ℝ → Fin 3 → ℝ) : Prop :=
  X 0 = x₀ ∧
  (∀ s > (0 : ℝ), ∃ l, Tendsto X (𝓝[<] s) (𝓝 l)) ∧
  (∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ sirField p (X s)) volume 0 t) ∧
  (∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ ∫ u, ε u * X s 0 * X s 1 ∂ν) volume 0 t) ∧
  (∀ t ≥ (0 : ℝ), IntegrableOn
    (fun q : ℝ≥0 × Z ↦
      ε q.2 * Function.leftLim (fun s ↦ X s 0) (q.1 : ℝ) *
        Function.leftLim (fun s ↦ X s 1) (q.1 : ℝ))
    (Ioc (0 : ℝ≥0) t.toNNReal ×ˢ Set.univ) μ) ∧
  (∀ t ≥ (0 : ℝ),
    let J := (∫ q in Ioc (0 : ℝ≥0) t.toNNReal ×ˢ Set.univ,
        ε q.2 * Function.leftLim (fun s ↦ X s 0) (q.1 : ℝ) *
          Function.leftLim (fun s ↦ X s 1) (q.1 : ℝ) ∂μ) -
      ∫ s in (0 : ℝ)..t, ∫ u, ε u * X s 0 * X s 1 ∂ν
    X t 0 = x₀ 0 + (∫ s in (0 : ℝ)..t, sirField p (X s) 0) - J ∧
    X t 1 = x₀ 1 + (∫ s in (0 : ℝ)..t, sirField p (X s) 1) + J ∧
    X t 2 = x₀ 2 + ∫ s in (0 : ℝ)..t, sirField p (X s) 2)

/-- Defining equation for `IsJumpSIRSIntegralSol`. -/
theorem isJumpSIRSIntegralSol_def (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ)
    (μ : Measure (ℝ≥0 × Z)) (x₀ : Fin 3 → ℝ) (X : ℝ → Fin 3 → ℝ) :
    IsJumpSIRSIntegralSol p ν ε μ x₀ X =
      (X 0 = x₀ ∧
      (∀ s > (0 : ℝ), ∃ l, Tendsto X (𝓝[<] s) (𝓝 l)) ∧
      (∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ sirField p (X s)) volume 0 t) ∧
      (∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ ∫ u, ε u * X s 0 * X s 1 ∂ν) volume 0 t) ∧
      (∀ t ≥ (0 : ℝ), IntegrableOn
        (fun q : ℝ≥0 × Z ↦
          ε q.2 * Function.leftLim (fun s ↦ X s 0) (q.1 : ℝ) *
            Function.leftLim (fun s ↦ X s 1) (q.1 : ℝ))
        (Ioc (0 : ℝ≥0) t.toNNReal ×ˢ Set.univ) μ) ∧
      (∀ t ≥ (0 : ℝ),
        let J := (∫ q in Ioc (0 : ℝ≥0) t.toNNReal ×ˢ Set.univ,
            ε q.2 * Function.leftLim (fun s ↦ X s 0) (q.1 : ℝ) *
              Function.leftLim (fun s ↦ X s 1) (q.1 : ℝ) ∂μ) -
          ∫ s in (0 : ℝ)..t, ∫ u, ε u * X s 0 * X s 1 ∂ν
        X t 0 = x₀ 0 + (∫ s in (0 : ℝ)..t, sirField p (X s) 0) - J ∧
        X t 1 = x₀ 1 + (∫ s in (0 : ℝ)..t, sirField p (X s) 1) + J ∧
        X t 2 = x₀ 2 + ∫ s in (0 : ℝ)..t, sirField p (X s) 2)) := rfl

end JumpFlowDefs

/-! ### 2. Continuous Dependence and Global Measurability -/

section ContinuityMeasurability

private lemma sirFieldWith_lipschitzOnWith (p : SIRParams) (ξEff M : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (sirFieldWith p ξEff)
      {x : Fin 3 → ℝ | x ∈ nonnegOrthant3 ∧ totalPop x ≤ M} := by
  let M₀ : ℝ := max M 0
  let L : ℝ≥0 :=
    (|ξEff| * (2 * M₀) + |p.η| + |p.ρ| + |p.γ| + |p.η + p.γ| + |p.η + p.ρ|).toNNReal
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hL_ge : |ξEff| * (2 * M₀) + |p.η| + |p.ρ| + |p.γ| + |p.η + p.γ| + |p.η + p.ρ| ≤ L :=
    Real.le_coe_toNNReal _
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)]
  have hx_bd (i : Fin 3) : |x i| ≤ M₀ := by
    rw [abs_of_nonneg (hx.1 i)]
    exact ((coord_le_totalPop_of_mem_nonnegOrthant3 hx.1 i).trans hx.2).trans (le_max_left M 0)
  have hy_bd (i : Fin 3) : |y i| ≤ M₀ := by
    rw [abs_of_nonneg (hy.1 i)]
    exact ((coord_le_totalPop_of_mem_nonnegOrthant3 hy.1 i).trans hy.2).trans (le_max_left M 0)
  have hd (i : Fin 3) : |x i - y i| ≤ dist x y := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (x - y) i
  have hprod : |x 0 * x 1 - y 0 * y 1| ≤ (2 * M₀) * dist x y := by
    have hsplit : x 0 * x 1 - y 0 * y 1 = (x 0 - y 0) * x 1 + y 0 * (x 1 - y 1) := by ring
    rw [hsplit]
    calc
      |(x 0 - y 0) * x 1 + y 0 * (x 1 - y 1)|
        ≤ |(x 0 - y 0) * x 1| + |y 0 * (x 1 - y 1)| := abs_add_le _ _
      _ = |x 0 - y 0| * |x 1| + |y 0| * |x 1 - y 1| := by rw [abs_mul, abs_mul]
      _ ≤ dist x y * M₀ + M₀ * dist x y :=
          add_le_add (mul_le_mul (hd 0) (hx_bd 1) (abs_nonneg _) dist_nonneg)
            (mul_le_mul (hy_bd 0) (hd 1) (abs_nonneg _) (by positivity))
      _ = (2 * M₀) * dist x y := by ring
  have hξ_prod : |ξEff * (x 0 * x 1 - y 0 * y 1)| ≤ (|ξEff| * (2 * M₀)) * dist x y := by
    rw [abs_mul]
    calc
      |ξEff| * |x 0 * x 1 - y 0 * y 1|
        ≤ |ξEff| * ((2 * M₀) * dist x y) := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      _ = (|ξEff| * (2 * M₀)) * dist x y := by ring
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i
  · change |sirFieldWith p ξEff x 0 - sirFieldWith p ξEff y 0| ≤ (L : ℝ) * dist x y
    have hrew : sirFieldWith p ξEff x 0 - sirFieldWith p ξEff y 0 =
        -(ξEff * (x 0 * x 1 - y 0 * y 1)) - p.η * (x 0 - y 0) + p.ρ * (x 2 - y 2) := by
      simp only [sirFieldWith_zero]; ring
    rw [hrew]
    calc
      |-(ξEff * (x 0 * x 1 - y 0 * y 1)) - p.η * (x 0 - y 0) + p.ρ * (x 2 - y 2)|
        ≤ |-(ξEff * (x 0 * x 1 - y 0 * y 1)) - p.η * (x 0 - y 0)| + |p.ρ * (x 2 - y 2)| :=
          abs_add_le _ _
      _ ≤ (|ξEff * (x 0 * x 1 - y 0 * y 1)| + |p.η * (x 0 - y 0)|) + |p.ρ * (x 2 - y 2)| :=
          add_le_add ((abs_sub _ _).trans (by rw [abs_neg])) le_rfl
      _ = |ξEff * (x 0 * x 1 - y 0 * y 1)| + |p.η| * |x 0 - y 0| + |p.ρ| * |x 2 - y 2| := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ (|ξEff| * (2 * M₀)) * dist x y + |p.η| * dist x y + |p.ρ| * dist x y :=
          add_le_add (add_le_add hξ_prod (mul_le_mul_of_nonneg_left (hd 0) (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left (hd 2) (abs_nonneg _))
      _ = (|ξEff| * (2 * M₀) + |p.η| + |p.ρ|) * dist x y := by ring
      _ ≤ (L : ℝ) * dist x y := mul_le_mul_of_nonneg_right
          (by linarith [abs_nonneg p.γ, abs_nonneg (p.η + p.γ), abs_nonneg (p.η + p.ρ)])
          dist_nonneg
  · change |sirFieldWith p ξEff x 1 - sirFieldWith p ξEff y 1| ≤ (L : ℝ) * dist x y
    have hrew : sirFieldWith p ξEff x 1 - sirFieldWith p ξEff y 1 =
        ξEff * (x 0 * x 1 - y 0 * y 1) - (p.η + p.γ) * (x 1 - y 1) := by
      simp only [sirFieldWith_one]; ring
    rw [hrew]
    calc
      |ξEff * (x 0 * x 1 - y 0 * y 1) - (p.η + p.γ) * (x 1 - y 1)|
        ≤ |ξEff * (x 0 * x 1 - y 0 * y 1)| + |(p.η + p.γ) * (x 1 - y 1)| := abs_sub _ _
      _ = |ξEff * (x 0 * x 1 - y 0 * y 1)| + |p.η + p.γ| * |x 1 - y 1| := by
          congr 1; rw [abs_mul]
      _ ≤ (|ξEff| * (2 * M₀)) * dist x y + |p.η + p.γ| * dist x y :=
          add_le_add hξ_prod (mul_le_mul_of_nonneg_left (hd 1) (abs_nonneg _))
      _ = (|ξEff| * (2 * M₀) + |p.η + p.γ|) * dist x y := by ring
      _ ≤ (L : ℝ) * dist x y := mul_le_mul_of_nonneg_right
          (by linarith [abs_nonneg p.η, abs_nonneg p.ρ, abs_nonneg p.γ, abs_nonneg (p.η + p.ρ)])
          dist_nonneg
  · change |sirFieldWith p ξEff x 2 - sirFieldWith p ξEff y 2| ≤ (L : ℝ) * dist x y
    have hrew : sirFieldWith p ξEff x 2 - sirFieldWith p ξEff y 2 =
        p.γ * (x 1 - y 1) - (p.η + p.ρ) * (x 2 - y 2) := by
      simp only [sirFieldWith_two]; ring
    rw [hrew]
    calc
      |p.γ * (x 1 - y 1) - (p.η + p.ρ) * (x 2 - y 2)|
        ≤ |p.γ * (x 1 - y 1)| + |(p.η + p.ρ) * (x 2 - y 2)| := abs_sub _ _
      _ = |p.γ| * |x 1 - y 1| + |p.η + p.ρ| * |x 2 - y 2| := by rw [abs_mul, abs_mul]
      _ ≤ |p.γ| * dist x y + |p.η + p.ρ| * dist x y :=
          add_le_add (mul_le_mul_of_nonneg_left (hd 1) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hd 2) (abs_nonneg _))
      _ = (|p.γ| + |p.η + p.ρ|) * dist x y := by ring
      _ ≤ (L : ℝ) * dist x y := mul_le_mul_of_nonneg_right
          (by
            have h0 : 0 ≤ |ξEff| * (2 * M₀) := mul_nonneg (abs_nonneg _) (by positivity)
            linarith [abs_nonneg p.η, abs_nonneg p.ρ, abs_nonneg (p.η + p.γ)])
          dist_nonneg

private lemma continuousOn_sirFlowWith_prod {p : SIRParams} (hp : p.IsNonneg) (ξEff : ℝ) :
    ContinuousOn (fun q : (Fin 3 → ℝ) × ℝ ↦ sirFlowWith p ξEff q.1 (max q.2 0))
      (nonnegOrthant3 ×ˢ Set.univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨y, t₀⟩ ⟨hy, -⟩ ε hε
  let M : ℝ := max (totalPop y + 3) (p.θ / p.η)
  let T : ℝ := max t₀ 0 + 1
  obtain ⟨L, hL⟩ := sirFieldWith_lipschitzOnWith p ξEff M
  have hcont_t : Continuous (fun t : ℝ ↦ sirFlowWith p ξEff y (max t 0)) :=
    (continuousOn_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hy).comp_continuous
      (continuous_id.max continuous_const) (fun t ↦ le_max_right t 0)
  obtain ⟨δ₁, hδ₁, hball_t⟩ := Metric.continuousAt_iff.mp (hcont_t.continuousAt (x := t₀))
    (ε / 2) (half_pos hε)
  have hexp_pos : 0 < Real.exp ((L : ℝ) * T) := Real.exp_pos _
  let δ : ℝ := min (min δ₁ 1) ((ε / 2) / Real.exp ((L : ℝ) * T))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ zero_lt_one) (div_pos (half_pos hε) hexp_pos)
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨x, t⟩ ⟨hx, -⟩ hdist
  have hdx : dist x y < δ := (le_max_left (dist x y) (dist t t₀)).trans_lt hdist
  have hdt : dist t t₀ < δ := (le_max_right (dist x y) (dist t t₀)).trans_lt hdist
  have hx_le1 : dist x y < 1 := hdx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht_le_T : max t 0 ≤ T := by
    have hdt1 : |t - t₀| < 1 := by
      simpa [Real.dist_eq] using hdt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have ht_lt : t < t₀ + 1 := by linarith [(abs_lt.mp hdt1).2]
    exact max_le (by linarith [le_max_left t₀ 0]) (by linarith [le_max_right t₀ 0])
  have hx_pop : totalPop x ≤ M := by
    have hcomp (i : Fin 3) : x i ≤ y i + 1 := by
      have h1 : |x i - y i| ≤ dist x y := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (x - y) i
      linarith [(abs_lt.mp (h1.trans_lt hx_le1)).2]
    have hsum : totalPop x ≤ totalPop y + 3 := by
      simp only [totalPop_def]
      linarith [hcomp 0, hcomp 1, hcomp 2]
    exact hsum.trans (le_max_left _ _)
  have hy_pop : totalPop y ≤ M :=
    (by linarith : totalPop y ≤ totalPop y + 3).trans (le_max_left _ _)
  let K : Set (Fin 3 → ℝ) := {z | z ∈ nonnegOrthant3 ∧ totalPop z ≤ M}
  have hx_traj (s : ℝ) (_hs : s ∈ Ico 0 (T + 1)) : sirFlowWith p ξEff x s ∈ K :=
    ⟨sirFlowWith_mem_nonnegOrthant3 ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hx _hs.1,
      (totalPop_sirFlowWith_le ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hx _hs.1).trans
        (max_le hx_pop (le_max_right _ _))⟩
  have hy_traj (s : ℝ) (_hs : s ∈ Ico 0 (T + 1)) : sirFlowWith p ξEff y s ∈ K :=
    ⟨sirFlowWith_mem_nonnegOrthant3 ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hy _hs.1,
      (totalPop_sirFlowWith_le ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hy _hs.1).trans
        (max_le hy_pop (le_max_right _ _))⟩
  have hgron := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ sirFieldWith p ξEff)
    (s := fun _ ↦ K) (K := L) (a := 0) (b := T + 1) (δ := dist x y)
    (fun _ _ ↦ hL)
    ((continuousOn_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hx).mono
      Icc_subset_Ici_self)
    (fun s hs ↦ (hasDerivAt_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hx
      hs.1).hasDerivWithinAt)
    hx_traj
    ((continuousOn_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hy).mono
      Icc_subset_Ici_self)
    (fun s hs ↦ (hasDerivAt_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hy
      hs.1).hasDerivWithinAt)
    hy_traj
    (by simp) (max t 0) ⟨le_max_right t 0, ht_le_T.trans (lt_add_one T).le⟩
  simp only [sub_zero] at hgron
  have hexp_le : Real.exp ((L : ℝ) * max t 0) ≤ Real.exp ((L : ℝ) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le_T L.coe_nonneg)
  have h1 : dist (sirFlowWith p ξEff x (max t 0)) (sirFlowWith p ξEff y (max t 0)) < ε / 2 := by
    have hdx_bd : dist x y < (ε / 2) / Real.exp ((L : ℝ) * T) :=
      hdx.trans_le (min_le_right _ _)
    calc
      dist (sirFlowWith p ξEff x (max t 0)) (sirFlowWith p ξEff y (max t 0))
        ≤ dist x y * Real.exp ((L : ℝ) * max t 0) := hgron
      _ ≤ dist x y * Real.exp ((L : ℝ) * T) := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < ((ε / 2) / Real.exp ((L : ℝ) * T)) * Real.exp ((L : ℝ) * T) :=
          mul_lt_mul_of_pos_right hdx_bd hexp_pos
      _ = ε / 2 := div_mul_cancel₀ _ hexp_pos.ne'
  have h2 : dist (sirFlowWith p ξEff y (max t 0)) (sirFlowWith p ξEff y (max t₀ 0)) < ε / 2 :=
    hball_t (hdt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  exact (dist_triangle _ (sirFlowWith p ξEff y (max t 0)) _).trans_lt (by linarith)

private lemma measurable_safeFlow {p : SIRParams} (hp : p.IsNonneg) (ξEff : ℝ) :
    Measurable (fun q : (Fin 3 → ℝ) × ℝ ↦ safeFlow p ξEff q.1 q.2) := by
  classical
  let clamp : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i ↦ max (x i) 0
  have hclamp_cont : Continuous clamp :=
    continuous_pi fun i ↦ (continuous_apply i).max continuous_const
  have hclamp_mem (x : Fin 3 → ℝ) : clamp x ∈ nonnegOrthant3 := fun i ↦ le_max_right (x i) 0
  have hcont_ext : Continuous (fun q : (Fin 3 → ℝ) × ℝ ↦
      sirFlowWith p ξEff (clamp q.1) (max q.2 0)) :=
    (continuousOn_sirFlowWith_prod hp ξEff).comp_continuous
      ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
      (fun q ↦ ⟨hclamp_mem q.1, Set.mem_univ _⟩)
  have heq : (fun q : (Fin 3 → ℝ) × ℝ ↦ safeFlow p ξEff q.1 q.2) = fun q ↦
      if q.1 ∈ nonnegOrthant3 then sirFlowWith p ξEff (clamp q.1) (max q.2 0) else q.1 := by
    funext ⟨x, t⟩
    by_cases hx : x ∈ nonnegOrthant3
    · have hcx : clamp x = x := by
        ext i; exact max_eq_left (hx i)
      change (if x ∈ nonnegOrthant3 then sirFlowWith p ξEff x (max t 0) else x) = _
      rw [ite_eq_left hx, ite_eq_left hx, hcx]
    · change (if x ∈ nonnegOrthant3 then sirFlowWith p ξEff x (max t 0) else x) = _
      rw [ite_eq_right hx, ite_eq_right hx]
  rw [heq]
  exact hcont_ext.measurable.ite
    (isClosed_nonnegOrthant3.measurableSet.preimage measurable_fst) measurable_fst

private lemma measurable_nat_index {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : ℕ → X → Y} (hf : ∀ k, Measurable (f k)) {n : X → ℕ} (hn : Measurable n) :
    Measurable fun x ↦ f (n x) x := by
  intro S hS
  have heq : (fun x ↦ f (n x) x) ⁻¹' S = ⋃ k : ℕ, (n ⁻¹' {k}) ∩ ((f k) ⁻¹' S) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨n x, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ (hn (measurableSet_singleton k)).inter (hf k hS)

/-- Measurability of `jumpStateSeq p ν ε x₀ · k` on `Measure (ℝ≥0 × Z)` for every `k : ℕ`. -/
@[fun_prop]
theorem measurable_jumpStateSeq {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ} (hε : Measurable ε)
    (x₀ : Fin 3 → ℝ) (k : ℕ) :
    Measurable (fun μ : Measure (ℝ≥0 × Z) ↦ jumpStateSeq p ν ε x₀ μ k) := by
  have hflow := measurable_safeFlow hp (effRate p ν ε)
  have hupd_meas : Measurable (fun q : Z × (Fin 3 → ℝ) ↦ jumpUpdate ε q.1 q.2) := by
    refine Measurable.of_eval fun i S hS ↦ ?_
    fin_cases i
    · change MeasurableSet ((fun q : Z × (Fin 3 → ℝ) ↦ q.2 0 - ε q.1 * q.2 0 * q.2 1) ⁻¹' S)
      exact (((measurable_pi_apply 0).comp measurable_snd).sub
        (((hε.comp measurable_fst).mul ((measurable_pi_apply 0).comp measurable_snd)).mul
          ((measurable_pi_apply 1).comp measurable_snd))) hS
    · change MeasurableSet ((fun q : Z × (Fin 3 → ℝ) ↦ q.2 1 + ε q.1 * q.2 0 * q.2 1) ⁻¹' S)
      exact (((measurable_pi_apply 1).comp measurable_snd).add
        (((hε.comp measurable_fst).mul ((measurable_pi_apply 0).comp measurable_snd)).mul
          ((measurable_pi_apply 1).comp measurable_snd))) hS
    · change MeasurableSet ((fun q : Z × (Fin 3 → ℝ) ↦ q.2 2) ⁻¹' S)
      exact ((measurable_pi_apply 2).comp measurable_snd) hS
  have hopt_meas : Measurable (fun q : Option Z × (Fin 3 → ℝ) ↦
      q.1.elim q.2 (fun u ↦ jumpUpdate ε u q.2)) := by
    by_cases hZ : Nonempty Z
    · obtain ⟨z₀⟩ := hZ
      let getZ : Option Z → Z := fun u ↦ u.elim z₀ id
      have hgetZ : Measurable getZ := Option.measurable_elim z₀ measurable_id
      have heq : (fun q : Option Z × (Fin 3 → ℝ) ↦ q.1.elim q.2 (fun u ↦ jumpUpdate ε u q.2)) =
          fun q ↦ if q.1 = none then q.2 else jumpUpdate ε (getZ q.1) q.2 := by
        funext ⟨u, x⟩
        cases u <;> simp [getZ]
      rw [heq]
      have hnone : MeasurableSet {q : Option Z × (Fin 3 → ℝ) | q.1 = none} :=
        (Option.measurableSet_none (X := Z)).preimage measurable_fst
      exact measurable_snd.ite hnone
        (hupd_meas.comp ((hgetZ.comp measurable_fst).prodMk measurable_snd))
    · have heq : (fun q : Option Z × (Fin 3 → ℝ) ↦ q.1.elim q.2 (fun u ↦ jumpUpdate ε u q.2)) =
          fun q ↦ q.2 := by
        funext ⟨u, x⟩
        cases u with
        | none => rfl
        | some z => exact False.elim (hZ ⟨z⟩)
      rw [heq]
      exact measurable_snd
  induction k with
  | zero => simp only [jumpStateSeq_zero]; exact measurable_const
  | succ k ih =>
    simp_rw [jumpStateSeq_succ]
    have hxMinus : Measurable fun μ : Measure (ℝ≥0 × Z) ↦
        safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k)
          (jumpTime μ k - prevJumpTime μ k) :=
      hflow.comp (ih.prodMk ((measurable_jumpTime k).sub (measurable_prevJumpTime k)))
    exact hopt_meas.comp ((measurable_jumpMark k).prodMk hxMinus)

/-- Measurability of `sirJumpSol p ν ε · x₀ t` as a function of `μ : Measure (ℝ≥0 × Z)` for every
`t : ℝ`. -/
@[fun_prop]
theorem measurable_sirJumpSol {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ} (hε : Measurable ε)
    (x₀ : Fin 3 → ℝ) (t : ℝ) :
    Measurable (fun μ : Measure (ℝ≥0 × Z) ↦ sirJumpSol p ν ε μ x₀ t) := by
  simp_rw [sirJumpSol_def]
  have hflow := measurable_safeFlow hp (effRate p ν ε)
  have hn : Measurable fun μ : Measure (ℝ≥0 × Z) ↦ jumpCount μ t.toNNReal :=
    measurable_jumpCount t.toNNReal
  have hseq : Measurable fun μ ↦ jumpStateSeq p ν ε x₀ μ (jumpCount μ t.toNNReal) :=
    measurable_nat_index (fun k ↦ measurable_jumpStateSeq hp ν hε x₀ k) hn
  have hprev : Measurable fun μ ↦ prevJumpTime μ (jumpCount μ t.toNNReal) :=
    measurable_nat_index (fun k ↦ measurable_prevJumpTime k) hn
  exact hflow.comp (hseq.prodMk (Measurable.sub measurable_const hprev))

end ContinuityMeasurability

/-! ### 3. Jump Intervals, Causality, Orthant Invariance, and Pathwise Uniqueness -/

section PathwiseTheory

variable {Z : Type*} [MeasurableSpace Z]

private lemma jumpCount_restrict_Ioc_of_le {μ : Measure (ℝ≥0 × Z)}
    (hμ : IsSimpleJumpMeasure μ) {s T : ℝ≥0} (hsT : s ≤ T) :
    jumpCount (μ.restrict (Ioc 0 T ×ˢ Set.univ)) s = jumpCount μ s := by
  have hres := hμ.restrict_fst (S := Ioc 0 T) measurableSet_Ioc
  rw [← hres.jumpCount_restrict_Ioc s, ← hμ.jumpCount_restrict_Ioc s,
    Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
    Set.prod_inter_prod, Set.univ_inter,
    show Ioc 0 s ∩ Ioc 0 T = Ioc 0 s by
      ext x; simp only [mem_inter_iff, mem_Ioc, and_iff_left_iff_imp]
      exact fun h ↦ ⟨h.1, h.2.trans hsT⟩]

private lemma jumpCount_toNNReal_eq_iff {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {t : ℝ} (_ht : 0 ≤ t) (k : ℕ) :
    jumpCount μ t.toNNReal = k ↔
      (match k with
        | 0 => (t.toNNReal : ℝ≥0∞) < jumpTimeNN μ 0
        | m + 1 => jumpTimeNN μ m ≤ t.toNNReal ∧ (t.toNNReal : ℝ≥0∞) < jumpTimeNN μ (m + 1)) := by
  cases k with
  | zero =>
    constructor
    · intro h0
      exact hμ.lt_jumpTimeNN_of_jumpCount_le h0.le
    · intro hlt
      by_contra! hne
      have hpos : 0 < jumpCount μ t.toNNReal := Nat.pos_of_ne_zero hne
      have hle := (hμ.jumpTimeNN_le_iff 0 t.toNNReal).mpr hpos
      exact hlt.not_ge hle
  | succ m =>
    constructor
    · intro hk
      refine ⟨(hμ.jumpTimeNN_le_iff m t.toNNReal).mpr (by omega),
        hμ.lt_jumpTimeNN_of_jumpCount_le hk.le⟩
    · rintro ⟨hle, hlt⟩
      have hm_lt : m < jumpCount μ t.toNNReal := (hμ.jumpTimeNN_le_iff m t.toNNReal).mp hle
      have hnot_lt : ¬ (m + 1 < jumpCount μ t.toNNReal) := fun hgt ↦
        hlt.not_ge ((hμ.jumpTimeNN_le_iff (m + 1) t.toNNReal).mpr hgt)
      omega

private lemma prevJumpTime_le_of_jumpCount_eq {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : jumpCount μ t.toNNReal = k) :
    0 ≤ prevJumpTime μ k ∧ prevJumpTime μ k ≤ t ∧
      (t.toNNReal : ℝ≥0∞) < jumpTimeNN μ k ∧
      (k = 0 ∨ jumpTimeNN μ (k - 1) < ∞) := by
  rw [jumpCount_toNNReal_eq_iff hμ ht] at hk
  cases k with
  | zero =>
    exact ⟨le_rfl, ht, hk, Or.inl rfl⟩
  | succ m =>
    have hm_fin : jumpTimeNN μ m < ∞ := hk.1.trans_lt (by simp)
    have hprev_nn : 0 ≤ jumpTime μ m := ENNReal.toReal_nonneg
    have hprev_le : jumpTime μ m ≤ t := by
      rw [jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal]
      have hcoe : ((jumpTimeNN μ m).toNNReal : ℝ≥0∞) ≤ t.toNNReal := by
        rw [ENNReal.coe_toNNReal hm_fin.ne]; exact hk.1
      calc
        ((jumpTimeNN μ m).toNNReal : ℝ) ≤ (t.toNNReal : ℝ) := by exact_mod_cast hcoe
        _ = t := Real.coe_toNNReal t ht
    exact ⟨hprev_nn, hprev_le, hk.2, Or.inr hm_fin⟩

private lemma prevJumpTime_lt_jumpTime {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {k : ℕ} (hk : jumpTimeNN μ k < ∞) : prevJumpTime μ k < jumpTime μ k := by
  cases k with
  | zero =>
    rw [prevJumpTime_zero, jumpTime_def]
    exact ENNReal.toReal_pos (hμ.jumpTimeNN_pos 0).ne' hk.ne
  | succ m =>
    have hlt := hμ.jumpTimeNN_strictMono hk
    have hm_fin : jumpTimeNN μ m < ∞ := hlt.trans hk
    rw [prevJumpTime_succ, jumpTime_def, jumpTime_def]
    exact (ENNReal.toReal_lt_toReal hm_fin.ne hk.ne).mpr hlt

private lemma toNNReal_lt_jumpTimeNN_of_lt {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {k : ℕ} {r : ℝ} (hr : jumpTimeNN μ k = ∞ ∨ r < jumpTime μ k) :
    (r.toNNReal : ℝ≥0∞) < jumpTimeNN μ k := by
  rcases hr with hinf | hlt
  · rw [hinf]; exact ENNReal.coe_lt_top
  · by_cases hr0 : r ≤ 0
    · rw [Real.toNNReal_of_nonpos hr0]
      exact hμ.jumpTimeNN_pos k
    · have hr_pos : 0 < r := lt_of_not_ge hr0
      have hjt_pos : 0 < jumpTime μ k := hr_pos.trans hlt
      have hk_ne_top : jumpTimeNN μ k ≠ ∞ := by
        intro htop
        rw [jumpTime_def, htop, ENNReal.toReal_top] at hjt_pos
        exact lt_irrefl 0 hjt_pos
      have hcoe_lt : ((r.toNNReal : ℝ≥0) : ℝ) < ((jumpTimeNN μ k).toNNReal : ℝ) := by
        rw [Real.coe_toNNReal r hr_pos.le, ENNReal.coe_toNNReal_eq_toReal, ← jumpTime_def]
        exact hlt
      have hnn_lt : r.toNNReal < (jumpTimeNN μ k).toNNReal := by exact_mod_cast hcoe_lt
      rw [← ENNReal.coe_toNNReal hk_ne_top]
      exact_mod_cast hnn_lt

/-- For a simple jump measure, `sirJumpSol` at `t = 0` equals `x₀`. -/
theorem sirJumpSol_zero [StandardBorelSpace Z] {p : SIRParams} (ν : Measure Z) (ε : Z → ℝ)
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) (x₀ : Fin 3 → ℝ) :
    sirJumpSol p ν ε μ x₀ 0 = x₀ := by
  rw [sirJumpSol_def, Real.toNNReal_zero, hμ.jumpCount_zero]
  dsimp only
  rw [prevJumpTime_zero, jumpStateSeq_zero, sub_zero]
  by_cases hx : x₀ ∈ nonnegOrthant3
  · rw [safeFlow_eq hx le_rfl, sirFlowWith_zero]
  · classical
    change (if x₀ ∈ nonnegOrthant3 then sirFlowWith p (effRate p ν ε) x₀ (max 0 0) else x₀) = x₀
    rw [ite_eq_right hx]

private lemma jumpStateSeq_restrict_Ioc [StandardBorelSpace Z] (p : SIRParams) (ν : Measure Z)
    (ε : Z → ℝ) (x₀ : Fin 3 → ℝ) {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {T : ℝ≥0} :
    ∀ k : ℕ, (k = 0 ∨ jumpTimeNN μ (k - 1) ≤ T) →
      jumpStateSeq p ν ε x₀ (μ.restrict (Ioc 0 T ×ˢ Set.univ)) k =
        jumpStateSeq p ν ε x₀ μ k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_le : jumpTimeNN μ k ≤ T := by
      rcases hk with h0 | hle
      · cases h0
      · simpa using hle
    have hk_prev : k = 0 ∨ jumpTimeNN μ (k - 1) ≤ T := by
      cases k with
      | zero => exact Or.inl rfl
      | succ m =>
        have hlt := hμ.jumpTimeNN_strictMono (hk_le.trans_lt (by simp))
        exact Or.inr (hlt.le.trans hk_le)
    have ihk := ih hk_prev
    have hjt : jumpTime (μ.restrict (Ioc 0 T ×ˢ Set.univ)) k = jumpTime μ k := by
      simp only [jumpTime_def, hμ.jumpTimeNN_restrict_Ioc hk_le]
    have hprev : prevJumpTime (μ.restrict (Ioc 0 T ×ˢ Set.univ)) k = prevJumpTime μ k := by
      cases k with
      | zero => rfl
      | succ m =>
        have hm_le : jumpTimeNN μ m ≤ T := by
          rcases hk_prev with h0 | hle
          · cases h0
          · simpa using hle
        simp only [prevJumpTime_succ, jumpTime_def, hμ.jumpTimeNN_restrict_Ioc hm_le]
    have hmk : jumpMark (μ.restrict (Ioc 0 T ×ˢ Set.univ)) k = jumpMark μ k :=
      hμ.jumpMark_restrict_Ioc hk_le
    rw [jumpStateSeq_succ, jumpStateSeq_succ, ihk, hjt, hprev, hmk]

/-- Causality of `sirJumpSol`: restricting a simple jump measure `μ` to `(0, T] ×ˢ univ` leaves
`sirJumpSol p ν ε μ x₀ s` unchanged for every `s ∈ [0, T]`. -/
theorem sirJumpSol_restrict_Ioc [StandardBorelSpace Z] (p : SIRParams) (ν : Measure Z)
    (ε : Z → ℝ) (x₀ : Fin 3 → ℝ) {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    (T : ℝ≥0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    sirJumpSol p ν ε (μ.restrict (Ioc 0 T ×ˢ Set.univ)) x₀ s = sirJumpSol p ν ε μ x₀ s := by
  have hs_le_T : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hcnt : jumpCount (μ.restrict (Ioc 0 T ×ˢ Set.univ)) s.toNNReal = jumpCount μ s.toNNReal :=
    jumpCount_restrict_Ioc_of_le hμ hs_le_T
  let n := jumpCount μ s.toNNReal
  have hn_prev : n = 0 ∨ jumpTimeNN μ (n - 1) ≤ T := by
    cases hn : n with
    | zero => exact Or.inl rfl
    | succ m =>
      have hm_lt : m < jumpCount μ s.toNNReal := by omega
      have hle := (hμ.jumpTimeNN_le_iff m s.toNNReal).mpr hm_lt
      exact Or.inr (hle.trans (by exact_mod_cast hs_le_T))
  have hseq := jumpStateSeq_restrict_Ioc p ν ε x₀ hμ n hn_prev
  have hprev : prevJumpTime (μ.restrict (Ioc 0 T ×ˢ Set.univ)) n = prevJumpTime μ n := by
    cases hn : n with
    | zero => rfl
    | succ m =>
      have hm_le : jumpTimeNN μ m ≤ T := by
        rcases hn_prev with h0 | hle
        · rw [hn] at h0; cases h0
        · simpa [hn] using hle
      simp only [prevJumpTime_succ, jumpTime_def, hμ.jumpTimeNN_restrict_Ioc hm_le]
  rw [sirJumpSol_def, sirJumpSol_def]
  change safeFlow p (effRate p ν ε)
      (jumpStateSeq p ν ε x₀ (μ.restrict (Ioc 0 T ×ˢ Set.univ))
        (jumpCount (μ.restrict (Ioc 0 T ×ˢ Set.univ)) s.toNNReal))
      (s - prevJumpTime (μ.restrict (Ioc 0 T ×ˢ Set.univ))
        (jumpCount (μ.restrict (Ioc 0 T ×ˢ Set.univ)) s.toNNReal)) =
    safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ n) (s - prevJumpTime μ n)
  rw [hcnt]
  dsimp only [n] at hseq hprev ⊢
  rw [hseq, hprev]

/-- Every state in `jumpStateSeq` stays in `nonnegOrthant3` with
`totalPop ≤ max (totalPop x₀) (p.θ / p.η)` under `p.IsNonneg` and `HasJumpPositivityBound`. -/
theorem jumpStateSeq_mem_nonnegOrthant3 [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    (μ : Measure (ℝ≥0 × Z)) :
    ∀ k : ℕ, jumpStateSeq p ν ε x₀ μ k ∈ nonnegOrthant3 ∧
      totalPop (jumpStateSeq p ν ε x₀ μ k) ≤ max (totalPop x₀) (p.θ / p.η) := by
  obtain ⟨_, B, hB_nn, hBM, hε_bd⟩ := hbound
  let M : ℝ := max (totalPop x₀) (p.θ / p.η)
  intro k
  induction k with
  | zero => exact ⟨hx₀, le_max_left _ _⟩
  | succ k ih =>
    rw [jumpStateSeq_succ]
    set dt := jumpTime μ k - prevJumpTime μ k
    have hxMinus_eq : safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k) dt =
        sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k) (max dt 0) := by
      classical
      change (if jumpStateSeq p ν ε x₀ μ k ∈ nonnegOrthant3 then
        sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k) (max dt 0) else _) = _
      rw [ite_eq_left ih.1]
    have hxMinus_nn : sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k) (max dt 0) ∈
        nonnegOrthant3 :=
      sirFlowWith_mem_nonnegOrthant3 (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        ih.1 (le_max_right dt 0)
    have hxMinus_M : totalPop (sirFlowWith p (effRate p ν ε)
        (jumpStateSeq p ν ε x₀ μ k) (max dt 0)) ≤ M :=
      (totalPop_sirFlowWith_le (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        ih.1 (le_max_right dt 0)).trans (max_le ih.2 (le_max_right _ _))
    rw [hxMinus_eq]
    cases jumpMark μ k with
    | none => exact ⟨hxMinus_nn, hxMinus_M⟩
    | some u =>
      exact ⟨jumpUpdate_mem_nonnegOrthant3 hB_nn hBM hε_bd hxMinus_nn hxMinus_M u,
        by
          change totalPop (jumpUpdate ε u
            (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k) (max dt 0))) ≤ M
          simpa only [totalPop_jumpUpdate] using hxMinus_M⟩

/-- Every state in `jumpStateSeq` stays in `posOrthant3` when `x₀ ∈ posOrthant3`. -/
theorem jumpStateSeq_mem_posOrthant3 [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    (μ : Measure (ℝ≥0 × Z)) :
    ∀ k : ℕ, jumpStateSeq p ν ε x₀ μ k ∈ posOrthant3 := by
  have hx₀_nn := posOrthant3_subset_nonnegOrthant3 hx₀
  have hseq_nn := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀_nn hbound μ
  obtain ⟨_, B, hB_nn, hBM, hε_bd⟩ := hbound
  intro k
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [jumpStateSeq_succ]
    set dt := jumpTime μ k - prevJumpTime μ k
    have hk_nn := posOrthant3_subset_nonnegOrthant3 ih
    have hxMinus_eq : safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k) dt =
        sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k) (max dt 0) := by
      classical
      change (if jumpStateSeq p ν ε x₀ μ k ∈ nonnegOrthant3 then
        sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k) (max dt 0) else _) = _
      rw [ite_eq_left hk_nn]
    have hxMinus_pos : sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k) (max dt 0) ∈
        posOrthant3 :=
      sirFlowWith_mem_posOrthant3 (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        ih (le_max_right dt 0)
    have hxMinus_M : totalPop (sirFlowWith p (effRate p ν ε)
        (jumpStateSeq p ν ε x₀ μ k) (max dt 0)) ≤ max (totalPop x₀) (p.θ / p.η) :=
      (totalPop_sirFlowWith_le (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        hk_nn (le_max_right dt 0)).trans (max_le (hseq_nn k).2 (le_max_right _ _))
    rw [hxMinus_eq]
    cases jumpMark μ k with
    | none => exact hxMinus_pos
    | some u => exact jumpUpdate_mem_posOrthant3 hB_nn hBM hε_bd hxMinus_pos hxMinus_M u

/-- Global invariance of `nonnegOrthant3` and `totalPop ≤ max (totalPop x₀) (p.θ / p.η)` along
`sirJumpSol`. -/
theorem IsSimpleJumpMeasure.sirJumpSol_mem_nonnegOrthant3 [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {t : ℝ} (ht : 0 ≤ t) :
    sirJumpSol p ν ε μ x₀ t ∈ nonnegOrthant3 ∧
      totalPop (sirJumpSol p ν ε μ x₀ t) ≤ max (totalPop x₀) (p.θ / p.η) := by
  let n := jumpCount μ t.toNNReal
  have hn := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀ hbound μ n
  have hprev := prevJumpTime_le_of_jumpCount_eq hμ ht rfl
  have hdt : 0 ≤ t - prevJumpTime μ n := sub_nonneg.mpr hprev.2.1
  rw [sirJumpSol_def]
  change safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ n) (t - prevJumpTime μ n) ∈ _ ∧ _
  rw [safeFlow_eq hn.1 hdt]
  exact ⟨sirFlowWith_mem_nonnegOrthant3 (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
      hn.1 hdt,
    (totalPop_sirFlowWith_le (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
      hn.1 hdt).trans (max_le hn.2 (le_max_right _ _))⟩

/-- Global invariance of the open positive orthant `posOrthant3` along `sirJumpSol`. -/
theorem IsSimpleJumpMeasure.sirJumpSol_mem_posOrthant3 [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ posOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {t : ℝ} (ht : 0 ≤ t) :
    sirJumpSol p ν ε μ x₀ t ∈ posOrthant3 := by
  let n := jumpCount μ t.toNNReal
  have hn_pos := jumpStateSeq_mem_posOrthant3 hp ν hx₀ hbound μ n
  have hn_nn := posOrthant3_subset_nonnegOrthant3 hn_pos
  have hprev := prevJumpTime_le_of_jumpCount_eq hμ ht rfl
  have hdt : 0 ≤ t - prevJumpTime μ n := sub_nonneg.mpr hprev.2.1
  rw [sirJumpSol_def]
  change safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ n) (t - prevJumpTime μ n) ∈ _
  rw [safeFlow_eq hn_nn hdt]
  exact sirFlowWith_mem_posOrthant3 (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
    hn_pos hdt

/-- Exact closed-form total population `N(t) = θ / η + (N(0) - θ / η) * exp (-η t)` along
`sirJumpSol p ν ε μ x₀`. -/
theorem IsSimpleJumpMeasure.totalPop_sirJumpSol_eq [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {t : ℝ} (ht : 0 ≤ t) :
    totalPop (sirJumpSol p ν ε μ x₀ t) =
      p.θ / p.η + (totalPop x₀ - p.θ / p.η) * Real.exp (-p.η * t) := by
  have hseq := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀ hbound μ
  have hseq_pop (k : ℕ) (hk : k = 0 ∨ jumpTimeNN μ (k - 1) < ∞) :
      totalPop (jumpStateSeq p ν ε x₀ μ k) =
        p.θ / p.η + (totalPop x₀ - p.θ / p.η) * Real.exp (-p.η * prevJumpTime μ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_fin : jumpTimeNN μ k < ∞ := by
        rcases hk with h0 | hfin
        · cases h0
        · simpa using hfin
      have hk_prev : k = 0 ∨ jumpTimeNN μ (k - 1) < ∞ := by
        cases k with
        | zero => exact Or.inl rfl
        | succ m => exact Or.inr ((hμ.jumpTimeNN_strictMono hk_fin).trans hk_fin)
      have ihk := ih hk_prev
      have hlt := prevJumpTime_lt_jumpTime hμ hk_fin
      have hdt : 0 ≤ jumpTime μ k - prevJumpTime μ k := sub_nonneg.mpr hlt.le
      rw [jumpStateSeq_succ, safeFlow_eq (hseq k).1 hdt]
      have hupd :
          ∀ x, totalPop ((jumpMark μ k).elim x (fun u ↦ jumpUpdate ε u x)) = totalPop x := by
        intro x
        cases jumpMark μ k with
        | none => rfl
        | some u => exact totalPop_jumpUpdate ε u x
      rw [hupd, totalPop_sirFlowWith_eq (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        (hseq k).1 hdt, ihk, prevJumpTime_succ]
      have hexp : Real.exp (-p.η * prevJumpTime μ k) *
          Real.exp (-p.η * (jumpTime μ k - prevJumpTime μ k)) =
          Real.exp (-p.η * jumpTime μ k) := by
        rw [← Real.exp_add]; congr 1; ring
      have hre : p.θ / p.η + (totalPop x₀ - p.θ / p.η) * Real.exp (-p.η * prevJumpTime μ k) -
          p.θ / p.η = (totalPop x₀ - p.θ / p.η) * Real.exp (-p.η * prevJumpTime μ k) := by ring
      rw [hre, mul_assoc, hexp]
  let n := jumpCount μ t.toNNReal
  have hprev := prevJumpTime_le_of_jumpCount_eq hμ ht rfl
  have hdt : 0 ≤ t - prevJumpTime μ n := sub_nonneg.mpr hprev.2.1
  rw [sirJumpSol_def]
  change totalPop (safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ n)
    (t - prevJumpTime μ n)) = _
  rw [safeFlow_eq (hseq n).1 hdt,
    totalPop_sirFlowWith_eq (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
      (hseq n).1 hdt, hseq_pop n hprev.2.2.2]
  have hexp : Real.exp (-p.η * prevJumpTime μ n) * Real.exp (-p.η * (t - prevJumpTime μ n)) =
      Real.exp (-p.η * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    p.θ / p.η + (p.θ / p.η + (totalPop x₀ - p.θ / p.η) * Real.exp (-p.η * prevJumpTime μ n) -
        p.θ / p.η) * Real.exp (-p.η * (t - prevJumpTime μ n))
      = p.θ / p.η + (totalPop x₀ - p.θ / p.η) *
          (Real.exp (-p.η * prevJumpTime μ n) * Real.exp (-p.η * (t - prevJumpTime μ n))) := by
          ring
    _ = p.θ / p.η + (totalPop x₀ - p.θ / p.η) * Real.exp (-p.η * t) := by rw [hexp]

private lemma jumpCount_eq_on_interval {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {k : ℕ} (hk_prev : k = 0 ∨ jumpTimeNN μ (k - 1) < ∞) {r : ℝ}
    (hr_ge : prevJumpTime μ k ≤ r) (hr_lt : (r.toNNReal : ℝ≥0∞) < jumpTimeNN μ k) :
    jumpCount μ r.toNNReal = k := by
  have hr_nn : 0 ≤ r := by
    cases k with
    | zero => simpa using hr_ge
    | succ m => exact le_trans ENNReal.toReal_nonneg hr_ge
  rw [jumpCount_toNNReal_eq_iff hμ hr_nn]
  cases k with
  | zero => exact hr_lt
  | succ m =>
    have hm_fin : jumpTimeNN μ m < ∞ := by
      rcases hk_prev with h0 | hfin
      · cases h0
      · simpa using hfin
    refine ⟨?_, hr_lt⟩
    rw [prevJumpTime_succ, jumpTime_def] at hr_ge
    have hcoe : ((jumpTimeNN μ m).toNNReal : ℝ) ≤ (r.toNNReal : ℝ) := by
      rw [ENNReal.coe_toNNReal_eq_toReal, Real.coe_toNNReal r hr_nn]
      exact hr_ge
    have hnn : (jumpTimeNN μ m).toNNReal ≤ r.toNNReal := by exact_mod_cast hcoe
    rw [← ENNReal.coe_toNNReal hm_fin.ne]
    exact_mod_cast hnn

private lemma sirJumpSol_eq_sirFlowWith_on [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {k : ℕ} (hk_prev : k = 0 ∨ jumpTimeNN μ (k - 1) < ∞) {r : ℝ}
    (hr_ge : prevJumpTime μ k ≤ r) (hr_lt : jumpTimeNN μ k = ∞ ∨ r < jumpTime μ k) :
    sirJumpSol p ν ε μ x₀ r =
      sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k) (r - prevJumpTime μ k) := by
  have hr_nn : (r.toNNReal : ℝ≥0∞) < jumpTimeNN μ k := toNNReal_lt_jumpTimeNN_of_lt hμ hr_lt
  have hcnt := jumpCount_eq_on_interval hμ hk_prev hr_ge hr_nn
  have hseq := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀ hbound μ k
  rw [sirJumpSol_def]
  change safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ (jumpCount μ r.toNNReal))
    (r - prevJumpTime μ (jumpCount μ r.toNNReal)) = _
  rw [hcnt, safeFlow_eq hseq.1 (sub_nonneg.mpr hr_ge)]

private lemma find_interval_of_pos {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {s : ℝ} (hs : 0 < s) :
    ∃ k : ℕ, (k = 0 ∨ jumpTimeNN μ (k - 1) < ∞) ∧
      prevJumpTime μ k < s ∧ (s.toNNReal : ℝ≥0∞) ≤ jumpTimeNN μ k := by
  classical
  have hex : ∃ k : ℕ, (s.toNNReal : ℝ≥0∞) ≤ jumpTimeNN μ k := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hμ.tendsto_jumpTimeNN_top.eventually
      (Ici_mem_nhds (by simp : (s.toNNReal : ℝ≥0∞) < ∞)))
    exact ⟨k, hk k le_rfl⟩
  let k := Nat.find hex
  have hk_ge : (s.toNNReal : ℝ≥0∞) ≤ jumpTimeNN μ k := Nat.find_spec hex
  cases hk_eq : k with
  | zero =>
    refine ⟨0, Or.inl rfl, ?_, hk_eq ▸ hk_ge⟩
    simpa using hs
  | succ m =>
    have hm_lt : jumpTimeNN μ m < (s.toNNReal : ℝ≥0∞) :=
      lt_of_not_ge (Nat.find_min hex (by omega : m < k))
    have hm_fin : jumpTimeNN μ m < ∞ := hm_lt.trans (ENNReal.coe_lt_top)
    have hprev_lt : prevJumpTime μ (m + 1) < s := by
      rw [prevJumpTime_succ, jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal,
        ← Real.coe_toNNReal s hs.le]
      have hnn : (jumpTimeNN μ m).toNNReal < s.toNNReal := by
        rw [← ENNReal.coe_toNNReal hm_fin.ne] at hm_lt
        exact_mod_cast hm_lt
      exact_mod_cast hnn
    exact ⟨m + 1, Or.inr (by simpa using hm_fin), hprev_lt, hk_eq ▸ hk_ge⟩

private lemma continuousAt_shifted_sirFlowWith {p : SIRParams} (hp : p.IsNonneg) (ξEff : ℝ)
    {y : Fin 3 → ℝ} (hy : y ∈ nonnegOrthant3) {a s : ℝ} (has : a < s) :
    ContinuousAt (fun r ↦ sirFlowWith p ξEff y (r - a)) s :=
  (continuousOn_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hy |>.comp
    (continuousOn_id.sub continuousOn_const) fun _ hr ↦ sub_nonneg.mpr hr).continuousAt
    (Ici_mem_nhds has)

/-- Left limit of `sirJumpSol p ν ε μ x₀` exists at every `s > 0`. -/
theorem IsSimpleJumpMeasure.tendsto_sirJumpSol_nhdsLT [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {s : ℝ} (hs : 0 < s) :
    ∃ l, Tendsto (sirJumpSol p ν ε μ x₀) (𝓝[<] s) (𝓝 l) := by
  obtain ⟨k, hk_prev, hprev_lt, hs_le⟩ := find_interval_of_pos hμ hs
  have hk_seq := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀ hbound μ k
  refine ⟨sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k) (s - prevJumpTime μ k), ?_⟩
  have hcont_at := continuousAt_shifted_sirFlowWith hp (effRate p ν ε) hk_seq.1 hprev_lt
  refine (hcont_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hprev_lt] with r hr
  have hr_lt : jumpTimeNN μ k = ∞ ∨ r < jumpTime μ k := by
    by_cases hinf : jumpTimeNN μ k = ∞
    · exact Or.inl hinf
    · refine Or.inr (hr.2.trans_le ?_)
      rw [jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal, ← Real.coe_toNNReal s hs.le]
      have hnn : s.toNNReal ≤ (jumpTimeNN μ k).toNNReal := by
        rw [← ENNReal.coe_toNNReal hinf] at hs_le
        exact_mod_cast hs_le
      exact_mod_cast hnn
  exact (sirJumpSol_eq_sirFlowWith_on hp ν hx₀ hbound hμ hk_prev hr.1.le hr_lt).symm

/-- Exact left limit and post-jump value of `sirJumpSol` at the `k`-th finite jump time. -/
theorem IsSimpleJumpMeasure.leftLim_sirJumpSol_jumpTime [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {k : ℕ}
    (hk : jumpTimeNN μ k < ∞) :
    Function.leftLim (sirJumpSol p ν ε μ x₀) (jumpTime μ k) =
      sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k)
        (jumpTime μ k - prevJumpTime μ k) ∧
      sirJumpSol p ν ε μ x₀ (jumpTime μ k) = jumpStateSeq p ν ε x₀ μ (k + 1) := by
  have hk_prev : k = 0 ∨ jumpTimeNN μ (k - 1) < ∞ := by
    cases k with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ((hμ.jumpTimeNN_strictMono hk).trans hk)
  have hprev_lt := prevJumpTime_lt_jumpTime hμ hk
  have hk_seq := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀ hbound μ k
  have hk1_seq := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀ hbound μ (k + 1)
  have htend : Tendsto (sirJumpSol p ν ε μ x₀) (𝓝[<] (jumpTime μ k))
      (𝓝 (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ k)
        (jumpTime μ k - prevJumpTime μ k))) := by
    have hcont_at := continuousAt_shifted_sirFlowWith hp (effRate p ν ε) hk_seq.1 hprev_lt
    refine (hcont_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hprev_lt] with r hr
    exact (sirJumpSol_eq_sirFlowWith_on hp ν hx₀ hbound hμ hk_prev hr.1.le (Or.inr hr.2)).symm
  refine ⟨leftLim_eq_of_tendsto htend, ?_⟩
  have hjt_nn : (jumpTime μ k).toNNReal = (jumpTimeNN μ k).toNNReal := by
    rw [jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal, Real.toNNReal_coe]
  have hcnt_eq : jumpCount μ (jumpTime μ k).toNNReal = k + 1 := by
    rw [hjt_nn]
    have hIic := (hμ.map_fst_Iio_jumpTimeNN hk).2.2
    have hce := hμ.jumpCount_eq_self (jumpTimeNN μ k).toNNReal
    rw [hIic] at hce
    exact_mod_cast hce
  rw [sirJumpSol_def]
  change safeFlow p (effRate p ν ε)
      (jumpStateSeq p ν ε x₀ μ (jumpCount μ (jumpTime μ k).toNNReal))
      (jumpTime μ k - prevJumpTime μ (jumpCount μ (jumpTime μ k).toNNReal)) = _
  rw [hcnt_eq, prevJumpTime_succ, sub_self, safeFlow_eq hk1_seq.1 le_rfl, sirFlowWith_zero]

/-- Almost-everywhere continuity of `sirJumpSol` on `(0, ∞)`. -/
theorem IsSimpleJumpMeasure.ae_continuousAt_sirJumpSol [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) :
    ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ContinuousAt (sirJumpSol p ν ε μ x₀) s := by
  let J : Set ℝ := Set.range (jumpTime μ)
  have hJ0 : volume J = 0 := (Set.countable_range _).measure_zero volume
  have hae : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ∉ J :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hJ0)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with s hsJ hs_pos
  obtain ⟨k, hk_prev, hprev_lt, hs_le⟩ := find_interval_of_pos hμ hs_pos
  have hk_seq := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀ hbound μ k
  have hs_lt : jumpTimeNN μ k = ∞ ∨ s < jumpTime μ k := by
    by_cases hinf : jumpTimeNN μ k = ∞
    · exact Or.inl hinf
    · refine Or.inr (lt_of_le_of_ne ?_ fun heq ↦ hsJ ⟨k, heq.symm⟩)
      rw [jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal, ← Real.coe_toNNReal s hs_pos.le]
      have hnn : s.toNNReal ≤ (jumpTimeNN μ k).toNNReal := by
        rw [← ENNReal.coe_toNNReal hinf] at hs_le
        exact_mod_cast hs_le
      exact_mod_cast hnn
  let b : ℝ := if jumpTimeNN μ k = ∞ then s + 1 else jumpTime μ k
  have hb_gt : s < b := by
    dsimp only [b]
    split_ifs with hinf
    · exact lt_add_one s
    · exact hs_lt.resolve_left hinf
  have hcont_at := continuousAt_shifted_sirFlowWith hp (effRate p ν ε) hk_seq.1 hprev_lt
  refine hcont_at.congr ?_
  filter_upwards [Ioo_mem_nhds hprev_lt hb_gt] with r hr
  have hr_lt : jumpTimeNN μ k = ∞ ∨ r < jumpTime μ k := by
    by_cases hinf : jumpTimeNN μ k = ∞
    · exact Or.inl hinf
    · refine Or.inr (hr.2.trans_eq ?_)
      simp [b, hinf]
  exact (sirJumpSol_eq_sirFlowWith_on hp ν hx₀ hbound hμ hk_prev hr.1.le hr_lt).symm

private lemma integrable_of_hasJumpPositivityBound {ε : Z → ℝ} {M : ℝ}
    {ν : Measure Z} [IsFiniteMeasure ν] (hbound : HasJumpPositivityBound ε M) :
    Integrable ε ν := by
  obtain ⟨hε, B, _, _, hε_bd⟩ := hbound
  exact Integrable.of_bound hε.aestronglyMeasurable B
    (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hε_bd u)

private lemma continuousOn_interval_piecewise_integrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {g : (Fin 3 → ℝ) → E} (hg : ContinuousOn g nonnegOrthant3) :
    ∀ (n : ℕ) (t : ℝ), 0 ≤ t → jumpCount μ t.toNNReal = n →
      IntervalIntegrable (fun s ↦ g (sirJumpSol p ν ε μ x₀ s)) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, g (sirJumpSol p ν ε μ x₀ s) =
        (∑ j ∈ Finset.range n, ∫ s in (prevJumpTime μ j)..(jumpTime μ j),
          g (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
            (s - prevJumpTime μ j))) +
        ∫ s in (prevJumpTime μ n)..t,
          g (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ n)
            (s - prevJumpTime μ n)) := by
  have hseq := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀ hbound μ
  have hpiece {j : ℕ} (hj_prev : j = 0 ∨ jumpTimeNN μ (j - 1) < ∞) {a b : ℝ}
      (ha : a = prevJumpTime μ j) (hab : a ≤ b)
      (hb_lt : jumpTimeNN μ j = ∞ ∨ b ≤ jumpTime μ j) :
      IntervalIntegrable (fun s ↦ g (sirJumpSol p ν ε μ x₀ s)) volume a b ∧
      ∫ s in a..b, g (sirJumpSol p ν ε μ x₀ s) =
        ∫ s in a..b, g (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
          (s - prevJumpTime μ j)) := by
    subst ha
    have hcont_g : ContinuousOn (fun s ↦ g (sirFlowWith p (effRate p ν ε)
        (jumpStateSeq p ν ε x₀ μ j) (s - prevJumpTime μ j))) (Icc (prevJumpTime μ j) b) := by
      refine hg.comp ((continuousOn_sirFlowWith (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1
        hp.2.2.2.2 (hseq j).1).comp (continuousOn_id.sub continuousOn_const)
        fun s hs ↦ sub_nonneg.mpr hs.1)
        fun s hs ↦ sirFlowWith_mem_nonnegOrthant3 (effRate p ν ε) hp.1 hp.2.2.1 hp.2.2.2.1
          hp.2.2.2.2 (hseq j).1 (sub_nonneg.mpr hs.1)
    have hint_f : IntervalIntegrable (fun s ↦ g (sirFlowWith p (effRate p ν ε)
        (jumpStateSeq p ν ε x₀ μ j) (s - prevJumpTime μ j))) volume (prevJumpTime μ j) b :=
      hcont_g.intervalIntegrable_of_Icc hab
    have hae : ∀ᵐ s ∂volume, s ∈ Ioc (prevJumpTime μ j) b →
        g (sirJumpSol p ν ε μ x₀ s) =
          g (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
            (s - prevJumpTime μ j)) := by
      have hne : ∀ᵐ s ∂volume, s ≠ b := compl_mem_ae_iff.mpr (measure_singleton b)
      filter_upwards [hne] with s hsb hs_mem
      have hs_lt : jumpTimeNN μ j = ∞ ∨ s < jumpTime μ j := by
        rcases hb_lt with hinf | hle
        · exact Or.inl hinf
        · exact Or.inr ((lt_of_le_of_ne hs_mem.2 hsb).trans_le hle)
      rw [sirJumpSol_eq_sirFlowWith_on hp ν hx₀ hbound hμ hj_prev hs_mem.1.le hs_lt]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint_f ⊢
    refine ⟨hint_f.congr_fun_ae ((ae_restrict_iff' measurableSet_Ioc).mpr (hae.mono fun _ h hs ↦
        (h hs).symm)), ?_⟩
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_ae measurableSet_Ioc hae
  have hleft_sum : ∀ k : ℕ, jumpTimeNN μ k < ∞ →
      IntervalIntegrable (fun s ↦ g (sirJumpSol p ν ε μ x₀ s)) volume 0 (jumpTime μ k) ∧
      ∫ s in (0 : ℝ)..(jumpTime μ k), g (sirJumpSol p ν ε μ x₀ s) =
        ∑ j ∈ Finset.range (k + 1), ∫ s in (prevJumpTime μ j)..(jumpTime μ j),
          g (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
            (s - prevJumpTime μ j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hp0 := hpiece (j := 0) (Or.inl rfl) (prevJumpTime_zero μ).symm ENNReal.toReal_nonneg
        (Or.inr le_rfl)
      rw [Finset.sum_range_one, prevJumpTime_zero]
      exact hp0
    | succ j ihj =>
      intro hj1
      have hj0 : jumpTimeNN μ j < ∞ := (hμ.jumpTimeNN_strictMono hj1).trans hj1
      have ih' := ihj hj0
      have hlt := prevJumpTime_lt_jumpTime hμ hj1
      have hpj := hpiece (j := j + 1) (Or.inr hj0) rfl hlt.le (Or.inr le_rfl)
      have hih_eq := ih'.2
      have hpj_eq := hpj.2
      refine ⟨ih'.1.trans hpj.1, ?_⟩
      calc
        ∫ s in (0 : ℝ)..(jumpTime μ (j + 1)), g (sirJumpSol p ν ε μ x₀ s)
          = (∫ s in (0 : ℝ)..(jumpTime μ j), g (sirJumpSol p ν ε μ x₀ s)) +
              ∫ s in (prevJumpTime μ (j + 1))..(jumpTime μ (j + 1)),
                g (sirJumpSol p ν ε μ x₀ s) :=
            (intervalIntegral.integral_add_adjacent_intervals ih'.1 hpj.1).symm
        _ = (∑ x ∈ Finset.range (j + 1), ∫ s in (prevJumpTime μ x)..(jumpTime μ x),
              g (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ x)
                (s - prevJumpTime μ x))) +
            ∫ s in (prevJumpTime μ (j + 1))..(jumpTime μ (j + 1)),
              g (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ (j + 1))
                (s - prevJumpTime μ (j + 1))) := by rw [hpj_eq, hih_eq]
        _ = _ := (Finset.sum_range_succ (fun x ↦ ∫ s in (prevJumpTime μ x)..(jumpTime μ x),
              g (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ x)
                (s - prevJumpTime μ x))) (j + 1)).symm
  intro n
  cases n with
  | zero =>
    intro t ht hn
    rw [jumpCount_toNNReal_eq_iff hμ ht] at hn
    have hb_lt : jumpTimeNN μ 0 = ∞ ∨ t ≤ jumpTime μ 0 := by
      by_cases hinf : jumpTimeNN μ 0 = ∞
      · exact Or.inl hinf
      · refine Or.inr ?_
        rw [jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal, ← Real.coe_toNNReal t ht]
        have hnn : t.toNNReal ≤ (jumpTimeNN μ 0).toNNReal := by
          rw [← ENNReal.coe_toNNReal hinf] at hn
          exact_mod_cast hn.le
        exact_mod_cast hnn
    have hp0 := hpiece (j := 0) (Or.inl rfl) (prevJumpTime_zero μ).symm ht hb_lt
    simpa [prevJumpTime_zero] using hp0
  | succ m =>
    intro t ht hm
    have hprev := prevJumpTime_le_of_jumpCount_eq hμ ht hm
    have hm_fin : jumpTimeNN μ m < ∞ := by simpa using hprev.2.2.2
    have hl := hleft_sum m hm_fin
    have htm_lt : jumpTimeNN μ (m + 1) = ∞ ∨ t ≤ jumpTime μ (m + 1) := by
      by_cases hinf : jumpTimeNN μ (m + 1) = ∞
      · exact Or.inl hinf
      · refine Or.inr ?_
        rw [jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal, ← Real.coe_toNNReal t ht]
        have hnn : t.toNNReal ≤ (jumpTimeNN μ (m + 1)).toNNReal := by
          rw [← ENNReal.coe_toNNReal hinf] at hprev
          exact_mod_cast hprev.2.2.1.le
        exact_mod_cast hnn
    have hr := hpiece (j := m + 1) (Or.inr hm_fin) rfl hprev.2.1 htm_lt
    have hr_eq := hr.2
    rw [prevJumpTime_succ] at hr hr_eq
    refine ⟨hl.1.trans hr.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hl.1 hr.1, hl.2, hr_eq,
      prevJumpTime_succ]

private lemma intervalIntegral_sirFieldWith_piece
    {p : SIRParams} (hp : p.IsNonneg) (ξEff : ℝ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3) {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, sirFieldWith p ξEff (sirFlowWith p ξEff x₀ (s - a)) =
      sirFlowWith p ξEff x₀ (b - a) - x₀ := by
  have hcont : ContinuousOn (fun s ↦ sirFlowWith p ξEff x₀ (s - a)) (Icc a b) :=
    (continuousOn_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hx₀).comp
      (continuousOn_id.sub continuousOn_const) fun s hs ↦ sub_nonneg.mpr hs.1
  have hcont_f : ContinuousOn (fun s ↦ sirFieldWith p ξEff (sirFlowWith p ξEff x₀ (s - a)))
      (Icc a b) :=
    ((contDiff_sirFieldWith p ξEff).continuous.continuousOn).comp hcont fun _ _ ↦ Set.mem_univ _
  have hderiv : ∀ s ∈ Ioo a b, HasDerivWithinAt (fun r ↦ sirFlowWith p ξEff x₀ (r - a))
      (sirFieldWith p ξEff (sirFlowWith p ξEff x₀ (s - a))) (Ioi s) s := by
    intro s hs
    have hd := hasDerivAt_sirFlowWith ξEff hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hx₀
      (sub_nonneg.mpr hs.1.le)
    have hcomp : HasDerivAt (fun r ↦ r - a) 1 s := (hasDerivAt_id s).sub_const a
    exact ((HasDerivAt.scomp s hd hcomp).congr_deriv (one_smul _ _)).hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (by simpa [uIcc_of_le hab] using hcont)
    (by simpa [min_eq_left hab, max_eq_right hab] using hderiv)
    (hcont_f.intervalIntegrable_of_Icc hab)
  simpa [sub_self, sirFlowWith_zero] using hftc

/-- `sirJumpSol p ν ε μ x₀` solves the pathwise compensated Poisson integral equations
`IsJumpSIRSIntegralSol p ν ε μ x₀` (`\label{CV-stoch}`) for every simple jump measure `μ`. -/
theorem IsSimpleJumpMeasure.isJumpSIRSIntegralSol_sirJumpSol [StandardBorelSpace Z]
    {p : SIRParams} (hp : p.IsNonneg) (ν : Measure Z) [IsFiniteMeasure ν] {ε : Z → ℝ}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant3)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) :
    IsJumpSIRSIntegralSol p ν ε μ x₀ (sirJumpSol p ν ε μ x₀) := by
  have hε_int : Integrable ε ν := integrable_of_hasJumpPositivityBound hbound
  have hseq := jumpStateSeq_mem_nonnegOrthant3 hp ν hx₀ hbound μ
  let X := sirJumpSol p ν ε μ x₀
  have hX0 : X 0 = x₀ := sirJumpSol_zero ν ε hμ x₀
  have hX_left : ∀ s > (0 : ℝ), ∃ l, Tendsto X (𝓝[<] s) (𝓝 l) :=
    fun s hs ↦ hμ.tendsto_sirJumpSol_nhdsLT hp ν hx₀ hbound hs
  have hcont_field : Continuous (sirField p) := (contDiff_sirField p).continuous
  have hcont_fieldEff : Continuous (sirFieldWith p (effRate p ν ε)) :=
    (contDiff_sirFieldWith p (effRate p ν ε)).continuous
  have hcont_drift : Continuous (fun x : Fin 3 → ℝ ↦ ∫ u, ε u * x 0 * x 1 ∂ν) := by
    have heq : (fun x : Fin 3 → ℝ ↦ ∫ u, ε u * x 0 * x 1 ∂ν) =
        fun x ↦ (∫ u, ε u ∂ν) * x 0 * x 1 := by
      funext x
      have hrew : (fun u ↦ ε u * x 0 * x 1) = fun u ↦ ε u * (x 0 * x 1) := by
        funext u; ring
      rw [hrew, integral_mul_const]
      ring
    rw [heq]
    exact ((continuous_const.mul (continuous_apply 0)).mul (continuous_apply 1))
  have hX_int1 : ∀ t ≥ (0 : ℝ), IntervalIntegrable (fun s ↦ sirField p (X s)) volume 0 t :=
    fun t ht ↦ (continuousOn_interval_piecewise_integrable hp ν hx₀ hbound hμ
      hcont_field.continuousOn (jumpCount μ t.toNNReal) t ht rfl).1
  have hX_int2 : ∀ t ≥ (0 : ℝ),
      IntervalIntegrable (fun s ↦ ∫ u, ε u * X s 0 * X s 1 ∂ν) volume 0 t :=
    fun t ht ↦ (continuousOn_interval_piecewise_integrable hp ν hx₀ hbound hμ
      hcont_drift.continuousOn (jumpCount μ t.toNNReal) t ht rfl).1
  have hX_int3 : ∀ t ≥ (0 : ℝ), IntegrableOn
      (fun q : ℝ≥0 × Z ↦
        ε q.2 * Function.leftLim (fun s ↦ X s 0) (q.1 : ℝ) *
          Function.leftLim (fun s ↦ X s 1) (q.1 : ℝ))
      (Ioc (0 : ℝ≥0) t.toNNReal ×ˢ Set.univ) μ :=
    fun t _ ↦ (hμ.integral_Ioc_eq_finset_sum t.toNNReal _).1
  refine ⟨hX0, hX_left, hX_int1, hX_int2, hX_int3, fun t ht ↦ ?_⟩
  let n := jumpCount μ t.toNNReal
  have hprev := prevJumpTime_le_of_jumpCount_eq hμ ht rfl
  have hEff := continuousOn_interval_piecewise_integrable hp ν hx₀ hbound hμ
    hcont_fieldEff.continuousOn n t ht rfl
  have hsum_eff : ∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s) =
      X t - x₀ - ∑ j ∈ Finset.range n,
        (jumpStateSeq p ν ε x₀ μ (j + 1) -
          sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
            (jumpTime μ j - prevJumpTime μ j)) := by
    rw [hEff.2]
    have hpiece_j (j : ℕ) (hj : j ∈ Finset.range n) :
        ∫ s in (prevJumpTime μ j)..(jumpTime μ j),
          sirFieldWith p (effRate p ν ε) (sirFlowWith p (effRate p ν ε)
            (jumpStateSeq p ν ε x₀ μ j) (s - prevJumpTime μ j)) =
          sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
            (jumpTime μ j - prevJumpTime μ j) - jumpStateSeq p ν ε x₀ μ j := by
      have hj_le : jumpTimeNN μ j ≤ t.toNNReal :=
        (hμ.jumpTimeNN_le_iff j t.toNNReal).mpr (Finset.mem_range.mp hj)
      have hj_fin : jumpTimeNN μ j < ∞ := hj_le.trans_lt (by simp)
      exact intervalIntegral_sirFieldWith_piece hp (effRate p ν ε) (hseq j).1
        (prevJumpTime_lt_jumpTime hμ hj_fin).le
    rw [Finset.sum_congr rfl hpiece_j,
      intervalIntegral_sirFieldWith_piece hp (effRate p ν ε) (hseq n).1 hprev.2.1]
    have hXt : X t = sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ n)
        (t - prevJumpTime μ n) := by
      dsimp only [X]
      rw [sirJumpSol_def]
      exact safeFlow_eq (hseq n).1 (sub_nonneg.mpr hprev.2.1)
    rw [← hXt]
    let A : Fin 3 → ℝ := ∑ j ∈ Finset.range n,
      (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
        (jumpTime μ j - prevJumpTime μ j) - jumpStateSeq p ν ε x₀ μ j)
    let B : Fin 3 → ℝ := ∑ j ∈ Finset.range n,
      (jumpStateSeq p ν ε x₀ μ (j + 1) -
        sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
          (jumpTime μ j - prevJumpTime μ j))
    have hsplit_sum : A + B = jumpStateSeq p ν ε x₀ μ n - x₀ := by
      dsimp only [A, B]
      rw [← Finset.sum_add_distrib]
      have hcongr : (∑ j ∈ Finset.range n,
          ((sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
              (jumpTime μ j - prevJumpTime μ j) - jumpStateSeq p ν ε x₀ μ j) +
            (jumpStateSeq p ν ε x₀ μ (j + 1) -
              sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
                (jumpTime μ j - prevJumpTime μ j)))) =
          ∑ j ∈ Finset.range n,
            (jumpStateSeq p ν ε x₀ μ (j + 1) - jumpStateSeq p ν ε x₀ μ j) :=
        Finset.sum_congr rfl fun j _ ↦ by abel
      rw [hcongr, Finset.sum_range_sub (fun j ↦ jumpStateSeq p ν ε x₀ μ j) n, jumpStateSeq_zero]
    change A + (X t - jumpStateSeq p ν ε x₀ μ n) = X t - x₀ - B
    ext i
    have hi := congrFun hsplit_sum i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  have hjump_eval :
      (∑ j ∈ Finset.range n,
        (jumpStateSeq p ν ε x₀ μ (j + 1) -
          sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
            (jumpTime μ j - prevJumpTime μ j))) =
      sirVec
        (-(∫ q in Ioc (0 : ℝ≥0) t.toNNReal ×ˢ Set.univ,
            ε q.2 * Function.leftLim (fun s ↦ X s 0) (q.1 : ℝ) *
              Function.leftLim (fun s ↦ X s 1) (q.1 : ℝ) ∂μ))
        (∫ q in Ioc (0 : ℝ≥0) t.toNNReal ×ˢ Set.univ,
            ε q.2 * Function.leftLim (fun s ↦ X s 0) (q.1 : ℝ) *
              Function.leftLim (fun s ↦ X s 1) (q.1 : ℝ) ∂μ)
        0 := by
    rw [(hμ.integral_Ioc_eq_finset_sum t.toNNReal _).2]
    have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
        jumpStateSeq p ν ε x₀ μ (j + 1) -
            sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
              (jumpTime μ j - prevJumpTime μ j) =
          sirVec
            (-Option.elim (jumpMark μ j) (0 : ℝ) (fun u ↦
              ε u * Function.leftLim (fun s ↦ X s 0) ((jumpTimeNN μ j).toNNReal : ℝ) *
                Function.leftLim (fun s ↦ X s 1) ((jumpTimeNN μ j).toNNReal : ℝ)))
            (Option.elim (jumpMark μ j) (0 : ℝ) (fun u ↦
              ε u * Function.leftLim (fun s ↦ X s 0) ((jumpTimeNN μ j).toNNReal : ℝ) *
                Function.leftLim (fun s ↦ X s 1) ((jumpTimeNN μ j).toNNReal : ℝ)))
            0 := by
      have hj_le : jumpTimeNN μ j ≤ t.toNNReal :=
        (hμ.jumpTimeNN_le_iff j t.toNNReal).mpr (Finset.mem_range.mp hj)
      have hj_fin : jumpTimeNN μ j < ∞ := hj_le.trans_lt (by simp)
      have hjt_pos : 0 < jumpTime μ j := by
        rw [jumpTime_def]; exact ENNReal.toReal_pos (hμ.jumpTimeNN_pos j).ne' hj_fin.ne
      have hlt := prevJumpTime_lt_jumpTime hμ hj_fin
      have hdt : 0 ≤ jumpTime μ j - prevJumpTime μ j := sub_nonneg.mpr hlt.le
      have hll := (hμ.leftLim_sirJumpSol_jumpTime hp ν hx₀ hbound hj_fin).1
      have hll0 : Function.leftLim (fun s ↦ X s 0) ((jumpTimeNN μ j).toNNReal : ℝ) =
          (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
            (jumpTime μ j - prevJumpTime μ j)) 0 := by
        rw [ENNReal.coe_toNNReal_eq_toReal, ← jumpTime_def]
        obtain ⟨l, hl⟩ := hX_left (jumpTime μ j) hjt_pos
        have hl' : Tendsto (fun s ↦ X s 0) (𝓝[<] (jumpTime μ j)) (𝓝 (l 0)) :=
          (continuous_apply 0).continuousAt.tendsto.comp hl
        rw [leftLim_eq_of_tendsto hl', ← hll, leftLim_eq_of_tendsto hl]
      have hll1 : Function.leftLim (fun s ↦ X s 1) ((jumpTimeNN μ j).toNNReal : ℝ) =
          (sirFlowWith p (effRate p ν ε) (jumpStateSeq p ν ε x₀ μ j)
            (jumpTime μ j - prevJumpTime μ j)) 1 := by
        rw [ENNReal.coe_toNNReal_eq_toReal, ← jumpTime_def]
        obtain ⟨l, hl⟩ := hX_left (jumpTime μ j) hjt_pos
        have hl' : Tendsto (fun s ↦ X s 1) (𝓝[<] (jumpTime μ j)) (𝓝 (l 1)) :=
          (continuous_apply 1).continuousAt.tendsto.comp hl
        rw [leftLim_eq_of_tendsto hl', ← hll, leftLim_eq_of_tendsto hl]
      rw [jumpStateSeq_succ, safeFlow_eq (hseq j).1 hdt]
      cases jumpMark μ j with
      | none =>
        ext i; fin_cases i <;> simp
      | some u =>
        ext i
        fin_cases i <;>
          simp [jumpUpdate_zero, jumpUpdate_one, jumpUpdate_two, hll0, hll1]
    rw [Finset.sum_congr rfl hterm]
    ext i
    have hsum_apply : ∀ (f : ℕ → Fin 3 → ℝ) (k : Fin 3),
        (∑ j ∈ Finset.range n, f j) k = ∑ j ∈ Finset.range n, f j k :=
      fun f k ↦ Finset.sum_apply k (Finset.range n) f
    rw [hsum_apply]
    fin_cases i
    · change (∑ j ∈ Finset.range n, -_) = _
      simp [n, Finset.sum_neg_distrib]
    · change (∑ j ∈ Finset.range n, _) = _
      simp [n]
    · simp
  have hproj (i : Fin 3) :
      (∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s)) i =
        ∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s) i := by
    let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i
    exact (proj.intervalIntegral_comp_comm hEff.1).symm
  have hint_0 : IntervalIntegrable (fun s ↦ sirField p (X s) 0) volume 0 t := by
    let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0
    have h0 := hX_int1 t ht
    exact ⟨proj.integrable_comp h0.1, proj.integrable_comp h0.2⟩
  have hint_1 : IntervalIntegrable (fun s ↦ sirField p (X s) 1) volume 0 t := by
    let proj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1
    have h1 := hX_int1 t ht
    exact ⟨proj.integrable_comp h1.1, proj.integrable_comp h1.2⟩
  have hint_drift := hX_int2 t ht
  have heff_0 : ∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s) 0 =
      (∫ s in (0 : ℝ)..t, sirField p (X s) 0) +
        ∫ s in (0 : ℝ)..t, ∫ u, ε u * X s 0 * X s 1 ∂ν := by
    rw [← intervalIntegral.integral_add hint_0 hint_drift]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hrew : ∫ u, ε u * X s 0 * X s 1 ∂ν = (∫ u, ε u ∂ν) * X s 0 * X s 1 := by
      have hr : (fun u ↦ ε u * X s 0 * X s 1) = fun u ↦ ε u * (X s 0 * X s 1) := by
        funext u; ring
      rw [hr, integral_mul_const]; ring
    simp only [sirFieldWith_zero, sirField_zero, effRate_def, hrew]
    ring
  have heff_1 : ∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s) 1 =
      (∫ s in (0 : ℝ)..t, sirField p (X s) 1) -
        ∫ s in (0 : ℝ)..t, ∫ u, ε u * X s 0 * X s 1 ∂ν := by
    rw [← intervalIntegral.integral_sub hint_1 hint_drift]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hrew : ∫ u, ε u * X s 0 * X s 1 ∂ν = (∫ u, ε u ∂ν) * X s 0 * X s 1 := by
      have hr : (fun u ↦ ε u * X s 0 * X s 1) = fun u ↦ ε u * (X s 0 * X s 1) := by
        funext u; ring
      rw [hr, integral_mul_const]; ring
    simp only [sirFieldWith_one, sirField_one, effRate_def, hrew]
    ring
  have heff_2 : ∫ s in (0 : ℝ)..t, sirFieldWith p (effRate p ν ε) (X s) 2 =
      ∫ s in (0 : ℝ)..t, sirField p (X s) 2 := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [sirFieldWith_two, sirField_two]
  have hc0 := congrFun hsum_eff 0
  have hc1 := congrFun hsum_eff 1
  have hc2 := congrFun hsum_eff 2
  rw [hproj 0, heff_0, Pi.sub_apply, Pi.sub_apply, hjump_eval, sirVec_zero] at hc0
  rw [hproj 1, heff_1, Pi.sub_apply, Pi.sub_apply, hjump_eval, sirVec_one] at hc1
  rw [hproj 2, heff_2, Pi.sub_apply, Pi.sub_apply, hjump_eval, sirVec_two] at hc2
  dsimp only
  refine ⟨by linarith, by linarith, by linarith⟩

end PathwiseTheory

end Papers.arxiv_2112_14876
