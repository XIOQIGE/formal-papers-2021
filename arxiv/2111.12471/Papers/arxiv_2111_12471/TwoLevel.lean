module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichi Kosugi, Yusuke Nishiya, Hirofumi
   Nishi, Yu-ichiro Matsushita, "Probabilistic imaginary-time evolution by using forward and
   backward real-time evolution with a single ancilla: first-quantized eigensolver of quantum
   chemistry for ground states", arXiv:2111.12471, https://arxiv.org/abs/2111.12471. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2111_12471.ExactPITE
public import Papers.arxiv_2111_12471.ApproxPITE
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Level System Analysis: Exact and Approximate PITE Circuits

This module formalizes Section 3.1 (`sec:applications:two_level`, lines 1100–1361) of Kosugi,
Nishiya, Nishi, and Matsushita, `arXiv:2111.12471`, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2111_12471.twoLevelH`: Diagonal two-level Hamiltonian
  `ε_gs |0⟩⟨0| + ε_ex |1⟩⟨1|` on `Bool`.
* `Papers.arxiv_2111_12471.twoLevelState`: Parameterized real two-level state
  `|ψ(φ)⟩ = cos φ |0⟩ + sin φ |1⟩`.
* `Papers.arxiv_2111_12471.thetaTwoLevel`, `thetaBar`, `deltaTheta`: Spectral angles
  `θ_λ`, average `θ̄ = (θ_ex + θ_gs) / 2`, and difference `Δθ = θ_ex - θ_gs`.
* `Papers.arxiv_2111_12471.twoLevelDecayExact`, `twoLevelWeightExact`, `twoLevelProbExact`:
  Exact-circuit decay factor `α = exp(-Δε Δτ)`, relative weight `w_k = α^{2k} w₀`, and Eq. (12)
  success probability `p_k`.
* `Papers.arxiv_2111_12471.gammaTwoLevel`, `twoLevelProbApprox`, `twoLevelDecayApprox`,
  `twoLevelWeightApprox`: Approximate-circuit amplitudes `γ_λ`, Eq. (13) success probability
  `p_k^{(1)}`, and decay factor `α' = γ_ex / γ_gs`.

## Main results

* `twoLevel_exp_thetaOp_eq_rz`: Repaired identity `e^{±iκΘ} = e^{±iκθ̄} R_z(±κΔθ)` (lines
  1155–1160) with explicit sign `±` inside `R_z`.
* `twoLevel_exp_neg_rz_counterexample`: Concrete counterexample showing the omitted minus sign
  inside `R_z(κ Δθ)` on the `-` branch of `main.tex:1156–1160`.
* `twoLevel_exact_successProb`, `twoLevel_exact_nextState`, `twoLevel_exact_weight_step`,
  `twoLevel_exact_prob_strictMono`, `twoLevel_exact_prob_tendsto`,
  `twoLevel_exact_cumulativeProb`: Eqs. (11)–(12), weight recurrence, strict monotonicity
  `p_k < p_{k+1}`, saturation `p_k → p_∞ = m₀² e^{-2 ε_gs Δτ}`, and cumulative probability
  `P_k = ∏_{j=0}^k p_j`.
* `twoLevel_rteOp_eq_rz`, `twoLevel_approx_branchZero`, `twoLevel_approx_successProb`,
  `twoLevel_approx_nextState`: Approximate-circuit `R_z` factorization, Eq. (13), and
  normalized post-measurement state.
* `twoLevel_approx_nSteps_tendsto`: Exact small-`Δτ` step-count limit
  `lim_{Δτ → 0} Δτ · ln(δ/w₀) / (2 ln α'(Δτ)) = -ln(δ/w₀) / (2 Δε)` (independent of `m₀`).
* `twoLevel_approx_nSteps_coeff_counterexample`: Concrete counterexample at `m₀ = 4/5` showing
  the omitted `(1 - tan θ₀)` denominator in `main.tex:1311–1318` (`(1 + tan θ₀) / s₁ = 6/7 ≠ 1`).
-/

public section

noncomputable section

open Complex Matrix Cslib.Quantum Filter
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2111_12471

/-! ### Two-level Hamiltonian and mixing-angle states -/

/-- Two-level diagonal Hamiltonian `H = ε_gs |0⟩⟨0| + ε_ex |1⟩⟨1|` (lines 1100–1106). -/
def twoLevelH (εgs εex : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then (εex : ℂ) else (εgs : ℂ)

/-- Real two-level state `|ψ(φ)⟩ = cos φ |0⟩ + sin φ |1⟩` (line 1108). -/
def twoLevelState (φ : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b ↦ if b then (Real.sin φ : ℂ) else (Real.cos φ : ℂ)

/-- `twoLevelH εgs εex` is Hermitian. -/
theorem twoLevelH_isHermitian (εgs εex : ℝ) : (twoLevelH εgs εex).IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [twoLevelH]

/-- `twoLevelState φ` has unit norm for all `φ : ℝ`. -/
theorem norm_twoLevelState (φ : ℝ) : ‖twoLevelState φ‖ = 1 := by
  have hsq : ‖twoLevelState φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    simp only [twoLevelState, WithLp.ofLp_toLp, ite_true, Bool.false_eq_true, ite_false,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq φ]
  have hnn : 0 ≤ ‖twoLevelState φ‖ := norm_nonneg _
  nlinarith

/-- Explicit diagonal form of `iteOp (twoLevelH εgs εex) m₀ Δτ`. -/
theorem twoLevel_iteOp_eq (εgs εex m₀ Δτ : ℝ) :
    iteOp (twoLevelH εgs εex) m₀ Δτ =
      Matrix.diagonal fun b ↦
        if b then ((m₀ * Real.exp (-(εex * Δτ)) : ℝ) : ℂ)
        else ((m₀ * Real.exp (-(εgs * Δτ)) : ℝ) : ℂ) := by
  rw [iteOp_eq]
  have harg : -(Δτ • twoLevelH εgs εex) =
      Matrix.diagonal fun b ↦
        if b then ((-(εex * Δτ) : ℝ) : ℂ) else ((-(εgs * Δτ) : ℝ) : ℂ) := by
    ext a b
    cases a <;> cases b <;> simp [twoLevelH, Complex.real_smul, mul_comm]
  rw [harg, Matrix.exp_diagonal]
  ext a b
  cases a <;> cases b <;>
    simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp, Complex.ofReal_mul]

/-- Action of `M` on `|ψ(φ)⟩`:
`M |ψ(φ)⟩ = m₀ (e^{-ε_gs Δτ} cos φ |0⟩ + e^{-ε_ex Δτ} sin φ |1⟩)` (lines 1110–1121). -/
theorem twoLevel_iteOp_mulVec (εgs εex m₀ Δτ φ : ℝ) :
    iteOp (twoLevelH εgs εex) m₀ Δτ *ᵥ (twoLevelState φ).ofLp =
      fun b ↦
        if b then ((m₀ * Real.exp (-(εex * Δτ)) * Real.sin φ : ℝ) : ℂ)
        else ((m₀ * Real.exp (-(εgs * Δτ)) * Real.cos φ : ℝ) : ℂ) := by
  rw [twoLevel_iteOp_eq]
  ext b
  cases b <;> simp [Matrix.mulVec_diagonal, twoLevelState, Complex.ofReal_mul]

/-! ### Section 3.1.1: Exact circuit for the two-level system -/

/-- Eigenvalue angle `θ_λ = arccos ((m₀ e^{-ε_λ Δτ} + √(1 - m₀² e^{-2 ε_λ Δτ})) / √2)`
(lines 1131–1141). -/
def thetaTwoLevel (m₀ ε Δτ : ℝ) : ℝ :=
  thetaScalar (m₀ * Real.exp (-(ε * Δτ)))

/-- Average angle `θ̄ = (θ_ex + θ_gs) / 2` (lines 1164–1167). -/
def thetaBar (m₀ εgs εex Δτ : ℝ) : ℝ :=
  (thetaTwoLevel m₀ εex Δτ + thetaTwoLevel m₀ εgs Δτ) / 2

/-- Angle difference `Δθ = θ_ex - θ_gs` (line 1169). -/
def deltaTheta (m₀ εgs εex Δτ : ℝ) : ℝ :=
  thetaTwoLevel m₀ εex Δτ - thetaTwoLevel m₀ εgs Δτ

/-- Diagonal form `Θ = θ_gs |0⟩⟨0| + θ_ex |1⟩⟨1|` (lines 1147–1152). -/
theorem twoLevel_thetaOp_eq_diag (εgs εex m₀ Δτ : ℝ) :
    thetaOp (twoLevelH εgs εex) m₀ Δτ =
      Matrix.diagonal fun b ↦
        if b then (thetaTwoLevel m₀ εex Δτ : ℂ) else (thetaTwoLevel m₀ εgs Δτ : ℂ) := by
  rw [thetaOp_eq, twoLevel_iteOp_eq]
  have hd : (Matrix.diagonal fun b : Bool ↦
      if b then ((m₀ * Real.exp (-(εex * Δτ)) : ℝ) : ℂ)
      else ((m₀ * Real.exp (-(εgs * Δτ)) : ℝ) : ℂ)) =
      Matrix.diagonal fun b : Bool ↦
        ((if b then m₀ * Real.exp (-(εex * Δτ)) else m₀ * Real.exp (-(εgs * Δτ)) : ℝ) : ℂ) := by
    ext a b; cases a <;> cases b <;> simp
  rw [hd, cfc_diagonal_ofReal]
  ext a b
  cases a <;> cases b <;> simp [thetaTwoLevel]

/-- **Repaired Section 3.1.1 rotation factorization** (`main.tex:1155–1160`):
For any sign `s ∈ {+1, -1}` (in fact any `s : ℝ`),
`exp(s i κ Θ) = exp(s i κ θ̄) R_z(s κ Δθ)`. Note the sign `s` inside `R_z(s κ Δθ)`, which is
needed on the `-` branch (`s = -1`). -/
theorem twoLevel_exp_thetaOp_eq_rz (εgs εex m₀ Δτ s : ℝ) :
    NormedSpace.exp
        ((s * Complex.I) • ((kappa m₀ : ℝ) • thetaOp (twoLevelH εgs εex) m₀ Δτ)) =
      Complex.exp (s * Complex.I * ((kappa m₀ * thetaBar m₀ εgs εex Δτ : ℝ) : ℂ)) •
        gateRz (s * kappa m₀ * deltaTheta m₀ εgs εex Δτ) := by
  rw [twoLevel_thetaOp_eq_diag]
  have harg : (s * Complex.I) • ((kappa m₀ : ℝ) •
      Matrix.diagonal fun b : Bool ↦
        if b then (thetaTwoLevel m₀ εex Δτ : ℂ) else (thetaTwoLevel m₀ εgs Δτ : ℂ)) =
      Matrix.diagonal fun b : Bool ↦
        if b then (s * Complex.I * ((kappa m₀ * thetaTwoLevel m₀ εex Δτ : ℝ) : ℂ))
        else (s * Complex.I * ((kappa m₀ * thetaTwoLevel m₀ εgs Δτ : ℝ) : ℂ)) := by
    ext a b
    cases a <;> cases b <;> simp [Complex.real_smul, mul_assoc]
  rw [harg, Matrix.exp_diagonal]
  ext a b
  cases a <;> cases b
  · simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, gateRz_apply, ite_true, ite_false,
      smul_eq_mul, Bool.false_eq_true]
    rw [show NormedSpace.exp (fun b : Bool ↦
          if b = true then (s : ℂ) * Complex.I * ((kappa m₀ * thetaTwoLevel m₀ εex Δτ : ℝ) : ℂ)
          else (s : ℂ) * Complex.I * ((kappa m₀ * thetaTwoLevel m₀ εgs Δτ : ℝ) : ℂ)) false =
        Complex.exp ((s : ℂ) * Complex.I * ((kappa m₀ * thetaTwoLevel m₀ εgs Δτ : ℝ) : ℂ)) by
      simp [Complex.exp_eq_exp_ℂ]]
    rw [← Complex.exp_add]
    congr 1
    unfold thetaBar deltaTheta
    push_cast
    ring
  · simp [gateRz_apply]
  · simp [gateRz_apply]
  · simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, gateRz_apply, ite_true, smul_eq_mul]
    rw [show NormedSpace.exp (fun b : Bool ↦
          if b = true then (s : ℂ) * Complex.I * ((kappa m₀ * thetaTwoLevel m₀ εex Δτ : ℝ) : ℂ)
          else (s : ℂ) * Complex.I * ((kappa m₀ * thetaTwoLevel m₀ εgs Δτ : ℝ) : ℂ)) true =
        Complex.exp ((s : ℂ) * Complex.I * ((kappa m₀ * thetaTwoLevel m₀ εex Δτ : ℝ) : ℂ)) by
      simp [Complex.exp_eq_exp_ℂ]]
    rw [← Complex.exp_add]
    congr 1
    unfold thetaBar deltaTheta
    push_cast
    ring

/-- **Case-1 counterexample (`main.tex:1156–1160`)**:
The paper writes `e^{± i κ Θ} = e^{± i κ θ̄} R_z(κ Δθ)` omitting the sign `±` inside `R_z`.
On the minus branch (`s = -1`) at `m₀ = 1/2`, `ε_gs = 0`, `ε_ex = 1`, `Δτ = 1`,
`exp(-i κ Θ) ≠ exp(-i κ θ̄) R_z(κ Δθ)` because the literal RHS swaps the two diagonal phases. -/
theorem twoLevel_exp_neg_rz_counterexample :
    let m₀ : ℝ := 1 / 2
    let εgs : ℝ := 0
    let εex : ℝ := 1
    let Δτ : ℝ := 1
    NormedSpace.exp
        ((-Complex.I) • ((kappa m₀ : ℝ) • thetaOp (twoLevelH εgs εex) m₀ Δτ)) ≠
      Complex.exp (-Complex.I * ((kappa m₀ * thetaBar m₀ εgs εex Δτ : ℝ) : ℂ)) •
        gateRz (kappa m₀ * deltaTheta m₀ εgs εex Δτ) := by
  intro m₀ εgs εex Δτ heq
  have h1 : (-Complex.I : ℂ) = (-1 : ℝ) * Complex.I := by push_cast; ring
  have hlhs := twoLevel_exp_thetaOp_eq_rz εgs εex m₀ Δτ (-1)
  rw [← h1] at hlhs
  rw [hlhs] at heq
  have h00 := congrFun (congrFun heq false) false
  simp only [Matrix.smul_apply, gateRz_apply, Bool.false_eq_true, ite_true, ite_false,
    smul_eq_mul, ← Complex.exp_add] at h00
  have hkap : kappa m₀ = -1 := by
    apply kappa_eq_neg_one_of_le
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hnn1 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hnn2 : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    nlinarith
  have hμgs : m₀ * Real.exp (-(εgs * Δτ)) = 1 / 2 := by simp [m₀, εgs, Δτ]
  have hμex_pos : 0 < m₀ * Real.exp (-(εex * Δτ)) := by positivity
  have hμex_lt : m₀ * Real.exp (-(εex * Δτ)) < 1 / 2 := by
    have hexp : Real.exp (-(1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simp only [m₀, εex, Δτ, mul_one]
    linarith
  set μgs : ℝ := m₀ * Real.exp (-(εgs * Δτ))
  set μex : ℝ := m₀ * Real.exp (-(εex * Δτ))
  have harg_bounds : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      0 ≤ (μ + Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2 ∧
      (μ + Real.sqrt (1 - μ ^ 2)) / Real.sqrt 2 ≤ 1 := by
    intro μ h0 h1'
    have hsq_nn : 0 ≤ 1 - μ ^ 2 := by nlinarith
    have hr_nn : 0 ≤ Real.sqrt (1 - μ ^ 2) := Real.sqrt_nonneg _
    have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    constructor
    · positivity
    · rw [div_le_one hrt2]
      have hsq_le : (μ + Real.sqrt (1 - μ ^ 2)) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        have hr2 : Real.sqrt (1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt hsq_nn
        nlinarith [sq_nonneg (μ - Real.sqrt (1 - μ ^ 2))]
      nlinarith
  have harg_lt : (μex + Real.sqrt (1 - μex ^ 2)) / Real.sqrt 2 <
      (μgs + Real.sqrt (1 - μgs ^ 2)) / Real.sqrt 2 := by
    have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff_of_pos_right hrt2]
    have hprod_lt : μex * Real.sqrt (1 - μex ^ 2) < μgs * Real.sqrt (1 - μgs ^ 2) := by
      have hsq_ex : (μex * Real.sqrt (1 - μex ^ 2)) ^ 2 = μex ^ 2 * (1 - μex ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith)]
      have hsq_gs : (μgs * Real.sqrt (1 - μgs ^ 2)) ^ 2 = μgs ^ 2 * (1 - μgs ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith)]
      have hdiff : μex ^ 2 * (1 - μex ^ 2) < μgs ^ 2 * (1 - μgs ^ 2) := by
        have hgs_eq : μgs = 1 / 2 := hμgs
        have ha : μex ^ 2 < μgs ^ 2 := by nlinarith
        have hb : 0 < 1 - μgs ^ 2 - μex ^ 2 := by nlinarith
        nlinarith
      have hnn1 : 0 ≤ μex * Real.sqrt (1 - μex ^ 2) := by positivity
      have hnn2 : 0 ≤ μgs * Real.sqrt (1 - μgs ^ 2) := by positivity
      nlinarith
    have hsq1 : (μex + Real.sqrt (1 - μex ^ 2)) ^ 2 = 1 + 2 * (μex * Real.sqrt (1 - μex ^ 2)) := by
      have hr : Real.sqrt (1 - μex ^ 2) ^ 2 = 1 - μex ^ 2 := Real.sq_sqrt (by nlinarith)
      nlinarith
    have hsq2 : (μgs + Real.sqrt (1 - μgs ^ 2)) ^ 2 = 1 + 2 * (μgs * Real.sqrt (1 - μgs ^ 2)) := by
      have hr : Real.sqrt (1 - μgs ^ 2) ^ 2 = 1 - μgs ^ 2 := Real.sq_sqrt (by nlinarith)
      nlinarith
    have hnn1 : 0 ≤ μex + Real.sqrt (1 - μex ^ 2) := by positivity
    have hnn2 : 0 ≤ μgs + Real.sqrt (1 - μgs ^ 2) := by positivity
    nlinarith
  have hθ_lt : thetaTwoLevel m₀ εgs Δτ < thetaTwoLevel m₀ εex Δτ := by
    unfold thetaTwoLevel
    rw [thetaScalar_eq, thetaScalar_eq]
    have hb_ex := harg_bounds μex hμex_pos.le (by linarith)
    have hb_gs := harg_bounds μgs (by linarith) (by linarith)
    have hlo_ex : -1 ≤ (μex + Real.sqrt (1 - μex ^ 2)) / Real.sqrt 2 := by linarith [hb_ex.1]
    exact Real.arccos_lt_arccos hlo_ex harg_lt hb_gs.2
  have hθgs_nn : 0 ≤ thetaTwoLevel m₀ εgs Δτ := by
    unfold thetaTwoLevel; rw [thetaScalar_eq]; exact Real.arccos_nonneg _
  have hθex_le : thetaTwoLevel m₀ εex Δτ ≤ Real.pi / 2 := by
    unfold thetaTwoLevel; rw [thetaScalar_eq]
    have hb_ex := harg_bounds μex hμex_pos.le (by linarith)
    exact Real.arccos_le_pi_div_two.mpr hb_ex.1
  rw [Complex.exp_eq_exp_iff_exists_int] at h00
  obtain ⟨n, hn⟩ := h00
  rw [hkap] at hn
  push_cast at hn
  have hsimpl :
      ((deltaTheta m₀ εgs εex Δτ : ℝ) : ℂ) * Complex.I =
        ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    linear_combination -hn
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hrealC : (deltaTheta m₀ εgs εex Δτ : ℂ) = (((-n : ℤ) : ℝ) * (2 * Real.pi) : ℝ) := by
    apply mul_right_cancel₀ hI
    rw [hsimpl]
    push_cast
    ring
  have hreal : deltaTheta m₀ εgs εex Δτ = ((-n : ℤ) : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_injective hrealC
  unfold deltaTheta at hreal
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < ((-n : ℤ) : ℝ) := by nlinarith
  have hn_lt : ((-n : ℤ) : ℝ) < 1 := by nlinarith
  have hnZ_pos : (0 : ℤ) < -n := by exact_mod_cast hn_pos
  have hnZ_lt : -n < 1 := by exact_mod_cast hn_lt
  omega

/-- Exact two-level decay factor `α = exp(-(ε_ex - ε_gs) Δτ)` (line 1212). -/
def twoLevelDecayExact (εgs εex Δτ : ℝ) : ℝ :=
  Real.exp (-((εex - εgs) * Δτ))

/-- Relative excited-state weight at step `k` for the exact circuit: `w_k = α^{2k} w₀`
(line 1213). -/
def twoLevelWeightExact (εgs εex Δτ w₀ : ℝ) (k : ℕ) : ℝ :=
  twoLevelDecayExact εgs εex Δτ ^ (2 * k) * w₀

/-- Eq. (12) (`imag_time_evol_two_level:prob_0_using_w1`) success probability at weight `w`:
`p = m₀² (e^{-2 ε_gs Δτ} + e^{-2 ε_ex Δτ} w) / (1 + w)`. -/
def twoLevelProbExact (m₀ εgs εex Δτ w : ℝ) : ℝ :=
  m₀ ^ 2 * (Real.exp (-(2 * εgs * Δτ)) + Real.exp (-(2 * εex * Δτ)) * w) / (1 + w)

/-- **Eq. (12) (`imag_time_evol_two_level:prob_0_using_w1`, lines 1186–1193)**:
The squared norm `‖M |ψ(φ)⟩‖²` (success probability for measuring ancilla `|0⟩`) equals
`m₀² (e^{-2 ε_gs Δτ} + e^{-2 ε_ex Δτ} w) / (1 + w)` with `w = tan² φ`. -/
theorem twoLevel_exact_successProb (εgs εex m₀ Δτ φ : ℝ) (hcos : Real.cos φ ≠ 0) :
    ‖WithLp.toLp 2 (iteOp (twoLevelH εgs εex) m₀ Δτ *ᵥ (twoLevelState φ).ofLp)‖ ^ 2 =
      twoLevelProbExact m₀ εgs εex Δτ (Real.tan φ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, twoLevel_iteOp_mulVec]
  simp only [ite_true, Bool.false_eq_true, ite_false, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  unfold twoLevelProbExact
  have h1w : 1 + Real.tan φ ^ 2 = (Real.cos φ ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have hcs : Real.cos φ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
    field_simp [hcs]
    linarith [Real.sin_sq_add_cos_sq φ]
  have he1 : Real.exp (-(εgs * Δτ)) ^ 2 = Real.exp (-(2 * εgs * Δτ)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he2 : Real.exp (-(εex * Δτ)) ^ 2 = Real.exp (-(2 * εex * Δτ)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hcs : Real.cos φ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  rw [h1w, Real.tan_eq_sin_div_cos, div_pow]
  calc (m₀ * Real.exp (-(εex * Δτ)) * Real.sin φ) ^ 2 +
        (m₀ * Real.exp (-(εgs * Δτ)) * Real.cos φ) ^ 2
      = m₀ ^ 2 * (Real.exp (-(2 * εgs * Δτ)) * Real.cos φ ^ 2 +
          Real.exp (-(2 * εex * Δτ)) * Real.sin φ ^ 2) := by
        rw [← he1, ← he2]; ring
    _ = m₀ ^ 2 * (Real.exp (-(2 * εgs * Δτ)) +
          Real.exp (-(2 * εex * Δτ)) * (Real.sin φ ^ 2 / Real.cos φ ^ 2)) / (Real.cos φ ^ 2)⁻¹ := by
        field_simp [hcs]

/-- **Eq. (11) (`imag_time_evol_two_level:state_just_after_measurement`, lines 1174–1204)**:
For `m₀ > 0` and `cos φ > 0`, normalizing `M |ψ(φ)⟩` by `1 / √p` yields
`(|0⟩ + α tan φ |1⟩) / √(1 + α² tan² φ) = twoLevelState (arctan (α tan φ))`. -/
theorem twoLevel_exact_nextState {εgs εex m₀ Δτ φ : ℝ} (hm₀ : 0 < m₀) (hcos : 0 < Real.cos φ) :
    let α := twoLevelDecayExact εgs εex Δτ
    let p := twoLevelProbExact m₀ εgs εex Δτ (Real.tan φ ^ 2)
    (((Real.sqrt p)⁻¹ : ℝ) : ℂ) •
        WithLp.toLp 2 (iteOp (twoLevelH εgs εex) m₀ Δτ *ᵥ (twoLevelState φ).ofLp) =
      twoLevelState (Real.arctan (α * Real.tan φ)) ∧
    twoLevelState (Real.arctan (α * Real.tan φ)) =
      (((Real.sqrt (1 + (α * Real.tan φ) ^ 2))⁻¹ : ℝ) : ℂ) •
        (ket false + ((α * Real.tan φ : ℝ) : ℂ) • ket true) := by
  intro α p
  have hcos_ne : Real.cos φ ≠ 0 := ne_of_gt hcos
  have hden_pos : 0 < 1 + (α * Real.tan φ) ^ 2 := by positivity
  have hcos_atan : Real.cos (Real.arctan (α * Real.tan φ)) =
      (Real.sqrt (1 + (α * Real.tan φ) ^ 2))⁻¹ := by
    rw [Real.cos_arctan, one_div]
  have hsin_atan : Real.sin (Real.arctan (α * Real.tan φ)) =
      (α * Real.tan φ) / Real.sqrt (1 + (α * Real.tan φ) ^ 2) := by
    rw [Real.sin_arctan]
  have hp_eq : p = (m₀ * Real.exp (-(εgs * Δτ)) * Real.cos φ) ^ 2 *
      (1 + (α * Real.tan φ) ^ 2) := by
    have hnorm := twoLevel_exact_successProb εgs εex m₀ Δτ φ hcos_ne
    unfold p
    rw [← hnorm, EuclideanSpace.norm_sq_eq, Fintype.sum_bool, twoLevel_iteOp_mulVec]
    simp only [ite_true, Bool.false_eq_true, ite_false, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have hα : Real.exp (-(εex * Δτ)) = Real.exp (-(εgs * Δτ)) * α := by
      unfold α twoLevelDecayExact
      rw [← Real.exp_add]
      congr 1; ring
    rw [hα, Real.tan_eq_sin_div_cos]
    field_simp [hcos_ne]
    ring
  have hfac_pos : 0 < m₀ * Real.exp (-(εgs * Δτ)) * Real.cos φ := by positivity
  have hsqrt_p : Real.sqrt p =
      (m₀ * Real.exp (-(εgs * Δτ)) * Real.cos φ) * Real.sqrt (1 + (α * Real.tan φ) ^ 2) := by
    rw [hp_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_pos.le]
  have hα_exp : Real.exp (-(εex * Δτ)) = Real.exp (-(εgs * Δτ)) * α := by
    unfold α twoLevelDecayExact; rw [← Real.exp_add]; congr 1; ring
  constructor
  · ext b
    rw [PiLp.smul_apply, WithLp.ofLp_toLp, twoLevel_iteOp_mulVec]
    simp only [twoLevelState, smul_eq_mul, hsqrt_p]
    cases b
    · simp only [Bool.false_eq_true, ite_false, hcos_atan, ← Complex.ofReal_mul]
      congr 1
      have hne1 : m₀ * Real.exp (-(εgs * Δτ)) * Real.cos φ ≠ 0 := ne_of_gt hfac_pos
      have hne2 : Real.sqrt (1 + (α * Real.tan φ) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hden_pos)
      field_simp [hne1, hne2]
    · simp only [ite_true, hsin_atan, hα_exp, ← Complex.ofReal_mul]
      congr 1
      have hne1 : m₀ * Real.exp (-(εgs * Δτ)) * Real.cos φ ≠ 0 := ne_of_gt hfac_pos
      have hne2 : Real.sqrt (1 + (α * Real.tan φ) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hden_pos)
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hne1, hne2, hcos_ne]
  · ext b
    cases b
    · simp [twoLevelState, ket_apply, hcos_atan]
    · simp only [twoLevelState, PiLp.smul_apply, PiLp.add_apply, ket_apply, ite_true,
        Bool.true_eq_false, ite_false, zero_add, smul_eq_mul, mul_one, hsin_atan,
        ← Complex.ofReal_mul]
      congr 1
      rw [div_eq_mul_inv, mul_comm]

/-- Single-step weight recurrence `w_{k+1} = tan²(arctan(α tan φ)) = α² tan² φ` (line 1209). -/
theorem twoLevel_exact_weight_step (α φ : ℝ) :
    Real.tan (Real.arctan (α * Real.tan φ)) ^ 2 = α ^ 2 * Real.tan φ ^ 2 := by
  rw [Real.tan_arctan, mul_pow]

/-- Exact-circuit step-by-step recurrence `w_{k+1} = α² w_k` (lines 1209–1213). -/
theorem twoLevelWeightExact_succ (εgs εex Δτ w₀ : ℝ) (k : ℕ) :
    twoLevelWeightExact εgs εex Δτ w₀ (k + 1) =
      twoLevelDecayExact εgs εex Δτ ^ 2 * twoLevelWeightExact εgs εex Δτ w₀ k := by
  unfold twoLevelWeightExact
  have h : 2 * (k + 1) = 2 + 2 * k := by omega
  rw [h, pow_add, mul_assoc]

/-- **Strict monotonicity of exact-circuit success probabilities** (line 1231):
For `m₀ ≠ 0`, `ε_gs < ε_ex`, `Δτ > 0`, and `w₀ > 0`, we have `p_k < p_{k+1}` for all `k : ℕ`. -/
theorem twoLevel_exact_prob_strictMono {m₀ εgs εex Δτ w₀ : ℝ}
    (hm₀ : m₀ ≠ 0) (hgap : εgs < εex) (hτ : 0 < Δτ) (hw₀ : 0 < w₀) (k : ℕ) :
    twoLevelProbExact m₀ εgs εex Δτ (twoLevelWeightExact εgs εex Δτ w₀ k) <
      twoLevelProbExact m₀ εgs εex Δτ (twoLevelWeightExact εgs εex Δτ w₀ (k + 1)) := by
  set α := twoLevelDecayExact εgs εex Δτ
  set w := twoLevelWeightExact εgs εex Δτ w₀ k
  have hα_pos : 0 < α := Real.exp_pos _
  have hα_lt1 : α < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hα2_lt1 : α ^ 2 < 1 := by nlinarith
  have hw_pos : 0 < w := mul_pos (pow_pos hα_pos (2 * k)) hw₀
  have hw_next : twoLevelWeightExact εgs εex Δτ w₀ (k + 1) = α ^ 2 * w :=
    twoLevelWeightExact_succ εgs εex Δτ w₀ k
  rw [hw_next]
  unfold twoLevelProbExact
  have hm2 : 0 < m₀ ^ 2 := sq_pos_of_ne_zero hm₀
  have h1w : 0 < 1 + w := by linarith
  have h1w' : 0 < 1 + α ^ 2 * w := by positivity
  have hexp_lt : Real.exp (-(2 * εex * Δτ)) < Real.exp (-(2 * εgs * Δτ)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  rw [div_lt_div_iff₀ h1w h1w']
  have hdiff :
      m₀ ^ 2 * (Real.exp (-(2 * εgs * Δτ)) + Real.exp (-(2 * εex * Δτ)) * (α ^ 2 * w)) * (1 + w) -
      m₀ ^ 2 * (Real.exp (-(2 * εgs * Δτ)) + Real.exp (-(2 * εex * Δτ)) * w) * (1 + α ^ 2 * w) =
      m₀ ^ 2 * w * (1 - α ^ 2) * (Real.exp (-(2 * εgs * Δτ)) - Real.exp (-(2 * εex * Δτ))) := by
    ring
  have hpos : 0 < m₀ ^ 2 * w * (1 - α ^ 2) *
      (Real.exp (-(2 * εgs * Δτ)) - Real.exp (-(2 * εex * Δτ))) := by
    have h1 : 0 < 1 - α ^ 2 := by linarith
    have h2 : 0 < Real.exp (-(2 * εgs * Δτ)) - Real.exp (-(2 * εex * Δτ)) := by linarith
    positivity
  linarith

/-- **Saturation limit of exact-circuit success probabilities** (lines 1233–1235):
`p_k → p_∞ = m₀² exp(-2 ε_gs Δτ)` as `k → ∞`, independent of `w₀`. -/
theorem twoLevel_exact_prob_tendsto {m₀ εgs εex Δτ : ℝ} (hgap : εgs < εex) (hτ : 0 < Δτ)
    (w₀ : ℝ) :
    Tendsto (fun k : ℕ ↦ twoLevelProbExact m₀ εgs εex Δτ (twoLevelWeightExact εgs εex Δτ w₀ k))
      atTop (𝓝 (m₀ ^ 2 * Real.exp (-(2 * εgs * Δτ)))) := by
  have hα2_nn : 0 ≤ twoLevelDecayExact εgs εex Δτ ^ 2 := sq_nonneg _
  have hα2_lt1 : twoLevelDecayExact εgs εex Δτ ^ 2 < 1 := by
    have h1 : twoLevelDecayExact εgs εex Δτ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h0 : 0 < twoLevelDecayExact εgs εex Δτ := Real.exp_pos _
    nlinarith
  have hw_tend : Tendsto (fun k : ℕ ↦ twoLevelWeightExact εgs εex Δτ w₀ k) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (twoLevelDecayExact εgs εex Δτ ^ 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hα2_nn hα2_lt1
    have hmul := hpow.mul_const w₀
    simp only [zero_mul] at hmul
    refine hmul.congr fun k ↦ ?_
    unfold twoLevelWeightExact
    rw [pow_mul]
  have hnum : Tendsto (fun k : ℕ ↦
      m₀ ^ 2 * (Real.exp (-(2 * εgs * Δτ)) +
        Real.exp (-(2 * εex * Δτ)) * twoLevelWeightExact εgs εex Δτ w₀ k))
      atTop (𝓝 (m₀ ^ 2 * Real.exp (-(2 * εgs * Δτ)))) := by
    have hmul : Tendsto
        (fun k : ℕ ↦ Real.exp (-(2 * εex * Δτ)) * twoLevelWeightExact εgs εex Δτ w₀ k)
        atTop (𝓝 0) := by
      simpa using hw_tend.const_mul (Real.exp (-(2 * εex * Δτ)))
    have hadd : Tendsto
        (fun k : ℕ ↦ Real.exp (-(2 * εgs * Δτ)) +
          Real.exp (-(2 * εex * Δτ)) * twoLevelWeightExact εgs εex Δτ w₀ k)
        atTop (𝓝 (Real.exp (-(2 * εgs * Δτ)))) := by
      simpa using (tendsto_const_nhds (x := Real.exp (-(2 * εgs * Δτ)))).add hmul
    exact hadd.const_mul (m₀ ^ 2)
  have hden : Tendsto (fun k : ℕ ↦ 1 + twoLevelWeightExact εgs εex Δτ w₀ k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hw_tend
  have hdiv := hnum.div hden one_ne_zero
  simp only [div_one] at hdiv
  exact hdiv.congr fun _ ↦ rfl

/-- **Cumulative success probability formula** (line 1328):
`P_k = ∏_{j = 0}^k p_j = m₀^{2(k+1)} (e^{-2(k+1)ε_gs Δτ} + e^{-2(k+1)ε_ex Δτ} w₀) / (1 + w₀)`. -/
theorem twoLevel_exact_cumulativeProb (m₀ εgs εex Δτ : ℝ) {w₀ : ℝ} (hw₀ : 0 ≤ w₀) (k : ℕ) :
    ∏ j ∈ Finset.range (k + 1),
        twoLevelProbExact m₀ εgs εex Δτ (twoLevelWeightExact εgs εex Δτ w₀ j) =
      m₀ ^ (2 * (k + 1)) *
        (Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εgs * Δτ)) +
          Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εex * Δτ)) * w₀) / (1 + w₀) := by
  induction k with
  | zero =>
    simp [twoLevelProbExact, twoLevelWeightExact]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    unfold twoLevelProbExact twoLevelWeightExact twoLevelDecayExact
    have hα_pow : Real.exp (-((εex - εgs) * Δτ)) ^ (2 * (k + 1)) =
        Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εex * Δτ)) /
          Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εgs * Δτ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1; push_cast; ring
    have hegs_ne : Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εgs * Δτ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have h1w : 1 + Real.exp (-((εex - εgs) * Δτ)) ^ (2 * (k + 1)) * w₀ ≠ 0 := by positivity
    have h1w0 : 1 + w₀ ≠ 0 := by linarith
    have hegs_succ : Real.exp (-(2 * ((k + 1 + 1 : ℕ) : ℝ) * εgs * Δτ)) =
        Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εgs * Δτ)) * Real.exp (-(2 * εgs * Δτ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have heex_succ : Real.exp (-(2 * ((k + 1 + 1 : ℕ) : ℝ) * εex * Δτ)) =
        Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εex * Δτ)) * Real.exp (-(2 * εex * Δτ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hm_pow : m₀ ^ (2 * (k + 1 + 1)) = m₀ ^ (2 * (k + 1)) * m₀ ^ 2 := by
      rw [← pow_add]
      congr 1
    have hcancel :
        Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εgs * Δτ)) +
          Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εex * Δτ)) * w₀ =
        Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εgs * Δτ)) *
          (1 + Real.exp (-((εex - εgs) * Δτ)) ^ (2 * (k + 1)) * w₀) := by
      rw [hα_pow]
      field_simp [hegs_ne]
    have hmid :
        Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εgs * Δτ)) *
          (Real.exp (-(2 * εgs * Δτ)) +
            Real.exp (-(2 * εex * Δτ)) * (Real.exp (-((εex - εgs) * Δτ)) ^ (2 * (k + 1)) * w₀)) =
        Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εgs * Δτ)) * Real.exp (-(2 * εgs * Δτ)) +
          Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εex * Δτ)) * Real.exp (-(2 * εex * Δτ)) * w₀ := by
      rw [hα_pow]
      field_simp [hegs_ne]
    rw [hcancel, hegs_succ, heex_succ, hm_pow]
    have hstep1 :
        (m₀ ^ (2 * (k + 1)) *
          (Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εgs * Δτ)) *
            (1 + Real.exp (-((εex - εgs) * Δτ)) ^ (2 * (k + 1)) * w₀)) / (1 + w₀)) *
        (m₀ ^ 2 *
          (Real.exp (-(2 * εgs * Δτ)) +
            Real.exp (-(2 * εex * Δτ)) *
              (Real.exp (-((εex - εgs) * Δτ)) ^ (2 * (k + 1)) * w₀)) /
          (1 + Real.exp (-((εex - εgs) * Δτ)) ^ (2 * (k + 1)) * w₀)) =
        (m₀ ^ (2 * (k + 1)) * m₀ ^ 2) *
          (Real.exp (-(2 * ((k + 1 : ℕ) : ℝ) * εgs * Δτ)) *
            (Real.exp (-(2 * εgs * Δτ)) +
              Real.exp (-(2 * εex * Δτ)) *
                (Real.exp (-((εex - εgs) * Δτ)) ^ (2 * (k + 1)) * w₀))) / (1 + w₀) := by
      field_simp [h1w, h1w0]
    rw [hstep1, hmid]

/-! ### Section 3.1.2: Approximate circuit for the two-level system -/

/-- Average energy `ε̄ = (ε_ex + ε_gs) / 2` (lines 1253–1255). -/
def epsBar (εgs εex : ℝ) : ℝ :=
  (εex + εgs) / 2

/-- RTE rotation factorization `U_RTE(Δt) = e^{-i ε̄ Δt} R_z(-Δε Δt)` (lines 1245–1250). -/
theorem twoLevel_rteOp_eq_rz (εgs εex Δt : ℝ) :
    rteOp (twoLevelH εgs εex) Δt =
      Complex.exp (-(Complex.I * ((epsBar εgs εex * Δt : ℝ) : ℂ))) •
        gateRz (-((εex - εgs) * Δt)) := by
  have hd : twoLevelH εgs εex =
      Matrix.diagonal fun b : Bool ↦ ((if b then εex else εgs : ℝ) : ℂ) := by
    ext a b; cases a <;> cases b <;> simp [twoLevelH]
  rw [hd, rteOp_diagonal]
  ext a b
  cases a <;> cases b
  · simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, gateRz_apply, Bool.false_eq_true,
      ite_true, ite_false, smul_eq_mul, ← Complex.exp_add]
    congr 1; unfold epsBar; push_cast; ring
  · simp [gateRz_apply]
  · simp [gateRz_apply]
  · simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, gateRz_apply, ite_true,
      smul_eq_mul, ← Complex.exp_add]
    congr 1; unfold epsBar; push_cast; ring

/-- Approximate-circuit amplitude `γ_λ = cos(θ₀ - ε_λ s₁ Δτ) + sin(θ₀ - ε_λ s₁ Δτ)`
(lines 1294–1303). -/
def gammaTwoLevel (m₀ ε Δτ : ℝ) : ℝ :=
  Real.cos (thetaZero m₀ - ε * sOne m₀ * Δτ) + Real.sin (thetaZero m₀ - ε * sOne m₀ * Δτ)

/-- Eq. (13) (`imag_time_evol_two_level:prob_0_using_w1_tau_1`, lines 1261–1274) success
probability for the approximate circuit `C_PITE^(1)`. -/
def twoLevelProbApprox (m₀ εgs εex Δτ w : ℝ) : ℝ :=
  1 / 2 +
    (Real.sin (2 * thetaZero m₀ - 2 * εgs * sOne m₀ * Δτ) +
      Real.sin (2 * thetaZero m₀ - 2 * εex * sOne m₀ * Δτ) * w) / (2 * (1 + w))

/-- Approximate-circuit decay factor `α' = γ_ex / γ_gs` (line 1306). -/
def twoLevelDecayApprox (m₀ εgs εex Δτ : ℝ) : ℝ :=
  gammaTwoLevel m₀ εex Δτ / gammaTwoLevel m₀ εgs Δτ

/-- Approximate-circuit relative excited-state weight `w_k^{(1)} = (α')^{2k} w₀` (line 1309). -/
def twoLevelWeightApprox (m₀ εgs εex Δτ w₀ : ℝ) (k : ℕ) : ℝ :=
  twoLevelDecayApprox m₀ εgs εex Δτ ^ (2 * k) * w₀

/-- Ancilla-`|0⟩` branch of `C_PITE^(1) (|ψ(φ)⟩ ⊗ |0⟩)` for the two-level system:
`((1 / √2) (γ_gs cos φ |0⟩ + γ_ex sin φ |1⟩))` (lines 1278–1303). -/
theorem twoLevel_approx_branchZero (εgs εex m₀ Δτ φ : ℝ) (b : Bool) :
    (approxPiteCircuit (twoLevelH εgs εex) m₀ Δτ *ᵥ
        (prodState (twoLevelState φ) (ket false)).ofLp) (b, false) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if b then ((gammaTwoLevel m₀ εex Δτ * Real.sin φ : ℝ) : ℂ)
         else ((gammaTwoLevel m₀ εgs Δτ * Real.cos φ : ℝ) : ℂ)) := by
  rw [approxPiteCircuit_apply (twoLevelH_isHermitian εgs εex) m₀ Δτ (twoLevelState φ)]
  simp only [PiLp.add_apply, prodState_apply, ket_apply, ite_true,
    Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero]
  have hd : twoLevelH εgs εex =
      Matrix.diagonal fun a : Bool ↦ ((if a then εex else εgs : ℝ) : ℂ) := by
    ext x y; cases x <;> cases y <;> simp [twoLevelH]
  rw [hd, approxAngleOp_diagonal, cfc_diagonal_ofReal, cfc_diagonal_ofReal]
  have hsum : (Matrix.diagonal fun a : Bool ↦
        (Real.cos (thetaZero m₀ - sOne m₀ * Δτ * if a then εex else εgs) : ℂ)) +
      (Matrix.diagonal fun a : Bool ↦
        (Real.sin (thetaZero m₀ - sOne m₀ * Δτ * if a then εex else εgs) : ℂ)) =
      Matrix.diagonal fun a : Bool ↦
        ((if a then gammaTwoLevel m₀ εex Δτ else gammaTwoLevel m₀ εgs Δτ : ℝ) : ℂ) := by
    ext x y
    cases x <;> cases y
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Bool.false_eq_true, ite_false,
        gammaTwoLevel, Complex.ofReal_add]
      have harg : thetaZero m₀ - sOne m₀ * Δτ * εgs = thetaZero m₀ - εgs * sOne m₀ * Δτ := by ring
      rw [harg]
    · simp
    · simp
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, ite_true,
        gammaTwoLevel, Complex.ofReal_add]
      have harg : thetaZero m₀ - sOne m₀ * Δτ * εex = thetaZero m₀ - εex * sOne m₀ * Δτ := by ring
      rw [harg]
  rw [hsum, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
  cases b <;> simp [twoLevelState, Complex.ofReal_mul]

/-- **Eq. (13) (`imag_time_evol_two_level:prob_0_using_w1_tau_1`, lines 1261–1274)**:
The ancilla-`|0⟩` measurement probability of `C_PITE^(1)` on `|ψ(φ)⟩` equals
`p_k^{(1)} = 1/2 + (sin(2θ₀ - 2ε_gs s₁ Δτ) + sin(2θ₀ - 2ε_ex s₁ Δτ) w) / (2 (1 + w))`
with `w = tan² φ`. -/
theorem twoLevel_approx_successProb (εgs εex m₀ Δτ φ : ℝ) (hcos : Real.cos φ ≠ 0) :
    ∑ b : Bool, ‖(approxPiteCircuit (twoLevelH εgs εex) m₀ Δτ *ᵥ
        (prodState (twoLevelState φ) (ket false)).ofLp) (b, false)‖ ^ 2 =
      twoLevelProbApprox m₀ εgs εex Δτ (Real.tan φ ^ 2) := by
  simp_rw [twoLevel_approx_branchZero]
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hgamma_sq : ∀ ε : ℝ,
      gammaTwoLevel m₀ ε Δτ ^ 2 = 1 + Real.sin (2 * thetaZero m₀ - 2 * ε * sOne m₀ * Δτ) := by
    intro ε
    unfold gammaTwoLevel
    have h2 : 2 * thetaZero m₀ - 2 * ε * sOne m₀ * Δτ =
        2 * (thetaZero m₀ - ε * sOne m₀ * Δτ) := by ring
    rw [h2, Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (thetaZero m₀ - ε * sOne m₀ * Δτ)]
  have h1w : 1 + Real.tan φ ^ 2 = (Real.cos φ ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have hcs : Real.cos φ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
    field_simp [hcs]
    linarith [Real.sin_sq_add_cos_sq φ]
  have hcs : Real.cos φ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  unfold twoLevelProbApprox
  rw [h1w, Real.tan_eq_sin_div_cos, div_pow, hgamma_sq εgs, hgamma_sq εex]
  field_simp [hcs]
  nlinarith [Real.sin_sq_add_cos_sq φ]

/-- **Normalized approximate-circuit success state** (lines 1278–1291):
Conditioned on ancilla `|0⟩`, normalizing the branch by `1 / √p_k^{(1)}` gives
`(γ_gs cos φ |0⟩ + γ_ex sin φ |1⟩) / √(2 p_k^{(1)})`. -/
theorem twoLevel_approx_nextState (εgs εex m₀ Δτ φ : ℝ) (b : Bool) :
    let p := twoLevelProbApprox m₀ εgs εex Δτ (Real.tan φ ^ 2)
    (((Real.sqrt p)⁻¹ : ℝ) : ℂ) *
        (approxPiteCircuit (twoLevelH εgs εex) m₀ Δτ *ᵥ
          (prodState (twoLevelState φ) (ket false)).ofLp) (b, false) =
      (((Real.sqrt (2 * p))⁻¹ : ℝ) : ℂ) *
        (if b then ((gammaTwoLevel m₀ εex Δτ * Real.sin φ : ℝ) : ℂ)
         else ((gammaTwoLevel m₀ εgs Δτ * Real.cos φ : ℝ) : ℂ)) := by
  intro p
  rw [twoLevel_approx_branchZero, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  congr 1
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv, mul_comm]

/-- Derivative of `log (α'(Δτ))` at `Δτ = 0` is identically `-Δε = -(ε_ex - ε_gs)`,
independent of `m₀ ∈ (0, 1) \ {1/√2}`. -/
theorem hasDerivAt_log_twoLevelDecayApprox {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1)
    (hne : m₀ ≠ 1 / Real.sqrt 2) (εgs εex : ℝ) :
    HasDerivAt (fun Δτ : ℝ ↦ Real.log (twoLevelDecayApprox m₀ εgs εex Δτ)) (-(εex - εgs)) 0 := by
  have hγ_deriv : ∀ ε : ℝ,
      HasDerivAt (fun Δτ : ℝ ↦ gammaTwoLevel m₀ ε Δτ)
        (-(ε * sOne m₀) * (Real.cos (thetaZero m₀) - Real.sin (thetaZero m₀))) 0 := by
    intro ε
    have hlin : HasDerivAt (fun Δτ : ℝ ↦ thetaZero m₀ - ε * sOne m₀ * Δτ) (-(ε * sOne m₀)) 0 := by
      have h1' : HasDerivAt (fun Δτ : ℝ ↦ (ε * sOne m₀) * Δτ) (ε * sOne m₀) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (ε * sOne m₀)
      simpa using (hasDerivAt_const (0 : ℝ) (thetaZero m₀)).fun_sub h1'
    have hsum := hlin.cos.fun_add hlin.sin
    simp only [mul_zero, sub_zero] at hsum
    have hval :
        -(Real.sin (thetaZero m₀)) * -(ε * sOne m₀) +
          Real.cos (thetaZero m₀) * -(ε * sOne m₀) =
        -(ε * sOne m₀) * (Real.cos (thetaZero m₀) - Real.sin (thetaZero m₀)) := by ring
    rw [hval] at hsum
    exact hsum
  have hγ0 : ∀ ε : ℝ, gammaTwoLevel m₀ ε 0 = Real.sqrt 2 * m₀ := by
    intro ε
    unfold gammaTwoLevel
    simp only [mul_zero, sub_zero]
    have h := cos_add_sin_thetaZero_div_sqrt_two h0 h1 hne
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    rw [div_eq_iff hne2] at h
    linarith
  have hγ0_ne : Real.sqrt 2 * m₀ ≠ 0 :=
    mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) (ne_of_gt h0)
  have hsub : Real.cos (thetaZero m₀) - Real.sin (thetaZero m₀) =
      Real.sqrt 2 * Real.sqrt (1 - m₀ ^ 2) := by
    have h := cos_sub_sin_thetaZero_div_sqrt_two h0 h1 hne
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    rw [div_eq_iff hne2] at h
    linarith
  have hs1 : sOne m₀ * Real.sqrt (1 - m₀ ^ 2) = m₀ := sOne_mul_sqrt (by nlinarith)
  have hlog_γ : ∀ ε : ℝ,
      HasDerivAt (fun Δτ : ℝ ↦ Real.log (gammaTwoLevel m₀ ε Δτ)) (-ε) 0 := by
    intro ε
    have hd := (hγ_deriv ε).log (by rw [hγ0 ε]; exact hγ0_ne)
    convert hd using 1
    rw [hγ0 ε, hsub]
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hmne : m₀ ≠ 0 := ne_of_gt h0
    calc -ε = -(ε * m₀) / m₀ := by field_simp [hmne]
      _ = -(ε * (sOne m₀ * Real.sqrt (1 - m₀ ^ 2))) / m₀ := by rw [hs1]
      _ = -(ε * sOne m₀) * (Real.sqrt 2 * Real.sqrt (1 - m₀ ^ 2)) / (Real.sqrt 2 * m₀) := by
          field_simp [hne2, hmne]
  have hdiff : HasDerivAt
      (fun Δτ : ℝ ↦ Real.log (gammaTwoLevel m₀ εex Δτ) - Real.log (gammaTwoLevel m₀ εgs Δτ))
      (-(εex - εgs)) 0 := by
    convert (hlog_γ εex).fun_sub (hlog_γ εgs) using 1
    ring
  have hpos_ev : ∀ᶠ Δτ in 𝓝 (0 : ℝ),
      0 < gammaTwoLevel m₀ εex Δτ ∧ 0 < gammaTwoLevel m₀ εgs Δτ := by
    have hcont_ex : ContinuousAt (fun Δτ : ℝ ↦ gammaTwoLevel m₀ εex Δτ) 0 :=
      (hγ_deriv εex).continuousAt
    have hcont_gs : ContinuousAt (fun Δτ : ℝ ↦ gammaTwoLevel m₀ εgs Δτ) 0 :=
      (hγ_deriv εgs).continuousAt
    have hpos0 : 0 < Real.sqrt 2 * m₀ := by positivity
    exact (hcont_ex.eventually (lt_mem_nhds (by dsimp only; rw [hγ0 εex]; exact hpos0))).and
      (hcont_gs.eventually (lt_mem_nhds (by dsimp only; rw [hγ0 εgs]; exact hpos0)))
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [hpos_ev] with Δτ ⟨h1', h2'⟩
  unfold twoLevelDecayApprox
  exact Real.log_div (ne_of_gt h1') (ne_of_gt h2')

/-- **Repaired small-`Δτ` step-count limit** (`main.tex:1311–1318`):
For `m₀ ∈ (0, 1) \ {1/√2}` and `ε_gs < ε_ex`, the scaled step count
`Δτ · ln(δ / w₀) / (2 ln α'(Δτ))` converges as `Δτ → 0` (`Δτ ≠ 0`) to
`-ln(δ / w₀) / (2 (ε_ex - ε_gs))` — matching the exact circuit's step count with coefficient `1`,
independent of `m₀`. -/
theorem twoLevel_approx_nSteps_tendsto {m₀ : ℝ} (h0 : 0 < m₀) (h1 : m₀ < 1)
    (hne : m₀ ≠ 1 / Real.sqrt 2) {εgs εex : ℝ} (hgap : εgs < εex) (δ w₀ : ℝ) :
    Tendsto
      (fun Δτ : ℝ ↦
        Δτ * (Real.log (δ / w₀) / (2 * Real.log (twoLevelDecayApprox m₀ εgs εex Δτ))))
      (𝓝[≠] 0)
      (𝓝 (-(Real.log (δ / w₀)) / (2 * (εex - εgs)))) := by
  have hd := hasDerivAt_log_twoLevelDecayApprox h0 h1 hne εgs εex
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hα0 : twoLevelDecayApprox m₀ εgs εex 0 = 1 := by
    unfold twoLevelDecayApprox gammaTwoLevel
    simp only [mul_zero, sub_zero]
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hadd : Real.cos (thetaZero m₀) + Real.sin (thetaZero m₀) = Real.sqrt 2 * m₀ := by
      have h := cos_add_sin_thetaZero_div_sqrt_two h0 h1 hne
      rw [div_eq_iff hne2] at h
      linarith
    rw [hadd, div_self (mul_ne_zero hne2 (ne_of_gt h0))]
  have hslope : Tendsto
      (fun Δτ : ℝ ↦ Real.log (twoLevelDecayApprox m₀ εgs εex Δτ) / Δτ)
      (𝓝[≠] 0) (𝓝 (-(εex - εgs))) := by
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δτ hΔτ
    simp only [slope_def_field, hα0, Real.log_one, sub_zero]
  have hden_ne : 2 * -(εex - εgs) ≠ 0 := by linarith
  have hquot := (tendsto_const_nhds (x := Real.log (δ / w₀))).div
    (hslope.const_mul 2) hden_ne
  have hlim_eq : Real.log (δ / w₀) / (2 * -(εex - εgs)) =
      -(Real.log (δ / w₀)) / (2 * (εex - εgs)) := by
    have hne' : 2 * (εex - εgs) ≠ 0 := by linarith
    field_simp [hne']
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δτ (hΔτ : Δτ ≠ 0)
  simp only [Pi.div_apply]
  field_simp [hΔτ]

/-- **Case-1 counterexample (`main.tex:1311–1318`)**:
At `m₀ = 4/5` (the value used in Section 3.1 / Fig. 4), the paper's approximate step-count
estimate omits the `(1 - tan θ₀)` denominator from differentiating `cos(θ₀ - ε s₁ Δτ)`:
its prefactor `(1 + tan θ₀) / s₁` equals `6/7 ≠ 1`, whereas the true small-`Δτ` prefactor
`(1 + tan θ₀) / ((1 - tan θ₀) * s₁)` equals `1`. -/
theorem twoLevel_approx_nSteps_coeff_counterexample :
    let m₀ : ℝ := 4 / 5
    (1 + Real.tan (thetaZero m₀)) / sOne m₀ = 6 / 7 ∧
    (1 + Real.tan (thetaZero m₀)) / sOne m₀ ≠ 1 ∧
    (1 + Real.tan (thetaZero m₀)) / ((1 - Real.tan (thetaZero m₀)) * sOne m₀) = 1 := by
  intro m₀
  have h0 : (0 : ℝ) < m₀ := by norm_num [m₀]
  have h1 : m₀ < 1 := by norm_num [m₀]
  have hne : m₀ ≠ 1 / Real.sqrt 2 := by
    intro h
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    simp only [m₀, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    norm_num at hsq
  have hsqrt : Real.sqrt (1 - m₀ ^ 2) = 3 / 5 := by
    have harg : 1 - m₀ ^ 2 = (3 / 5 : ℝ) ^ 2 := by norm_num [m₀]
    rw [harg, Real.sqrt_sq (by norm_num)]
  have hs1 : sOne m₀ = 4 / 3 := by
    have hmul := sOne_mul_sqrt (m₀ := m₀) (by norm_num [m₀])
    rw [hsqrt] at hmul
    linarith
  have hcos := cos_thetaZero h0 h1 hne
  have hsin := sin_thetaZero h0 h1 hne
  rw [hsqrt] at hcos hsin
  have htan : Real.tan (thetaZero m₀) = 1 / 7 := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hne2]
    norm_num [m₀]
  rw [htan, hs1]
  norm_num

end Papers.arxiv_2111_12471

end
