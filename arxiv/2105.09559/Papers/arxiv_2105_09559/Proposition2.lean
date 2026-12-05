module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeokjea Kwon, Joonwoo Bae, "Quantum
   Amplitude Amplification Operators", arXiv:2105.09559, https://arxiv.org/abs/2105.09559, DOI:
   https://doi.org/10.1103/PhysRevA.104.062438. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_09559.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 2, Appendix B, Optimal Exact Quantum Search, and 3-Qubit Demonstration

Formalization of Proposition 2 (`main.tex:308-323`, Eqs. (`eq:opt`), (`eq:optal`)), Appendix B
(`main.tex:462-518`, Eqs. (`eq:con_varphi`)–(`eq:conv_inc`)), and exact 3-qubit demonstration
values (`main.tex:386-409`) of Hyeokjea Kwon and Joonwoo Bae, *Quantum Amplitude Amplification
Operators* (`arXiv:2105.09559`).

## Main definitions

* `rotAngle θ₀ β`: effective rotation angle `t = 2 arcsin(|sin(β / 2)| sin θ₀) ∈ [0, 2 θ₀]` from
  Appendix B, Eq. (`eq:t`).

## Main results

* `hasDerivAt_increment_varphi`, `deriv_increment_varphi_eq_zero_iff`,
  `second_deriv_increment_optimalGamma_neg`: first- and second-derivative optimality of `γ*`
  (Appendix B, Eqs. (`eq:con_varphi`), (`eq:opt_gamma`)).
* `coeffB_optimalGamma`, `increment_le_optimalGamma`: exact value
  `B(β, γ*) = √(A(β)(1 - A(β)))` and global optimality of `γ*` over all `γ ∈ ℝ`.
* `coeffB_pos_iff_cot`, `increment_pos_iff_cot`,
  `increment_optimalGamma_nonneg_iff_of_gt_pi_div_two`, `appendixB_con2_not_equiv_coeffB_pos`,
  `appendixB_res_con2_counterexample`: exact equivalences and Formalization Note #3 counterexamples
  for Eqs. (`eq:con1`), (`eq:con2`), (`eq:res_con2`).
* `increment_optimalGamma_eq_half_cos_sub`, `increment_optimalGamma_eq_sin_mul_sin`,
  `appendixB_eq_inc_opt_gamma_counterexample`: exact Eq. (`eq:conv_inc`) identity and Formalization
  Note #4 counterexample to the printed factor-of-2 typo in Eq. (`eq:inc_opt_gamma`).
* `proposition2_far_regime`: optimality of `β = ±π, γ = φ - π` (Grover iteration for `φ = 0`) on
  `θ ∈ [0, π - 2 θ₀]`.
* `proposition2_near_regime`, `proposition2_near_exact_target`: optimality and exact target
  attainment of `(±β*, γ*)` (Eq. (`eq:opt`)) on `θ ∈ [π - 2 θ₀, π]`.
* `proposition2_seq_targetProb_le`, `proposition2_query_optimality`: stepwise angle cap and
  strict query-count optimality lower bound over all sequences of operators `G(β_i, γ_i)`.
* `proposition2_exact_search_exactCount`, `groverExactCount_le_paperCount_le_succ`,
  `proposition2_exact_search_paperCount`, `proposition2_exact_search_qubits`,
  `proposition2_one_qubit`: exact optimal quantum search on general Hilbert spaces and
  `Cslib.Quantum.Qubits n`.
* `grover_not_qaao_near_target`, `exact_search_requires_gamma_ne_pi`: near-target Grover
  overshoot and necessity of `γ ≠ π` (`main.tex:320-322`).
* `three_qubit_grover_prob`: exact 3-qubit demonstration probabilities (`1 / 8 ↦ 25 / 32`,
  `Δ = 21 / 32`, and exact 2-query search).
-/

public section

namespace Papers.arxiv_2105_09559

open scoped Real InnerProductSpace

/-- Effective rotation angle `t(β) = 2 arcsin(|sin(β / 2)| sin θ₀)` from Appendix B,
Eq. (`eq:t`, `main.tex:494`). -/
noncomputable def rotAngle (θ₀ β : ℝ) : ℝ :=
  2 * Real.arcsin (|Real.sin (β / 2)| * Real.sin θ₀)

/-- Formula for `rotAngle θ₀ β`. -/
theorem rotAngle_eq (θ₀ β : ℝ) :
    rotAngle θ₀ β = 2 * Real.arcsin (|Real.sin (β / 2)| * Real.sin θ₀) := by rfl

/-! ### Appendix B, Step 1: Optimal `γ*` for fixed `β` (Eqs. (`eq:con_varphi`), (`eq:opt_gamma`)) -/

/-- Exact value `B(β, γ*) = |sin(β / 2)| sin θ₀ √(1 - A(β)) = √(A(β) (1 - A(β)))` at the optimal
oracle phase `γ* = optimalGamma θ₀ φ β`, valid for all `θ₀ ∈ (0, π / 2)` and all `β, φ ∈ ℝ`. -/
theorem coeffB_optimalGamma {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2) (φ β : ℝ) :
    coeffB θ₀ φ β (optimalGamma θ₀ φ β) =
      Real.sqrt (coeffA θ₀ β * (1 - coeffA θ₀ β)) := by
  have hsin₀ : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  have hcos₀ : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₀_lt⟩
  by_cases hsb : Real.sin (β / 2) = 0
  · rw [coeffB_eq, coeffA_eq, hsb]
    simp
  · set u : ℝ := Real.cot (β / 2) * (Real.cos θ₀)⁻¹
    have hφ_eq : φ - optimalGamma θ₀ φ β = Real.arctan u - Real.pi := by
      rw [optimalGamma_eq]; ring
    have hsinφ : Real.sin (φ - optimalGamma θ₀ φ β) = -Real.sin (Real.arctan u) := by
      rw [hφ_eq, Real.sin_sub_pi]
    have hcosφ : Real.cos (φ - optimalGamma θ₀ φ β) = -Real.cos (Real.arctan u) := by
      rw [hφ_eq, Real.cos_sub_pi]
    have h1u_pos : 0 < 1 + u ^ 2 := by positivity
    have hsq1u_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr h1u_pos
    have hC : coeffC θ₀ φ β (optimalGamma θ₀ φ β) =
        -(Real.cos (β / 2) * u + Real.sin (β / 2) * Real.cos θ₀) / Real.sqrt (1 + u ^ 2) := by
      rw [coeffC_eq, hsinφ, hcosφ, Real.sin_arctan, Real.cos_arctan]
      ring
    have hu_eq : u = Real.cos (β / 2) / (Real.sin (β / 2) * Real.cos θ₀) := by
      simp only [u, Real.cot_eq_cos_div_sin]
      field_simp [hsb, hcos₀.ne']
    have h1_sub_A : 1 - coeffA θ₀ β =
        Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2 * Real.cos θ₀ ^ 2 := by
      rw [coeffA_eq]
      have hb := Real.sin_sq_add_cos_sq (β / 2)
      have h0 := Real.sin_sq_add_cos_sq θ₀
      nlinarith
    have h1_sub_A_pos : 0 < 1 - coeffA θ₀ β := by
      rw [h1_sub_A]
      have : 0 < Real.sin (β / 2) ^ 2 * Real.cos θ₀ ^ 2 :=
        mul_pos (sq_pos_of_ne_zero hsb) (sq_pos_of_pos hcos₀)
      nlinarith [sq_nonneg (Real.cos (β / 2))]
    have h1u_eq : 1 + u ^ 2 = (1 - coeffA θ₀ β) / (Real.sin (β / 2) ^ 2 * Real.cos θ₀ ^ 2) := by
      rw [hu_eq, h1_sub_A]
      field_simp [hsb, hcos₀.ne']
      ring
    have hsq1u_eq : Real.sqrt (1 + u ^ 2) =
        Real.sqrt (1 - coeffA θ₀ β) / (|Real.sin (β / 2)| * Real.cos θ₀) := by
      rw [h1u_eq, Real.sqrt_div (le_of_lt h1_sub_A_pos),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hcos₀)]
    have hnum_eq : Real.cos (β / 2) * u + Real.sin (β / 2) * Real.cos θ₀ =
        (1 - coeffA θ₀ β) / (Real.sin (β / 2) * Real.cos θ₀) := by
      rw [hu_eq, h1_sub_A]
      field_simp [hsb, hcos₀.ne']
    have hB_eq : coeffB θ₀ φ β (optimalGamma θ₀ φ β) =
        |Real.sin (β / 2)| * Real.sin θ₀ * Real.sqrt (1 - coeffA θ₀ β) := by
      rw [coeffB_eq, hC, hnum_eq, hsq1u_eq]
      have hsq_ne : Real.sqrt (1 - coeffA θ₀ β) ≠ 0 := (Real.sqrt_pos.mpr h1_sub_A_pos).ne'
      have habs_ne : |Real.sin (β / 2)| ≠ 0 := abs_ne_zero.mpr hsb
      have hsq_mul : Real.sqrt (1 - coeffA θ₀ β) * Real.sqrt (1 - coeffA θ₀ β) =
          1 - coeffA θ₀ β := Real.mul_self_sqrt (le_of_lt h1_sub_A_pos)
      field_simp [hsb, hcos₀.ne', hsq_ne, habs_ne]
      nlinarith [hsq_mul]
    rw [hB_eq, Real.sqrt_mul (coeffA_nonneg θ₀ β), coeffA_eq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hsin₀)]

/-- Global optimality of `γ* = optimalGamma θ₀ φ β` for `B(β, γ)`:
for all `θ₀ ∈ (0, π / 2)` and all `φ, β, γ ∈ ℝ`, `B(β, γ) ≤ B(β, γ*)`. -/
theorem coeffB_le_coeffB_optimalGamma {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (φ β γ : ℝ) :
    coeffB θ₀ φ β γ ≤ coeffB θ₀ φ β (optimalGamma θ₀ φ β) := by
  rw [coeffB_optimalGamma hθ₀_pos hθ₀_lt]
  have hsq : coeffB θ₀ φ β γ ^ 2 ≤ coeffA θ₀ β * (1 - coeffA θ₀ β) := coeffB_sq_le θ₀ φ β γ
  have hnn : 0 ≤ coeffA θ₀ β * (1 - coeffA θ₀ β) :=
    mul_nonneg (coeffA_nonneg θ₀ β) (by linarith [coeffA_le_one θ₀ β])
  have hrhs_sq : Real.sqrt (coeffA θ₀ β * (1 - coeffA θ₀ β)) ^ 2 =
      coeffA θ₀ β * (1 - coeffA θ₀ β) := Real.sq_sqrt hnn
  nlinarith [Real.sqrt_nonneg (coeffA θ₀ β * (1 - coeffA θ₀ β))]

/-- Global optimality of `γ* = optimalGamma θ₀ φ β` for `Δ(β, γ)`:
for all `θ₀ ∈ (0, π / 2)`, `θ ∈ [0, π]`, and all `φ, β, γ ∈ ℝ`, `Δ(β, γ) ≤ Δ(β, γ*)`. -/
theorem increment_le_optimalGamma
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ θ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hθ_lo : 0 ≤ θ) (hθ_hi : θ ≤ Real.pi) (φ β γ : ℝ) :
    increment t tPerp θ₀ θ φ β γ ≤
      increment t tPerp θ₀ θ φ β (optimalGamma θ₀ φ β) := by
  rw [increment_eq_sim ht htp hperp, increment_eq_sim ht htp hperp]
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_lo hθ_hi
  have hB := coeffB_le_coeffB_optimalGamma hθ₀_pos hθ₀_lt φ β γ
  nlinarith

/-- First derivative of
`φ_ ↦ A(β) cos θ + (-sin(β/2) sin θ₀ (cos(β/2) sin φ_ + sin(β/2) cos φ_ cos θ₀)) sin θ`
with respect to `φ_ = φ - γ` (Appendix B, Eq. (`eq:con_varphi`), `main.tex:468`). -/
theorem hasDerivAt_increment_varphi (θ₀ θ β φ_ : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        coeffA θ₀ β * Real.cos θ +
          (-(Real.cos (β / 2) * Real.sin x + Real.sin (β / 2) * Real.cos x * Real.cos θ₀) *
            Real.sin (β / 2) * Real.sin θ₀) * Real.sin θ)
      (-(Real.cos (β / 2) * Real.cos φ_ - Real.sin (β / 2) * Real.sin φ_ * Real.cos θ₀) *
        Real.sin (β / 2) * Real.sin θ₀ * Real.sin θ) φ_ := by
  have hsin := Real.hasDerivAt_sin φ_
  have hcos := Real.hasDerivAt_cos φ_
  have h1 : HasDerivAt
      (fun x : ℝ ↦ Real.cos (β / 2) * Real.sin x + Real.sin (β / 2) * Real.cos x * Real.cos θ₀)
      (Real.cos (β / 2) * Real.cos φ_ + Real.sin (β / 2) * (-Real.sin φ_) * Real.cos θ₀) φ_ :=
    (hsin.const_mul _).add ((hcos.const_mul _).mul_const _)
  have h2 := (((h1.neg.mul_const (Real.sin (β / 2))).mul_const (Real.sin θ₀)).mul_const
    (Real.sin θ)).const_add (coeffA θ₀ β * Real.cos θ)
  convert h2 using 1
  ring

/-- Critical-point characterization (Appendix B, Eq. (`eq:con_varphi`), `main.tex:468`):
when `sin θ₀ ≠ 0`, `sin θ ≠ 0`, `sin(β / 2) ≠ 0`, `cos θ₀ ≠ 0`, and `cos φ_ ≠ 0`,
`∂Δ / ∂φ_ = 0 ↔ tan φ_ = cot(β / 2) sec(θ₀)`. -/
theorem deriv_increment_varphi_eq_zero_iff {θ₀ θ β φ_ : ℝ}
    (hsin₀ : Real.sin θ₀ ≠ 0) (hcos₀ : Real.cos θ₀ ≠ 0) (hsinθ : Real.sin θ ≠ 0)
    (hsinβ : Real.sin (β / 2) ≠ 0) (hcosφ : Real.cos φ_ ≠ 0) :
    -(Real.cos (β / 2) * Real.cos φ_ - Real.sin (β / 2) * Real.sin φ_ * Real.cos θ₀) *
        Real.sin (β / 2) * Real.sin θ₀ * Real.sin θ = 0 ↔
      Real.tan φ_ = Real.cot (β / 2) * (Real.cos θ₀)⁻¹ := by
  rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
  constructor
  · intro h
    have h0 : Real.cos (β / 2) * Real.cos φ_ -
        Real.sin (β / 2) * Real.sin φ_ * Real.cos θ₀ = 0 := by
      have h1 := (mul_eq_zero.mp h).resolve_right hsinθ
      have h2 := (mul_eq_zero.mp h1).resolve_right hsin₀
      have h3 := (mul_eq_zero.mp h2).resolve_right hsinβ
      linarith
    field_simp [hcosφ, hsinβ, hcos₀]
    linarith
  · intro h
    have h0 : Real.sin φ_ * (Real.sin (β / 2) * Real.cos θ₀) = Real.cos (β / 2) * Real.cos φ_ := by
      field_simp [hcosφ, hsinβ, hcos₀] at h
      linarith
    have hsub : Real.cos (β / 2) * Real.cos φ_ -
        Real.sin (β / 2) * Real.sin φ_ * Real.cos θ₀ = 0 := by linarith
    rw [hsub]
    ring

/-- Second derivative test at `φ* = φ - optimalGamma θ₀ φ β` (`main.tex:472`):
`∂²Δ / ∂φ_² |_{φ*} = -B(β, γ*) sin θ < 0` for `θ₀ ∈ (0, π / 2)`, `θ ∈ (0, π)`, `sin(β / 2) ≠ 0`. -/
theorem second_deriv_increment_optimalGamma_neg {θ₀ θ β φ : ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi) (hsinβ : Real.sin (β / 2) ≠ 0) :
    HasDerivAt
      (fun x : ℝ ↦
        -(Real.cos (β / 2) * Real.cos x - Real.sin (β / 2) * Real.sin x * Real.cos θ₀) *
          Real.sin (β / 2) * Real.sin θ₀ * Real.sin θ)
      (-coeffB θ₀ φ β (optimalGamma θ₀ φ β) * Real.sin θ) (φ - optimalGamma θ₀ φ β) ∧
      -coeffB θ₀ φ β (optimalGamma θ₀ φ β) * Real.sin θ < 0 := by
  have hsin₀ : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  have hcos₀ : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₀_lt⟩
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  constructor
  · have hsin := Real.hasDerivAt_sin (φ - optimalGamma θ₀ φ β)
    have hcos := Real.hasDerivAt_cos (φ - optimalGamma θ₀ φ β)
    have h1 := (((((hcos.const_mul (Real.cos (β / 2))).sub
      ((hsin.const_mul (Real.sin (β / 2))).mul_const (Real.cos θ₀))).neg).mul_const
      (Real.sin (β / 2))).mul_const (Real.sin θ₀)).mul_const (Real.sin θ)
    convert h1 using 1
    rw [coeffB_eq, coeffC_eq]
    ring
  · rw [coeffB_optimalGamma hθ₀_pos hθ₀_lt]
    have hA_pos : 0 < coeffA θ₀ β := by
      rw [coeffA_eq]
      exact mul_pos (sq_pos_of_ne_zero hsinβ) (sq_pos_of_pos hsin₀)
    have h1A_pos : 0 < 1 - coeffA θ₀ β := by
      rw [coeffA_eq]
      have h1 : Real.sin (β / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have h2 : Real.sin θ₀ ^ 2 < 1 := by
        have hsc := Real.sin_sq_add_cos_sq θ₀
        have hc2 : 0 < Real.cos θ₀ ^ 2 := sq_pos_of_pos hcos₀
        linarith
      nlinarith [sq_nonneg (Real.sin (β / 2)), sq_nonneg (Real.sin θ₀)]
    have hB_pos : 0 < Real.sqrt (coeffA θ₀ β * (1 - coeffA θ₀ β)) :=
      Real.sqrt_pos.mpr (mul_pos hA_pos h1A_pos)
    nlinarith

/-! ### Appendix B, Eqs. (`eq:con1`), (`eq:con2`), (`eq:res_con2`) and Formalization Note #3 -/

/-- Exact cotangent form of `B(β, γ) > 0` (`eq:con1`):
when `sin θ₀ > 0` and `sin(β / 2) ≠ 0`,
`B(β, γ) > 0 ↔ cot(β / 2) sin(φ - γ) + cos(φ - γ) cos θ₀ < 0`. -/
theorem coeffB_pos_iff_cot {θ₀ : ℝ} (hsin₀ : 0 < Real.sin θ₀) {β : ℝ} (hsinβ : Real.sin (β / 2) ≠ 0)
    (φ γ : ℝ) :
    0 < coeffB θ₀ φ β γ ↔
      Real.cot (β / 2) * Real.sin (φ - γ) + Real.cos (φ - γ) * Real.cos θ₀ < 0 := by
  rw [coeffB_eq, coeffC_eq, Real.cot_eq_cos_div_sin]
  have hsq : 0 < Real.sin (β / 2) ^ 2 := sq_pos_of_ne_zero hsinβ
  have hmul_eq :
      -(Real.cos (β / 2) * Real.sin (φ - γ) +
          Real.sin (β / 2) * Real.cos (φ - γ) * Real.cos θ₀) * Real.sin (β / 2) * Real.sin θ₀ =
        -(Real.sin (β / 2) ^ 2 * Real.sin θ₀) *
          (Real.cos (β / 2) / Real.sin (β / 2) * Real.sin (φ - γ) +
            Real.cos (φ - γ) * Real.cos θ₀) := by
    field_simp [hsinβ]
  rw [hmul_eq]
  have hpos : 0 < Real.sin (β / 2) ^ 2 * Real.sin θ₀ := mul_pos hsq hsin₀
  constructor <;> intro h <;> nlinarith

/-- Exact cotangent form of `Δ(β, γ) > 0` (Appendix B, Eq. (`eq:con2`), `main.tex:479`):
Eq. (`eq:con2`) is equivalent to `Δ(β, γ) > 0` (not `B(β, γ) > 0`). -/
theorem increment_pos_iff_cot
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ θ β : ℝ} (hsin₀ : 0 < Real.sin θ₀) (hsinθ : 0 < Real.sin θ)
    (hsinβ : Real.sin (β / 2) ≠ 0) (φ γ : ℝ) :
    0 < increment t tPerp θ₀ θ φ β γ ↔
      Real.cot (β / 2) * Real.sin (φ - γ) + Real.cos (φ - γ) * Real.cos θ₀ <
        Real.sin θ₀ * Real.cot θ := by
  rw [increment_eq_sim ht htp hperp, coeffA_eq, coeffB_eq, coeffC_eq,
    Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  have hpos : 0 < Real.sin (β / 2) ^ 2 * Real.sin θ₀ * Real.sin θ :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hsinβ) hsin₀) hsinθ
  have heq :
      Real.sin (β / 2) ^ 2 * Real.sin θ₀ ^ 2 * Real.cos θ +
          -(Real.cos (β / 2) * Real.sin (φ - γ) +
              Real.sin (β / 2) * Real.cos (φ - γ) * Real.cos θ₀) *
            Real.sin (β / 2) * Real.sin θ₀ * Real.sin θ =
        (Real.sin (β / 2) ^ 2 * Real.sin θ₀ * Real.sin θ) *
          (Real.sin θ₀ * (Real.cos θ / Real.sin θ) -
            (Real.cos (β / 2) / Real.sin (β / 2) * Real.sin (φ - γ) +
              Real.cos (φ - γ) * Real.cos θ₀)) := by
    field_simp [hsinβ, hsinθ.ne']
    ring
  rw [heq]
  constructor <;> intro h <;> nlinarith

/-- **Formalization Note #3 counterexample (Eqs. (`eq:con1`), (`eq:con2`), `main.tex:478-479`)**:
for 2-qubit search (`N = 4`, `θ₀ = π / 3`), at `θ = π / 6`, `β = π`, `φ = 0`, `γ = 0`,
Eq. (`eq:con2`) holds (`1 / 2 < 3 / 2`) while `B(π, 0) < 0`. -/
theorem appendixB_con2_not_equiv_coeffB_pos :
    Real.cot (Real.pi / 2) * Real.sin (0 - 0) +
        Real.cos (0 - 0) * Real.cos (uniformInitAngle 4) <
      Real.sin (uniformInitAngle 4) * Real.cot (Real.pi / 6) ∧
      coeffB (uniformInitAngle 4) 0 Real.pi 0 < 0 := by
  have hsin4 : Real.sin (uniformInitAngle 4) = Real.sqrt 3 / 2 := by
    rw [sin_uniformInitAngle (by norm_num)]
    norm_num
    ring
  have hcos4 : Real.cos (uniformInitAngle 4) = 1 / 2 := by
    rw [cos_uniformInitAngle (by norm_num)]
    norm_num
  constructor
  · rw [sub_self, Real.sin_zero, Real.cos_zero, mul_zero, zero_add, one_mul, hcos4, hsin4,
      Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  · rw [coeffB_eq, coeffC_eq, sub_self, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two,
      Real.cos_pi_div_two, hcos4, hsin4]
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith

/-- **Formalization Note #3 counterexample (Eq. (`eq:res_con2`), `main.tex:484`)**:
for `θ ∈ (0, π / 2]`, `Δ(β, γ*) > 0` can hold even when `|sin(β / 2)| > |sin θ / sin θ₀|`.
Witness on 2 qubits (`N = 4`, `θ₀ = π / 3`): at `θ = π / 6`, `β = π`, `Δ(π, γ*) > 0` while
`|sin(π / 2)| = 1 > |sin(π / 6) / sin(π / 3)| = 1 / √3`. -/
theorem appendixB_res_con2_counterexample
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0) :
    0 < increment t tPerp (uniformInitAngle 4) (Real.pi / 6) 0 Real.pi
        (optimalGamma (uniformInitAngle 4) 0 Real.pi) ∧
      |Real.sin (Real.pi / 6) / Real.sin (uniformInitAngle 4)| < |Real.sin (Real.pi / 2)| := by
  have hsin4 : Real.sin (uniformInitAngle 4) = Real.sqrt 3 / 2 := by
    rw [sin_uniformInitAngle (by norm_num)]; norm_num; ring
  have hcos4 : Real.cos (uniformInitAngle 4) = 1 / 2 := by
    rw [cos_uniformInitAngle (by norm_num)]; norm_num
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor
  · rw [increment_eq_sim ht htp hperp,
      coeffB_optimalGamma (uniformInitAngle_mem_Ioc (by norm_num)).1
        (uniformInitAngle_lt_pi_div_two (by norm_num)), coeffA_eq, Real.sin_pi_div_two, hsin4,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hA_val : (1 : ℝ) ^ 2 * (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by nlinarith
    rw [hA_val]
    have hsq_pos : 0 < Real.sqrt ((3 / 4 : ℝ) * (1 - 3 / 4)) := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  · rw [Real.sin_pi_div_two, Real.sin_pi_div_six, hsin4, abs_one]
    have hdiv : (1 / 2 : ℝ) / (Real.sqrt 3 / 2) = (Real.sqrt 3)⁻¹ := by
      field_simp [hsq3.ne']
    rw [hdiv, abs_of_pos (inv_pos.mpr hsq3), inv_lt_one₀ hsq3]
    nlinarith

/-! ### Appendix B, Step 2: Effective rotation angle `t(β)` and Eq. (`eq:conv_inc`) -/

/-- Range `rotAngle θ₀ β ∈ [0, 2 θ₀]` for `θ₀ ∈ [0, π / 2]` (Appendix B, `main.tex:492`). -/
theorem rotAngle_mem_Icc {θ₀ : ℝ} (hθ₀_lo : 0 ≤ θ₀) (hθ₀_hi : θ₀ ≤ Real.pi / 2) (β : ℝ) :
    0 ≤ rotAngle θ₀ β ∧ rotAngle θ₀ β ≤ 2 * θ₀ := by
  rw [rotAngle_eq]
  have hsin_nn : 0 ≤ Real.sin θ₀ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₀_lo (by linarith [Real.pi_pos])
  have hprod_nn : 0 ≤ |Real.sin (β / 2)| * Real.sin θ₀ := mul_nonneg (abs_nonneg _) hsin_nn
  have hprod_le : |Real.sin (β / 2)| * Real.sin θ₀ ≤ Real.sin θ₀ := by
    calc |Real.sin (β / 2)| * Real.sin θ₀ ≤ 1 * Real.sin θ₀ :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) hsin_nn
      _ = Real.sin θ₀ := one_mul _
  have harcsin_le : Real.arcsin (|Real.sin (β / 2)| * Real.sin θ₀) ≤ θ₀ := by
    calc Real.arcsin (|Real.sin (β / 2)| * Real.sin θ₀) ≤ Real.arcsin (Real.sin θ₀) :=
          Real.arcsin_le_arcsin hprod_le
      _ = θ₀ := Real.arcsin_sin (by linarith [Real.pi_pos]) hθ₀_hi
  exact ⟨by linarith [Real.arcsin_nonneg.mpr hprod_nn], by linarith⟩

/-- **Appendix B, Eq. (`eq:t`), `main.tex:494`**: `sin(t / 2) = |sin(β / 2)| sin θ₀`. -/
theorem sin_half_rotAngle {θ₀ : ℝ} (hθ₀_lo : 0 ≤ θ₀) (hθ₀_hi : θ₀ ≤ Real.pi / 2) (β : ℝ) :
    Real.sin (rotAngle θ₀ β / 2) = |Real.sin (β / 2)| * Real.sin θ₀ := by
  rw [rotAngle_eq, mul_div_cancel_left₀ _ two_ne_zero]
  have hsin_nn : 0 ≤ Real.sin θ₀ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₀_lo (by linarith [Real.pi_pos])
  have hprod_nn : 0 ≤ |Real.sin (β / 2)| * Real.sin θ₀ := mul_nonneg (abs_nonneg _) hsin_nn
  have hprod_le : |Real.sin (β / 2)| * Real.sin θ₀ ≤ 1 := by
    calc |Real.sin (β / 2)| * Real.sin θ₀ ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one _) (Real.sin_le_one θ₀) hsin_nn zero_le_one
      _ = 1 := one_mul 1
  exact Real.sin_arcsin (by linarith) hprod_le

/-- `cos(t / 2) = √(1 - A(β))`. -/
theorem cos_half_rotAngle (θ₀ β : ℝ) :
    Real.cos (rotAngle θ₀ β / 2) = Real.sqrt (1 - coeffA θ₀ β) := by
  rw [rotAngle_eq, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arcsin, mul_pow, sq_abs, coeffA_eq]

/-- **Appendix B, Eq. (`eq:conv_inc`), `main.tex:516`**:
at the optimal oracle phase `γ*`, `Δ(β, γ*) = (cos θ - cos(θ + t(β))) / 2`. -/
theorem increment_optimalGamma_eq_half_cos_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2) (θ φ β : ℝ) :
    increment t tPerp θ₀ θ φ β (optimalGamma θ₀ φ β) =
      (Real.cos θ - Real.cos (θ + rotAngle θ₀ β)) / 2 := by
  rw [increment_eq_sim ht htp hperp, coeffB_optimalGamma hθ₀_pos hθ₀_lt]
  set r : ℝ := rotAngle θ₀ β
  have hsin_r : Real.sin (r / 2) = |Real.sin (β / 2)| * Real.sin θ₀ :=
    sin_half_rotAngle (le_of_lt hθ₀_pos) (le_of_lt hθ₀_lt) β
  have hcos_r : Real.cos (r / 2) = Real.sqrt (1 - coeffA θ₀ β) :=
    cos_half_rotAngle θ₀ β
  have hsin₀ : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  have hA : coeffA θ₀ β = (1 - Real.cos r) / 2 := by
    have h1 : coeffA θ₀ β = Real.sin (r / 2) ^ 2 := by
      rw [hsin_r, mul_pow, sq_abs, coeffA_eq]
    have h2 := Real.cos_two_mul (r / 2)
    rw [show 2 * (r / 2) = r by ring] at h2
    have hsc := Real.sin_sq_add_cos_sq (r / 2)
    nlinarith
  have hB : Real.sqrt (coeffA θ₀ β * (1 - coeffA θ₀ β)) = Real.sin r / 2 := by
    rw [Real.sqrt_mul (coeffA_nonneg θ₀ β), ← hcos_r, coeffA_eq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hsin₀), ← hsin_r]
    have h2 := Real.sin_two_mul (r / 2)
    rw [show 2 * (r / 2) = r by ring] at h2
    linarith
  rw [hB, hA, Real.cos_add]
  ring

/-- Sharp product form of Appendix B, Eq. (`eq:inc_opt_gamma`):
`Δ(β, γ*) = sin(θ + t(β) / 2) sin(t(β) / 2)` (repairing the printed `sin(t + θ / 2) sin t` typo
at `main.tex:498`). -/
theorem increment_optimalGamma_eq_sin_mul_sin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2) (θ φ β : ℝ) :
    increment t tPerp θ₀ θ φ β (optimalGamma θ₀ φ β) =
      Real.sin (θ + rotAngle θ₀ β / 2) * Real.sin (rotAngle θ₀ β / 2) := by
  rw [increment_optimalGamma_eq_half_cos_sub ht htp hperp hθ₀_pos hθ₀_lt]
  have h1 := Real.cos_sub (θ + rotAngle θ₀ β / 2) (rotAngle θ₀ β / 2)
  have h2 := Real.cos_add (θ + rotAngle θ₀ β / 2) (rotAngle θ₀ β / 2)
  rw [show θ + rotAngle θ₀ β / 2 - rotAngle θ₀ β / 2 = θ by ring] at h1
  rw [show θ + rotAngle θ₀ β / 2 + rotAngle θ₀ β / 2 = θ + rotAngle θ₀ β by ring] at h2
  linarith

/-- **Formalization Note #4 counterexample (Eq. (`eq:inc_opt_gamma`), `main.tex:498`)**:
at `N = 4` (`θ₀ = π / 3`), `θ = π / 3`, `β = π`, `t(π) = 2 π / 3`, the exact increment is
`Δ(π, γ*) = 3 / 4`, whereas the printed expression `sin(t + θ / 2) sin t` evaluates to `√3 / 4`. -/
theorem appendixB_eq_inc_opt_gamma_counterexample
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0) :
    increment t tPerp (uniformInitAngle 4) (Real.pi / 3) 0 Real.pi
        (optimalGamma (uniformInitAngle 4) 0 Real.pi) ≠
      Real.sin (rotAngle (uniformInitAngle 4) Real.pi + (Real.pi / 3) / 2) *
        Real.sin (rotAngle (uniformInitAngle 4) Real.pi) := by
  have hθ₀ : uniformInitAngle 4 = Real.pi / 3 := by
    rw [uniformInitAngle_eq]
    have hsq4 : Real.sqrt (4 : ℕ) = 2 := by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq4, show (2 : ℝ)⁻¹ = Real.sin (Real.pi / 6) by rw [Real.sin_pi_div_six]; norm_num,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  have hrot : rotAngle (Real.pi / 3) Real.pi = 2 * Real.pi / 3 := by
    rw [rotAngle_eq, Real.sin_pi_div_two, abs_one, one_mul,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  rw [increment_optimalGamma_eq_half_cos_sub ht htp hperp
    (uniformInitAngle_mem_Ioc (by norm_num)).1 (uniformInitAngle_lt_pi_div_two (by norm_num)),
    hθ₀, hrot]
  rw [show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring, Real.cos_pi_div_three, Real.cos_pi,
    show 2 * Real.pi / 3 + Real.pi / 3 / 2 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_six, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]
  intro h
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- Sharp repair of Eq. (`eq:res_con2`) on `θ ∈ (π / 2, π)`:
for `θ₀ ∈ (0, π / 2)` and `θ ∈ (π / 2, π)`, `Δ(β, γ*) ≥ 0` holds iff
`|sin(β / 2)| ≤ |sin θ / sin θ₀|`. -/
theorem increment_optimalGamma_nonneg_iff_of_gt_pi_div_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ θ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hθ_gt : Real.pi / 2 < θ) (hθ_lt : θ < Real.pi) (φ β : ℝ) :
    0 ≤ increment t tPerp θ₀ θ φ β (optimalGamma θ₀ φ β) ↔
      |Real.sin (β / 2)| ≤ |Real.sin θ / Real.sin θ₀| := by
  rw [increment_optimalGamma_eq_sin_mul_sin ht htp hperp hθ₀_pos hθ₀_lt]
  have hsin₀ : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ_lt
  have hrot := rotAngle_mem_Icc (le_of_lt hθ₀_pos) (le_of_lt hθ₀_lt) β
  have hsin_half : Real.sin (rotAngle θ₀ β / 2) = |Real.sin (β / 2)| * Real.sin θ₀ :=
    sin_half_rotAngle (le_of_lt hθ₀_pos) (le_of_lt hθ₀_lt) β
  rw [abs_of_pos (div_pos hsinθ hsin₀), le_div_iff₀ hsin₀, ← hsin_half]
  -- Compare `sin(θ + r / 2) * sin(r / 2) ≥ 0` with `sin(r / 2) ≤ sin θ`
  have hr_le : rotAngle θ₀ β / 2 ≤ Real.pi / 2 := by linarith
  have hsin_r_nn : 0 ≤ Real.sin (rotAngle θ₀ β / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hpi_sub : Real.sin (Real.pi - θ) = Real.sin θ := Real.sin_pi_sub θ
  have hpi_sub_mem : 0 ≤ Real.pi - θ ∧ Real.pi - θ ≤ Real.pi / 2 := ⟨by linarith, by linarith⟩
  have hiff_angle :
      rotAngle θ₀ β / 2 ≤ Real.pi - θ ↔ Real.sin (rotAngle θ₀ β / 2) ≤ Real.sin θ := by
    rw [← hpi_sub]
    constructor
    · intro h
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpi_sub_mem.2 h
    · intro h
      by_contra hlt
      push Not at hlt
      have hstrict : Real.sin (Real.pi - θ) < Real.sin (rotAngle θ₀ β / 2) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hr_le hlt
      linarith
  rw [← hiff_angle]
  constructor
  · intro hprod
    by_contra hgt
    push Not at hgt
    have hr_pos : 0 < rotAngle θ₀ β / 2 := by linarith
    have hsin_r_pos : 0 < Real.sin (rotAngle θ₀ β / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hr_pos (by linarith [Real.pi_pos])
    have hsum_gt : Real.pi < θ + rotAngle θ₀ β / 2 := by linarith
    have hsum_lt : θ + rotAngle θ₀ β / 2 < 2 * Real.pi := by linarith [Real.pi_pos]
    have hsin_neg : Real.sin (θ + rotAngle θ₀ β / 2) < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < θ + rotAngle θ₀ β / 2 - Real.pi by linarith)
        (show θ + rotAngle θ₀ β / 2 - Real.pi < Real.pi by linarith)
      rw [Real.sin_sub_pi] at h
      linarith
    nlinarith
  · intro hle
    have hsin_sum_nn : 0 ≤ Real.sin (θ + rotAngle θ₀ β / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
    exact mul_nonneg hsin_sum_nn hsin_r_nn

/-- Derivative of `r ↦ (cos θ - cos(θ + r)) / 2` vanishes at `r = π - θ` with second derivative
`-1 / 2 < 0` (Appendix B, Eq. (`eq:con_t`), `main.tex:504-509`). -/
theorem hasDerivAt_half_cos_sub (θ r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (Real.cos θ - Real.cos (θ + x)) / 2) (Real.sin (θ + r) / 2) r ∧
      HasDerivAt (fun x : ℝ ↦ Real.sin (θ + x) / 2) (Real.cos (θ + r) / 2) r := by
  have hadd : HasDerivAt (fun x : ℝ ↦ θ + x) 1 r := (hasDerivAt_id r).const_add θ
  constructor
  · have hc : HasDerivAt (fun x : ℝ ↦ Real.cos (θ + x)) (-Real.sin (θ + r) * 1) r :=
      (Real.hasDerivAt_cos (θ + r)).comp r hadd
    convert ((hc.const_sub (Real.cos θ)).div_const 2) using 1
    ring
  · have hs : HasDerivAt (fun x : ℝ ↦ Real.sin (θ + x)) (Real.cos (θ + r) * 1) r :=
      (Real.hasDerivAt_sin (θ + r)).comp r hadd
    convert (hs.div_const 2) using 1
    ring

/-! ### Proposition 2: Optimal QAAOs in both regimes (`main.tex:308-317`, Eq. (`eq:opt`)) -/

/-- **Proposition 2 (far-target regime `θ ∈ [0, π - 2 θ₀]`, `main.tex:308`)**:
for `θ₀ ∈ (0, π / 2)` and `θ ∈ [0, π - 2 θ₀]`, the maximal single-step increment over all
`(β, γ) ∈ ℝ²` is `(cos θ - cos(θ + 2 θ₀)) / 2 = sin θ₀ sin(θ + θ₀)`, attained at
`β = ±π` and `γ = φ - π` (and `γ = φ + π`). For `φ = 0`, this is the Grover iteration `G(π, π)`. -/
theorem proposition2_far_regime
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ θ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hθ_lo : 0 ≤ θ) (hθ_hi : θ ≤ Real.pi - 2 * θ₀) (φ : ℝ) :
    (∀ β γ : ℝ,
      increment t tPerp θ₀ θ φ β γ ≤ Real.sin θ₀ * Real.sin (θ + θ₀)) ∧
    increment t tPerp θ₀ θ φ Real.pi (φ - Real.pi) = Real.sin θ₀ * Real.sin (θ + θ₀) ∧
    increment t tPerp θ₀ θ φ (-Real.pi) (φ - Real.pi) = Real.sin θ₀ * Real.sin (θ + θ₀) := by
  have htrig : (Real.cos θ - Real.cos (θ + 2 * θ₀)) / 2 = Real.sin θ₀ * Real.sin (θ + θ₀) := by
    have h1 := Real.cos_sub (θ + θ₀) θ₀
    have h2 := Real.cos_add (θ + θ₀) θ₀
    rw [show θ + θ₀ - θ₀ = θ by ring] at h1
    rw [show θ + θ₀ + θ₀ = θ + 2 * θ₀ by ring] at h2
    linarith
  refine ⟨fun β γ ↦ ?_, ?_, ?_⟩
  · calc increment t tPerp θ₀ θ φ β γ
        ≤ increment t tPerp θ₀ θ φ β (optimalGamma θ₀ φ β) :=
          increment_le_optimalGamma ht htp hperp hθ₀_pos hθ₀_lt hθ_lo (by linarith) φ β γ
      _ = (Real.cos θ - Real.cos (θ + rotAngle θ₀ β)) / 2 :=
          increment_optimalGamma_eq_half_cos_sub ht htp hperp hθ₀_pos hθ₀_lt θ φ β
      _ ≤ (Real.cos θ - Real.cos (θ + 2 * θ₀)) / 2 := by
          have hrot := rotAngle_mem_Icc (le_of_lt hθ₀_pos) (le_of_lt hθ₀_lt) β
          have hcos_le : Real.cos (θ + 2 * θ₀) ≤ Real.cos (θ + rotAngle θ₀ β) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
          linarith
      _ = Real.sin θ₀ * Real.sin (θ + θ₀) := htrig
  · rw [increment_eq_sim ht htp hperp, coeffA_eq, coeffB_eq, coeffC_eq,
      show φ - (φ - Real.pi) = Real.pi by ring, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.sin_pi, Real.cos_pi, Real.sin_add]
    ring
  · rw [increment_eq_sim ht htp hperp, coeffA_eq, coeffB_eq, coeffC_eq,
      show φ - (φ - Real.pi) = Real.pi by ring, show -Real.pi / 2 = -(Real.pi / 2) by ring,
      Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.sin_pi, Real.cos_pi, Real.sin_add]
    ring

/-- **Proposition 2 (near-target regime `θ ∈ [π - 2 θ₀, π]`, Eq. (`eq:opt`), `main.tex:308-312`)**:
for `θ₀ ∈ (0, π / 2)` and `θ ∈ [π - 2 θ₀, π]`, the maximal single-step increment over all
`(β, γ) ∈ ℝ²` is `cos²(θ / 2) = 1 - sin²(θ / 2)`, attained at BOTH optimal parameter branches
`β* = ±optimalBeta θ₀ θ = ±2 arcsin(cos(θ / 2) csc θ₀)` and `γ* = optimalGamma θ₀ φ β*`. -/
theorem proposition2_near_regime
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ θ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hθ_lo : Real.pi - 2 * θ₀ ≤ θ) (hθ_hi : θ ≤ Real.pi) (φ : ℝ) :
    (∀ β γ : ℝ, increment t tPerp θ₀ θ φ β γ ≤ Real.cos (θ / 2) ^ 2) ∧
    increment t tPerp θ₀ θ φ (optimalBeta θ₀ θ)
        (optimalGamma θ₀ φ (optimalBeta θ₀ θ)) = Real.cos (θ / 2) ^ 2 ∧
    increment t tPerp θ₀ θ φ (-optimalBeta θ₀ θ)
        (optimalGamma θ₀ φ (-optimalBeta θ₀ θ)) = Real.cos (θ / 2) ^ 2 := by
  have hsin₀ : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  have hcos_half_nn : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_half_le : Real.cos (θ / 2) ≤ Real.sin θ₀ := by
    have h1 : Real.cos (θ / 2) = Real.sin ((Real.pi - θ) / 2) := by
      rw [show (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 by ring, Real.sin_pi_div_two_sub]
    rw [h1]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_of_lt hθ₀_lt)
      (by linarith)
  have harg_mem : 0 ≤ Real.cos (θ / 2) * (Real.sin θ₀)⁻¹ ∧
      Real.cos (θ / 2) * (Real.sin θ₀)⁻¹ ≤ 1 :=
    ⟨mul_nonneg hcos_half_nn (inv_nonneg.mpr (le_of_lt hsin₀)),
      by rw [← div_eq_mul_inv]; exact (div_le_one hsin₀).mpr hcos_half_le⟩
  have hrot_pos : rotAngle θ₀ (optimalBeta θ₀ θ) = Real.pi - θ := by
    rw [rotAngle_eq, optimalBeta_eq, mul_div_cancel_left₀ _ two_ne_zero,
      Real.sin_arcsin (by linarith [harg_mem.1]) harg_mem.2, abs_of_nonneg harg_mem.1,
      mul_assoc, inv_mul_cancel₀ hsin₀.ne', mul_one]
    have h1 : Real.cos (θ / 2) = Real.sin ((Real.pi - θ) / 2) := by
      rw [show (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 by ring, Real.sin_pi_div_two_sub]
    rw [h1, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]
    ring
  have hrot_neg : rotAngle θ₀ (-optimalBeta θ₀ θ) = Real.pi - θ := by
    rw [rotAngle_eq, neg_div, Real.sin_neg, abs_neg, ← rotAngle_eq, hrot_pos]
  have hcos_sq : (Real.cos θ - Real.cos Real.pi) / 2 = Real.cos (θ / 2) ^ 2 := by
    rw [Real.cos_pi]
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  refine ⟨fun β γ ↦ ?_, ?_, ?_⟩
  · calc increment t tPerp θ₀ θ φ β γ
        ≤ increment t tPerp θ₀ θ φ β (optimalGamma θ₀ φ β) :=
          increment_le_optimalGamma ht htp hperp hθ₀_pos hθ₀_lt (by linarith) hθ_hi φ β γ
      _ = (Real.cos θ - Real.cos (θ + rotAngle θ₀ β)) / 2 :=
          increment_optimalGamma_eq_half_cos_sub ht htp hperp hθ₀_pos hθ₀_lt θ φ β
      _ ≤ (Real.cos θ - Real.cos Real.pi) / 2 := by
          rw [Real.cos_pi]; linarith [Real.neg_one_le_cos (θ + rotAngle θ₀ β)]
      _ = Real.cos (θ / 2) ^ 2 := hcos_sq
  · rw [increment_optimalGamma_eq_half_cos_sub ht htp hperp hθ₀_pos hθ₀_lt, hrot_pos,
      show θ + (Real.pi - θ) = Real.pi by ring, hcos_sq]
  · rw [increment_optimalGamma_eq_half_cos_sub ht htp hperp hθ₀_pos hθ₀_lt, hrot_neg,
      show θ + (Real.pi - θ) = Real.pi by ring, hcos_sq]

/-- **Proposition 2 (exact target transformation in the near-target regime)**:
for `θ₀ ∈ (0, π / 2)` and `θ ∈ [π - 2 θ₀, π]`, BOTH branches `(±β*, γ*)` of Eq. (`eq:opt`)
transform `|s(θ, φ)⟩` to `|t⟩` with probability `1` (i.e., equal to `|t⟩` up to global phase). -/
theorem proposition2_near_exact_target
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ θ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hθ_lo : Real.pi - 2 * θ₀ ≤ θ) (hθ_hi : θ ≤ Real.pi) (φ : ℝ) :
    (∃ α : ℝ,
      qaaoOp (twoDimState t tPerp θ₀ 0) t (optimalBeta θ₀ θ)
        (optimalGamma θ₀ φ (optimalBeta θ₀ θ)) (twoDimState t tPerp θ φ) =
        Complex.exp (Complex.I * α) • t) ∧
    (∃ α : ℝ,
      qaaoOp (twoDimState t tPerp θ₀ 0) t (-optimalBeta θ₀ θ)
        (optimalGamma θ₀ φ (-optimalBeta θ₀ θ)) (twoDimState t tPerp θ φ) =
        Complex.exp (Complex.I * α) • t) := by
  have hnear := proposition2_near_regime ht htp hperp hθ₀_pos hθ₀_lt hθ_lo hθ_hi φ
  have hs₀ : ‖twoDimState t tPerp θ₀ 0‖ = 1 := norm_twoDimState ht htp hperp θ₀ 0
  have hψ : ‖twoDimState t tPerp θ φ‖ = 1 := norm_twoDimState ht htp hperp θ φ
  constructor
  · rw [← targetProb_eq_one_iff_exists_phase ht (by rw [norm_qaaoOp hs₀ ht, hψ])]
    have hinc := hnear.2.1
    rw [increment_eq, targetProb_twoDimState ht hperp] at hinc
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  · rw [← targetProb_eq_one_iff_exists_phase ht (by rw [norm_qaaoOp hs₀ ht, hψ])]
    have hinc := hnear.2.2
    rw [increment_eq, targetProb_twoDimState ht hperp] at hinc
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-! ### Stepwise angle cap and query-count optimality over all `G(β_i, γ_i)` sequences -/

/-- Every unit vector in `span_ℂ { |t⟩, |t^⊥⟩ }` equals `e^{i α} |s(θ, φ)⟩` for some
`α, φ ∈ ℝ` and `θ ∈ [0, π]`. -/
private theorem exists_twoDimState_of_mem_span
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {ψ : E} (hψ : ‖ψ‖ = 1) (hspan : ∃ a b : ℂ, ψ = a • t + b • tPerp) :
    ∃ (α θ φ : ℝ), 0 ≤ θ ∧ θ ≤ Real.pi ∧
      ψ = Complex.exp (Complex.I * α) • twoDimState t tPerp θ φ := by
  rcases hspan with ⟨a, b, rfl⟩
  have hnorm_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h1 : ((‖a • t + b • tPerp‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hψ]; simp
    have h2 : ((‖a • t + b • tPerp‖ ^ 2 : ℝ) : ℂ) =
        ⟪a • t + b • tPerp, a • t + b • tPerp⟫_ℂ := by simp
    rw [h2] at h1
    have hperp' : ⟪tPerp, t⟫_ℂ = 0 := by rw [← inner_conj_symm, hperp, map_zero]
    have htt : ⟪t, t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ht]; simp
    have htpp : ⟪tPerp, tPerp⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, htp]; simp
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hperp, hperp', htt, htpp, mul_zero, add_zero, zero_add, mul_one] at h1
    have ha : a * (starRingEnd ℂ) a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hb : b * (starRingEnd ℂ) b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [ha, hb, ← Complex.ofReal_add, ← Complex.ofReal_one, Complex.ofReal_inj] at h1
    exact h1
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, sq_nonneg ‖b‖]
  set θ : ℝ := 2 * Real.arcsin ‖a‖
  have hθ_lo : 0 ≤ θ := by linarith [Real.arcsin_nonneg.mpr (norm_nonneg a)]
  have hθ_hi : θ ≤ Real.pi := by linarith [Real.arcsin_le_pi_div_two ‖a‖]
  have hsin_θ : Real.sin (θ / 2) = ‖a‖ := by
    rw [show θ / 2 = Real.arcsin ‖a‖ by simp [θ]]
    exact Real.sin_arcsin (by linarith [norm_nonneg a]) ha_le
  have hcos_θ : Real.cos (θ / 2) = ‖b‖ := by
    rw [show θ / 2 = Real.arcsin ‖a‖ by simp [θ], Real.cos_arcsin]
    have hsub : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq (norm_nonneg b)]
  refine ⟨Complex.arg b, θ, Complex.arg a - Complex.arg b, hθ_lo, hθ_hi, ?_⟩
  rw [twoDimState_eq, smul_add, smul_smul, smul_smul, hsin_θ, hcos_θ]
  have hpol_a : Complex.exp (Complex.I * Complex.arg a) * (‖a‖ : ℂ) = a := by
    have h := Complex.norm_mul_exp_arg_mul_I a
    rw [mul_comm (Complex.arg a : ℂ) Complex.I] at h
    rw [mul_comm]
    exact h
  have hpol_b : Complex.exp (Complex.I * Complex.arg b) * (‖b‖ : ℂ) = b := by
    have h := Complex.norm_mul_exp_arg_mul_I b
    rw [mul_comm (Complex.arg b : ℂ) Complex.I] at h
    rw [mul_comm]
    exact h
  congr 1
  · congr 1
    calc a = Complex.exp (Complex.I * Complex.arg a) * (‖a‖ : ℂ) := hpol_a.symm
      _ = Complex.exp (Complex.I * Complex.arg b) *
            (Complex.exp (Complex.I * ↑(Complex.arg a - Complex.arg b)) * (‖a‖ : ℂ)) := by
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
  · congr 1
    exact hpol_b.symm

/-- Every `qaaoOp` preserves the two-dimensional subspace `span_ℂ { |t⟩, |t^⊥⟩ }`. -/
private theorem qaaoOp_mem_span
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    (θ₀ β γ : ℝ) {ψ : E} (hspan : ∃ a b : ℂ, ψ = a • t + b • tPerp) :
    ∃ a' b' : ℂ, qaaoOp (twoDimState t tPerp θ₀ 0) t β γ ψ = a' • t + b' • tPerp := by
  rcases hspan with ⟨a, b, rfl⟩
  set s₀ := twoDimState t tPerp θ₀ 0
  have hs₀ : ‖s₀‖ = 1 := norm_twoDimState ht htp hperp θ₀ 0
  have horacle : oracleOp t γ (a • t + b • tPerp) =
      (a * Complex.exp (-Complex.I * γ)) • t + b • tPerp := by
    rw [oracleOp_eq, map_add, map_smul, map_smul, phaseShiftOp_self ht,
      phaseShiftOp_of_inner_zero ht hperp, smul_smul]
  rw [qaaoOp_apply, horacle, diffusionOp_eq, phaseShiftOp_apply hs₀]
  set c : ℂ := (Complex.exp (-Complex.I * β) - 1) *
    ⟪s₀, (a * Complex.exp (-Complex.I * γ)) • t + b • tPerp⟫_ℂ
  refine ⟨a * Complex.exp (-Complex.I * γ) + c * (Real.sin (θ₀ / 2) : ℂ),
    b + c * (Real.cos (θ₀ / 2) : ℂ), ?_⟩
  have hs₀_eq : s₀ = (Real.sin (θ₀ / 2) : ℂ) • t + (Real.cos (θ₀ / 2) : ℂ) • tPerp := by
    simp [s₀, twoDimState_eq]
  rw [smul_smul]
  change (a * Complex.exp (-Complex.I * γ)) • t + b • tPerp + c • s₀ = _
  rw [hs₀_eq]
  module

/-- **Stepwise angle cap over arbitrary generalized-Grover sequences**:
starting from `|s₀⟩ = |s(θ₀, 0)⟩` with `θ₀ ∈ (0, π / 2)`, after ANY `k` operators
`G(β_1, γ_1), …, G(β_k, γ_k)` with `(2 k + 1) θ₀ ≤ π`, the target probability is at most
`sin²((2 k + 1) θ₀ / 2)`. -/
theorem proposition2_seq_targetProb_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (params : List (ℝ × ℝ))
    (hbound : (2 * (params.length : ℝ) + 1) * θ₀ ≤ Real.pi) :
    targetProb t (applyQAAOSeq (twoDimState t tPerp θ₀ 0) t params (twoDimState t tPerp θ₀ 0)) ≤
      Real.sin ((2 * (params.length : ℝ) + 1) * θ₀ / 2) ^ 2 := by
  set s₀ := twoDimState t tPerp θ₀ 0
  have hs₀ : ‖s₀‖ = 1 := norm_twoDimState ht htp hperp θ₀ 0
  have hgen : ∀ (ps : List (ℝ × ℝ)),
      (2 * (ps.length : ℝ) + 1) * θ₀ ≤ Real.pi →
      (∃ a b : ℂ, applyQAAOSeq s₀ t ps s₀ = a • t + b • tPerp) ∧
      targetProb t (applyQAAOSeq s₀ t ps s₀) ≤
        Real.sin ((2 * (ps.length : ℝ) + 1) * θ₀ / 2) ^ 2 := by
    intro ps
    induction ps using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨⟨(Real.sin (θ₀ / 2) : ℂ), (Real.cos (θ₀ / 2) : ℂ),
        by simp [s₀, twoDimState_eq]⟩, ?_⟩
      simp only [applyQAAOSeq_nil, List.length_nil, Nat.cast_zero, mul_zero, zero_add, one_mul,
        s₀, targetProb_twoDimState ht hperp, le_refl]
    | append_singleton qs p ih =>
      intro hlen
      have hlen_qs : (2 * (qs.length : ℝ) + 1) * θ₀ ≤ Real.pi - 2 * θ₀ := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hlen
        linarith
      obtain ⟨hspan_qs, hprob_qs⟩ := ih (by linarith)
      rw [applyQAAOSeq_append, applyQAAOSeq_cons, applyQAAOSeq_nil]
      refine ⟨qaaoOp_mem_span ht htp hperp θ₀ p.1 p.2 hspan_qs, ?_⟩
      have hnorm_qs : ‖applyQAAOSeq s₀ t qs s₀‖ = 1 := by
        rw [norm_applyQAAOSeq hs₀ ht, hs₀]
      obtain ⟨α, θ, φ, hθ_lo, hθ_hi, hψ_eq⟩ :=
        exists_twoDimState_of_mem_span ht htp hperp hnorm_qs hspan_qs
      have hprob_eq : targetProb t (applyQAAOSeq s₀ t qs s₀) = Real.sin (θ / 2) ^ 2 := by
        rw [hψ_eq, targetProb_smul_exp_I, targetProb_twoDimState ht hperp]
      have hθ_le : θ ≤ (2 * (qs.length : ℝ) + 1) * θ₀ := by
        rw [hprob_eq] at hprob_qs
        have hsin_le : Real.sin (θ / 2) ≤ Real.sin ((2 * (qs.length : ℝ) + 1) * θ₀ / 2) := by
          have h1 : 0 ≤ Real.sin (θ / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          have h2 : 0 ≤ Real.sin ((2 * (qs.length : ℝ) + 1) * θ₀ / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
          nlinarith
        by_contra hgt
        push Not at hgt
        have hstrict := Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (show -(Real.pi / 2) ≤ (2 * (qs.length : ℝ) + 1) * θ₀ / 2 by
            have : 0 ≤ (2 * (qs.length : ℝ) + 1) * θ₀ / 2 := by positivity
            linarith [Real.pi_pos])
          (show θ / 2 ≤ Real.pi / 2 by linarith)
          (show (2 * (qs.length : ℝ) + 1) * θ₀ / 2 < θ / 2 by linarith)
        linarith
      have hfar := proposition2_far_regime ht htp hperp hθ₀_pos hθ₀_lt hθ_lo
        (hθ_le.trans hlen_qs) φ
      have hstep_prob :
          targetProb t (qaaoOp s₀ t p.1 p.2 (applyQAAOSeq s₀ t qs s₀)) =
            Real.sin (θ / 2) ^ 2 + increment t tPerp θ₀ θ φ p.1 p.2 := by
        rw [hψ_eq, map_smul, targetProb_smul_exp_I, increment_eq, targetProb_twoDimState ht hperp]
        ring
      rw [hstep_prob]
      have htrig : Real.sin (θ / 2) ^ 2 + Real.sin θ₀ * Real.sin (θ + θ₀) =
          Real.sin ((θ + 2 * θ₀) / 2) ^ 2 := by
        have hcos1 := Real.cos_two_mul (θ / 2)
        have hcos2 := Real.cos_two_mul ((θ + 2 * θ₀) / 2)
        rw [show 2 * (θ / 2) = θ by ring] at hcos1
        rw [show 2 * ((θ + 2 * θ₀) / 2) = θ + 2 * θ₀ by ring] at hcos2
        have hsc1 := Real.sin_sq_add_cos_sq (θ / 2)
        have hsc2 := Real.sin_sq_add_cos_sq ((θ + 2 * θ₀) / 2)
        have hprod : (Real.cos θ - Real.cos (θ + 2 * θ₀)) / 2 =
            Real.sin θ₀ * Real.sin (θ + θ₀) := by
          have ha := Real.cos_sub (θ + θ₀) θ₀
          have hb := Real.cos_add (θ + θ₀) θ₀
          rw [show θ + θ₀ - θ₀ = θ by ring] at ha
          rw [show θ + θ₀ + θ₀ = θ + 2 * θ₀ by ring] at hb
          linarith
        nlinarith
      calc Real.sin (θ / 2) ^ 2 + increment t tPerp θ₀ θ φ p.1 p.2
          ≤ Real.sin (θ / 2) ^ 2 + Real.sin θ₀ * Real.sin (θ + θ₀) := by linarith [hfar.1 p.1 p.2]
        _ = Real.sin ((θ + 2 * θ₀) / 2) ^ 2 := htrig
        _ ≤ Real.sin ((2 * ((qs ++ [p]).length : ℝ) + 1) * θ₀ / 2) ^ 2 := by
            have hle_ang : (θ + 2 * θ₀) / 2 ≤
                (2 * ((qs ++ [p]).length : ℝ) + 1) * θ₀ / 2 := by
              simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
              linarith
            have hsin_mono := Real.sin_le_sin_of_le_of_le_pi_div_two
              (show -(Real.pi / 2) ≤ (θ + 2 * θ₀) / 2 by linarith [Real.pi_pos])
              (show (2 * ((qs ++ [p]).length : ℝ) + 1) * θ₀ / 2 ≤ Real.pi / 2 by linarith)
              hle_ang
            have hnn1 : 0 ≤ Real.sin ((θ + 2 * θ₀) / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
            nlinarith
  exact (hgen params hbound).2

/-- **Query-count optimality lower bound**: whenever `(2 k + 1) θ₀ < π`, NO sequence of `k`
generalized iterations `G(β_i, γ_i)` can reach the target state `|t⟩` with probability `1`. -/
theorem proposition2_query_optimality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (params : List (ℝ × ℝ))
    (hlt : (2 * (params.length : ℝ) + 1) * θ₀ < Real.pi) :
    targetProb t
      (applyQAAOSeq (twoDimState t tPerp θ₀ 0) t params (twoDimState t tPerp θ₀ 0)) < 1 := by
  have hle := proposition2_seq_targetProb_le ht htp hperp hθ₀_pos hθ₀_lt params (le_of_lt hlt)
  have hsin_lt : Real.sin ((2 * (params.length : ℝ) + 1) * θ₀ / 2) < 1 := by
    calc Real.sin ((2 * (params.length : ℝ) + 1) * θ₀ / 2)
        < Real.sin (Real.pi / 2) :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two
            (by have : 0 ≤ (2 * (params.length : ℝ) + 1) * θ₀ / 2 := by positivity
                linarith [Real.pi_pos])
            le_rfl (by linarith)
      _ = 1 := Real.sin_pi_div_two
  have hsin_nn : 0 ≤ Real.sin ((2 * (params.length : ℝ) + 1) * θ₀ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  nlinarith

/-! ### Proposition 2, Eq. (`eq:optal`): Optimal Exact Quantum Search -/

/-- Exact range of `(2 K + 1) θ₀` for `K = groverExactCount θ₀ = ⌊π / (2 θ₀) - 1 / 2⌋`:
`π - 2 θ₀ < (2 K + 1) θ₀ ≤ π` for all `θ₀ ∈ (0, π / 2]`. -/
theorem groverExactCount_angle_bounds {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_le : θ₀ ≤ Real.pi / 2) :
    Real.pi - 2 * θ₀ < (2 * (groverExactCount θ₀ : ℝ) + 1) * θ₀ ∧
      (2 * (groverExactCount θ₀ : ℝ) + 1) * θ₀ ≤ Real.pi := by
  rw [groverExactCount_eq]
  have hval_nn : 0 ≤ Real.pi / (2 * θ₀) - 1 / 2 := by
    have h1 : (1 : ℝ) ≤ Real.pi / (2 * θ₀) := (one_le_div (by positivity)).mpr (by linarith)
    linarith
  have hlo : Real.pi / (2 * θ₀) - 1 / 2 - 1 < (⌊Real.pi / (2 * θ₀) - 1 / 2⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.pi / (2 * θ₀) - 1 / 2)]
  have hhi : (⌊Real.pi / (2 * θ₀) - 1 / 2⌋₊ : ℝ) ≤ Real.pi / (2 * θ₀) - 1 / 2 :=
    Nat.floor_le hval_nn
  have h2θ₀_pos : 0 < 2 * θ₀ := by positivity
  constructor
  · have h1 := mul_lt_mul_of_pos_right hlo h2θ₀_pos
    have hdiv : (Real.pi / (2 * θ₀) - 1 / 2 - 1) * (2 * θ₀) = Real.pi - 3 * θ₀ := by
      field_simp [hθ₀_pos.ne']; ring
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hhi (le_of_lt h2θ₀_pos)
    have hdiv : (Real.pi / (2 * θ₀) - 1 / 2) * (2 * θ₀) = Real.pi - θ₀ := by
      field_simp [hθ₀_pos.ne']
    linarith

/-- **Proposition 2, Eq. (`eq:optal`) with exact iteration count `K = groverExactCount θ₀`**:
for every `θ₀ ∈ (0, π / 2)`, setting `K = ⌊π / (2 θ₀) - 1 / 2⌋`, `θ_K = (2 K + 1) θ₀`,
`β* = ±optimalBeta θ₀ θ_K`, and `γ* = optimalGamma θ₀ 0 β*`:
1. Every intermediate Grover step `0 ≤ k < K` lies in the far regime `(2 k + 1) θ₀ ≤ π - 2 θ₀`
   and achieves the maximum possible single-step increment;
2. `G(β*, γ*) G(π, π)^K |s₀⟩` equals `|t⟩` up to global phase (target probability `1`);
3. Whenever `(2 K + 1) θ₀ < π`, the full `(K + 1)`-step sequence is strictly amplitude-amplifying
   at every step (`IsQAAOSequence`) and `K + 1` is the strictly minimum query count over all
   sequences of generalized iterations `G(β_i, γ_i)`. -/
theorem proposition2_exact_search_exactCount
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2) :
    let s₀ := twoDimState t tPerp θ₀ 0
    let K := groverExactCount θ₀
    let θK := (2 * (K : ℝ) + 1) * θ₀
    let βstar := optimalBeta θ₀ θK
    let γstar := optimalGamma θ₀ 0 βstar
    (∀ k < K, (2 * (k : ℝ) + 1) * θ₀ ≤ Real.pi - 2 * θ₀ ∧
      0 < increment t tPerp θ₀ ((2 * (k : ℝ) + 1) * θ₀) 0 Real.pi Real.pi) ∧
    (∃ α : ℝ,
      qaaoOp s₀ t βstar γstar (((qaaoOp s₀ t Real.pi Real.pi) ^ K) s₀) =
        Complex.exp (Complex.I * α) • t) ∧
    (θK < Real.pi →
      IsQAAOSequence s₀ t (List.replicate K (Real.pi, Real.pi) ++ [(βstar, γstar)]) s₀ ∧
      ∀ params : List (ℝ × ℝ), params.length ≤ K →
        targetProb t (applyQAAOSeq s₀ t params s₀) < 1) := by
  intro s₀ K θK βstar γstar
  have hbounds := groverExactCount_angle_bounds hθ₀_pos (le_of_lt hθ₀_lt)
  have hK_lo : Real.pi - 2 * θ₀ < θK := hbounds.1
  have hK_hi : θK ≤ Real.pi := hbounds.2
  have hstep_pos : ∀ k < K,
      (2 * (k : ℝ) + 1) * θ₀ ≤ Real.pi - 2 * θ₀ ∧
        0 < increment t tPerp θ₀ ((2 * (k : ℝ) + 1) * θ₀) 0 Real.pi Real.pi := by
    intro k hk
    have hk_le : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk
    have hang_le : (2 * (k : ℝ) + 1) * θ₀ ≤ Real.pi - 2 * θ₀ := by nlinarith
    refine ⟨hang_le, ?_⟩
    rw [increment_grover_eq ht htp hperp]
    have hsin₀ : 0 < Real.sin θ₀ :=
      Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
    have hsin_sum : 0 < Real.sin ((2 * (k : ℝ) + 1) * θ₀ + θ₀) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    exact mul_pos hsin₀ hsin_sum
  refine ⟨hstep_pos, ?_, ?_⟩
  · rw [qaaoOp_grover_pow_apply ht htp hperp, map_smul]
    obtain ⟨α, hα⟩ := (proposition2_near_exact_target ht htp hperp hθ₀_pos hθ₀_lt
      (le_of_lt hK_lo) hK_hi 0).1
    refine ⟨α + K * Real.pi, ?_⟩
    rw [hα, smul_smul]
    congr 1
    have hneg1 : (-1 : ℂ) ^ K = Complex.exp (Complex.I * ↑((K : ℝ) * Real.pi)) := by
      rw [show Complex.I * ↑((K : ℝ) * Real.pi) = ↑K * (↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [hneg1, ← Complex.exp_add]
    congr 1; push_cast; ring
  · intro hθK_lt
    constructor
    · -- Prove `IsQAAOSequence` by induction on prefix length
      have haux : ∀ m : ℕ, m ≤ K →
          IsQAAOSequence s₀ t
            (List.replicate (K - m) (Real.pi, Real.pi) ++ [(βstar, γstar)])
            (((qaaoOp s₀ t Real.pi Real.pi) ^ m) s₀) := by
        intro m
        induction hm : K - m generalizing m with
        | zero =>
          intro hle
          have hmK : m = K := by omega
          subst hmK
          simp only [List.replicate_zero, List.nil_append]
          rw [isQAAOSequence_cons]
          refine ⟨?_, by simp⟩
          rw [isAmplitudeAmplifying_iff, qaaoOp_grover_pow_apply ht htp hperp, map_smul]
          have hsign_prob :
              ∀ ψ : E, targetProb t (((-1 : ℂ) ^ K) • ψ) = targetProb t ψ := fun ψ ↦ by
            simp [targetProb_eq, inner_smul_right]
          rw [hsign_prob, hsign_prob, ← increment_eq]
          have hnear := (proposition2_near_regime ht htp hperp hθ₀_pos hθ₀_lt
            (le_of_lt hK_lo) hK_hi 0).2.1
          rw [hnear]
          exact sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
        | succ r ih =>
          intro hle
          have hm_lt : m < K := by omega
          rw [List.replicate_succ, List.cons_append, isQAAOSequence_cons]
          refine ⟨?_, ?_⟩
          · rw [isAmplitudeAmplifying_iff, qaaoOp_grover_pow_apply ht htp hperp, map_smul]
            have hsign_prob :
                ∀ ψ : E, targetProb t (((-1 : ℂ) ^ m) • ψ) = targetProb t ψ := fun ψ ↦ by
              simp [targetProb_eq, inner_smul_right]
            rw [hsign_prob, hsign_prob, ← increment_eq]
            exact (hstep_pos m hm_lt).2
          · have hpow : qaaoOp s₀ t Real.pi Real.pi (((qaaoOp s₀ t Real.pi Real.pi) ^ m) s₀) =
                ((qaaoOp s₀ t Real.pi Real.pi) ^ (m + 1)) s₀ := by
              rw [pow_succ']; rfl
            rw [hpow]
            have hr : K - (m + 1) = r := by omega
            simpa [hr] using ih (m + 1) hr (by omega)
      simpa using haux 0 (Nat.zero_le K)
    · intro params hlen
      have hlt_ang : (2 * (params.length : ℝ) + 1) * θ₀ < Real.pi := by
        have h1 : (params.length : ℝ) ≤ (K : ℝ) := by exact_mod_cast hlen
        nlinarith
      exact proposition2_query_optimality ht htp hperp hθ₀_pos hθ₀_lt params hlt_ang

/-- Elementary upper bound `arcsin x ≤ x + x³ / 2` for `x ∈ [0, 1 / √2]`. -/
private theorem arcsin_le_add_half_cube {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ (Real.sqrt 2)⁻¹) :
    Real.arcsin x ≤ x + x ^ 3 / 2 := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx2_le : x ^ 2 ≤ 1 / 2 := by
    have hsq : x ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 := by nlinarith
    rw [inv_pow, hsq2_sq] at hsq
    linarith
  set y : ℝ := x + x ^ 3 / 2
  have hy_pos : 0 < y := by positivity
  have hy_le_one : y ≤ 1 := by
    have hy_sq : y ^ 2 ≤ 25 / 32 := by
      have h1 : y = x * (1 + x ^ 2 / 2) := by ring
      have h2 : 1 + x ^ 2 / 2 ≤ 5 / 4 := by linarith
      have h3 : (1 + x ^ 2 / 2) ^ 2 ≤ (5 / 4) ^ 2 := by nlinarith
      rw [h1, mul_pow]
      nlinarith [sq_nonneg x]
    nlinarith
  have hsin_gt : y - y ^ 3 / 6 < Real.sin y := Real.sin_gt_sub_cube hy_pos
  have hx_le_sin : x ≤ Real.sin y := by
    have hpoly : y - y ^ 3 / 6 - x =
        x ^ 3 * (16 - 12 * x ^ 2 - 6 * x ^ 4 - x ^ 6) / 48 := by
      dsimp only [y]; ring
    have hx4 : x ^ 4 ≤ 1 / 4 := by nlinarith [sq_nonneg x]
    have hx6 : x ^ 6 ≤ 1 / 8 := by nlinarith [sq_nonneg x]
    have hfac : 0 < 16 - 12 * x ^ 2 - 6 * x ^ 4 - x ^ 6 := by linarith
    have hdiff_nn : 0 ≤ y - y ^ 3 / 6 - x := by
      rw [hpoly]
      positivity
    linarith
  have hy_le_pi2 : y ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  calc Real.arcsin x ≤ Real.arcsin (Real.sin y) := Real.arcsin_le_arcsin hx_le_sin
    _ = y := Real.arcsin_sin (by linarith [Real.pi_pos]) hy_le_pi2

/-- **Comparison between exact and asymptotic Grover counts**:
for EVERY `N ≥ 2`, `groverExactCount (uniformInitAngle N) ≤ groverPaperCount N` and
`groverPaperCount N ≤ groverExactCount (uniformInitAngle N) + 1`. -/
theorem groverExactCount_le_paperCount_le_succ {N : ℕ} (hN : 2 ≤ N) :
    groverExactCount (uniformInitAngle N) ≤ groverPaperCount N ∧
      groverPaperCount N ≤ groverExactCount (uniformInitAngle N) + 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  set x : ℝ := (Real.sqrt N)⁻¹
  have hx_pos : 0 < x := inv_pos.mpr hsq_pos
  have hx_le : x ≤ (Real.sqrt 2)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt (by exact_mod_cast hN))
  have hx_le_one : x ≤ 1 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    exact hx_le.trans ((inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))).mpr this)
  have harcsin_ge : x ≤ Real.arcsin x := by
    have h1 := Real.sin_le (Real.arcsin_nonneg.mpr (le_of_lt hx_pos))
    rwa [Real.sin_arcsin (by linarith) hx_le_one] at h1
  have harcsin_le : Real.arcsin x ≤ x + x ^ 3 / 2 := arcsin_le_add_half_cube (le_of_lt hx_pos) hx_le
  have harcsin_pos : 0 < Real.arcsin x := Real.arcsin_pos.mpr hx_pos
  have hθ₀_eq : 2 * uniformInitAngle N = 4 * Real.arcsin x := by
    rw [uniformInitAngle_eq]; ring
  have hgap_nonneg : Real.pi / (2 * uniformInitAngle N) ≤ Real.pi * Real.sqrt N / 4 := by
    rw [hθ₀_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul : 1 ≤ Real.sqrt N * Real.arcsin x := by
      calc (1 : ℝ) = Real.sqrt N * x := (mul_inv_cancel₀ hsq_pos.ne').symm
        _ ≤ Real.sqrt N * Real.arcsin x := mul_le_mul_of_nonneg_left harcsin_ge (le_of_lt hsq_pos)
    nlinarith [Real.pi_pos]
  have hgap_lt_one : Real.pi * Real.sqrt N / 4 - Real.pi / (2 * uniformInitAngle N) < 1 := by
    rw [hθ₀_eq]
    have hnum : Real.pi * Real.sqrt N / 4 - Real.pi / (4 * Real.arcsin x) =
        Real.pi * (Real.sqrt N * Real.arcsin x - 1) / (4 * Real.arcsin x) := by
      field_simp [harcsin_pos.ne']
    rw [hnum, div_lt_one (by positivity)]
    have hdiff_le : Real.sqrt N * Real.arcsin x - 1 ≤ x ^ 2 / 2 := by
      have h1 : Real.sqrt N * Real.arcsin x ≤ Real.sqrt N * (x + x ^ 3 / 2) :=
        mul_le_mul_of_nonneg_left harcsin_le (le_of_lt hsq_pos)
      have h2 : Real.sqrt N * (x + x ^ 3 / 2) = 1 + x ^ 2 / 2 := by
        have hmul : Real.sqrt N * x = 1 := mul_inv_cancel₀ hsq_pos.ne'
        calc Real.sqrt N * (x + x ^ 3 / 2) = Real.sqrt N * x + (Real.sqrt N * x) * x ^ 2 / 2 := by
              ring
          _ = 1 + x ^ 2 / 2 := by rw [hmul]; ring
      linarith
    have hx_lt_one : x < 1 := by
      have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq2 : (1 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
      exact lt_of_le_of_lt hx_le ((inv_lt_one₀ (Real.sqrt_pos.mpr (by norm_num))).mpr hsq2)
    have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_d2]
    have hx2_lt : x ^ 2 / 2 < x := by nlinarith
    have hpi_bound : Real.pi * (x ^ 2 / 2) < 4 * x := by nlinarith [Real.pi_pos]
    have h4x_le : 4 * x ≤ 4 * Real.arcsin x := by linarith
    nlinarith [Real.pi_pos]
  rw [groverExactCount_eq, groverPaperCount_eq]
  constructor
  · exact Nat.floor_mono (by linarith)
  · have hnn : 0 ≤ Real.pi / (2 * uniformInitAngle N) - 1 / 2 := by
      have hθ := uniformInitAngle_mem_Ioc hN
      have h1 : (1 : ℝ) ≤ Real.pi / (2 * uniformInitAngle N) :=
        (one_le_div (by linarith [hθ.1])).mpr (by linarith [hθ.2])
      linarith
    have hle : Real.pi * Real.sqrt N / 4 - 1 / 2 ≤
        (⌊Real.pi / (2 * uniformInitAngle N) - 1 / 2⌋₊ : ℝ) + 1 + 1 := by
      linarith [Nat.lt_floor_add_one (Real.pi / (2 * uniformInitAngle N) - 1 / 2)]
    have hlt : Real.pi * Real.sqrt N / 4 - 1 / 2 <
        ((⌊Real.pi / (2 * uniformInitAngle N) - 1 / 2⌋₊ + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [Nat.lt_floor_add_one (Real.pi / (2 * uniformInitAngle N) - 1 / 2)]
    exact Nat.le_of_lt_succ (Nat.floor_lt' (by omega) |>.mpr (by push_cast at hlt ⊢; linarith))

/-- **Proposition 2, Eq. (`eq:optal`) with the paper's `K* = groverPaperCount N`**:
for EVERY `N ≥ 3`, after `K* = ⌊π √N / 4 - 1 / 2⌋` Grover iterations `G(π, π)^{K*} |s₀⟩`,
using the canonical angle `(θ̃, φ̃)` in `[π - 2 θ₀, π] × {0, π}` in Eq. (`eq:opt`) produces the
target state `|t⟩` up to global phase (and whenever `K* = groverExactCount (uniformInitAngle N)`,
`θ̃ = (2 K* + 1) θ₀` and `φ̃ = 0` directly). -/
theorem proposition2_exact_search_paperCount
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {N : ℕ} (hN : 3 ≤ N) :
    let θ₀ := uniformInitAngle N
    let s₀ := twoDimState t tPerp θ₀ 0
    let K := groverPaperCount N
    let θK := (2 * (K : ℝ) + 1) * θ₀
    let θEff := if θK ≤ Real.pi then θK else 2 * Real.pi - θK
    let φEff := if θK ≤ Real.pi then (0 : ℝ) else Real.pi
    let βstar := optimalBeta θ₀ θEff
    let γstar := optimalGamma θ₀ φEff βstar
    Real.pi - 2 * θ₀ ≤ θEff ∧ θEff ≤ Real.pi ∧
    (∃ α : ℝ,
      qaaoOp s₀ t βstar γstar (((qaaoOp s₀ t Real.pi Real.pi) ^ K) s₀) =
        Complex.exp (Complex.I * α) • t) := by
  intro θ₀ s₀ K θK θEff φEff βstar γstar
  have hθ₀_pos : 0 < θ₀ := (uniformInitAngle_mem_Ioc (by omega)).1
  have hθ₀_lt : θ₀ < Real.pi / 2 := uniformInitAngle_lt_pi_div_two hN
  have hcmp := groverExactCount_le_paperCount_le_succ (by omega : 2 ≤ N)
  have hex := groverExactCount_angle_bounds hθ₀_pos (le_of_lt hθ₀_lt)
  by_cases hle : θK ≤ Real.pi
  · have hθEff : θEff = θK := by simp only [θEff, hle, ite_true]
    have hφEff : φEff = 0 := by simp only [φEff, hle, ite_true]
    have hlo : Real.pi - 2 * θ₀ ≤ θK := by
      have hK_ge : (groverExactCount θ₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcmp.1
      nlinarith [hex.1]
    refine ⟨by rw [hθEff]; exact hlo, by rw [hθEff]; exact hle, ?_⟩
    rw [qaaoOp_grover_pow_apply ht htp hperp, map_smul]
    obtain ⟨α, hα⟩ := (proposition2_near_exact_target ht htp hperp hθ₀_pos hθ₀_lt hlo hle 0).1
    refine ⟨α + K * Real.pi, ?_⟩
    have hβ : βstar = optimalBeta θ₀ θK := by simp only [βstar, hθEff]
    have hγ : γstar = optimalGamma θ₀ 0 (optimalBeta θ₀ θK) := by simp only [γstar, hφEff, hβ]
    rw [hβ, hγ, hα, smul_smul]
    congr 1
    have hneg1 : (-1 : ℂ) ^ K = Complex.exp (Complex.I * ↑((K : ℝ) * Real.pi)) := by
      rw [show Complex.I * ↑((K : ℝ) * Real.pi) = ↑K * (↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [hneg1, ← Complex.exp_add]
    congr 1; push_cast; ring
  · push Not at hle
    have hnot : ¬θK ≤ Real.pi := not_le.mpr hle
    have hθEff : θEff = 2 * Real.pi - θK := by simp only [θEff, hnot, ite_false]
    have hφEff : φEff = Real.pi := by simp only [φEff, hnot, ite_false]
    have hK_le : (K : ℝ) ≤ (groverExactCount θ₀ : ℝ) + 1 := by exact_mod_cast hcmp.2
    have hθK_le : θK ≤ Real.pi + 2 * θ₀ := by nlinarith [hex.2]
    have hlo : Real.pi - 2 * θ₀ ≤ 2 * Real.pi - θK := by linarith
    have hhi : 2 * Real.pi - θK ≤ Real.pi := by linarith
    refine ⟨by rw [hθEff]; exact hlo, by rw [hθEff]; exact hhi, ?_⟩
    -- Rewrite `|s(θK, 0)⟩ = -|s(2π - θK, π)⟩`
    have hstate_eq :
        twoDimState t tPerp θK 0 = -twoDimState t tPerp (2 * Real.pi - θK) Real.pi := by
      simp only [twoDimState_eq, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have hsin : Real.sin ((2 * Real.pi - θK) / 2) = Real.sin (θK / 2) := by
        rw [show (2 * Real.pi - θK) / 2 = Real.pi - θK / 2 by ring, Real.sin_pi_sub]
      have hcos : Real.cos ((2 * Real.pi - θK) / 2) = -Real.cos (θK / 2) := by
        rw [show (2 * Real.pi - θK) / 2 = Real.pi - θK / 2 by ring, Real.cos_pi_sub]
      have hexp : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
        rw [mul_comm, Complex.exp_pi_mul_I]
      rw [hsin, hcos, hexp]
      push_cast
      module
    rw [qaaoOp_grover_pow_apply ht htp hperp, hstate_eq, smul_neg, map_neg, map_smul]
    obtain ⟨α, hα⟩ := (proposition2_near_exact_target ht htp hperp hθ₀_pos hθ₀_lt hlo hhi
      Real.pi).1
    have hβ : βstar = optimalBeta θ₀ (2 * Real.pi - θK) := by simp only [βstar, hθEff]
    have hγ : γstar = optimalGamma θ₀ Real.pi (optimalBeta θ₀ (2 * Real.pi - θK)) := by
      simp only [γstar, hφEff, hβ]
    rw [hβ, hγ, hα, smul_smul, ← neg_smul]
    refine ⟨α + (K + 1 : ℕ) * Real.pi, ?_⟩
    congr 1
    have hneg1 : -((-1 : ℂ) ^ K) = Complex.exp (Complex.I * ↑(((K + 1 : ℕ) : ℝ) * Real.pi)) := by
      rw [show Complex.I * ↑(((K + 1 : ℕ) : ℝ) * Real.pi) =
            ↑(K + 1) * (↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I, pow_succ]
      ring
    rw [← neg_mul, hneg1, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- **Proposition 2 instantiated on `Cslib.Quantum.Qubits n` (`n ≥ 2`)**:
starting from the Hadamard circuit output `H^{⊗ n} |0⟩^{⊗ n}`, exact optimal quantum search finds
any target computational basis state `|t⟩` with probability `1` (`Cslib.Quantum.measureProb = 1`)
in `K + 1` queries (`K = groverExactCount (uniformInitAngle (2^n))`). -/
theorem proposition2_exact_search_qubits {n : ℕ} (hn : 2 ≤ n) (t : Fin n → Bool) :
    let θ₀ := uniformInitAngle (2 ^ n)
    let s₀ := (hadamardLayerCircuit n).run (fun _ ↦ false)
    let K := groverExactCount θ₀
    let θK := (2 * (K : ℝ) + 1) * θ₀
    let βstar := optimalBeta θ₀ θK
    let γstar := optimalGamma θ₀ 0 βstar
    Cslib.Quantum.measureProb
      (qaaoOp s₀ (Cslib.Quantum.ket t) βstar γstar
        (((qaaoOp s₀ (Cslib.Quantum.ket t) Real.pi Real.pi) ^ K) s₀)) {t} = 1 := by
  intro θ₀ s₀ K θK βstar γstar
  have h2n : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hs₀_eq : s₀ = twoDimState (Cslib.Quantum.ket t) (targetOrthCompl n t) θ₀ 0 := by
    rw [show s₀ = (hadamardLayerCircuit n).run (fun _ ↦ false) from rfl,
      hadamardLayerCircuit_run_zero n, uniformQubitState_eq_twoDimState (by omega) t]
  have ht : ‖Cslib.Quantum.ket t‖ = 1 := Cslib.Quantum.norm_ket t
  have htp : ‖targetOrthCompl n t‖ = 1 := norm_targetOrthCompl (by omega) t
  have hperp : ⟪Cslib.Quantum.ket t, targetOrthCompl n t⟫_ℂ = 0 := inner_ket_targetOrthCompl n t
  have hθ₀_pos : 0 < θ₀ := (uniformInitAngle_mem_Ioc (by omega)).1
  have hθ₀_lt : θ₀ < Real.pi / 2 := uniformInitAngle_lt_pi_div_two (by omega)
  obtain ⟨_, ⟨α, hα⟩, _⟩ := proposition2_exact_search_exactCount ht htp hperp hθ₀_pos hθ₀_lt
  rw [← targetProb_ket_eq_measureProb, hs₀_eq, hα, targetProb_smul_exp_I, targetProb_eq,
    inner_self_eq_norm_sq_to_K, ht]
  simp

/-- **Single-qubit (`n = 1`, `N = 2`, `θ₀ = π / 2`) exact search boundary case**:
at `N = 2`, `K* = 0`, `cos θ₀ = 0`, and the limiting optimal QAAO `G(π / 2, π / 2)` (or
`G(-π / 2, -π / 2)`) maps `|s₀⟩ = H |0⟩` directly to `|t⟩` up to global phase in 1 query. -/
theorem proposition2_one_qubit (t : Fin 1 → Bool) :
    Cslib.Quantum.measureProb
      (qaaoOp ((hadamardLayerCircuit 1).run (fun _ ↦ false)) (Cslib.Quantum.ket t)
        (Real.pi / 2) (Real.pi / 2) ((hadamardLayerCircuit 1).run (fun _ ↦ false))) {t} = 1 := by
  have hs₀_eq : (hadamardLayerCircuit 1).run (fun _ ↦ false) =
      twoDimState (Cslib.Quantum.ket t) (targetOrthCompl 1 t) (uniformInitAngle 2) 0 := by
    rw [hadamardLayerCircuit_run_zero 1, uniformQubitState_eq_twoDimState le_rfl t]
    simp
  have hθ₀ : uniformInitAngle 2 = Real.pi / 2 := by
    rw [uniformInitAngle_eq]
    have heq : (Real.sqrt (2 : ℕ))⁻¹ = Real.sin (Real.pi / 4) := by
      rw [Nat.cast_ofNat, Real.sin_pi_div_four]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2) |>.ne']
      linarith
    rw [heq, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  have ht : ‖Cslib.Quantum.ket t‖ = 1 := Cslib.Quantum.norm_ket t
  have htp : ‖targetOrthCompl 1 t‖ = 1 := norm_targetOrthCompl le_rfl t
  have hperp : ⟪Cslib.Quantum.ket t, targetOrthCompl 1 t⟫_ℂ = 0 := inner_ket_targetOrthCompl 1 t
  rw [← targetProb_ket_eq_measureProb, hs₀_eq, hθ₀]
  have hinc := increment_eq_sim ht htp hperp (Real.pi / 2) (Real.pi / 2) 0
    (Real.pi / 2) (Real.pi / 2)
  rw [increment_eq, targetProb_twoDimState ht hperp, coeffA_eq, coeffB_eq, coeffC_eq] at hinc
  rw [show (0 : ℝ) - Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.cos_neg,
    Real.sin_pi_div_two, Real.cos_pi_div_two, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.sin_pi_div_four, Real.cos_pi_div_four] at hinc
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-! ### Remarks from Proposition 2 (`main.tex:320-322`) and 3-Qubit Demonstration -/

/-- **Near-target Grover overshoot (`main.tex:320`)**:
for `θ₀ ∈ (0, π / 2)` and `θ ∈ (π - θ₀, π]`, the Grover iteration `G(π, π)` strictly decreases
target probability (`Δ(π, π) < 0`) and is no longer a QAAO. -/
theorem grover_not_qaao_near_target
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ θ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hθ_gt : Real.pi - θ₀ < θ) (hθ_le : θ ≤ Real.pi) :
    increment t tPerp θ₀ θ 0 Real.pi Real.pi < 0 := by
  rw [increment_grover_eq ht htp hperp]
  have hsin₀ : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  have hsin_neg : Real.sin (θ + θ₀) < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < θ + θ₀ - Real.pi by linarith)
      (show θ + θ₀ - Real.pi < Real.pi by linarith)
    rw [Real.sin_sub_pi] at h
    linarith
  exact mul_neg_of_pos_of_neg hsin₀ hsin_neg

/-- **Necessity of `γ ≠ π` for exact search (`main.tex:322`)**:
for `θ₀ ∈ (0, π / 2)` and `θ ∈ (π - 2 θ₀, π)`, NO choice of diffusion angle `β ∈ ℝ` with fixed
Grover oracle phase `γ = π` can transform `|s(θ, 0)⟩` to `|t⟩` with probability `1`. -/
theorem exact_search_requires_gamma_ne_pi
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    {θ₀ θ : ℝ} (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hθ_gt : Real.pi - 2 * θ₀ < θ) (hθ_lt : θ < Real.pi) (β : ℝ) :
    targetProb t (qaaoOp (twoDimState t tPerp θ₀ 0) t β Real.pi (twoDimState t tPerp θ 0)) < 1 := by
  have hinc := increment_eq_sim ht htp hperp θ₀ θ 0 β Real.pi
  rw [increment_eq, targetProb_twoDimState ht hperp, coeffA_eq, coeffB_eq, coeffC_eq,
    zero_sub, Real.sin_neg, Real.cos_neg, Real.sin_pi, Real.cos_pi] at hinc
  have htrig : Real.sin (β / 2) ^ 2 * Real.sin θ₀ ^ 2 * Real.cos θ +
      -(Real.cos (β / 2) * -0 + Real.sin (β / 2) * -1 * Real.cos θ₀) *
        Real.sin (β / 2) * Real.sin θ₀ * Real.sin θ =
      Real.sin (β / 2) ^ 2 * ((Real.cos θ - Real.cos (θ + 2 * θ₀)) / 2) := by
    have hprod : (Real.cos θ - Real.cos (θ + 2 * θ₀)) / 2 =
        Real.sin θ₀ ^ 2 * Real.cos θ + Real.sin θ₀ * Real.cos θ₀ * Real.sin θ := by
      rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      have hsc := Real.sin_sq_add_cos_sq θ₀
      linear_combination -Real.cos θ * hsc
    rw [hprod]; ring
  rw [htrig] at hinc
  have hcos_gt : -1 < Real.cos (θ + 2 * θ₀) := by
    have h1 : Real.pi < θ + 2 * θ₀ := by linarith
    have h2 : θ + 2 * θ₀ < 2 * Real.pi := by linarith [Real.pi_pos]
    have hneg : Real.cos (θ + 2 * θ₀ - Real.pi) < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
    rw [Real.cos_sub_pi] at hneg
    linarith
  have hcos_sq : (Real.cos θ + 1) / 2 = Real.cos (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  have hdiff_lt : (Real.cos θ - Real.cos (θ + 2 * θ₀)) / 2 < Real.cos (θ / 2) ^ 2 := by
    linarith
  have hcos_half_pos : 0 < Real.cos (θ / 2) ^ 2 :=
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
  have hle_prod : Real.sin (β / 2) ^ 2 * ((Real.cos θ - Real.cos (θ + 2 * θ₀)) / 2) <
      Real.cos (θ / 2) ^ 2 := by
    by_cases hnn : 0 ≤ (Real.cos θ - Real.cos (θ + 2 * θ₀)) / 2
    · calc Real.sin (β / 2) ^ 2 * ((Real.cos θ - Real.cos (θ + 2 * θ₀)) / 2)
          ≤ 1 * ((Real.cos θ - Real.cos (θ + 2 * θ₀)) / 2) :=
            mul_le_mul_of_nonneg_right (Real.sin_sq_le_one _) hnn
        _ = (Real.cos θ - Real.cos (θ + 2 * θ₀)) / 2 := one_mul _
        _ < Real.cos (θ / 2) ^ 2 := hdiff_lt
    · push Not at hnn
      have h0 : Real.sin (β / 2) ^ 2 * ((Real.cos θ - Real.cos (θ + 2 * θ₀)) / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt hnn)
      linarith
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- **Exact 3-qubit demonstration calculations (`main.tex:386-409`, Figs. 5–6)**:
for 3 qubits (`N = 8`), starting from `|s₀⟩ = H^{⊗ 3} |000⟩` and any target `|t⟩`:
- initial target probability is `1 / 8`;
- after 1 Grover iteration `G(π, π)`, target probability is `25 / 32` (increment `21 / 32`);
- `groverExactCount (uniformInitAngle 8) = groverPaperCount 8 = 1`, so 1 additional optimal QAAO
  achieves target probability `1` in 2 queries total. -/
theorem three_qubit_grover_prob (t : Fin 3 → Bool) :
    let s₀ := (hadamardLayerCircuit 3).run (fun _ ↦ false)
    Cslib.Quantum.measureProb s₀ {t} = 1 / 8 ∧
    Cslib.Quantum.measureProb (qaaoOp s₀ (Cslib.Quantum.ket t) Real.pi Real.pi s₀) {t} = 25 / 32 ∧
    groverExactCount (uniformInitAngle 8) = 1 ∧
    groverPaperCount 8 = 1 := by
  intro s₀
  have hs₀_eq : s₀ = twoDimState (Cslib.Quantum.ket t) (targetOrthCompl 3 t)
      (uniformInitAngle 8) 0 := by
    rw [show s₀ = (hadamardLayerCircuit 3).run (fun _ ↦ false) from rfl,
      hadamardLayerCircuit_run_zero 3, uniformQubitState_eq_twoDimState (by norm_num) t]
    norm_num
  have ht : ‖Cslib.Quantum.ket t‖ = 1 := Cslib.Quantum.norm_ket t
  have htp : ‖targetOrthCompl 3 t‖ = 1 := norm_targetOrthCompl (by norm_num) t
  have hperp : ⟪Cslib.Quantum.ket t, targetOrthCompl 3 t⟫_ℂ = 0 := inner_ket_targetOrthCompl 3 t
  have hp0 : Cslib.Quantum.measureProb s₀ {t} = 1 / 8 := by
    rw [← targetProb_ket_eq_measureProb, hs₀_eq, targetProb_twoDimState ht hperp,
      sin_half_uniformInitAngle (by norm_num), inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hp1 : Cslib.Quantum.measureProb (qaaoOp s₀ (Cslib.Quantum.ket t) Real.pi Real.pi s₀) {t} =
      25 / 32 := by
    rw [← targetProb_ket_eq_measureProb, hs₀_eq, qaaoOp_grover_apply ht htp hperp, targetProb_neg,
      targetProb_twoDimState ht hperp]
    have h3 : (uniformInitAngle 8 + 2 * uniformInitAngle 8) / 2 =
        3 * (uniformInitAngle 8 / 2) := by ring
    rw [h3, Real.sin_three_mul, sin_half_uniformInitAngle (by norm_num)]
    have hsq8 : Real.sqrt (8 : ℕ) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have hfactor : (3 * (Real.sqrt (8 : ℕ))⁻¹ - 4 * (Real.sqrt (8 : ℕ))⁻¹ ^ 3) ^ 2 =
        ((Real.sqrt (8 : ℕ))⁻¹) ^ 2 * (3 - 4 * ((Real.sqrt (8 : ℕ))⁻¹) ^ 2) ^ 2 := by ring
    rw [hfactor, inv_pow, hsq8]
    norm_num
  have hK_paper : groverPaperCount 8 = 1 := by
    have hsq8_lo : (2.8 : ℝ) < Real.sqrt (8 : ℕ) := by
      rw [Nat.cast_ofNat]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
    have hsq8_hi : Real.sqrt (8 : ℕ) < (2.83 : ℝ) := by
      rw [Nat.cast_ofNat]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
    have hmul_lo : (3 : ℝ) * 2.8 < Real.pi * Real.sqrt (8 : ℕ) :=
      mul_lt_mul Real.pi_gt_three (le_of_lt hsq8_lo) (by norm_num) (by linarith [Real.pi_gt_three])
    rw [groverPaperCount_eq, Nat.floor_eq_iff (by linarith)]
    constructor <;> nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]
  have hK_exact : groverExactCount (uniformInitAngle 8) = 1 := by
    rw [groverExactCount_eq]
    -- Show `1 ≤ π / (2 θ₀) - 1 / 2 < 2`, i.e., `3 θ₀ ≤ π < 5 θ₀`, i.e., `θ₀/2 ∈ (π/10, π/6]`
    have hθ₀_pos : 0 < uniformInitAngle 8 := (uniformInitAngle_mem_Ioc (by norm_num)).1
    have hlo : uniformInitAngle 8 ≤ Real.pi / 3 := by
      rw [uniformInitAngle_eq]
      have hle : (Real.sqrt (8 : ℕ))⁻¹ ≤ 1 / 2 := by
        rw [Nat.cast_ofNat, inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
      have h1 := Real.arcsin_le_arcsin hle
      rw [show (1 / 2 : ℝ) = Real.sin (Real.pi / 6) by rw [Real.sin_pi_div_six],
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
      linarith
    have hhi : Real.pi / 5 < uniformInitAngle 8 := by
      rw [uniformInitAngle_eq]
      -- `sin(π / 10) < π / 10 < 0.315 < 1 / √8 ≈ 0.3535`
      have hsin_lt : Real.sin (Real.pi / 10) < (Real.sqrt (8 : ℕ))⁻¹ := by
        have h1 : Real.sin (Real.pi / 10) < Real.pi / 10 :=
          Real.sin_lt (by positivity)
        have h2 : Real.pi / 10 < (Real.sqrt (8 : ℕ))⁻¹ := by
          rw [Nat.cast_ofNat, ← one_div, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          have hsq8 : Real.sqrt 8 < (2.83 : ℝ) := by
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
          nlinarith [Real.pi_lt_d2]
        exact lt_trans h1 h2
      have h1 := Real.arcsin_lt_arcsin (by linarith [Real.neg_one_le_sin (Real.pi / 10)]) hsin_lt
        (by
          rw [Nat.cast_ofNat]
          exact (inv_le_one₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
            (Real.one_le_sqrt.mpr (by norm_num)))
      rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
      linarith
    rw [Nat.floor_eq_iff (by
      have h1 : (3 / 2 : ℝ) ≤ Real.pi / (2 * uniformInitAngle 8) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith)]
    constructor
    · have h1 : (3 / 2 : ℝ) ≤ Real.pi / (2 * uniformInitAngle 8) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    · have h2 : Real.pi / (2 * uniformInitAngle 8) < 5 / 2 :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith)
      linarith
  exact ⟨hp0, hp1, hK_exact, hK_paper⟩

end Papers.arxiv_2105_09559

end
