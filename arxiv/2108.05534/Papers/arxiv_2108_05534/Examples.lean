module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Nam Phong, "Global behavior of positive
   solutions of a third order difference equations system", arXiv:2108.05534,
   https://arxiv.org/abs/2108.05534. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2108_05534.Defs
public import Papers.arxiv_2108_05534.GlobalStability
public import Papers.arxiv_2108_05534.RateOfConvergence

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical Examples and Spectral Instability Analysis

This module formalizes Section 6 (`Examples`, `\label{vd:1}`–`\label{vd:4}`) of Mai Nam Phong,
*Global behavior of positive solutions of a third order difference equations system*
(`arXiv:2108.05534`), together with the equilibrium counterexample documenting the non-triviality
hypothesis omitted in Theorem 5.2:

- **Example 6.1 (`\label{vd:1}`, `\eqref{E:pt211}`)**: $\alpha = 2, p = 0.6, q = 0.9$ with initial
  values $(x_{-2}, x_{-1}, x_0, y_{-2}, y_{-1}, y_0) = (2.5, 6, 2, 4, 2, 5)$. Since $\alpha > 1$
  and $0 < p, q < 1$, the unique positive equilibrium $(3, 3)$ is globally asymptotically stable
  (`example_6_1_globally_asymptotically_stable`) and the trajectory converges to $(3, 3)$
  (`example_6_1_solution_converges`).
- **Example 6.2 (`\label{vd:2}`, `\eqref{E:pt212}`)**: $\alpha = 1.3, p = 0.9, q = 0.8$ with
  initial values $(2.6, 1.8, 3, 3, 5, 1)$. The unique positive equilibrium $(2.3, 2.3)$ is
  globally asymptotically stable (`example_6_2_globally_asymptotically_stable`) and the trajectory
  converges to $(2.3, 2.3)$ (`example_6_2_solution_converges`).
- **Example 6.3 (`\label{vd:3}`, `\eqref{E:pt213}`)**: $\alpha = 0.6, p = 0.8, q = 1.9$ with
  initial values $(1.6, 2.8, 4, 4, 1.5, 6)$. Here $\alpha < 1$ and $q > 1$, the Jacobian at
  $(1.6, 1.6)$ has eigenvalues of modulus strictly greater than $1$, and $(1.6, 1.6)$ is not
  globally asymptotically stable (`example_6_3_not_globally_asymptotically_stable`).
- **Example 6.4 (`\label{vd:4}`, `\eqref{E:pt214}`)**: $\alpha = 0.3, p = 1.2, q = 1.5$ with
  initial values $(6, 8, 3, 3, 5, 1)$. Here $\alpha < 1$ and $p, q > 1$, the Jacobian at
  $(1.3, 1.3)$ has eigenvalues of modulus strictly greater than $1$, and $(1.3, 1.3)$ is not
  globally asymptotically stable (`example_6_4_not_globally_asymptotically_stable`).
- **Theorem 5.2 equilibrium counterexample (`counterexample_theorem_5_2_equilibrium`)**: for any
  $\alpha, p, q > 0$, the constant equilibrium solution $x_n = y_n = \alpha + 1$ has zero error
  vector $\mathbf{e}_n = 0$, whereas every eigenvalue $\lambda$ of $J_F(\alpha + 1, \alpha + 1)$
  satisfies $\lambda \ne 0$.

## Main declarations

- `Papers.arxiv_2108_05534.example_6_1_globally_asymptotically_stable`
- `Papers.arxiv_2108_05534.example_6_1_solution_converges`
- `Papers.arxiv_2108_05534.example_6_2_globally_asymptotically_stable`
- `Papers.arxiv_2108_05534.example_6_2_solution_converges`
- `Papers.arxiv_2108_05534.example_6_3_not_globally_asymptotically_stable`
- `Papers.arxiv_2108_05534.example_6_4_not_globally_asymptotically_stable`
- `Papers.arxiv_2108_05534.counterexample_theorem_5_2_equilibrium`

## Source correspondence

Corresponds to `Phonghptspht08_8_2021.tex`, Section 6
(`Examples`, lines 693–795) and Section 5 (Theorem 5.2, lines 566–597).
-/

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2108_05534

public section

/-! ### 1. Globally asymptotically stable examples (Examples 6.1 and 6.2) -/

/-- **Example 6.1 (`\label{vd:1}`, `\eqref{E:pt211}`)**: for `α = 2`, `p = 0.6`, `q = 0.9`, the
unique positive equilibrium `(3, 3)` is globally asymptotically stable in `positiveStateSet`. -/
theorem example_6_1_globally_asymptotically_stable :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (stateStepMap 2 (0.6 : ℝ) (0.9 : ℝ)) positiveStateSet (equilibriumVec 2) :=
  theorem_4_3_globally_asymptotically_stable
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Trajectory convergence in **Example 6.1**: the positive solution starting
from `(x_{-2}, x_{-1}, x_0, y_{-2}, y_{-1}, y_0) = (2.5, 6, 2, 4, 2, 5)` satisfies
`IsPositiveSolution` and converges to `(3, 3)`. -/
theorem example_6_1_solution_converges :
    let x := solX 2 (0.6 : ℝ) (0.9 : ℝ) 2.5 6 2 4 2 5
    let y := solY 2 (0.6 : ℝ) (0.9 : ℝ) 2.5 6 2 4 2 5
    IsPositiveSolution 2 (0.6 : ℝ) (0.9 : ℝ) x y ∧
      Tendsto (fun n : ℕ ↦ x (n : ℤ)) atTop (𝓝 3) ∧
      Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 3) := by
  dsimp only
  have hsol : IsPositiveSolution 2 (0.6 : ℝ) (0.9 : ℝ)
      (solX 2 0.6 0.9 2.5 6 2 4 2 5) (solY 2 0.6 0.9 2.5 6 2 4 2 5) :=
    isPositiveSolution_sol (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hx, hy⟩ := theorem_4_1_global_attractor
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsol
  refine ⟨hsol, ?_, ?_⟩
  · convert hx using 2; norm_num
  · convert hy using 2; norm_num

/-- **Example 6.2 (`\label{vd:2}`, `\eqref{E:pt212}`)**: for `α = 1.3`, `p = 0.9`, `q = 0.8`, the
unique positive equilibrium `(2.3, 2.3)` is globally asymptotically stable in `positiveStateSet`. -/
theorem example_6_2_globally_asymptotically_stable :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (stateStepMap (1.3 : ℝ) (0.9 : ℝ) (0.8 : ℝ)) positiveStateSet (equilibriumVec (1.3 : ℝ)) :=
  theorem_4_3_globally_asymptotically_stable
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Trajectory convergence in **Example 6.2**: the positive solution starting
from `(x_{-2}, x_{-1}, x_0, y_{-2}, y_{-1}, y_0) = (2.6, 1.8, 3, 3, 5, 1)` satisfies
`IsPositiveSolution` and converges to `(2.3, 2.3)`. -/
theorem example_6_2_solution_converges :
    let x := solX (1.3 : ℝ) (0.9 : ℝ) (0.8 : ℝ) 2.6 1.8 3 3 5 1
    let y := solY (1.3 : ℝ) (0.9 : ℝ) (0.8 : ℝ) 2.6 1.8 3 3 5 1
    IsPositiveSolution (1.3 : ℝ) (0.9 : ℝ) (0.8 : ℝ) x y ∧
      Tendsto (fun n : ℕ ↦ x (n : ℤ)) atTop (𝓝 (2.3 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 (2.3 : ℝ)) := by
  dsimp only
  have hsol : IsPositiveSolution (1.3 : ℝ) (0.9 : ℝ) (0.8 : ℝ)
      (solX 1.3 0.9 0.8 2.6 1.8 3 3 5 1) (solY 1.3 0.9 0.8 2.6 1.8 3 3 5 1) :=
    isPositiveSolution_sol (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hx, hy⟩ := theorem_4_1_global_attractor
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsol
  refine ⟨hsol, ?_, ?_⟩
  · convert hx using 2; norm_num
  · convert hy using 2; norm_num

end

/-! ### 2. Spectral structure and instability when `K = p q / (α + 1)^2` yields `‖λ‖ > 1` -/

section SpectralInstability

private noncomputable def rightEigVec (ap : ℂ) (lam : ℂ) : Fin 6 → ℂ :=
  let u := lam ^ 3 / (ap * (lam ^ 2 - 1))
  ![lam ^ 2, lam, 1, u * lam ^ 2, u * lam, u]

private noncomputable def leftEigVec (ap aq : ℂ) (lam : ℂ) : Fin 6 → ℂ :=
  ![lam ^ 5, -ap * aq * (lam ^ 2 - 1), -ap * aq * lam * (lam ^ 2 - 1),
    ap * lam ^ 2 * (lam ^ 2 - 1), -ap * lam ^ 3, -ap * lam ^ 4]

private lemma leftEigVec_vecMul_jacobian_aux (ap aq lam : ℂ)
    (hchar : lam ^ 6 = ap * aq * (lam ^ 2 - 1) ^ 2) :
    leftEigVec ap aq lam ᵥ*
        ![![0, 0, 0, ap, 0, -ap],
          ![1, 0, 0, 0, 0, 0],
          ![0, 1, 0, 0, 0, 0],
          ![aq, 0, -aq, 0, 0, 0],
          ![0, 0, 0, 1, 0, 0],
          ![0, 0, 0, 0, 1, 0]] =
      lam • leftEigVec ap aq lam := by
  ext j
  fin_cases j
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six, leftEigVec]; linear_combination -hchar
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six, leftEigVec]; ring
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six, leftEigVec]; ring
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six, leftEigVec]; ring
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six, leftEigVec]; ring
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six, leftEigVec]; ring

private lemma jacobian_mulVec_rightEigVec_aux {ap aq lam : ℂ}
    (hap : ap ≠ 0) (hlam1 : lam ^ 2 ≠ 1)
    (hchar : lam ^ 6 = ap * aq * (lam ^ 2 - 1) ^ 2) :
    ![![0, 0, 0, ap, 0, -ap],
      ![1, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0],
      ![aq, 0, -aq, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0]] *ᵥ rightEigVec ap lam =
      lam • rightEigVec ap lam := by
  have hden1 : -ap + ap * lam ^ 2 ≠ 0 := by
    convert mul_ne_zero hap (sub_ne_zero.mpr hlam1) using 1; ring
  have hden2 : lam ^ 2 * ap - ap ≠ 0 := by
    convert mul_ne_zero (sub_ne_zero.mpr hlam1) hap using 1; ring
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, rightEigVec]; field_simp [hden1]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, rightEigVec]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, rightEigVec]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, rightEigVec]
    field_simp [hden2]; rw [hchar]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, rightEigVec]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, rightEigVec]; ring

private lemma jacobian_map_eq_matrix (α p q : ℝ) :
    (jacobianAtEquilibrium α p q).map Complex.ofReal =
      ![![0, 0, 0, (p : ℂ) / ((α : ℂ) + 1), 0, -((p : ℂ) / ((α : ℂ) + 1))],
        ![1, 0, 0, 0, 0, 0],
        ![0, 1, 0, 0, 0, 0],
        ![(q : ℂ) / ((α : ℂ) + 1), 0, -((q : ℂ) / ((α : ℂ) + 1)), 0, 0, 0],
        ![0, 0, 0, 1, 0, 0],
        ![0, 0, 0, 0, 1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobianAtEquilibrium_def]

private lemma leftEigVec_vecMul_jacobian {α p q : ℝ} (hα : 0 < α) (hp : p ≠ 0)
    {lam : ℂ}
    (hchar : lam ^ 6 = ((p * q / (α + 1) ^ 2 : ℝ) : ℂ) * (lam ^ 2 - 1) ^ 2) :
    leftEigVec ((p : ℂ) / ((α : ℂ) + 1)) ((q : ℂ) / ((α : ℂ) + 1)) lam ᵥ*
        ((jacobianAtEquilibrium α p q).map Complex.ofReal) =
      lam • leftEigVec ((p : ℂ) / ((α : ℂ) + 1)) ((q : ℂ) / ((α : ℂ) + 1)) lam := by
  have _ := And.intro hα hp
  rw [jacobian_map_eq_matrix]
  refine leftEigVec_vecMul_jacobian_aux _ _ _ ?_
  rw [hchar]; push_cast; field_simp

private lemma jacobian_mulVec_rightEigVec {α p q : ℝ} (hα : 0 < α) (hp : p ≠ 0)
    {lam : ℂ} (hlam1 : lam ^ 2 ≠ 1)
    (hchar : lam ^ 6 = ((p * q / (α + 1) ^ 2 : ℝ) : ℂ) * (lam ^ 2 - 1) ^ 2) :
    ((jacobianAtEquilibrium α p q).map Complex.ofReal) *ᵥ
        rightEigVec ((p : ℂ) / ((α : ℂ) + 1)) lam =
      lam • rightEigVec ((p : ℂ) / ((α : ℂ) + 1)) lam := by
  have hα1 : (α : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : α + 1 ≠ 0)
  have hap : (p : ℂ) / ((α : ℂ) + 1) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hp) hα1
  rw [jacobian_map_eq_matrix]
  refine jacobian_mulVec_rightEigVec_aux hap hlam1 ?_
  rw [hchar]; push_cast; field_simp

private lemma leftEigVec_dot_rightEigVec_eq {ap aq lam : ℂ}
    (hap : ap ≠ 0) (hlam1 : lam ^ 2 ≠ 1) (hchar : lam ^ 6 = ap * aq * (lam ^ 2 - 1) ^ 2) :
    leftEigVec ap aq lam ⬝ᵥ rightEigVec ap lam =
      2 * lam ^ 7 * (lam ^ 2 - 3) / (lam ^ 2 - 1) := by
  have hlam1' : lam ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hlam7 : lam ^ 7 = ap * aq * (lam ^ 2 - 1) ^ 2 * lam := by
    calc lam ^ 7 = lam ^ 6 * lam := by ring
      _ = ap * aq * (lam ^ 2 - 1) ^ 2 * lam := by rw [hchar]
  simp [dotProduct, Fin.sum_univ_six, leftEigVec, rightEigVec]
  field_simp [hap, hlam1']
  rw [hchar, hlam7]
  ring

private lemma leftEigVec_dot_rightEigVec_ne_zero {ap aq lam : ℂ}
    (hap : ap ≠ 0) (hlam0 : lam ≠ 0) (hlam1 : lam ^ 2 ≠ 1)
    (hlam3 : lam ^ 2 ≠ 3) (hchar : lam ^ 6 = ap * aq * (lam ^ 2 - 1) ^ 2) :
    leftEigVec ap aq lam ⬝ᵥ rightEigVec ap lam ≠ 0 := by
  rw [leftEigVec_dot_rightEigVec_eq hap hlam1 hchar]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 7 hlam0)) (sub_ne_zero.mpr hlam3))
    (sub_ne_zero.mpr hlam1)

private lemma leftEigVec_dot_rightEigVec_of_ne {α p q : ℝ} (hα : 0 < α) (hp : p ≠ 0)
    {lam₁ lam₂ : ℂ} (hne : lam₁ ≠ lam₂)
    (hlam₂1 : lam₂ ^ 2 ≠ 1)
    (hchar₁ : lam₁ ^ 6 = ((p * q / (α + 1) ^ 2 : ℝ) : ℂ) * (lam₁ ^ 2 - 1) ^ 2)
    (hchar₂ : lam₂ ^ 6 = ((p * q / (α + 1) ^ 2 : ℝ) : ℂ) * (lam₂ ^ 2 - 1) ^ 2) :
    leftEigVec ((p : ℂ) / ((α : ℂ) + 1)) ((q : ℂ) / ((α : ℂ) + 1)) lam₁ ⬝ᵥ
      rightEigVec ((p : ℂ) / ((α : ℂ) + 1)) lam₂ = 0 := by
  set Aℂ := (jacobianAtEquilibrium α p q).map Complex.ofReal
  set w := leftEigVec ((p : ℂ) / ((α : ℂ) + 1)) ((q : ℂ) / ((α : ℂ) + 1)) lam₁
  set v := rightEigVec ((p : ℂ) / ((α : ℂ) + 1)) lam₂
  have h1 : (w ᵥ* Aℂ) ⬝ᵥ v = lam₁ * (w ⬝ᵥ v) := by
    rw [leftEigVec_vecMul_jacobian hα hp hchar₁, smul_dotProduct, smul_eq_mul]
  have h2 : w ⬝ᵥ (Aℂ *ᵥ v) = lam₂ * (w ⬝ᵥ v) := by
    rw [jacobian_mulVec_rightEigVec hα hp hlam₂1 hchar₂, dotProduct_smul, smul_eq_mul]
  have hassoc : (w ᵥ* Aℂ) ⬝ᵥ v = w ⬝ᵥ (Aℂ *ᵥ v) := (Matrix.dotProduct_mulVec w Aℂ v).symm
  have hdiff : (lam₁ - lam₂) * (w ⬝ᵥ v) = 0 := by
    linear_combination -h1 + h2 + hassoc
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- Existence of stable and unstable roots `μ₁, μ₂ : ℂ` of `λ^6 = K (λ^2 - 1)^2` with
`‖μ₁‖ < 1 < ‖μ₂‖`, `μ₁.im = 0`, and `0 < μ₂.im`, whenever `0 < K < 2` and `K (t - 1)^2 < t^3` on
`[K, 1]`. -/
private lemma exists_characteristic_spectrum {K : ℝ} (hK0 : 0 < K) (hK2 : K < 2)
    (hK_bound : ∀ t : ℝ, K ≤ t → t ≤ 1 → K * (t - 1) ^ 2 < t ^ 3) :
    ∃ (μ₁ μ₂ : ℂ),
      μ₁ ^ 6 = (K : ℂ) * (μ₁ ^ 2 - 1) ^ 2 ∧
      μ₂ ^ 6 = (K : ℂ) * (μ₂ ^ 2 - 1) ^ 2 ∧
      ‖μ₁‖ < 1 ∧ 1 < ‖μ₂‖ ∧
      μ₁.im = 0 ∧ 0 < μ₂.im := by
  let g : ℝ → ℝ := fun t ↦ t ^ 3 - K * (t - 1) ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 < 0 := by simp [g]; linarith
  have hg1 : 0 < g 1 := by simp [g]
  obtain ⟨t₁, ht₁_mem, ht₁_root⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn
    ⟨hg0.le, hg1.le⟩
  have ht₁_pos : 0 < t₁ :=
    lt_of_le_of_ne ht₁_mem.1 fun h ↦ by rw [h] at hg0; linarith
  have ht₁_lt_one : t₁ < 1 := lt_of_le_of_ne ht₁_mem.2 fun h ↦ by rw [← h] at hg1; linarith
  have ht₁_eq : t₁ ^ 3 = K * (t₁ - 1) ^ 2 := sub_eq_zero.mp ht₁_root
  have ht₁_lt_K : t₁ < K := by
    by_contra hge
    push Not at hge
    have := hK_bound t₁ hge ht₁_mem.2
    linarith
  let b : ℝ := t₁ - K
  let c : ℝ := t₁ ^ 2 - K * t₁ + 2 * K
  have htc : t₁ * c = K := by dsimp only [c]; linear_combination ht₁_eq
  have hc_gt_one : 1 < c := lt_of_mul_lt_mul_right (by linarith : 1 * t₁ < c * t₁) ht₁_pos.le
  have hdisc_neg : b ^ 2 - 4 * c < 0 := by dsimp only [b, c]; nlinarith
  let ω : ℝ := Real.sqrt (4 * c - b ^ 2)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith)
  have hω_sq : ω ^ 2 = 4 * c - b ^ 2 := Real.sq_sqrt (by linarith)
  let t₂ : ℂ := ((-b : ℝ) : ℂ) / 2 + ((ω : ℝ) : ℂ) / 2 * Complex.I
  have ht₂_quad : t₂ ^ 2 + (b : ℂ) * t₂ + (c : ℂ) = 0 := by
    dsimp only [t₂]
    push_cast
    have hωC : (ω : ℂ) ^ 2 = 4 * (c : ℂ) - (b : ℂ) ^ 2 := by exact_mod_cast hω_sq
    calc (-(b : ℂ) / 2 + (ω : ℂ) / 2 * Complex.I) ^ 2 +
          (b : ℂ) * (-(b : ℂ) / 2 + (ω : ℂ) / 2 * Complex.I) + (c : ℂ)
        = ((((b : ℂ) ^ 2 - (ω : ℂ) ^ 2) / 4) - (b : ℂ) ^ 2 / 2 + (c : ℂ)) := by
            linear_combination ((ω : ℂ) ^ 2 / 4) * Complex.I_sq
      _ = 0 := by rw [hωC]; ring
  have ht₂_cube : t₂ ^ 3 = (K : ℂ) * (t₂ - 1) ^ 2 := by
    have hfactor : t₂ ^ 3 - (K : ℂ) * (t₂ - 1) ^ 2 =
        (t₂ - (t₁ : ℂ)) * (t₂ ^ 2 + (b : ℂ) * t₂ + (c : ℂ)) := by
      dsimp only [b, c]; push_cast
      have ht₁C : (t₁ : ℂ) ^ 3 = (K : ℂ) * ((t₁ : ℂ) - 1) ^ 2 := by exact_mod_cast ht₁_eq
      linear_combination ht₁C
    rw [ht₂_quad, mul_zero] at hfactor
    exact sub_eq_zero.mp hfactor
  have hnormSq_t₂ : Complex.normSq t₂ = c := by
    have hre_t₂ : t₂.re = (-b) / 2 := by simp [t₂]
    have him_t₂ : t₂.im = ω / 2 := by simp [t₂]
    rw [Complex.normSq_apply, hre_t₂, him_t₂]
    have : ((-b) / 2) * ((-b) / 2) + (ω / 2) * (ω / 2) = (b ^ 2 + ω ^ 2) / 4 := by ring
    rw [this, hω_sq]; ring
  have hnorm_t₂ : 1 < ‖t₂‖ := by
    have h1 : (1 : ℝ) < ‖t₂‖ ^ 2 := by rw [Complex.sq_norm, hnormSq_t₂]; exact hc_gt_one
    nlinarith [norm_nonneg t₂]
  let x₂ : ℝ := (-b) / 2
  let y₂ : ℝ := ω / 2
  let r₂ : ℝ := ‖t₂‖
  have hr₂_sq : r₂ ^ 2 = x₂ ^ 2 + y₂ ^ 2 := by
    have hsq : ‖t₂‖ ^ 2 = ((-b) / 2) ^ 2 + (ω / 2) ^ 2 := by
      rw [Complex.sq_norm, hnormSq_t₂]
      have : ((-b) / 2) ^ 2 + (ω / 2) ^ 2 = (b ^ 2 + ω ^ 2) / 4 := by ring
      rw [this, hω_sq]; ring
    dsimp only [r₂, x₂, y₂]
    exact hsq
  have hy₂_pos : 0 < y₂ := by dsimp only [y₂]; positivity
  have hr₂_gt_abs : |x₂| < r₂ := by
    have : x₂ ^ 2 < r₂ ^ 2 := by nlinarith
    nlinarith [abs_nonneg x₂, sq_abs x₂, norm_nonneg t₂]
  let u₂ : ℝ := Real.sqrt ((r₂ + x₂) / 2)
  let v₂ : ℝ := Real.sqrt ((r₂ - x₂) / 2)
  have hu₂_pos : 0 < u₂ := Real.sqrt_pos.mpr (by linarith [neg_abs_le x₂])
  have hv₂_pos : 0 < v₂ := Real.sqrt_pos.mpr (by linarith [le_abs_self x₂])
  have hu₂_sq : u₂ ^ 2 = (r₂ + x₂) / 2 := Real.sq_sqrt (by linarith [neg_abs_le x₂])
  have hv₂_sq : v₂ ^ 2 = (r₂ - x₂) / 2 := Real.sq_sqrt (by linarith [le_abs_self x₂])
  have huv_eq : u₂ * v₂ = y₂ / 2 := by
    have hsq : (u₂ * v₂) ^ 2 = (y₂ / 2) ^ 2 := by
      calc (u₂ * v₂) ^ 2 = u₂ ^ 2 * v₂ ^ 2 := by ring
        _ = ((r₂ + x₂) / 2) * ((r₂ - x₂) / 2) := by rw [hu₂_sq, hv₂_sq]
        _ = (r₂ ^ 2 - x₂ ^ 2) / 4 := by ring
        _ = y₂ ^ 2 / 4 := by linarith
        _ = (y₂ / 2) ^ 2 := by ring
    exact (sq_eq_sq₀ (mul_pos hu₂_pos hv₂_pos).le (by positivity)).mp hsq
  let μ₁ : ℂ := ((Real.sqrt t₁ : ℝ) : ℂ)
  let μ₂ : ℂ := (u₂ : ℂ) + (v₂ : ℂ) * Complex.I
  have hμ₁_sq : μ₁ ^ 2 = (t₁ : ℂ) := by
    dsimp only [μ₁]; exact_mod_cast Real.sq_sqrt ht₁_pos.le
  have hμ₂_sq : μ₂ ^ 2 = t₂ := by
    dsimp only [μ₂]
    have huC : (u₂ : ℂ) ^ 2 = (((r₂ + x₂) / 2 : ℝ) : ℂ) := by exact_mod_cast hu₂_sq
    have hvC : (v₂ : ℂ) ^ 2 = (((r₂ - x₂) / 2 : ℝ) : ℂ) := by exact_mod_cast hv₂_sq
    have huvC : (u₂ : ℂ) * (v₂ : ℂ) = ((y₂ / 2 : ℝ) : ℂ) := by exact_mod_cast huv_eq
    have ht₂_eq : t₂ = (x₂ : ℂ) + (y₂ : ℂ) * Complex.I := by
      dsimp only [t₂, x₂, y₂]; push_cast; ring
    rw [ht₂_eq]
    calc ((u₂ : ℂ) + (v₂ : ℂ) * Complex.I) ^ 2
        = (u₂ : ℂ) ^ 2 - (v₂ : ℂ) ^ 2 + 2 * ((u₂ : ℂ) * (v₂ : ℂ)) * Complex.I := by
            linear_combination (v₂ : ℂ) ^ 2 * Complex.I_sq
      _ = (((r₂ + x₂) / 2 : ℝ) : ℂ) - (((r₂ - x₂) / 2 : ℝ) : ℂ) +
            2 * ((y₂ / 2 : ℝ) : ℂ) * Complex.I := by rw [huC, hvC, huvC]
      _ = (x₂ : ℂ) + (y₂ : ℂ) * Complex.I := by push_cast; ring
  refine ⟨μ₁, μ₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc μ₁ ^ 6 = (μ₁ ^ 2) ^ 3 := by ring
      _ = (t₁ : ℂ) ^ 3 := by rw [hμ₁_sq]
      _ = (K : ℂ) * ((t₁ : ℂ) - 1) ^ 2 := by exact_mod_cast ht₁_eq
      _ = (K : ℂ) * (μ₁ ^ 2 - 1) ^ 2 := by rw [hμ₁_sq]
  · calc μ₂ ^ 6 = (μ₂ ^ 2) ^ 3 := by ring
      _ = t₂ ^ 3 := by rw [hμ₂_sq]
      _ = (K : ℂ) * (t₂ - 1) ^ 2 := ht₂_cube
      _ = (K : ℂ) * (μ₂ ^ 2 - 1) ^ 2 := by rw [hμ₂_sq]
  · simp only [μ₁, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq1 : Real.sqrt t₁ ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt ht₁_pos.le]; linarith
    nlinarith [Real.sqrt_nonneg t₁]
  · have h1 : (1 : ℝ) < ‖μ₂‖ ^ 2 := by
      rw [Complex.sq_norm]; simp only [μ₂, Complex.normSq_add_mul_I]; linarith
    nlinarith [norm_nonneg μ₂]
  · simp [μ₁]
  · simp [μ₂, hv₂_pos]

private noncomputable def coordC (w : Fin 6 → (Fin 6 → ℂ)) (j : Fin 6) (h : Fin 6 → ℝ) : ℂ :=
  w j ⬝ᵥ (fun i ↦ (h i : ℂ))

private noncomputable def modalSumSq (w : Fin 6 → (Fin 6 → ℂ)) (h : Fin 6 → ℝ) : ℝ :=
  ∑ j : Fin 6, ‖coordC w j h‖ ^ 2

private noncomputable def modalLyapDiff (w : Fin 6 → (Fin 6 → ℂ)) (h : Fin 6 → ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ ¬ j.1 < 2), ‖coordC w j h‖ ^ 2) -
  (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.1 < 2), ‖coordC w j h‖ ^ 2)

/-- Coercivity and upper quadratic bounds for `modalSumSq w` when `w` is biorthogonal to `v`. -/
private lemma modalSumSq_bounds {v w : Fin 6 → (Fin 6 → ℂ)}
    (hd_ne : ∀ j : Fin 6, w j ⬝ᵥ v j ≠ 0)
    (hbiorth : ∀ j k : Fin 6, j ≠ k → w j ⬝ᵥ v k = 0) :
    (∃ c_min > 0, ∀ h : Fin 6 → ℝ, c_min * ‖h‖ ^ 2 ≤ modalSumSq w h) ∧
    (∃ W_bound > 0, ∀ h : Fin 6 → ℝ, modalSumSq w h ≤ W_bound * ‖h‖ ^ 2) := by
  let embedC : (Fin 6 → ℝ) → (Fin 6 → ℂ) := fun h i ↦ (h i : ℂ)
  have hQ_cont : Continuous (modalSumSq w) := by
    unfold modalSumSq coordC dotProduct
    fun_prop
  have hQ_pos : ∀ h : Fin 6 → ℝ, h ≠ 0 → 0 < modalSumSq w h := by
    intro h hh
    by_contra hle
    push Not at hle
    have hzero : ∀ j : Fin 6, w j ⬝ᵥ embedC h = 0 := by
      intro j
      have hj_le : ‖coordC w j h‖ ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖coordC w k h‖) (Finset.mem_univ j)).trans hle
      have hj_0 : ‖coordC w j h‖ = 0 := by nlinarith [norm_nonneg (coordC w j h)]
      exact norm_eq_zero.mp hj_0
    let M : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun j i ↦ w j i
    let N : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i k ↦ (w k ⬝ᵥ v k)⁻¹ * v k i
    have hMN : M * N = 1 := by
      ext j k
      simp only [M, N, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hdot : ∑ i : Fin 6, w j i * ((w k ⬝ᵥ v k)⁻¹ * v k i) =
          (w k ⬝ᵥ v k)⁻¹ * (w j ⬝ᵥ v k) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hdot]
      split_ifs with hjk
      · subst hjk; exact inv_mul_cancel₀ (hd_ne j)
      · rw [hbiorth j k hjk, mul_zero]
    have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
    have hMh : M *ᵥ embedC h = 0 := by ext j; exact hzero j
    have hvec0 : embedC h = 0 := by
      calc embedC h = (1 : Matrix (Fin 6) (Fin 6) ℂ) *ᵥ embedC h := (Matrix.one_mulVec _).symm
        _ = (N * M) *ᵥ embedC h := by rw [hNM]
        _ = N *ᵥ (M *ᵥ embedC h) := (Matrix.mulVec_mulVec (embedC h) N M).symm
        _ = 0 := by rw [hMh, Matrix.mulVec_zero]
    apply hh
    ext i
    exact Complex.ofReal_eq_zero.mp (congr_fun hvec0 i)
  let u_unit : Fin 6 → ℝ := fun _ ↦ 1
  have hu_unit_norm : ‖u_unit‖ = 1 := by
    simp [u_unit, pi_norm_const]
  obtain ⟨h_min, hh_min_mem, hh_min_isMin⟩ :=
    (isCompact_sphere (0 : Fin 6 → ℝ) 1).exists_isMinOn
      ⟨u_unit, by simp [hu_unit_norm]⟩ hQ_cont.continuousOn
  have hh_min_ne : h_min ≠ 0 := by intro h0; simp [h0] at hh_min_mem
  set c_min : ℝ := modalSumSq w h_min
  have hc_min_pos : 0 < c_min := hQ_pos h_min hh_min_ne
  have hQ_coercive : ∀ h : Fin 6 → ℝ, c_min * ‖h‖ ^ 2 ≤ modalSumSq w h := by
    intro h
    by_cases hh : h = 0
    · simp [hh, modalSumSq, coordC, dotProduct]
    · have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      have hunit : ‖h‖⁻¹ • h ∈ Metric.sphere (0 : Fin 6 → ℝ) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hle : modalSumSq w h_min ≤ modalSumSq w (‖h‖⁻¹ • h) := hh_min_isMin hunit
      have hscale : modalSumSq w (‖h‖⁻¹ • h) = (‖h‖⁻¹) ^ 2 * modalSumSq w h := by
        dsimp only [modalSumSq, coordC, dotProduct]
        have hterm : ∀ j : Fin 6,
            ‖∑ i : Fin 6, w j i * (((‖h‖⁻¹ • h) i : ℝ) : ℂ)‖ ^ 2 =
              (‖h‖⁻¹) ^ 2 * ‖∑ i : Fin 6, w j i * (h i : ℂ)‖ ^ 2 := by
          intro j
          have hsum : ∑ i : Fin 6, w j i * (((‖h‖⁻¹ • h) i : ℝ) : ℂ) =
              ((‖h‖⁻¹ : ℝ) : ℂ) * ∑ i : Fin 6, w j i * (h i : ℂ) := by
            simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
          ring
        simp_rw [hterm]
        rw [← Finset.mul_sum]
      rw [hscale] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖h‖)
      have hcancel : ‖h‖ ^ 2 * ((‖h‖⁻¹) ^ 2 * modalSumSq w h) = modalSumSq w h := by
        field_simp [hnorm_pos.ne']
      linarith
  let W_bound : ℝ := ∑ j : Fin 6, (∑ i : Fin 6, ‖w j i‖) ^ 2
  have hz_bound : ∀ j : Fin 6, ∀ h : Fin 6 → ℝ,
      ‖coordC w j h‖ ≤ (∑ i : Fin 6, ‖w j i‖) * ‖h‖ := by
    intro j h
    calc ‖∑ i : Fin 6, w j i * (h i : ℂ)‖
        ≤ ∑ i : Fin 6, ‖w j i * (h i : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 6, ‖w j i‖ * ‖h‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) (norm_nonneg _)
      _ = (∑ i : Fin 6, ‖w j i‖) * ‖h‖ := (Finset.sum_mul _ _ _).symm
  have hQ_upper : ∀ h : Fin 6 → ℝ, modalSumSq w h ≤ W_bound * ‖h‖ ^ 2 := by
    intro h
    calc ∑ j : Fin 6, ‖coordC w j h‖ ^ 2
        ≤ ∑ j : Fin 6, ((∑ i : Fin 6, ‖w j i‖) * ‖h‖) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg
              (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))]
            exact hz_bound j h)
      _ = W_bound * ‖h‖ ^ 2 := by
          dsimp only [W_bound]; simp only [mul_pow, ← Finset.sum_mul]
  have hW_pos : 0 < W_bound := by
    have h1 := hQ_coercive u_unit
    have h2 := hQ_upper u_unit
    rw [hu_unit_norm, one_pow, mul_one] at h1 h2
    linarith
  exact ⟨⟨c_min, hc_min_pos, hQ_coercive⟩, ⟨W_bound, hW_pos, hQ_upper⟩⟩

/-- Indefinite quadratic Lyapunov instability: if `f u₀ = u₀`, `HasFDerivAt f A u₀`, `w`
diagonalizes `A` into stable (`j < 2`, `‖μs j‖ < 1`) and unstable (`j ≥ 2`, `‖μs j‖ > 1`) modes
with quadratic bounds `c_min * ‖h‖^2 ≤ modalSumSq w h ≤ W_bound * ‖h‖^2`, and `h_dir` has
`0 < modalLyapDiff w h_dir` and enters `S` for small `t > 0`, then `u₀` is not discrete-time
Lyapunov stable in `S`. -/
private theorem indefinite_lyapunov_instability
    {f : (Fin 6 → ℝ) → (Fin 6 → ℝ)} {S : Set (Fin 6 → ℝ)} {u₀ : Fin 6 → ℝ}
    {A : Matrix (Fin 6) (Fin 6) ℝ}
    (hf_fix : f u₀ = u₀)
    (hf_deriv : HasFDerivAt f A.mulVecLin.toContinuousLinearMap u₀)
    {w : Fin 6 → (Fin 6 → ℂ)} {μs : Fin 6 → ℂ}
    (hw_eig : ∀ j : Fin 6, ∀ h : Fin 6 → ℝ, coordC w j (A *ᵥ h) = μs j * coordC w j h)
    {κ : ℝ} (hκ_pos : 0 < κ)
    (hκ_stable : ∀ j : Fin 6, j.1 < 2 → κ ≤ 1 - ‖μs j‖ ^ 2)
    (hκ_unstable : ∀ j : Fin 6, ¬ j.1 < 2 → κ ≤ ‖μs j‖ ^ 2 - 1)
    {c_min W_bound : ℝ} (hc_min_pos : 0 < c_min) (hW_pos : 0 < W_bound)
    (hQ_coercive : ∀ h : Fin 6 → ℝ, c_min * ‖h‖ ^ 2 ≤ modalSumSq w h)
    (hQ_upper : ∀ h : Fin 6 → ℝ, modalSumSq w h ≤ W_bound * ‖h‖ ^ 2)
    {h_dir : Fin 6 → ℝ} (hV_dir_pos : 0 < modalLyapDiff w h_dir)
    {t_max : ℝ} (ht_max_pos : 0 < t_max)
    (hS_enter : ∀ t : ℝ, 0 < t → t < t_max → u₀ + t • h_dir ∈ S) :
    ¬ Dynamics.IsDiscreteLyapunovStableIn f S u₀ := by
  intro hlyap
  have hV_le_Q : ∀ h : Fin 6 → ℝ, modalLyapDiff w h ≤ modalSumSq w h := by
    intro h
    dsimp only [modalLyapDiff, modalSumSq]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 6 ↦ j.1 < 2)
      (fun j ↦ ‖coordC w j h‖ ^ 2)).symm
    have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.1 < 2), ‖coordC w j h‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hV_lin_growth : ∀ h : Fin 6 → ℝ,
      κ * modalSumSq w h ≤ modalLyapDiff w (A *ᵥ h) - modalLyapDiff w h := by
    intro h
    have hterm_ge : ∀ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ ¬ j.1 < 2),
        κ * ‖coordC w j h‖ ^ 2 ≤ ‖coordC w j (A *ᵥ h)‖ ^ 2 - ‖coordC w j h‖ ^ 2 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hw_eig, norm_mul]
      have hκ1 := hκ_unstable j hj
      nlinarith [sq_nonneg ‖coordC w j h‖]
    have hterm_le : ∀ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.1 < 2),
        κ * ‖coordC w j h‖ ^ 2 ≤ ‖coordC w j h‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hw_eig, norm_mul]
      have hκ2 := hκ_stable j hj
      nlinarith [sq_nonneg ‖coordC w j h‖]
    have hsum1 := Finset.sum_le_sum hterm_ge
    have hsum2 := Finset.sum_le_sum hterm_le
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum1 hsum2
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 6 ↦ j.1 < 2)
      (fun j ↦ ‖coordC w j h‖ ^ 2)
    have hdist_κ : κ * ∑ j : Fin 6, ‖coordC w j h‖ ^ 2 =
        κ * (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.1 < 2), ‖coordC w j h‖ ^ 2) +
        κ * (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ ¬ j.1 < 2), ‖coordC w j h‖ ^ 2) := by
      rw [← hsplit, mul_add]
    dsimp only [modalLyapDiff, modalSumSq]
    linarith [hsum1, hsum2, hdist_κ]
  let g : (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun h ↦ f (u₀ + h) - u₀
  have hg0 : g 0 = 0 := by simp [g, hf_fix]
  have hg_fderiv : HasFDerivAt g A.mulVecLin.toContinuousLinearMap 0 := by
    have hshift :
        HasFDerivAt (fun h : Fin 6 → ℝ ↦ u₀ + h) (ContinuousLinearMap.id ℝ (Fin 6 → ℝ)) 0 :=
      (hasFDerivAt_id (0 : Fin 6 → ℝ)).const_add u₀
    rw [← add_zero u₀] at hf_deriv
    have hcomp := hf_deriv.comp (0 : Fin 6 → ℝ) hshift
    simpa [g, hf_fix] using hcomp.sub_const u₀
  have hz_bound : ∀ j : Fin 6, ∀ h : Fin 6 → ℝ,
      ‖coordC w j h‖ ≤ (∑ i : Fin 6, ‖w j i‖) * ‖h‖ := by
    intro j h
    calc ‖∑ i : Fin 6, w j i * (h i : ℂ)‖
        ≤ ∑ i : Fin 6, ‖w j i * (h i : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 6, ‖w j i‖ * ‖h‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) (norm_nonneg _)
      _ = (∑ i : Fin 6, ‖w j i‖) * ‖h‖ := (Finset.sum_mul _ _ _).symm
  let W_raw : ℝ := ∑ j : Fin 6, (∑ i : Fin 6, ‖w j i‖) ^ 2
  have hW_raw_nonneg : 0 ≤ W_raw := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set c_gain : ℝ := κ * c_min
  have hc_gain_pos : 0 < c_gain := mul_pos hκ_pos hc_min_pos
  set C_lip : ℝ := (2 * ‖A.mulVecLin.toContinuousLinearMap‖ + 1) * W_raw + 1
  have hC_lip_pos : 0 < C_lip := by positivity
  set ε : ℝ := min 1 (c_gain / (2 * C_lip))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hc_gain_pos (by positivity))
  obtain ⟨r₀, hr₀_pos, hr₀_spec⟩ :=
    Metric.eventually_nhds_iff.mp (hg_fderiv.isLittleO.def hε_pos)
  have hV_step : ∀ h : Fin 6 → ℝ, ‖h‖ < r₀ →
      modalLyapDiff w h + (c_gain / 2) * ‖h‖ ^ 2 ≤ modalLyapDiff w (g h) := by
    intro h hh_r0
    by_cases hh0 : h = 0
    · simp [hh0, hg0, modalLyapDiff, coordC, dotProduct]
    · have hh_norm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hdist : dist h 0 < r₀ := by simpa [dist_zero_right] using hh_r0
      have hR_raw := hr₀_spec hdist
      simp only [sub_zero, hg0, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply] at hR_raw
      set R : Fin 6 → ℝ := g h - A *ᵥ h
      have hR_bound : ‖R‖ ≤ ε * ‖h‖ := hR_raw
      have hR_le_h : ‖R‖ ≤ ‖h‖ :=
        hR_bound.trans (mul_le_of_le_one_left hh_norm_pos.le (min_le_left _ _))
      have hAh_bound : ‖A *ᵥ h‖ ≤ ‖A.mulVecLin.toContinuousLinearMap‖ * ‖h‖ :=
        A.mulVecLin.toContinuousLinearMap.le_opNorm h
      have hdiff_V : |modalLyapDiff w (A *ᵥ h + R) - modalLyapDiff w (A *ᵥ h)| ≤
          C_lip * ‖R‖ * ‖h‖ := by
        have hterm_diff : ∀ j : Fin 6,
            |‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2| ≤
              (2 * ‖A.mulVecLin.toContinuousLinearMap‖ + 1) * (∑ i : Fin 6, ‖w j i‖) ^ 2 *
                ‖R‖ * ‖h‖ := by
          intro j
          have hz_add : coordC w j (A *ᵥ h + R) = coordC w j (A *ᵥ h) + coordC w j R := by
            dsimp only [coordC, dotProduct]
            simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
          rw [hz_add]
          have htri : |‖coordC w j (A *ᵥ h) + coordC w j R‖ - ‖coordC w j (A *ᵥ h)‖| ≤
              ‖coordC w j R‖ := by
            have := abs_norm_sub_norm_le (coordC w j (A *ᵥ h) + coordC w j R) (coordC w j (A *ᵥ h))
            rwa [add_sub_cancel_left] at this
          have hsum_norm : ‖coordC w j (A *ᵥ h) + coordC w j R‖ + ‖coordC w j (A *ᵥ h)‖ ≤
              (2 * ‖A.mulVecLin.toContinuousLinearMap‖ + 1) * (∑ i : Fin 6, ‖w j i‖) * ‖h‖ := by
            have h1 := hz_bound j (A *ᵥ h)
            have h2 := hz_bound j R
            have hw_nn : 0 ≤ ∑ i : Fin 6, ‖w j i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            calc ‖coordC w j (A *ᵥ h) + coordC w j R‖ + ‖coordC w j (A *ᵥ h)‖
                ≤ (‖coordC w j (A *ᵥ h)‖ + ‖coordC w j R‖) + ‖coordC w j (A *ᵥ h)‖ := by
                  linarith [norm_add_le (coordC w j (A *ᵥ h)) (coordC w j R)]
              _ ≤ 2 * ((∑ i, ‖w j i‖) * (‖A.mulVecLin.toContinuousLinearMap‖ * ‖h‖)) +
                    (∑ i, ‖w j i‖) * ‖h‖ := by
                  nlinarith [mul_le_mul_of_nonneg_left hAh_bound hw_nn,
                    mul_le_mul_of_nonneg_left hR_le_h hw_nn]
              _ = (2 * ‖A.mulVecLin.toContinuousLinearMap‖ + 1) * (∑ i, ‖w j i‖) * ‖h‖ := by ring
          have hsq_diff : |‖coordC w j (A *ᵥ h) + coordC w j R‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2| =
              |‖coordC w j (A *ᵥ h) + coordC w j R‖ - ‖coordC w j (A *ᵥ h)‖| *
                (‖coordC w j (A *ᵥ h) + coordC w j R‖ + ‖coordC w j (A *ᵥ h)‖) := by
            rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), mul_comm]
          rw [hsq_diff]
          calc |‖coordC w j (A *ᵥ h) + coordC w j R‖ - ‖coordC w j (A *ᵥ h)‖| *
                  (‖coordC w j (A *ᵥ h) + coordC w j R‖ + ‖coordC w j (A *ᵥ h)‖)
              ≤ ((∑ i, ‖w j i‖) * ‖R‖) *
                  ((2 * ‖A.mulVecLin.toContinuousLinearMap‖ + 1) * (∑ i, ‖w j i‖) * ‖h‖) :=
                mul_le_mul (htri.trans (hz_bound j R)) hsum_norm (by positivity)
                  (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
            _ = (2 * ‖A.mulVecLin.toContinuousLinearMap‖ + 1) * (∑ i, ‖w j i‖) ^ 2 *
                  ‖R‖ * ‖h‖ := by ring
        have hV_eq : modalLyapDiff w (A *ᵥ h + R) - modalLyapDiff w (A *ᵥ h) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ ¬ j.1 < 2),
              (‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2)) -
            (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.1 < 2),
              (‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2)) := by
          dsimp only [modalLyapDiff]; simp only [Finset.sum_sub_distrib]; ring
        rw [hV_eq]
        have hsum_bound :
            |(∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ ¬ j.1 < 2),
                (‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2)) -
              (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.1 < 2),
                (‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2))| ≤
              ((2 * ‖A.mulVecLin.toContinuousLinearMap‖ + 1) * W_raw) * ‖R‖ * ‖h‖ := by
          calc |(∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ ¬ j.1 < 2),
                  (‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2)) -
                (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.1 < 2),
                  (‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2))|
              ≤ ∑ j : Fin 6, |‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2| := by
                have hsplit :=
                  Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 6 ↦ j.1 < 2)
                    (fun j ↦ |‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2|)
                have h1 := norm_sum_le (Finset.univ.filter (fun j : Fin 6 ↦ ¬ j.1 < 2))
                  (fun j ↦ ‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2)
                have h2 := norm_sum_le (Finset.univ.filter (fun j : Fin 6 ↦ j.1 < 2))
                  (fun j ↦ ‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2)
                simp only [Real.norm_eq_abs] at h1 h2
                linarith [abs_sub (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ ¬ j.1 < 2),
                  (‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2))
                  (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.1 < 2),
                    (‖coordC w j (A *ᵥ h + R)‖ ^ 2 - ‖coordC w j (A *ᵥ h)‖ ^ 2))]
            _ ≤ ∑ j : Fin 6, ((2 * ‖A.mulVecLin.toContinuousLinearMap‖ + 1) *
                  (∑ i, ‖w j i‖) ^ 2 * ‖R‖ * ‖h‖) := Finset.sum_le_sum fun j _ ↦ hterm_diff j
            _ = ((2 * ‖A.mulVecLin.toContinuousLinearMap‖ + 1) * W_raw) * ‖R‖ * ‖h‖ := by
                dsimp only [W_raw]; simp only [Finset.sum_mul, Finset.mul_sum]
        have hlip_le : ((2 * ‖A.mulVecLin.toContinuousLinearMap‖ + 1) * W_raw) * ‖R‖ * ‖h‖ ≤
            C_lip * ‖R‖ * ‖h‖ := by
          have h1 : (2 * ‖A.mulVecLin.toContinuousLinearMap‖ + 1) * W_raw ≤ C_lip := by
            dsimp only [C_lip]; linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (norm_nonneg R)) hh_norm_pos.le
        exact hsum_bound.trans hlip_le
      have hR_small : C_lip * ‖R‖ * ‖h‖ ≤ (c_gain / 2) * ‖h‖ ^ 2 := by
        have hε2 : ε ≤ c_gain / (2 * C_lip) := min_le_right _ _
        have hstep1 : C_lip * ‖R‖ ≤ (c_gain / 2) * ‖h‖ := by
          calc C_lip * ‖R‖ ≤ C_lip * (ε * ‖h‖) :=
                mul_le_mul_of_nonneg_left hR_bound hC_lip_pos.le
            _ = (C_lip * ε) * ‖h‖ := by ring
            _ ≤ (c_gain / 2) * ‖h‖ := by
                have : C_lip * ε ≤ c_gain / 2 := by
                  calc C_lip * ε ≤ C_lip * (c_gain / (2 * C_lip)) :=
                        mul_le_mul_of_nonneg_left hε2 hC_lip_pos.le
                    _ = c_gain / 2 := by field_simp [hC_lip_pos.ne']
                exact mul_le_mul_of_nonneg_right this hh_norm_pos.le
        calc C_lip * ‖R‖ * ‖h‖ ≤ ((c_gain / 2) * ‖h‖) * ‖h‖ :=
              mul_le_mul_of_nonneg_right hstep1 hh_norm_pos.le
          _ = (c_gain / 2) * ‖h‖ ^ 2 := by ring
      have hgh_eq : g h = A *ᵥ h + R := by dsimp only [R]; abel
      rw [hgh_eq]
      have hlin := hV_lin_growth h
      have hcoerc := hQ_coercive h
      have hcg : c_gain * ‖h‖ ^ 2 ≤ κ * modalSumSq w h := by
        dsimp only [c_gain]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hcoerc hκ_pos.le
      linarith [(abs_le.mp (hdiff_V.trans hR_small)).1]
  rw [Dynamics.isDiscreteLyapunovStableIn_iff_norm] at hlyap
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hlyap (r₀ / 2) (by linarith)
  have hh_dir_ne : h_dir ≠ 0 := by
    intro h0; simp [h0, modalLyapDiff, coordC, dotProduct] at hV_dir_pos
  have hh_dir_norm : 0 < ‖h_dir‖ := norm_pos_iff.mpr hh_dir_ne
  let t₀ : ℝ := min (δ / (2 * ‖h_dir‖)) (t_max / 2)
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by linarith)
  have ht₀_lt_tmax : t₀ < t_max := (min_le_right _ _).trans_lt (by linarith)
  set h₀ : Fin 6 → ℝ := t₀ • h_dir
  have hh₀_norm : ‖h₀‖ < δ := by
    calc ‖h₀‖ = t₀ * ‖h_dir‖ := by rw [norm_smul, Real.norm_of_nonneg ht₀_pos.le]
      _ ≤ (δ / (2 * ‖h_dir‖)) * ‖h_dir‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hh_dir_norm.le
      _ = δ / 2 := by field_simp [hh_dir_norm.ne']
      _ < δ := by linarith
  have hV_h₀_pos : 0 < modalLyapDiff w h₀ := by
    have hV_scale : modalLyapDiff w h₀ = t₀ ^ 2 * modalLyapDiff w h_dir := by
      have hz_scale : ∀ j : Fin 6, coordC w j h₀ = (t₀ : ℂ) * coordC w j h_dir := by
        intro j
        dsimp only [coordC, h₀, dotProduct]
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only [modalLyapDiff]
      simp only [hz_scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le,
        mul_pow, ← Finset.mul_sum]
      ring
    rw [hV_scale]
    exact mul_pos (sq_pos_of_pos ht₀_pos) hV_dir_pos
  set h_orb : ℕ → (Fin 6 → ℝ) := fun n ↦ f^[n] (u₀ + h₀) - u₀
  have hh_orb_norm : ∀ n : ℕ, ‖h_orb n‖ < r₀ := by
    intro n
    have hh₀_dist : ‖(u₀ + h₀) - u₀‖ < δ := by rwa [add_sub_cancel_left]
    have h1 : ‖h_orb n‖ < r₀ / 2 :=
      hδ_spec (u₀ + h₀) (hS_enter t₀ ht₀_pos ht₀_lt_tmax) hh₀_dist n
    linarith
  have hh_orb_step : ∀ n : ℕ, h_orb (n + 1) = g (h_orb n) := by
    intro n
    have : h_orb (n + 1) = f (u₀ + h_orb n) - u₀ := by
      simp only [h_orb, Function.iterate_succ_apply', add_sub_cancel]
    exact this
  have hV_lower : ∀ n : ℕ,
      modalLyapDiff w h₀ + (n : ℝ) * ((c_gain / (2 * W_bound)) * modalLyapDiff w h₀) ≤
        modalLyapDiff w (h_orb n) := by
    intro n
    induction n with
    | zero => simp [h_orb]
    | succ n ih =>
      rw [hh_orb_step n]
      have hstep := hV_step (h_orb n) (hh_orb_norm n)
      have hnorm_ge : modalLyapDiff w (h_orb n) / W_bound ≤ ‖h_orb n‖ ^ 2 := by
        have h1 : modalLyapDiff w (h_orb n) ≤ W_bound * ‖h_orb n‖ ^ 2 :=
          (hV_le_Q (h_orb n)).trans (hQ_upper (h_orb n))
        exact (div_le_iff₀ hW_pos).mpr (by linarith)
      have hinc : (c_gain / (2 * W_bound)) * modalLyapDiff w h₀ ≤
          (c_gain / 2) * ‖h_orb n‖ ^ 2 := by
        have hnn : 0 ≤ (n : ℝ) * ((c_gain / (2 * W_bound)) * modalLyapDiff w h₀) := by positivity
        calc (c_gain / (2 * W_bound)) * modalLyapDiff w h₀
            ≤ (c_gain / (2 * W_bound)) * modalLyapDiff w (h_orb n) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (c_gain / 2) * (modalLyapDiff w (h_orb n) / W_bound) := by ring
          _ ≤ (c_gain / 2) * ‖h_orb n‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
      push_cast
      linarith
  have hstep_pos : 0 < (c_gain / (2 * W_bound)) * modalLyapDiff w h₀ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((W_bound * r₀ ^ 2 - modalLyapDiff w h₀) / ((c_gain / (2 * W_bound)) * modalLyapDiff w h₀))
  have hupper_N : modalLyapDiff w (h_orb N) ≤ W_bound * r₀ ^ 2 := by
    calc modalLyapDiff w (h_orb N) ≤ modalSumSq w (h_orb N) := hV_le_Q _
      _ ≤ W_bound * ‖h_orb N‖ ^ 2 := hQ_upper _
      _ ≤ W_bound * r₀ ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr₀_pos.le]
            exact (hh_orb_norm N).le)) hW_pos.le
  have hlower_N := hV_lower N
  have hmul_N : W_bound * r₀ ^ 2 - modalLyapDiff w h₀ <
      (N : ℝ) * ((c_gain / (2 * W_bound)) * modalLyapDiff w h₀) :=
    (div_lt_iff₀ hstep_pos).mp hN
  linarith

/-- If `K = p * q / (α + 1) ^ 2` satisfies the spectral split condition
`exists_characteristic_spectrum`, then `equilibriumVec α` is not discrete-time globally
asymptotically stable in `positiveStateSet`. -/
private theorem not_globally_asymptotically_stable_of_spectral_split {α p q : ℝ}
    (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    (hK2 : p * q / (α + 1) ^ 2 < 2)
    (hK_bound : ∀ t : ℝ, p * q / (α + 1) ^ 2 ≤ t → t ≤ 1 →
      (p * q / (α + 1) ^ 2) * (t - 1) ^ 2 < t ^ 3) :
    ¬ Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (stateStepMap α p q) positiveStateSet (equilibriumVec α) := by
  intro hgas
  have hK0 : 0 < p * q / (α + 1) ^ 2 := by positivity
  obtain ⟨μ₁, μ₂, hchar₁, hchar₂, hμ₁_lt, hμ₂_gt, hμ₁_im, hμ₂_im⟩ :=
    exists_characteristic_spectrum hK0 hK2 hK_bound
  set A := jacobianAtEquilibrium α p q
  set Aℂ := A.map Complex.ofReal
  set ap : ℂ := (p : ℂ) / ((α : ℂ) + 1)
  set aq : ℂ := (q : ℂ) / ((α : ℂ) + 1)
  have hapq : ap * aq = ((p * q / (α + 1) ^ 2 : ℝ) : ℂ) := by
    have hα1 : (α : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : α + 1 ≠ 0)
    dsimp only [ap, aq]; push_cast; field_simp
  have hap : ap ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
    (by exact_mod_cast (by linarith : α + 1 ≠ 0))
  let μs : Fin 6 → ℂ := fun j ↦
    match j.1 with
    | 0 => μ₁
    | 1 => -μ₁
    | 2 => μ₂
    | 3 => -μ₂
    | 4 => star μ₂
    | _ => -star μ₂
  have hμ_norm : ∀ j : Fin 6, ‖μs j‖ = if j.1 < 2 then ‖μ₁‖ else ‖μ₂‖ := by
    intro j; fin_cases j <;> simp [μs]
  have hμ_ne_zero : ∀ j : Fin 6, μs j ≠ 0 := by
    intro j
    have hpos : 0 < ‖μs j‖ := by
      rw [hμ_norm j]
      split_ifs
      · by_contra h0
        have hμ₁_0 : μ₁ = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
        rw [hμ₁_0] at hchar₁
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, even_two,
          Even.neg_pow, one_pow, mul_one] at hchar₁
        exact Complex.ofReal_ne_zero.mpr hK0.ne' hchar₁.symm
      · linarith
    exact norm_ne_zero_iff.mp hpos.ne'
  have hμ_sq_ne_one : ∀ j : Fin 6, μs j ^ 2 ≠ 1 := by
    intro j hsq
    have hnorm1 : ‖μs j‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
    rw [hμ_norm j] at hnorm1
    split_ifs at hnorm1 <;> nlinarith [norm_nonneg μ₁, norm_nonneg μ₂]
  have hμ_char : ∀ j : Fin 6, μs j ^ 6 = ((p * q / (α + 1) ^ 2 : ℝ) : ℂ) * (μs j ^ 2 - 1) ^ 2 := by
    have hstar : star μ₂ ^ 6 = ((p * q / (α + 1) ^ 2 : ℝ) : ℂ) * (star μ₂ ^ 2 - 1) ^ 2 := by
      simpa using congr_arg star hchar₂
    intro j
    fin_cases j <;> dsimp only [μs]
    · exact hchar₁
    · simp only [even_two, Even.neg_pow, (by decide : Even 6)]; exact hchar₁
    · exact hchar₂
    · simp only [even_two, Even.neg_pow, (by decide : Even 6)]; exact hchar₂
    · exact hstar
    · simp only [even_two, Even.neg_pow, (by decide : Even 6)]; exact hstar
  have hlam3 : ∀ j : Fin 6, μs j ^ 2 ≠ 3 := by
    intro j h3
    have hnorm_sq : ‖μs j‖ ^ 2 = 3 := by
      have : ‖μs j ^ 2‖ = ‖(3 : ℂ)‖ := congr_arg norm h3
      simp only [norm_pow, Complex.norm_ofNat] at this
      exact this
    rw [hμ_norm j] at hnorm_sq
    split_ifs at hnorm_sq with hj_lt
    · nlinarith [norm_nonneg μ₁]
    · have hμ₂_sq3 : μ₂ ^ 2 = 3 := by
        fin_cases j <;> simp at hj_lt
        · simpa [μs] using h3
        · have : (-μ₂) ^ 2 = 3 := by simpa [μs] using h3
          linear_combination this
        · have hst : (star μ₂) ^ 2 = 3 := by simpa [μs] using h3
          have := congr_arg star hst
          simpa using this
        · have hst : (-star μ₂) ^ 2 = 3 := by simpa [μs] using h3
          have hst' : (star μ₂) ^ 2 = 3 := by linear_combination hst
          have := congr_arg star hst'
          simpa using this
      have him2 : (μ₂ ^ 2).im = 0 := by rw [hμ₂_sq3]; simp
      rw [sq, Complex.mul_im] at him2
      have hre0 : μ₂.re = 0 := by nlinarith
      have hre2 : (μ₂ ^ 2).re = 3 := by rw [hμ₂_sq3]; simp
      rw [sq, Complex.mul_re, hre0] at hre2
      nlinarith
  have hμ_inj : Function.Injective μs := by
    have hμ₂_ne_star : μ₂ ≠ star μ₂ := by
      intro h; have him := congr_arg Complex.im h; simp at him; linarith
    have hμ₂_ne_neg_star : μ₂ ≠ -star μ₂ := by
      intro h
      have hre : μ₂.re = 0 := by have := congr_arg Complex.re h; simp at this; linarith
      have hμ₂_eq : μ₂ = (μ₂.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
      have hpow6 : μ₂ ^ 6 = -((μ₂.im : ℂ) ^ 6) := by
        conv_lhs => rw [hμ₂_eq]
        calc ((μ₂.im : ℂ) * Complex.I) ^ 6
            = (μ₂.im : ℂ) ^ 6 * (Complex.I ^ 2) ^ 3 := by ring
          _ = -((μ₂.im : ℂ) ^ 6) := by rw [Complex.I_sq]; ring
      have hpow2 : μ₂ ^ 2 = -((μ₂.im : ℂ) ^ 2) := by
        conv_lhs => rw [hμ₂_eq]
        calc ((μ₂.im : ℂ) * Complex.I) ^ 2
            = (μ₂.im : ℂ) ^ 2 * Complex.I ^ 2 := by ring
          _ = -((μ₂.im : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      have hchar2' := hchar₂
      rw [hpow6, hpow2] at hchar2'
      have hreal_eq : -μ₂.im ^ 6 = (p * q / (α + 1) ^ 2) * (-μ₂.im ^ 2 - 1) ^ 2 := by
        exact_mod_cast hchar2'
      have hpos_rhs : 0 ≤ (p * q / (α + 1) ^ 2) * (-μ₂.im ^ 2 - 1) ^ 2 :=
        mul_nonneg hK0.le (sq_nonneg _)
      nlinarith [sq_nonneg (μ₂.im ^ 3)]
    have h0_ne : μ₁ ≠ 0 := hμ_ne_zero 0
    have h2_ne : μ₂ ≠ 0 := hμ_ne_zero 2
    have h4_ne : star μ₂ ≠ 0 := hμ_ne_zero 4
    intro j k hjk
    by_cases hj : j.1 < 2 <;> by_cases hk : k.1 < 2
    · fin_cases j <;> first
      | exact absurd hj (by decide)
      | fin_cases k <;> simp only [μs] at hjk ⊢ <;> first
        | exact absurd hk (by decide)
        | exact absurd hjk (fun heq ↦ h0_ne ((mul_eq_zero.mp
            (by linear_combination heq : (2 : ℂ) * μ₁ = 0)).resolve_left two_ne_zero))
        | exact absurd hjk (fun heq ↦ h0_ne ((mul_eq_zero.mp
            (by linear_combination -heq : (2 : ℂ) * μ₁ = 0)).resolve_left two_ne_zero))
    · exfalso
      have hn : ‖μs j‖ = ‖μs k‖ := congr_arg norm hjk
      rw [hμ_norm j, hμ_norm k] at hn
      simp only [hj, hk, ↓reduceIte] at hn
      linarith
    · exfalso
      have hn : ‖μs j‖ = ‖μs k‖ := congr_arg norm hjk
      rw [hμ_norm j, hμ_norm k] at hn
      simp only [hj, hk, ↓reduceIte] at hn
      linarith
    · fin_cases j <;> first
      | exact absurd hj (by decide)
      | fin_cases k <;> simp only [μs] at hjk ⊢ <;> first
        | exact absurd hk (by decide)
        | exact absurd hjk (fun heq ↦ h2_ne ((mul_eq_zero.mp
            (by linear_combination heq : (2 : ℂ) * μ₂ = 0)).resolve_left two_ne_zero))
        | exact absurd hjk (fun heq ↦ h2_ne ((mul_eq_zero.mp
            (by linear_combination -heq : (2 : ℂ) * μ₂ = 0)).resolve_left two_ne_zero))
        | exact absurd hjk (fun heq ↦ h4_ne ((mul_eq_zero.mp
            (by linear_combination heq : (2 : ℂ) * star μ₂ = 0)).resolve_left two_ne_zero))
        | exact absurd hjk (fun heq ↦ h4_ne ((mul_eq_zero.mp
            (by linear_combination -heq : (2 : ℂ) * star μ₂ = 0)).resolve_left two_ne_zero))
        | exact absurd hjk (fun heq ↦ hμ₂_ne_star (by linear_combination heq))
        | exact absurd hjk (fun heq ↦ hμ₂_ne_star (by linear_combination -heq))
        | exact absurd hjk (fun heq ↦ hμ₂_ne_neg_star (by linear_combination heq))
        | exact absurd hjk (fun heq ↦ hμ₂_ne_neg_star (by linear_combination -heq))
  let v : Fin 6 → (Fin 6 → ℂ) := fun j ↦ rightEigVec ap (μs j)
  let w : Fin 6 → (Fin 6 → ℂ) := fun j ↦ leftEigVec ap aq (μs j)
  have hchar_apq : ∀ j : Fin 6, μs j ^ 6 = ap * aq * (μs j ^ 2 - 1) ^ 2 := by
    intro j; rw [hapq]; exact hμ_char j
  have hd_ne : ∀ j : Fin 6, w j ⬝ᵥ v j ≠ 0 := fun j ↦
    leftEigVec_dot_rightEigVec_ne_zero hap (hμ_ne_zero j) (hμ_sq_ne_one j) (hlam3 j) (hchar_apq j)
  have hbiorth : ∀ j k : Fin 6, j ≠ k → w j ⬝ᵥ v k = 0 := fun j k hjk ↦
    leftEigVec_dot_rightEigVec_of_ne hα hp.ne' (hμ_inj.ne hjk)
      (hμ_sq_ne_one k) (hμ_char j) (hμ_char k)
  obtain ⟨⟨c_min, hc_min_pos, hQ_coercive⟩, ⟨W_bound, hW_pos, hQ_upper⟩⟩ :=
    modalSumSq_bounds hd_ne hbiorth
  let h_dir : Fin 6 → ℝ := fun i ↦ (v 2 i).re
  have hz_dir : ∀ j : Fin 6, coordC w j h_dir =
      (1 / 2 : ℂ) * ((w j ⬝ᵥ v 2) + (w j ⬝ᵥ v 4)) := by
    intro j
    have hv4 : v 4 = fun i ↦ star (v 2 i) := by
      ext i
      have hμ4 : μs 4 = star (μs 2) := by simp [μs]
      dsimp only [v, rightEigVec]
      rw [hμ4]
      have hap_real : star ap = ap := by dsimp only [ap]; simp
      fin_cases i <;> simp [hap_real]
    dsimp only [coordC, h_dir]
    have hre : ∀ c : ℂ, ((c.re : ℝ) : ℂ) = (1 / 2 : ℂ) * (c + star c) := by
      intro c; apply Complex.ext <;> simp; ring
    simp only [hre, dotProduct, hv4]
    calc ∑ i : Fin 6, w j i * ((1 / 2 : ℂ) * (v 2 i + star (v 2 i)))
        = (1 / 2 : ℂ) * ((∑ i, w j i * v 2 i) + (∑ i, w j i * star (v 2 i))) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (1 / 2 : ℂ) * ((∑ i, w j i * v 2 i) + (∑ i, w j i * star (v 2 i))) := rfl
  have hV_dir_pos : 0 < modalLyapDiff w h_dir := by
    have hz0 : coordC w 0 h_dir = 0 := by
      rw [hz_dir, hbiorth 0 2 (by decide), hbiorth 0 4 (by decide)]; simp
    have hz1 : coordC w 1 h_dir = 0 := by
      rw [hz_dir, hbiorth 1 2 (by decide), hbiorth 1 4 (by decide)]; simp
    have hz2 : coordC w 2 h_dir = (1 / 2 : ℂ) * (w 2 ⬝ᵥ v 2) := by
      rw [hz_dir, hbiorth 2 4 (by decide)]; simp
    have hz2_ne : coordC w 2 h_dir ≠ 0 := by
      rw [hz2]; exact mul_ne_zero (by norm_num) (hd_ne 2)
    have hneg_zero :
        (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.1 < 2), ‖coordC w j h_dir‖ ^ 2) = 0 := by
      have : Finset.univ.filter (fun j : Fin 6 ↦ j.1 < 2) = {0, 1} := by decide
      rw [this]; simp [hz0, hz1]
    dsimp only [modalLyapDiff]
    rw [hneg_zero, sub_zero]
    have h2_mem : (2 : Fin 6) ∈ Finset.univ.filter (fun j : Fin 6 ↦ ¬ j.1 < 2) := by decide
    have hle_sum : ‖coordC w 2 h_dir‖ ^ 2 ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ ¬ j.1 < 2), ‖coordC w j h_dir‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖coordC w j h_dir‖) h2_mem
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hz2_ne)) hle_sum
  have hh_dir_ne : h_dir ≠ 0 := by
    intro h0; simp [h0, modalLyapDiff, coordC, dotProduct] at hV_dir_pos
  have hh_dir_norm : 0 < ‖h_dir‖ := norm_pos_iff.mpr hh_dir_ne
  let κ : ℝ := min (‖μ₂‖ ^ 2 - 1) (1 - ‖μ₁‖ ^ 2)
  have hκ_pos : 0 < κ := lt_min (by nlinarith [norm_nonneg μ₂]) (by nlinarith [norm_nonneg μ₁])
  exact indefinite_lyapunov_instability
    (t_max := (α + 1) / ‖h_dir‖)
    (stateStepMap_equilibriumVec hα)
    (hasFDerivAt_stateStepMap_equilibriumVec hα)
    (fun j h ↦ by
      have hmul : (fun i ↦ (((A *ᵥ h) i : ℝ) : ℂ)) = Aℂ *ᵥ (fun i ↦ (h i : ℂ)) := by
        ext i; simp [Aℂ, Matrix.mulVec, dotProduct]
      have hvec : w j ᵥ* Aℂ = μs j • w j :=
        leftEigVec_vecMul_jacobian hα hp.ne' (hμ_char j)
      dsimp only [coordC]
      calc w j ⬝ᵥ (fun i ↦ (((A *ᵥ h) i : ℝ) : ℂ))
          = w j ⬝ᵥ (Aℂ *ᵥ (fun i ↦ (h i : ℂ))) := by rw [hmul]
        _ = (w j ᵥ* Aℂ) ⬝ᵥ (fun i ↦ (h i : ℂ)) :=
            Matrix.dotProduct_mulVec (w j) Aℂ (fun i ↦ (h i : ℂ))
        _ = (μs j • w j) ⬝ᵥ (fun i ↦ (h i : ℂ)) := by rw [hvec]
        _ = μs j * (w j ⬝ᵥ (fun i ↦ (h i : ℂ))) := by rw [smul_dotProduct, smul_eq_mul])
    hκ_pos
    (fun j hj ↦ by
      rw [hμ_norm j, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      exact min_le_right _ _)
    (fun j hj ↦ by
      rw [hμ_norm j, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      exact min_le_left _ _)
    hc_min_pos hW_pos hQ_coercive hQ_upper hV_dir_pos
    (div_pos (by linarith) hh_dir_norm)
    (fun t ht0 htt i ↦ by
      have hi_abs : |(t • h_dir) i| < α + 1 := by
        calc |(t • h_dir) i| ≤ ‖t • h_dir‖ := norm_le_pi_norm (t • h_dir) i
          _ = t * ‖h_dir‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
          _ < ((α + 1) / ‖h_dir‖) * ‖h_dir‖ :=
              mul_lt_mul_of_pos_right htt hh_dir_norm
          _ = α + 1 := div_mul_cancel₀ _ hh_dir_norm.ne'
      have hu_i : equilibriumVec α i = α + 1 := equilibriumVec_apply α i
      simp only [Pi.add_apply, hu_i]
      linarith [(abs_lt.mp hi_abs).1])
    hgas.isDiscreteLyapunovStableIn

end SpectralInstability

/-! ### 3. Unstable examples (Examples 6.3 and 6.4) and Theorem 5.2 counterexample -/

public section

/-- **Example 6.3 (`\label{vd:3}`, `\eqref{E:pt213}`)**: for `α = 0.6`, `p = 0.8`, `q = 1.9`, the
unique positive equilibrium `(1.6, 1.6)` is not globally asymptotically stable in
`positiveStateSet`, while the trajectory from `(1.6, 2.8, 4, 4, 1.5, 6)` is a well-defined
positive solution. -/
theorem example_6_3_not_globally_asymptotically_stable :
    let x := solX (0.6 : ℝ) (0.8 : ℝ) (1.9 : ℝ) 1.6 2.8 4 4 1.5 6
    let y := solY (0.6 : ℝ) (0.8 : ℝ) (1.9 : ℝ) 1.6 2.8 4 4 1.5 6
    IsPositiveSolution (0.6 : ℝ) (0.8 : ℝ) (1.9 : ℝ) x y ∧
      ¬ Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (stateStepMap (0.6 : ℝ) (0.8 : ℝ) (1.9 : ℝ))
          positiveStateSet (equilibriumVec (0.6 : ℝ)) := by
  dsimp only
  refine ⟨isPositiveSolution_sol (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  refine not_globally_asymptotically_stable_of_spectral_split
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro t ht_ge ht_le
  have hK : (0.8 : ℝ) * 1.9 / (0.6 + 1) ^ 2 = 19 / 32 := by norm_num
  rw [hK] at ht_ge ⊢
  nlinarith

/-- **Example 6.4 (`\label{vd:4}`, `\eqref{E:pt214}`)**: for `α = 0.3`, `p = 1.2`, `q = 1.5`, the
unique positive equilibrium `(1.3, 1.3)` is not globally asymptotically stable in
`positiveStateSet`, while the trajectory from `(6, 8, 3, 3, 5, 1)` is a well-defined
positive solution. -/
theorem example_6_4_not_globally_asymptotically_stable :
    let x := solX (0.3 : ℝ) (1.2 : ℝ) (1.5 : ℝ) 6 8 3 3 5 1
    let y := solY (0.3 : ℝ) (1.2 : ℝ) (1.5 : ℝ) 6 8 3 3 5 1
    IsPositiveSolution (0.3 : ℝ) (1.2 : ℝ) (1.5 : ℝ) x y ∧
      ¬ Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (stateStepMap (0.3 : ℝ) (1.2 : ℝ) (1.5 : ℝ))
          positiveStateSet (equilibriumVec (0.3 : ℝ)) := by
  dsimp only
  refine ⟨isPositiveSolution_sol (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  refine not_globally_asymptotically_stable_of_spectral_split
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro t ht_ge ht_le
  have hK : (1.2 : ℝ) * 1.5 / (0.3 + 1) ^ 2 = 180 / 169 := by norm_num
  rw [hK] at ht_ge ⊢
  linarith

/-- **Counterexample to the unguarded statement of Theorem 5.2**: for any `α, p, q > 0`, the
constant equilibrium solution `x_n = y_n = α + 1` satisfies `IsPositiveSolution α p q x y` and
converges to `(α + 1, α + 1)`, yet its error vector `errorVec α x y n = 0` for all `n` (so
`‖errorVec α x y n‖ ^ (1 / n) → 0`), while every eigenvalue `lam` of
`jacobianAtEquilibrium α p q` satisfies `lam ≠ 0` (`‖lam‖ > 0`). -/
theorem counterexample_theorem_5_2_equilibrium {α p q : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q) :
    let x : ℤ → ℝ := fun _ ↦ α + 1
    let y : ℤ → ℝ := fun _ ↦ α + 1
    IsPositiveSolution α p q x y ∧
      Tendsto (fun n : ℕ ↦ x (n : ℤ)) atTop (𝓝 (α + 1)) ∧
      Tendsto (fun n : ℕ ↦ y (n : ℤ)) atTop (𝓝 (α + 1)) ∧
      (∀ n : ℕ, errorVec α x y n = 0) ∧
      (∀ lam : ℂ,
        Module.End.HasEigenvalue
          (Matrix.mulVecLin ((jacobianAtEquilibrium α p q).map Complex.ofReal)) lam →
        lam ≠ 0) := by
  refine ⟨isPositiveSolution_equilibrium hα, tendsto_const_nhds, tendsto_const_nhds, ?_, ?_⟩
  · intro n
    ext i
    fin_cases i <;> simp
  · intro lam hlam
    exact eigenvalue_jacobianAtEquilibrium_ne_zero hα hp hq hlam

end

end Papers.arxiv_2108_05534
