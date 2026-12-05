module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lyons, J. J. P. Veerman, "Linear Nearest
   Neighbor Flocks with All Distinct Agents", arXiv:2102.09020,
   https://arxiv.org/abs/2102.09020, DOI: https://doi.org/10.1140/epjb/s10051-021-00163-2.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09020.SymmetricFlock

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Implicit Differentiation of the Zero Locus and Smooth Branch Existence

Formalization of Section 4 Proposition 4.1 (`\label{agentseq!prop_gamma_expand}`, lines 734–792) and
existence of the two smooth zero-locus branches via the
Implicit Function Theorem for R. Lyons and J. J. P. Veerman,
*Linear Nearest Neighbor Flocks with All Distinct Agents* (`arXiv:2102.09020v1`,
`Symm-Lapl-distinct-Gs-Body.tex`).

## Main declarations

- **Wave speed, dispersion, mode approximation, and first response time**:
  `Papers.arxiv_2102_09020.symmWaveSpeed`, `Papers.arxiv_2102_09020.symmWaveSpeed_def`,
  `Papers.arxiv_2102_09020.agentAvg_inv_pos`, `Papers.arxiv_2102_09020.symmWaveSpeed_pos`,
  `Papers.arxiv_2102_09020.symmDispersionCoeff`,
  `Papers.arxiv_2102_09020.symmDispersionCoeff_def`,
  `Papers.arxiv_2102_09020.symmDispersionCoeff_nonneg`,
  `Papers.arxiv_2102_09020.symmDispersionCoeff_pos`,
  `Papers.arxiv_2102_09020.symmFirstResponseTime`,
  `Papers.arxiv_2102_09020.symmFirstResponseTime_def`,
  `Papers.arxiv_2102_09020.symmFirstResponseTime_eq`,
  `Papers.arxiv_2102_09020.symmModeApprox`, `Papers.arxiv_2102_09020.symmModeApprox_def`,
  `Papers.arxiv_2102_09020.symmModeApprox_eq_N`.
- **Proposition 4.1**:
  `Papers.arxiv_2102_09020.charPolyPhi_zeroLocus_second_order_eq`,
  `Papers.arxiv_2102_09020.charPolyPhi_zeroLocus_third_order_eq`,
  `Papers.arxiv_2102_09020.charPolyPhi_zeroLocus_deriv_sq`,
  `Papers.arxiv_2102_09020.charPolyPhi_zeroLocus_second_deriv`.
- **Existence of smooth zero-locus branches**:
  `Papers.arxiv_2102_09020.exists_symm_zeroLocus_branch`.

## Source correspondence

Corresponds to `Symm-Lapl-distinct-Gs-Body.tex`
(`arXiv:2102.09020v1`, lines 734–792 and 1109–1165):
- `\label{agentseq!prop_gamma_expand}`,
  `\label{agentseq!taylor_solve_c2}` (lines 770–792):
  `Papers.arxiv_2102_09020.charPolyPhi_zeroLocus_second_order_eq`,
  `Papers.arxiv_2102_09020.charPolyPhi_zeroLocus_third_order_eq`,
  `Papers.arxiv_2102_09020.charPolyPhi_zeroLocus_deriv_sq`,
  `Papers.arxiv_2102_09020.charPolyPhi_zeroLocus_second_deriv`.
- `\label{charpolyexpand!eq_gammaCurve}` (lines 734–744):
  `Papers.arxiv_2102_09020.exists_symm_zeroLocus_branch`.
- `\label{cpolyzero!eq_def_c1}`, `\label{soln!eq_T1_estimate}` (lines 1109–1165):
  `Papers.arxiv_2102_09020.symmWaveSpeed`, `Papers.arxiv_2102_09020.symmDispersionCoeff`,
  `Papers.arxiv_2102_09020.symmFirstResponseTime`, `Papers.arxiv_2102_09020.symmModeApprox`,
  `Papers.arxiv_2102_09020.symmFirstResponseTime_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Polynomial Topology Filter
namespace Papers.arxiv_2102_09020

/-! ### 1. Signal Velocity, Dispersion Coefficient, Mode Approximation, and Response Time -/

section WaveParameters

/-- The normalized signal velocity `c_1 = sqrt(1 / (2 Avg(1 / g_x^{(k)})))`. -/
noncomputable def symmWaveSpeed {p : ℕ} (gx : Fin p → ℝ) : ℝ :=
  Real.sqrt (1 / (2 * agentAvg (fun k ↦ 1 / gx k)))

/-- Definitional expansion of `Papers.arxiv_2102_09020.symmWaveSpeed`. -/
theorem symmWaveSpeed_def {p : ℕ} (gx : Fin p → ℝ) :
    symmWaveSpeed gx = Real.sqrt (1 / (2 * agentAvg (fun k ↦ 1 / gx k))) := rfl

/-- Positivity of the harmonic-mean inverse position weight `Avg(1 / g_x^{(k)})` when
`0 < g_x^{(α)}` for all `α`. -/
theorem agentAvg_inv_pos {p : ℕ} [NeZero p] {gx : Fin p → ℝ} (hgx : ∀ α, 0 < gx α) :
    0 < agentAvg (fun k ↦ 1 / gx k) := by
  rw [agentAvg_def]
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsum : 0 < ∑ k : Fin p, 1 / gx k :=
    Finset.sum_pos (fun k _ ↦ one_div_pos.mpr (hgx k)) Finset.univ_nonempty
  exact div_pos hsum hp

/-- The signal velocity `c_1` is strictly positive whenever `0 < g_x^{(α)}` for all `α`. -/
theorem symmWaveSpeed_pos {p : ℕ} [NeZero p] {gx : Fin p → ℝ} (hgx : ∀ α, 0 < gx α) :
    0 < symmWaveSpeed gx := by
  rw [symmWaveSpeed_def]
  exact Real.sqrt_pos.mpr (one_div_pos.mpr (mul_pos two_pos (agentAvg_inv_pos hgx)))

/-- The normalized dispersion coefficient
`c_2 = Avg(g_v^{(k)} / (g_x^{(k)})^2) / (2 Avg(1 / g_x^{(k)}))^2`. -/
noncomputable def symmDispersionCoeff {p : ℕ} (gx gv : Fin p → ℝ) : ℝ :=
  agentAvg (fun k ↦ gv k / (gx k * gx k)) / (2 * agentAvg (fun k ↦ 1 / gx k)) ^ 2

/-- Definitional expansion of `Papers.arxiv_2102_09020.symmDispersionCoeff`. -/
theorem symmDispersionCoeff_def {p : ℕ} (gx gv : Fin p → ℝ) :
    symmDispersionCoeff gx gv =
      agentAvg (fun k ↦ gv k / (gx k * gx k)) / (2 * agentAvg (fun k ↦ 1 / gx k)) ^ 2 := rfl

/-- Nonnegativity of `c_2` when `0 ≤ g_v^{(α)}` for all `α`. -/
theorem symmDispersionCoeff_nonneg {p : ℕ} (gx gv : Fin p → ℝ) (hgv : ∀ α, 0 ≤ gv α) :
    0 ≤ symmDispersionCoeff gx gv := by
  rw [symmDispersionCoeff_def, agentAvg_def]
  have hnum : 0 ≤ (∑ k : Fin p, gv k / (gx k * gx k)) / p :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ div_nonneg (hgv k) (mul_self_nonneg _))
      (Nat.cast_nonneg p)
  exact div_nonneg hnum (sq_nonneg _)

/-- Strict positivity of `c_2` when `0 < g_x^{(α)}`, `0 ≤ g_v^{(α)}`, and at least one
`0 < g_v^{(α₀)}`. -/
theorem symmDispersionCoeff_pos {p : ℕ} [NeZero p] {gx gv : Fin p → ℝ}
    (hgx : ∀ α, 0 < gx α) (hgv : ∀ α, 0 ≤ gv α) (hgv_pos : ∃ α, 0 < gv α) :
    0 < symmDispersionCoeff gx gv := by
  rw [symmDispersionCoeff_def, agentAvg_def]
  obtain ⟨α₀, hα₀⟩ := hgv_pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin p)), 0 ≤ gv k / (gx k * gx k) :=
    fun k _ ↦ div_nonneg (hgv k) (mul_pos (hgx k) (hgx k)).le
  have hterm_pos : 0 < gv α₀ / (gx α₀ * gx α₀) :=
    div_pos hα₀ (mul_pos (hgx α₀) (hgx α₀))
  have hsum : 0 < ∑ k : Fin p, gv k / (gx k * gx k) :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn (Finset.mem_univ α₀))
  have hden : 0 < (2 * agentAvg (fun k ↦ 1 / gx k)) ^ 2 :=
    sq_pos_of_pos (mul_pos two_pos (agentAvg_inv_pos hgx))
  exact div_pos (div_pos hsum hp) hden

/-- The first response time `T_1 = p / c_1` for a signal to traverse `p` agents. -/
noncomputable def symmFirstResponseTime {p : ℕ} (gx : Fin p → ℝ) : ℝ :=
  (p : ℝ) / symmWaveSpeed gx

/-- Definitional expansion of `Papers.arxiv_2102_09020.symmFirstResponseTime`. -/
theorem symmFirstResponseTime_def {p : ℕ} (gx : Fin p → ℝ) :
    symmFirstResponseTime gx = (p : ℝ) / symmWaveSpeed gx := rfl

/-- Closed-form formula `T_1 = p sqrt(2 Avg(1 / g_x^{(k)}))`. -/
theorem symmFirstResponseTime_eq {p : ℕ} (gx : Fin p → ℝ) :
    symmFirstResponseTime gx = (p : ℝ) * Real.sqrt (2 * agentAvg (fun k ↦ 1 / gx k)) := by
  rw [symmFirstResponseTime_def, symmWaveSpeed_def, Real.sqrt_div zero_le_one, Real.sqrt_one,
    one_div, div_inv_eq_mul]

/-- Second-order low-frequency root approximation `γ_m` (`s = ±1`) for mode `m` on `N = pq`
agents at wave number `φ = 2π m / q`. -/
noncomputable def symmModeApprox {p : ℕ} (gx gv : Fin p → ℝ) (q m : ℕ) (s : ℝ) : ℂ :=
  (s : ℂ) * Complex.I * (symmWaveSpeed gx : ℂ) * ((2 * Real.pi * m / (p * q) : ℝ) : ℂ) -
    (symmDispersionCoeff gx gv : ℂ) * (((2 * Real.pi * m / (p * q) : ℝ) : ℂ) ^ 2)

/-- Definitional expansion of `Papers.arxiv_2102_09020.symmModeApprox`. -/
theorem symmModeApprox_def {p : ℕ} (gx gv : Fin p → ℝ) (q m : ℕ) (s : ℝ) :
    symmModeApprox gx gv q m s =
      (s : ℂ) * Complex.I * (symmWaveSpeed gx : ℂ) * ((2 * Real.pi * m / (p * q) : ℝ) : ℂ) -
        (symmDispersionCoeff gx gv : ℂ) * (((2 * Real.pi * m / (p * q) : ℝ) : ℂ) ^ 2) := rfl

/-- Total-agent form of `symmModeApprox` with `N = p * q`. -/
theorem symmModeApprox_eq_N {p : ℕ} (gx gv : Fin p → ℝ) (q m : ℕ) (s : ℝ) :
    symmModeApprox gx gv q m s =
      (s : ℂ) * Complex.I * (symmWaveSpeed gx : ℂ) * ((2 * Real.pi * m / (p * q : ℕ) : ℝ) : ℂ) -
        (symmDispersionCoeff gx gv : ℂ) *
          (((2 * Real.pi * m / (p * q : ℕ) : ℝ) : ℂ) ^ 2) := by
  rw [symmModeApprox_def]
  push_cast
  rfl

end WaveParameters

/-! ### 2. Implicit Differentiation of the Zero Locus (Proposition 4.1) -/

section ImplicitExpansion

private lemma eventually_differentiableAt_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {m : ℕ} (hf : ContDiffAt ℝ (m + 1) f 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t := by
  filter_upwards [hf.eventually (by simp)] with t ht
  exact ht.differentiableAt (by simp)

private lemma hasDerivAt_poly_eval (Q : ℂ[X]) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Q.eval w) (Q.derivative.eval z) z := by
  induction Q using Polynomial.induction_on' with
  | add P R hP hR =>
    convert hP.add hR using 1
    · funext w; simp [Polynomial.eval_add]
    · simp [Polynomial.derivative_add]
  | monomial n c =>
    rcases n with _ | n
    · simpa using hasDerivAt_const z c
    · have h12 : HasDerivAt (fun w : ℂ ↦ (Polynomial.monomial (n + 1) c).eval w)
          ((Polynomial.monomial (n + 1) c).derivative.eval z) z := by
        simpa [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc] using
          (hasDerivAt_pow (n + 1) z).const_mul c
      exact h12

private lemma hasDerivAt_poly_eval_comp {γ : ℝ → ℂ} {φ : ℝ} {γ' : ℂ}
    (hγ : HasDerivAt γ γ' φ) (Q : ℂ[X]) :
    HasDerivAt (fun t : ℝ ↦ Q.eval (γ t)) (Q.derivative.eval (γ φ) * γ') φ := by
  have h12 : HasDerivAt (fun t : ℝ ↦ Q.eval (γ t)) (Q.derivative.eval (γ φ) * γ') φ := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (hasDerivAt_poly_eval Q (γ φ)).scomp φ hγ
  exact h12

private lemma hasDerivAt_cexp_const_mul_ofReal (c : ℂ) (φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t)) (c * Complex.exp (c * φ)) φ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c φ := by
    simpa using (hasDerivAt_id φ |>.ofReal_comp).const_mul c
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (Complex.exp (c * (φ : ℂ)) * c) φ := (Complex.hasDerivAt_exp (c * φ)).comp φ h1
  simpa [mul_comm] using h2

private lemma hasDerivAt_one_sub_cexp_mul_poly {γ : ℝ → ℂ} {φ : ℝ} {γ' : ℂ}
    (hγ : HasDerivAt γ γ' φ) (c : ℂ) (Q : ℂ[X]) :
    HasDerivAt (fun t : ℝ ↦ (1 - Complex.exp (c * t)) * Q.eval (γ t))
      (-(c * Complex.exp (c * φ)) * Q.eval (γ φ) +
        (1 - Complex.exp (c * φ)) * (Q.derivative.eval (γ φ) * γ')) φ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Complex.exp (c * t)) (-(c * Complex.exp (c * φ))) φ := by
    convert (hasDerivAt_const φ (1 : ℂ)).sub (hasDerivAt_cexp_const_mul_ofReal c φ) using 1
    ring
  have h2 := hasDerivAt_poly_eval_comp hγ Q
  have h12 : HasDerivAt (fun t : ℝ ↦ (1 - Complex.exp (c * t)) * Q.eval (γ t))
      (-(c * Complex.exp (c * φ)) * Q.eval (γ φ) +
        (1 - Complex.exp (c * φ)) * (Q.derivative.eval (γ φ) * γ')) φ := h1.mul h2
  exact h12

private lemma iteratedDeriv_poly_eval_zero (Q : ℂ[X]) (m : ℕ) :
    iteratedDeriv m (fun z : ℂ ↦ Q.eval z) 0 = (m.factorial : ℂ) * Q.coeff m := by
  induction m generalizing Q with
  | zero => simp [iteratedDeriv, Polynomial.coeff_zero_eq_eval_zero]
  | succ m ih =>
    have hderiv : deriv (fun z : ℂ ↦ Q.eval z) = fun z : ℂ ↦ Q.derivative.eval z := by
      funext z
      exact (hasDerivAt_poly_eval Q z).deriv
    rw [iteratedDeriv_succ', hderiv, ih Q.derivative, Polynomial.coeff_derivative,
      Nat.factorial_succ]
    push_cast
    ring

private lemma poly_eval_zero_eq_coeff (Q : ℂ[X]) : Q.eval 0 = Q.coeff 0 :=
  (Polynomial.coeff_zero_eq_eval_zero Q).symm

private lemma poly_deriv_eval_zero_eq_coeff (Q : ℂ[X]) : Q.derivative.eval 0 = Q.coeff 1 := by
  have h := iteratedDeriv_poly_eval_zero Q 1
  rw [iteratedDeriv_one] at h
  have hd : deriv (fun z : ℂ ↦ Q.eval z) 0 = Q.derivative.eval 0 :=
    (hasDerivAt_poly_eval Q (0 : ℂ)).deriv
  rw [hd] at h
  simpa using h

private lemma poly_deriv2_eval_zero_eq_coeff (Q : ℂ[X]) :
    Q.derivative.derivative.eval 0 = 2 * Q.coeff 2 := by
  have h := iteratedDeriv_poly_eval_zero Q 2
  have hd : iteratedDeriv 2 (fun z : ℂ ↦ Q.eval z) 0 = Q.derivative.derivative.eval 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    have h1 : deriv (fun z : ℂ ↦ Q.eval z) = fun z : ℂ ↦ Q.derivative.eval z := by
      funext z; exact (hasDerivAt_poly_eval Q z).deriv
    rw [h1]
    exact (hasDerivAt_poly_eval Q.derivative (0 : ℂ)).deriv
  rw [hd] at h
  simpa [Nat.factorial_two] using h

private lemma poly_deriv3_eval_zero_eq_coeff (Q : ℂ[X]) :
    Q.derivative.derivative.derivative.eval 0 = 6 * Q.coeff 3 := by
  have h := iteratedDeriv_poly_eval_zero Q 3
  have hd : iteratedDeriv 3 (fun z : ℂ ↦ Q.eval z) 0 =
      Q.derivative.derivative.derivative.eval 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]
    have h1 : deriv (fun z : ℂ ↦ Q.eval z) = fun z : ℂ ↦ Q.derivative.eval z := by
      funext z; exact (hasDerivAt_poly_eval Q z).deriv
    have h2 : deriv (fun z : ℂ ↦ Q.derivative.eval z) =
        fun z : ℂ ↦ Q.derivative.derivative.eval z := by
      funext z; exact (hasDerivAt_poly_eval Q.derivative z).deriv
    rw [h1, h2]
    exact (hasDerivAt_poly_eval Q.derivative.derivative (0 : ℂ)).deriv
  rw [hd] at h
  have hf : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num
  rw [hf] at h
  exact h

private lemma poly_eval_comp_derivatives {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0)
    (hγ0 : γ 0 = 0) (Q : ℂ[X]) :
    HasDerivAt (fun t : ℝ ↦ Q.eval (γ t)) (Q.coeff 1 * deriv γ 0) 0 ∧
      HasDerivAt (deriv (fun t : ℝ ↦ Q.eval (γ t)))
        (2 * Q.coeff 2 * (deriv γ 0) ^ 2 + Q.coeff 1 * iteratedDeriv 2 γ 0) 0 ∧
      HasDerivAt (deriv (deriv (fun t : ℝ ↦ Q.eval (γ t))))
        (6 * Q.coeff 3 * (deriv γ 0) ^ 3 +
          6 * Q.coeff 2 * deriv γ 0 * iteratedDeriv 2 γ 0 +
          Q.coeff 1 * iteratedDeriv 3 γ 0) 0 := by
  have hγ_diff0 : DifferentiableAt ℝ γ 0 := hγ.differentiableAt (by norm_num)
  have hγ1_cd : ContDiffAt ℝ 2 (deriv γ) 0 :=
    (hγ.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hγ1_diff0 : DifferentiableAt ℝ (deriv γ) 0 := hγ1_cd.differentiableAt (by norm_num)
  have hγ2_cd : ContDiffAt ℝ 1 (iteratedDeriv 2 γ) 0 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact (hγ1_cd.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hγ2_diff0 : DifferentiableAt ℝ (iteratedDeriv 2 γ) 0 :=
    hγ2_cd.differentiableAt (by norm_num)
  have hγ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ t :=
    eventually_differentiableAt_of_contDiffAt (m := 2) hγ
  have hγ1_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv γ) t :=
    eventually_differentiableAt_of_contDiffAt (m := 1) hγ1_cd
  have hd1_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s : ℝ ↦ Q.eval (γ s)) t = Q.derivative.eval (γ t) * deriv γ t := by
    filter_upwards [hγ_ev] with t ht
    exact (hasDerivAt_poly_eval_comp ht.hasDerivAt Q).deriv
  have hd1_0 : HasDerivAt (fun t : ℝ ↦ Q.eval (γ t)) (Q.coeff 1 * deriv γ 0) 0 := by
    have h0 := hasDerivAt_poly_eval_comp hγ_diff0.hasDerivAt Q
    rwa [hγ0, poly_deriv_eval_zero_eq_coeff] at h0
  have hd2_fun : HasDerivAt (fun t : ℝ ↦ Q.derivative.eval (γ t) * deriv γ t)
      ((Q.derivative.derivative.eval (γ 0) * deriv γ 0) * deriv γ 0 +
        Q.derivative.eval (γ 0) * iteratedDeriv 2 γ 0) 0 := by
    have ha := hasDerivAt_poly_eval_comp hγ_diff0.hasDerivAt Q.derivative
    have hb : HasDerivAt (deriv γ) (iteratedDeriv 2 γ 0) 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_one]
      exact hγ1_diff0.hasDerivAt
    have hab : HasDerivAt (fun t : ℝ ↦ Q.derivative.eval (γ t) * deriv γ t)
        ((Q.derivative.derivative.eval (γ 0) * deriv γ 0) * deriv γ 0 +
          Q.derivative.eval (γ 0) * iteratedDeriv 2 γ 0) 0 := ha.mul hb
    simpa [smul_eq_mul] using hab
  have hd2_0 : HasDerivAt (deriv (fun t : ℝ ↦ Q.eval (γ t)))
      (2 * Q.coeff 2 * (deriv γ 0) ^ 2 + Q.coeff 1 * iteratedDeriv 2 γ 0) 0 := by
    have h0 := hd2_fun.congr_of_eventuallyEq hd1_ev
    rw [hγ0, poly_deriv2_eval_zero_eq_coeff, poly_deriv_eval_zero_eq_coeff] at h0
    convert h0 using 1
    ring
  have hd2_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (deriv (fun s : ℝ ↦ Q.eval (γ s))) t =
        Q.derivative.derivative.eval (γ t) * (deriv γ t) ^ 2 +
          Q.derivative.eval (γ t) * iteratedDeriv 2 γ t := by
    filter_upwards [hd1_ev.eventually_nhds, hγ_ev, hγ1_ev] with t h1 ht1 ht2
    have hcongr : deriv (deriv (fun s : ℝ ↦ Q.eval (γ s))) t =
        deriv (fun s : ℝ ↦ Q.derivative.eval (γ s) * deriv γ s) t :=
      Filter.EventuallyEq.deriv_eq h1
    have hprod : HasDerivAt (fun s : ℝ ↦ Q.derivative.eval (γ s) * deriv γ s)
        ((Q.derivative.derivative.eval (γ t) * deriv γ t) * deriv γ t +
          Q.derivative.eval (γ t) * iteratedDeriv 2 γ t) t := by
      have ha := hasDerivAt_poly_eval_comp ht1.hasDerivAt Q.derivative
      have hb : HasDerivAt (deriv γ) (iteratedDeriv 2 γ t) t := by
        rw [iteratedDeriv_succ', iteratedDeriv_one]
        exact ht2.hasDerivAt
      have hab : HasDerivAt (fun s : ℝ ↦ Q.derivative.eval (γ s) * deriv γ s)
          ((Q.derivative.derivative.eval (γ t) * deriv γ t) * deriv γ t +
            Q.derivative.eval (γ t) * iteratedDeriv 2 γ t) t := ha.mul hb
      simpa [smul_eq_mul] using hab
    rw [hcongr, hprod.deriv]
    ring
  have hd3_fun : HasDerivAt
      (fun t : ℝ ↦ Q.derivative.derivative.eval (γ t) * (deriv γ t) ^ 2 +
        Q.derivative.eval (γ t) * iteratedDeriv 2 γ t)
      (((Q.derivative.derivative.derivative.eval (γ 0) * deriv γ 0) * (deriv γ 0) ^ 2 +
          Q.derivative.derivative.eval (γ 0) * (2 * deriv γ 0 * iteratedDeriv 2 γ 0)) +
        ((Q.derivative.derivative.eval (γ 0) * deriv γ 0) * iteratedDeriv 2 γ 0 +
          Q.derivative.eval (γ 0) * iteratedDeriv 3 γ 0)) 0 := by
    have ha1 := hasDerivAt_poly_eval_comp hγ_diff0.hasDerivAt Q.derivative.derivative
    have ha2 : HasDerivAt (fun t : ℝ ↦ (deriv γ t) ^ 2)
        (2 * deriv γ 0 * iteratedDeriv 2 γ 0) 0 := by
      have hb : HasDerivAt (deriv γ) (iteratedDeriv 2 γ 0) 0 := by
        rw [iteratedDeriv_succ', iteratedDeriv_one]
        exact hγ1_diff0.hasDerivAt
      have hb2 : HasDerivAt (fun t : ℝ ↦ (deriv γ t) ^ 2)
          (2 * (deriv γ 0) ^ 1 * iteratedDeriv 2 γ 0) 0 := hb.pow 2
      simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using hb2
    have hb1 := hasDerivAt_poly_eval_comp hγ_diff0.hasDerivAt Q.derivative
    have hb2 : HasDerivAt (iteratedDeriv 2 γ) (iteratedDeriv 3 γ 0) 0 := by
      have h : HasDerivAt (iteratedDeriv 2 γ) (deriv (iteratedDeriv 2 γ) 0) 0 :=
        hγ2_diff0.hasDerivAt
      have heq : deriv (iteratedDeriv 2 γ) 0 = iteratedDeriv 3 γ 0 :=
        congrFun (iteratedDeriv_succ (f := γ) (n := 2)).symm 0
      rwa [heq] at h
    have hab : HasDerivAt
        (fun t : ℝ ↦ Q.derivative.derivative.eval (γ t) * (deriv γ t) ^ 2 +
          Q.derivative.eval (γ t) * iteratedDeriv 2 γ t)
        (((Q.derivative.derivative.derivative.eval (γ 0) * deriv γ 0) * (deriv γ 0) ^ 2 +
            Q.derivative.derivative.eval (γ 0) * (2 * deriv γ 0 * iteratedDeriv 2 γ 0)) +
          ((Q.derivative.derivative.eval (γ 0) * deriv γ 0) * iteratedDeriv 2 γ 0 +
            Q.derivative.eval (γ 0) * iteratedDeriv 3 γ 0)) 0 :=
      (ha1.mul ha2).add (hb1.mul hb2)
    simpa [smul_eq_mul] using hab
  have hd3_0 : HasDerivAt (deriv (deriv (fun t : ℝ ↦ Q.eval (γ t))))
      (6 * Q.coeff 3 * (deriv γ 0) ^ 3 +
        6 * Q.coeff 2 * deriv γ 0 * iteratedDeriv 2 γ 0 +
        Q.coeff 1 * iteratedDeriv 3 γ 0) 0 := by
    have h0 := hd3_fun.congr_of_eventuallyEq hd2_ev
    rw [hγ0, poly_deriv3_eval_zero_eq_coeff, poly_deriv2_eval_zero_eq_coeff,
      poly_deriv_eval_zero_eq_coeff] at h0
    convert h0 using 1
    ring
  exact ⟨hd1_0, hd2_0, hd3_0⟩

private lemma one_sub_cexp_mul_poly_derivatives {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0)
    (hγ0 : γ 0 = 0) (c : ℂ) (Q : ℂ[X]) :
    HasDerivAt (fun t : ℝ ↦ (1 - Complex.exp (c * t)) * Q.eval (γ t))
      (-c * Q.coeff 0) 0 ∧
      HasDerivAt (deriv (fun t : ℝ ↦ (1 - Complex.exp (c * t)) * Q.eval (γ t)))
        (-c ^ 2 * Q.coeff 0 - 2 * c * Q.coeff 1 * deriv γ 0) 0 ∧
      HasDerivAt (deriv (deriv (fun t : ℝ ↦ (1 - Complex.exp (c * t)) * Q.eval (γ t))))
        (-c ^ 3 * Q.coeff 0 - 3 * c ^ 2 * Q.coeff 1 * deriv γ 0 -
          3 * c * (2 * Q.coeff 2 * (deriv γ 0) ^ 2 + Q.coeff 1 * iteratedDeriv 2 γ 0)) 0 := by
  obtain ⟨hd1_Q, hd2_Q, hd3_Q⟩ := poly_eval_comp_derivatives hγ hγ0 Q
  have hQ0 : Q.eval (γ 0) = Q.coeff 0 := by rw [hγ0, poly_eval_zero_eq_coeff]
  have hQ1 : deriv (fun t : ℝ ↦ Q.eval (γ t)) 0 = Q.coeff 1 * deriv γ 0 := hd1_Q.deriv
  have hQ2 : deriv (deriv (fun t : ℝ ↦ Q.eval (γ t))) 0 =
      2 * Q.coeff 2 * (deriv γ 0) ^ 2 + Q.coeff 1 * iteratedDeriv 2 γ 0 := hd2_Q.deriv
  let u : ℝ → ℂ := fun t ↦ 1 - Complex.exp (c * t)
  let v : ℝ → ℂ := fun t ↦ Q.eval (γ t)
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : ∀ t : ℝ, HasDerivAt u (-(c * Complex.exp (c * t))) t := fun t ↦ by
    convert (hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_cexp_const_mul_ofReal c t) using 1
    ring
  have hu2 : ∀ t : ℝ, HasDerivAt (deriv u) (-(c ^ 2 * Complex.exp (c * t))) t := fun t ↦ by
    have hev : deriv u = fun s : ℝ ↦ -(c * Complex.exp (c * s)) := funext fun s ↦ (hu1 s).deriv
    rw [hev]
    have h := (hasDerivAt_cexp_const_mul_ofReal c t).const_mul c |>.neg
    convert h using 1
    ring
  have hu3 : HasDerivAt (deriv (deriv u)) (-(c ^ 3 * Complex.exp (c * (0 : ℝ)))) 0 := by
    have hev : deriv (deriv u) = fun s : ℝ ↦ -(c ^ 2 * Complex.exp (c * s)) :=
      funext fun s ↦ (hu2 s).deriv
    rw [hev]
    have h := (hasDerivAt_cexp_const_mul_ofReal c 0).const_mul (c ^ 2) |>.neg
    convert h using 1
    ring
  obtain ⟨V, hV_sub, hV_open, h0V⟩ := mem_nhds_iff.mp (hγ.eventually (by norm_num))
  have hγ1_cd : ContDiffAt ℝ 2 (deriv γ) 0 :=
    (hγ.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hv1_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ v t := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt (m := 2) hγ] with t ht
    exact (hasDerivAt_poly_eval_comp ht.hasDerivAt Q).differentiableAt
  have hv2_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv v) t := by
    filter_upwards [hV_open.mem_nhds h0V, eventually_differentiableAt_of_contDiffAt (m := 2) hγ,
      eventually_differentiableAt_of_contDiffAt (m := 1) hγ1_cd] with t htV ht1 ht2
    have hcomp : HasDerivAt (fun s : ℝ ↦ Q.derivative.eval (γ s) * deriv γ s)
        ((Q.derivative.derivative.eval (γ t) * deriv γ t) * deriv γ t +
          Q.derivative.eval (γ t) * iteratedDeriv 2 γ t) t := by
      have ha := hasDerivAt_poly_eval_comp ht1.hasDerivAt Q.derivative
      have hb : HasDerivAt (deriv γ) (iteratedDeriv 2 γ t) t := by
        rw [iteratedDeriv_succ', iteratedDeriv_one]
        exact ht2.hasDerivAt
      have hab : HasDerivAt (fun s : ℝ ↦ Q.derivative.eval (γ s) * deriv γ s)
          ((Q.derivative.derivative.eval (γ t) * deriv γ t) * deriv γ t +
            Q.derivative.eval (γ t) * iteratedDeriv 2 γ t) t := ha.mul hb
      simpa [smul_eq_mul] using hab
    have hev1 : ∀ᶠ s in 𝓝 t, deriv v s = Q.derivative.eval (γ s) * deriv γ s := by
      filter_upwards [hV_open.mem_nhds htV] with s hs
      have hγs : ContDiffAt ℝ 3 γ s := hV_sub hs
      exact (hasDerivAt_poly_eval_comp (hγs.differentiableAt (by norm_num)).hasDerivAt Q).deriv
    exact hcomp.differentiableAt.congr_of_eventuallyEq hev1
  have hd1 : HasDerivAt (fun t ↦ u t * v t) (-c * Q.coeff 0) 0 := by
    have h : HasDerivAt (fun t ↦ u t * v t)
        (-(c * Complex.exp (c * (0 : ℝ))) * v 0 + u 0 * (Q.coeff 1 * deriv γ 0)) 0 :=
      (hu1 0).mul hd1_Q
    dsimp only [v] at h
    rw [hu0, hQ0] at h
    convert h using 1
    simp
  have hd1_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s ↦ u s * v s) t = deriv u t * v t + u t * deriv v t := by
    filter_upwards [hv1_ev] with t ht
    have h : HasDerivAt (fun s ↦ u s * v s)
        (-(c * Complex.exp (c * t)) * v t + u t * deriv v t) t := (hu1 t).mul ht.hasDerivAt
    rw [h.deriv, (hu1 t).deriv]
  have hd2_fun : HasDerivAt (fun t ↦ deriv u t * v t + u t * deriv v t)
      (-c ^ 2 * Q.coeff 0 - 2 * c * Q.coeff 1 * deriv γ 0) 0 := by
    have ha : HasDerivAt (fun t ↦ deriv u t * v t)
        (-(c ^ 2 * Complex.exp (c * (0 : ℝ))) * v 0 + deriv u 0 * (Q.coeff 1 * deriv γ 0)) 0 :=
      (hu2 0).mul hd1_Q
    have hb : HasDerivAt (fun t ↦ u t * deriv v t)
        (-(c * Complex.exp (c * (0 : ℝ))) * deriv v 0 +
          u 0 * (2 * Q.coeff 2 * (deriv γ 0) ^ 2 + Q.coeff 1 * iteratedDeriv 2 γ 0)) 0 :=
      (hu1 0).mul hd2_Q
    have h := ha.add hb
    dsimp only [v] at h
    rw [hu0, hQ0, hQ1, (hu1 0).deriv] at h
    convert h using 1
    simp
    ring
  have hd2 : HasDerivAt (deriv (fun t ↦ u t * v t))
      (-c ^ 2 * Q.coeff 0 - 2 * c * Q.coeff 1 * deriv γ 0) 0 :=
    hd2_fun.congr_of_eventuallyEq hd1_ev
  have hd2_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (deriv (fun s ↦ u s * v s)) t =
        deriv (deriv u) t * v t + 2 * deriv u t * deriv v t + u t * deriv (deriv v) t := by
    filter_upwards [hd1_ev.eventually_nhds, hv1_ev, hv2_ev] with t h1 ht1 ht2
    have hcongr : deriv (deriv (fun s ↦ u s * v s)) t =
        deriv (fun s ↦ deriv u s * v s + u s * deriv v s) t :=
      Filter.EventuallyEq.deriv_eq h1
    have ha : HasDerivAt (fun s ↦ deriv u s * v s)
        (-(c ^ 2 * Complex.exp (c * t)) * v t + deriv u t * deriv v t) t :=
      (hu2 t).mul ht1.hasDerivAt
    have hb : HasDerivAt (fun s ↦ u s * deriv v s)
        (-(c * Complex.exp (c * t)) * deriv v t + u t * deriv (deriv v) t) t :=
      (hu1 t).mul ht2.hasDerivAt
    have hab : HasDerivAt (fun s ↦ deriv u s * v s + u s * deriv v s)
        ((-(c ^ 2 * Complex.exp (c * t)) * v t + deriv u t * deriv v t) +
          (-(c * Complex.exp (c * t)) * deriv v t + u t * deriv (deriv v) t)) t := ha.add hb
    rw [hcongr, hab.deriv, (hu2 t).deriv, (hu1 t).deriv]
    simp
    ring
  have hd3_fun : HasDerivAt
      (fun t ↦ deriv (deriv u) t * v t + 2 * deriv u t * deriv v t + u t * deriv (deriv v) t)
      (-c ^ 3 * Q.coeff 0 - 3 * c ^ 2 * Q.coeff 1 * deriv γ 0 -
        3 * c * (2 * Q.coeff 2 * (deriv γ 0) ^ 2 + Q.coeff 1 * iteratedDeriv 2 γ 0)) 0 := by
    have ha : HasDerivAt (fun t ↦ deriv (deriv u) t * v t)
        (-(c ^ 3 * Complex.exp (c * (0 : ℝ))) * v 0 +
          deriv (deriv u) 0 * (Q.coeff 1 * deriv γ 0)) 0 := hu3.mul hd1_Q
    have hb : HasDerivAt (fun t ↦ 2 * deriv u t * deriv v t)
        (2 * -(c ^ 2 * Complex.exp (c * (0 : ℝ))) * deriv v 0 +
          2 * deriv u 0 * (2 * Q.coeff 2 * (deriv γ 0) ^ 2 + Q.coeff 1 * iteratedDeriv 2 γ 0)) 0 :=
      ((hu2 0).const_mul 2).mul hd2_Q
    have hc : HasDerivAt (fun t ↦ u t * deriv (deriv v) t)
        (-(c * Complex.exp (c * (0 : ℝ))) * deriv (deriv v) 0 +
          u 0 * (6 * Q.coeff 3 * (deriv γ 0) ^ 3 +
            6 * Q.coeff 2 * deriv γ 0 * iteratedDeriv 2 γ 0 +
            Q.coeff 1 * iteratedDeriv 3 γ 0)) 0 := (hu1 0).mul hd3_Q
    have h := (ha.add hb).add hc
    dsimp only [v] at h
    rw [hu0, hQ0, hQ1, hQ2, (hu1 0).deriv, (hu2 0).deriv] at h
    convert h using 1
    simp
    ring
  have hd3 : HasDerivAt (deriv (deriv (fun t ↦ u t * v t)))
      (-c ^ 3 * Q.coeff 0 - 3 * c ^ 2 * Q.coeff 1 * deriv γ 0 -
        3 * c * (2 * Q.coeff 2 * (deriv γ 0) ^ 2 + Q.coeff 1 * iteratedDeriv 2 γ 0)) 0 :=
    hd3_fun.congr_of_eventuallyEq hd2_ev
  exact ⟨hd1, hd2, hd3⟩

/-- Second-order implicit differentiation relation at `φ = 0`:
for any `C^3` zero-locus curve `γ : ℝ → ℂ` with `γ 0 = 0` and `(charPolyPhi ... φ).eval (γ φ) = 0`
near `φ = 0`, under row-sum zero couplings and vanishing first-order `φ`-coefficients `a_{11} = 0`,
`a_{20} (γ'(0))^2 + a_{02} = 0`. -/
theorem charPolyPhi_zeroLocus_second_order_eq {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0)
    {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ), (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval (γ φ) = 0)
    (ha11 : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 1 1 = 0) :
    charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 2 0 * (deriv γ 0) ^ 2 +
      charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 0 2 = 0 := by
  let P₀ := charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0
  let A := ∏ α : Fin p, psiPos gx gv ρxPos ρvPos α
  let B := ∏ α : Fin p, psiNeg gx gv ρxNeg ρvNeg α
  let F : ℝ → ℂ := fun φ ↦ P₀.eval (γ φ) + (-1 : ℂ) ^ p *
    ((1 - Complex.exp (Complex.I * φ)) * A.eval (γ φ) +
      (1 - Complex.exp (-Complex.I * φ)) * B.eval (γ φ))
  have hF_ev : ∀ᶠ φ in 𝓝 (0 : ℝ), F φ = 0 := by
    filter_upwards [hzero] with φ hφ
    simpa [F, P₀, A, B, eval_charPolyDependence, Polynomial.eval_prod, eval_psiPos,
      eval_psiNeg] using
      (eval_charPolyPhi_eq_zero_add gx gv ρxPos ρxNeg ρvPos ρvNeg φ (γ φ)).symm.trans hφ
  obtain ⟨hP1, hP2, _⟩ := poly_eval_comp_derivatives hγ hγ0 P₀
  obtain ⟨hA1, hA2, _⟩ := one_sub_cexp_mul_poly_derivatives hγ hγ0 Complex.I A
  obtain ⟨hB1, hB2, _⟩ := one_sub_cexp_mul_poly_derivatives hγ hγ0 (-Complex.I) B
  have hγ_ev : ∀ᶠ φ in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ φ :=
    eventually_differentiableAt_of_contDiffAt (m := 2) hγ
  have hF1_ev : ∀ᶠ φ in 𝓝 (0 : ℝ),
      deriv F φ = deriv (fun t : ℝ ↦ P₀.eval (γ t)) φ +
        (-1 : ℂ) ^ p *
          (deriv (fun t : ℝ ↦ (1 - Complex.exp (Complex.I * (t : ℂ))) * A.eval (γ t)) φ +
            deriv (fun t : ℝ ↦ (1 - Complex.exp (-Complex.I * (t : ℂ))) * B.eval (γ t)) φ) := by
    filter_upwards [hγ_ev] with φ hφ
    have hp := hasDerivAt_poly_eval_comp hφ.hasDerivAt P₀
    have ha := hasDerivAt_one_sub_cexp_mul_poly hφ.hasDerivAt Complex.I A
    have hb := hasDerivAt_one_sub_cexp_mul_poly hφ.hasDerivAt (-Complex.I) B
    have hFφ : HasDerivAt F
        (P₀.derivative.eval (γ φ) * deriv γ φ +
          (-1 : ℂ) ^ p *
            ((-(Complex.I * Complex.exp (Complex.I * φ)) * A.eval (γ φ) +
                (1 - Complex.exp (Complex.I * φ)) * (A.derivative.eval (γ φ) * deriv γ φ)) +
              (-(-Complex.I * Complex.exp (-Complex.I * φ)) * B.eval (γ φ) +
                (1 - Complex.exp (-Complex.I * φ)) * (B.derivative.eval (γ φ) * deriv γ φ))))
        φ := hp.add ((ha.add hb).const_mul ((-1 : ℂ) ^ p))
    rw [hFφ.deriv, hp.deriv, ha.deriv, hb.deriv]
  have hF2 : HasDerivAt (deriv F)
      ((2 * P₀.coeff 2 * (deriv γ 0) ^ 2 + P₀.coeff 1 * iteratedDeriv 2 γ 0) +
        (-1 : ℂ) ^ p *
          ((-Complex.I ^ 2 * A.coeff 0 - 2 * Complex.I * A.coeff 1 * deriv γ 0) +
            (-(-Complex.I) ^ 2 * B.coeff 0 - 2 * (-Complex.I) * B.coeff 1 * deriv γ 0))) 0 :=
    (hP2.add ((hA2.add hB2).const_mul ((-1 : ℂ) ^ p))).congr_of_eventuallyEq hF1_ev
  have hd2_zero : deriv (deriv F) 0 = 0 := by
    have h1 : deriv F =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [hF_ev.eventually_nhds] with φ hφ
      rw [Filter.EventuallyEq.deriv_eq hφ]; simp
    rw [Filter.EventuallyEq.deriv_eq h1]; simp
  rw [hF2.deriv] at hd2_zero
  have hP0_1 : P₀.coeff 1 = 0 := coeff_one_charPolyPhi_zero gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv
  have ha20 : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 2 0 = P₀.coeff 2 := by
    rw [charPolyCoeffTaylor_def]; simp [P₀]
  have ha02 : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 0 2 =
      ((Nat.factorial 2 : ℂ)⁻¹) *
        ((-1 : ℂ) ^ (p + 1) * Complex.I ^ 2 * A.coeff 0 +
          (-1 : ℂ) ^ (p + 1) * (-Complex.I) ^ 2 * B.coeff 0) :=
    charPolyCoeffTaylor_eq gx gv ρxPos ρxNeg ρvPos ρvNeg 0 (by decide : 1 ≤ 2)
  have ha11_eq : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 1 1 =
      (-1 : ℂ) ^ (p + 1) * Complex.I * A.coeff 1 +
        (-1 : ℂ) ^ (p + 1) * (-Complex.I) * B.coeff 1 := by
    rw [charPolyCoeffTaylor_eq gx gv ρxPos ρxNeg ρvPos ρvNeg 1 le_rfl]; simp [A, B]
  rw [ha20, ha02]
  rw [hP0_1] at hd2_zero
  rw [ha11_eq, pow_succ] at ha11
  have h2fac : ((Nat.factorial 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by norm_num
  rw [h2fac]
  linear_combination (2⁻¹ : ℂ) * hd2_zero - (deriv γ 0) * ha11

/-- First-derivative square formula `(γ'(0))^2 = -a_{02} / a_{20}` whenever `a_{20} ≠ 0`. -/
theorem charPolyPhi_zeroLocus_deriv_sq {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0)
    {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ), (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval (γ φ) = 0)
    (ha11 : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 1 1 = 0)
    (ha20_ne : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 2 0 ≠ 0) :
    (deriv γ 0) ^ 2 =
      -charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 0 2 /
        charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 2 0 := by
  have heq := charPolyPhi_zeroLocus_second_order_eq gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv hγ hγ0
    hzero ha11
  rw [eq_div_iff ha20_ne]
  linear_combination heq

/-- Third-order implicit differentiation relation at `φ = 0`:
under row-sum zero couplings and `a_{11} = 0`,
`a_{30} (γ'(0))^3 + a_{20} γ'(0) γ''(0) + a_{21} (γ'(0))^2 + a_{12} γ'(0) + a_{03} = 0`. -/
theorem charPolyPhi_zeroLocus_third_order_eq {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0)
    {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ), (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval (γ φ) = 0)
    (ha11 : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 1 1 = 0) :
    charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 3 0 * (deriv γ 0) ^ 3 +
      charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 2 0 * deriv γ 0 * iteratedDeriv 2 γ 0 +
      charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 2 1 * (deriv γ 0) ^ 2 +
      charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 1 2 * deriv γ 0 +
      charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 0 3 = 0 := by
  let P₀ := charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg 0
  let A := ∏ α : Fin p, psiPos gx gv ρxPos ρvPos α
  let B := ∏ α : Fin p, psiNeg gx gv ρxNeg ρvNeg α
  let F : ℝ → ℂ := fun φ ↦ P₀.eval (γ φ) + (-1 : ℂ) ^ p *
    ((1 - Complex.exp (Complex.I * φ)) * A.eval (γ φ) +
      (1 - Complex.exp (-Complex.I * φ)) * B.eval (γ φ))
  have hF_ev : ∀ᶠ φ in 𝓝 (0 : ℝ), F φ = 0 := by
    filter_upwards [hzero] with φ hφ
    simpa [F, P₀, A, B, eval_charPolyDependence, Polynomial.eval_prod, eval_psiPos,
      eval_psiNeg] using
      (eval_charPolyPhi_eq_zero_add gx gv ρxPos ρxNeg ρvPos ρvNeg φ (γ φ)).symm.trans hφ
  obtain ⟨_, _, hP3⟩ := poly_eval_comp_derivatives hγ hγ0 P₀
  obtain ⟨_, _, hA3⟩ := one_sub_cexp_mul_poly_derivatives hγ hγ0 Complex.I A
  obtain ⟨_, _, hB3⟩ := one_sub_cexp_mul_poly_derivatives hγ hγ0 (-Complex.I) B
  have hγ_ev : ∀ᶠ φ in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ φ :=
    eventually_differentiableAt_of_contDiffAt (m := 2) hγ
  have hF1_ev : ∀ᶠ φ in 𝓝 (0 : ℝ),
      deriv F φ = deriv (fun t : ℝ ↦ P₀.eval (γ t)) φ +
        (-1 : ℂ) ^ p *
          (deriv (fun t : ℝ ↦ (1 - Complex.exp (Complex.I * (t : ℂ))) * A.eval (γ t)) φ +
            deriv (fun t : ℝ ↦ (1 - Complex.exp (-Complex.I * (t : ℂ))) * B.eval (γ t)) φ) := by
    filter_upwards [hγ_ev] with φ hφ
    have hp := hasDerivAt_poly_eval_comp hφ.hasDerivAt P₀
    have ha := hasDerivAt_one_sub_cexp_mul_poly hφ.hasDerivAt Complex.I A
    have hb := hasDerivAt_one_sub_cexp_mul_poly hφ.hasDerivAt (-Complex.I) B
    have hFφ : HasDerivAt F
        (P₀.derivative.eval (γ φ) * deriv γ φ +
          (-1 : ℂ) ^ p *
            ((-(Complex.I * Complex.exp (Complex.I * φ)) * A.eval (γ φ) +
                (1 - Complex.exp (Complex.I * φ)) * (A.derivative.eval (γ φ) * deriv γ φ)) +
              (-(-Complex.I * Complex.exp (-Complex.I * φ)) * B.eval (γ φ) +
                (1 - Complex.exp (-Complex.I * φ)) * (B.derivative.eval (γ φ) * deriv γ φ))))
        φ := hp.add ((ha.add hb).const_mul ((-1 : ℂ) ^ p))
    rw [hFφ.deriv, hp.deriv, ha.deriv, hb.deriv]
  have hγ1_cd : ContDiffAt ℝ 2 (deriv γ) 0 :=
    (hγ.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hγ1_ev : ∀ᶠ φ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (deriv γ) φ :=
    eventually_differentiableAt_of_contDiffAt (m := 1) hγ1_cd
  have hdiff_d1_poly : ∀ (Q : ℂ[X]), ∀ᶠ φ in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (deriv (fun t : ℝ ↦ Q.eval (γ t))) φ := by
    intro Q
    have hev : ∀ᶠ φ in 𝓝 (0 : ℝ),
        deriv (fun t : ℝ ↦ Q.eval (γ t)) φ = Q.derivative.eval (γ φ) * deriv γ φ := by
      filter_upwards [hγ_ev] with φ hφ
      exact (hasDerivAt_poly_eval_comp hφ.hasDerivAt Q).deriv
    filter_upwards [hev.eventually_nhds, hγ_ev, hγ1_ev] with φ h1 hφ hφ1
    have hcomp : HasDerivAt (fun t : ℝ ↦ Q.derivative.eval (γ t) * deriv γ t)
        ((Q.derivative.derivative.eval (γ φ) * deriv γ φ) * deriv γ φ +
          Q.derivative.eval (γ φ) * iteratedDeriv 2 γ φ) φ := by
      have ha := hasDerivAt_poly_eval_comp hφ.hasDerivAt Q.derivative
      have hb : HasDerivAt (deriv γ) (iteratedDeriv 2 γ φ) φ := by
        rw [iteratedDeriv_succ', iteratedDeriv_one]; exact hφ1.hasDerivAt
      have hab : HasDerivAt (fun t : ℝ ↦ Q.derivative.eval (γ t) * deriv γ t)
          ((Q.derivative.derivative.eval (γ φ) * deriv γ φ) * deriv γ φ +
            Q.derivative.eval (γ φ) * iteratedDeriv 2 γ φ) φ := ha.mul hb
      simpa [smul_eq_mul] using hab
    exact hcomp.differentiableAt.congr_of_eventuallyEq h1
  have hdiff_d1_exp : ∀ (c : ℂ) (Q : ℂ[X]), ∀ᶠ φ in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (deriv (fun t : ℝ ↦ (1 - Complex.exp (c * t)) * Q.eval (γ t))) φ := by
    intro c Q
    have hev : ∀ᶠ φ in 𝓝 (0 : ℝ),
        deriv (fun t : ℝ ↦ (1 - Complex.exp (c * t)) * Q.eval (γ t)) φ =
          -(c * Complex.exp (c * φ)) * Q.eval (γ φ) +
            (1 - Complex.exp (c * φ)) * (Q.derivative.eval (γ φ) * deriv γ φ) := by
      filter_upwards [hγ_ev] with φ hφ
      exact (hasDerivAt_one_sub_cexp_mul_poly hφ.hasDerivAt c Q).deriv
    filter_upwards [hev.eventually_nhds, hγ_ev, hγ1_ev] with φ h1 hφ hφ1
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦
        -(c * Complex.exp (c * t)) * Q.eval (γ t) +
          (1 - Complex.exp (c * t)) * (Q.derivative.eval (γ t) * deriv γ t)) φ := by
      have he1 : DifferentiableAt ℝ (fun t : ℝ ↦ Complex.exp (c * t)) φ :=
        (hasDerivAt_cexp_const_mul_ofReal c φ).differentiableAt
      have hq0 : DifferentiableAt ℝ (fun t : ℝ ↦ Q.eval (γ t)) φ :=
        (hasDerivAt_poly_eval_comp hφ.hasDerivAt Q).differentiableAt
      have hq1 : DifferentiableAt ℝ (fun t : ℝ ↦ Q.derivative.eval (γ t)) φ :=
        (hasDerivAt_poly_eval_comp hφ.hasDerivAt Q.derivative).differentiableAt
      exact ((he1.const_mul c).neg.mul hq0).add
        ((differentiableAt_const (1 : ℂ) |>.sub he1).mul (hq1.mul hφ1))
    exact hcomp.congr_of_eventuallyEq h1
  have hF2_ev : ∀ᶠ φ in 𝓝 (0 : ℝ),
      deriv (deriv F) φ = deriv (deriv (fun t : ℝ ↦ P₀.eval (γ t))) φ +
        (-1 : ℂ) ^ p *
          (deriv (deriv (fun t : ℝ ↦ (1 - Complex.exp (Complex.I * (t : ℂ))) * A.eval (γ t))) φ +
            deriv (deriv (fun t : ℝ ↦ (1 - Complex.exp (-Complex.I * (t : ℂ))) * B.eval (γ t)))
              φ) := by
    filter_upwards [hF1_ev.eventually_nhds,
      hdiff_d1_poly P₀, hdiff_d1_exp Complex.I A, hdiff_d1_exp (-Complex.I) B] with φ h1 hp ha hb
    rw [Filter.EventuallyEq.deriv_eq h1]
    exact ((hp.hasDerivAt.add ((ha.hasDerivAt.add hb.hasDerivAt).const_mul ((-1 : ℂ) ^ p)))).deriv
  have hF3 : HasDerivAt (deriv (deriv F))
      ((6 * P₀.coeff 3 * (deriv γ 0) ^ 3 +
          6 * P₀.coeff 2 * deriv γ 0 * iteratedDeriv 2 γ 0 +
          P₀.coeff 1 * iteratedDeriv 3 γ 0) +
        (-1 : ℂ) ^ p *
          ((-Complex.I ^ 3 * A.coeff 0 - 3 * Complex.I ^ 2 * A.coeff 1 * deriv γ 0 -
              3 * Complex.I * (2 * A.coeff 2 * (deriv γ 0) ^ 2 + A.coeff 1 * iteratedDeriv 2 γ 0)) +
            (-(-Complex.I) ^ 3 * B.coeff 0 - 3 * (-Complex.I) ^ 2 * B.coeff 1 * deriv γ 0 -
              3 * (-Complex.I) *
                (2 * B.coeff 2 * (deriv γ 0) ^ 2 + B.coeff 1 * iteratedDeriv 2 γ 0)))) 0 :=
    (hP3.add ((hA3.add hB3).const_mul ((-1 : ℂ) ^ p))).congr_of_eventuallyEq hF2_ev
  have hd3_zero : deriv (deriv (deriv F)) 0 = 0 := by
    have h1 : deriv F =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [hF_ev.eventually_nhds] with φ hφ
      rw [Filter.EventuallyEq.deriv_eq hφ]; simp
    have h2 : deriv (deriv F) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [h1.eventually_nhds] with φ hφ
      rw [Filter.EventuallyEq.deriv_eq hφ]; simp
    rw [Filter.EventuallyEq.deriv_eq h2]; simp
  rw [hF3.deriv] at hd3_zero
  have hP0_1 : P₀.coeff 1 = 0 := coeff_one_charPolyPhi_zero gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv
  have ha30 : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 3 0 = P₀.coeff 3 := by
    rw [charPolyCoeffTaylor_def]; simp [P₀]
  have ha20 : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 2 0 = P₀.coeff 2 := by
    rw [charPolyCoeffTaylor_def]; simp [P₀]
  have ha21 : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 2 1 =
      (-1 : ℂ) ^ (p + 1) * Complex.I * A.coeff 2 +
        (-1 : ℂ) ^ (p + 1) * (-Complex.I) * B.coeff 2 := by
    rw [charPolyCoeffTaylor_eq gx gv ρxPos ρxNeg ρvPos ρvNeg 2 le_rfl]; simp [A, B]
  have ha12 : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 1 2 =
      (2⁻¹ : ℂ) * ((-1 : ℂ) ^ (p + 1) * Complex.I ^ 2 * A.coeff 1 +
        (-1 : ℂ) ^ (p + 1) * (-Complex.I) ^ 2 * B.coeff 1) := by
    rw [charPolyCoeffTaylor_eq gx gv ρxPos ρxNeg ρvPos ρvNeg 1 (by decide : 1 ≤ 2)]
    norm_num [A, B]
  have ha03 : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 0 3 =
      (6⁻¹ : ℂ) * ((-1 : ℂ) ^ (p + 1) * Complex.I ^ 3 * A.coeff 0 +
        (-1 : ℂ) ^ (p + 1) * (-Complex.I) ^ 3 * B.coeff 0) := by
    rw [charPolyCoeffTaylor_eq gx gv ρxPos ρxNeg ρvPos ρvNeg 0 (by decide : 1 ≤ 3)]
    norm_num [A, B]
  have ha11_eq : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 1 1 =
      (-1 : ℂ) ^ (p + 1) * Complex.I * A.coeff 1 +
        (-1 : ℂ) ^ (p + 1) * (-Complex.I) * B.coeff 1 := by
    rw [charPolyCoeffTaylor_eq gx gv ρxPos ρxNeg ρvPos ρvNeg 1 le_rfl]; simp [A, B]
  rw [ha30, ha20, ha21, ha12, ha03]
  rw [hP0_1] at hd3_zero
  rw [ha11_eq, pow_succ] at ha11
  linear_combination (6⁻¹ : ℂ) * hd3_zero - (2⁻¹ : ℂ) * (iteratedDeriv 2 γ 0) * ha11

/-- Second-derivative formula
`γ''(0) = -(a_{30} (γ'(0))^3 + a_{21} (γ'(0))^2 + a_{12} γ'(0) + a_{03}) / (a_{20} γ'(0))`
whenever `a_{20} ≠ 0` and `γ'(0) ≠ 0`. -/
theorem charPolyPhi_zeroLocus_second_deriv {p : ℕ} [NeZero p]
    (gx gv ρxPos ρxNeg ρvPos ρvNeg : Fin p → ℝ)
    (hx : ∀ α, ρxNeg α + 1 + ρxPos α = 0) (hv : ∀ α, ρvNeg α + 1 + ρvPos α = 0)
    {γ : ℝ → ℂ} (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hzero : ∀ᶠ φ in 𝓝 (0 : ℝ), (charPolyPhi gx gv ρxPos ρxNeg ρvPos ρvNeg φ).eval (γ φ) = 0)
    (ha11 : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 1 1 = 0)
    (ha20_ne : charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 2 0 ≠ 0)
    (hγ1_ne : deriv γ 0 ≠ 0) :
    iteratedDeriv 2 γ 0 =
      -(charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 3 0 * (deriv γ 0) ^ 3 +
          charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 2 1 * (deriv γ 0) ^ 2 +
          charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 1 2 * deriv γ 0 +
          charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 0 3) /
        (charPolyCoeffTaylor gx gv ρxPos ρxNeg ρvPos ρvNeg 2 0 * deriv γ 0) := by
  have heq := charPolyPhi_zeroLocus_third_order_eq gx gv ρxPos ρxNeg ρvPos ρvNeg hx hv hγ hγ0
    hzero ha11
  rw [eq_div_iff (mul_ne_zero ha20_ne hγ1_ne)]
  linear_combination heq

end ImplicitExpansion

/-! ### 3. Existence of Smooth Zero-Locus Branches via the Implicit Function Theorem -/

section BranchExistence

private noncomputable def sinHalfSlope (φ : ℝ) : ℝ :=
  dslope (fun t : ℝ ↦ Real.sin (t / 2)) 0 φ

private lemma sinHalfSlope_zero : sinHalfSlope 0 = 1 / 2 := by
  rw [sinHalfSlope, dslope_same]
  have h : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (0 / 2) * (1 / 2)) 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (0 / 2)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const 2)
  rw [h.deriv]
  simp

private lemma contDiff_sinHalfSlope : ContDiff ℝ ⊤ sinHalfSlope := by
  have han : AnalyticOnNhd ℝ (fun t : ℝ ↦ Real.sin (t / 2)) Set.univ := fun t _ ↦ by
    have h1 : AnalyticAt ℝ (fun s : ℝ ↦ s / 2) t :=
      (analyticAt_id (𝕜 := ℝ) (z := t)).div (analyticAt_const (𝕜 := ℝ) (v := (2 : ℝ)))
        (by norm_num)
    have h2 : AnalyticAt ℝ Real.sin (t / 2) := Real.analyticAt_sin (x := t / 2)
    exact h2.comp_of_eq h1 rfl
  exact (han.dslope 0).contDiff

private lemma contDiff_poly_eval (Q : ℂ[X]) : ContDiff ℝ ⊤ (fun z : ℂ ↦ Q.eval z) := by
  induction Q using Polynomial.induction_on' with
  | add P R hP hR => simpa [Polynomial.eval_add] using hP.add hR
  | monomial n c => simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private lemma sq_mul_four_sinHalfSlope_sq (φ : ℝ) :
    (φ : ℂ) ^ 2 * (4 * ((sinHalfSlope φ : ℝ) : ℂ) ^ 2) =
      2 - Complex.exp (Complex.I * φ) - Complex.exp (-Complex.I * φ) := by
  have h1 : φ * sinHalfSlope φ = Real.sin (φ / 2) := by
    simpa [sinHalfSlope] using sub_smul_dslope (fun t : ℝ ↦ Real.sin (t / 2)) 0 φ
  have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h
    linarith
  have hexp1 : Complex.exp (Complex.I * φ) = Real.cos φ + Complex.I * Real.sin φ := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hexp2 : Complex.exp (-Complex.I * φ) = Real.cos φ - Complex.I * Real.sin φ := by
    rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hreal : φ ^ 2 * (4 * (sinHalfSlope φ) ^ 2) = 2 - 2 * Real.cos φ := by
    calc
      φ ^ 2 * (4 * (sinHalfSlope φ) ^ 2) = 4 * (φ * sinHalfSlope φ) ^ 2 := by ring
      _ = 4 * Real.sin (φ / 2) ^ 2 := by rw [h1]
      _ = 2 - 2 * Real.cos φ := by linarith
  have hcast : ((φ ^ 2 * (4 * (sinHalfSlope φ) ^ 2) : ℝ) : ℂ) = ((2 - 2 * Real.cos φ : ℝ) : ℂ) :=
    congrArg Complex.ofReal hreal
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_ofNat] at hcast
  rw [hexp1, hexp2]
  linear_combination hcast

private noncomputable def mulRightCLM (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ) a

private noncomputable def mulRightCLE {a : ℂ} (ha : a ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  { toLinearEquiv :=
      { toFun := fun w ↦ a * w
        map_add' := fun x y ↦ mul_add a x y
        map_smul' := fun r x ↦ by simp only [RingHom.id_apply, Complex.real_smul]; ring
        invFun := fun w ↦ a⁻¹ * w
        left_inv := fun w ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        right_inv := fun w ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul] }
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }

private noncomputable def shearCLE (L : ℝ →L[ℝ] ℂ) (E : ℂ ≃L[ℝ] ℂ) : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  { toLinearEquiv :=
      { toFun := fun p ↦ (p.1, L p.1 + E p.2)
        map_add' := fun p q ↦ by simp [map_add, add_add_add_comm]
        map_smul' := fun r p ↦ by
          refine Prod.ext (by simp) ?_
          have hL : L (r • p.1) = r • L p.1 := L.map_smul r p.1
          have hE : E (r • p.2) = r • E p.2 := E.map_smul r p.2
          simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            Complex.real_smul, mul_add] at hL hE ⊢
          rw [hL, hE]
        invFun := fun q ↦ (q.1, E.symm (q.2 - L q.1))
        left_inv := fun p ↦ by simp
        right_inv := fun q ↦ by simp }
    continuous_toFun :=
      continuous_fst.prodMk ((L.continuous.comp continuous_fst).add (E.continuous.comp
          continuous_snd))
    continuous_invFun :=
      continuous_fst.prodMk (E.symm.continuous.comp (continuous_snd.sub (L.continuous.comp
          continuous_fst))) }

/-- Existence of the two `C^∞` zero-locus branches:
under symmetric couplings `symmRatio p` and strictly positive position weights `0 < g_x^{(α)}`,
for each sign `s ∈ {+1, -1}` there exists a `C^∞` curve `γ : ℝ → ℂ` with `γ(0) = 0`,
`(charPolyPhi ... φ).eval (γ φ) = 0` in a neighborhood of `φ = 0`, and
`γ'(0) = s * (i / p) * sqrt(1 / (2 Avg(1 / g_x^{(k)})))`. -/
theorem exists_symm_zeroLocus_branch {p : ℕ} [NeZero p] (gx gv : Fin p → ℝ)
    (hgx : ∀ α, 0 < gx α) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ γ : ℝ → ℂ, ContDiffAt ℝ ⊤ γ 0 ∧ γ 0 = 0 ∧
      (∀ᶠ φ in 𝓝 (0 : ℝ),
        (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval (γ φ) =
          0) ∧
      deriv γ 0 =
        (s : ℂ) * (Complex.I / (p : ℂ)) *
          ((Real.sqrt (1 / (2 * agentAvg (fun k ↦ 1 / gx k))) : ℝ) : ℂ) := by
  let P₀ := charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) 0
  let A₀ := ∏ α : Fin p, psiZero gx gv α
  obtain ⟨Q₀, hQ₀⟩ := X_sq_dvd_charPolyPhi_zero gx gv (symmRatio p) (symmRatio p)
    (symmRatio p) (symmRatio p) (symmRatio_rowSum p) (symmRatio_rowSum p)
  have hQ₀_eval0 : Q₀.eval 0 = P₀.coeff 2 := by
    have hcoeff2 : P₀.coeff 2 = Q₀.coeff 0 := by
      dsimp only [P₀]
      rw [hQ₀, Polynomial.coeff_X_pow_mul', ite_eq_left_iff.2 fun h ↦ absurd le_rfl h, tsub_self]
    rw [hcoeff2, Polynomial.coeff_zero_eq_eval_zero]
  have ha20_val : P₀.coeff 2 =
      (p : ℂ) ^ 2 * (2⁻¹ : ℂ) ^ (p - 1) * (∏ α : Fin p, (gx α : ℂ)) *
        ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ) := by
    have h := symmCharPolyCoeffTaylor_two_zero_avg gx gv (fun α ↦ (hgx α).ne')
    rw [symmCharPolyCoeffTaylor_zero] at h
    exact h
  have hA₀_eval0 : A₀.eval 0 = ∏ α : Fin p, (gx α : ℂ) := by simp [A₀, Polynomial.eval_prod]
  let G : ℝ × ℂ → ℂ := fun q ↦
    q.2 ^ 2 * Q₀.eval ((q.1 : ℂ) * q.2) +
      (2⁻¹ : ℂ) ^ p * (4 * ((sinHalfSlope q.1 : ℝ) : ℂ) ^ 2) * A₀.eval ((q.1 : ℂ) * q.2)
  have hG_cd : ContDiff ℝ ⊤ G := by
    have h_mul : ContDiff ℝ ⊤ (fun q : ℝ × ℂ ↦ (q.1 : ℂ) * q.2) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd
    have hQ_cd : ContDiff ℝ ⊤ (fun q : ℝ × ℂ ↦ Q₀.eval ((q.1 : ℂ) * q.2)) :=
      (contDiff_poly_eval Q₀).comp h_mul
    have hA_cd : ContDiff ℝ ⊤ (fun q : ℝ × ℂ ↦ A₀.eval ((q.1 : ℂ) * q.2)) :=
      (contDiff_poly_eval A₀).comp h_mul
    have hE_cd : ContDiff ℝ ⊤ (fun q : ℝ × ℂ ↦ (4 * ((sinHalfSlope q.1 : ℝ) : ℂ) ^ 2)) :=
      contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_sinHalfSlope.comp
          contDiff_fst)).pow 2)
    exact ((contDiff_snd.pow 2).mul hQ_cd).add ((contDiff_const.mul hE_cd).mul hA_cd)
  have hG_factor : ∀ (φ : ℝ) (w : ℂ),
      (charPolyPhi gx gv (symmRatio p) (symmRatio p) (symmRatio p) (symmRatio p) φ).eval
        ((φ : ℂ) * w) = (φ : ℂ) ^ 2 * G (φ, w) := by
    intro φ w
    rw [eval_charPolyPhi_eq_zero_add, eval_charPolyDependence]
    have hP₀_eval : P₀.eval ((φ : ℂ) * w) = (φ : ℂ) ^ 2 * (w ^ 2 * Q₀.eval ((φ : ℂ) * w)) := by
      dsimp only [P₀]
      rw [hQ₀]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have hprodPos :
        (∏ α : Fin p, (psiPos gx gv (symmRatio p) (symmRatio p) α).eval ((φ : ℂ) * w)) =
          (-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p * A₀.eval ((φ : ℂ) * w) := by
      dsimp only [A₀]
      have hterm : ∀ α : Fin p,
          ((gv α * (-1 / 2) : ℝ) : ℂ) * ((φ : ℂ) * w) + ((gx α * (-1 / 2) : ℝ) : ℂ) =
            -(2⁻¹ : ℂ) * ((gv α : ℂ) * ((φ : ℂ) * w) + (gx α : ℂ)) := fun α ↦ by
        push_cast; ring
      simp only [eval_psiPos, symmRatio_apply, Polynomial.eval_prod, eval_psiZero]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, neg_pow (2⁻¹ : ℂ) p]
    have hprodNeg :
        (∏ α : Fin p, (psiNeg gx gv (symmRatio p) (symmRatio p) α).eval ((φ : ℂ) * w)) =
          (-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p * A₀.eval ((φ : ℂ) * w) := by
      dsimp only [A₀]
      have hterm : ∀ α : Fin p,
          ((gv α * (-1 / 2) : ℝ) : ℂ) * ((φ : ℂ) * w) + ((gx α * (-1 / 2) : ℝ) : ℂ) =
            -(2⁻¹ : ℂ) * ((gv α : ℂ) * ((φ : ℂ) * w) + (gx α : ℂ)) := fun α ↦ by
        push_cast; ring
      simp only [eval_psiNeg, symmRatio_apply, Polynomial.eval_prod, eval_psiZero]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, neg_pow (2⁻¹ : ℂ) p]
    have hsign : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    change P₀.eval ((φ : ℂ) * w) + (-1 : ℂ) ^ p *
      ((1 - Complex.exp (Complex.I * φ)) *
          (∏ α : Fin p, (psiPos gx gv (symmRatio p) (symmRatio p) α).eval ((φ : ℂ) * w)) +
        (1 - Complex.exp (-Complex.I * φ)) *
          (∏ α : Fin p, (psiNeg gx gv (symmRatio p) (symmRatio p) α).eval ((φ : ℂ) * w))) =
      (φ : ℂ) ^ 2 * G (φ, w)
    rw [hP₀_eval, hprodPos, hprodNeg]
    have hcomb :
        (-1 : ℂ) ^ p *
            ((1 - Complex.exp (Complex.I * φ)) * ((-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p * A₀.eval ((φ : ℂ) *
                w)) +
              (1 - Complex.exp (-Complex.I * φ)) * ((-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p * A₀.eval ((φ : ℂ)
                  * w))) =
          (2 - Complex.exp (Complex.I * φ) - Complex.exp (-Complex.I * φ)) *
            ((2⁻¹ : ℂ) ^ p * A₀.eval ((φ : ℂ) * w)) := by
      calc
        (-1 : ℂ) ^ p *
            ((1 - Complex.exp (Complex.I * φ)) * ((-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p * A₀.eval ((φ : ℂ) *
                w)) +
              (1 - Complex.exp (-Complex.I * φ)) * ((-1 : ℂ) ^ p * (2⁻¹ : ℂ) ^ p * A₀.eval ((φ : ℂ)
                  * w)))
            = ((-1 : ℂ) ^ p * (-1 : ℂ) ^ p) *
                (2 - Complex.exp (Complex.I * φ) - Complex.exp (-Complex.I * φ)) *
                ((2⁻¹ : ℂ) ^ p * A₀.eval ((φ : ℂ) * w)) := by ring
        _ = (2 - Complex.exp (Complex.I * φ) - Complex.exp (-Complex.I * φ)) *
              ((2⁻¹ : ℂ) ^ p * A₀.eval ((φ : ℂ) * w)) := by rw [hsign, one_mul]
    rw [hcomb, ← sq_mul_four_sinHalfSlope_sq φ]
    dsimp only [G]
    ring
  let c₁ := symmWaveSpeed gx
  let w₀ : ℂ := (s : ℂ) * (Complex.I / (p : ℂ)) * (c₁ : ℂ)
  have hc₁_pos : 0 < c₁ := symmWaveSpeed_pos hgx
  have hp_pos : 0 < p := NeZero.pos p
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hs_sq : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_ne : (s : ℂ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hc₁_sq : (c₁ : ℂ) ^ 2 = 1 / (2 * ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ)) := by
    have h : c₁ ^ 2 = 1 / (2 * agentAvg (fun k ↦ 1 / gx k)) :=
      Real.sq_sqrt (one_div_pos.mpr (mul_pos two_pos (agentAvg_inv_pos hgx))).le
    exact_mod_cast h
  have hw₀_sq : w₀ ^ 2 = -(1 / (2 * (p : ℂ) ^ 2 * ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ))) := by
    have havg_ne : ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (agentAvg_inv_pos hgx).ne'
    dsimp only [w₀]
    rw [mul_pow, mul_pow, div_pow, hs_sq, Complex.I_sq, hc₁_sq]
    field_simp [hp_ne, havg_ne]
  have hG0 : ∀ w : ℂ, G (0, w) = P₀.coeff 2 * w ^ 2 + (2⁻¹ : ℂ) ^ p * (∏ α : Fin p, (gx α : ℂ)) :=
      by
    intro w
    dsimp only [G]
    rw [Complex.ofReal_zero, zero_mul, hQ₀_eval0, hA₀_eval0, sinHalfSlope_zero]
    norm_num
    ring
  have hG0_w₀ : G (0, w₀) = 0 := by
    rw [hG0, ha20_val, hw₀_sq]
    have havg_ne : ((agentAvg (fun k ↦ 1 / gx k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (agentAvg_inv_pos hgx).ne'
    have hpow : (2⁻¹ : ℂ) ^ p = (2⁻¹ : ℂ) ^ (p - 1) * (2⁻¹ : ℂ) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    rw [hpow]
    field_simp [hp_ne, havg_ne]
    ring
  have ha20_ne : P₀.coeff 2 ≠ 0 := by
    rw [ha20_val]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp_ne)
      (pow_ne_zero _ (by norm_num))) ?_) (Complex.ofReal_ne_zero.mpr (agentAvg_inv_pos hgx).ne')
    exact Finset.prod_ne_zero_iff.mpr fun α _ ↦ Complex.ofReal_ne_zero.mpr (hgx α).ne'
  have hw₀_ne : w₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs_ne (div_ne_zero Complex.I_ne_zero hp_ne))
      (Complex.ofReal_ne_zero.mpr hc₁_pos.ne')
  have h2a20w₀_ne : 2 * P₀.coeff 2 * w₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha20_ne)
      hw₀_ne
  let Φ : ℝ × ℂ → ℝ × ℂ := fun q ↦ (q.1, G q)
  have hΦ_cd : ContDiffAt ℝ ⊤ Φ (0, w₀) := (contDiff_fst.prodMk hG_cd).contDiffAt
  have hG_fderiv : DifferentiableAt ℝ G (0, w₀) :=
    hG_cd.differentiable (by simp) (0, w₀)
  let L : ℝ →L[ℝ] ℂ := (fderiv ℝ G (0, w₀)).comp (ContinuousLinearMap.inl ℝ ℝ ℂ)
  have hG_snd : HasFDerivAt (fun w : ℂ ↦ G (0, w)) (mulRightCLM (2 * P₀.coeff 2 * w₀)) w₀ := by
    have heq : (fun w : ℂ ↦ G (0, w)) =
        fun w : ℂ ↦ P₀.coeff 2 * w ^ 2 + (2⁻¹ : ℂ) ^ p * (∏ α : Fin p, (gx α : ℂ)) :=
      funext hG0
    rw [heq]
    have h1 : HasDerivAt (fun w : ℂ ↦ P₀.coeff 2 * w ^ 2 + (2⁻¹ : ℂ) ^ p * (∏ α : Fin p, (gx α :
        ℂ)))
        (P₀.coeff 2 * (2 * w₀ ^ 1)) w₀ := by
      simpa using ((hasDerivAt_pow 2 w₀).const_mul (P₀.coeff 2)).add_const
        ((2⁻¹ : ℂ) ^ p * (∏ α : Fin p, (gx α : ℂ)))
    have h2 : HasFDerivAt (fun w : ℂ ↦ P₀.coeff 2 * w ^ 2 + (2⁻¹ : ℂ) ^ p * (∏ α : Fin p, (gx α :
        ℂ)))
        (mulRightCLM (2 * P₀.coeff 2 * w₀)) w₀ := by
      convert h1.hasFDerivAt.restrictScalars ℝ using 1
      ext dw
      simp [mulRightCLM]
      ring
    exact h2
  have hG_prod_fderiv : HasFDerivAt G
      (L.comp (ContinuousLinearMap.fst ℝ ℝ ℂ) +
        (mulRightCLM (2 * P₀.coeff 2 * w₀)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (0, w₀) := by
    have hf := hG_fderiv.hasFDerivAt
    have h_inr : fderiv ℝ G (0, w₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ =
        mulRightCLM (2 * P₀.coeff 2 * w₀) := by
      have hc := hf.comp w₀ ((hasFDerivAt_const (0 : ℝ) w₀).prodMk (hasFDerivAt_id w₀))
      exact hc.unique hG_snd
    convert hf using 1
    refine ContinuousLinearMap.ext fun ⟨dφ, dw⟩ ↦ ?_
    have hsplit : (dφ, dw) = ContinuousLinearMap.inl ℝ ℝ ℂ dφ + ContinuousLinearMap.inr ℝ ℝ ℂ dw :=
      Prod.ext (by simp) (by simp)
    have h_inr_dw : fderiv ℝ G (0, w₀) (ContinuousLinearMap.inr ℝ ℝ ℂ dw) =
        mulRightCLM (2 * P₀.coeff 2 * w₀) dw :=
      DFunLike.congr_fun h_inr dw
    calc
      (L.comp (ContinuousLinearMap.fst ℝ ℝ ℂ) +
        (mulRightCLM (2 * P₀.coeff 2 * w₀)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (dφ, dw)
        = L dφ + (mulRightCLM (2 * P₀.coeff 2 * w₀)) dw := by simp
      _ = (fderiv ℝ G (0, w₀)) (ContinuousLinearMap.inl ℝ ℝ ℂ dφ) +
            (fderiv ℝ G (0, w₀)) (ContinuousLinearMap.inr ℝ ℝ ℂ dw) := by rw [← h_inr_dw]; rfl
      _ = (fderiv ℝ G (0, w₀)) (ContinuousLinearMap.inl ℝ ℝ ℂ dφ +
            ContinuousLinearMap.inr ℝ ℝ ℂ dw) := (map_add _ _ _).symm
      _ = (fderiv ℝ G (0, w₀)) (dφ, dw) := congrArg _ hsplit.symm
  let Φ' := shearCLE L (mulRightCLE h2a20w₀_ne)
  have hΦ_fderiv : HasFDerivAt Φ (Φ' : ℝ × ℂ →L[ℝ] ℝ × ℂ) (0, w₀) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℂ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) (0, w₀) :=
      hasFDerivAt_fst
    convert h1.prodMk hG_prod_fderiv using 1
    refine ContinuousLinearMap.ext fun ⟨dφ, dw⟩ ↦ ?_
    ext <;> simp [Φ', shearCLE, mulRightCLE, mulRightCLM]
  let wTilde : ℝ → ℂ := fun φ ↦ (hΦ_cd.localInverse hΦ_fderiv (by simp) (φ, 0)).2
  have hwTilde_cd : ContDiffAt ℝ ⊤ wTilde 0 := by
    have hinv := hΦ_cd.to_localInverse hΦ_fderiv (by simp)
    have hΦ0 : Φ (0, w₀) = (0, 0) := by simp [Φ, hG0_w₀]
    rw [hΦ0] at hinv
    exact contDiffAt_snd.comp (0 : ℝ) (hinv.comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const))
  have hwTilde_0 : wTilde 0 = w₀ := by
    have h := hΦ_cd.localInverse_apply_image hΦ_fderiv (by simp)
    have hΦ0 : Φ (0, w₀) = (0, 0) := by simp [Φ, hG0_w₀]
    rw [hΦ0] at h
    exact congrArg Prod.snd h
  have hG_ev : ∀ᶠ φ in 𝓝 (0 : ℝ), G (φ, wTilde φ) = 0 := by
    let e := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_fderiv (by simp)
    have hmem : (0, (0 : ℂ)) ∈ e.target := by
      have h := hΦ_cd.image_mem_toOpenPartialHomeomorph_target hΦ_fderiv (by simp)
      have hΦ0 : Φ (0, w₀) = (0, 0) := by simp [Φ, hG0_w₀]
      rwa [hΦ0] at h
    have hev_target : ∀ᶠ φ in 𝓝 (0 : ℝ), (φ, (0 : ℂ)) ∈ e.target :=
      (continuousAt_id.prodMk continuousAt_const).eventually_mem (e.open_target.mem_nhds hmem)
    filter_upwards [hev_target] with φ hφ
    have hright : e (e.symm (φ, (0 : ℂ))) = (φ, (0 : ℂ)) := e.right_inv hφ
    have h1 : (e.symm (φ, (0 : ℂ))).1 = φ := congrArg Prod.fst hright
    have h2 : G (e.symm (φ, (0 : ℂ))) = 0 := congrArg Prod.snd hright
    have heq_pt : e.symm (φ, (0 : ℂ)) = (φ, wTilde φ) := Prod.ext h1 rfl
    rwa [heq_pt] at h2
  let γ : ℝ → ℂ := fun φ ↦ (φ : ℂ) * wTilde φ
  refine ⟨γ, (Complex.ofRealCLM.contDiff.contDiffAt.mul hwTilde_cd), by simp [γ], ?_, ?_⟩
  · filter_upwards [hG_ev] with φ hφ
    dsimp only [γ]
    rw [hG_factor, hφ, mul_zero]
  · have hderiv : HasDerivAt γ w₀ 0 := by
      have h1 : HasDerivAt (fun φ : ℝ ↦ (φ : ℂ)) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
      have h2 := h1.mul (hwTilde_cd.differentiableAt (by simp)).hasDerivAt
      rw [Complex.ofReal_zero, zero_mul, add_zero, one_mul, hwTilde_0] at h2
      exact h2
    exact hderiv.deriv

end BranchExistence

end Papers.arxiv_2102_09020
