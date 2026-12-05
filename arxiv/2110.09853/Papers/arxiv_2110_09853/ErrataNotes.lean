module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Guha, Sudip Garai, "Relativistic
   formulation of curl force, relativistic Kapitza equation and trapping", arXiv:2110.09853
   (v1), https://arxiv.org/abs/2110.09853. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09853.RotatingAndFlappingSaddles

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Compiled-Source Discrepancy Analysis and Counterexamples

Compiling Lean 4 counterexamples on genuine carriers (satisfying all standing and local
assumptions of the paper) for the mathematical sign and differentiation discrepancies in
Partha Guha and Sudip Garai, *Relativistic formulation of curl force, relativistic Kapitza
equation and trapping* (`arXiv:2110.09853v1`,
`curl_rel_trap_v7.tex`).

## Main declarations

* `Papers.arxiv_2110_09853.erratum_corollary3_1_counterexample`: counterexample on a genuine
  `C^2` trajectory showing that Corollary 3.1 (line 340) has a reversed sign on `k * y`
  in the non-relativistic limit of the `y`-equation (`\ddot{y} + ky - bx = 0`, not
  `\ddot{y} - ky + bx = 0`).
* `Papers.arxiv_2110_09853.effectiveKapitzaHamiltonian`,
  `Papers.arxiv_2110_09853.deriv_effectiveKapitzaHamiltonian_px`,
  `Papers.arxiv_2110_09853.erratum_proposition3_2_counterexample`: exact phase-space `p_x`
  derivative of the effective expression `H_{eff} = (p_x^2 - p_y^2)/(2\Gamma) + U` in
  Proposition 3.2 (lines 345–357), showing `\partial_{p_x} H_{eff} \neq p_x/\Gamma` on admissible
  relativistic momenta when `\Gamma(p_x, p_y)` is differentiated, in contrast to the canonical
  Legendre Hamiltonian `H_{can} = c^2 \Gamma + U`.
* `Papers.arxiv_2110_09853.erratum_rotatingSaddle_limit_counterexample`: counterexample showing
  that the non-relativistic limit of the rotating saddle `x`-equation on line 431 has
  `+\Lambda y \sin(2\omega t)` rather than `-\Lambda y \sin(2\omega t)`.
* `Papers.arxiv_2110_09853.erratum_nonlinearFlapping_counterexample`: counterexample showing
  that Newton's equations for `U(x, y, t) = A_{RF} \cos(\omega t) g(\frac{1}{2}(x^2 - y^2))` on
  line 497 require `g'` via the chain rule and the opposite sign on `\ddot{y}`.
* `Papers.arxiv_2110_09853.erratum_flappingCoupling_counterexample`: counterexample showing that
  omitting `\Lambda = 2A` from the second bracket of Eq. (3.25) (lines 547–551) disagrees with
  the relativistic rotating saddle equation Eq. (3.16) (lines 377–379) when `g = f = id` and
  `\Lambda \neq 1`.
-/

@[expose] public section

namespace Papers.arxiv_2110_09853

open Real

noncomputable section

/-- **Erratum 1 (Corollary 3.1, line 340)**: For `k = 1, b = 0`, the genuine `C^2` trajectory
`(x(t), y(t)) = (0, cos t)` satisfies the non-relativistic Kapitza equations
`IsClassicalKapitzaSolution 1 0 (fun _ ↦ 0) Real.cos` (`\ddot{x} + kx + by = 0` and
`\ddot{y} + ky - bx = 0`), but fails the printed equation `\ddot{y} - ky + bx = 0` at `t = 0`
since `\ddot{y}(0) - k y(0) + b x(0) = -2 ≠ 0`. -/
theorem erratum_corollary3_1_counterexample :
    IsClassicalKapitzaSolution 1 0 (fun _ ↦ 0) Real.cos ∧
      deriv (deriv Real.cos) 0 - 1 * Real.cos 0 + 0 * (0 : ℝ) ≠ 0 := by
  have hcos1 : deriv Real.cos = fun t ↦ -Real.sin t := by
    ext t
    exact (Real.hasDerivAt_cos t).deriv
  have hcos2 : deriv (deriv Real.cos) = fun t ↦ -Real.cos t := by
    ext t
    rw [hcos1]
    have hd : HasDerivAt (fun s ↦ -Real.sin s) (-Real.cos t) t := (Real.hasDerivAt_sin t).neg
    exact hd.deriv
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [hcos2]
    have h0 : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) t = 0 := by simp
    rw [h0]
    constructor <;> ring
  · rw [hcos2]
    norm_num

/-- Effective Hamiltonian expression written in Proposition 3.2 (Section 3.1, line 348):
`H_{eff}(x, y, px, py) = (px^2 - py^2) / (2 * Γ_p) + (1/2) * k * (x^2 - y^2) + b * x * y`,
where `Γ_p = sqrt(1 + px^2 / c^2 - py^2 / c^2)`. -/
def effectiveKapitzaHamiltonian (c k b x y px py : ℝ) : ℝ :=
  (px ^ 2 - py ^ 2) / (2 * kapitzaGammaMom c px py) +
    ((1 / 2 : ℝ) * k * (x ^ 2 - y ^ 2) + b * x * y)

/-- Exact phase-space partial derivative of `effectiveKapitzaHamiltonian` with respect to `px`
on admissible relativistic momenta (`IsAdmissibleKapitzaMom c px py`):
`∂_{px} H_{eff} = (px / Γ_p) * (1 - (px^2 - py^2) / (2 * c^2 * Γ_p^2))`. -/
theorem deriv_effectiveKapitzaHamiltonian_px {c k b x y px py : ℝ}
    (hm : IsAdmissibleKapitzaMom c px py) :
    deriv (fun p ↦ effectiveKapitzaHamiltonian c k b x y p py) px =
      (px / kapitzaGammaMom c px py) *
        (1 - (px ^ 2 - py ^ 2) / (2 * c ^ 2 * kapitzaGammaMom c px py ^ 2)) := by
  have hc : c ≠ 0 := hm.1.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hrad : 1 + px ^ 2 / c ^ 2 - py ^ 2 / c ^ 2 ≠ 0 := hm.2.1.ne'
  have hΓpos : 0 < kapitzaGammaMom c px py := Real.sqrt_pos.mpr hm.2.1
  have hΓne : kapitzaGammaMom c px py ≠ 0 := hΓpos.ne'
  have hΓsq : kapitzaGammaMom c px py ^ 2 = 1 + px ^ 2 / c ^ 2 - py ^ 2 / c ^ 2 :=
    Real.sq_sqrt hm.2.1.le
  have hinner : HasDerivAt (fun p ↦ 1 + p ^ 2 / c ^ 2 - py ^ 2 / c ^ 2)
      (2 * px / c ^ 2) px := by
    have hd0 := ((hasDerivAt_const px (1 : ℝ)).add
      ((hasDerivAt_pow 2 px).div_const (c ^ 2))).sub_const (py ^ 2 / c ^ 2)
    refine hd0.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hsqrt : HasDerivAt (fun p ↦ kapitzaGammaMom c p py)
      (px / (c ^ 2 * kapitzaGammaMom c px py)) px := by
    have hs := hinner.sqrt hrad
    refine hs.congr_deriv ?_
    rw [kapitzaGammaMom_def]
    field_simp [hc2, hΓne]
  have hden : HasDerivAt (fun p ↦ 2 * kapitzaGammaMom c p py)
      (2 * (px / (c ^ 2 * kapitzaGammaMom c px py))) px := hsqrt.const_mul 2
  have hnum : HasDerivAt (fun p ↦ p ^ 2 - py ^ 2) (2 * px) px := by
    have hn := (hasDerivAt_pow 2 px).sub_const (py ^ 2)
    refine hn.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  have hquot := (hnum.div hden (mul_ne_zero two_ne_zero hΓne)).add_const
    ((1 / 2 : ℝ) * k * (x ^ 2 - y ^ 2) + b * x * y)
  have hquot' : HasDerivAt (fun p ↦ effectiveKapitzaHamiltonian c k b x y p py)
      ((2 * px * (2 * kapitzaGammaMom c px py) -
          (px ^ 2 - py ^ 2) * (2 * (px / (c ^ 2 * kapitzaGammaMom c px py)))) /
        (2 * kapitzaGammaMom c px py) ^ 2) px :=
    hquot.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq rfl)
  rw [hquot'.deriv]
  field_simp [hc2, hΓne]

/-- **Erratum 2 (Proposition 3.2, lines 345–357)**: At the admissible relativistic momentum state
`(c, px, py) = (1, 1, 0)` (where `IsAdmissibleKapitzaMom 1 1 0` holds and `Γ_p = √2`), the
phase-space derivative `∂_{px} H_{eff}` equals `(3 / 4) / √2 ≠ 1 / √2 = px / Γ_p`, whereas the
canonical Legendre Hamiltonian `H_{can} = c^2 Γ_p + U` satisfies `∂_{px} H_{can} = px / Γ_p`. -/
theorem erratum_proposition3_2_counterexample (k b x y : ℝ) :
    IsAdmissibleKapitzaMom 1 1 0 ∧
      deriv (fun p ↦ effectiveKapitzaHamiltonian 1 k b x y p 0) 1 ≠
        1 / kapitzaGammaMom 1 1 0 ∧
      deriv (fun p ↦ relativisticKapitzaCanonicalHamiltonian 1 k b x y p 0) 1 =
        1 / kapitzaGammaMom 1 1 0 := by
  have hm : IsAdmissibleKapitzaMom 1 1 0 := by
    rw [IsAdmissibleKapitzaMom_iff]
    norm_num
  have hΓ : kapitzaGammaMom 1 1 0 = Real.sqrt 2 := by
    rw [kapitzaGammaMom_def]
    norm_num
  refine ⟨hm, ?_, deriv_relativisticKapitzaCanonicalHamiltonian_px hm⟩
  rw [deriv_effectiveKapitzaHamiltonian_px hm, hΓ]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hsq]
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  intro heq
  have hmul := congrArg (fun z ↦ z * Real.sqrt 2) heq
  field_simp [hpos.ne'] at hmul
  linarith

/-- **Erratum 3 (Section 3.2, unnumbered non-relativistic limit display, line 431)**: At
`Λ = 1, ω = π / 4, t = 1, x = 0, y = 1`, the true non-relativistic limit
`-Λ * (x * cos(2 * ω * t) + y * sin(2 * ω * t))` of Eq. (3.16) equals `-1`, whereas the printed
sign `-Λ * x * cos(2 * ω * t) + Λ * y * sin(2 * ω * t)` on line 431 evaluates to `+1 ≠ -1`. -/
theorem erratum_rotatingSaddle_limit_counterexample :
    -(1 : ℝ) * ((0 : ℝ) * Real.cos (2 * (Real.pi / 4) * 1) +
        (1 : ℝ) * Real.sin (2 * (Real.pi / 4) * 1)) ≠
      -(1 : ℝ) * (0 : ℝ) * Real.cos (2 * (Real.pi / 4) * 1) +
        (1 : ℝ) * (1 : ℝ) * Real.sin (2 * (Real.pi / 4) * 1) := by
  have harg : 2 * (Real.pi / 4) * 1 = Real.pi / 2 := by ring
  rw [harg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- **Erratum 4 (Section 3.3, line 497)**: For
`U(x, y, t) = A_RF * cos(ω * t) * g((1/2)(x^2 - y^2))` with `g(u) = u^2` (`A_RF = 1, ω = 0, t = 0`),
at `(x, y) = (1, 0)` the exact force component `-∂_x U(1, 0, 0)` equals `-1`, whereas the printed
expression `-A_RF * cos(ω * t) * x * g((1/2)(x^2 - y^2))` evaluates to `-1 / 4 ≠ -1`; similarly,
for `g = id` at `(x, y) = (0, 1)`, `-∂_y U(0, 1, 0) = 1 ≠ -1 / 2`. -/
theorem erratum_nonlinearFlapping_counterexample :
    -partialFst
        (fun p : ℝ × ℝ ↦ nonlinearFlappingPotential 1 0 (fun u ↦ u ^ 2) p.1 p.2 0) (1, 0) ≠
      -(1 : ℝ) * Real.cos (0 * 0) * 1 * ((1 / 2 : ℝ) * ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) ^ 2 ∧
    -partialSnd
        (fun p : ℝ × ℝ ↦ nonlinearFlappingPotential 1 0 id p.1 p.2 0) (0, 1) ≠
      -(1 : ℝ) * (1 : ℝ) * Real.cos (0 * 0) * ((1 / 2 : ℝ) * ((0 : ℝ) ^ 2 - (1 : ℝ) ^ 2)) := by
  have hdiff : DifferentiableAt ℝ (fun u : ℝ ↦ u ^ 2) ((1 / 2 : ℝ) * ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) :=
    differentiableAt_id.pow 2
  have hderiv : deriv (fun u : ℝ ↦ u ^ 2) ((1 / 2 : ℝ) * ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) = 1 := by
    rw [(hasDerivAt_pow 2 ((1 / 2 : ℝ) * ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2))).deriv]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [partialFst_nonlinearFlappingPotential hdiff, hderiv]
    norm_num
  · rw [partialSnd_nonlinearFlappingPotential differentiableAt_id]
    simp only [deriv_id]
    norm_num

/-- **Erratum 5 (Section 3.3, Eqs. (3.25)–(3.26), lines 547–559)**: For `g = id`,
`f = id`, `c = 1`, `Λ = 2`, `ω = 0`, and the admissible trajectory `(x(t), y(t)) = (1, 0)`,
the consistent coupled system `IsRelativisticFlappingSaddleSolution 1 2 0 id id` gives
`relRotatingSaddleRhsX 1 2 0 1 0 0 0 0 = -2`, whereas the printed Eq. (3.25)
(omitting `Λ = 2` on the second bracket) yields `-1 ≠ -2`. -/
theorem erratum_flappingCoupling_counterexample :
    relRotatingSaddleRhsX 1 2 0 1 0 0 0 0 = -2 ∧
      (0 * 0 / (kapitzaGamma 1 0 0 * 1 ^ 2)) * 2 *
          (-0 * 1 * Real.cos (2 * kapitzaGamma 1 0 0 * 0 * 0) +
            1 * 1 * Real.sin (2 * kapitzaGamma 1 0 0 * 0 * 0)) -
        (1 / (kapitzaGamma 1 0 0 * kapitzaGammaX 1 0 ^ 2)) *
          (1 * 1 * Real.cos (2 * kapitzaGamma 1 0 0 * 0 * 0) +
            0 * 1 * Real.sin (2 * kapitzaGamma 1 0 0 * 0 * 0)) = -1 := by
  have hΓ : kapitzaGamma 1 0 0 = 1 := by
    rw [kapitzaGamma_def]
    norm_num
  have hΓx : kapitzaGammaX 1 0 = 1 := by
    rw [kapitzaGammaX_def]
    norm_num
  rw [relRotatingSaddleRhsX_def]
  dsimp only
  rw [hΓ, hΓx]
  norm_num

end

end Papers.arxiv_2110_09853
