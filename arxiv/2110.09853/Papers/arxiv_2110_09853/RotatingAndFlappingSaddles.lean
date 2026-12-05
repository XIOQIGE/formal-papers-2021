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

public import Papers.arxiv_2110_09853.RelativisticKapitza

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Basic

/-!
# Relativistic Rotating Saddles, Monkey Saddles, and Flapping Traps

Formalization of Subsections 3.2 and 3.3 of Partha Guha and Sudip Garai,
*Relativistic formulation of curl force, relativistic Kapitza equation and trapping*
(`arXiv:2110.09853v1`).

## Main declarations

* `Papers.arxiv_2110_09853.relativisticRotatingSaddleLagrangian`,
  `Papers.arxiv_2110_09853.IsRelativisticRotatingSaddleSolution`,
  `Papers.arxiv_2110_09853.isRelativisticRotatingSaddleSolution_iff_kapitza`,
  `Papers.arxiv_2110_09853.tendsto_relativisticRotatingSaddle_rhs_atTop`: relativistic
  rotating saddle Lagrangian, coupled equations of motion, equivalence with instantaneous
  time-dependent relativistic Kapitza couplings, and non-relativistic limit `c → +∞`.
* `Papers.arxiv_2110_09853.IsRelativisticMonkeySaddleSolution`,
  `Papers.arxiv_2110_09853.eulerLagrange_relativisticMonkeySaddle_iff`,
  `Papers.arxiv_2110_09853.tendsto_relativisticMonkeySaddle_rhs_atTop`,
  `Papers.arxiv_2110_09853.IsRelativisticRotatingMonkeySaddleSolution`: relativistic
  generalized Kapitza equations for the cubic monkey saddle and its rotating variant.
* `Papers.arxiv_2110_09853.nonlinearFlappingPotential`,
  `Papers.arxiv_2110_09853.partialFst_nonlinearFlappingPotential`,
  `Papers.arxiv_2110_09853.partialSnd_nonlinearFlappingPotential`,
  `Papers.arxiv_2110_09853.mathieuSpecialization_flapping`: nonlinear flapping quadrupole
  potential and its linear Mathieu equation specialization.
* `Papers.arxiv_2110_09853.generalizedFlappingPotential`,
  `Papers.arxiv_2110_09853.relativisticFlappingLagrangian`,
  `Papers.arxiv_2110_09853.flappingPolyProfileG`,
  `Papers.arxiv_2110_09853.flappingPolyProfileF`,
  `Papers.arxiv_2110_09853.IsRelativisticFlappingSaddleSolution`,
  `Papers.arxiv_2110_09853.isRelativisticFlappingSaddleSolution_id_iff`,
  `Papers.arxiv_2110_09853.isRelativisticFlappingSaddleSolution_timeRescale_iff`: generalized
  flapping-and-spinning relativistic saddle potential, polynomial profiles, coupled differential
  equations, specialization to the relativistic rotating saddle, and dimensionless time
  rescaling `τ = ω * t`.

## Source correspondence

Compiled source `curl_rel_trap_v7.tex` (`arXiv:2110.09853v1`):
* Section 3.2 (`\label{kapx}`, line 431):
  `relativisticRotatingSaddleLagrangian`, `IsRelativisticRotatingSaddleSolution`,
  `isRelativisticRotatingSaddleSolution_iff_kapitza`,
  `tendsto_relativisticRotatingSaddle_rhs_atTop`.
* Section 3.2 (`\label{grkapx}`, lines 485–486):
  `IsRelativisticMonkeySaddleSolution`, `eulerLagrange_relativisticMonkeySaddle_iff`,
  `tendsto_relativisticMonkeySaddle_rhs_atTop`,
  `IsRelativisticRotatingMonkeySaddleSolution`.
* Section 3.3 (lines 491–498): `nonlinearFlappingPotential`,
  `partialFst_nonlinearFlappingPotential`, `partialSnd_nonlinearFlappingPotential`,
  `mathieuSpecialization_flapping`.
* Section 3.3 (`\label{rcdex}`, lines 533–578):
  `generalizedFlappingPotential`, `relativisticFlappingLagrangian`, `flappingPolyProfileG`,
  `flappingPolyProfileF`, `IsRelativisticFlappingSaddleSolution`,
  `isRelativisticFlappingSaddleSolution_id_iff`,
  `isRelativisticFlappingSaddleSolution_timeRescale_iff`.

## Formalization Notes

* In Section 3.2 (line 431), the non-relativistic limit of the `x`-equation of the rotating
  saddle is printed as `\ddot{x} + \Lambda x \cos(2\omega t) - \Lambda y \sin(2\omega t) = 0`
  rather than `+\Lambda y \sin(2\omega t)` (cf. Section 2.1 `\label{First}`);
  `tendsto_relativisticRotatingSaddle_rhs_atTop` proves convergence to
  `-\Lambda(x \cos(2\omega t) + y \sin(2\omega t))`.
* In Section 3.3 (line 497), Newton's equations for `U(x, y, t) = A_{RF} \cos(\omega t)
  g(\frac{1}{2}(x^2 - y^2))` omit the chain-rule derivative `g'` and reverse the sign of
  `\ddot{y}`; `partialFst_nonlinearFlappingPotential` and
  `partialSnd_nonlinearFlappingPotential` give the exact chain-rule force components.
* In Section 3.3, the coupling `\Lambda = 2A` multiplies the
  first bracket while being omitted from the second bracket;
  `IsRelativisticFlappingSaddleSolution` uses the consistent coupling `\Lambda` on both brackets
  (recovering `IsRelativisticRotatingSaddleSolution` when `g = f = id`), while
  `IsRelativisticFlappingSaddlePrintedSolution` records the literal printed form.
-/

@[expose] public section

namespace Papers.arxiv_2110_09853

open Filter Real TauCeti Topology

noncomputable section

/-! ### 1. Relativistic Rotating Saddle (Subsection 3.2) -/

/-- Relativistic rotating saddle Lagrangian (Section 3.2, line 370):
`L_{rel saddle} = -c^2 / Γ - (Λ / 2) * ((x^2 - y^2) * cos(2 * Γ * ω * t)
  + 2 * x * y * sin(2 * Γ * ω * t))`,
where `Γ = kapitzaGamma c vx vy`. -/
def relativisticRotatingSaddleLagrangian (c Λ ω x y vx vy t : ℝ) : ℝ :=
  let Γ := kapitzaGamma c vx vy;
  -c ^ 2 / Γ - rotatedSaddlePotential Λ (Γ * ω) x y t

/-- Trigonometric expansion of `relativisticRotatingSaddleLagrangian`. -/
theorem relativisticRotatingSaddleLagrangian_eq (c Λ ω x y vx vy t : ℝ) :
    relativisticRotatingSaddleLagrangian c Λ ω x y vx vy t =
      -c ^ 2 / kapitzaGamma c vx vy -
        (Λ / 2) * ((x ^ 2 - y ^ 2) * Real.cos (2 * kapitzaGamma c vx vy * ω * t) +
          2 * x * y * Real.sin (2 * kapitzaGamma c vx vy * ω * t)) := by
  unfold relativisticRotatingSaddleLagrangian
  dsimp only
  rw [rotatedSaddlePotential_eq_trig]
  ring_nf

/-- Right-hand side of the relativistic rotating saddle `x`-acceleration equation (Eq. (3.14)). -/
def relRotatingSaddleRhsX (c Λ ω x y vx vy t : ℝ) : ℝ :=
  let Γ := kapitzaGamma c vx vy
  let Γx := kapitzaGammaX c vx
  (vx * vy / (Γ * c ^ 2)) * Λ * (-Real.cos (2 * Γ * ω * t) * y + Real.sin (2 * Γ * ω * t) * x) -
    (1 / (Γ * Γx ^ 2)) * Λ * (Real.cos (2 * Γ * ω * t) * x + Real.sin (2 * Γ * ω * t) * y)

/-- Defining equation for `relRotatingSaddleRhsX`. -/
theorem relRotatingSaddleRhsX_def (c Λ ω x y vx vy t : ℝ) :
    relRotatingSaddleRhsX c Λ ω x y vx vy t =
      let Γ := kapitzaGamma c vx vy
      let Γx := kapitzaGammaX c vx
      (vx * vy / (Γ * c ^ 2)) * Λ * (-Real.cos (2 * Γ * ω * t) * y + Real.sin (2 * Γ * ω * t) * x) -
        (1 / (Γ * Γx ^ 2)) * Λ * (Real.cos (2 * Γ * ω * t) * x + Real.sin (2 * Γ * ω * t) * y) :=
  rfl

/-- Right-hand side of the relativistic rotating saddle `y`-acceleration equation (Eq. (3.15)). -/
def relRotatingSaddleRhsY (c Λ ω x y vx vy t : ℝ) : ℝ :=
  let Γ := kapitzaGamma c vx vy
  let Γy := kapitzaGammaY c vy
  (vx * vy / (Γ * c ^ 2)) * Λ * (Real.cos (2 * Γ * ω * t) * x + Real.sin (2 * Γ * ω * t) * y) +
    (1 / (Γ * Γy ^ 2)) * Λ * (-Real.cos (2 * Γ * ω * t) * y + Real.sin (2 * Γ * ω * t) * x)

/-- A `C^2` subluminal trajectory `(x, y)` solves the relativistic rotating saddle equations
(Section 3.2, Eqs. (3.14)–(3.15)) if its accelerations equal `relRotatingSaddleRhsX` and
`relRotatingSaddleRhsY` at every `t : ℝ`. -/
def IsRelativisticRotatingSaddleSolution (c Λ ω : ℝ) (x y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧
    (∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) ∧
    (∀ t : ℝ,
      deriv (deriv x) t = relRotatingSaddleRhsX c Λ ω (x t) (y t) (deriv x t) (deriv y t) t ∧
      deriv (deriv y) t = relRotatingSaddleRhsY c Λ ω (x t) (y t) (deriv x t) (deriv y t) t)

/-- Pointwise equivalence between Eqs. (3.14)–(3.15) and the Relativistic Kapitza Equations
with instantaneous rotating couplings `k(t) = Λ cos(2 Γ(t) ω t)` and
`b(t) = Λ sin(2 Γ(t) ω t)`. -/
theorem isRelativisticRotatingSaddleSolution_iff_kapitza (c Λ ω : ℝ) (x y : ℝ → ℝ) :
    IsRelativisticRotatingSaddleSolution c Λ ω x y ↔
      ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧
      (∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) ∧
      (∀ t : ℝ,
        let Γ := kapitzaGamma c (deriv x t) (deriv y t)
        let Γx := kapitzaGammaX c (deriv x t)
        let Γy := kapitzaGammaY c (deriv y t)
        let k := Λ * Real.cos (2 * Γ * ω * t)
        let b := Λ * Real.sin (2 * Γ * ω * t)
        deriv (deriv x) t =
          (deriv x t * deriv y t / (Γ * c ^ 2)) * (-k * y t + b * x t) -
            (1 / (Γ * Γx ^ 2)) * (k * x t + b * y t) ∧
        deriv (deriv y) t =
          (deriv x t * deriv y t / (Γ * c ^ 2)) * (k * x t + b * y t) +
            (1 / (Γ * Γy ^ 2)) * (-k * y t + b * x t)) := by
  unfold IsRelativisticRotatingSaddleSolution relRotatingSaddleRhsX relRotatingSaddleRhsY
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun t ↦ ?_
  dsimp only
  constructor <;> rintro ⟨hx, hy⟩ <;> refine ⟨?_, ?_⟩ <;> linarith

/-- Non-relativistic limit (`c → +∞`) of the relativistic rotating saddle equations (Section 3.2,
line 431): as `c → +∞`, `Γ → 1`, `Γx → 1`, `Γy → 1`, and the right-hand sides converge to
`-Λ * (x * cos(2 * ω * t) + y * sin(2 * ω * t))` and
`-Λ * (y * cos(2 * ω * t) - x * sin(2 * ω * t))`, matching the classical rotating saddle
equations `eulerLagrange_rotatingSaddleLagrangian`. -/
theorem tendsto_relativisticRotatingSaddle_rhs_atTop (Λ ω x y vx vy t : ℝ) :
    Tendsto
      (fun c : ℝ ↦ (relRotatingSaddleRhsX c Λ ω x y vx vy t,
        relRotatingSaddleRhsY c Λ ω x y vx vy t))
      atTop
      (𝓝 (-Λ * (x * Real.cos (2 * ω * t) + y * Real.sin (2 * ω * t)),
        -Λ * (y * Real.cos (2 * ω * t) - x * Real.sin (2 * ω * t)))) := by
  have hvx_c : Tendsto (fun c : ℝ ↦ vx ^ 2 / c ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hvy_c : Tendsto (fun c : ℝ ↦ vy ^ 2 / c ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hΓ : Tendsto (fun c : ℝ ↦ kapitzaGamma c vx vy) atTop (𝓝 1) := by
    have hrad : Tendsto (fun c : ℝ ↦ 1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hvx_c).add hvy_c
    have hsqrt : Tendsto
        (fun c : ℝ ↦ Real.sqrt (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hrad
    simp only [kapitzaGamma_def]
    simpa using hsqrt.inv₀ one_ne_zero
  have hΓx : Tendsto (fun c : ℝ ↦ kapitzaGammaX c vx) atTop (𝓝 1) := by
    have hrad : Tendsto (fun c : ℝ ↦ 1 - vx ^ 2 / c ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hvx_c
    have hsqrt : Tendsto (fun c : ℝ ↦ Real.sqrt (1 - vx ^ 2 / c ^ 2)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hrad
    simp only [kapitzaGammaX_def]
    simpa using hsqrt.inv₀ one_ne_zero
  have hΓy : Tendsto (fun c : ℝ ↦ kapitzaGammaY c vy) atTop (𝓝 1) := by
    have hrad : Tendsto (fun c : ℝ ↦ 1 + vy ^ 2 / c ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hvy_c
    have hsqrt : Tendsto (fun c : ℝ ↦ Real.sqrt (1 + vy ^ 2 / c ^ 2)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hrad
    simp only [kapitzaGammaY_def]
    simpa using hsqrt.inv₀ one_ne_zero
  have hc2 : Tendsto (fun c : ℝ ↦ c ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  have hinv_c2 : Tendsto (fun c : ℝ ↦ (c ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hc2
  have harg : Tendsto (fun c : ℝ ↦ 2 * kapitzaGamma c vx vy * ω * t) atTop
      (𝓝 (2 * 1 * ω * t)) :=
    (((tendsto_const_nhds (x := (2 : ℝ))).mul hΓ).mul
      (tendsto_const_nhds (x := ω))).mul (tendsto_const_nhds (x := t))
  have hcos : Tendsto (fun c : ℝ ↦ Real.cos (2 * kapitzaGamma c vx vy * ω * t)) atTop
      (𝓝 (Real.cos (2 * ω * t))) := by
    simpa [Function.comp_def, one_mul] using (Real.continuous_cos.tendsto (2 * 1 * ω * t)).comp harg
  have hsin : Tendsto (fun c : ℝ ↦ Real.sin (2 * kapitzaGamma c vx vy * ω * t)) atTop
      (𝓝 (Real.sin (2 * ω * t))) := by
    simpa [Function.comp_def, one_mul] using (Real.continuous_sin.tendsto (2 * 1 * ω * t)).comp harg
  have hterm1 : Tendsto (fun c : ℝ ↦ vx * vy / (kapitzaGamma c vx vy * c ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ ↦ (vx * vy) * (kapitzaGamma c vx vy)⁻¹ * (c ^ 2)⁻¹) atTop
        (𝓝 ((vx * vy) * (1 : ℝ)⁻¹ * 0)) :=
      ((tendsto_const_nhds (x := vx * vy)).mul (hΓ.inv₀ one_ne_zero)).mul hinv_c2
    rw [mul_zero] at h1
    refine h1.congr fun c ↦ ?_
    ring
  have hterm2 : Tendsto (fun c : ℝ ↦ 1 / (kapitzaGamma c vx vy * kapitzaGammaX c vx ^ 2)) atTop
      (𝓝 1) := by
    have hden : Tendsto (fun c : ℝ ↦ kapitzaGamma c vx vy * kapitzaGammaX c vx ^ 2) atTop
        (𝓝 (1 * 1 ^ 2)) := hΓ.mul (hΓx.pow 2)
    rw [one_pow, mul_one] at hden
    simpa [one_div] using hden.inv₀ one_ne_zero
  have hterm3 : Tendsto (fun c : ℝ ↦ 1 / (kapitzaGamma c vx vy * kapitzaGammaY c vy ^ 2)) atTop
      (𝓝 1) := by
    have hden : Tendsto (fun c : ℝ ↦ kapitzaGamma c vx vy * kapitzaGammaY c vy ^ 2) atTop
        (𝓝 (1 * 1 ^ 2)) := hΓ.mul (hΓy.pow 2)
    rw [one_pow, mul_one] at hden
    simpa [one_div] using hden.inv₀ one_ne_zero
  have hA : Tendsto
      (fun c : ℝ ↦ -Real.cos (2 * kapitzaGamma c vx vy * ω * t) * y +
        Real.sin (2 * kapitzaGamma c vx vy * ω * t) * x)
      atTop (𝓝 (-Real.cos (2 * ω * t) * y + Real.sin (2 * ω * t) * x)) :=
    (hcos.neg.mul (tendsto_const_nhds (x := y))).add (hsin.mul (tendsto_const_nhds (x := x)))
  have hB : Tendsto
      (fun c : ℝ ↦ Real.cos (2 * kapitzaGamma c vx vy * ω * t) * x +
        Real.sin (2 * kapitzaGamma c vx vy * ω * t) * y)
      atTop (𝓝 (Real.cos (2 * ω * t) * x + Real.sin (2 * ω * t) * y)) :=
    (hcos.mul (tendsto_const_nhds (x := x))).add (hsin.mul (tendsto_const_nhds (x := y)))
  have hx_lim : Tendsto (fun c : ℝ ↦ relRotatingSaddleRhsX c Λ ω x y vx vy t) atTop
      (𝓝 (-Λ * (x * Real.cos (2 * ω * t) + y * Real.sin (2 * ω * t)))) := by
    have h := ((hterm1.mul (tendsto_const_nhds (x := Λ))).mul hA).sub
      ((hterm2.mul (tendsto_const_nhds (x := Λ))).mul hB)
    have h' : Tendsto (fun c : ℝ ↦ relRotatingSaddleRhsX c Λ ω x y vx vy t) atTop
        (𝓝 (0 * Λ * (-Real.cos (2 * ω * t) * y + Real.sin (2 * ω * t) * x) -
          1 * Λ * (Real.cos (2 * ω * t) * x + Real.sin (2 * ω * t) * y))) := h
    have heq : 0 * Λ * (-Real.cos (2 * ω * t) * y + Real.sin (2 * ω * t) * x) -
        1 * Λ * (Real.cos (2 * ω * t) * x + Real.sin (2 * ω * t) * y) =
        -Λ * (x * Real.cos (2 * ω * t) + y * Real.sin (2 * ω * t)) := by ring
    rwa [heq] at h'
  have hy_lim : Tendsto (fun c : ℝ ↦ relRotatingSaddleRhsY c Λ ω x y vx vy t) atTop
      (𝓝 (-Λ * (y * Real.cos (2 * ω * t) - x * Real.sin (2 * ω * t)))) := by
    have h := ((hterm1.mul (tendsto_const_nhds (x := Λ))).mul hB).add
      ((hterm3.mul (tendsto_const_nhds (x := Λ))).mul hA)
    have h' : Tendsto (fun c : ℝ ↦ relRotatingSaddleRhsY c Λ ω x y vx vy t) atTop
        (𝓝 (0 * Λ * (Real.cos (2 * ω * t) * x + Real.sin (2 * ω * t) * y) +
          1 * Λ * (-Real.cos (2 * ω * t) * y + Real.sin (2 * ω * t) * x))) := h
    have heq : 0 * Λ * (Real.cos (2 * ω * t) * x + Real.sin (2 * ω * t) * y) +
        1 * Λ * (-Real.cos (2 * ω * t) * y + Real.sin (2 * ω * t) * x) =
        -Λ * (y * Real.cos (2 * ω * t) - x * Real.sin (2 * ω * t)) := by ring
    rwa [heq] at h'
  exact hx_lim.prodMk_nhds hy_lim

/-- Non-vacuity witness: the equilibrium `(0, 0)` solves `IsRelativisticRotatingSaddleSolution`
for every `c > 0`, `Λ`, and `ω`. -/
theorem relativisticRotatingSaddle_zero_witness {c : ℝ} (hc : 0 < c) (Λ ω : ℝ) :
    IsRelativisticRotatingSaddleSolution c Λ ω (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨contDiff_const, contDiff_const, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [IsSubluminalKapitzaVel_iff]
    simp [hc]
  · simp [relRotatingSaddleRhsX, relRotatingSaddleRhsY]

/-! ### 2. Relativistic Monkey Saddle and Rotating Monkey Saddle (Subsection 3.2) -/

/-- Relativistic generalized Kapitza equations for the cubic monkey saddle potential
(Section 3.2, Eqs. (3.16)–(3.17)). -/
def IsRelativisticMonkeySaddleSolution (c k1 k2 : ℝ) (x y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧
    (∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) ∧
    (∀ t : ℝ,
      let Γ := kapitzaGamma c (deriv x t) (deriv y t)
      let Γx := kapitzaGammaX c (deriv x t)
      let Γy := kapitzaGammaY c (deriv y t)
      deriv (deriv x) t =
        (deriv x t * deriv y t / (Γ * c ^ 2)) *
            (-2 * k1 * x t * y t + k2 * (x t ^ 2 - y t ^ 2)) -
          (1 / (Γ * Γx ^ 2)) * (k1 * (x t ^ 2 - y t ^ 2) + 2 * k2 * x t * y t) ∧
      deriv (deriv y) t =
        (deriv x t * deriv y t / (Γ * c ^ 2)) *
            (k1 * (x t ^ 2 - y t ^ 2) + 2 * k2 * x t * y t) +
          (1 / (Γ * Γy ^ 2)) * (-2 * k1 * x t * y t + k2 * (x t ^ 2 - y t ^ 2)))

/-- Exact Euler–Lagrange derivation of the relativistic monkey saddle equations
(Eqs. (3.16)–(3.17)) from `L = -c^2 / Γ - monkeySaddlePotential k1 k2 x y`. -/
theorem eulerLagrange_relativisticMonkeySaddle_iff {c k1 k2 : ℝ} {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hsub : ∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) :
    (∀ t : ℝ,
      deriv (fun s ↦ deriv (fun u ↦ relativisticPotentialLagrangian
          (fun p : ℝ × ℝ ↦ monkeySaddlePotential k1 k2 p.1 p.2) c (x s) (y s) u (deriv y s))
        (deriv x s)) t =
      deriv (fun q ↦ relativisticPotentialLagrangian
          (fun p : ℝ × ℝ ↦ monkeySaddlePotential k1 k2 p.1 p.2) c q (y t) (deriv x t) (deriv y t))
        (x t) ∧
      deriv (fun s ↦ deriv (fun v ↦ relativisticPotentialLagrangian
          (fun p : ℝ × ℝ ↦ monkeySaddlePotential k1 k2 p.1 p.2) c (x s) (y s) (deriv x s) v)
        (deriv y s)) t =
      deriv (fun q ↦ relativisticPotentialLagrangian
          (fun p : ℝ × ℝ ↦ monkeySaddlePotential k1 k2 p.1 p.2) c (x t) q (deriv x t) (deriv y t))
        (y t)) ↔
    (∀ t : ℝ,
      let Γ := kapitzaGamma c (deriv x t) (deriv y t)
      let Γx := kapitzaGammaX c (deriv x t)
      let Γy := kapitzaGammaY c (deriv y t)
      deriv (deriv x) t =
        (deriv x t * deriv y t / (Γ * c ^ 2)) *
            (-2 * k1 * x t * y t + k2 * (x t ^ 2 - y t ^ 2)) -
          (1 / (Γ * Γx ^ 2)) * (k1 * (x t ^ 2 - y t ^ 2) + 2 * k2 * x t * y t) ∧
      deriv (deriv y) t =
        (deriv x t * deriv y t / (Γ * c ^ 2)) *
            (k1 * (x t ^ 2 - y t ^ 2) + 2 * k2 * x t * y t) +
          (1 / (Γ * Γy ^ 2)) * (-2 * k1 * x t * y t + k2 * (x t ^ 2 - y t ^ 2))) := by
  have hUx : ∀ t : ℝ,
      DifferentiableAt ℝ (fun u ↦ monkeySaddlePotential k1 k2 u (y t)) (x t) := by
    intro t
    simp only [monkeySaddlePotential_def, monkeySaddleRe_def, monkeySaddleIm_def]
    fun_prop
  have hUy : ∀ t : ℝ,
      DifferentiableAt ℝ (fun v ↦ monkeySaddlePotential k1 k2 (x t) v) (y t) := by
    intro t
    simp only [monkeySaddlePotential_def, monkeySaddleRe_def, monkeySaddleIm_def]
    fun_prop
  rw [eulerLagrange_relativisticPotential_iff
    (fun p : ℝ × ℝ ↦ monkeySaddlePotential k1 k2 p.1 p.2) hx hy hsub hUx hUy]
  refine forall_congr' fun t ↦ ?_
  rw [partialFst_monkeySaddlePotential, partialSnd_monkeySaddlePotential]

/-- Relativistic rotating monkey saddle equations (Section 3.2, lines 485–486), obtained by
substituting `k1 = Λ * α1 * cos(2 * Γ * ω * t)` and `k2 = Λ * α2 * sin(2 * Γ * ω * t)` into
Eqs. (3.16)–(3.17). -/
def IsRelativisticRotatingMonkeySaddleSolution (c Λ ω α1 α2 : ℝ) (x y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧
    (∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) ∧
    (∀ t : ℝ,
      let Γ := kapitzaGamma c (deriv x t) (deriv y t)
      let Γx := kapitzaGammaX c (deriv x t)
      let Γy := kapitzaGammaY c (deriv y t)
      let k1 := Λ * α1 * Real.cos (2 * Γ * ω * t)
      let k2 := Λ * α2 * Real.sin (2 * Γ * ω * t)
      deriv (deriv x) t =
        (deriv x t * deriv y t / (Γ * c ^ 2)) *
            (-2 * k1 * x t * y t + k2 * (x t ^ 2 - y t ^ 2)) -
          (1 / (Γ * Γx ^ 2)) * (k1 * (x t ^ 2 - y t ^ 2) + 2 * k2 * x t * y t) ∧
      deriv (deriv y) t =
        (deriv x t * deriv y t / (Γ * c ^ 2)) *
            (k1 * (x t ^ 2 - y t ^ 2) + 2 * k2 * x t * y t) +
          (1 / (Γ * Γy ^ 2)) * (-2 * k1 * x t * y t + k2 * (x t ^ 2 - y t ^ 2)))

/-- Non-vacuity witness for `IsRelativisticRotatingMonkeySaddleSolution` at `(0, 0)`. -/
theorem relativisticRotatingMonkeySaddle_zero_witness {c : ℝ} (hc : 0 < c) (Λ ω α1 α2 : ℝ) :
    IsRelativisticRotatingMonkeySaddleSolution c Λ ω α1 α2 (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨contDiff_const, contDiff_const, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [IsSubluminalKapitzaVel_iff]
    simp [hc]
  · simp

/-! ### 3. Flapping and Spinning Relativistic Saddle Potential and Trap (Subsection 3.3) -/

/-- Nonlinear flapping quadrupole potential (Section 3.3, line 492):
`U(x, y, t) = A_RF * cos(ω * t) * g((1 / 2) * (x^2 - y^2))`. -/
def nonlinearFlappingPotential (A_RF ω : ℝ) (g : ℝ → ℝ) (x y t : ℝ) : ℝ :=
  A_RF * Real.cos (ω * t) * g ((1 / 2 : ℝ) * (x ^ 2 - y ^ 2))

/-- First spatial partial derivative of `nonlinearFlappingPotential` via the chain rule:
`∂_x U(x, y, t) = A_RF * cos(ω * t) * x * deriv g ((1 / 2) * (x^2 - y^2))`. -/
theorem partialFst_nonlinearFlappingPotential {g : ℝ → ℝ} {A_RF ω x y t : ℝ}
    (hg : DifferentiableAt ℝ g ((1 / 2 : ℝ) * (x ^ 2 - y ^ 2))) :
    partialFst (fun p : ℝ × ℝ ↦ nonlinearFlappingPotential A_RF ω g p.1 p.2 t) (x, y) =
      A_RF * Real.cos (ω * t) * x * deriv g ((1 / 2 : ℝ) * (x ^ 2 - y ^ 2)) := by
  have hinner : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (u ^ 2 - y ^ 2)) x x := by
    have hd := (((hasDerivAt_pow 2 x).sub_const (y ^ 2)).const_mul (1 / 2 : ℝ))
    refine (hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq rfl)).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hcomp : HasDerivAt (fun u ↦ g ((1 / 2 : ℝ) * (u ^ 2 - y ^ 2)))
      (deriv g ((1 / 2 : ℝ) * (x ^ 2 - y ^ 2)) * x) x :=
    hg.hasDerivAt.comp x hinner
  have hfull : HasDerivAt (fun u ↦ nonlinearFlappingPotential A_RF ω g u y t)
      (A_RF * Real.cos (ω * t) * x * deriv g ((1 / 2 : ℝ) * (x ^ 2 - y ^ 2))) x := by
    refine ((hcomp.const_mul (A_RF * Real.cos (ω * t))).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq rfl)).congr_deriv ?_
    ring
  rw [partialFst_def, hfull.deriv]

/-- Second spatial partial derivative of `nonlinearFlappingPotential` via the chain rule:
`∂_y U(x, y, t) = -A_RF * cos(ω * t) * y * deriv g ((1 / 2) * (x^2 - y^2))`. -/
theorem partialSnd_nonlinearFlappingPotential {g : ℝ → ℝ} {A_RF ω x y t : ℝ}
    (hg : DifferentiableAt ℝ g ((1 / 2 : ℝ) * (x ^ 2 - y ^ 2))) :
    partialSnd (fun p : ℝ × ℝ ↦ nonlinearFlappingPotential A_RF ω g p.1 p.2 t) (x, y) =
      -A_RF * Real.cos (ω * t) * y * deriv g ((1 / 2 : ℝ) * (x ^ 2 - y ^ 2)) := by
  have hinner : HasDerivAt (fun v ↦ (1 / 2 : ℝ) * (x ^ 2 - v ^ 2)) (-y) y := by
    have hd := (((hasDerivAt_pow 2 y).const_sub (x ^ 2)).const_mul (1 / 2 : ℝ))
    refine (hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq rfl)).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hcomp : HasDerivAt (fun v ↦ g ((1 / 2 : ℝ) * (x ^ 2 - v ^ 2)))
      (deriv g ((1 / 2 : ℝ) * (x ^ 2 - y ^ 2)) * (-y)) y :=
    hg.hasDerivAt.comp y hinner
  have hfull : HasDerivAt (fun v ↦ nonlinearFlappingPotential A_RF ω g x v t)
      (-A_RF * Real.cos (ω * t) * y * deriv g ((1 / 2 : ℝ) * (x ^ 2 - y ^ 2))) y := by
    refine ((hcomp.const_mul (A_RF * Real.cos (ω * t))).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq rfl)).congr_deriv ?_
    ring
  rw [partialSnd_def, hfull.deriv]

/-- Linear Mathieu equation specialization (Section 3.3, line 538): when `g = id`, Newton's
equations `x'' = -∂_x U` and `y'' = -∂_y U` specialize to the decoupled Mathieu equations
`x'' + A_RF * cos(ω * t) * x = 0` and `y'' - A_RF * cos(ω * t) * y = 0`. -/
theorem mathieuSpecialization_flapping (A_RF ω x y t : ℝ) :
    -partialFst (fun p : ℝ × ℝ ↦ nonlinearFlappingPotential A_RF ω id p.1 p.2 t) (x, y) =
      -A_RF * Real.cos (ω * t) * x ∧
    -partialSnd (fun p : ℝ × ℝ ↦ nonlinearFlappingPotential A_RF ω id p.1 p.2 t) (x, y) =
      A_RF * Real.cos (ω * t) * y := by
  rw [partialFst_nonlinearFlappingPotential differentiableAt_id,
    partialSnd_nonlinearFlappingPotential differentiableAt_id]
  simp only [deriv_id]
  constructor <;> ring

/-- Generalized flapping and spinning saddle potential (Section 3.3, Eq. (3.20)):
`\hat{U}(x, y, t) = A * (g(x^2 - y^2) * cos(2 * ω * t) + 2 * f(x * y) * sin(2 * ω * t))`. -/
def generalizedFlappingPotential (A ω : ℝ) (g f : ℝ → ℝ) (x y t : ℝ) : ℝ :=
  A * (g (x ^ 2 - y ^ 2) * Real.cos (2 * ω * t) + 2 * f (x * y) * Real.sin (2 * ω * t))

/-- Relativistic flapping-and-spinning Lagrangian (Section 3.3, Eq. (3.21)):
`L_{relflap} = -c^2 / Γ - \hat{U}(x, y, t)`. -/
def relativisticFlappingLagrangian (c A ω : ℝ) (g f : ℝ → ℝ) (x y vx vy t : ℝ) : ℝ :=
  -c ^ 2 / kapitzaGamma c vx vy - generalizedFlappingPotential A ω g f x y t

/-- When `g = id`, `f = id`, and `Λ = 2 * A`, `generalizedFlappingPotential` reduces to the
rotating saddle potential `rotatedSaddlePotential Λ ω x y t`. -/
theorem generalizedFlappingPotential_id_eq_rotatedSaddle (A ω x y t : ℝ) :
    generalizedFlappingPotential A ω id id x y t = rotatedSaddlePotential (2 * A) ω x y t := by
  unfold generalizedFlappingPotential
  rw [rotatedSaddlePotential_eq_trig]
  change A * ((x ^ 2 - y ^ 2) * Real.cos (2 * ω * t) + 2 * (x * y) * Real.sin (2 * ω * t)) = _
  ring_nf

/-- Polynomial profile `g(u) = 1 + β1 * u + β2 * u^2` used in Section 3.3, Figure 3 (line 533). -/
def flappingPolyProfileG (β1 β2 u : ℝ) : ℝ :=
  1 + β1 * u + β2 * u ^ 2

/-- Polynomial profile `f(v) = 1 + β3 * v + β4 * v^2` used in Section 3.3, Figure 3 (line 533). -/
def flappingPolyProfileF (β3 β4 v : ℝ) : ℝ :=
  1 + β3 * v + β4 * v ^ 2

/-- Exact derivative `deriv (flappingPolyProfileG β1 β2) u = β1 + 2 * β2 * u`. -/
theorem deriv_flappingPolyProfileG (β1 β2 u : ℝ) :
    deriv (flappingPolyProfileG β1 β2) u = β1 + 2 * β2 * u := by
  have hd : HasDerivAt (flappingPolyProfileG β1 β2) (β1 + 2 * β2 * u) u := by
    have h := (((hasDerivAt_id u).const_mul β1).const_add (1 : ℝ)).add
      ((hasDerivAt_pow 2 u).const_mul β2)
    refine (h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun x ↦ ?_))).congr_deriv ?_
    · unfold flappingPolyProfileG
      dsimp only [Pi.add_apply, id]
    · simp only [Nat.add_one_sub_one, pow_one]
      ring
  exact hd.deriv

/-- Exact derivative `deriv (flappingPolyProfileF β3 β4) v = β3 + 2 * β4 * v`. -/
theorem deriv_flappingPolyProfileF (β3 β4 v : ℝ) :
    deriv (flappingPolyProfileF β3 β4) v = β3 + 2 * β4 * v := by
  have hd : HasDerivAt (flappingPolyProfileF β3 β4) (β3 + 2 * β4 * v) v := by
    have h := (((hasDerivAt_id v).const_mul β3).const_add (1 : ℝ)).add
      ((hasDerivAt_pow 2 v).const_mul β4)
    refine (h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun x ↦ ?_))).congr_deriv ?_
    · unfold flappingPolyProfileF
      dsimp only [Pi.add_apply, id]
    · simp only [Nat.add_one_sub_one, pow_one]
      ring
  exact hd.deriv

/-- Coupled relativistic flapping-and-spinning saddle equations with consistent coupling `Λ = 2A`
on both the velocity-metric and restoring-force terms (Section 3.3, Eqs. (3.22)–(3.23)). -/
def IsRelativisticFlappingSaddleSolution (c Λ ω : ℝ) (g f : ℝ → ℝ) (x y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧
    (∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) ∧
    (∀ t : ℝ,
      let Γ := kapitzaGamma c (deriv x t) (deriv y t)
      let Γx := kapitzaGammaX c (deriv x t)
      let Γy := kapitzaGammaY c (deriv y t)
      let dg := deriv g (x t ^ 2 - y t ^ 2)
      let df := deriv f (x t * y t)
      let cs := Real.cos (2 * Γ * ω * t)
      let sn := Real.sin (2 * Γ * ω * t)
      deriv (deriv x) t =
        (deriv x t * deriv y t / (Γ * c ^ 2)) * Λ * (-y t * dg * cs + x t * df * sn) -
          (1 / (Γ * Γx ^ 2)) * Λ * (x t * dg * cs + y t * df * sn) ∧
      deriv (deriv y) t =
        (deriv x t * deriv y t / (Γ * c ^ 2)) * Λ * (x t * dg * cs + y t * df * sn) +
          (1 / (Γ * Γy ^ 2)) * Λ * (-y t * dg * cs + x t * df * sn))

/-- Literal printed form of Eqs. (3.22)–(3.23) in Section 3.3,
where `Λ` multiplies the first bracket and is omitted from the second bracket. -/
def IsRelativisticFlappingSaddlePrintedSolution (c Λ ω : ℝ) (g f : ℝ → ℝ) (x y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧
    (∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) ∧
    (∀ t : ℝ,
      let Γ := kapitzaGamma c (deriv x t) (deriv y t)
      let Γx := kapitzaGammaX c (deriv x t)
      let Γy := kapitzaGammaY c (deriv y t)
      let dg := deriv g (x t ^ 2 - y t ^ 2)
      let df := deriv f (x t * y t)
      let cs := Real.cos (2 * Γ * ω * t)
      let sn := Real.sin (2 * Γ * ω * t)
      deriv (deriv x) t =
        (deriv x t * deriv y t / (Γ * c ^ 2)) * Λ * (-y t * dg * cs + x t * df * sn) -
          (1 / (Γ * Γx ^ 2)) * (x t * dg * cs + y t * df * sn) ∧
      deriv (deriv y) t =
        (deriv x t * deriv y t / (Γ * c ^ 2)) * Λ * (x t * dg * cs + y t * df * sn) +
          (1 / (Γ * Γy ^ 2)) * (-y t * dg * cs + x t * df * sn))

/-- For the linear profiles `g = id` and `f = id`, `IsRelativisticFlappingSaddleSolution`
coincides identically with `IsRelativisticRotatingSaddleSolution`. -/
theorem isRelativisticFlappingSaddleSolution_id_iff (c Λ ω : ℝ) (x y : ℝ → ℝ) :
    IsRelativisticFlappingSaddleSolution c Λ ω id id x y ↔
      IsRelativisticRotatingSaddleSolution c Λ ω x y := by
  unfold IsRelativisticFlappingSaddleSolution IsRelativisticRotatingSaddleSolution
    relRotatingSaddleRhsX relRotatingSaddleRhsY
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun t ↦ ?_
  dsimp only
  simp only [deriv_id]
  constructor <;> rintro ⟨hx, hy⟩ <;> refine ⟨?_, ?_⟩ <;> linarith

/-- Dimensionless time rescaling `τ = ω * t` (`x(t) = x̃(ω * t)`): for `C^2` functions and
`ω ≠ 0`, `deriv (deriv x) t = ω ^ 2 * deriv (deriv x̃) (ω * t)`. -/
theorem timeRescale_second_deriv {xtilde : ℝ → ℝ} (hx : ContDiff ℝ 2 xtilde) (ω t : ℝ) :
    deriv (deriv (fun s ↦ xtilde (ω * s))) t = ω ^ 2 * deriv (deriv xtilde) (ω * t) := by
  have h1 : Differentiable ℝ xtilde := hx.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hd1 : (fun s ↦ deriv (fun u ↦ xtilde (ω * u)) s) =
      (fun s ↦ deriv xtilde (ω * s) * ω) := by
    ext s
    have hlin : HasDerivAt (fun u ↦ ω * u) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    exact ((h1 (ω * s)).hasDerivAt.comp s hlin).deriv
  have h2 : Differentiable ℝ (deriv xtilde) :=
    (hx.deriv' (n := 1)).differentiable one_ne_zero
  have hlin2 : HasDerivAt (fun u ↦ ω * u) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hd2 : HasDerivAt (fun s ↦ deriv xtilde (ω * s) * ω)
      ((deriv (deriv xtilde) (ω * t) * ω) * ω) t :=
    ((h2 (ω * t)).hasDerivAt.comp t hlin2).mul_const ω
  calc
    deriv (deriv (fun s ↦ xtilde (ω * s))) t
        = deriv (fun s ↦ deriv xtilde (ω * s) * ω) t := congrArg (fun f ↦ deriv f t) hd1
    _ = (deriv (deriv xtilde) (ω * t) * ω) * ω := hd2.deriv
    _ = ω ^ 2 * deriv (deriv xtilde) (ω * t) := by ring

/-- Dimensionless time rescaling theorem (Section 3.3, lines 561–578): writing `x(t) = x̃(ω * t)`
and `y(t) = ỹ(ω * t)` with `τ = ω * t` (`ω ≠ 0`), `(x, y)` satisfies the relativistic
flapping-and-spinning equations iff `(x̃, ỹ)` satisfies the `τ`-rescaled system where the
`ω^2` factor cancels in the velocity-metric term and enters as `1 / ω^2` in the restoring term. -/
theorem isRelativisticFlappingSaddleSolution_timeRescale_iff {c Λ ω : ℝ} (hω : ω ≠ 0)
    {g f : ℝ → ℝ} {xtilde ytilde : ℝ → ℝ}
    (hx : ContDiff ℝ 2 xtilde) (hy : ContDiff ℝ 2 ytilde) :
    IsRelativisticFlappingSaddleSolution c Λ ω g f
        (fun t ↦ xtilde (ω * t)) (fun t ↦ ytilde (ω * t)) ↔
      (∀ t : ℝ, IsSubluminalKapitzaVel c (ω * deriv xtilde (ω * t)) (ω * deriv ytilde (ω * t))) ∧
      (∀ t : ℝ,
        let τ := ω * t
        let vx := ω * deriv xtilde τ
        let vy := ω * deriv ytilde τ
        let Γ := kapitzaGamma c vx vy
        let Γx := kapitzaGammaX c vx
        let Γy := kapitzaGammaY c vy
        let dg := deriv g (xtilde τ ^ 2 - ytilde τ ^ 2)
        let df := deriv f (xtilde τ * ytilde τ)
        let cs := Real.cos (2 * Γ * ω * t)
        let sn := Real.sin (2 * Γ * ω * t)
        deriv (deriv xtilde) τ =
          (deriv xtilde τ * deriv ytilde τ / (Γ * c ^ 2)) * Λ *
              (-ytilde τ * dg * cs + xtilde τ * df * sn) -
            (1 / (ω ^ 2 * Γ * Γx ^ 2)) * Λ * (xtilde τ * dg * cs + ytilde τ * df * sn) ∧
        deriv (deriv ytilde) τ =
          (deriv xtilde τ * deriv ytilde τ / (Γ * c ^ 2)) * Λ *
              (xtilde τ * dg * cs + ytilde τ * df * sn) +
            (1 / (ω ^ 2 * Γ * Γy ^ 2)) * Λ * (-ytilde τ * dg * cs + xtilde τ * df * sn)) := by
  have hx1 : Differentiable ℝ xtilde := hx.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hy1 : Differentiable ℝ ytilde := hy.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hdx : ∀ t : ℝ, deriv (fun s ↦ xtilde (ω * s)) t = ω * deriv xtilde (ω * t) := by
    intro t
    have hlin : HasDerivAt (fun u ↦ ω * u) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    exact (((hx1 (ω * t)).hasDerivAt.comp t hlin).deriv).trans (by ring)
  have hdy : ∀ t : ℝ, deriv (fun s ↦ ytilde (ω * s)) t = ω * deriv ytilde (ω * t) := by
    intro t
    have hlin : HasDerivAt (fun u ↦ ω * u) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    exact (((hy1 (ω * t)).hasDerivAt.comp t hlin).deriv).trans (by ring)
  have hcx : ContDiff ℝ 2 (fun t ↦ xtilde (ω * t)) :=
    hx.comp (contDiff_const.mul contDiff_id)
  have hcy : ContDiff ℝ 2 (fun t ↦ ytilde (ω * t)) :=
    hy.comp (contDiff_const.mul contDiff_id)
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  unfold IsRelativisticFlappingSaddleSolution
  simp only [hcx, hcy, true_and, hdx, hdy, timeRescale_second_deriv hx, timeRescale_second_deriv hy]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  constructor
  · rintro ⟨heq1, heq2⟩
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (fun z ↦ z / ω ^ 2) heq1
      rw [mul_div_cancel_left₀ _ hω2] at h1
      rw [h1]
      field_simp [hω]
    · have h2 := congrArg (fun z ↦ z / ω ^ 2) heq2
      rw [mul_div_cancel_left₀ _ hω2] at h2
      rw [h2]
      field_simp [hω]
  · rintro ⟨heq1, heq2⟩
    refine ⟨?_, ?_⟩
    · rw [heq1]
      field_simp [hω]
    · rw [heq2]
      field_simp [hω]

end

end Papers.arxiv_2110_09853
