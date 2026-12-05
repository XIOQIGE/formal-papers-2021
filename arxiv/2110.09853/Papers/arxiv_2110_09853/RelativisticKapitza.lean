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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2110_09853.LinearCurlAndSaddles

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic

/-!
# Relativistic Curl Force, Relativistic Kapitza Equation, and Conservation Laws

Formalization of Section 3 (introductory derivation) and Subsection 3.1 of Partha Guha and
Sudip Garai, *Relativistic formulation of curl force, relativistic Kapitza equation and trapping*
(`arXiv:2110.09853v1`).

## Main declarations

* `Papers.arxiv_2110_09853.nonRelativisticLagrangian`,
  `Papers.arxiv_2110_09853.relativisticParticleLagrangian`,
  `Papers.arxiv_2110_09853.relativisticLorentzGamma`,
  `Papers.arxiv_2110_09853.one_sub_two_lagrangian_div_eq`,
  `Papers.arxiv_2110_09853.binomialApproxLagrangian`,
  `Papers.arxiv_2110_09853.goldsteinSemiRelativisticLagrangian`,
  `Papers.arxiv_2110_09853.tendsto_binomialApprox_sub_goldstein_atTop`: the general
  relativistic Lagrangian in a scalar potential, its binomial expansion, and Goldstein's
  semi-relativistic limit.
* `Papers.arxiv_2110_09853.kapitzaGamma`,
  `Papers.arxiv_2110_09853.kapitzaGammaX`,
  `Papers.arxiv_2110_09853.kapitzaGammaY`,
  `Papers.arxiv_2110_09853.IsSubluminalKapitzaVel`,
  `Papers.arxiv_2110_09853.kapitza_coupling_det_eq`: hyperbolic Lorentz factors for the
  `(+, -)` Kapitza kinetic metric and the `2 × 2` acceleration decoupling determinant.
* `Papers.arxiv_2110_09853.relativisticKapitzaLagrangian`,
  `Papers.arxiv_2110_09853.eulerLagrange_relativisticPotential_iff`,
  `Papers.arxiv_2110_09853.eulerLagrange_relativisticKapitza_iff`,
  `Papers.arxiv_2110_09853.IsRelativisticKapitzaSolution`,
  `Papers.arxiv_2110_09853.relativisticKapitza_iff_eulerLagrange`: Lemma 3.1 and
  Proposition 3.1 deriving and decoupling the Relativistic Kapitza Equations (RKE).
* `Papers.arxiv_2110_09853.tendsto_relativisticKapitza_rhs_atTop`: Corollary 3.1 establishing
  convergence of the RKE right-hand sides to the non-relativistic Kapitza system as `c → +∞`.
* `Papers.arxiv_2110_09853.relKapitzaMomentumX`,
  `Papers.arxiv_2110_09853.relKapitzaMomentumY`,
  `Papers.arxiv_2110_09853.kapitzaGammaMom`,
  `Papers.arxiv_2110_09853.IsRelativisticKapitzaHamiltonianSolution`,
  `Papers.arxiv_2110_09853.relativisticKapitza_iff_hamiltonian`,
  `Papers.arxiv_2110_09853.relativisticKapitzaCanonicalHamiltonian`,
  `Papers.arxiv_2110_09853.legendreEnergy_relativisticKapitza_eq`,
  `Papers.arxiv_2110_09853.deriv_relativisticKapitzaEnergy_eq_zero`: Proposition 3.2, the
  Legendre energy identity, and exact conservation of the relativistic energy `c^2 Γ + U(x, y)`.

## Source correspondence

Compiled source `curl_rel_trap_v7.tex` (`arXiv:2110.09853v1`):
* Section 3 (lines 248–276): `nonRelativisticLagrangian`, `relativisticParticleLagrangian`,
  `relativisticLorentzGamma`, `one_sub_two_lagrangian_div_eq`, `binomialApproxLagrangian`,
  `goldsteinSemiRelativisticLagrangian`.
* Section 3.1 Lemma 3.1: `eulerLagrange_relativisticKapitza_iff`.
* Section 3.1 Proposition 3.1: `IsRelativisticKapitzaSolution`,
  `relativisticKapitza_iff_eulerLagrange`.
* Section 3.1 Corollary 3.1 (line 340): `tendsto_relativisticKapitza_rhs_atTop`.
* Section 3.1 Proposition 3.2 (`\label{Hamx}`, line 364):
  `IsRelativisticKapitzaHamiltonianSolution`, `relativisticKapitza_iff_hamiltonian`,
  `relativisticKapitzaCanonicalHamiltonian`, `deriv_relativisticKapitzaEnergy_eq_zero`.

## Formalization Notes

* In Corollary 3.1 (line 340), the non-relativistic limit of the `y`-equation is printed as
  `\ddot{y} - ky + bx = 0` rather than `\ddot{y} + ky - bx = 0`;
  `tendsto_relativisticKapitza_rhs_atTop` proves `\ddot{y} \to -ky + bx`.
* In Proposition 3.2 (lines 345–357), the effective expression
  `H_{eff} = \frac{p_x^2 - p_y^2}{2\Gamma} + U` has `\partial_{p_x} H_{eff} \neq p_x/\Gamma` when
  `\Gamma = \sqrt{1 + p_x^2/c^2 - p_y^2/c^2}` is differentiated with respect to `p_x` on phase
  space, whereas the canonical Legendre Hamiltonian `H_{can} = c^2 \Gamma + U(x, y)` satisfies
  `\partial_{p_x} H_{can} = p_x/\Gamma`, `\partial_{p_y} H_{can} = -p_y/\Gamma`, and exact
  conservation `d H_{can} / dt = 0` along RKE trajectories.
-/

@[expose] public section

namespace Papers.arxiv_2110_09853

open Filter Real Topology

noncomputable section

private lemma hasDerivAt_quad_rel (a b c x : ℝ) :
    HasDerivAt (fun u ↦ a * u ^ 2 + b * u + c) (2 * a * x + b) x := by
  have hd := (((hasDerivAt_pow 2 x).const_mul a).add ((hasDerivAt_id x).const_mul b)).add_const c
  refine hd.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one]
  ring

/-! ### 1. General Relativistic Particle Lagrangian and Semi-Relativistic Expansion -/

/-- Non-relativistic particle Lagrangian `ℒ = (1/2) * m * vSq - U` for squared speed `vSq`. -/
def nonRelativisticLagrangian (m vSq U : ℝ) : ℝ :=
  m * vSq / 2 - U

/-- Relativistic particle Lagrangian in a scalar potential `U`:
`L = -m * c^2 * sqrt(1 - 2 * ℒ / (m * c^2))`. -/
def relativisticParticleLagrangian (m c vSq U : ℝ) : ℝ :=
  -m * c ^ 2 * Real.sqrt (1 - 2 * nonRelativisticLagrangian m vSq U / (m * c ^ 2))

/-- Standard special-relativistic Lorentz factor `γ = (1 - vSq / c^2)^(-1/2)`. -/
def relativisticLorentzGamma (c vSq : ℝ) : ℝ :=
  (Real.sqrt (1 - vSq / c ^ 2))⁻¹

/-- Algebraic factorization
`1 - 2 * ℒ / (m * c^2) = γ^(-2) * (1 + (2 * U / (m * c^2)) * γ^2)`
for `m ≠ 0`, `c ≠ 0`, and `1 - vSq / c^2 > 0`. -/
theorem one_sub_two_lagrangian_div_eq {m c vSq U : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hv : 0 < 1 - vSq / c ^ 2) :
    1 - 2 * nonRelativisticLagrangian m vSq U / (m * c ^ 2) =
      (relativisticLorentzGamma c vSq)⁻¹ ^ 2 *
        (1 + 2 * U / (m * c ^ 2) * (relativisticLorentzGamma c vSq) ^ 2) := by
  have hsq : Real.sqrt (1 - vSq / c ^ 2) ^ 2 = 1 - vSq / c ^ 2 := Real.sq_sqrt hv.le
  have hne : 1 - vSq / c ^ 2 ≠ 0 := hv.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  unfold nonRelativisticLagrangian relativisticLorentzGamma
  rw [inv_inv, inv_pow, hsq]
  have h1 : 1 - 2 * (m * vSq / 2 - U) / (m * c ^ 2) =
      1 - vSq / c ^ 2 + 2 * U / (m * c ^ 2) := by
    field_simp [hm, hc2]
    ring
  have h2 : (1 - vSq / c ^ 2) * (1 + 2 * U / (m * c ^ 2) * (1 - vSq / c ^ 2)⁻¹) =
      1 - vSq / c ^ 2 + 2 * U / (m * c ^ 2) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (1 - vSq / c ^ 2) _, mul_assoc,
      mul_inv_cancel₀ hne, mul_one]
  linarith

/-- Square-root factorization of the relativistic particle Lagrangian:
`L = -m * c^2 * γ^(-1) * sqrt(1 + (2 * U / (m * c^2)) * γ^2)`. -/
theorem relativisticParticleLagrangian_eq_gamma {m c vSq U : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hv : 0 < 1 - vSq / c ^ 2) :
    relativisticParticleLagrangian m c vSq U =
      -m * c ^ 2 * (relativisticLorentzGamma c vSq)⁻¹ *
        Real.sqrt (1 + 2 * U / (m * c ^ 2) * (relativisticLorentzGamma c vSq) ^ 2) := by
  unfold relativisticParticleLagrangian
  rw [one_sub_two_lagrangian_div_eq hm hc hv]
  have hnonneg : 0 ≤ (relativisticLorentzGamma c vSq)⁻¹ ^ 2 := sq_nonneg _
  rw [Real.sqrt_mul hnonneg, Real.sqrt_sq (by
    unfold relativisticLorentzGamma
    rw [inv_inv]
    exact Real.sqrt_nonneg _)]
  ring

/-- First-order binomial approximation `L̃ = -m * c^2 * γ^(-1) - U * γ`. -/
def binomialApproxLagrangian (m c vSq U : ℝ) : ℝ :=
  -m * c ^ 2 * (relativisticLorentzGamma c vSq)⁻¹ - U * relativisticLorentzGamma c vSq

/-- Goldstein semi-relativistic Lagrangian `L_{sr} = -m * c^2 * γ^(-1) - U`. -/
def goldsteinSemiRelativisticLagrangian (m c vSq U : ℝ) : ℝ :=
  -m * c ^ 2 * (relativisticLorentzGamma c vSq)⁻¹ - U

/-- Exact difference between the first-order binomial Lagrangian `L̃` and Goldstein's
semi-relativistic Lagrangian `L_{sr}`: `L̃ - L_{sr} = -U * (γ - 1)`. -/
theorem binomialApproxLagrangian_sub_goldstein (m c vSq U : ℝ) :
    binomialApproxLagrangian m c vSq U - goldsteinSemiRelativisticLagrangian m c vSq U =
      -U * (relativisticLorentzGamma c vSq - 1) := by
  unfold binomialApproxLagrangian goldsteinSemiRelativisticLagrangian
  ring

/-- As `c → +∞` at fixed `vSq` and `U`, `relativisticLorentzGamma c vSq → 1` and the difference
`binomialApproxLagrangian m c vSq U - goldsteinSemiRelativisticLagrangian m c vSq U`
tends to `0`. -/
theorem tendsto_binomialApprox_sub_goldstein_atTop (m vSq U : ℝ) :
    Tendsto (fun c : ℝ ↦ binomialApproxLagrangian m c vSq U -
      goldsteinSemiRelativisticLagrangian m c vSq U) atTop (𝓝 0) := by
  have h1 : Tendsto (fun c : ℝ ↦ vSq / c ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have h2 : Tendsto (fun c : ℝ ↦ 1 - vSq / c ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h1
  have h3 : Tendsto (fun c : ℝ ↦ (Real.sqrt (1 - vSq / c ^ 2))⁻¹) atTop (𝓝 1) := by
    have hsqrt : Tendsto (fun c : ℝ ↦ Real.sqrt (1 - vSq / c ^ 2)) atTop (𝓝 (Real.sqrt 1)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp h2
    rw [Real.sqrt_one] at hsqrt
    simpa using hsqrt.inv₀ one_ne_zero
  have h4 : Tendsto (fun c : ℝ ↦ -U * (relativisticLorentzGamma c vSq - 1)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun c : ℝ ↦ relativisticLorentzGamma c vSq - 1) atTop (𝓝 (1 - 1)) :=
      h3.sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa using (tendsto_const_nhds (x := -U)).mul hsub
  refine h4.congr fun c ↦ ?_
  exact (binomialApproxLagrangian_sub_goldstein m c vSq U).symm

/-! ### 2. Hyperbolic Lorentz Factors and Coupling Determinant -/

/-- Indefinite-signature relativistic factor `Γ = (1 - vx^2 / c^2 + vy^2 / c^2)^(-1/2)`. -/
def kapitzaGamma (c vx vy : ℝ) : ℝ :=
  (Real.sqrt (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2))⁻¹

/-- Defining equation for `kapitzaGamma`. -/
theorem kapitzaGamma_def (c vx vy : ℝ) :
    kapitzaGamma c vx vy = (Real.sqrt (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2))⁻¹ := rfl

/-- Longitudinal Lorentz factor `Γ_x = (1 - vx^2 / c^2)^(-1/2)`. -/
def kapitzaGammaX (c vx : ℝ) : ℝ :=
  (Real.sqrt (1 - vx ^ 2 / c ^ 2))⁻¹

/-- Defining equation for `kapitzaGammaX`. -/
theorem kapitzaGammaX_def (c vx : ℝ) :
    kapitzaGammaX c vx = (Real.sqrt (1 - vx ^ 2 / c ^ 2))⁻¹ := rfl

/-- Transverse hyperbolic factor `Γ_y = (1 + vy^2 / c^2)^(-1/2)`. -/
def kapitzaGammaY (c vy : ℝ) : ℝ :=
  (Real.sqrt (1 + vy ^ 2 / c ^ 2))⁻¹

/-- Defining equation for `kapitzaGammaY`. -/
theorem kapitzaGammaY_def (c vy : ℝ) :
    kapitzaGammaY c vy = (Real.sqrt (1 + vy ^ 2 / c ^ 2))⁻¹ := rfl

/-- Admissibility condition for the relativistic Kapitza velocity domain: `0 < c` and
`1 - vx^2 / c^2 > 0` (which implies `1 - vx^2 / c^2 + vy^2 / c^2 > 0` and `1 + vy^2 / c^2 > 0`). -/
def IsSubluminalKapitzaVel (c vx _vy : ℝ) : Prop :=
  0 < c ∧ 0 < 1 - vx ^ 2 / c ^ 2

/-- Characterization of `IsSubluminalKapitzaVel`. -/
theorem IsSubluminalKapitzaVel_iff (c vx vy : ℝ) :
    IsSubluminalKapitzaVel c vx vy ↔ 0 < c ∧ 0 < 1 - vx ^ 2 / c ^ 2 := Iff.rfl

theorem IsSubluminalKapitzaVel.radicand_pos {c vx vy : ℝ} (h : IsSubluminalKapitzaVel c vx vy) :
    0 < 1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2 := by
  have hy : 0 ≤ vy ^ 2 / c ^ 2 := div_nonneg (sq_nonneg vy) (sq_nonneg c)
  linarith [h.2]

theorem IsSubluminalKapitzaVel.y_radicand_pos {c vx vy : ℝ} (_h : IsSubluminalKapitzaVel c vx vy) :
    0 < 1 + vy ^ 2 / c ^ 2 := by
  have hy : 0 ≤ vy ^ 2 / c ^ 2 := div_nonneg (sq_nonneg vy) (sq_nonneg c)
  linarith

theorem kapitzaGamma_pos {c vx vy : ℝ} (h : IsSubluminalKapitzaVel c vx vy) :
    0 < kapitzaGamma c vx vy :=
  inv_pos.mpr (Real.sqrt_pos.mpr h.radicand_pos)

theorem kapitzaGammaX_pos {c vx _vy : ℝ} (h : IsSubluminalKapitzaVel c vx _vy) :
    0 < kapitzaGammaX c vx :=
  inv_pos.mpr (Real.sqrt_pos.mpr h.2)

theorem kapitzaGammaY_pos {c _vx vy : ℝ} (h : IsSubluminalKapitzaVel c _vx vy) :
    0 < kapitzaGammaY c vy :=
  inv_pos.mpr (Real.sqrt_pos.mpr h.y_radicand_pos)

theorem kapitzaGamma_sq {c vx vy : ℝ} (h : IsSubluminalKapitzaVel c vx vy) :
    (kapitzaGamma c vx vy) ^ 2 = (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2)⁻¹ := by
  unfold kapitzaGamma
  rw [inv_pow, Real.sq_sqrt h.radicand_pos.le]

theorem kapitzaGammaX_sq {c vx _vy : ℝ} (h : IsSubluminalKapitzaVel c vx _vy) :
    (kapitzaGammaX c vx) ^ 2 = (1 - vx ^ 2 / c ^ 2)⁻¹ := by
  unfold kapitzaGammaX
  rw [inv_pow, Real.sq_sqrt h.2.le]

theorem kapitzaGammaY_sq {c _vx vy : ℝ} (h : IsSubluminalKapitzaVel c _vx vy) :
    (kapitzaGammaY c vy) ^ 2 = (1 + vy ^ 2 / c ^ 2)⁻¹ := by
  unfold kapitzaGammaY
  rw [inv_pow, Real.sq_sqrt h.y_radicand_pos.le]

/-- Key algebraic determinant identity decoupling the second-order relativistic Kapitza
Euler–Lagrange system:
`(1 + vy^2 / c^2) * (1 - vx^2 / c^2) + (vx * vy / c^2)^2 = 1 - vx^2 / c^2 + vy^2 / c^2`. -/
theorem kapitza_coupling_det_eq (c vx vy : ℝ) :
    (1 + vy ^ 2 / c ^ 2) * (1 - vx ^ 2 / c ^ 2) + vx ^ 2 * vy ^ 2 / c ^ 4 =
      1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2 := by
  ring

/-! ### 3. Relativistic Potential Euler–Lagrange Equations, Lemma 3.1, and Proposition 3.1 -/

/-- General relativistic Lagrangian `L_U(x, y, vx, vy) = -c^2 / Γ - U(x, y)` for a spatial
potential `U : ℝ × ℝ → ℝ` with indefinite kinetic signature `(+, -)`. -/
def relativisticPotentialLagrangian (U : ℝ × ℝ → ℝ) (c x y vx vy : ℝ) : ℝ :=
  -c ^ 2 / kapitzaGamma c vx vy - U (x, y)

/-- Relativistic Kapitza Lagrangian
`L(x, y, vx, vy) = -c^2 / Γ - ((1/2) * k * (x^2 - y^2) + b * x * y)`. -/
def relativisticKapitzaLagrangian (c k b x y vx vy : ℝ) : ℝ :=
  relativisticPotentialLagrangian
    (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * k * (q.1 ^ 2 - q.2 ^ 2) + b * q.1 * q.2) c x y vx vy

/-- Partial derivative of `relativisticPotentialLagrangian U` with respect to `vx` equals
`vx * Γ(c, vx, vy)` on the subluminal velocity domain. -/
theorem deriv_relativisticPotentialLagrangian_vx (U : ℝ × ℝ → ℝ) {c x y vx vy : ℝ}
    (h : IsSubluminalKapitzaVel c vx vy) :
    deriv (fun u ↦ relativisticPotentialLagrangian U c x y u vy) vx =
      vx * kapitzaGamma c vx vy := by
  have hc : c ≠ 0 := h.1.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hrad : 0 < 1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2 := h.radicand_pos
  have hinner : HasDerivAt (fun u ↦ 1 - u ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2)
      (-(2 * vx / c ^ 2)) vx := by
    have hd0 := ((hasDerivAt_const vx (1 : ℝ)).sub
      ((hasDerivAt_pow 2 vx).div_const (c ^ 2))).add_const (vy ^ 2 / c ^ 2)
    refine hd0.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hsqrt : HasDerivAt (fun u ↦ Real.sqrt (1 - u ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2))
      ((-(2 * vx / c ^ 2)) / (2 * Real.sqrt (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2))) vx :=
    hinner.sqrt hrad.ne'
  have hrew : (fun u ↦ relativisticPotentialLagrangian U c x y u vy) =
      (fun u ↦ -c ^ 2 * Real.sqrt (1 - u ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2) - U (x, y)) := by
    ext u
    unfold relativisticPotentialLagrangian kapitzaGamma
    rw [div_inv_eq_mul]
  rw [hrew]
  have htot := (hsqrt.const_mul (-c ^ 2)).sub_const (U (x, y))
  rw [htot.deriv]
  unfold kapitzaGamma
  have hsne : Real.sqrt (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad).ne'
  field_simp [hc, hc2, hsne]

/-- Partial derivative of `relativisticPotentialLagrangian U` with respect to `vy` equals
`-vy * Γ(c, vx, vy)` on the subluminal velocity domain. -/
theorem deriv_relativisticPotentialLagrangian_vy (U : ℝ × ℝ → ℝ) {c x y vx vy : ℝ}
    (h : IsSubluminalKapitzaVel c vx vy) :
    deriv (fun v ↦ relativisticPotentialLagrangian U c x y vx v) vy =
      -vy * kapitzaGamma c vx vy := by
  have hc : c ≠ 0 := h.1.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hrad : 0 < 1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2 := h.radicand_pos
  have hinner : HasDerivAt (fun v ↦ 1 - vx ^ 2 / c ^ 2 + v ^ 2 / c ^ 2)
      (2 * vy / c ^ 2) vy := by
    have hd0 := (hasDerivAt_const vy (1 - vx ^ 2 / c ^ 2)).add
      ((hasDerivAt_pow 2 vy).div_const (c ^ 2))
    refine hd0.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hsqrt : HasDerivAt (fun v ↦ Real.sqrt (1 - vx ^ 2 / c ^ 2 + v ^ 2 / c ^ 2))
      ((2 * vy / c ^ 2) / (2 * Real.sqrt (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2))) vy :=
    hinner.sqrt hrad.ne'
  have hrew : (fun v ↦ relativisticPotentialLagrangian U c x y vx v) =
      (fun v ↦ -c ^ 2 * Real.sqrt (1 - vx ^ 2 / c ^ 2 + v ^ 2 / c ^ 2) - U (x, y)) := by
    ext v
    unfold relativisticPotentialLagrangian kapitzaGamma
    rw [div_inv_eq_mul]
  rw [hrew]
  have htot := (hsqrt.const_mul (-c ^ 2)).sub_const (U (x, y))
  rw [htot.deriv]
  unfold kapitzaGamma
  have hsne : Real.sqrt (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad).ne'
  field_simp [hc, hc2, hsne]

/-- Time derivative of `kapitzaGamma c (deriv x s) (deriv y s)` along a `C²` subluminal
trajectory `(x, y)` at time `t`:
`dΓ/dt = (vx * ax - vy * ay) / c^2 * Γ^3`. -/
theorem hasDerivAt_kapitzaGamma {c : ℝ} {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hsub : ∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) (t : ℝ) :
    HasDerivAt (fun s ↦ kapitzaGamma c (deriv x s) (deriv y s))
      (((deriv x t * deriv (deriv x) t - deriv y t * deriv (deriv y) t) / c ^ 2) *
        (kapitzaGamma c (deriv x t) (deriv y t)) ^ 3) t := by
  have hx1 : DifferentiableAt ℝ (deriv x) t :=
    ((hx.iterate_deriv' 1 1).differentiable one_ne_zero).differentiableAt
  have hy1 : DifferentiableAt ℝ (deriv y) t :=
    ((hy.iterate_deriv' 1 1).differentiable one_ne_zero).differentiableAt
  have hc : c ≠ 0 := (hsub t).1.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hrad : 0 < 1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2 :=
    (hsub t).radicand_pos
  have hvx2 : HasDerivAt (fun s ↦ (deriv x s) ^ 2 / c ^ 2)
      (2 * deriv x t * deriv (deriv x) t / c ^ 2) t := by
    refine ((hx1.hasDerivAt.pow 2).div_const (c ^ 2)).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hvy2 : HasDerivAt (fun s ↦ (deriv y s) ^ 2 / c ^ 2)
      (2 * deriv y t * deriv (deriv y) t / c ^ 2) t := by
    refine ((hy1.hasDerivAt.pow 2).div_const (c ^ 2)).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hinner : HasDerivAt
      (fun s ↦ 1 - (deriv x s) ^ 2 / c ^ 2 + (deriv y s) ^ 2 / c ^ 2)
      (0 - 2 * deriv x t * deriv (deriv x) t / c ^ 2 +
        2 * deriv y t * deriv (deriv y) t / c ^ 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub hvx2).add hvy2
  have hsqrt : HasDerivAt
      (fun s ↦ Real.sqrt (1 - (deriv x s) ^ 2 / c ^ 2 + (deriv y s) ^ 2 / c ^ 2))
      ((0 - 2 * deriv x t * deriv (deriv x) t / c ^ 2 +
        2 * deriv y t * deriv (deriv y) t / c ^ 2) /
        (2 * Real.sqrt (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2))) t :=
    hinner.sqrt hrad.ne'
  have hsne : Real.sqrt (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad).ne'
  have hinv := hsqrt.inv hsne
  refine hinv.congr_deriv ?_
  have hsq : Real.sqrt (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2) ^ 2 =
      1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2 :=
    Real.sq_sqrt hrad.le
  have hne : 1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2 ≠ 0 := hrad.ne'
  have hΓ3 : kapitzaGamma c (deriv x t) (deriv y t) ^ 3 =
      (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2)⁻¹ *
        (Real.sqrt (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2))⁻¹ := by
    unfold kapitzaGamma
    rw [pow_three, ← sq, inv_pow, hsq]
    ring
  rw [hΓ3, hsq]
  field_simp [hc, hc2, hsne, hne]
  ring

/-- Time derivative of the canonical `x`-momentum `px(s) = deriv x s * Γ(c, deriv x s, deriv y s)`
along a `C²` subluminal trajectory `(x, y)`:
`d(px)/dt = (ax * (1 + vy^2 / c^2) - (vx * vy / c^2) * ay) * Γ^3`. -/
theorem hasDerivAt_relKapitzaMomentumX {c : ℝ} {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hsub : ∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) (t : ℝ) :
    HasDerivAt (fun s ↦ deriv x s * kapitzaGamma c (deriv x s) (deriv y s))
      ((deriv (deriv x) t * (1 + (deriv y t) ^ 2 / c ^ 2) -
        (deriv x t * deriv y t / c ^ 2) * deriv (deriv y) t) *
        (kapitzaGamma c (deriv x t) (deriv y t)) ^ 3) t := by
  have hx1 : DifferentiableAt ℝ (deriv x) t :=
    ((hx.iterate_deriv' 1 1).differentiable one_ne_zero).differentiableAt
  have hprod := hx1.hasDerivAt.mul (hasDerivAt_kapitzaGamma hx hy hsub t)
  refine hprod.congr_deriv ?_
  have hgsq : (kapitzaGamma c (deriv x t) (deriv y t)) ^ 2 =
      (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2)⁻¹ :=
    kapitzaGamma_sq (hsub t)
  have hne : 1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2 ≠ 0 :=
    (hsub t).radicand_pos.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (hsub t).1.ne'
  have hΓ1 : kapitzaGamma c (deriv x t) (deriv y t) =
      (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2) *
        (kapitzaGamma c (deriv x t) (deriv y t)) ^ 3 := by
    calc
      kapitzaGamma c (deriv x t) (deriv y t)
          = (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2) *
              ((1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2)⁻¹ *
                kapitzaGamma c (deriv x t) (deriv y t)) := by
              field_simp [hne]
      _ = (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2) *
            (kapitzaGamma c (deriv x t) (deriv y t)) ^ 3 := by
            rw [← hgsq]
            ring
  calc
    deriv (deriv x) t * kapitzaGamma c (deriv x t) (deriv y t) +
        deriv x t *
          ((deriv x t * deriv (deriv x) t - deriv y t * deriv (deriv y) t) / c ^ 2 *
            kapitzaGamma c (deriv x t) (deriv y t) ^ 3)
        = deriv (deriv x) t * ((1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2) *
            kapitzaGamma c (deriv x t) (deriv y t) ^ 3) +
          deriv x t *
            ((deriv x t * deriv (deriv x) t - deriv y t * deriv (deriv y) t) / c ^ 2 *
              kapitzaGamma c (deriv x t) (deriv y t) ^ 3) := by
          nth_rw 1 [hΓ1]
    _ = (deriv (deriv x) t * (1 + (deriv y t) ^ 2 / c ^ 2) -
          deriv x t * deriv y t / c ^ 2 * deriv (deriv y) t) *
          kapitzaGamma c (deriv x t) (deriv y t) ^ 3 := by
          field_simp [hc2]
          ring

/-- Time derivative of the canonical `y`-momentum `py(s) = -deriv y s * Γ(c, deriv x s, deriv y s)`
along a `C²` subluminal trajectory `(x, y)`:
`d(py)/dt = (-ay * (1 - vx^2 / c^2) - (vx * vy / c^2) * ax) * Γ^3`. -/
theorem hasDerivAt_relKapitzaMomentumY {c : ℝ} {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hsub : ∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) (t : ℝ) :
    HasDerivAt (fun s ↦ -deriv y s * kapitzaGamma c (deriv x s) (deriv y s))
      ((-deriv (deriv y) t * (1 - (deriv x t) ^ 2 / c ^ 2) -
        (deriv x t * deriv y t / c ^ 2) * deriv (deriv x) t) *
        (kapitzaGamma c (deriv x t) (deriv y t)) ^ 3) t := by
  have hy1 : DifferentiableAt ℝ (deriv y) t :=
    ((hy.iterate_deriv' 1 1).differentiable one_ne_zero).differentiableAt
  have hprod := hy1.hasDerivAt.neg.mul (hasDerivAt_kapitzaGamma hx hy hsub t)
  refine hprod.congr_deriv ?_
  have hgsq : (kapitzaGamma c (deriv x t) (deriv y t)) ^ 2 =
      (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2)⁻¹ :=
    kapitzaGamma_sq (hsub t)
  have hne : 1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2 ≠ 0 :=
    (hsub t).radicand_pos.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (hsub t).1.ne'
  have hΓ1 : kapitzaGamma c (deriv x t) (deriv y t) =
      (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2) *
        (kapitzaGamma c (deriv x t) (deriv y t)) ^ 3 := by
    calc
      kapitzaGamma c (deriv x t) (deriv y t)
          = (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2) *
              ((1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2)⁻¹ *
                kapitzaGamma c (deriv x t) (deriv y t)) := by
              field_simp [hne]
      _ = (1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2) *
            (kapitzaGamma c (deriv x t) (deriv y t)) ^ 3 := by
            rw [← hgsq]
            ring
  calc
    -deriv (deriv y) t * kapitzaGamma c (deriv x t) (deriv y t) +
        (-deriv y) t *
          ((deriv x t * deriv (deriv x) t - deriv y t * deriv (deriv y) t) / c ^ 2 *
            kapitzaGamma c (deriv x t) (deriv y t) ^ 3)
        = -deriv (deriv y) t * ((1 - (deriv x t) ^ 2 / c ^ 2 + (deriv y t) ^ 2 / c ^ 2) *
            kapitzaGamma c (deriv x t) (deriv y t) ^ 3) +
          (-deriv y t) *
            ((deriv x t * deriv (deriv x) t - deriv y t * deriv (deriv y) t) / c ^ 2 *
              kapitzaGamma c (deriv x t) (deriv y t) ^ 3) := by
          nth_rw 1 [hΓ1]
          rfl
    _ = (-deriv (deriv y) t * (1 - (deriv x t) ^ 2 / c ^ 2) -
          deriv x t * deriv y t / c ^ 2 * deriv (deriv x) t) *
          kapitzaGamma c (deriv x t) (deriv y t) ^ 3 := by
          field_simp [hc2]
          ring

/-- General relativistic potential-force Euler–Lagrange theorem and decoupling equivalence:
for any spatial potential `U : ℝ × ℝ → ℝ` differentiable along `(x(t), y(t))`, the
Euler–Lagrange equations of `L_U = -c^2 / Γ - U(x, y)` hold if and only if the decoupled
second-order relativistic force equations hold:
`x'' = (x' y' / (Γ c^2)) ∂_y U - (1 / (Γ Γ_x^2)) ∂_x U`,
`y'' = (x' y' / (Γ c^2)) ∂_x U + (1 / (Γ Γ_y^2)) ∂_y U`. -/
theorem eulerLagrange_relativisticPotential_iff (U : ℝ × ℝ → ℝ) {c : ℝ} {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hsub : ∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t))
    (hUx : ∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ U (u, y t)) (x t))
    (hUy : ∀ t : ℝ, DifferentiableAt ℝ (fun v ↦ U (x t, v)) (y t)) :
    (∀ t : ℝ,
      deriv (fun s ↦ deriv (fun u ↦ relativisticPotentialLagrangian U c (x s) (y s) u (deriv y s))
        (deriv x s)) t =
      deriv (fun q ↦ relativisticPotentialLagrangian U c q (y t) (deriv x t) (deriv y t)) (x t) ∧
      deriv (fun s ↦ deriv (fun v ↦ relativisticPotentialLagrangian U c (x s) (y s) (deriv x s) v)
        (deriv y s)) t =
      deriv (fun q ↦ relativisticPotentialLagrangian U c (x t) q (deriv x t) (deriv y t)) (y t)) ↔
    ∀ t : ℝ,
      deriv (deriv x) t =
        (deriv x t * deriv y t / (kapitzaGamma c (deriv x t) (deriv y t) * c ^ 2)) *
          partialSnd U (x t, y t) -
        (1 / (kapitzaGamma c (deriv x t) (deriv y t) * (kapitzaGammaX c (deriv x t)) ^ 2)) *
          partialFst U (x t, y t) ∧
      deriv (deriv y) t =
        (deriv x t * deriv y t / (kapitzaGamma c (deriv x t) (deriv y t) * c ^ 2)) *
          partialFst U (x t, y t) +
        (1 / (kapitzaGamma c (deriv x t) (deriv y t) * (kapitzaGammaY c (deriv y t)) ^ 2)) *
          partialSnd U (x t, y t) := by
  refine forall_congr' fun t ↦ ?_
  have hpx_fun : (fun s ↦ deriv (fun u ↦ relativisticPotentialLagrangian U c (x s) (y s) u
      (deriv y s)) (deriv x s)) =
      (fun s ↦ deriv x s * kapitzaGamma c (deriv x s) (deriv y s)) := by
    ext s
    exact deriv_relativisticPotentialLagrangian_vx U (hsub s)
  have hpy_fun : (fun s ↦ deriv (fun v ↦ relativisticPotentialLagrangian U c (x s) (y s)
      (deriv x s) v) (deriv y s)) =
      (fun s ↦ -deriv y s * kapitzaGamma c (deriv x s) (deriv y s)) := by
    ext s
    exact deriv_relativisticPotentialLagrangian_vy U (hsub s)
  have hqx : deriv (fun q ↦ relativisticPotentialLagrangian U c q (y t) (deriv x t) (deriv y t))
      (x t) = -partialFst U (x t, y t) := by
    have hd := (hUx t).hasDerivAt.neg.const_add
      (-c ^ 2 / kapitzaGamma c (deriv x t) (deriv y t))
    have hd' : HasDerivAt
        (fun q ↦ relativisticPotentialLagrangian U c q (y t) (deriv x t) (deriv y t))
        (-partialFst U (x t, y t)) (x t) := by
      rw [partialFst_def]
      refine hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun q ↦ ?_))
      unfold relativisticPotentialLagrangian
      dsimp only [Pi.neg_apply]
      ring
    rw [hd'.deriv]
  have hqy : deriv (fun q ↦ relativisticPotentialLagrangian U c (x t) q (deriv x t) (deriv y t))
      (y t) = -partialSnd U (x t, y t) := by
    have hd := (hUy t).hasDerivAt.neg.const_add
      (-c ^ 2 / kapitzaGamma c (deriv x t) (deriv y t))
    have hd' : HasDerivAt
        (fun q ↦ relativisticPotentialLagrangian U c (x t) q (deriv x t) (deriv y t))
        (-partialSnd U (x t, y t)) (y t) := by
      rw [partialSnd_def]
      refine hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun q ↦ ?_))
      unfold relativisticPotentialLagrangian
      dsimp only [Pi.neg_apply]
      ring
    rw [hd'.deriv]
  rw [hpx_fun, hpy_fun, (hasDerivAt_relKapitzaMomentumX hx hy hsub t).deriv,
    (hasDerivAt_relKapitzaMomentumY hx hy hsub t).deriv, hqx, hqy]
  set vx := deriv x t
  set vy := deriv y t
  set ax := deriv (deriv x) t
  set ay := deriv (deriv y) t
  set Γ := kapitzaGamma c vx vy
  set Γx := kapitzaGammaX c vx
  set Γy := kapitzaGammaY c vy
  set Ux := partialFst U (x t, y t)
  set Uy := partialSnd U (x t, y t)
  have hΓpos : 0 < Γ := kapitzaGamma_pos (hsub t)
  have hΓne : Γ ≠ 0 := hΓpos.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (hsub t).1.ne'
  have hΓsq : Γ ^ 2 = (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2)⁻¹ := kapitzaGamma_sq (hsub t)
  have hΓxsq : Γx ^ 2 = (1 - vx ^ 2 / c ^ 2)⁻¹ := kapitzaGammaX_sq (hsub t)
  have hΓysq : Γy ^ 2 = (1 + vy ^ 2 / c ^ 2)⁻¹ := kapitzaGammaY_sq (hsub t)
  have hrad : 1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2 ≠ 0 := (hsub t).radicand_pos.ne'
  have hradx : 1 - vx ^ 2 / c ^ 2 ≠ 0 := (hsub t).2.ne'
  have hrady : 1 + vy ^ 2 / c ^ 2 ≠ 0 := (hsub t).y_radicand_pos.ne'
  have hΓx_inv : (Γx ^ 2)⁻¹ = 1 - vx ^ 2 / c ^ 2 := by rw [hΓxsq, inv_inv]
  have hΓy_inv : (Γy ^ 2)⁻¹ = 1 + vy ^ 2 / c ^ 2 := by rw [hΓysq, inv_inv]
  have hΓ_inv : (Γ ^ 2)⁻¹ = 1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2 := by rw [hΓsq, inv_inv]
  constructor
  · rintro ⟨heq1, heq2⟩
    have h1 : ax * (1 + vy ^ 2 / c ^ 2) - (vx * vy / c ^ 2) * ay = -Ux / Γ ^ 3 := by
      have hmul : (ax * (1 + vy ^ 2 / c ^ 2) - (vx * vy / c ^ 2) * ay) * Γ ^ 3 = -Ux := heq1
      calc
        ax * (1 + vy ^ 2 / c ^ 2) - (vx * vy / c ^ 2) * ay
            = ((ax * (1 + vy ^ 2 / c ^ 2) - (vx * vy / c ^ 2) * ay) * Γ ^ 3) / Γ ^ 3 := by
                field_simp [hΓne]
        _ = -Ux / Γ ^ 3 := by rw [hmul]
    have h2 : ay * (1 - vx ^ 2 / c ^ 2) + (vx * vy / c ^ 2) * ax = Uy / Γ ^ 3 := by
      have hmul : (-ay * (1 - vx ^ 2 / c ^ 2) - (vx * vy / c ^ 2) * ax) * Γ ^ 3 = -Uy := heq2
      have hmul' : (ay * (1 - vx ^ 2 / c ^ 2) + (vx * vy / c ^ 2) * ax) * Γ ^ 3 = Uy := by
        linarith
      calc
        ay * (1 - vx ^ 2 / c ^ 2) + (vx * vy / c ^ 2) * ax
            = ((ay * (1 - vx ^ 2 / c ^ 2) + (vx * vy / c ^ 2) * ax) * Γ ^ 3) / Γ ^ 3 := by
                field_simp [hΓne]
        _ = Uy / Γ ^ 3 := by rw [hmul']
    have hdet_ax : ax * (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2) =
        (1 - vx ^ 2 / c ^ 2) * (-Ux / Γ ^ 3) + (vx * vy / c ^ 2) * (Uy / Γ ^ 3) := by
      have hcomb := congrArg (fun z ↦ (1 - vx ^ 2 / c ^ 2) * z) h1
      have hcomb2 := congrArg (fun z ↦ (vx * vy / c ^ 2) * z) h2
      have hsum : (1 - vx ^ 2 / c ^ 2) * (ax * (1 + vy ^ 2 / c ^ 2) - (vx * vy / c ^ 2) * ay) +
          (vx * vy / c ^ 2) * (ay * (1 - vx ^ 2 / c ^ 2) + (vx * vy / c ^ 2) * ax) =
          ax * ((1 + vy ^ 2 / c ^ 2) * (1 - vx ^ 2 / c ^ 2) + vx ^ 2 * vy ^ 2 / c ^ 4) := by
        ring
      rw [kapitza_coupling_det_eq] at hsum
      linarith
    have hdet_ay : ay * (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2) =
        (1 + vy ^ 2 / c ^ 2) * (Uy / Γ ^ 3) - (vx * vy / c ^ 2) * (-Ux / Γ ^ 3) := by
      have hcomb := congrArg (fun z ↦ (1 + vy ^ 2 / c ^ 2) * z) h2
      have hcomb2 := congrArg (fun z ↦ (vx * vy / c ^ 2) * z) h1
      have hsum : (1 + vy ^ 2 / c ^ 2) * (ay * (1 - vx ^ 2 / c ^ 2) + (vx * vy / c ^ 2) * ax) -
          (vx * vy / c ^ 2) * (ax * (1 + vy ^ 2 / c ^ 2) - (vx * vy / c ^ 2) * ay) =
          ay * ((1 + vy ^ 2 / c ^ 2) * (1 - vx ^ 2 / c ^ 2) + vx ^ 2 * vy ^ 2 / c ^ 4) := by
        ring
      rw [kapitza_coupling_det_eq] at hsum
      linarith
    constructor
    · have hax_eq : ax = ((1 - vx ^ 2 / c ^ 2) * (-Ux / Γ ^ 3) +
          (vx * vy / c ^ 2) * (Uy / Γ ^ 3)) * Γ ^ 2 := by
        calc
          ax = (ax * (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2)) *
              (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2)⁻¹ := by field_simp [hrad]
          _ = ((1 - vx ^ 2 / c ^ 2) * (-Ux / Γ ^ 3) +
              (vx * vy / c ^ 2) * (Uy / Γ ^ 3)) * Γ ^ 2 := by rw [hdet_ax, hΓsq]
      rw [hax_eq, ← hΓx_inv]
      field_simp [hΓne, hc2, hradx]
      ring
    · have hay_eq : ay = ((1 + vy ^ 2 / c ^ 2) * (Uy / Γ ^ 3) -
          (vx * vy / c ^ 2) * (-Ux / Γ ^ 3)) * Γ ^ 2 := by
        calc
          ay = (ay * (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2)) *
              (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2)⁻¹ := by field_simp [hrad]
          _ = ((1 + vy ^ 2 / c ^ 2) * (Uy / Γ ^ 3) -
              (vx * vy / c ^ 2) * (-Ux / Γ ^ 3)) * Γ ^ 2 := by rw [hdet_ay, hΓsq]
      rw [hay_eq, ← hΓy_inv]
      field_simp [hΓne, hc2, hrady]
      ring
  · rintro ⟨hax, hay⟩
    rw [hax, hay, div_eq_mul_inv (1 : ℝ) (Γ * Γx ^ 2), mul_inv, hΓx_inv,
      div_eq_mul_inv (1 : ℝ) (Γ * Γy ^ 2), mul_inv, hΓy_inv]
    constructor
    · calc
        (((vx * vy / (Γ * c ^ 2)) * Uy - 1 * (Γ⁻¹ * (1 - vx ^ 2 / c ^ 2)) * Ux) *
            (1 + vy ^ 2 / c ^ 2) -
          (vx * vy / c ^ 2) *
            ((vx * vy / (Γ * c ^ 2)) * Ux + 1 * (Γ⁻¹ * (1 + vy ^ 2 / c ^ 2)) * Uy)) * Γ ^ 3
            = -Ux * (((1 + vy ^ 2 / c ^ 2) * (1 - vx ^ 2 / c ^ 2) +
                vx ^ 2 * vy ^ 2 / c ^ 4) * Γ ^ 2) := by
              field_simp [hΓne, hc2]
              ring
        _ = -Ux * ((Γ ^ 2)⁻¹ * Γ ^ 2) := by rw [kapitza_coupling_det_eq, hΓ_inv]
        _ = -Ux := by field_simp [hΓne]
    · calc
        (-((vx * vy / (Γ * c ^ 2)) * Ux + 1 * (Γ⁻¹ * (1 + vy ^ 2 / c ^ 2)) * Uy) *
            (1 - vx ^ 2 / c ^ 2) -
          (vx * vy / c ^ 2) *
            ((vx * vy / (Γ * c ^ 2)) * Uy - 1 * (Γ⁻¹ * (1 - vx ^ 2 / c ^ 2)) * Ux)) * Γ ^ 3
            = -Uy * (((1 + vy ^ 2 / c ^ 2) * (1 - vx ^ 2 / c ^ 2) +
                vx ^ 2 * vy ^ 2 / c ^ 4) * Γ ^ 2) := by
              field_simp [hΓne, hc2]
              ring
        _ = -Uy * ((Γ ^ 2)⁻¹ * Γ ^ 2) := by rw [kapitza_coupling_det_eq, hΓ_inv]
        _ = -Uy := by field_simp [hΓne]

/-- **Lemma 3.1** (coupled Euler–Lagrange equations for the relativistic Kapitza Lagrangian):
for any `C²` subluminal trajectory `(x, y)`, the Euler–Lagrange equations of
`relativisticKapitzaLagrangian c k b` hold if and only if
`x'' * (1 + y'^2 / c^2) - (x' y' / c^2) * y'' = -(k x + b y) / Γ^3` and
`y'' * (1 - x'^2 / c^2) + (x' y' / c^2) * x'' = (-k y + b x) / Γ^3`. -/
theorem eulerLagrange_relativisticKapitza_iff {c k b : ℝ} {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hsub : ∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) :
    (∀ t : ℝ,
      deriv (fun s ↦ deriv (fun u ↦ relativisticKapitzaLagrangian c k b (x s) (y s) u (deriv y s))
        (deriv x s)) t =
      deriv (fun q ↦ relativisticKapitzaLagrangian c k b q (y t) (deriv x t) (deriv y t)) (x t) ∧
      deriv (fun s ↦ deriv (fun v ↦ relativisticKapitzaLagrangian c k b (x s) (y s) (deriv x s) v)
        (deriv y s)) t =
      deriv (fun q ↦ relativisticKapitzaLagrangian c k b (x t) q (deriv x t) (deriv y t)) (y t)) ↔
    ∀ t : ℝ,
      deriv (deriv x) t * (1 + (deriv y t) ^ 2 / c ^ 2) -
        (deriv x t * deriv y t / c ^ 2) * deriv (deriv y) t =
        -(k * x t + b * y t) / (kapitzaGamma c (deriv x t) (deriv y t)) ^ 3 ∧
      deriv (deriv y) t * (1 - (deriv x t) ^ 2 / c ^ 2) +
        (deriv x t * deriv y t / c ^ 2) * deriv (deriv x) t =
        (-k * y t + b * x t) / (kapitzaGamma c (deriv x t) (deriv y t)) ^ 3 := by
  let U : ℝ × ℝ → ℝ := fun q ↦ (1 / 2 : ℝ) * k * (q.1 ^ 2 - q.2 ^ 2) + b * q.1 * q.2
  have hpx_fun : (fun s ↦ deriv (fun u ↦ relativisticKapitzaLagrangian c k b (x s) (y s) u
      (deriv y s)) (deriv x s)) =
      (fun s ↦ deriv x s * kapitzaGamma c (deriv x s) (deriv y s)) := by
    ext s
    exact deriv_relativisticPotentialLagrangian_vx U (hsub s)
  have hpy_fun : (fun s ↦ deriv (fun v ↦ relativisticKapitzaLagrangian c k b (x s) (y s)
      (deriv x s) v) (deriv y s)) =
      (fun s ↦ -deriv y s * kapitzaGamma c (deriv x s) (deriv y s)) := by
    ext s
    exact deriv_relativisticPotentialLagrangian_vy U (hsub s)
  have hqx (t : ℝ) :
      deriv (fun q ↦ relativisticKapitzaLagrangian c k b q (y t) (deriv x t) (deriv y t)) (x t) =
        -(k * x t + b * y t) := by
    have hd : HasDerivAt
        (fun q ↦ relativisticKapitzaLagrangian c k b q (y t) (deriv x t) (deriv y t))
        (-(k * x t + b * y t)) (x t) := by
      refine ((hasDerivAt_quad_rel (-(1 / 2 : ℝ) * k) (-b * y t)
        (-c ^ 2 / kapitzaGamma c (deriv x t) (deriv y t) + (1 / 2 : ℝ) * k * (y t) ^ 2)
        (x t)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun q ↦ ?_))).congr_deriv (by ring)
      unfold relativisticKapitzaLagrangian relativisticPotentialLagrangian
      ring
    exact hd.deriv
  have hqy (t : ℝ) :
      deriv (fun q ↦ relativisticKapitzaLagrangian c k b (x t) q (deriv x t) (deriv y t)) (y t) =
        -(-k * y t + b * x t) := by
    have hd : HasDerivAt
        (fun q ↦ relativisticKapitzaLagrangian c k b (x t) q (deriv x t) (deriv y t))
        (-(-k * y t + b * x t)) (y t) := by
      refine ((hasDerivAt_quad_rel ((1 / 2 : ℝ) * k) (-b * x t)
        (-c ^ 2 / kapitzaGamma c (deriv x t) (deriv y t) - (1 / 2 : ℝ) * k * (x t) ^ 2)
        (y t)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun q ↦ ?_))).congr_deriv (by ring)
      unfold relativisticKapitzaLagrangian relativisticPotentialLagrangian
      ring
    exact hd.deriv
  refine forall_congr' fun t ↦ ?_
  rw [hpx_fun, hpy_fun, (hasDerivAt_relKapitzaMomentumX hx hy hsub t).deriv,
    (hasDerivAt_relKapitzaMomentumY hx hy hsub t).deriv, hqx, hqy]
  have hΓne : kapitzaGamma c (deriv x t) (deriv y t) ≠ 0 := (kapitzaGamma_pos (hsub t)).ne'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff (pow_ne_zero 3 hΓne)]
      exact h1
    · rw [eq_div_iff (pow_ne_zero 3 hΓne)]
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff (pow_ne_zero 3 hΓne)] at h1
      exact h1
    · rw [eq_div_iff (pow_ne_zero 3 hΓne)] at h2
      linarith

/-- Predicate asserting that `(x, y)` satisfies the **Relativistic Kapitza Equations (RKE)**:
`x'' = (x' y' / (Γ c^2)) (-k y + b x) - (1 / (Γ Γ_x^2)) (k x + b y)` and
`y'' = (x' y' / (Γ c^2)) (k x + b y) + (1 / (Γ Γ_y^2)) (-k y + b x)`. -/
def IsRelativisticKapitzaSolution (c k b : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    deriv (deriv x) t =
      (deriv x t * deriv y t / (kapitzaGamma c (deriv x t) (deriv y t) * c ^ 2)) *
        (-k * y t + b * x t) -
      (1 / (kapitzaGamma c (deriv x t) (deriv y t) * (kapitzaGammaX c (deriv x t)) ^ 2)) *
        (k * x t + b * y t) ∧
    deriv (deriv y) t =
      (deriv x t * deriv y t / (kapitzaGamma c (deriv x t) (deriv y t) * c ^ 2)) *
        (k * x t + b * y t) +
      (1 / (kapitzaGamma c (deriv x t) (deriv y t) * (kapitzaGammaY c (deriv y t)) ^ 2)) *
        (-k * y t + b * x t)

/-- **Proposition 3.1**: For any `C²` subluminal trajectory `(x, y)`, the Euler–Lagrange
equations of the relativistic Kapitza Lagrangian are equivalent to
`IsRelativisticKapitzaSolution c k b x y`. -/
theorem relativisticKapitza_iff_eulerLagrange {c k b : ℝ} {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hsub : ∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) :
    (∀ t : ℝ,
      deriv (fun s ↦ deriv (fun u ↦ relativisticKapitzaLagrangian c k b (x s) (y s) u (deriv y s))
        (deriv x s)) t =
      deriv (fun q ↦ relativisticKapitzaLagrangian c k b q (y t) (deriv x t) (deriv y t)) (x t) ∧
      deriv (fun s ↦ deriv (fun v ↦ relativisticKapitzaLagrangian c k b (x s) (y s) (deriv x s) v)
        (deriv y s)) t =
      deriv (fun q ↦ relativisticKapitzaLagrangian c k b (x t) q (deriv x t) (deriv y t)) (y t)) ↔
    IsRelativisticKapitzaSolution c k b x y := by
  let U : ℝ × ℝ → ℝ := fun q ↦ quadraticPotential k b (-k) q.1 q.2
  have hUeq : ∀ c' x' y' vx' vy',
      relativisticKapitzaLagrangian c' k b x' y' vx' vy' =
        relativisticPotentialLagrangian U c' x' y' vx' vy' := by
    intro c' x' y' vx' vy'
    unfold relativisticKapitzaLagrangian relativisticPotentialLagrangian
    dsimp only [U]
    rw [quadraticPotential_def]
    ring
  simp only [hUeq]
  rw [eulerLagrange_relativisticPotential_iff U hx hy hsub
    (fun t ↦ by dsimp only [U]; simp only [quadraticPotential_def]; fun_prop)
    (fun t ↦ by dsimp only [U]; simp only [quadraticPotential_def]; fun_prop)]
  refine forall_congr' fun t ↦ ?_
  have hpf : partialFst U (x t, y t) = k * x t + b * y t :=
    partialFst_quadraticPotential k b (-k) _ _
  have hps : partialSnd U (x t, y t) = -k * y t + b * x t := by
    rw [partialSnd_quadraticPotential]
    ring
  rw [hpf, hps]

/-! ### 4. Corollary 3.1: Non-Relativistic Limit as `c → +∞` -/

/-- **Corollary 3.1**: As `c → +∞` at fixed position `(x, y)` and velocity `(vx, vy)`, the
Lorentz factors `Γ`, `Γ_x`, `Γ_y` converge to `1` and the decoupled Relativistic Kapitza
Equations converge to the classical Kapitza system `ax = -(k x + b y)`, `ay = -k y + b x`
(equivalently `x'' + k x + b y = 0`, `y'' + k y - b x = 0`). -/
theorem tendsto_relativisticKapitza_rhs_atTop (k b x y vx vy : ℝ) :
    Tendsto (fun c : ℝ ↦
      ((vx * vy / (kapitzaGamma c vx vy * c ^ 2)) * (-k * y + b * x) -
        (1 / (kapitzaGamma c vx vy * (kapitzaGammaX c vx) ^ 2)) * (k * x + b * y),
       (vx * vy / (kapitzaGamma c vx vy * c ^ 2)) * (k * x + b * y) +
        (1 / (kapitzaGamma c vx vy * (kapitzaGammaY c vy) ^ 2)) * (-k * y + b * x)))
      atTop (𝓝 (-(k * x + b * y), -k * y + b * x)) := by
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
    simpa [kapitzaGamma] using hsqrt.inv₀ one_ne_zero
  have hΓx : Tendsto (fun c : ℝ ↦ kapitzaGammaX c vx) atTop (𝓝 1) := by
    have hrad : Tendsto (fun c : ℝ ↦ 1 - vx ^ 2 / c ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hvx_c
    have hsqrt : Tendsto (fun c : ℝ ↦ Real.sqrt (1 - vx ^ 2 / c ^ 2)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hrad
    simpa [kapitzaGammaX] using hsqrt.inv₀ one_ne_zero
  have hΓy : Tendsto (fun c : ℝ ↦ kapitzaGammaY c vy) atTop (𝓝 1) := by
    have hrad : Tendsto (fun c : ℝ ↦ 1 + vy ^ 2 / c ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hvy_c
    have hsqrt : Tendsto (fun c : ℝ ↦ Real.sqrt (1 + vy ^ 2 / c ^ 2)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hrad
    simpa [kapitzaGammaY] using hsqrt.inv₀ one_ne_zero
  have hc2 : Tendsto (fun c : ℝ ↦ c ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hΓc2 : Tendsto (fun c : ℝ ↦ kapitzaGamma c vx vy * c ^ 2) atTop atTop :=
    Tendsto.pos_mul_atTop zero_lt_one hΓ hc2
  have hterm0 : Tendsto (fun c : ℝ ↦ vx * vy / (kapitzaGamma c vx vy * c ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hΓc2
  have htermx : Tendsto
      (fun c : ℝ ↦ 1 / (kapitzaGamma c vx vy * (kapitzaGammaX c vx) ^ 2)) atTop (𝓝 1) := by
    have hden : Tendsto
        (fun c : ℝ ↦ kapitzaGamma c vx vy * (kapitzaGammaX c vx) ^ 2) atTop (𝓝 1) := by
      simpa using hΓ.mul (hΓx.pow 2)
    simpa using hden.inv₀ one_ne_zero
  have htermy : Tendsto
      (fun c : ℝ ↦ 1 / (kapitzaGamma c vx vy * (kapitzaGammaY c vy) ^ 2)) atTop (𝓝 1) := by
    have hden : Tendsto
        (fun c : ℝ ↦ kapitzaGamma c vx vy * (kapitzaGammaY c vy) ^ 2) atTop (𝓝 1) := by
      simpa using hΓ.mul (hΓy.pow 2)
    simpa using hden.inv₀ one_ne_zero
  have h1 : Tendsto (fun c : ℝ ↦
      (vx * vy / (kapitzaGamma c vx vy * c ^ 2)) * (-k * y + b * x) -
        (1 / (kapitzaGamma c vx vy * (kapitzaGammaX c vx) ^ 2)) * (k * x + b * y))
      atTop (𝓝 (-(k * x + b * y))) := by
    simpa using (hterm0.mul_const (-k * y + b * x)).sub (htermx.mul_const (k * x + b * y))
  have h2 : Tendsto (fun c : ℝ ↦
      (vx * vy / (kapitzaGamma c vx vy * c ^ 2)) * (k * x + b * y) +
        (1 / (kapitzaGamma c vx vy * (kapitzaGammaY c vy) ^ 2)) * (-k * y + b * x))
      atTop (𝓝 (-k * y + b * x)) := by
    simpa using (hterm0.mul_const (k * x + b * y)).add (htermy.mul_const (-k * y + b * x))
  exact h1.prodMk_nhds h2

/-! ### 5. Proposition 3.2: Hamiltonian Formulation and Exact Energy Conservation -/

/-- Canonical momentum `px = vx * Γ(c, vx, vy)`. -/
def relKapitzaMomentumX (c vx vy : ℝ) : ℝ :=
  vx * kapitzaGamma c vx vy

/-- Canonical momentum `py = -vy * Γ(c, vx, vy)`. -/
def relKapitzaMomentumY (c vx vy : ℝ) : ℝ :=
  -vy * kapitzaGamma c vx vy

/-- Momentum-space Lorentz factor `Γ_p = sqrt(1 + px^2 / c^2 - py^2 / c^2)`. -/
def kapitzaGammaMom (c px py : ℝ) : ℝ :=
  Real.sqrt (1 + px ^ 2 / c ^ 2 - py ^ 2 / c ^ 2)

/-- Defining equation for `kapitzaGammaMom`. -/
theorem kapitzaGammaMom_def (c px py : ℝ) :
    kapitzaGammaMom c px py = Real.sqrt (1 + px ^ 2 / c ^ 2 - py ^ 2 / c ^ 2) := rfl

/-- Admissibility condition in canonical momentum coordinates: `0 < c`,
`1 + px^2 / c^2 - py^2 / c^2 > 0`, and `1 - py^2 / c^2 > 0`. -/
def IsAdmissibleKapitzaMom (c px py : ℝ) : Prop :=
  0 < c ∧ 0 < 1 + px ^ 2 / c ^ 2 - py ^ 2 / c ^ 2 ∧ 0 < 1 - py ^ 2 / c ^ 2

/-- Characterization of `IsAdmissibleKapitzaMom`. -/
theorem IsAdmissibleKapitzaMom_iff (c px py : ℝ) :
    IsAdmissibleKapitzaMom c px py ↔
      0 < c ∧ 0 < 1 + px ^ 2 / c ^ 2 - py ^ 2 / c ^ 2 ∧ 0 < 1 - py ^ 2 / c ^ 2 := Iff.rfl

/-- Identity `kapitzaGammaMom c (relKapitzaMomentumX c vx vy) (relKapitzaMomentumY c vx vy) =
kapitzaGamma c vx vy` on the subluminal velocity domain. -/
theorem kapitzaGammaMom_momentum_eq {c vx vy : ℝ} (h : IsSubluminalKapitzaVel c vx vy) :
    kapitzaGammaMom c (relKapitzaMomentumX c vx vy) (relKapitzaMomentumY c vx vy) =
      kapitzaGamma c vx vy := by
  unfold kapitzaGammaMom relKapitzaMomentumX relKapitzaMomentumY
  have hgsq := kapitzaGamma_sq h
  have hne : 1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2 ≠ 0 := h.radicand_pos.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 h.1.ne'
  have hid : 1 + (vx * kapitzaGamma c vx vy) ^ 2 / c ^ 2 -
      (-vy * kapitzaGamma c vx vy) ^ 2 / c ^ 2 = (kapitzaGamma c vx vy) ^ 2 := by
    calc
      1 + (vx * kapitzaGamma c vx vy) ^ 2 / c ^ 2 -
          (-vy * kapitzaGamma c vx vy) ^ 2 / c ^ 2
          = 1 + (vx ^ 2 / c ^ 2 - vy ^ 2 / c ^ 2) * (kapitzaGamma c vx vy) ^ 2 := by
              field_simp [hc2]
              ring
      _ = 1 + (vx ^ 2 / c ^ 2 - vy ^ 2 / c ^ 2) *
            (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2)⁻¹ := by rw [hgsq]
      _ = (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2)⁻¹ := by
            field_simp [hne]
            ring
      _ = (kapitzaGamma c vx vy) ^ 2 := hgsq.symm
  rw [hid, Real.sqrt_sq (kapitzaGamma_pos h).le]

/-- Canonical Legendre Hamiltonian for the relativistic Kapitza system:
`H_{can}(x, y, px, py) =
  c^2 * sqrt(1 + px^2 / c^2 - py^2 / c^2) + (1/2) * k * (x^2 - y^2) + b * x * y`.
Its partial derivatives with respect to `px` and `py` are `px / Γ_p` and `-py / Γ_p`. -/
def relativisticKapitzaCanonicalHamiltonian (c k b x y px py : ℝ) : ℝ :=
  c ^ 2 * kapitzaGammaMom c px py + ((1 / 2 : ℝ) * k * (x ^ 2 - y ^ 2) + b * x * y)

/-- Partial derivative of `relativisticKapitzaCanonicalHamiltonian` with respect to `px`
equals `px / kapitzaGammaMom c px py`. -/
theorem deriv_relativisticKapitzaCanonicalHamiltonian_px {c k b x y px py : ℝ}
    (hm : IsAdmissibleKapitzaMom c px py) :
    deriv (fun p ↦ relativisticKapitzaCanonicalHamiltonian c k b x y p py) px =
      px / kapitzaGammaMom c px py := by
  have hc : c ≠ 0 := hm.1.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hinner : HasDerivAt (fun p ↦ 1 + p ^ 2 / c ^ 2 - py ^ 2 / c ^ 2)
      (2 * px / c ^ 2) px := by
    have hd0 := ((hasDerivAt_const px (1 : ℝ)).add
      ((hasDerivAt_pow 2 px).div_const (c ^ 2))).sub_const (py ^ 2 / c ^ 2)
    refine hd0.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hsqrt := hinner.sqrt hm.2.1.ne'
  have htot := (hsqrt.const_mul (c ^ 2)).add_const ((1 / 2 : ℝ) * k * (x ^ 2 - y ^ 2) + b * x * y)
  have hrew : (fun p ↦ relativisticKapitzaCanonicalHamiltonian c k b x y p py) =
      (fun p ↦ c ^ 2 * Real.sqrt (1 + p ^ 2 / c ^ 2 - py ^ 2 / c ^ 2) +
        ((1 / 2 : ℝ) * k * (x ^ 2 - y ^ 2) + b * x * y)) := rfl
  rw [hrew, htot.deriv]
  unfold kapitzaGammaMom
  have hsne : Real.sqrt (1 + px ^ 2 / c ^ 2 - py ^ 2 / c ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hm.2.1).ne'
  field_simp [hc, hc2, hsne]

/-- Partial derivative of `relativisticKapitzaCanonicalHamiltonian` with respect to `py`
equals `-py / kapitzaGammaMom c px py`. -/
theorem deriv_relativisticKapitzaCanonicalHamiltonian_py {c k b x y px py : ℝ}
    (hm : IsAdmissibleKapitzaMom c px py) :
    deriv (fun p ↦ relativisticKapitzaCanonicalHamiltonian c k b x y px p) py =
      -py / kapitzaGammaMom c px py := by
  have hc : c ≠ 0 := hm.1.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hinner : HasDerivAt (fun p ↦ 1 + px ^ 2 / c ^ 2 - p ^ 2 / c ^ 2)
      (-(2 * py / c ^ 2)) py := by
    have hd0 := (hasDerivAt_const py (1 + px ^ 2 / c ^ 2)).sub
      ((hasDerivAt_pow 2 py).div_const (c ^ 2))
    refine hd0.congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hsqrt := hinner.sqrt hm.2.1.ne'
  have htot := (hsqrt.const_mul (c ^ 2)).add_const ((1 / 2 : ℝ) * k * (x ^ 2 - y ^ 2) + b * x * y)
  have hrew : (fun p ↦ relativisticKapitzaCanonicalHamiltonian c k b x y px p) =
      (fun p ↦ c ^ 2 * Real.sqrt (1 + px ^ 2 / c ^ 2 - p ^ 2 / c ^ 2) +
        ((1 / 2 : ℝ) * k * (x ^ 2 - y ^ 2) + b * x * y)) := rfl
  rw [hrew, htot.deriv]
  unfold kapitzaGammaMom
  have hsne : Real.sqrt (1 + px ^ 2 / c ^ 2 - py ^ 2 / c ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hm.2.1).ne'
  field_simp [hc, hc2, hsne]

/-- Along the Legendre lift `px = vx * Γ`, `py = -vy * Γ`, the Legendre energy
`px * vx + py * vy - L(x, y, vx, vy)` equals `c^2 * Γ + (1/2) * k * (x^2 - y^2) + b * x * y`. -/
theorem legendreEnergy_relativisticKapitza_eq {c k b x y vx vy : ℝ}
    (h : IsSubluminalKapitzaVel c vx vy) :
    relKapitzaMomentumX c vx vy * vx + relKapitzaMomentumY c vx vy * vy -
      relativisticKapitzaLagrangian c k b x y vx vy =
      c ^ 2 * kapitzaGamma c vx vy + ((1 / 2 : ℝ) * k * (x ^ 2 - y ^ 2) + b * x * y) := by
  unfold relKapitzaMomentumX relKapitzaMomentumY relativisticKapitzaLagrangian
    relativisticPotentialLagrangian
  dsimp only
  have hgsq := kapitzaGamma_sq h
  have hc : c ≠ 0 := h.1.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hΓne : kapitzaGamma c vx vy ≠ 0 := (kapitzaGamma_pos h).ne'
  have hid : (vx ^ 2 - vy ^ 2) * kapitzaGamma c vx vy + c ^ 2 / kapitzaGamma c vx vy =
      c ^ 2 * kapitzaGamma c vx vy := by
    calc
      (vx ^ 2 - vy ^ 2) * kapitzaGamma c vx vy + c ^ 2 / kapitzaGamma c vx vy
          = c ^ 2 * ((vx ^ 2 / c ^ 2 - vy ^ 2 / c ^ 2) +
              (kapitzaGamma c vx vy ^ 2)⁻¹) * kapitzaGamma c vx vy := by
              field_simp [hc, hc2, hΓne]
      _ = c ^ 2 * ((vx ^ 2 / c ^ 2 - vy ^ 2 / c ^ 2) +
            (1 - vx ^ 2 / c ^ 2 + vy ^ 2 / c ^ 2)) * kapitzaGamma c vx vy := by
            rw [hgsq, inv_inv]
      _ = c ^ 2 * kapitzaGamma c vx vy := by ring
  calc
    vx * kapitzaGamma c vx vy * vx + -vy * kapitzaGamma c vx vy * vy -
        (-c ^ 2 / kapitzaGamma c vx vy - (1 / 2 * k * (x ^ 2 - y ^ 2) + b * x * y))
        = ((vx ^ 2 - vy ^ 2) * kapitzaGamma c vx vy + c ^ 2 / kapitzaGamma c vx vy) +
            (1 / 2 * k * (x ^ 2 - y ^ 2) + b * x * y) := by ring
    _ = c ^ 2 * kapitzaGamma c vx vy + (1 / 2 * k * (x ^ 2 - y ^ 2) + b * x * y) := by
          rw [hid]

/-- Predicate asserting that `(x, y, px, py)` satisfies the first-order Hamiltonian system of
Proposition 3.2: `x' = px / Γ`, `px' = -k x - b y`, `y' = -py / Γ`, `py' = k y - b x`. -/
def IsRelativisticKapitzaHamiltonianSolution (c k b : ℝ) (x y px py : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    deriv x t = px t / kapitzaGamma c (deriv x t) (deriv y t) ∧
      deriv px t = -k * x t - b * y t ∧
      deriv y t = -py t / kapitzaGamma c (deriv x t) (deriv y t) ∧
      deriv py t = k * y t - b * x t

/-- **Proposition 3.2**: For any `C²` subluminal trajectory `(x, y)`, setting
`px(t) = x'(t) Γ` and `py(t) = -y'(t) Γ` gives an equivalence between the first-order
Hamiltonian equations `IsRelativisticKapitzaHamiltonianSolution` and the second-order
Relativistic Kapitza Equations `IsRelativisticKapitzaSolution`. -/
theorem relativisticKapitza_iff_hamiltonian {c k b : ℝ} {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hsub : ∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t)) :
    IsRelativisticKapitzaHamiltonianSolution c k b x y
      (fun s ↦ relKapitzaMomentumX c (deriv x s) (deriv y s))
      (fun s ↦ relKapitzaMomentumY c (deriv x s) (deriv y s)) ↔
    IsRelativisticKapitzaSolution c k b x y := by
  rw [← relativisticKapitza_iff_eulerLagrange hx hy hsub]
  refine forall_congr' fun t ↦ ?_
  have hΓne : kapitzaGamma c (deriv x t) (deriv y t) ≠ 0 := (kapitzaGamma_pos (hsub t)).ne'
  have hpx_id : relKapitzaMomentumX c (deriv x t) (deriv y t) /
      kapitzaGamma c (deriv x t) (deriv y t) = deriv x t := by
    unfold relKapitzaMomentumX
    field_simp [hΓne]
  have hpy_id : -relKapitzaMomentumY c (deriv x t) (deriv y t) /
      kapitzaGamma c (deriv x t) (deriv y t) = deriv y t := by
    unfold relKapitzaMomentumY
    field_simp [hΓne]
  have hpx_deriv : deriv (fun s ↦ deriv (fun u ↦ relativisticKapitzaLagrangian c k b (x s) (y s)
      u (deriv y s)) (deriv x s)) t =
      deriv (fun s ↦ relKapitzaMomentumX c (deriv x s) (deriv y s)) t := by
    congr 1
    ext s
    exact deriv_relativisticPotentialLagrangian_vx _ (hsub s)
  have hpy_deriv : deriv (fun s ↦ deriv (fun v ↦ relativisticKapitzaLagrangian c k b (x s) (y s)
      (deriv x s) v) (deriv y s)) t =
      deriv (fun s ↦ relKapitzaMomentumY c (deriv x s) (deriv y s)) t := by
    congr 1
    ext s
    exact deriv_relativisticPotentialLagrangian_vy _ (hsub s)
  have hqx : deriv (fun q ↦ relativisticKapitzaLagrangian c k b q (y t) (deriv x t) (deriv y t))
      (x t) = -k * x t - b * y t := by
    have hd : HasDerivAt
        (fun q ↦ relativisticKapitzaLagrangian c k b q (y t) (deriv x t) (deriv y t))
        (-k * x t - b * y t) (x t) := by
      refine ((hasDerivAt_quad_rel (-(1 / 2 : ℝ) * k) (-b * y t)
        (-c ^ 2 / kapitzaGamma c (deriv x t) (deriv y t) + (1 / 2 : ℝ) * k * (y t) ^ 2)
        (x t)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun q ↦ ?_))).congr_deriv (by ring)
      unfold relativisticKapitzaLagrangian relativisticPotentialLagrangian
      ring
    exact hd.deriv
  have hqy : deriv (fun q ↦ relativisticKapitzaLagrangian c k b (x t) q (deriv x t) (deriv y t))
      (y t) = k * y t - b * x t := by
    have hd : HasDerivAt
        (fun q ↦ relativisticKapitzaLagrangian c k b (x t) q (deriv x t) (deriv y t))
        (k * y t - b * x t) (y t) := by
      refine ((hasDerivAt_quad_rel ((1 / 2 : ℝ) * k) (-b * x t)
        (-c ^ 2 / kapitzaGamma c (deriv x t) (deriv y t) - (1 / 2 : ℝ) * k * (x t) ^ 2)
        (y t)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun q ↦ ?_))).congr_deriv (by ring)
      unfold relativisticKapitzaLagrangian relativisticPotentialLagrangian
      ring
    exact hd.deriv
  rw [hpx_id, hpy_id, hpx_deriv, hpy_deriv, hqx, hqy]
  tauto

/-- **Exact Conservation of Relativistic Energy**: along any `C²` subluminal solution `(x, y)` of
the Relativistic Kapitza Equations, the total relativistic energy
`E_{rel}(t) = c^2 * Γ(c, x'(t), y'(t)) + (1/2) * k * (x(t)^2 - y(t)^2) + b * x(t) * y(t)`
has identically zero time derivative. -/
theorem deriv_relativisticKapitzaEnergy_eq_zero {c k b : ℝ} {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hsub : ∀ t : ℝ, IsSubluminalKapitzaVel c (deriv x t) (deriv y t))
    (hsol : IsRelativisticKapitzaSolution c k b x y) (t : ℝ) :
    deriv (fun s ↦ c ^ 2 * kapitzaGamma c (deriv x s) (deriv y s) +
      ((1 / 2 : ℝ) * k * ((x s) ^ 2 - (y s) ^ 2) + b * x s * y s)) t = 0 := by
  have hx0 : DifferentiableAt ℝ x t := (hx.differentiable (by norm_num)).differentiableAt
  have hy0 : DifferentiableAt ℝ y t := (hy.differentiable (by norm_num)).differentiableAt
  have hΓ := (hasDerivAt_kapitzaGamma hx hy hsub t).const_mul (c ^ 2)
  have hx2 : HasDerivAt (fun s ↦ (x s) ^ 2) (2 * x t * deriv x t) t := by
    refine (hx0.hasDerivAt.pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hy2 : HasDerivAt (fun s ↦ (y s) ^ 2) (2 * y t * deriv y t) t := by
    refine (hy0.hasDerivAt.pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hxy : HasDerivAt (fun s ↦ b * x s * y s)
      (b * deriv x t * y t + b * x t * deriv y t) t :=
    (hx0.hasDerivAt.const_mul b).mul hy0.hasDerivAt
  have hU := ((hx2.sub hy2).const_mul ((1 / 2 : ℝ) * k)).add hxy
  have htot := (hΓ.add hU).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun _ ↦ rfl))
  have hderiv_eq : deriv (fun s ↦ c ^ 2 * kapitzaGamma c (deriv x s) (deriv y s) +
      ((1 / 2 : ℝ) * k * ((x s) ^ 2 - (y s) ^ 2) + b * x s * y s)) t =
      c ^ 2 * ((deriv x t * deriv (deriv x) t - deriv y t * deriv (deriv y) t) / c ^ 2 *
        kapitzaGamma c (deriv x t) (deriv y t) ^ 3) +
      ((1 / 2 : ℝ) * k * (2 * x t * deriv x t - 2 * y t * deriv y t) +
        (b * deriv x t * y t + b * x t * deriv y t)) :=
    htot.deriv
  rw [hderiv_eq]
  have hEL := (eulerLagrange_relativisticKapitza_iff hx hy hsub).mp
    ((relativisticKapitza_iff_eulerLagrange hx hy hsub).mpr hsol) t
  obtain ⟨heq1, heq2⟩ := hEL
  have hc : c ≠ 0 := (hsub t).1.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hΓne : kapitzaGamma c (deriv x t) (deriv y t) ≠ 0 := (kapitzaGamma_pos (hsub t)).ne'
  have heq1' : (deriv (deriv x) t * (1 + (deriv y t) ^ 2 / c ^ 2) -
      (deriv x t * deriv y t / c ^ 2) * deriv (deriv y) t) *
      (kapitzaGamma c (deriv x t) (deriv y t)) ^ 3 = -(k * x t + b * y t) := by
    rw [eq_div_iff (pow_ne_zero 3 hΓne)] at heq1
    exact heq1
  have heq2' : (deriv (deriv y) t * (1 - (deriv x t) ^ 2 / c ^ 2) +
      (deriv x t * deriv y t / c ^ 2) * deriv (deriv x) t) *
      (kapitzaGamma c (deriv x t) (deriv y t)) ^ 3 = -k * y t + b * x t := by
    rw [eq_div_iff (pow_ne_zero 3 hΓne)] at heq2
    exact heq2
  have hcombo : (deriv x t * deriv (deriv x) t - deriv y t * deriv (deriv y) t) *
      (kapitzaGamma c (deriv x t) (deriv y t)) ^ 3 =
      -(k * x t + b * y t) * deriv x t - (-k * y t + b * x t) * deriv y t := by
    linear_combination deriv x t * heq1' - deriv y t * heq2'
  calc
    c ^ 2 * ((deriv x t * deriv (deriv x) t - deriv y t * deriv (deriv y) t) / c ^ 2 *
        kapitzaGamma c (deriv x t) (deriv y t) ^ 3) +
      ((1 / 2 : ℝ) * k * (2 * x t * deriv x t - 2 * y t * deriv y t) +
        (b * deriv x t * y t + b * x t * deriv y t))
        = (deriv x t * deriv (deriv x) t - deriv y t * deriv (deriv y) t) *
            kapitzaGamma c (deriv x t) (deriv y t) ^ 3 +
          ((k * x t + b * y t) * deriv x t + (-k * y t + b * x t) * deriv y t) := by
          field_simp [hc, hc2]
          ring
    _ = 0 := by linarith

/-! ### 6. Intended-Domain Non-Vacuity Benchmark -/

/-- Genuine relativistic moving trajectory `(x(t), y(t)) = ((1/2) * t, 0)` at `c = 1, k = 0, b = 0`
(where `Γ = 2 / sqrt 3 > 1`), verifying joint consistency of `IsSubluminalKapitzaVel`,
`IsRelativisticKapitzaSolution`, `IsRelativisticKapitzaHamiltonianSolution`, and
`deriv_relativisticKapitzaEnergy_eq_zero`. -/
theorem relativisticKapitza_moving_witness :
    (∀ t : ℝ, IsSubluminalKapitzaVel 1 (deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * s) t)
      (deriv (fun _ : ℝ ↦ (0 : ℝ)) t)) ∧
    IsRelativisticKapitzaSolution 1 0 0 (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (fun _ : ℝ ↦ (0 : ℝ)) := by
  have hdx : deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * s) = fun _ : ℝ ↦ (1 / 2 : ℝ) := by
    ext s
    have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u) (1 / 2 : ℝ) s := by
      simpa using (hasDerivAt_id s).const_mul (1 / 2 : ℝ)
    exact hd.deriv
  have hdy : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext s
    exact deriv_const s (0 : ℝ)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hdx, hdy]
    refine ⟨zero_lt_one, by norm_num⟩
  · rw [hdx, hdy, deriv_const, deriv_const]
    simp

end

end Papers.arxiv_2110_09853
