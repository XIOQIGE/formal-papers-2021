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

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Linear Curl Forces, Classical Kapitza Equations, and Higher-Order Saddles

Formalization of Sections 1 and 2 of Partha Guha and Sudip Garai,
*Relativistic formulation of curl force, relativistic Kapitza equation and trapping*
(`arXiv:2110.09853v1`).

## Main declarations

* `Papers.arxiv_2110_09853.phaseSpaceDivergence`,
  `Papers.arxiv_2110_09853.phaseSpaceDivergence_eq_zero`: Liouville phase-space
  divergence-free property for velocity-independent planar force fields.
* `Papers.arxiv_2110_09853.kapitzaLagrangian`,
  `Papers.arxiv_2110_09853.eulerLagrange_kapitzaLagrangian`,
  `Papers.arxiv_2110_09853.kapitzaHamiltonian`,
  `Papers.arxiv_2110_09853.kapitzaFradkinInvariant`,
  `Papers.arxiv_2110_09853.deriv_kapitzaHamiltonian_eq_zero`,
  `Papers.arxiv_2110_09853.deriv_kapitzaFradkinInvariant_eq_zero`: the non-relativistic
  Kapitza Lagrangian, its Euler–Lagrange equations, and its two conserved first integrals
  (energy and the Fradkin-type invariant).
* `Papers.arxiv_2110_09853.quadraticPotential`,
  `Papers.arxiv_2110_09853.berryShuklaHamiltonian`,
  `Papers.arxiv_2110_09853.berryShuklaForce`,
  `Papers.arxiv_2110_09853.planarCurl`,
  `Papers.arxiv_2110_09853.planarCurl_berryShuklaForce`,
  `Papers.arxiv_2110_09853.planarCurl_berryShuklaForce_ne_zero_iff`: Berry–Shukla quadratic
  Hamiltonian curl forces and planar curl characterization.
* `Papers.arxiv_2110_09853.saddlePotential`,
  `Papers.arxiv_2110_09853.rotationMatrix`,
  `Papers.arxiv_2110_09853.rotatedSaddlePotential`,
  `Papers.arxiv_2110_09853.rotatingSaddleLagrangian`,
  `Papers.arxiv_2110_09853.eulerLagrange_rotatingSaddleLagrangian`: rotating saddle potential
  and its time-dependent equations of motion.
* `Papers.arxiv_2110_09853.monkeySaddleRe`,
  `Papers.arxiv_2110_09853.monkeySaddleIm`,
  `Papers.arxiv_2110_09853.monkeySaddlePotential`,
  `Papers.arxiv_2110_09853.monkeySaddleLagrangian`,
  `Papers.arxiv_2110_09853.eulerLagrange_monkeySaddleLagrangian`: cubic monkey-saddle
  potentials and generalized Kapitza equations.

## Source correspondence

Compiled source `curl_rel_trap_v7.tex` (`arXiv:2110.09853v1`):
* Section 1 (Eq. (1.1) and surrounding displays): `phaseSpaceDivergence_eq_zero`,
  `kapitzaLagrangian`, `eulerLagrange_kapitzaLagrangian`.
* Section 2 (Eqs. (2.1), (2.2), (2.7)): `quadraticPotential`,
  `berryShuklaHamiltonian`, `berryShuklaForce`, `planarCurl_berryShuklaForce`.
* Section 2.1 (Eqs. (2.8)–(2.10)): `saddlePotential`, `rotationMatrix`,
  `rotatedSaddlePotential`, `rotatingSaddleLagrangian`, `eulerLagrange_rotatingSaddleLagrangian`.
* Section 2.1.1 (Eq. (2.13)): `monkeySaddleRe`, `monkeySaddleIm`, `monkeySaddlePotential`,
  `monkeySaddleLagrangian`, `eulerLagrange_monkeySaddleLagrangian`.
* Section 3.1 (line 364, non-relativistic integrals of motion): `kapitzaHamiltonian`,
  `kapitzaFradkinInvariant`, `deriv_kapitzaHamiltonian_eq_zero`,
  `deriv_kapitzaFradkinInvariant_eq_zero`.

## Formalization Notes

* In Eq. (1.1), the labels `a` and `b` are swapped relative to the Lagrangian
  `L = \frac{1}{2}(\dot{x}^2 - \dot{y}^2) - \frac{1}{2}k(x^2 - y^2) - bxy` in Section 3.1, and
  in Corollary 3.1 (Eq. (3.11), line 340) the second equation is printed as `\ddot{y} - ky + bx = 0`
  rather than `\ddot{y} + ky - bx = 0`; we use the Euler–Lagrange-consistent form
  `\ddot{x} + kx + by = 0`, `\ddot{y} + ky - bx = 0` throughout.
* In Section 2 (Eq. (2.6)), the planar curl
  `\partial_x F_y - \partial_y F_x = (\alpha - \gamma)b + \beta(c - a)` is written as a sum
  with `\mathbf{i}` and `\mathbf{j}` rather than as the scalar out-of-plane component;
  `planarCurl` formalizes `\partial_x F_y - \partial_y F_x`.
-/

@[expose] public section

namespace Papers.arxiv_2110_09853

open Complex Real

noncomputable section

private lemma hasDerivAt_poly2 (a b c x : ℝ) :
    HasDerivAt (fun u ↦ a * u ^ 2 + b * u + c) (2 * a * x + b) x := by
  have hd := (((hasDerivAt_pow 2 x).const_mul a).add ((hasDerivAt_id x).const_mul b)).add_const c
  refine hd.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one]
  ring

private lemma hasDerivAt_poly3 (a b c d x : ℝ) :
    HasDerivAt (fun u ↦ a * u ^ 3 + b * u ^ 2 + c * u + d)
      (3 * a * x ^ 2 + 2 * b * x + c) x := by
  have hd := ((((hasDerivAt_pow 3 x).const_mul a).add
    ((hasDerivAt_pow 2 x).const_mul b)).add ((hasDerivAt_id x).const_mul c)).add_const d
  refine hd.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one]
  ring

/-! ### 1. Phase-Space Divergence of Velocity-Independent Curl Forces -/

/-- Phase-space divergence `∇_r · v + ∇_v · F(r)` of the first-order system
`r' = v`, `v' = F(r)` on `ℝ² × ℝ²` for a planar force field `F : ℝ × ℝ → ℝ × ℝ`
depending only on position `(x, y)` (extended trivially to velocity `(vx, vy)`). -/
def phaseSpaceDivergence (F : ℝ × ℝ → ℝ × ℝ) (x y vx vy : ℝ) : ℝ :=
  partialFst (fun _ : ℝ × ℝ ↦ vx) (x, y) +
    partialSnd (fun _ : ℝ × ℝ ↦ vy) (x, y) +
    partialFst (fun _ : ℝ × ℝ ↦ (F (x, y)).1) (vx, vy) +
    partialSnd (fun _ : ℝ × ℝ ↦ (F (x, y)).2) (vx, vy)

/-- A velocity-independent positional force field `F(x, y)` has identically vanishing
phase-space divergence, preserving phase-space volume without attractors. -/
theorem phaseSpaceDivergence_eq_zero (F : ℝ × ℝ → ℝ × ℝ) (x y vx vy : ℝ) :
    phaseSpaceDivergence F x y vx vy = 0 := by
  simp [phaseSpaceDivergence]

/-! ### 2. Classical Kapitza Lagrangian, Equations of Motion, and First Integrals -/

/-- Non-relativistic Kapitza Lagrangian
`L(x, y, vx, vy) = (1/2) * (vx^2 - vy^2) - (1/2) * k * (x^2 - y^2) - b * x * y`
with indefinite kinetic signature `(+, -)` and symmetric saddle-plus-shear potential. -/
def kapitzaLagrangian (k b x y vx vy : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (vx ^ 2 - vy ^ 2) - (1 / 2 : ℝ) * k * (x ^ 2 - y ^ 2) - b * x * y

/-- Predicate asserting that a trajectory `(x, y) : ℝ → ℝ × ℝ` satisfies the non-relativistic
Kapitza equations `x'' + k * x + b * y = 0` and `y'' + k * y - b * x = 0`. -/
def IsClassicalKapitzaSolution (k b : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    deriv (deriv x) t + k * x t + b * y t = 0 ∧
      deriv (deriv y) t + k * y t - b * x t = 0

/-- Euler–Lagrange equations of `kapitzaLagrangian`: for any `C²` planar trajectory `(x, y)`,
`d/dt (∂L/∂vx) = ∂L/∂x` and `d/dt (∂L/∂vy) = ∂L/∂y` are equivalent to
`IsClassicalKapitzaSolution k b x y`. -/
theorem eulerLagrange_kapitzaLagrangian (k b : ℝ) {x y : ℝ → ℝ}
    (_hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y) :
    (∀ t : ℝ,
      deriv (fun s ↦ deriv (fun u ↦ kapitzaLagrangian k b (x s) (y s) u (deriv y s))
        (deriv x s)) t =
      deriv (fun q ↦ kapitzaLagrangian k b q (y t) (deriv x t) (deriv y t)) (x t) ∧
      deriv (fun s ↦ deriv (fun v ↦ kapitzaLagrangian k b (x s) (y s) (deriv x s) v)
        (deriv y s)) t =
      deriv (fun q ↦ kapitzaLagrangian k b (x t) q (deriv x t) (deriv y t)) (y t)) ↔
    IsClassicalKapitzaSolution k b x y := by
  have hy1 : Differentiable ℝ (deriv y) := (hy.iterate_deriv' 1 1).differentiable one_ne_zero
  have hpx (s : ℝ) :
      deriv (fun u ↦ kapitzaLagrangian k b (x s) (y s) u (deriv y s)) (deriv x s) =
        deriv x s := by
    have hd : HasDerivAt (fun u ↦ kapitzaLagrangian k b (x s) (y s) u (deriv y s))
        (deriv x s) (deriv x s) := by
      refine ((hasDerivAt_poly2 (1 / 2 : ℝ) 0
        (-(1 / 2 : ℝ) * (deriv y s) ^ 2 - (1 / 2 : ℝ) * k * ((x s) ^ 2 - (y s) ^ 2) -
          b * x s * y s) (deriv x s)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun u ↦ ?_))).congr_deriv (by ring)
      unfold kapitzaLagrangian
      ring
    exact hd.deriv
  have hpy (s : ℝ) :
      deriv (fun v ↦ kapitzaLagrangian k b (x s) (y s) (deriv x s) v) (deriv y s) =
        -deriv y s := by
    have hd : HasDerivAt (fun v ↦ kapitzaLagrangian k b (x s) (y s) (deriv x s) v)
        (-deriv y s) (deriv y s) := by
      refine ((hasDerivAt_poly2 (-(1 / 2 : ℝ)) 0
        ((1 / 2 : ℝ) * (deriv x s) ^ 2 - (1 / 2 : ℝ) * k * ((x s) ^ 2 - (y s) ^ 2) -
          b * x s * y s) (deriv y s)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun v ↦ ?_))).congr_deriv (by ring)
      unfold kapitzaLagrangian
      ring
    exact hd.deriv
  have hqx (t : ℝ) :
      deriv (fun q ↦ kapitzaLagrangian k b q (y t) (deriv x t) (deriv y t)) (x t) =
        -(k * x t + b * y t) := by
    have hd : HasDerivAt (fun q ↦ kapitzaLagrangian k b q (y t) (deriv x t) (deriv y t))
        (-(k * x t + b * y t)) (x t) := by
      refine ((hasDerivAt_poly2 (-(1 / 2 : ℝ) * k) (-b * y t)
        ((1 / 2 : ℝ) * ((deriv x t) ^ 2 - (deriv y t) ^ 2) + (1 / 2 : ℝ) * k * (y t) ^ 2)
        (x t)).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun q ↦ ?_))).congr_deriv
        (by ring)
      unfold kapitzaLagrangian
      ring
    exact hd.deriv
  have hqy (t : ℝ) :
      deriv (fun q ↦ kapitzaLagrangian k b (x t) q (deriv x t) (deriv y t)) (y t) =
        k * y t - b * x t := by
    have hd : HasDerivAt (fun q ↦ kapitzaLagrangian k b (x t) q (deriv x t) (deriv y t))
        (k * y t - b * x t) (y t) := by
      refine ((hasDerivAt_poly2 ((1 / 2 : ℝ) * k) (-b * x t)
        ((1 / 2 : ℝ) * ((deriv x t) ^ 2 - (deriv y t) ^ 2) - (1 / 2 : ℝ) * k * (x t) ^ 2)
        (y t)).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun q ↦ ?_))).congr_deriv
        (by ring)
      unfold kapitzaLagrangian
      ring
    exact hd.deriv
  have hneg (t : ℝ) : deriv (fun s ↦ -deriv y s) t = -deriv (deriv y) t :=
    (hy1.differentiableAt.hasDerivAt.neg).deriv
  simp only [hpx, hpy, hqx, hqy, hneg, IsClassicalKapitzaSolution]
  refine forall_congr' fun t ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Classical Kapitza Hamiltonian
`H_0(x, y, px, py) = (1/2) * (px^2 - py^2) + (1/2) * k * (x^2 - y^2) + b * x * y`. -/
def kapitzaHamiltonian (k b x y px py : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (px ^ 2 - py ^ 2) + (1 / 2 : ℝ) * k * (x ^ 2 - y ^ 2) + b * x * y

/-- Second (Fradkin-type) quadratic first integral of the non-relativistic Kapitza system:
`I_0(x, y, px, py) = px * py + (1/2) * b * (x^2 - y^2) - k * x * y`. -/
def kapitzaFradkinInvariant (k b x y px py : ℝ) : ℝ :=
  px * py + (1 / 2 : ℝ) * b * (x ^ 2 - y ^ 2) - k * x * y

/-- Conservation of the Kapitza Hamiltonian `H_0` along any `C²` solution `(x, y)` of the
non-relativistic Kapitza equation (with canonical momenta `px = x'`, `py = -y'`). -/
theorem deriv_kapitzaHamiltonian_eq_zero (k b : ℝ) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hsol : IsClassicalKapitzaSolution k b x y) (t : ℝ) :
    deriv (fun s ↦ kapitzaHamiltonian k b (x s) (y s) (deriv x s) (-deriv y s)) t = 0 := by
  have hx0 : DifferentiableAt ℝ x t := (hx.differentiable (by norm_num)).differentiableAt
  have hy0 : DifferentiableAt ℝ y t := (hy.differentiable (by norm_num)).differentiableAt
  have hx1 : DifferentiableAt ℝ (deriv x) t :=
    ((hx.iterate_deriv' 1 1).differentiable one_ne_zero).differentiableAt
  have hy1 : DifferentiableAt ℝ (deriv y) t :=
    ((hy.iterate_deriv' 1 1).differentiable one_ne_zero).differentiableAt
  have h1 : HasDerivAt (fun s ↦ (deriv x s) ^ 2) (2 * deriv x t * deriv (deriv x) t) t := by
    refine (hx1.hasDerivAt.pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have h2 : HasDerivAt (fun s ↦ (-deriv y s) ^ 2) (2 * deriv y t * deriv (deriv y) t) t := by
    have hsq : (fun s ↦ (-deriv y s) ^ 2) = (fun s ↦ (deriv y s) ^ 2) := by
      ext s
      ring
    rw [hsq]
    refine (hy1.hasDerivAt.pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have h3 : HasDerivAt (fun s ↦ (x s) ^ 2) (2 * x t * deriv x t) t := by
    refine (hx0.hasDerivAt.pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have h4 : HasDerivAt (fun s ↦ (y s) ^ 2) (2 * y t * deriv y t) t := by
    refine (hy0.hasDerivAt.pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have h5 : HasDerivAt (fun s ↦ b * x s * y s)
      (b * deriv x t * y t + b * x t * deriv y t) t :=
    (hx0.hasDerivAt.const_mul b).mul hy0.hasDerivAt
  have htot : HasDerivAt
      (fun s ↦ kapitzaHamiltonian k b (x s) (y s) (deriv x s) (-deriv y s))
      ((1 / 2 : ℝ) * (2 * deriv x t * deriv (deriv x) t -
          2 * deriv y t * deriv (deriv y) t) +
        (1 / 2 : ℝ) * k * (2 * x t * deriv x t - 2 * y t * deriv y t) +
        (b * deriv x t * y t + b * x t * deriv y t)) t := by
    unfold kapitzaHamiltonian
    exact ((h1.sub h2).const_mul (1 / 2 : ℝ)).add
      ((h3.sub h4).const_mul ((1 / 2 : ℝ) * k)) |>.add h5
  obtain ⟨hEx, hEy⟩ := hsol t
  rw [htot.deriv]
  linear_combination deriv x t * hEx - deriv y t * hEy

/-- Conservation of the Fradkin-type invariant `I_0` along any `C²` solution `(x, y)` of the
non-relativistic Kapitza equation (with canonical momenta `px = x'`, `py = -y'`). -/
theorem deriv_kapitzaFradkinInvariant_eq_zero (k b : ℝ) {x y : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hsol : IsClassicalKapitzaSolution k b x y) (t : ℝ) :
    deriv (fun s ↦ kapitzaFradkinInvariant k b (x s) (y s) (deriv x s) (-deriv y s)) t = 0 := by
  have hx0 : DifferentiableAt ℝ x t := (hx.differentiable (by norm_num)).differentiableAt
  have hy0 : DifferentiableAt ℝ y t := (hy.differentiable (by norm_num)).differentiableAt
  have hx1 : DifferentiableAt ℝ (deriv x) t :=
    ((hx.iterate_deriv' 1 1).differentiable one_ne_zero).differentiableAt
  have hy1 : DifferentiableAt ℝ (deriv y) t :=
    ((hy.iterate_deriv' 1 1).differentiable one_ne_zero).differentiableAt
  have h1 : HasDerivAt (fun s ↦ deriv x s * (-deriv y s))
      (deriv (deriv x) t * (-deriv y t) + deriv x t * (-deriv (deriv y) t)) t :=
    hx1.hasDerivAt.mul hy1.hasDerivAt.neg
  have h2 : HasDerivAt (fun s ↦ (x s) ^ 2) (2 * x t * deriv x t) t := by
    refine (hx0.hasDerivAt.pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have h3 : HasDerivAt (fun s ↦ (y s) ^ 2) (2 * y t * deriv y t) t := by
    refine (hy0.hasDerivAt.pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have h4 : HasDerivAt (fun s ↦ k * x s * y s)
      (k * deriv x t * y t + k * x t * deriv y t) t :=
    (hx0.hasDerivAt.const_mul k).mul hy0.hasDerivAt
  have htot : HasDerivAt
      (fun s ↦ kapitzaFradkinInvariant k b (x s) (y s) (deriv x s) (-deriv y s))
      ((deriv (deriv x) t * (-deriv y t) + deriv x t * (-deriv (deriv y) t)) +
        (1 / 2 : ℝ) * b * (2 * x t * deriv x t - 2 * y t * deriv y t) -
        (k * deriv x t * y t + k * x t * deriv y t)) t := by
    unfold kapitzaFradkinInvariant
    exact (h1.add ((h2.sub h3).const_mul ((1 / 2 : ℝ) * b))).sub h4
  obtain ⟨hEx, hEy⟩ := hsol t
  rw [htot.deriv]
  linear_combination (-deriv y t) * hEx - deriv x t * hEy

/-! ### 3. Berry–Shukla Quadratic Hamiltonian Curl Forces -/

/-- General planar quadratic potential `U(x, y) = (1/2) * a * x^2 + b * x * y + (1/2) * c * y^2`. -/
def quadraticPotential (a b c x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a * x ^ 2 + b * x * y + (1 / 2 : ℝ) * c * y ^ 2

/-- Defining equation for `quadraticPotential`. -/
theorem quadraticPotential_def (a b c x y : ℝ) :
    quadraticPotential a b c x y =
      (1 / 2 : ℝ) * a * x ^ 2 + b * x * y + (1 / 2 : ℝ) * c * y ^ 2 := rfl

/-- Berry–Shukla quadratic Hamiltonian
`H(x, y, px, py) = (1/2) * α * px^2 + β * px * py + (1/2) * γ * py^2 + U(x, y)`. -/
def berryShuklaHamiltonian (α β γ a b c x y px py : ℝ) : ℝ :=
  (1 / 2 : ℝ) * α * px ^ 2 + β * px * py + (1 / 2 : ℝ) * γ * py ^ 2 +
    quadraticPotential a b c x y

/-- Planar positional force field `F = (F_x, F_y)` induced by the Berry–Shukla quadratic
Hamiltonian `H`: `F_x = -α ∂_x U - β ∂_y U` and `F_y = -β ∂_x U - γ ∂_y U`. -/
def berryShuklaForce (α β γ a b c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-α * partialFst (fun q : ℝ × ℝ ↦ quadraticPotential a b c q.1 q.2) p -
      β * partialSnd (fun q : ℝ × ℝ ↦ quadraticPotential a b c q.1 q.2) p,
   -β * partialFst (fun q : ℝ × ℝ ↦ quadraticPotential a b c q.1 q.2) p -
      γ * partialSnd (fun q : ℝ × ℝ ↦ quadraticPotential a b c q.1 q.2) p)

/-- Scalar planar curl `∂_x F_y - ∂_y F_x` of a planar vector field `F : ℝ × ℝ → ℝ × ℝ`. -/
def planarCurl (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  partialFst (fun q : ℝ × ℝ ↦ (F q).2) p - partialSnd (fun q : ℝ × ℝ ↦ (F q).1) p

/-- First-order partial derivative of `quadraticPotential`. -/
theorem partialFst_quadraticPotential (a b c x y : ℝ) :
    partialFst (fun q : ℝ × ℝ ↦ quadraticPotential a b c q.1 q.2) (x, y) = a * x + b * y := by
  have hd : HasDerivAt (fun u ↦ quadraticPotential a b c u y) (a * x + b * y) x := by
    refine ((hasDerivAt_poly2 ((1 / 2 : ℝ) * a) (b * y) ((1 / 2 : ℝ) * c * y ^ 2)
      x).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun u ↦ ?_))).congr_deriv
      (by ring)
    unfold quadraticPotential
    ring
  rw [partialFst_def, hd.deriv]

/-- Second partial derivative of `quadraticPotential`. -/
theorem partialSnd_quadraticPotential (a b c x y : ℝ) :
    partialSnd (fun q : ℝ × ℝ ↦ quadraticPotential a b c q.1 q.2) (x, y) = b * x + c * y := by
  have hd : HasDerivAt (fun v ↦ quadraticPotential a b c x v) (b * x + c * y) y := by
    refine ((hasDerivAt_poly2 ((1 / 2 : ℝ) * c) (b * x) ((1 / 2 : ℝ) * a * x ^ 2)
      y).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun v ↦ ?_))).congr_deriv
      (by ring)
    unfold quadraticPotential
    ring
  rw [partialSnd_def, hd.deriv]

/-- Explicit linear formula for `berryShuklaForce`. -/
theorem berryShuklaForce_apply (α β γ a b c x y : ℝ) :
    berryShuklaForce α β γ a b c (x, y) =
      (-α * (a * x + b * y) - β * (b * x + c * y),
       -β * (a * x + b * y) - γ * (b * x + c * y)) := by
  simp [berryShuklaForce, partialFst_quadraticPotential, partialSnd_quadraticPotential]

/-- The planar curl of `berryShuklaForce` equals `(α - γ) * b + β * (c - a)`. -/
theorem planarCurl_berryShuklaForce (α β γ a b c x y : ℝ) :
    planarCurl (berryShuklaForce α β γ a b c) (x, y) = (α - γ) * b + β * (c - a) := by
  have h1 : HasDerivAt (fun u ↦ (berryShuklaForce α β γ a b c (u, y)).2)
      (-β * a - γ * b) x := by
    refine ((hasDerivAt_poly2 0 (-β * a - γ * b) (-β * b * y - γ * c * y)
      x).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun u ↦ ?_))).congr_deriv
      (by ring)
    simp only [berryShuklaForce_apply]
    ring
  have h2 : HasDerivAt (fun v ↦ (berryShuklaForce α β γ a b c (x, v)).1)
      (-α * b - β * c) y := by
    refine ((hasDerivAt_poly2 0 (-α * b - β * c) (-α * a * x - β * b * x)
      y).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun v ↦ ?_))).congr_deriv
      (by ring)
    simp only [berryShuklaForce_apply]
    ring
  rw [planarCurl, partialFst_def, partialSnd_def, h1.deriv, h2.deriv]
  ring

/-- Necessary and sufficient condition for the Berry–Shukla force field to have non-zero curl:
`planarCurl ≠ 0 ↔ (α - γ) * b + β * (c - a) ≠ 0`. In particular, for `β = 0, α = 1, γ = -1`,
this reduces to `2 * b ≠ 0`, and for `β ≠ 0, c = -a`, to `-2 * a * β ≠ 0`. -/
theorem planarCurl_berryShuklaForce_ne_zero_iff (α β γ a b c x y : ℝ) :
    planarCurl (berryShuklaForce α β γ a b c) (x, y) ≠ 0 ↔
      (α - γ) * b + β * (c - a) ≠ 0 := by
  rw [planarCurl_berryShuklaForce]

/-- Specialization `α = 1, β = 0, γ = -1, a = 1, c = -1` recovers the normalized Kapitza
Hamiltonian `H = (1/2) * (px^2 - py^2) + (1/2) * (x^2 - y^2) + b * x * y`. -/
theorem berryShuklaHamiltonian_kapitzaSpec (b x y px py : ℝ) :
    berryShuklaHamiltonian 1 0 (-1) 1 b (-1) x y px py =
      kapitzaHamiltonian 1 b x y px py := by
  unfold berryShuklaHamiltonian quadraticPotential kapitzaHamiltonian
  ring

/-! ### 4. Rotating Saddle Potential and Equations of Motion -/

/-- Static planar saddle potential `U_0(x, y) = (1/2) * (x^2 - y^2)`. -/
def saddlePotential (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ^ 2 - y ^ 2)

/-- Planar rotation action `(x, y) ↦ (x cos θ + y sin θ, -x sin θ + y cos θ)` corresponding
to the matrix `R(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]`. -/
def rotationMatrix (θ x y : ℝ) : ℝ × ℝ :=
  (x * Real.cos θ + y * Real.sin θ, -x * Real.sin θ + y * Real.cos θ)

/-- Rotating saddle potential `U(x, y, t) = Λ * U_0(R(ω t)(x, y))` with coupling `Λ`. -/
def rotatedSaddlePotential (Λ ω x y t : ℝ) : ℝ :=
  Λ * saddlePotential (rotationMatrix (ω * t) x y).1 (rotationMatrix (ω * t) x y).2

/-- Trigonometric double-angle expansion of the rotating saddle potential:
`U(x, y, t) = (Λ / 2) * ((x^2 - y^2) * cos(2 * ω * t) + 2 * x * y * sin(2 * ω * t))`. -/
theorem rotatedSaddlePotential_eq_trig (Λ ω x y t : ℝ) :
    rotatedSaddlePotential Λ ω x y t =
      (Λ / 2 : ℝ) * ((x ^ 2 - y ^ 2) * Real.cos (2 * (ω * t)) +
        2 * x * y * Real.sin (2 * (ω * t))) := by
  unfold rotatedSaddlePotential saddlePotential rotationMatrix
  have hcos : Real.cos (2 * (ω * t)) = Real.cos (ω * t) ^ 2 - Real.sin (ω * t) ^ 2 := by
    have h1 := Real.cos_two_mul (ω * t)
    have h2 := Real.sin_sq_add_cos_sq (ω * t)
    linarith
  have hsin : Real.sin (2 * (ω * t)) = 2 * Real.sin (ω * t) * Real.cos (ω * t) :=
    Real.sin_two_mul (ω * t)
  rw [hcos, hsin]
  ring

/-- Lagrangian of the non-relativistic rotating saddle potential:
`L_{rotsaddle} = (1/2) * (vx^2 - vy^2) - (Λ / 2) * ((x^2 - y^2) cos(2ωt) + 2xy sin(2ωt))`. -/
def rotatingSaddleLagrangian (Λ ω x y vx vy t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (vx ^ 2 - vy ^ 2) - rotatedSaddlePotential Λ ω x y t

/-- Predicate asserting that `(x, y)` satisfies the rotating saddle equations of motion
`x'' + Λ x cos(2ωt) + Λ y sin(2ωt) = 0`, `y'' + Λ y cos(2ωt) - Λ x sin(2ωt) = 0`. -/
def IsRotatingSaddleSolution (Λ ω : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    deriv (deriv x) t + Λ * x t * Real.cos (2 * (ω * t)) +
      Λ * y t * Real.sin (2 * (ω * t)) = 0 ∧
    deriv (deriv y) t + Λ * y t * Real.cos (2 * (ω * t)) -
      Λ * x t * Real.sin (2 * (ω * t)) = 0

/-- Euler–Lagrange equations for `rotatingSaddleLagrangian` are equivalent to
`IsRotatingSaddleSolution Λ ω x y`. -/
theorem eulerLagrange_rotatingSaddleLagrangian (Λ ω : ℝ) {x y : ℝ → ℝ}
    (_hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y) :
    (∀ t : ℝ,
      deriv (fun s ↦ deriv (fun u ↦ rotatingSaddleLagrangian Λ ω (x s) (y s) u (deriv y s) s)
        (deriv x s)) t =
      deriv (fun q ↦ rotatingSaddleLagrangian Λ ω q (y t) (deriv x t) (deriv y t) t) (x t) ∧
      deriv (fun s ↦ deriv (fun v ↦ rotatingSaddleLagrangian Λ ω (x s) (y s) (deriv x s) v s)
        (deriv y s)) t =
      deriv (fun q ↦ rotatingSaddleLagrangian Λ ω (x t) q (deriv x t) (deriv y t) t) (y t)) ↔
    IsRotatingSaddleSolution Λ ω x y := by
  have hy1 : Differentiable ℝ (deriv y) := (hy.iterate_deriv' 1 1).differentiable one_ne_zero
  have hpx (s : ℝ) :
      deriv (fun u ↦ rotatingSaddleLagrangian Λ ω (x s) (y s) u (deriv y s) s) (deriv x s) =
        deriv x s := by
    have hd : HasDerivAt (fun u ↦ rotatingSaddleLagrangian Λ ω (x s) (y s) u (deriv y s) s)
        (deriv x s) (deriv x s) := by
      refine ((hasDerivAt_poly2 (1 / 2 : ℝ) 0
        (-(1 / 2 : ℝ) * (deriv y s) ^ 2 - rotatedSaddlePotential Λ ω (x s) (y s) s)
        (deriv x s)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun u ↦ ?_))).congr_deriv (by ring)
      unfold rotatingSaddleLagrangian
      ring
    exact hd.deriv
  have hpy (s : ℝ) :
      deriv (fun v ↦ rotatingSaddleLagrangian Λ ω (x s) (y s) (deriv x s) v s) (deriv y s) =
        -deriv y s := by
    have hd : HasDerivAt (fun v ↦ rotatingSaddleLagrangian Λ ω (x s) (y s) (deriv x s) v s)
        (-deriv y s) (deriv y s) := by
      refine ((hasDerivAt_poly2 (-(1 / 2 : ℝ)) 0
        ((1 / 2 : ℝ) * (deriv x s) ^ 2 - rotatedSaddlePotential Λ ω (x s) (y s) s)
        (deriv y s)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun v ↦ ?_))).congr_deriv (by ring)
      unfold rotatingSaddleLagrangian
      ring
    exact hd.deriv
  have hqx (t : ℝ) :
      deriv (fun q ↦ rotatingSaddleLagrangian Λ ω q (y t) (deriv x t) (deriv y t) t) (x t) =
        -(Λ * x t * Real.cos (2 * (ω * t)) + Λ * y t * Real.sin (2 * (ω * t))) := by
    have hd : HasDerivAt
        (fun q ↦ rotatingSaddleLagrangian Λ ω q (y t) (deriv x t) (deriv y t) t)
        (-(Λ * x t * Real.cos (2 * (ω * t)) + Λ * y t * Real.sin (2 * (ω * t)))) (x t) := by
      refine ((hasDerivAt_poly2 (-(Λ / 2 : ℝ) * Real.cos (2 * (ω * t)))
        (-Λ * y t * Real.sin (2 * (ω * t)))
        ((1 / 2 : ℝ) * ((deriv x t) ^ 2 - (deriv y t) ^ 2) +
          (Λ / 2 : ℝ) * (y t) ^ 2 * Real.cos (2 * (ω * t)))
        (x t)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun q ↦ ?_))).congr_deriv (by ring)
      simp only [rotatingSaddleLagrangian, rotatedSaddlePotential_eq_trig]
      ring
    exact hd.deriv
  have hqy (t : ℝ) :
      deriv (fun q ↦ rotatingSaddleLagrangian Λ ω (x t) q (deriv x t) (deriv y t) t) (y t) =
        Λ * y t * Real.cos (2 * (ω * t)) - Λ * x t * Real.sin (2 * (ω * t)) := by
    have hd : HasDerivAt
        (fun q ↦ rotatingSaddleLagrangian Λ ω (x t) q (deriv x t) (deriv y t) t)
        (Λ * y t * Real.cos (2 * (ω * t)) - Λ * x t * Real.sin (2 * (ω * t))) (y t) := by
      refine ((hasDerivAt_poly2 ((Λ / 2 : ℝ) * Real.cos (2 * (ω * t)))
        (-Λ * x t * Real.sin (2 * (ω * t)))
        ((1 / 2 : ℝ) * ((deriv x t) ^ 2 - (deriv y t) ^ 2) -
          (Λ / 2 : ℝ) * (x t) ^ 2 * Real.cos (2 * (ω * t)))
        (y t)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun q ↦ ?_))).congr_deriv (by ring)
      simp only [rotatingSaddleLagrangian, rotatedSaddlePotential_eq_trig]
      ring
    exact hd.deriv
  have hneg (t : ℝ) : deriv (fun s ↦ -deriv y s) t = -deriv (deriv y) t :=
    (hy1.differentiableAt.hasDerivAt.neg).deriv
  simp only [hpx, hpy, hqx, hqy, hneg, IsRotatingSaddleSolution]
  refine forall_congr' fun t ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-! ### 5. Higher-Order (Monkey) Saddle and Generalized Kapitza Equations -/

/-- Real part of `(x + i y)^3`: `g_2(x, y) = x^3 - 3 x y^2`. -/
def monkeySaddleRe (x y : ℝ) : ℝ :=
  x ^ 3 - 3 * x * y ^ 2

/-- Defining equation for `monkeySaddleRe`. -/
theorem monkeySaddleRe_def (x y : ℝ) :
    monkeySaddleRe x y = x ^ 3 - 3 * x * y ^ 2 := rfl

/-- Imaginary part of `(x + i y)^3`: `g_2^R(x, y) = 3 x^2 y - y^3`. -/
def monkeySaddleIm (x y : ℝ) : ℝ :=
  3 * x ^ 2 * y - y ^ 3

/-- Defining equation for `monkeySaddleIm`. -/
theorem monkeySaddleIm_def (x y : ℝ) :
    monkeySaddleIm x y = 3 * x ^ 2 * y - y ^ 3 := rfl

/-- Identity `monkeySaddleRe x y = ((x : ℂ) + y * I) ^ 3 |>.re`. -/
theorem monkeySaddleRe_eq_complex_re (x y : ℝ) :
    monkeySaddleRe x y = (((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).re := by
  simp [monkeySaddleRe, pow_three]
  ring

/-- Identity `monkeySaddleIm x y = ((x : ℂ) + y * I) ^ 3 |>.im`. -/
theorem monkeySaddleIm_eq_complex_im (x y : ℝ) :
    monkeySaddleIm x y = (((x : ℂ) + (y : ℂ) * Complex.I) ^ 3).im := by
  simp [monkeySaddleIm, pow_three]
  ring

/-- Degree-3 monkey saddle potential
`U_3(x, y) = (1/3) * (k_1 * g_2(x, y) + k_2 * g_2^R(x, y))`. -/
def monkeySaddlePotential (k1 k2 x y : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (k1 * monkeySaddleRe x y + k2 * monkeySaddleIm x y)

/-- Defining equation for `monkeySaddlePotential`. -/
theorem monkeySaddlePotential_def (k1 k2 x y : ℝ) :
    monkeySaddlePotential k1 k2 x y =
      (1 / 3 : ℝ) * (k1 * monkeySaddleRe x y + k2 * monkeySaddleIm x y) := rfl

/-- Non-relativistic Lagrangian for the monkey saddle potential:
`L = (1/2) * (vx^2 - vy^2) - U_3(x, y)`. -/
def monkeySaddleLagrangian (k1 k2 x y vx vy : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (vx ^ 2 - vy ^ 2) - monkeySaddlePotential k1 k2 x y

/-- Predicate asserting that `(x, y)` satisfies the generalized Kapitza equations associated
to the degree-3 monkey saddle:
`x'' + k_1 (x^2 - y^2) + 2 k_2 x y = 0` and `y'' + 2 k_1 x y - k_2 (x^2 - y^2) = 0`. -/
def IsMonkeySaddleKapitzaSolution (k1 k2 : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    deriv (deriv x) t + k1 * ((x t) ^ 2 - (y t) ^ 2) + 2 * k2 * x t * y t = 0 ∧
      deriv (deriv y) t + 2 * k1 * x t * y t - k2 * ((x t) ^ 2 - (y t) ^ 2) = 0

/-- First partial derivative of `monkeySaddlePotential`. -/
theorem partialFst_monkeySaddlePotential (k1 k2 x y : ℝ) :
    partialFst (fun q : ℝ × ℝ ↦ monkeySaddlePotential k1 k2 q.1 q.2) (x, y) =
      k1 * (x ^ 2 - y ^ 2) + 2 * k2 * x * y := by
  have hd : HasDerivAt (fun u ↦ monkeySaddlePotential k1 k2 u y)
      (k1 * (x ^ 2 - y ^ 2) + 2 * k2 * x * y) x := by
    refine ((hasDerivAt_poly3 ((1 / 3 : ℝ) * k1) (k2 * y) (-k1 * y ^ 2)
      (-(1 / 3 : ℝ) * k2 * y ^ 3) x).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun u ↦ ?_))).congr_deriv (by ring)
    unfold monkeySaddlePotential monkeySaddleRe monkeySaddleIm
    ring
  rw [partialFst_def, hd.deriv]

/-- Second partial derivative of `monkeySaddlePotential`. -/
theorem partialSnd_monkeySaddlePotential (k1 k2 x y : ℝ) :
    partialSnd (fun q : ℝ × ℝ ↦ monkeySaddlePotential k1 k2 q.1 q.2) (x, y) =
      -2 * k1 * x * y + k2 * (x ^ 2 - y ^ 2) := by
  have hd : HasDerivAt (fun v ↦ monkeySaddlePotential k1 k2 x v)
      (-2 * k1 * x * y + k2 * (x ^ 2 - y ^ 2)) y := by
    refine ((hasDerivAt_poly3 (-(1 / 3 : ℝ) * k2) (-k1 * x) (k2 * x ^ 2)
      ((1 / 3 : ℝ) * k1 * x ^ 3) y).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun v ↦ ?_))).congr_deriv (by ring)
    unfold monkeySaddlePotential monkeySaddleRe monkeySaddleIm
    ring
  rw [partialSnd_def, hd.deriv]

/-- Euler–Lagrange equations of `monkeySaddleLagrangian` are equivalent to
`IsMonkeySaddleKapitzaSolution k1 k2 x y`. -/
theorem eulerLagrange_monkeySaddleLagrangian (k1 k2 : ℝ) {x y : ℝ → ℝ}
    (_hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y) :
    (∀ t : ℝ,
      deriv (fun s ↦ deriv (fun u ↦ monkeySaddleLagrangian k1 k2 (x s) (y s) u (deriv y s))
        (deriv x s)) t =
      deriv (fun q ↦ monkeySaddleLagrangian k1 k2 q (y t) (deriv x t) (deriv y t)) (x t) ∧
      deriv (fun s ↦ deriv (fun v ↦ monkeySaddleLagrangian k1 k2 (x s) (y s) (deriv x s) v)
        (deriv y s)) t =
      deriv (fun q ↦ monkeySaddleLagrangian k1 k2 (x t) q (deriv x t) (deriv y t)) (y t)) ↔
    IsMonkeySaddleKapitzaSolution k1 k2 x y := by
  have hy1 : Differentiable ℝ (deriv y) := (hy.iterate_deriv' 1 1).differentiable one_ne_zero
  have hpx (s : ℝ) :
      deriv (fun u ↦ monkeySaddleLagrangian k1 k2 (x s) (y s) u (deriv y s)) (deriv x s) =
        deriv x s := by
    have hd : HasDerivAt (fun u ↦ monkeySaddleLagrangian k1 k2 (x s) (y s) u (deriv y s))
        (deriv x s) (deriv x s) := by
      refine ((hasDerivAt_poly2 (1 / 2 : ℝ) 0
        (-(1 / 2 : ℝ) * (deriv y s) ^ 2 - monkeySaddlePotential k1 k2 (x s) (y s))
        (deriv x s)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun u ↦ ?_))).congr_deriv (by ring)
      unfold monkeySaddleLagrangian
      ring
    exact hd.deriv
  have hpy (s : ℝ) :
      deriv (fun v ↦ monkeySaddleLagrangian k1 k2 (x s) (y s) (deriv x s) v) (deriv y s) =
        -deriv y s := by
    have hd : HasDerivAt (fun v ↦ monkeySaddleLagrangian k1 k2 (x s) (y s) (deriv x s) v)
        (-deriv y s) (deriv y s) := by
      refine ((hasDerivAt_poly2 (-(1 / 2 : ℝ)) 0
        ((1 / 2 : ℝ) * (deriv x s) ^ 2 - monkeySaddlePotential k1 k2 (x s) (y s))
        (deriv y s)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun v ↦ ?_))).congr_deriv (by ring)
      unfold monkeySaddleLagrangian
      ring
    exact hd.deriv
  have hqx (t : ℝ) :
      deriv (fun q ↦ monkeySaddleLagrangian k1 k2 q (y t) (deriv x t) (deriv y t)) (x t) =
        -(k1 * ((x t) ^ 2 - (y t) ^ 2) + 2 * k2 * x t * y t) := by
    have hd : HasDerivAt (fun q ↦ monkeySaddleLagrangian k1 k2 q (y t) (deriv x t) (deriv y t))
        (-(k1 * ((x t) ^ 2 - (y t) ^ 2) + 2 * k2 * x t * y t)) (x t) := by
      refine ((hasDerivAt_poly3 (-(1 / 3 : ℝ) * k1) (-k2 * y t) (k1 * (y t) ^ 2)
        ((1 / 2 : ℝ) * ((deriv x t) ^ 2 - (deriv y t) ^ 2) + (1 / 3 : ℝ) * k2 * (y t) ^ 3)
        (x t)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun q ↦ ?_))).congr_deriv (by ring)
      unfold monkeySaddleLagrangian monkeySaddlePotential monkeySaddleRe monkeySaddleIm
      ring
    exact hd.deriv
  have hqy (t : ℝ) :
      deriv (fun q ↦ monkeySaddleLagrangian k1 k2 (x t) q (deriv x t) (deriv y t)) (y t) =
        -(-2 * k1 * x t * y t + k2 * ((x t) ^ 2 - (y t) ^ 2)) := by
    have hd : HasDerivAt (fun q ↦ monkeySaddleLagrangian k1 k2 (x t) q (deriv x t) (deriv y t))
        (-(-2 * k1 * x t * y t + k2 * ((x t) ^ 2 - (y t) ^ 2))) (y t) := by
      refine ((hasDerivAt_poly3 ((1 / 3 : ℝ) * k2) (k1 * x t) (-k2 * (x t) ^ 2)
        ((1 / 2 : ℝ) * ((deriv x t) ^ 2 - (deriv y t) ^ 2) - (1 / 3 : ℝ) * k1 * (x t) ^ 3)
        (y t)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq (funext fun q ↦ ?_))).congr_deriv (by ring)
      unfold monkeySaddleLagrangian monkeySaddlePotential monkeySaddleRe monkeySaddleIm
      ring
    exact hd.deriv
  have hneg (t : ℝ) : deriv (fun s ↦ -deriv y s) t = -deriv (deriv y) t :=
    (hy1.differentiableAt.hasDerivAt.neg).deriv
  simp only [hpx, hpy, hqx, hqy, hneg, IsMonkeySaddleKapitzaSolution]
  refine forall_congr' fun t ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-! ### 6. Intended-Domain Non-Vacuity Benchmarks -/

/-- Non-degenerate oscillatory solution `(x(t), y(t)) = (cos t, sin t)` of the classical Kapitza
system at `k = 1, b = 0`, verifying joint consistency of `IsClassicalKapitzaSolution` and
evaluation of `kapitzaHamiltonian`, alongside a non-zero curl witness (`planarCurl ≠ 0`). -/
theorem kapitza_oscillatory_witness :
    IsClassicalKapitzaSolution 1 0 Real.cos Real.sin ∧
      kapitzaHamiltonian 1 0 (Real.cos 0) (Real.sin 0)
        (deriv Real.cos 0) (-deriv Real.sin 0) = 0 ∧
      planarCurl (berryShuklaForce 1 0 (-1) 1 1 (-1)) (0, 0) = 2 := by
  refine ⟨fun t ↦ ?_, ?_, ?_⟩
  · have hc : deriv Real.cos = fun s ↦ -Real.sin s := by
      ext s
      exact Real.deriv_cos
    have hs : deriv Real.sin = Real.cos := Real.deriv_sin
    have hneg : deriv (fun s ↦ -Real.sin s) t = -deriv Real.sin t :=
      (Real.differentiable_sin.differentiableAt.hasDerivAt.neg).deriv
    rw [hc, hs, hneg, hs, hc]
    constructor <;> ring
  · simp [kapitzaHamiltonian, Real.deriv_cos, Real.deriv_sin]
  · rw [planarCurl_berryShuklaForce]
    ring

end

end Papers.arxiv_2110_09853
