module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Bryukhov, "Potential Vector Fields in R^4 and New Generalizations of the Cauchy-Riemann
System", arXiv:2111.01580 (v2), https://arxiv.org/abs/2111.01580. Original paper copyright (c)
2021 Dmitry Bryukhov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2111_01580.Foundations

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Hyperbolic and Axial-Hyperbolic Criteria for Static Potential Fields in $\mathbb{R}^4$

Section 2 generalized Cauchy–Riemann equivalences for $\phi(x_3)$ and $\phi(\rho)$ weights,
power-weight systems $(H_4^\alpha)$ and $(A_4^\alpha)$, cylindrical coordinate forms of the
Weinstein and axial Weinstein equations, sufficiency criteria for joint $\alpha$-hyperbolic and
$\alpha$-axial-hyperbolic harmonic potentials, and counterexamples to the converse directions.

## Main declarations

* General $\phi(x_3)$ and $\phi(\rho)$ systems:
  `isGenCRSystemAt_comp_three_iff`, `isGenCRSystemAt_comp_cylRho_iff`,
  `isGenCRSystemAt_comp_cylRho_deriv_iff`.
* Power-weight equivalences and $(H_4)$ / $(A_4^2)$ correspondence:
  `isStaticPotentialFieldAt_rpow_three_iff`, `isAlphaHyperbolicFieldAt_iff_cr`,
  `isAlphaHyperbolicFieldAt_gradient_iff_weinstein`,
  `criticalSet_eq_quatConjVec_gradient_zeros`,
  `isStaticPotentialFieldAt_rpow_rho_iff`, `isAlphaAxialFieldAt_iff_cr`,
  `isAlphaAxialFieldAt_gradient_iff_axialWeinstein`,
  `isHodgeSystemAt_and_axialCR_two_of_axialSymm`.
* First criterion (Cartesian coordinates):
  `weinstein_and_axialWeinstein_iff`,
  `isAxialWeinsteinHarmonicAt_of_weinstein_of_axialSymm`,
  `isAlphaAxialHyperbolicHarmonicPotentialOn_of_axialSymm`,
  `partialDeriv_eq_zero_of_coord_eq_zero_of_axialSymm`.
* Cylindrical partial derivatives and second criterion:
  `cylPartialX0`, `cylPartialRho`, `cylPartialTheta`, `cylPartialPsi`,
  `cylPartial2X0`, `cylPartial2Rho`, `cylPartial2Theta`, `cylPartial2Psi`,
  with `_def` lemmas, `axialWeinstein_cylToCart`, `weinstein_cylToCart`,
  `weinstein_and_axialWeinstein_cyl_iff`,
  `isAxialWeinsteinHarmonicAt_of_weinstein_of_cyl_angular_zero`.
* Converse counterexamples:
  `first_and_second_criterion_converse_counterexample`,
  `coord_zero_vanishing_converse_counterexample`.

## Source correspondence

Formalizes Section 1.1 (`\label{Bryukhov-4}`, `\label{spec.cond-4}`) and Section 2
(`\label{Bryukhov-hyperbolic-4}`, `\label{alpha-hyperbolic-isotropic-system-4}`,
`\label{H_4^alpha-system}`, `\label{alpha-hyperbolic-4}`, `\label{Bryukhov-axial-4}`,
`\label{alpha-axial-isotropic-system-4}`, `\label{eq:A_4^alpha-system}`,
`\label{alpha-axial-hyperbolic-4}`, first criterion, remark on $(H_4)$ and `(2.5)`-type systems,
cylindrical coordinate forms, and second criterion) of Dmitry Bryukhov, *Potential Vector Fields in
$\mathbb{R}^4$ and New Generalizations of the Cauchy-Riemann System*, `arXiv:2111.01580v2`.

## Formalization notes

* In Section 2, the first criterion (Cartesian axial-symmetry conditions) and second criterion
  (vanishing of $\partial_\theta H$ and $\partial_\psi H$ in cylindrical coordinates) characterize
  only sufficient conditions for an $\alpha$-hyperbolic harmonic potential on $\{x_3 > 0\}$ to be
  $\alpha$-axial-hyperbolic harmonic; for $\alpha \neq 0$, the exact necessary and sufficient
  conditions are $x_1(x_1 \partial_3 h - x_3 \partial_1 h) + x_2(x_2 \partial_3 h -
  x_3 \partial_2 h) = 0$ and $\cot\theta\,\partial_\theta H + (\cot\psi / \sin^2\theta)\,
  \partial_\psi H = 0$ (`weinstein_and_axialWeinstein_iff`, `weinstein_and_axialWeinstein_cyl_iff`).
  On the convex open domain $\Lambda = \{x \in \mathbb{R}^4 \mid x_1, x_2, x_3 > 0\}$, the
  potential $h(x) = \arctan(x_2 / x_1)$ satisfies both equations for every $\alpha > 0$ while
  violating $x_2 \partial_1 h = x_1 \partial_2 h$ and having $\partial_\theta H \neq 0$ and
  $\partial_\psi H \neq 0$ at $(0, 1, \pi/4, \pi/4)$
  (`first_and_second_criterion_converse_counterexample`).
* Likewise, the coordinate-hyperplane vanishing statement $x_m = 0 \implies \partial_m h = 0$
  requires axial symmetry (`partialDeriv_eq_zero_of_coord_eq_zero_of_axialSymm`) and fails in
  general for the joint class (`coord_zero_vanishing_converse_counterexample` via
  $\arctan(x_1 / x_2)$ on $\{x \in \mathbb{R}^4 \mid x_2, x_3 > 0\}$).
-/

@[expose] public section

namespace Papers.arxiv_2111_01580

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Private definitional-bridge lemmas -/

private lemma isGenCRSystemAt_iff {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} :
    IsGenCRSystemAt φ u x ↔
      φ x * (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
          partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) +
        (partialDeriv φ 0 x * u x 0 - partialDeriv φ 1 x * u x 1 -
          partialDeriv φ 2 x * u x 2 - partialDeriv φ 3 x * u x 3) = 0 ∧
      (∀ m : Fin 4, m ≠ 0 →
        partialDeriv (fun y ↦ u y 0) m x = -partialDeriv (fun y ↦ u y m) 0 x) ∧
      (∀ l m : Fin 4, l ≠ 0 → m ≠ 0 →
        partialDeriv (fun y ↦ u y l) m x = partialDeriv (fun y ↦ u y m) l x) := Iff.rfl

private lemma isWeinsteinHarmonicAt_iff {α : ℝ} {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} :
    IsWeinsteinHarmonicAt α h x ↔
      x 3 * Laplacian.laplacian h x - α * partialDeriv h 3 x = 0 := Iff.rfl

private lemma isAxialWeinsteinHarmonicAt_iff {α : ℝ} {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} :
    IsAxialWeinsteinHarmonicAt α h x ↔
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * Laplacian.laplacian h x -
        α * (x 1 * partialDeriv h 1 x + x 2 * partialDeriv h 2 x +
          x 3 * partialDeriv h 3 x) = 0 := Iff.rfl

/-! ### General $\phi(x_3)$ and $\phi(\rho)$ generalized Cauchy–Riemann systems -/

private lemma hasFDerivAt_comp_three {φ₁ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hφ₁ : DifferentiableAt ℝ φ₁ (x 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ φ₁ (y 3))
      (deriv φ₁ (x 3) • EuclideanSpace.proj (𝕜 := ℝ) 3) x :=
  hφ₁.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_coord 3 x)

/-- For $\phi_1 : \mathbb{R} \to \mathbb{R}$ differentiable at $x_3$, the generalized
Cauchy–Riemann system with weight $\phi(y) = \phi_1(y_3)$ at `x` reduces to the
$x_3$-dependent system with first equation
$\phi_1(x_3)(\partial_0 u_0 - \partial_1 u_1 - \partial_2 u_2 - \partial_3 u_3) -
\phi_1'(x_3) u_3 = 0$. -/
theorem isGenCRSystemAt_comp_three_iff {φ₁ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hφ₁ : DifferentiableAt ℝ φ₁ (x 3)) :
    IsGenCRSystemAt (fun y ↦ φ₁ (y 3)) u x ↔
      φ₁ (x 3) * (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
          partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) -
        deriv φ₁ (x 3) * u x 3 = 0 ∧
      (∀ m : Fin 4, m ≠ 0 →
        partialDeriv (fun y ↦ u y 0) m x = -partialDeriv (fun y ↦ u y m) 0 x) ∧
      (∀ l m : Fin 4, l ≠ 0 → m ≠ 0 →
        partialDeriv (fun y ↦ u y l) m x = partialDeriv (fun y ↦ u y m) l x) := by
  have hφ := hasFDerivAt_comp_three hφ₁
  have hp0 : partialDeriv (fun y ↦ φ₁ (y 3)) 0 x = 0 := by
    rw [partialDeriv_of_hasFDerivAt hφ 0]; simp
  have hp1 : partialDeriv (fun y ↦ φ₁ (y 3)) 1 x = 0 := by
    rw [partialDeriv_of_hasFDerivAt hφ 1]; simp
  have hp2 : partialDeriv (fun y ↦ φ₁ (y 3)) 2 x = 0 := by
    rw [partialDeriv_of_hasFDerivAt hφ 2]; simp
  have hp3 : partialDeriv (fun y ↦ φ₁ (y 3)) 3 x = deriv φ₁ (x 3) := by
    rw [partialDeriv_of_hasFDerivAt hφ 3]; simp
  rw [isGenCRSystemAt_iff, hp0, hp1, hp2, hp3]
  have hring :
      φ₁ (x 3) * (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
          partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) +
        (0 * u x 0 - 0 * u x 1 - 0 * u x 2 - deriv φ₁ (x 3) * u x 3) =
      φ₁ (x 3) * (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
          partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) -
        deriv φ₁ (x 3) * u x 3 := by ring
  rw [hring]

private lemma hasFDerivAt_comp_cylRho {φ₁ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) (hφ₁ : DifferentiableAt ℝ φ₁ (cylRho x)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ φ₁ (cylRho y))
      (deriv φ₁ (cylRho x) •
        ((x 1 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
          (x 2 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
          (x 3 / cylRho x) • EuclideanSpace.proj (𝕜 := ℝ) 3)) x :=
  hφ₁.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_cylRho hx)

/-- For $\phi_1 : \mathbb{R} \to \mathbb{R}$ differentiable at $\rho(x)$ with `0 < cylRho x`,
the generalized Cauchy–Riemann system with weight $\phi(y) = \phi_1(\rho(y))$ at `x` reduces to
the cylindrical-radial system with first equation
$\phi_1(\rho(x))(\partial_0 u_0 - \partial_1 u_1 - \partial_2 u_2 - \partial_3 u_3) -
(\partial_1(\phi_1 \circ \rho) u_1 + \partial_2(\phi_1 \circ \rho) u_2 +
\partial_3(\phi_1 \circ \rho) u_3) = 0$. -/
theorem isGenCRSystemAt_comp_cylRho_iff {φ₁ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hφ₁ : DifferentiableAt ℝ φ₁ (cylRho x)) :
    IsGenCRSystemAt (fun y ↦ φ₁ (cylRho y)) u x ↔
      φ₁ (cylRho x) * (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
          partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) -
        (partialDeriv (fun y ↦ φ₁ (cylRho y)) 1 x * u x 1 +
          partialDeriv (fun y ↦ φ₁ (cylRho y)) 2 x * u x 2 +
          partialDeriv (fun y ↦ φ₁ (cylRho y)) 3 x * u x 3) = 0 ∧
      (∀ m : Fin 4, m ≠ 0 →
        partialDeriv (fun y ↦ u y 0) m x = -partialDeriv (fun y ↦ u y m) 0 x) ∧
      (∀ l m : Fin 4, l ≠ 0 → m ≠ 0 →
        partialDeriv (fun y ↦ u y l) m x = partialDeriv (fun y ↦ u y m) l x) := by
  have hφ := hasFDerivAt_comp_cylRho hx hφ₁
  have hp0 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 4) ↦ φ₁ (cylRho y)) 0 x = 0 := by
    rw [partialDeriv_of_hasFDerivAt hφ 0]; simp
  rw [isGenCRSystemAt_iff, hp0, zero_mul, zero_sub]
  simp only [sub_eq_add_neg, add_assoc, neg_add_rev, add_comm]

/-- Chain-rule form of `isGenCRSystemAt_comp_cylRho_iff`, rewriting the radial gradient term as
$(\phi_1'(\rho(x)) / \rho(x))(x_1 u_1 + x_2 u_2 + x_3 u_3)$. -/
theorem isGenCRSystemAt_comp_cylRho_deriv_iff {φ₁ : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x)
    (hφ₁ : DifferentiableAt ℝ φ₁ (cylRho x)) :
    IsGenCRSystemAt (fun y ↦ φ₁ (cylRho y)) u x ↔
      φ₁ (cylRho x) * (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
          partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) -
        (deriv φ₁ (cylRho x) / cylRho x) * (x 1 * u x 1 + x 2 * u x 2 + x 3 * u x 3) = 0 ∧
      (∀ m : Fin 4, m ≠ 0 →
        partialDeriv (fun y ↦ u y 0) m x = -partialDeriv (fun y ↦ u y m) 0 x) ∧
      (∀ l m : Fin 4, l ≠ 0 → m ≠ 0 →
        partialDeriv (fun y ↦ u y l) m x = partialDeriv (fun y ↦ u y m) l x) := by
  have hφ := hasFDerivAt_comp_cylRho hx hφ₁
  have hp1 : partialDeriv (fun y ↦ φ₁ (cylRho y)) 1 x = deriv φ₁ (cylRho x) * (x 1 / cylRho x) :=
    by rw [partialDeriv_of_hasFDerivAt hφ 1]; simp
  have hp2 : partialDeriv (fun y ↦ φ₁ (cylRho y)) 2 x = deriv φ₁ (cylRho x) * (x 2 / cylRho x) :=
    by rw [partialDeriv_of_hasFDerivAt hφ 2]; simp
  have hp3 : partialDeriv (fun y ↦ φ₁ (cylRho y)) 3 x = deriv φ₁ (cylRho x) * (x 3 / cylRho x) :=
    by rw [partialDeriv_of_hasFDerivAt hφ 3]; simp
  rw [isGenCRSystemAt_comp_cylRho_iff hx hφ₁, hp1, hp2, hp3]
  have hring :
      deriv φ₁ (cylRho x) * (x 1 / cylRho x) * u x 1 +
        deriv φ₁ (cylRho x) * (x 2 / cylRho x) * u x 2 +
        deriv φ₁ (cylRho x) * (x 3 / cylRho x) * u x 3 =
      (deriv φ₁ (cylRho x) / cylRho x) * (x 1 * u x 1 + x 2 * u x 2 + x 3 * u x 3) := by ring
  rw [hring]

/-! ### Power-weight equivalences and $(H_4)$ / $(A_4^2)$ correspondence -/

private lemma hasFDerivAt_rpow_three (α : ℝ) {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < x 3) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 3) ^ (-α))
      ((-α * (x 3) ^ (-α - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 3) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * (x 3) ^ (-α - 1)) (x 3) := by
    simpa using Real.hasDerivAt_rpow_const (x := x 3) (p := -α) (Or.inl hx.ne')
  exact hd.comp_hasFDerivAt x (hasFDerivAt_coord 3 x)

/-- On the upper half-space `0 < x 3`, the static potential field system with weight
$\phi(y) = y_3^{-\alpha}$ is equivalent to the $\alpha$-hyperbolic field system. -/
theorem isStaticPotentialFieldAt_rpow_three_iff (α : ℝ)
    {V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < x 3) (hV : DifferentiableAt ℝ V x) :
    IsStaticPotentialFieldAt (fun y ↦ (y 3) ^ (-α)) V x ↔ IsAlphaHyperbolicFieldAt α V x := by
  have hφ := hasFDerivAt_rpow_three α hx
  have hp0 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 3) ^ (-α)) 0 x = 0 := by
    rw [partialDeriv_of_hasFDerivAt hφ 0]; simp
  have hp1 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 3) ^ (-α)) 1 x = 0 := by
    rw [partialDeriv_of_hasFDerivAt hφ 1]; simp
  have hp2 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 3) ^ (-α)) 2 x = 0 := by
    rw [partialDeriv_of_hasFDerivAt hφ 2]; simp
  have hp3 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 3) ^ (-α)) 3 x =
      -α * (x 3) ^ (-α - 1) := by
    rw [partialDeriv_of_hasFDerivAt hφ 3]; simp
  have hdiv :
      divergence (fun y ↦ (y 3) ^ (-α) • V y) x =
        (x 3) ^ (-α - 1) * (x 3 * divergence V x - α * V x 3) := by
    rw [divergence_smul hφ.differentiableAt hV, Fin.sum_univ_four, hp0, hp1, hp2, hp3]
    have hpow : (x 3) ^ (-α) = (x 3) ^ (-α - 1) * x 3 := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    rw [hpow]; ring
  have hpos : (x 3) ^ (-α - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  change (divergence (fun y ↦ (y 3) ^ (-α) • V y) x = 0 ∧ IsCurlFreeAt V x) ↔
    (x 3 * divergence V x - α * V x 3 = 0 ∧ IsCurlFreeAt V x)
  rw [hdiv, mul_eq_zero, or_iff_right hpos]

/-- On `0 < x 3`, the $\alpha$-hyperbolic static potential field system for $V = \overline{u}$ is
equivalent to the generalized Cauchy–Riemann system $(H_4^\alpha)$ for `u`. -/
theorem isAlphaHyperbolicFieldAt_iff_cr (α : ℝ)
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < x 3) (hu : DifferentiableAt ℝ u x) :
    IsAlphaHyperbolicFieldAt α (fun y ↦ quatConjVec (u y)) x ↔ IsAlphaHyperbolicCRAt α u x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * (x 3) ^ (-α - 1)) (x 3) := by
    simpa using Real.hasDerivAt_rpow_const (x := x 3) (p := -α) (Or.inl hx.ne')
  have hφ := hasFDerivAt_rpow_three α hx
  rw [← isStaticPotentialFieldAt_rpow_three_iff α hx (differentiableAt_quatConjVec_comp hu),
    isStaticPotentialFieldAt_iff_isGenCRSystemAt hφ.differentiableAt hu,
    isGenCRSystemAt_comp_three_iff hd.differentiableAt, hd.deriv]
  have hpow : (x 3) ^ (-α) = (x 3) ^ (-α - 1) * x 3 := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  have hpos : (x 3) ^ (-α - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hfact :
      (x 3) ^ (-α) * (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
          partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) -
        (-α * (x 3) ^ (-α - 1)) * u x 3 =
      (x 3) ^ (-α - 1) * (x 3 * (partialDeriv (fun y ↦ u y 0) 0 x -
        partialDeriv (fun y ↦ u y 1) 1 x - partialDeriv (fun y ↦ u y 2) 2 x -
        partialDeriv (fun y ↦ u y 3) 3 x) + α * u x 3) := by
    rw [hpow]; ring
  rw [hfact, mul_eq_zero, or_iff_right hpos]
  rfl

/-- For `h` of class $C^2$ at `x`, `gradient h` satisfies the $\alpha$-hyperbolic field system at
`x` if and only if `h` satisfies the Weinstein equation at `x`. -/
theorem isAlphaHyperbolicFieldAt_gradient_iff_weinstein (α : ℝ)
    {h : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hh : ContDiffAt ℝ 2 h x) :
    IsAlphaHyperbolicFieldAt α (gradient h) x ↔ IsWeinsteinHarmonicAt α h x := by
  have hcurl : IsCurlFreeAt (gradient h) x := fun l m ↦ by
    rw [partialDeriv_gradient_eq_partialDeriv2 l m,
      partialDeriv_gradient_eq_partialDeriv2 m l, partialDeriv2_comm hh l m]
  change (x 3 * divergence (gradient h) x - α * gradient h x 3 = 0 ∧
    IsCurlFreeAt (gradient h) x) ↔ _
  rw [isWeinsteinHarmonicAt_iff, divergence_gradient_eq_laplacian hh,
    ← partialDeriv_eq_gradient h x 3]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcurl⟩⟩

/-- The critical set of a scalar potential `h` on a domain `Λ` coincides with the zero set in `Λ`
of its quaternion-conjugated gradient $F(x) = \overline{\mathrm{grad}\,h(x)}$. -/
theorem criticalSet_eq_quatConjVec_gradient_zeros (h : EuclideanSpace ℝ (Fin 4) → ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin 4))) :
    criticalSet h Λ = {x ∈ Λ | quatConjVec (gradient h x) = 0} := by
  ext x
  exact and_congr_right fun _ ↦ isCriticalPoint_iff_quatConjVec_gradient_eq_zero

private lemma hasFDerivAt_rpow_rho (α : ℝ) {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (cylRho y) ^ (-α))
      ((-α * (cylRho x) ^ (-α - 2)) •
        (x 1 • EuclideanSpace.proj (𝕜 := ℝ) 1 +
          x 2 • EuclideanSpace.proj (𝕜 := ℝ) 2 +
          x 3 • EuclideanSpace.proj (𝕜 := ℝ) 3)) x := by
  have h1 := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hx.ne')).comp_hasFDerivAt x
    (hasFDerivAt_cylRho hx)
  have hpow : (cylRho x) ^ (-α - 1) / cylRho x = (cylRho x) ^ (-α - 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx]; congr 1; ring
  refine h1.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, ← hpow]
  field_simp [hx.ne']

/-- Outside the $x_0$-axis (`0 < cylRho x`), the static potential field system with weight
$\phi(y) = \rho(y)^{-\alpha}$ is equivalent to the $\alpha$-axial-hyperbolic field system. -/
theorem isStaticPotentialFieldAt_rpow_rho_iff (α : ℝ)
    {V : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) (hV : DifferentiableAt ℝ V x) :
    IsStaticPotentialFieldAt (fun y ↦ (cylRho y) ^ (-α)) V x ↔ IsAlphaAxialFieldAt α V x := by
  have hφ := hasFDerivAt_rpow_rho α hx
  have hp0 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 4) ↦ (cylRho y) ^ (-α)) 0 x = 0 := by
    rw [partialDeriv_of_hasFDerivAt hφ 0]; simp
  have hp1 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 4) ↦ (cylRho y) ^ (-α)) 1 x =
      -α * (cylRho x) ^ (-α - 2) * x 1 := by
    rw [partialDeriv_of_hasFDerivAt hφ 1]; simp
  have hp2 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 4) ↦ (cylRho y) ^ (-α)) 2 x =
      -α * (cylRho x) ^ (-α - 2) * x 2 := by
    rw [partialDeriv_of_hasFDerivAt hφ 2]; simp
  have hp3 : partialDeriv (fun y : EuclideanSpace ℝ (Fin 4) ↦ (cylRho y) ^ (-α)) 3 x =
      -α * (cylRho x) ^ (-α - 2) * x 3 := by
    rw [partialDeriv_of_hasFDerivAt hφ 3]; simp
  have hdiv :
      divergence (fun y ↦ (cylRho y) ^ (-α) • V y) x =
        (cylRho x) ^ (-α - 2) *
          ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * divergence V x -
            α * (x 1 * V x 1 + x 2 * V x 2 + x 3 * V x 3)) := by
    rw [divergence_smul hφ.differentiableAt hV, Fin.sum_univ_four, hp0, hp1, hp2, hp3, ← cylRho_sq]
    have hpow : (cylRho x) ^ (-α) = (cylRho x) ^ (-α - 2) * (cylRho x) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hx]; congr 1; ring
    rw [hpow]; ring
  have hpos : (cylRho x) ^ (-α - 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  change (divergence (fun y ↦ (cylRho y) ^ (-α) • V y) x = 0 ∧ IsCurlFreeAt V x) ↔
    ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * divergence V x -
      α * (x 1 * V x 1 + x 2 * V x 2 + x 3 * V x 3) = 0 ∧ IsCurlFreeAt V x)
  rw [hdiv, mul_eq_zero, or_iff_right hpos]

/-- Outside the $x_0$-axis (`0 < cylRho x`), the $\alpha$-axial-hyperbolic static potential field
system for $V = \overline{u}$ is equivalent to $(A_4^\alpha)$ for `u`. -/
theorem isAlphaAxialFieldAt_iff_cr (α : ℝ)
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) (hu : DifferentiableAt ℝ u x) :
    IsAlphaAxialFieldAt α (fun y ↦ quatConjVec (u y)) x ↔ IsAlphaAxialCRAt α u x := by
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ (-α)) (-α * (cylRho x) ^ (-α - 1)) (cylRho x) := by
    simpa using Real.hasDerivAt_rpow_const (x := cylRho x) (p := -α) (Or.inl hx.ne')
  have hφ := hasFDerivAt_rpow_rho α hx
  rw [← isStaticPotentialFieldAt_rpow_rho_iff α hx (differentiableAt_quatConjVec_comp hu),
    isStaticPotentialFieldAt_iff_isGenCRSystemAt hφ.differentiableAt hu,
    isGenCRSystemAt_comp_cylRho_deriv_iff hx hd.differentiableAt, hd.deriv]
  have hpow : (cylRho x) ^ (-α) = (cylRho x) ^ (-α - 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    rw [← cylRho_sq, ← Real.rpow_two, ← Real.rpow_add hx]; congr 1; ring
  have hpow2 : (-α * (cylRho x) ^ (-α - 1)) / cylRho x = -α * (cylRho x) ^ (-α - 2) := by
    rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx]; congr 2; ring
  have hpos : (cylRho x) ^ (-α - 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hfact :
      (cylRho x) ^ (-α) *
          (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
            partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) -
        (-α * (cylRho x) ^ (-α - 1) / cylRho x) * (x 1 * u x 1 + x 2 * u x 2 + x 3 * u x 3) =
      (cylRho x) ^ (-α - 2) *
        ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) *
          (partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
            partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x) +
          α * (x 1 * u x 1 + x 2 * u x 2 + x 3 * u x 3)) := by
    rw [hpow, hpow2]; ring
  rw [hfact, mul_eq_zero, or_iff_right hpos]
  rfl

/-- For `h` of class $C^2$ at `x`, `gradient h` satisfies the $\alpha$-axial-hyperbolic field
system at `x` if and only if `h` satisfies the axial Weinstein equation at `x`. -/
theorem isAlphaAxialFieldAt_gradient_iff_axialWeinstein (α : ℝ)
    {h : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hh : ContDiffAt ℝ 2 h x) :
    IsAlphaAxialFieldAt α (gradient h) x ↔ IsAxialWeinsteinHarmonicAt α h x := by
  have hcurl : IsCurlFreeAt (gradient h) x := fun l m ↦ by
    rw [partialDeriv_gradient_eq_partialDeriv2 l m,
      partialDeriv_gradient_eq_partialDeriv2 m l, partialDeriv2_comm hh l m]
  change ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * divergence (gradient h) x -
    α * (x 1 * gradient h x 1 + x 2 * gradient h x 2 + x 3 * gradient h x 3) = 0 ∧
    IsCurlFreeAt (gradient h) x) ↔ _
  rw [isAxialWeinsteinHarmonicAt_iff, divergence_gradient_eq_laplacian hh,
    ← partialDeriv_eq_gradient h x 1, ← partialDeriv_eq_gradient h x 2,
    ← partialDeriv_eq_gradient h x 3]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcurl⟩⟩

/-- On the upper half-space `0 < x 3`, under axial symmetry `IsAxialSymmAt u x`, the Hodge system
$(H_4)$ is equivalent to the $\alpha = 2$ axial generalized Cauchy–Riemann system $(A_4^2)$. -/
theorem isHodgeSystemAt_and_axialCR_two_of_axialSymm
    {u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < x 3) (hax : IsAxialSymmAt u x) :
    IsHodgeSystemAt u x ↔ IsAlphaAxialCRAt 2 u x := by
  have hrho_pos : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := by
    have h3 : 0 < x 3 ^ 2 := sq_pos_of_pos hx
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  set D := partialDeriv (fun y ↦ u y 0) 0 x - partialDeriv (fun y ↦ u y 1) 1 x -
    partialDeriv (fun y ↦ u y 2) 2 x - partialDeriv (fun y ↦ u y 3) 3 x
  have hid :
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (x 3 * D + 2 * u x 3) =
        x 3 * ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * D +
          (2 : ℝ) * (x 1 * u x 1 + x 2 * u x 2 + x 3 * u x 3)) := by
    linear_combination -2 * x 1 * hax.2.1 - 2 * x 2 * hax.2.2
  have heq :
      x 3 * D + 2 * u x 3 = 0 ↔
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * D +
          (2 : ℝ) * (x 1 * u x 1 + x 2 * u x 2 + x 3 * u x 3) = 0 := by
    constructor
    · intro h1
      rw [h1, mul_zero] at hid
      exact (mul_eq_zero.mp hid.symm).resolve_left hx.ne'
    · intro h2
      rw [h2, mul_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_left hrho_pos
  exact and_congr_left fun _ ↦ heq

/-! ### The first criterion (Cartesian coordinates) -/

/-- Exact equivalence between the Weinstein and axial Weinstein equations at a point with
`0 < x 3` and `α ≠ 0`: assuming `IsWeinsteinHarmonicAt α h x`, `IsAxialWeinsteinHarmonicAt α h x`
holds if and only if
$x_1(x_1 \partial_3 h - x_3 \partial_1 h) + x_2(x_2 \partial_3 h - x_3 \partial_2 h) = 0$. -/
theorem weinstein_and_axialWeinstein_iff {α : ℝ} (hα : α ≠ 0)
    {h : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx3 : 0 < x 3) (hw : IsWeinsteinHarmonicAt α h x) :
    IsAxialWeinsteinHarmonicAt α h x ↔
      x 1 * (x 1 * partialDeriv h 3 x - x 3 * partialDeriv h 1 x) +
        x 2 * (x 2 * partialDeriv h 3 x - x 3 * partialDeriv h 2 x) = 0 := by
  rw [isWeinsteinHarmonicAt_iff] at hw
  rw [isAxialWeinsteinHarmonicAt_iff]
  have hid :
      x 3 * ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * Laplacian.laplacian h x -
        α * (x 1 * partialDeriv h 1 x + x 2 * partialDeriv h 2 x + x 3 * partialDeriv h 3 x)) =
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (x 3 * Laplacian.laplacian h x - α * partialDeriv h 3 x) +
        α * (x 1 * (x 1 * partialDeriv h 3 x - x 3 * partialDeriv h 1 x) +
          x 2 * (x 2 * partialDeriv h 3 x - x 3 * partialDeriv h 2 x)) := by ring
  rw [hw, mul_zero, zero_add] at hid
  constructor
  · intro ha
    rw [ha, mul_zero] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left hα
  · intro hc
    rw [hc, mul_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left hx3.ne'

/-- Sufficiency direction of the first criterion: on `0 < x 3`, any solution of the Weinstein
equation satisfying $x_3 \partial_1 h = x_1 \partial_3 h$ and $x_3 \partial_2 h = x_2 \partial_3 h$
also satisfies the axial Weinstein equation. -/
theorem isAxialWeinsteinHarmonicAt_of_weinstein_of_axialSymm {α : ℝ}
    {h : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx3 : 0 < x 3) (hw : IsWeinsteinHarmonicAt α h x)
    (h13 : x 3 * partialDeriv h 1 x = x 1 * partialDeriv h 3 x)
    (h23 : x 3 * partialDeriv h 2 x = x 2 * partialDeriv h 3 x) :
    IsAxialWeinsteinHarmonicAt α h x := by
  by_cases hα : α = 0
  · subst hα
    rw [isWeinsteinHarmonicAt_iff] at hw
    rw [isAxialWeinsteinHarmonicAt_iff]
    have hlap : Laplacian.laplacian h x = 0 := by
      have hmul : x 3 * Laplacian.laplacian h x = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hx3.ne'
    simp [hlap]
  · rw [weinstein_and_axialWeinstein_iff hα hx3 hw]
    linear_combination -x 1 * h13 - x 2 * h23

/-- Domain-level sufficiency corollary of the first criterion: every $\alpha$-hyperbolic harmonic
potential on `Λ` whose gradient satisfies `IsAxialSymmAt (gradient h) x` everywhere on `Λ` is an
$\alpha$-axial-hyperbolic harmonic potential on `Λ`. -/
theorem isAlphaAxialHyperbolicHarmonicPotentialOn_of_axialSymm {α : ℝ}
    {h : EuclideanSpace ℝ (Fin 4) → ℝ} {Λ : Set (EuclideanSpace ℝ (Fin 4))}
    (hh : IsAlphaHyperbolicHarmonicPotentialOn α h Λ)
    (hax : ∀ x ∈ Λ, IsAxialSymmAt (gradient h) x) :
    IsAlphaAxialHyperbolicHarmonicPotentialOn α h Λ := by
  refine ⟨hh.1, hh.2.1, fun x hx ↦ ?_⟩
  obtain ⟨hx3, hw⟩ := hh.2.2 x hx
  have hsym := hax x hx
  change gradient h x 1 * x 2 = gradient h x 2 * x 1 ∧
    gradient h x 1 * x 3 = gradient h x 3 * x 1 ∧
    gradient h x 2 * x 3 = gradient h x 3 * x 2 at hsym
  rw [← partialDeriv_eq_gradient h x 1, ← partialDeriv_eq_gradient h x 2,
    ← partialDeriv_eq_gradient h x 3] at hsym
  refine ⟨cylRho_pos_of_three_pos hx3,
    isAxialWeinsteinHarmonicAt_of_weinstein_of_axialSymm hx3 hw ?_ ?_⟩
  · linarith [hsym.2.1]
  · linarith [hsym.2.2]

/-- Vanishing of coordinate partial derivatives along coordinate hyperplanes under the axial
symmetry relations $x_3 \partial_1 h = x_1 \partial_3 h$ and
$x_3 \partial_2 h = x_2 \partial_3 h$. -/
theorem partialDeriv_eq_zero_of_coord_eq_zero_of_axialSymm
    {h : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (h13 : x 3 * partialDeriv h 1 x = x 1 * partialDeriv h 3 x)
    (h23 : x 3 * partialDeriv h 2 x = x 2 * partialDeriv h 3 x) :
    (x 3 ≠ 0 → x 1 = 0 → partialDeriv h 1 x = 0) ∧
    (x 3 ≠ 0 → x 2 = 0 → partialDeriv h 2 x = 0) ∧
    ((x 1 ≠ 0 ∨ x 2 ≠ 0) → x 3 = 0 → partialDeriv h 3 x = 0) := by
  refine ⟨fun hx3 hx1 ↦ ?_, fun hx3 hx2 ↦ ?_, fun h12 hx3 ↦ ?_⟩
  · rw [hx1, zero_mul] at h13
    exact (mul_eq_zero.mp h13).resolve_left hx3
  · rw [hx2, zero_mul] at h23
    exact (mul_eq_zero.mp h23).resolve_left hx3
  · rcases h12 with hx1 | hx2
    · rw [hx3, zero_mul] at h13
      exact (mul_eq_zero.mp h13.symm).resolve_left hx1
    · rw [hx3, zero_mul] at h23
      exact (mul_eq_zero.mp h23.symm).resolve_left hx2

/-! ### Cylindrical coordinate PDE forms and the second criterion -/

/-- Cylindrical partial derivative $\partial H / \partial x_0$ of $H = h \circ \mathrm{cylToCart}$
at $(x_0, \rho, \theta, \psi)$. -/
noncomputable def cylPartialX0 (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) : ℝ :=
  deriv (fun t ↦ h (cylToCart t ρ θ ψ)) x₀

/-- Definitional unfolding of `cylPartialX0`. -/
theorem cylPartialX0_def (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) :
    cylPartialX0 h x₀ ρ θ ψ = deriv (fun t ↦ h (cylToCart t ρ θ ψ)) x₀ := rfl

/-- Cylindrical partial derivative $\partial H / \partial \rho$ of $H = h \circ \mathrm{cylToCart}$
at $(x_0, \rho, \theta, \psi)$. -/
noncomputable def cylPartialRho (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) : ℝ :=
  deriv (fun r ↦ h (cylToCart x₀ r θ ψ)) ρ

/-- Definitional unfolding of `cylPartialRho`. -/
theorem cylPartialRho_def (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) :
    cylPartialRho h x₀ ρ θ ψ = deriv (fun r ↦ h (cylToCart x₀ r θ ψ)) ρ := rfl

/-- Cylindrical partial derivative $\partial H / \partial \theta$ of
$H = h \circ \mathrm{cylToCart}$ at $(x_0, \rho, \theta, \psi)$. -/
noncomputable def cylPartialTheta (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) : ℝ :=
  deriv (fun t ↦ h (cylToCart x₀ ρ t ψ)) θ

/-- Definitional unfolding of `cylPartialTheta`. -/
theorem cylPartialTheta_def (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) :
    cylPartialTheta h x₀ ρ θ ψ = deriv (fun t ↦ h (cylToCart x₀ ρ t ψ)) θ := rfl

/-- Cylindrical partial derivative $\partial H / \partial \psi$ of $H = h \circ \mathrm{cylToCart}$
at $(x_0, \rho, \theta, \psi)$. -/
noncomputable def cylPartialPsi (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) : ℝ :=
  deriv (fun s ↦ h (cylToCart x₀ ρ θ s)) ψ

/-- Definitional unfolding of `cylPartialPsi`. -/
theorem cylPartialPsi_def (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) :
    cylPartialPsi h x₀ ρ θ ψ = deriv (fun s ↦ h (cylToCart x₀ ρ θ s)) ψ := rfl

/-- Second cylindrical partial derivative $\partial^2 H / \partial x_0^2$. -/
noncomputable def cylPartial2X0 (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) : ℝ :=
  deriv (fun t ↦ cylPartialX0 h t ρ θ ψ) x₀

/-- Definitional unfolding of `cylPartial2X0`. -/
theorem cylPartial2X0_def (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) :
    cylPartial2X0 h x₀ ρ θ ψ = deriv (fun t ↦ cylPartialX0 h t ρ θ ψ) x₀ := rfl

/-- Second cylindrical partial derivative $\partial^2 H / \partial \rho^2$. -/
noncomputable def cylPartial2Rho (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) : ℝ :=
  deriv (fun r ↦ cylPartialRho h x₀ r θ ψ) ρ

/-- Definitional unfolding of `cylPartial2Rho`. -/
theorem cylPartial2Rho_def (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) :
    cylPartial2Rho h x₀ ρ θ ψ = deriv (fun r ↦ cylPartialRho h x₀ r θ ψ) ρ := rfl

/-- Second cylindrical partial derivative $\partial^2 H / \partial \theta^2$. -/
noncomputable def cylPartial2Theta (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) : ℝ :=
  deriv (fun t ↦ cylPartialTheta h x₀ ρ t ψ) θ

/-- Definitional unfolding of `cylPartial2Theta`. -/
theorem cylPartial2Theta_def (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) :
    cylPartial2Theta h x₀ ρ θ ψ = deriv (fun t ↦ cylPartialTheta h x₀ ρ t ψ) θ := rfl

/-- Second cylindrical partial derivative $\partial^2 H / \partial \psi^2$. -/
noncomputable def cylPartial2Psi (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) : ℝ :=
  deriv (fun s ↦ cylPartialPsi h x₀ ρ θ s) ψ

/-- Definitional unfolding of `cylPartial2Psi`. -/
theorem cylPartial2Psi_def (h : EuclideanSpace ℝ (Fin 4) → ℝ) (x₀ ρ θ ψ : ℝ) :
    cylPartial2Psi h x₀ ρ θ ψ = deriv (fun s ↦ cylPartialPsi h x₀ ρ θ s) ψ := rfl

private lemma clm_apply_toLp (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) (a b c d : ℝ) :
    L (WithLp.toLp 2 ![a, b, c, d]) =
      a * L (EuclideanSpace.single 0 1) + b * L (EuclideanSpace.single 1 1) +
        c * L (EuclideanSpace.single 2 1) + d * L (EuclideanSpace.single 3 1) := by
  rw [clm_apply_vec4]; rfl

private lemma hasDerivAt_toLp_of_coords {f : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ} {t : ℝ}
    (hf : ∀ i : Fin 4, HasDerivAt (fun s ↦ f s i) (v i) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (f s)) (WithLp.toLp 2 v) t :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr hf)

private lemma hasDerivAt_cylToCart_x0 (x₀ ρ θ ψ : ℝ) :
    HasDerivAt (fun t ↦ cylToCart t ρ θ ψ) (WithLp.toLp 2 ![1, 0, 0, 0]) x₀ := by
  refine hasDerivAt_toLp_of_coords fun i ↦ ?_
  fin_cases i
  · exact hasDerivAt_id x₀
  · exact hasDerivAt_const x₀ (ρ * Real.cos θ)
  · exact hasDerivAt_const x₀ (ρ * Real.sin θ * Real.cos ψ)
  · exact hasDerivAt_const x₀ (ρ * Real.sin θ * Real.sin ψ)

private lemma hasDerivAt_cylToCart_rho (x₀ ρ θ ψ : ℝ) :
    HasDerivAt (fun r ↦ cylToCart x₀ r θ ψ)
      (WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ * Real.cos ψ, Real.sin θ * Real.sin ψ]) ρ := by
  refine hasDerivAt_toLp_of_coords fun i ↦ ?_
  fin_cases i
  · exact hasDerivAt_const ρ x₀
  · simpa [one_mul] using (hasDerivAt_id ρ).mul_const (Real.cos θ)
  · simpa [one_mul] using ((hasDerivAt_id ρ).mul_const (Real.sin θ)).mul_const (Real.cos ψ)
  · simpa [one_mul] using ((hasDerivAt_id ρ).mul_const (Real.sin θ)).mul_const (Real.sin ψ)

private lemma hasDerivAt_cylToCart_theta (x₀ ρ θ ψ : ℝ) :
    HasDerivAt (fun t ↦ cylToCart x₀ ρ t ψ)
      (WithLp.toLp 2
        ![0, -ρ * Real.sin θ, ρ * Real.cos θ * Real.cos ψ, ρ * Real.cos θ * Real.sin ψ]) θ := by
  refine hasDerivAt_toLp_of_coords fun i ↦ ?_
  fin_cases i
  · exact hasDerivAt_const θ x₀
  · simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul ρ
  · exact ((Real.hasDerivAt_sin θ).const_mul ρ).mul_const (Real.cos ψ)
  · exact ((Real.hasDerivAt_sin θ).const_mul ρ).mul_const (Real.sin ψ)

private lemma hasDerivAt_cylToCart_psi (x₀ ρ θ ψ : ℝ) :
    HasDerivAt (fun s ↦ cylToCart x₀ ρ θ s)
      (WithLp.toLp 2 ![0, 0, -ρ * Real.sin θ * Real.sin ψ, ρ * Real.sin θ * Real.cos ψ]) ψ := by
  refine hasDerivAt_toLp_of_coords fun i ↦ ?_
  fin_cases i
  · exact hasDerivAt_const ψ x₀
  · exact hasDerivAt_const ψ (ρ * Real.cos θ)
  · simpa [mul_neg, neg_mul, mul_assoc] using (Real.hasDerivAt_cos ψ).const_mul (ρ * Real.sin θ)
  · exact (Real.hasDerivAt_sin ψ).const_mul (ρ * Real.sin θ)

private lemma cylPartial_first_order {h : EuclideanSpace ℝ (Fin 4) → ℝ} {x₀ ρ θ ψ : ℝ}
    (hh : DifferentiableAt ℝ h (cylToCart x₀ ρ θ ψ)) :
    let p := cylToCart x₀ ρ θ ψ
    cylPartialX0 h x₀ ρ θ ψ = partialDeriv h 0 p ∧
    cylPartialRho h x₀ ρ θ ψ =
      Real.cos θ * partialDeriv h 1 p +
        Real.sin θ * Real.cos ψ * partialDeriv h 2 p +
        Real.sin θ * Real.sin ψ * partialDeriv h 3 p ∧
    cylPartialTheta h x₀ ρ θ ψ =
      -ρ * Real.sin θ * partialDeriv h 1 p +
        ρ * Real.cos θ * Real.cos ψ * partialDeriv h 2 p +
        ρ * Real.cos θ * Real.sin ψ * partialDeriv h 3 p ∧
    cylPartialPsi h x₀ ρ θ ψ =
      -ρ * Real.sin θ * Real.sin ψ * partialDeriv h 2 p +
        ρ * Real.sin θ * Real.cos ψ * partialDeriv h 3 p := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cylPartialX0_def]
    refine (hh.hasFDerivAt.comp_hasDerivAt x₀ (hasDerivAt_cylToCart_x0 x₀ ρ θ ψ)).deriv.trans ?_
    rw [clm_apply_toLp]
    simp only [← partialDeriv_def]
    ring
  · rw [cylPartialRho_def]
    refine (hh.hasFDerivAt.comp_hasDerivAt ρ (hasDerivAt_cylToCart_rho x₀ ρ θ ψ)).deriv.trans ?_
    rw [clm_apply_toLp]
    simp only [← partialDeriv_def]
    ring
  · rw [cylPartialTheta_def]
    refine (hh.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_cylToCart_theta x₀ ρ θ ψ)).deriv.trans ?_
    rw [clm_apply_toLp]
    simp only [← partialDeriv_def]
    ring
  · rw [cylPartialPsi_def]
    refine (hh.hasFDerivAt.comp_hasDerivAt ψ (hasDerivAt_cylToCart_psi x₀ ρ θ ψ)).deriv.trans ?_
    rw [clm_apply_toLp]
    simp only [← partialDeriv_def]
    ring

private lemma cylPartial_second_order {h : EuclideanSpace ℝ (Fin 4) → ℝ} {x₀ ρ θ ψ : ℝ}
    (hh : ContDiffAt ℝ 2 h (cylToCart x₀ ρ θ ψ)) :
    let p := cylToCart x₀ ρ θ ψ
    cylPartial2X0 h x₀ ρ θ ψ = partialDeriv2 h 0 0 p ∧
    cylPartial2Rho h x₀ ρ θ ψ =
      Real.cos θ ^ 2 * partialDeriv2 h 1 1 p +
        Real.sin θ ^ 2 * Real.cos ψ ^ 2 * partialDeriv2 h 2 2 p +
        Real.sin θ ^ 2 * Real.sin ψ ^ 2 * partialDeriv2 h 3 3 p +
        2 * Real.cos θ * Real.sin θ * Real.cos ψ * partialDeriv2 h 1 2 p +
        2 * Real.cos θ * Real.sin θ * Real.sin ψ * partialDeriv2 h 1 3 p +
        2 * Real.sin θ ^ 2 * Real.cos ψ * Real.sin ψ * partialDeriv2 h 2 3 p ∧
    cylPartial2Theta h x₀ ρ θ ψ =
      -ρ * Real.cos θ * partialDeriv h 1 p -
        ρ * Real.sin θ * Real.cos ψ * partialDeriv h 2 p -
        ρ * Real.sin θ * Real.sin ψ * partialDeriv h 3 p +
        ρ ^ 2 * Real.sin θ ^ 2 * partialDeriv2 h 1 1 p +
        ρ ^ 2 * Real.cos θ ^ 2 * Real.cos ψ ^ 2 * partialDeriv2 h 2 2 p +
        ρ ^ 2 * Real.cos θ ^ 2 * Real.sin ψ ^ 2 * partialDeriv2 h 3 3 p -
        2 * ρ ^ 2 * Real.sin θ * Real.cos θ * Real.cos ψ * partialDeriv2 h 1 2 p -
        2 * ρ ^ 2 * Real.sin θ * Real.cos θ * Real.sin ψ * partialDeriv2 h 1 3 p +
        2 * ρ ^ 2 * Real.cos θ ^ 2 * Real.cos ψ * Real.sin ψ * partialDeriv2 h 2 3 p ∧
    cylPartial2Psi h x₀ ρ θ ψ =
      -ρ * Real.sin θ * Real.cos ψ * partialDeriv h 2 p -
        ρ * Real.sin θ * Real.sin ψ * partialDeriv h 3 p +
        ρ ^ 2 * Real.sin θ ^ 2 * Real.sin ψ ^ 2 * partialDeriv2 h 2 2 p +
        ρ ^ 2 * Real.sin θ ^ 2 * Real.cos ψ ^ 2 * partialDeriv2 h 3 3 p -
        2 * ρ ^ 2 * Real.sin θ ^ 2 * Real.sin ψ * Real.cos ψ * partialDeriv2 h 2 3 p := by
  dsimp only
  set p := cylToCart x₀ ρ θ ψ
  have hd0 := (contDiffAt_partialDeriv hh 0).differentiableAt one_ne_zero
  have hd1 := (contDiffAt_partialDeriv hh 1).differentiableAt one_ne_zero
  have hd2 := (contDiffAt_partialDeriv hh 2).differentiableAt one_ne_zero
  have hd3 := (contDiffAt_partialDeriv hh 3).differentiableAt one_ne_zero
  have hc21 := partialDeriv2_comm hh 2 1
  have hc31 := partialDeriv2_comm hh 3 1
  have hc32 := partialDeriv2_comm hh 3 2
  obtain ⟨U, hU, hCU⟩ := hh.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hpV⟩
  have hdiffV : ∀ y ∈ V, DifferentiableAt ℝ h y := fun y hy ↦
    ((hCU.mono hVU).contDiffAt (hVo.mem_nhds hy)).differentiableAt two_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hev : (fun t ↦ cylPartialX0 h t ρ θ ψ) =ᶠ[𝓝 x₀]
        fun t ↦ partialDeriv h 0 (cylToCart t ρ θ ψ) := by
      filter_upwards [(hasDerivAt_cylToCart_x0 x₀ ρ θ ψ).continuousAt.preimage_mem_nhds
        (hVo.mem_nhds hpV)] with t ht
      exact (cylPartial_first_order (hdiffV _ ht)).1
    rw [cylPartial2X0_def, hev.deriv_eq]
    refine (hd0.hasFDerivAt.comp_hasDerivAt x₀ (hasDerivAt_cylToCart_x0 x₀ ρ θ ψ)).deriv.trans ?_
    rw [clm_apply_toLp]
    simp only [← partialDeriv_def, ← partialDeriv2_def]
    ring
  · have hev : (fun r ↦ cylPartialRho h x₀ r θ ψ) =ᶠ[𝓝 ρ]
        fun r ↦ Real.cos θ * partialDeriv h 1 (cylToCart x₀ r θ ψ) +
          Real.sin θ * Real.cos ψ * partialDeriv h 2 (cylToCart x₀ r θ ψ) +
          Real.sin θ * Real.sin ψ * partialDeriv h 3 (cylToCart x₀ r θ ψ) := by
      filter_upwards [(hasDerivAt_cylToCart_rho x₀ ρ θ ψ).continuousAt.preimage_mem_nhds
        (hVo.mem_nhds hpV)] with r hr
      exact (cylPartial_first_order (hdiffV _ hr)).2.1
    have hc := hasDerivAt_cylToCart_rho x₀ ρ θ ψ
    have hd := (((hd1.hasFDerivAt.comp_hasDerivAt ρ hc).const_mul (Real.cos θ)).add
      ((hd2.hasFDerivAt.comp_hasDerivAt ρ hc).const_mul (Real.sin θ * Real.cos ψ))).add
      ((hd3.hasFDerivAt.comp_hasDerivAt ρ hc).const_mul (Real.sin θ * Real.sin ψ))
    rw [cylPartial2Rho_def, hev.deriv_eq]
    refine hd.deriv.trans ?_
    dsimp only [Function.comp_apply]
    rw [clm_apply_toLp (fderiv ℝ (partialDeriv h 1) p),
      clm_apply_toLp (fderiv ℝ (partialDeriv h 2) p),
      clm_apply_toLp (fderiv ℝ (partialDeriv h 3) p)]
    simp only [← partialDeriv_def, ← partialDeriv2_def, hc21, hc31, hc32]
    ring
  · have hev : (fun t ↦ cylPartialTheta h x₀ ρ t ψ) =ᶠ[𝓝 θ]
        fun t ↦ -ρ * Real.sin t * partialDeriv h 1 (cylToCart x₀ ρ t ψ) +
          ρ * Real.cos t * Real.cos ψ * partialDeriv h 2 (cylToCart x₀ ρ t ψ) +
          ρ * Real.cos t * Real.sin ψ * partialDeriv h 3 (cylToCart x₀ ρ t ψ) := by
      filter_upwards [(hasDerivAt_cylToCart_theta x₀ ρ θ ψ).continuousAt.preimage_mem_nhds
        (hVo.mem_nhds hpV)] with t ht
      exact (cylPartial_first_order (hdiffV _ ht)).2.2.1
    have hc := hasDerivAt_cylToCart_theta x₀ ρ θ ψ
    have ha1 : HasDerivAt (fun t : ℝ ↦ -ρ * Real.sin t) (-ρ * Real.cos θ) θ := by
      simpa [mul_assoc] using (Real.hasDerivAt_sin θ).const_mul (-ρ)
    have ha2 : HasDerivAt (fun t : ℝ ↦ ρ * Real.cos t * Real.cos ψ)
        (ρ * -Real.sin θ * Real.cos ψ) θ :=
      ((Real.hasDerivAt_cos θ).const_mul ρ).mul_const (Real.cos ψ)
    have ha3 : HasDerivAt (fun t : ℝ ↦ ρ * Real.cos t * Real.sin ψ)
        (ρ * -Real.sin θ * Real.sin ψ) θ :=
      ((Real.hasDerivAt_cos θ).const_mul ρ).mul_const (Real.sin ψ)
    have hd := ((ha1.mul (hd1.hasFDerivAt.comp_hasDerivAt θ hc)).add
      (ha2.mul (hd2.hasFDerivAt.comp_hasDerivAt θ hc))).add
      (ha3.mul (hd3.hasFDerivAt.comp_hasDerivAt θ hc))
    rw [cylPartial2Theta_def, hev.deriv_eq]
    refine hd.deriv.trans ?_
    dsimp only [Function.comp_apply]
    rw [clm_apply_toLp (fderiv ℝ (partialDeriv h 1) p),
      clm_apply_toLp (fderiv ℝ (partialDeriv h 2) p),
      clm_apply_toLp (fderiv ℝ (partialDeriv h 3) p)]
    simp only [← partialDeriv_def, ← partialDeriv2_def, hc21, hc31, hc32]
    ring
  · have hev : (fun s ↦ cylPartialPsi h x₀ ρ θ s) =ᶠ[𝓝 ψ]
        fun s ↦ -ρ * Real.sin θ * Real.sin s * partialDeriv h 2 (cylToCart x₀ ρ θ s) +
          ρ * Real.sin θ * Real.cos s * partialDeriv h 3 (cylToCart x₀ ρ θ s) := by
      filter_upwards [(hasDerivAt_cylToCart_psi x₀ ρ θ ψ).continuousAt.preimage_mem_nhds
        (hVo.mem_nhds hpV)] with s hs
      exact (cylPartial_first_order (hdiffV _ hs)).2.2.2
    have hc := hasDerivAt_cylToCart_psi x₀ ρ θ ψ
    have hb2 : HasDerivAt (fun s : ℝ ↦ -ρ * Real.sin θ * Real.sin s)
        (-ρ * Real.sin θ * Real.cos ψ) ψ :=
      (Real.hasDerivAt_sin ψ).const_mul (-ρ * Real.sin θ)
    have hb3 : HasDerivAt (fun s : ℝ ↦ ρ * Real.sin θ * Real.cos s)
        (ρ * Real.sin θ * -Real.sin ψ) ψ :=
      (Real.hasDerivAt_cos ψ).const_mul (ρ * Real.sin θ)
    have hd := (hb2.mul (hd2.hasFDerivAt.comp_hasDerivAt ψ hc)).add
      (hb3.mul (hd3.hasFDerivAt.comp_hasDerivAt ψ hc))
    rw [cylPartial2Psi_def, hev.deriv_eq]
    refine hd.deriv.trans ?_
    dsimp only [Function.comp_apply]
    rw [clm_apply_toLp (fderiv ℝ (partialDeriv h 2) p),
      clm_apply_toLp (fderiv ℝ (partialDeriv h 3) p)]
    simp only [← partialDeriv_def, ← partialDeriv2_def, hc32]
    ring

/-- Cylindrical coordinate identity for the $\alpha$-axial Weinstein operator at
$p = \mathrm{cylToCart}(x_0, \rho, \theta, \psi)$ when $\sin\theta \neq 0$. -/
theorem axialWeinstein_cylToCart (α : ℝ) {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x₀ ρ θ ψ : ℝ} (hh : ContDiffAt ℝ 2 h (cylToCart x₀ ρ θ ψ)) (hsinθ : Real.sin θ ≠ 0) :
    let p := cylToCart x₀ ρ θ ψ
    (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * Laplacian.laplacian h p -
      α * (p 1 * partialDeriv h 1 p + p 2 * partialDeriv h 2 p + p 3 * partialDeriv h 3 p) =
    ρ ^ 2 * (cylPartial2X0 h x₀ ρ θ ψ + cylPartial2Rho h x₀ ρ θ ψ) -
      (α - 2) * ρ * cylPartialRho h x₀ ρ θ ψ +
      Real.cot θ * cylPartialTheta h x₀ ρ θ ψ +
      cylPartial2Theta h x₀ ρ θ ψ +
      ((Real.sin θ) ^ 2)⁻¹ * cylPartial2Psi h x₀ ρ θ ψ := by
  dsimp only
  have hdh : DifferentiableAt ℝ h (cylToCart x₀ ρ θ ψ) := hh.differentiableAt two_ne_zero
  obtain ⟨hx0, hρ1, hθ1, _⟩ := cylPartial_first_order hdh
  obtain ⟨hx02, hρ2, hθ2, hψ2⟩ := cylPartial_second_order hh
  rw [laplacian_eq_sum_partialDeriv2 hh, Fin.sum_univ_four, hx02, hρ2, hρ1, hθ1, hθ2, hψ2,
    cylToCart_one, cylToCart_two, cylToCart_three, Real.cot_eq_cos_div_sin]
  apply mul_left_cancel₀ (pow_ne_zero 2 hsinθ)
  have hsin_cot : Real.sin θ ^ 2 * (Real.cos θ / Real.sin θ) = Real.cos θ * Real.sin θ := by
    field_simp [hsinθ]
  have hsin_inv : Real.sin θ ^ 2 * ((Real.sin θ) ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 2 hsinθ)
  simp only [mul_add, mul_sub, ← mul_assoc, hsin_cot, hsin_inv, one_mul]
  ring_nf
  rw [Real.cos_sq' θ, Real.cos_sq' ψ]
  ring

/-- Cylindrical coordinate identity for the $\alpha$-Weinstein operator at
$p = \mathrm{cylToCart}(x_0, \rho, \theta, \psi)$ when $\rho \neq 0$, $\sin\theta \neq 0$, and
$\sin\psi \neq 0$. -/
theorem weinstein_cylToCart (α : ℝ) {h : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x₀ ρ θ ψ : ℝ} (hh : ContDiffAt ℝ 2 h (cylToCart x₀ ρ θ ψ))
    (hρ : ρ ≠ 0) (hsinθ : Real.sin θ ≠ 0) (hsinψ : Real.sin ψ ≠ 0) :
    let p := cylToCart x₀ ρ θ ψ
    (ρ / (Real.sin θ * Real.sin ψ)) *
      (p 3 * Laplacian.laplacian h p - α * partialDeriv h 3 p) =
    ρ ^ 2 * (cylPartial2X0 h x₀ ρ θ ψ + cylPartial2Rho h x₀ ρ θ ψ) +
      2 * ρ * cylPartialRho h x₀ ρ θ ψ +
      Real.cot θ * cylPartialTheta h x₀ ρ θ ψ +
      cylPartial2Theta h x₀ ρ θ ψ +
      ((Real.sin θ) ^ 2)⁻¹ * cylPartial2Psi h x₀ ρ θ ψ -
      α * ρ * cylPartialRho h x₀ ρ θ ψ -
      α * Real.cot θ * cylPartialTheta h x₀ ρ θ ψ -
      α * (Real.cot ψ / Real.sin θ ^ 2) * cylPartialPsi h x₀ ρ θ ψ := by
  dsimp only
  have hax := axialWeinstein_cylToCart 0 hh hsinθ
  dsimp only at hax
  have hp2 : cylToCart x₀ ρ θ ψ 1 ^ 2 + cylToCart x₀ ρ θ ψ 2 ^ 2 +
      cylToCart x₀ ρ θ ψ 3 ^ 2 = ρ ^ 2 := by
    rw [cylToCart_one, cylToCart_two, cylToCart_three]
    linear_combination ρ ^ 2 * Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq ψ +
      ρ ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [hp2, zero_mul, sub_zero] at hax
  have hlap_term :
      (ρ / (Real.sin θ * Real.sin ψ)) *
          (cylToCart x₀ ρ θ ψ 3 * Laplacian.laplacian h (cylToCart x₀ ρ θ ψ)) =
        ρ ^ 2 * Laplacian.laplacian h (cylToCart x₀ ρ θ ψ) := by
    rw [cylToCart_three]; field_simp [hsinθ, hsinψ]
  have hdh : DifferentiableAt ℝ h (cylToCart x₀ ρ θ ψ) := hh.differentiableAt two_ne_zero
  obtain ⟨_, hρ1, hθ1, hψ1⟩ := cylPartial_first_order hdh
  have hd3_term :
      ρ * cylPartialRho h x₀ ρ θ ψ + Real.cot θ * cylPartialTheta h x₀ ρ θ ψ +
          (Real.cot ψ / Real.sin θ ^ 2) * cylPartialPsi h x₀ ρ θ ψ =
        (ρ / (Real.sin θ * Real.sin ψ)) * partialDeriv h 3 (cylToCart x₀ ρ θ ψ) := by
    rw [hρ1, hθ1, hψ1, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
    field_simp [hρ, hsinθ, hsinψ]
    ring_nf
    rw [Real.cos_sq' θ, Real.cos_sq' ψ]
    ring
  linear_combination hlap_term + hax + α * hd3_term

/-- Repaired cylindrical characterization (second criterion): for `α ≠ 0`, `0 < ρ`,
`sin θ ≠ 0`, `sin ψ ≠ 0`, and $h$ of class $C^2$ satisfying `IsWeinsteinHarmonicAt α h p` at
$p = \mathrm{cylToCart}(x_0, \rho, \theta, \psi)$, `IsAxialWeinsteinHarmonicAt α h p` holds if and
only if $\cot\theta\,\partial_\theta H + (\cot\psi / \sin^2\theta)\,\partial_\psi H = 0$. -/
theorem weinstein_and_axialWeinstein_cyl_iff {α : ℝ} (hα : α ≠ 0)
    {h : EuclideanSpace ℝ (Fin 4) → ℝ} {x₀ ρ θ ψ : ℝ}
    (hh : ContDiffAt ℝ 2 h (cylToCart x₀ ρ θ ψ))
    (hρ : 0 < ρ) (hsinθ : Real.sin θ ≠ 0) (hsinψ : Real.sin ψ ≠ 0)
    (hw : IsWeinsteinHarmonicAt α h (cylToCart x₀ ρ θ ψ)) :
    IsAxialWeinsteinHarmonicAt α h (cylToCart x₀ ρ θ ψ) ↔
      Real.cot θ * cylPartialTheta h x₀ ρ θ ψ +
        (Real.cot ψ / Real.sin θ ^ 2) * cylPartialPsi h x₀ ρ θ ψ = 0 := by
  have hax := axialWeinstein_cylToCart α hh hsinθ
  have hwe := weinstein_cylToCart α hh hρ.ne' hsinθ hsinψ
  dsimp only at hax hwe
  rw [isWeinsteinHarmonicAt_iff] at hw
  rw [hw, mul_zero] at hwe
  rw [isAxialWeinsteinHarmonicAt_iff, hax]
  have hdiff :
      ρ ^ 2 * (cylPartial2X0 h x₀ ρ θ ψ + cylPartial2Rho h x₀ ρ θ ψ) -
        (α - 2) * ρ * cylPartialRho h x₀ ρ θ ψ +
        Real.cot θ * cylPartialTheta h x₀ ρ θ ψ +
        cylPartial2Theta h x₀ ρ θ ψ +
        ((Real.sin θ) ^ 2)⁻¹ * cylPartial2Psi h x₀ ρ θ ψ =
      α * (Real.cot θ * cylPartialTheta h x₀ ρ θ ψ +
        (Real.cot ψ / Real.sin θ ^ 2) * cylPartialPsi h x₀ ρ θ ψ) := by
    linear_combination -hwe
  rw [hdiff, mul_eq_zero, or_iff_right hα]

/-- Sufficiency of vanishing cylindrical angular derivatives: when $\partial_\theta H = 0$ and
$\partial_\psi H = 0$ at $(x_0, \rho, \theta, \psi)$ with `0 < ρ`, `sin θ ≠ 0`, `sin ψ ≠ 0`, the
Weinstein and axial Weinstein equations at $p = \mathrm{cylToCart}(x_0, \rho, \theta, \psi)$ are
equivalent. -/
theorem isAxialWeinsteinHarmonicAt_of_weinstein_of_cyl_angular_zero (α : ℝ)
    {h : EuclideanSpace ℝ (Fin 4) → ℝ} {x₀ ρ θ ψ : ℝ}
    (hh : ContDiffAt ℝ 2 h (cylToCart x₀ ρ θ ψ))
    (hρ : 0 < ρ) (hsinθ : Real.sin θ ≠ 0) (hsinψ : Real.sin ψ ≠ 0)
    (hθ : cylPartialTheta h x₀ ρ θ ψ = 0) (hψ : cylPartialPsi h x₀ ρ θ ψ = 0) :
    IsWeinsteinHarmonicAt α h (cylToCart x₀ ρ θ ψ) ↔
      IsAxialWeinsteinHarmonicAt α h (cylToCart x₀ ρ θ ψ) := by
  have hax := axialWeinstein_cylToCart α hh hsinθ
  have hwe := weinstein_cylToCart α hh hρ.ne' hsinθ hsinψ
  dsimp only at hax hwe
  rw [isWeinsteinHarmonicAt_iff, isAxialWeinsteinHarmonicAt_iff, hax, hθ]
  have hscale : ρ / (Real.sin θ * Real.sin ψ) ≠ 0 :=
    div_ne_zero hρ.ne' (mul_ne_zero hsinθ hsinψ)
  rw [hθ, hψ] at hwe
  have heq :
      (ρ / (Real.sin θ * Real.sin ψ)) *
        (cylToCart x₀ ρ θ ψ 3 * Laplacian.laplacian h (cylToCart x₀ ρ θ ψ) -
          α * partialDeriv h 3 (cylToCart x₀ ρ θ ψ)) =
      ρ ^ 2 * (cylPartial2X0 h x₀ ρ θ ψ + cylPartial2Rho h x₀ ρ θ ψ) -
        (α - 2) * ρ * cylPartialRho h x₀ ρ θ ψ +
        Real.cot θ * 0 + cylPartial2Theta h x₀ ρ θ ψ +
        ((Real.sin θ) ^ 2)⁻¹ * cylPartial2Psi h x₀ ρ θ ψ := by
    linear_combination hwe
  rw [← heq, mul_eq_zero, or_iff_right hscale]

/-! ### Converse counterexamples on simply connected open domains -/

private lemma hasFDerivAt_div {f g : EuclideanSpace ℝ (Fin 4) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  have hmul : HasFDerivAt (fun y ↦ f y * (g y)⁻¹)
      (f x • (-(g x ^ 2)⁻¹ • g') + (g x)⁻¹ • f') x :=
    hf.mul hinv
  have hdiv : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ :=
    funext fun y ↦ div_eq_mul_inv (f y) (g y)
  rw [hdiv]
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

private lemma proj_single_one (c i : Fin 4) :
    (EuclideanSpace.proj (𝕜 := ℝ) c) (EuclideanSpace.single i (1 : ℝ)) =
      if i = c then 1 else 0 := by
  fin_cases c <;> fin_cases i <;> simp

private lemma arctan_ratio_smooth_and_laplacian (a b : Fin 4) (hab : a ≠ b) :
    let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ Real.arctan (y a / y b)
    (∀ x : EuclideanSpace ℝ (Fin 4), x b ≠ 0 → ContDiffAt ℝ ⊤ h x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4), x b ≠ 0 → ∀ i : Fin 4,
      partialDeriv h i x =
        if i = a then x b / (x b ^ 2 + x a ^ 2)
        else if i = b then -x a / (x b ^ 2 + x a ^ 2)
        else 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4), x b ≠ 0 → Laplacian.laplacian h x = 0) := by
  let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ Real.arctan (y a / y b)
  have hsmooth : ∀ x : EuclideanSpace ℝ (Fin 4), x b ≠ 0 → ContDiffAt ℝ ⊤ h x := fun x hxb ↦
    Real.contDiff_arctan.contDiffAt.comp x
      ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.div
        (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.contDiffAt hxb)
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 4), x b ≠ 0 →
      HasFDerivAt h
        ((x b / (x b ^ 2 + x a ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) a +
          (-x a / (x b ^ 2 + x a ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) b) x := by
    intro x hxb
    have hsq : x b ^ 2 + x a ^ 2 ≠ 0 := by
      have : 0 < x b ^ 2 := sq_pos_of_ne_zero hxb
      nlinarith [sq_nonneg (x a)]
    have ha := (Real.hasDerivAt_arctan (x a / x b)).comp_hasFDerivAt x
      (hasFDerivAt_div (hasFDerivAt_coord a x) (hasFDerivAt_coord b x) hxb)
    refine ha.congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
    field_simp [hxb, hsq]
    ring
  have hp : ∀ x : EuclideanSpace ℝ (Fin 4), x b ≠ 0 → ∀ i : Fin 4,
      partialDeriv h i x =
        if i = a then x b / (x b ^ 2 + x a ^ 2)
        else if i = b then -x a / (x b ^ 2 + x a ^ 2)
        else 0 := by
    intro x hxb i
    rw [partialDeriv_of_hasFDerivAt (hfderiv x hxb) i]
    simp only [add_apply, smul_apply, smul_eq_mul, proj_single_one]
    by_cases hia : i = a
    · rw [ite_eq_left hia, ite_eq_left hia, ite_eq_right (hia.trans_ne hab)]
      ring
    · rw [ite_eq_right hia, ite_eq_right hia]
      by_cases hib : i = b
      · rw [ite_eq_left hib, ite_eq_left hib]
        ring
      · rw [ite_eq_right hib, ite_eq_right hib]
        ring
  have hlap : ∀ x : EuclideanSpace ℝ (Fin 4), x b ≠ 0 → Laplacian.laplacian h x = 0 := by
    intro x hxb
    rw [laplacian_eq_sum_partialDeriv2 ((hsmooth x hxb).of_le le_top)]
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 4) | y b ≠ 0} :=
      isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) b).continuous
    have hsq : x b ^ 2 + x a ^ 2 ≠ 0 := by
      have : 0 < x b ^ 2 := sq_pos_of_ne_zero hxb
      nlinarith [sq_nonneg (x a)]
    have hden : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y b ^ 2 + y a ^ 2)
        ((2 * x b) • EuclideanSpace.proj (𝕜 := ℝ) b +
          (2 * x a) • EuclideanSpace.proj (𝕜 := ℝ) a) x := by
      have hb' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y b ^ 2)
          ((2 * x b) • EuclideanSpace.proj (𝕜 := ℝ) b) x := by
        simpa [mul_comm, pow_one] using HasFDerivAt.pow (hasFDerivAt_coord b x) 2
      have ha' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y a ^ 2)
          ((2 * x a) • EuclideanSpace.proj (𝕜 := ℝ) a) x := by
        simpa [mul_comm, pow_one] using HasFDerivAt.pow (hasFDerivAt_coord a x) 2
      exact hb'.add ha'
    have hterm : ∀ i : Fin 4,
        partialDeriv2 h i i x =
          (if i = a then -2 * x a * x b / (x b ^ 2 + x a ^ 2) ^ 2 else 0) +
          (if i = b then 2 * x a * x b / (x b ^ 2 + x a ^ 2) ^ 2 else 0) := by
      intro i
      by_cases hia : i = a
      · have hib : i ≠ b := hia.trans_ne hab
        have hev : partialDeriv h i =ᶠ[𝓝 x] fun y ↦ y b / (y b ^ 2 + y a ^ 2) := by
          filter_upwards [hopen.mem_nhds hxb] with y hy
          rw [hp y hy i, ite_eq_left hia]
        have hf := hasFDerivAt_div (hasFDerivAt_coord b x) hden hsq
        rw [partialDeriv2_def, partialDeriv_def, hev.fderiv_eq, hf.fderiv]
        simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, proj_single_one,
          ite_eq_left hia, ite_eq_right hib]
        ring
      · by_cases hib : i = b
        · have hev : partialDeriv h i =ᶠ[𝓝 x] fun y ↦ -y a / (y b ^ 2 + y a ^ 2) := by
            filter_upwards [hopen.mem_nhds hxb] with y hy
            rw [hp y hy i, ite_eq_right hia, ite_eq_left hib]
          have hna : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ -y a)
              (-EuclideanSpace.proj (𝕜 := ℝ) a) x :=
            (hasFDerivAt_coord a x).neg
          have hf := hasFDerivAt_div hna hden hsq
          rw [partialDeriv2_def, partialDeriv_def, hev.fderiv_eq, hf.fderiv]
          simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul,
            proj_single_one, ite_eq_right hia, ite_eq_left hib]
          ring
        · have hev : partialDeriv h i =ᶠ[𝓝 x] fun _ ↦ 0 := by
            filter_upwards [hopen.mem_nhds hxb] with y hy
            rw [hp y hy i, ite_eq_right hia, ite_eq_right hib]
          rw [partialDeriv2_def, partialDeriv_def, hev.fderiv_eq,
            ite_eq_right hia, ite_eq_right hib, add_zero]
          simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  exact ⟨hsmooth, hp, hlap⟩

private lemma arctan_ratio_potentials {α : ℝ} (hα : 0 < α) (a b : Fin 4) (hab : a ≠ b)
    (ha0 : a ≠ 0) (ha3 : a ≠ 3) (hb0 : b ≠ 0) (hb3 : b ≠ 3)
    {S : Set (EuclideanSpace ℝ (Fin 4))} (hS : ∀ x ∈ S, x b ≠ 0 ∧ 0 < x 3) :
    let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ Real.arctan (y a / y b)
    IsAlphaHyperbolicHarmonicPotentialOn α h S ∧
      IsAlphaAxialHyperbolicHarmonicPotentialOn α h S := by
  obtain ⟨hsmooth, hp, hlap⟩ := arctan_ratio_smooth_and_laplacian a b hab
  let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ Real.arctan (y a / y b)
  have hC2 : ContDiffOn ℝ 2 h S := fun x hx ↦
    ((hsmooth x (hS x hx).1).of_le le_top).contDiffWithinAt
  have ha12 : a = 1 ∨ a = 2 := by
    fin_cases a
    · exact absurd rfl ha0
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl ha3
  have hb12 : b = 1 ∨ b = 2 := by
    fin_cases b
    · exact absurd rfl hb0
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hb3
  refine ⟨⟨hα, hC2, fun x hx ↦ ⟨(hS x hx).2, ?_⟩⟩,
      ⟨hα, hC2, fun x hx ↦ ⟨cylRho_pos_of_three_pos (hS x hx).2, ?_⟩⟩⟩
  · rw [isWeinsteinHarmonicAt_iff, hlap x (hS x hx).1, hp x (hS x hx).1 3,
      ite_eq_right ha3.symm, ite_eq_right hb3.symm]
    ring
  · rw [isAxialWeinsteinHarmonicAt_iff, hlap x (hS x hx).1]
    rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl
    · exact absurd rfl hab
    · rw [hp x (hS x hx).1 1, hp x (hS x hx).1 2, hp x (hS x hx).1 3]
      simp only [Fin.reduceEq, ↓reduceIte]
      ring
    · rw [hp x (hS x hx).1 1, hp x (hS x hx).1 2, hp x (hS x hx).1 3]
      simp only [Fin.reduceEq, ↓reduceIte]
      ring
    · exact absurd rfl hab

/-- Counterexample to the converse directions of both the first and second criteria:
on the simply connected (convex) open domain `Λ = {x | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3}`, the smooth
potential $h(x) = \arctan(x_2 / x_1)$ satisfies both `IsAlphaHyperbolicHarmonicPotentialOn α h Λ`
and `IsAlphaAxialHyperbolicHarmonicPotentialOn α h Λ` for every `0 < α`, yet violates the axial
symmetry relation $x_2 \partial_1 h = x_1 \partial_2 h$ everywhere on `Λ` and has nonzero
cylindrical angular derivatives $\partial_\theta H \neq 0$ and $\partial_\psi H \neq 0$ at
$(0, 1, \pi/4, \pi/4)$. -/
theorem first_and_second_criterion_converse_counterexample {α : ℝ} (hα : 0 < α) :
    let Λ : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3}
    let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.arctan (x 2 / x 1)
    IsOpen Λ ∧ Convex ℝ Λ ∧
      IsAlphaHyperbolicHarmonicPotentialOn α h Λ ∧
      IsAlphaAxialHyperbolicHarmonicPotentialOn α h Λ ∧
      cylToCart 0 1 (Real.pi / 4) (Real.pi / 4) ∈ Λ ∧
      (∀ x ∈ Λ, x 2 * partialDeriv h 1 x ≠ x 1 * partialDeriv h 2 x) ∧
      cylPartialTheta h 0 1 (Real.pi / 4) (Real.pi / 4) ≠ 0 ∧
      cylPartialPsi h 0 1 (Real.pi / 4) (Real.pi / 4) ≠ 0 := by
  let Λ : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3}
  let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.arctan (x 2 / x 1)
  obtain ⟨hsmooth, hp, _⟩ := arctan_ratio_smooth_and_laplacian 2 1 (by decide)
  obtain ⟨hWein, hAxWein⟩ := arctan_ratio_potentials hα 2 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (S := Λ) fun x hx ↦ ⟨hx.1.ne', hx.2.2⟩
  have hopen : IsOpen Λ :=
    (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
      ((isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).inter
        (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous))
  have hconv : Convex ℝ Λ := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simp [Λ, hb1, hy.1, hy.2.1, hy.2.2]
    · exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha' hx.1) (mul_nonneg hb hy.1.le),
        add_pos_of_pos_of_nonneg (mul_pos ha' hx.2.1) (mul_nonneg hb hy.2.1.le),
        add_pos_of_pos_of_nonneg (mul_pos ha' hx.2.2) (mul_nonneg hb hy.2.2.le)⟩
  have hsc : Real.sin (Real.pi / 4) = √2 / 2 ∧ Real.cos (Real.pi / 4) = √2 / 2 :=
    ⟨Real.sin_pi_div_four, Real.cos_pi_div_four⟩
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hp_mem : cylToCart 0 1 (Real.pi / 4) (Real.pi / 4) ∈ Λ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hsc.1, hsc.2]
  have hnot_axial : ∀ x ∈ Λ, x 2 * partialDeriv h 1 x ≠ x 1 * partialDeriv h 2 x := by
    intro x hx heq
    rw [hp x hx.1.ne' 1, hp x hx.1.ne' 2] at heq
    simp only [Fin.reduceEq, ↓reduceIte] at heq
    have hsq : 0 < x 1 ^ 2 + x 2 ^ 2 := by
      have : 0 < x 1 ^ 2 := sq_pos_of_pos hx.1
      nlinarith [sq_nonneg (x 2)]
    have hdiff : x 2 * (-x 2 / (x 1 ^ 2 + x 2 ^ 2)) - x 1 * (x 1 / (x 1 ^ 2 + x 2 ^ 2)) = -1 := by
      field_simp [hsq.ne']; ring
    linarith
  let p0 := cylToCart 0 1 (Real.pi / 4) (Real.pi / 4)
  have hp0_eq : cylToCart 0 1 (Real.pi / 4) (Real.pi / 4) = p0 := rfl
  obtain ⟨_, _, hθ0, hψ0⟩ := cylPartial_first_order
    ((hsmooth p0 hp_mem.1.ne').differentiableAt (by simp))
  have hp0_1 : p0 1 = √2 / 2 := by simp [p0, hsc.2]
  have hp0_2 : p0 2 = 1 / 2 := by
    simp only [p0, cylToCart_two, one_mul, hsc.1, hsc.2]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hp0_sq : p0 1 ^ 2 + p0 2 ^ 2 = 3 / 4 := by
    rw [hp0_1, hp0_2]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hθ_ne : cylPartialTheta h 0 1 (Real.pi / 4) (Real.pi / 4) ≠ 0 := by
    rw [hθ0, hp0_eq, hp p0 hp_mem.1.ne' 1, hp p0 hp_mem.1.ne' 2, hp p0 hp_mem.1.ne' 3]
    simp only [Fin.reduceEq, ↓reduceIte]
    rw [hp0_sq, hp0_1, hp0_2, hsc.1, hsc.2]
    intro hzero
    have hval : -1 * (√2 / 2) * (-(1 / 2) / (3 / 4)) +
        1 * (√2 / 2) * (√2 / 2) * (√2 / 2 / (3 / 4)) +
        1 * (√2 / 2) * (√2 / 2) * 0 = 2 * √2 / 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hψ_ne : cylPartialPsi h 0 1 (Real.pi / 4) (Real.pi / 4) ≠ 0 := by
    rw [hψ0, hp0_eq, hp p0 hp_mem.1.ne' 2, hp p0 hp_mem.1.ne' 3]
    simp only [Fin.reduceEq, ↓reduceIte]
    rw [hp0_sq, hp0_1, hsc.1, hsc.2]
    intro hzero
    have hval : -1 * (√2 / 2) * (√2 / 2) * (√2 / 2 / (3 / 4)) +
        1 * (√2 / 2) * (√2 / 2) * 0 = -√2 / 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  exact ⟨hopen, hconv, hWein, hAxWein, hp_mem, hnot_axial, hθ_ne, hψ_ne⟩

/-- Counterexample showing that within the joint class of $\alpha$-hyperbolic harmonic and
$\alpha$-axial-hyperbolic harmonic potentials on the simply connected (convex) open domain
`Λ' = {x | 0 < x 2 ∧ 0 < x 3}`, the condition `x 1 = 0` alone does not imply
`partialDeriv h 1 x = 0`: for $h(x) = \arctan(x_1 / x_2)$, both equations hold on `Λ'` for every
`0 < α`, while at $q_0 = (0, 0, 1, 1) \in \Lambda'$ we have $q_0(1) = 0$ and
$\partial_1 h(q_0) = 1 \neq 0$. -/
theorem coord_zero_vanishing_converse_counterexample {α : ℝ} (hα : 0 < α) :
    let Λ' : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 2 ∧ 0 < x 3}
    let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.arctan (x 1 / x 2)
    let q0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 1, 1]
    IsOpen Λ' ∧ Convex ℝ Λ' ∧
      IsAlphaHyperbolicHarmonicPotentialOn α h Λ' ∧
      IsAlphaAxialHyperbolicHarmonicPotentialOn α h Λ' ∧
      q0 ∈ Λ' ∧ q0 1 = 0 ∧ partialDeriv h 1 q0 ≠ 0 := by
  let Λ' : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 2 ∧ 0 < x 3}
  let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.arctan (x 1 / x 2)
  let q0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 1, 1]
  obtain ⟨_, hp, _⟩ := arctan_ratio_smooth_and_laplacian 1 2 (by decide)
  obtain ⟨hWein, hAxWein⟩ := arctan_ratio_potentials hα 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (S := Λ') fun x hx ↦ ⟨hx.1.ne', hx.2⟩
  have hopen : IsOpen Λ' :=
    (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).inter
      (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous)
  have hconv : Convex ℝ Λ' := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simp [Λ', hb1, hy.1, hy.2]
    · exact ⟨add_pos_of_pos_of_nonneg (mul_pos ha' hx.1) (mul_nonneg hb hy.1.le),
        add_pos_of_pos_of_nonneg (mul_pos ha' hx.2) (mul_nonneg hb hy.2.le)⟩
  have hq0_mem : q0 ∈ Λ' := by simp [q0, Λ']
  have hq0_1 : q0 1 = 0 := by simp [q0]
  have hp1_ne : partialDeriv h 1 q0 ≠ 0 := by
    rw [hp q0 hq0_mem.1.ne' 1]; simp [q0]
  exact ⟨hopen, hconv, hWein, hAxWein, hq0_mem, hq0_1, hp1_ne⟩

end Papers.arxiv_2111_01580
