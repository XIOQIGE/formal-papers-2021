module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Benfenati, Giuseppe Bisazza, Paola Causin, "A Learned-SVD approach for Regularization
in Diffuse Optical Tomography", arXiv:2111.13401 (v2), https://arxiv.org/abs/2111.13401. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuous-Wave Diffuse Optical Tomography: Inverse Problem, Diffusion Model, and Rytov Theory

This module formalizes the functional-analytic setting and physical forward models of
continuous-wave Diffuse Optical Tomography (CW-DOT) from Sections 2 and 3.1–3.2 of
Alessandro Benfenati, Giuseppe Bisazza, and Paola Causin, *A Learned-SVD approach for
Regularization in Diffuse Optical Tomography* (`arXiv:2111.13401v2`):

1. **Abstract Banach and Hilbert inverse problem**: physics-driven forward relation
   `IsPhysicsDrivenForwardMap` coupling state equation `A q u = f` and boundary trace `P`, unique
   existence under unique state solvability, bounded linear measurement compatibility, the
   least-squares discrepancy `leastSquaresDiscrepancy`, convexity for continuous linear operators,
   the global minimizer predicate `IsLeastSquaresMinimizer`, exact Hilbert quadratic expansion,
   variational characterization, and Hilbert-adjoint normal equations.
2. **Admissible optical parameter box and steady-state diffusion coefficient**: pointwise
   (`admissibleOpticalBox`) and field-valued (`admissibleOpticalParams`) positive optical domains,
   convexity, nonemptiness, boundedness, the RTE $P_1$-diffusion coefficient `diffusionCoeff`, the
   constant-scattering approximation `approxDiffusionCoeff`, strict domination for $\mu_a > 0$, the
   exact relative discrepancy identity, quantitative absolute error bound, and evaluation at the
   synthetic benchmark constants $\mu_{a,0} = 1/100$ and $(1 - g)\mu_s = 1/10$.
3. **Steady-state diffusion PDE, Fresnel/Robin boundary law, and exact Rytov linearization**:
   differential operators `rytovField`, `robinBoundaryOp`, `diffusionOp`, and `modifiedHelmholtzOp`
   on finite-dimensional real inner product spaces; logarithmic inversion; exact Laplacian and
   nonlinear Rytov PDE identities isolating the quadratic remainder $-u_0 \|\nabla \psi_1\|^2$;
   exact error-free Robin boundary transfer; and smooth 2D Euclidean witnesses `planarBgFluence` and
   `planarPerturbationPhase` on `EuclideanSpace ℝ (Fin 2)` with strictly positive Rytov remainder.

## Main declarations

- **Abstract CW-DOT inverse problem**: `DiffuseOpticalTomography.IsPhysicsDrivenForwardMap`,
  `DiffuseOpticalTomography.IsPhysicsDrivenForwardMap.eq_of_unique_state`,
  `DiffuseOpticalTomography.existsUnique_isPhysicsDrivenForwardMap`,
  `DiffuseOpticalTomography.leastSquaresDiscrepancy`,
  `DiffuseOpticalTomography.convexOn_leastSquaresDiscrepancy`,
  `DiffuseOpticalTomography.convexOn_univ_leastSquaresDiscrepancy`,
  `DiffuseOpticalTomography.IsLeastSquaresMinimizer`,
  `DiffuseOpticalTomography.leastSquaresDiscrepancy_sub_eq`,
  `DiffuseOpticalTomography.isLeastSquaresMinimizer_iff_variational`,
  `DiffuseOpticalTomography.isLeastSquaresMinimizer_iff_normal_eq`,
  `DiffuseOpticalTomography.IsLeastSquaresMinimizer.eq_of_injective`.
- **Optical parameters and diffusion coefficient**:
  `DiffuseOpticalTomography.admissibleOpticalBox`,
  `DiffuseOpticalTomography.admissibleOpticalParams`,
  `DiffuseOpticalTomography.convex_admissibleOpticalBox`,
  `DiffuseOpticalTomography.isBounded_admissibleOpticalBox`,
  `DiffuseOpticalTomography.convex_admissibleOpticalParams`,
  `DiffuseOpticalTomography.diffusionCoeff`, `DiffuseOpticalTomography.approxDiffusionCoeff`,
  `DiffuseOpticalTomography.diffusionCoeff_lt_approxDiffusionCoeff`,
  `DiffuseOpticalTomography.approxDiffusionCoeff_sub_diffusionCoeff_div`,
  `DiffuseOpticalTomography.abs_diffusionCoeff_sub_approxDiffusionCoeff_le`,
  `DiffuseOpticalTomography.benchmark_approxDiffusionCoeff`,
  `DiffuseOpticalTomography.benchmark_diffusionCoeff_background`,
  `DiffuseOpticalTomography.benchmark_diffusionCoeff_relError`.
- **Diffusion PDE, Robin boundary condition, and Rytov linearization**:
  `DiffuseOpticalTomography.rytovField`, `DiffuseOpticalTomography.rytovField_div_log`,
  `DiffuseOpticalTomography.robinBoundaryOp`, `DiffuseOpticalTomography.robinBoundaryOp_rytovField`,
  `DiffuseOpticalTomography.robinBoundaryOp_mul`,
  `DiffuseOpticalTomography.robinBoundaryOp_mul_eq_zero_of_rytovField`,
  `DiffuseOpticalTomography.inner_gradient_eq_zero_and_robinBoundaryOp_mul_eq_zero`,
  `DiffuseOpticalTomography.diffusionOp`, `DiffuseOpticalTomography.modifiedHelmholtzOp`,
  `DiffuseOpticalTomography.laplacian_rytovField`,
  `DiffuseOpticalTomography.diffusionOp_rytovField`,
  `DiffuseOpticalTomography.modifiedHelmholtzOp_mul_of_rytovField`,
  `DiffuseOpticalTomography.norm_modifiedHelmholtzOp_rytov_remainder_le`,
  `DiffuseOpticalTomography.planarBgFluence`, `DiffuseOpticalTomography.planarPerturbationPhase`,
  `DiffuseOpticalTomography.planarBgFluence_diffusionOp_eq_zero`,
  `DiffuseOpticalTomography.exists_planar_rytov_pde_and_robin_witness`.

## Source correspondence

- `setting.tex` (``): ``,
  ``, ``, `` ->
  `IsPhysicsDrivenForwardMap`, `IsPhysicsDrivenForwardMap.eq_measurement`,
  `IsPhysicsDrivenForwardMap.eq_of_unique_state`, `existsUnique_isPhysicsDrivenForwardMap`,
  `leastSquaresDiscrepancy`, `IsLeastSquaresMinimizer`, `leastSquaresDiscrepancy_sub_eq`,
  `isLeastSquaresMinimizer_iff_variational`, `isLeastSquaresMinimizer_iff_normal_eq`.
- `variational.tex` (``, Subsections 3.1–3.2)
  and `numexp.tex` (``, Subsection 5.1):
  ``, ``, ``, ``,
  ``, `` -> `admissibleOpticalBox`, `admissibleOpticalParams`,
  `diffusionCoeff`, `approxDiffusionCoeff`, `approxDiffusionCoeff_sub_diffusionCoeff_div`,
  `abs_diffusionCoeff_sub_approxDiffusionCoeff_le`, `benchmark_diffusionCoeff_relError`,
  `diffusionOp`, `robinBoundaryOp`, `modifiedHelmholtzOp`, `rytovField`, `rytovField_div_log`,
  `laplacian_rytovField`, `diffusionOp_rytovField`, `modifiedHelmholtzOp_mul_of_rytovField`,
  `robinBoundaryOp_mul_eq_zero_of_rytovField`,
  `inner_gradient_eq_zero_and_robinBoundaryOp_mul_eq_zero`, `planarBgFluence`,
  `planarPerturbationPhase`, `exists_planar_rytov_pde_and_robin_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace DiffuseOpticalTomography

open InnerProductSpace Laplacian
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Abstract CW-DOT inverse problem, least-squares discrepancy, and normal equations -/

section PhysicsDrivenForwardMap

variable {Q V W Y : Type*}

/-- Physics-driven forward-map relation coupling a state equation `A q u = f` and a boundary trace
or observation map `P : V → Y`: for every parameter `q : Q`, there exists a state `u : V` solving
`A q u = f` whose trace `P u` equals `F q`. -/
def IsPhysicsDrivenForwardMap (A : Q → V → W) (P : V → Y) (f : W) (F : Q → Y) : Prop :=
  ∀ q, ∃ u, A q u = f ∧ F q = P u

theorem isPhysicsDrivenForwardMap_def (A : Q → V → W) (P : V → Y) (f : W) (F : Q → Y) :
    IsPhysicsDrivenForwardMap A P f F = (∀ q, ∃ u, A q u = f ∧ F q = P u) := rfl

@[simp, grind =] theorem isPhysicsDrivenForwardMap_iff {A : Q → V → W} {P : V → Y} {f : W}
    {F : Q → Y} :
    IsPhysicsDrivenForwardMap A P f F ↔ ∀ q, ∃ u, A q u = f ∧ F q = P u := Iff.rfl

/-- If the state equation `A q u = f` admits at most one solution `u` for each parameter `q`, then
any two physics-driven forward maps associated with `(A, P, f)` coincide. -/
theorem IsPhysicsDrivenForwardMap.eq_of_unique_state {A : Q → V → W} {P : V → Y} {f : W}
    {F₁ F₂ : Q → Y} (h₁ : IsPhysicsDrivenForwardMap A P f F₁)
    (h₂ : IsPhysicsDrivenForwardMap A P f F₂)
    (huniq : ∀ q u₁ u₂, A q u₁ = f → A q u₂ = f → u₁ = u₂) : F₁ = F₂ := by
  funext q
  obtain ⟨u₁, hu₁, hF₁⟩ := h₁ q
  obtain ⟨u₂, hu₂, hF₂⟩ := h₂ q
  rw [hF₁, hF₂, huniq q u₁ u₂ hu₁ hu₂]

/-- If the forward state equation `A q u = f` has a unique solution `u` for every parameter `q`,
then there exists a unique physics-driven parameter-to-observation map `F : Q → Y`. -/
theorem existsUnique_isPhysicsDrivenForwardMap {A : Q → V → W} (P : V → Y) {f : W}
    (hA : ∀ q, ∃! u, A q u = f) : ∃! F, IsPhysicsDrivenForwardMap A P f F := by
  refine ⟨fun q ↦ P (Classical.choose (hA q).exists), fun q ↦ ?_, fun F' hF' ↦ ?_⟩
  · exact ⟨Classical.choose (hA q).exists, Classical.choose_spec (hA q).exists, rfl⟩
  · refine hF'.eq_of_unique_state
      (fun q ↦ ⟨Classical.choose (hA q).exists, Classical.choose_spec (hA q).exists, rfl⟩)
      fun q u₁ u₂ hu₁ hu₂ ↦ (hA q).unique hu₁ hu₂

/-- Compatibility with a bounded linear measurement operator `M : (Q × V × W) →L[ℝ] Y` whose
restriction to `(q, u, f)` agrees with the boundary trace `P u`: for any state `u` solving
`A q u = f` under unique solvability, `F q = M (q, u, f)`. -/
theorem IsPhysicsDrivenForwardMap.eq_measurement
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Q → V → W} {P : V → Y} {f : W} {F : Q → Y} (hF : IsPhysicsDrivenForwardMap A P f F)
    (M : (Q × V × W) →L[ℝ] Y) (hM : ∀ q u, M (q, u, f) = P u) {q : Q} {u : V} (hu : A q u = f)
    (huniq : ∀ u₁ u₂, A q u₁ = f → A q u₂ = f → u₁ = u₂) : F q = M (q, u, f) := by
  obtain ⟨u', hu', hFq⟩ := hF q
  rw [hFq, huniq u' u hu' hu, hM]

end PhysicsDrivenForwardMap

section LeastSquaresNormed

variable {Θ Y : Type*} [NormedAddCommGroup Y]

/-- Least-squares data discrepancy functional `(1 / 2) * ‖F θ - y‖ ^ 2` measuring the squared norm
residual between predicted observations `F θ` and measured data `y` in a normed data space `Y`. -/
noncomputable def leastSquaresDiscrepancy (F : Θ → Y) (y : Y) (θ : Θ) : ℝ :=
  (1 / 2 : ℝ) * ‖F θ - y‖ ^ 2

theorem leastSquaresDiscrepancy_def (F : Θ → Y) (y : Y) (θ : Θ) :
    leastSquaresDiscrepancy F y θ = (1 / 2 : ℝ) * ‖F θ - y‖ ^ 2 := rfl

@[simp, grind =] theorem leastSquaresDiscrepancy_self (F : Θ → Y) (θ : Θ) :
    leastSquaresDiscrepancy F (F θ) θ = 0 := by simp [leastSquaresDiscrepancy]

@[simp, grind =] theorem leastSquaresDiscrepancy_zero_right (F : Θ → Y) (θ : Θ) :
    leastSquaresDiscrepancy F 0 θ = (1 / 2 : ℝ) * ‖F θ‖ ^ 2 := by simp [leastSquaresDiscrepancy]

/-- The least-squares discrepancy functional is everywhere nonnegative. -/
theorem leastSquaresDiscrepancy_nonneg (F : Θ → Y) (y : Y) (θ : Θ) :
    0 ≤ leastSquaresDiscrepancy F y θ := by rw [leastSquaresDiscrepancy]; positivity

@[simp, grind =] theorem leastSquaresDiscrepancy_eq_zero_iff {F : Θ → Y} {y : Y} {θ : Θ} :
    leastSquaresDiscrepancy F y θ = 0 ↔ F θ = y := by simp [leastSquaresDiscrepancy, sub_eq_zero]

/-- Strict positivity of the least-squares discrepancy characterizes nonzero residual `F θ ≠ y`. -/
theorem leastSquaresDiscrepancy_pos_iff {F : Θ → Y} {y : Y} {θ : Θ} :
    0 < leastSquaresDiscrepancy F y θ ↔ F θ ≠ y := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, leastSquaresDiscrepancy_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨leastSquaresDiscrepancy_nonneg F y θ, h⟩⟩

/-- If the forward map `F : Θ → Y` is continuous on a topological parameter space `Θ`, then the
least-squares discrepancy `θ ↦ leastSquaresDiscrepancy F y θ` is continuous for every datum `y`. -/
theorem Continuous.leastSquaresDiscrepancy [TopologicalSpace Θ] {F : Θ → Y} (hF : Continuous F)
    (y : Y) : Continuous (DiffuseOpticalTomography.leastSquaresDiscrepancy F y) :=
  continuous_const.mul (((hF.sub continuous_const).norm).pow 2)

/-- Global minimizer predicate for the abstract DOT least-squares reconstruction problem
`θStar ∈ argmin_{θ : Θ} (1 / 2) ‖F θ - y‖ ^ 2`. -/
def IsLeastSquaresMinimizer (F : Θ → Y) (y : Y) (θStar : Θ) : Prop :=
  ∀ θ, leastSquaresDiscrepancy F y θStar ≤ leastSquaresDiscrepancy F y θ

theorem isLeastSquaresMinimizer_def (F : Θ → Y) (y : Y) (θStar : Θ) :
    IsLeastSquaresMinimizer F y θStar =
      (∀ θ, leastSquaresDiscrepancy F y θStar ≤ leastSquaresDiscrepancy F y θ) := rfl

@[simp, grind =] theorem isLeastSquaresMinimizer_iff {F : Θ → Y} {y : Y} {θStar : Θ} :
    IsLeastSquaresMinimizer F y θStar ↔
      ∀ θ, leastSquaresDiscrepancy F y θStar ≤ leastSquaresDiscrepancy F y θ := Iff.rfl

/-- Minimizing `(1 / 2) * ‖F θ - y‖ ^ 2` is equivalent to minimizing the residual norm
`‖F θ - y‖`. -/
theorem isLeastSquaresMinimizer_iff_norm_le {F : Θ → Y} {y : Y} {θStar : Θ} :
    IsLeastSquaresMinimizer F y θStar ↔ ∀ θ, ‖F θStar - y‖ ≤ ‖F θ - y‖ := by
  refine forall_congr' fun θ ↦ ?_
  rw [leastSquaresDiscrepancy, leastSquaresDiscrepancy,
    mul_le_mul_iff_of_pos_left (by positivity), sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- Any exact solution `F θStar = y` of the noise-free inverse problem is a global least-squares
minimizer. -/
theorem isLeastSquaresMinimizer_of_eq {F : Θ → Y} {y : Y} {θStar : Θ} (h : F θStar = y) :
    IsLeastSquaresMinimizer F y θStar := by
  intro θ
  rw [leastSquaresDiscrepancy_eq_zero_iff.2 h]
  exact leastSquaresDiscrepancy_nonneg F y θ

end LeastSquaresNormed

section LeastSquaresConvex

variable {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- On any convex parameter set `C ⊆ H`, the least-squares discrepancy of a continuous linear
forward operator `L : H →L[ℝ] K` is convex. -/
theorem convexOn_leastSquaresDiscrepancy {C : Set H} (hC : Convex ℝ C) (L : H →L[ℝ] K) (y : K) :
    ConvexOn ℝ C (leastSquaresDiscrepancy L y) := by
  refine ⟨hC, fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [leastSquaresDiscrepancy, smul_eq_mul]
  have hlin : L (a • θ₁ + b • θ₂) - y = a • (L θ₁ - y) + b • (L θ₂ - y) := by
    calc
      L (a • θ₁ + b • θ₂) - y = a • L θ₁ + b • L θ₂ - (a + b) • y := by
        rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (L θ₁ - y) + b • (L θ₂ - y) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖L (a • θ₁ + b • θ₂) - y‖ ≤ a * ‖L θ₁ - y‖ + b * ‖L θ₂ - y‖ := by
    rw [hlin]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
  have hsq : (a * ‖L θ₁ - y‖ + b * ‖L θ₂ - y‖) ^ 2 ≤
      a * ‖L θ₁ - y‖ ^ 2 + b * ‖L θ₂ - y‖ ^ 2 := by
    have hdiff : a * ‖L θ₁ - y‖ ^ 2 + b * ‖L θ₂ - y‖ ^ 2 -
        (a * ‖L θ₁ - y‖ + b * ‖L θ₂ - y‖) ^ 2 =
        a * b * (‖L θ₁ - y‖ - ‖L θ₂ - y‖) ^ 2 := by
      calc
        a * ‖L θ₁ - y‖ ^ 2 + b * ‖L θ₂ - y‖ ^ 2 - (a * ‖L θ₁ - y‖ + b * ‖L θ₂ - y‖) ^ 2
          = (a + b) * (a * ‖L θ₁ - y‖ ^ 2 + b * ‖L θ₂ - y‖ ^ 2) -
              (a * ‖L θ₁ - y‖ + b * ‖L θ₂ - y‖) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (‖L θ₁ - y‖ - ‖L θ₂ - y‖) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖L θ₁ - y‖ - ‖L θ₂ - y‖))]
  linarith [(pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq]

/-- For a continuous linear forward operator `L : H →L[ℝ] K`, the least-squares discrepancy is
convex on the entire space `Set.univ`. -/
theorem convexOn_univ_leastSquaresDiscrepancy (L : H →L[ℝ] K) (y : K) :
    ConvexOn ℝ Set.univ (leastSquaresDiscrepancy L y) :=
  convexOn_leastSquaresDiscrepancy convex_univ L y

end LeastSquaresConvex

section LeastSquaresVariational

variable {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Exact Hilbert-space quadratic expansion of the least-squares discrepancy around any reference
parameter `θStar` for a continuous linear forward operator `L : H →L[ℝ] K`. -/
theorem leastSquaresDiscrepancy_sub_eq (L : H →L[ℝ] K) (y : K) (θ θStar : H) :
    leastSquaresDiscrepancy L y θ - leastSquaresDiscrepancy L y θStar =
      ⟪L θStar - y, L (θ - θStar)⟫ + (1 / 2 : ℝ) * ‖L (θ - θStar)‖ ^ 2 := by
  have hdecomp : L θ - y = (L θStar - y) + L (θ - θStar) := by rw [map_sub]; abel
  rw [leastSquaresDiscrepancy, leastSquaresDiscrepancy, hdecomp, norm_add_sq_real]
  ring

/-- First-order variational characterization of least-squares minimizers for a continuous linear
forward map into a real inner product space: `θStar` minimizes `leastSquaresDiscrepancy L y` if and
only if the residual `L θStar - y` is orthogonal to the range of `L`. -/
theorem isLeastSquaresMinimizer_iff_variational (L : H →L[ℝ] K) (y : K) (θStar : H) :
    IsLeastSquaresMinimizer L y θStar ↔ ∀ v : H, ⟪L θStar - y, L v⟫ = 0 := by
  refine ⟨fun hmin v ↦ ?_, fun horth θ ↦ ?_⟩
  · set a : ℝ := ⟪L θStar - y, L v⟫
    set b : ℝ := ‖L v‖ ^ 2
    have hquad : ∀ t : ℝ, 0 ≤ t * a + (1 / 2 : ℝ) * t ^ 2 * b := by
      intro t
      have hsub := leastSquaresDiscrepancy_sub_eq L y (θStar + t • v) θStar
      rw [add_sub_cancel_left, map_smul, inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs] at hsub
      linarith [sub_nonneg.2 (hmin (θStar + t • v))]
    by_cases hb : b = 0
    · have hLv : L v = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hb)
      simp [a, hLv]
    · have hb_pos : 0 < b := lt_of_le_of_ne (sq_nonneg ‖L v‖) (Ne.symm hb)
      have hspec := hquad (-a / b)
      have hcalc : (-a / b) * a + (1 / 2 : ℝ) * (-a / b) ^ 2 * b = -(a ^ 2 / (2 * b)) := by
        field_simp [hb_pos.ne']; ring
      rw [hcalc] at hspec
      have ha_sq_le : a ^ 2 ≤ 0 := by
        have h2b : (0 : ℝ) < 2 * b := by positivity
        have hdiv_le : a ^ 2 / (2 * b) ≤ 0 := by linarith
        linarith [(div_le_iff₀ h2b).1 hdiv_le]
      exact sq_eq_zero_iff.1 (le_antisymm ha_sq_le (sq_nonneg a))
  · have hsub := leastSquaresDiscrepancy_sub_eq L y θ θStar
    rw [horth (θ - θStar), zero_add] at hsub
    linarith [show 0 ≤ (1 / 2 : ℝ) * ‖L (θ - θStar)‖ ^ 2 by positivity]

/-- If the continuous linear forward operator `L : H →L[ℝ] K` is injective, then the least-squares
minimizer for any datum `y : K` is unique whenever it exists. -/
theorem IsLeastSquaresMinimizer.eq_of_injective {L : H →L[ℝ] K} (hL : Function.Injective L)
    {y : K} {θ₁ θ₂ : H} (h₁ : IsLeastSquaresMinimizer L y θ₁)
    (h₂ : IsLeastSquaresMinimizer L y θ₂) : θ₁ = θ₂ := by
  have hv₁ := (isLeastSquaresMinimizer_iff_variational L y θ₁).1 h₁ (θ₁ - θ₂)
  have hv₂ := (isLeastSquaresMinimizer_iff_variational L y θ₂).1 h₂ (θ₁ - θ₂)
  have hdiff : ⟪L (θ₁ - θ₂), L (θ₁ - θ₂)⟫ = 0 := by
    calc
      ⟪L (θ₁ - θ₂), L (θ₁ - θ₂)⟫
        = ⟪(L θ₁ - y) - (L θ₂ - y), L (θ₁ - θ₂)⟫ := by rw [map_sub]; congr 1; abel
      _ = ⟪L θ₁ - y, L (θ₁ - θ₂)⟫ - ⟪L θ₂ - y, L (θ₁ - θ₂)⟫ := inner_sub_left _ _ _
      _ = 0 := by rw [hv₁, hv₂, sub_self]
  exact sub_eq_zero.1 (hL (by rw [inner_self_eq_zero.1 hdiff, map_zero]))

end LeastSquaresVariational

section LeastSquaresNormalEq

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Normal-equation characterization in real Hilbert spaces: for a bounded linear forward operator
`L : H →L[ℝ] K`, `θStar` minimizes `leastSquaresDiscrepancy L y` if and only if it solves the
Hilbert-adjoint normal equation `L.adjoint (L θStar) = L.adjoint y`. -/
theorem isLeastSquaresMinimizer_iff_normal_eq (L : H →L[ℝ] K) (y : K) (θStar : H) :
    IsLeastSquaresMinimizer L y θStar ↔ L.adjoint (L θStar) = L.adjoint y := by
  rw [isLeastSquaresMinimizer_iff_variational]
  refine ⟨fun horth ↦ ?_, fun hnorm v ↦ ?_⟩
  · apply sub_eq_zero.1
    rw [← map_sub]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact horth v
  · rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, hnorm, sub_self, inner_zero_left]

end LeastSquaresNormalEq

/-! ### 2. Admissible optical parameter space and RTE diffusion coefficient -/

section OpticalParameters

/-- Pointwise admissible optical parameter box
`{(μ_a, μ_s) : ℝ × ℝ | 0 < μ_a ≤ muaMax ∧ 0 < μ_s ≤ musMax}` for absorption and scattering
coefficients bounded above by `muaMax` and `musMax`. -/
def admissibleOpticalBox (muaMax musMax : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 ≤ muaMax ∧ 0 < p.2 ∧ p.2 ≤ musMax}

theorem admissibleOpticalBox_def (muaMax musMax : ℝ) :
    admissibleOpticalBox muaMax musMax =
      {p | 0 < p.1 ∧ p.1 ≤ muaMax ∧ 0 < p.2 ∧ p.2 ≤ musMax} := rfl

@[simp, grind =] theorem mem_admissibleOpticalBox_iff {muaMax musMax : ℝ} {p : ℝ × ℝ} :
    p ∈ admissibleOpticalBox muaMax musMax ↔
      0 < p.1 ∧ p.1 ≤ muaMax ∧ 0 < p.2 ∧ p.2 ≤ musMax := Iff.rfl

/-- `admissibleOpticalBox muaMax musMax` is the Cartesian product `Ioc 0 muaMax ×ˢ Ioc 0 musMax`. -/
theorem admissibleOpticalBox_eq_prod_Ioc (muaMax musMax : ℝ) :
    admissibleOpticalBox muaMax musMax = Set.Ioc 0 muaMax ×ˢ Set.Ioc 0 musMax := by
  ext ⟨μ_a, μ_s⟩; simp [and_assoc]

/-- The pointwise admissible optical box is convex in `ℝ × ℝ`. -/
theorem convex_admissibleOpticalBox (muaMax musMax : ℝ) :
    Convex ℝ (admissibleOpticalBox muaMax musMax) := by
  rw [admissibleOpticalBox_eq_prod_Ioc]
  exact (convex_Ioc 0 muaMax).prod (convex_Ioc 0 musMax)

/-- The pointwise admissible optical box is nonempty if and only if both upper bounds are strictly
positive. -/
@[simp, grind =] theorem admissibleOpticalBox_nonempty_iff {muaMax musMax : ℝ} :
    (admissibleOpticalBox muaMax musMax).Nonempty ↔ 0 < muaMax ∧ 0 < musMax := by
  rw [admissibleOpticalBox_eq_prod_Ioc, Set.prod_nonempty_iff, Set.nonempty_Ioc, Set.nonempty_Ioc]

/-- For strictly positive upper bounds `0 < muaMax` and `0 < musMax`, `admissibleOpticalBox` is
nonempty. -/
theorem admissibleOpticalBox_nonempty {muaMax musMax : ℝ} (ha : 0 < muaMax) (hs : 0 < musMax) :
    (admissibleOpticalBox muaMax musMax).Nonempty :=
  admissibleOpticalBox_nonempty_iff.2 ⟨ha, hs⟩

/-- The pointwise admissible optical box is metrically bounded in `ℝ × ℝ`. -/
theorem isBounded_admissibleOpticalBox (muaMax musMax : ℝ) :
    Bornology.IsBounded (admissibleOpticalBox muaMax musMax) := by
  rw [admissibleOpticalBox_eq_prod_Ioc]
  exact (Metric.isBounded_Ioc 0 muaMax).prod (Metric.isBounded_Ioc 0 musMax)

/-- Spatially distributed admissible optical coefficient pairs `(μ_a, μ_s)` on a tissue domain
`Ω ⊆ E` whose values at every `r ∈ Ω` belong to `admissibleOpticalBox muaMax musMax`. -/
def admissibleOpticalParams {E : Type*} (Ω : Set E) (muaMax musMax : ℝ) :
    Set ((E → ℝ) × (E → ℝ)) :=
  {q | ∀ r ∈ Ω, (q.1 r, q.2 r) ∈ admissibleOpticalBox muaMax musMax}

theorem admissibleOpticalParams_def {E : Type*} (Ω : Set E) (muaMax musMax : ℝ) :
    admissibleOpticalParams Ω muaMax musMax =
      {q | ∀ r ∈ Ω, (q.1 r, q.2 r) ∈ admissibleOpticalBox muaMax musMax} := rfl

@[simp, grind =] theorem mem_admissibleOpticalParams_iff {E : Type*} {Ω : Set E}
    {muaMax musMax : ℝ} {q : (E → ℝ) × (E → ℝ)} :
    q ∈ admissibleOpticalParams Ω muaMax musMax ↔
      ∀ r ∈ Ω, (q.1 r, q.2 r) ∈ admissibleOpticalBox muaMax musMax := Iff.rfl

/-- The set of spatially distributed admissible optical parameter fields on `Ω` is convex. -/
theorem convex_admissibleOpticalParams {E : Type*} (Ω : Set E) (muaMax musMax : ℝ) :
    Convex ℝ (admissibleOpticalParams Ω muaMax musMax) :=
  fun _ hq₁ _ hq₂ _ _ ha hb hab r hr ↦
    convex_admissibleOpticalBox muaMax musMax (hq₁ r hr) (hq₂ r hr) ha hb hab

/-- For positive upper bounds `0 < muaMax` and `0 < musMax`, `admissibleOpticalParams Ω` is
nonempty on any domain `Ω`. -/
theorem admissibleOpticalParams_nonempty {E : Type*} (Ω : Set E) {muaMax musMax : ℝ}
    (ha : 0 < muaMax) (hs : 0 < musMax) :
    (admissibleOpticalParams Ω muaMax musMax).Nonempty :=
  ⟨(fun _ ↦ muaMax, fun _ ↦ musMax), fun _ _ ↦ ⟨ha, le_rfl, hs, le_rfl⟩⟩

/-- Exact steady-state optical diffusion coefficient `D = (3 * (μ_a + (1 - g) * μ_s))⁻¹` from the
spherical-harmonics ($P_1$) expansion of the Radiative Transfer Equation, with anisotropy factor
`g`, absorption `μ_a`, and scattering `μ_s`. -/
noncomputable def diffusionCoeff (g μ_a μ_s : ℝ) : ℝ := (3 * (μ_a + (1 - g) * μ_s))⁻¹

theorem diffusionCoeff_def (g μ_a μ_s : ℝ) :
    diffusionCoeff g μ_a μ_s = (3 * (μ_a + (1 - g) * μ_s))⁻¹ := rfl

/-- Constant-scattering CW-DOT approximation `D ≈ (3 * (1 - g) * μ_s)⁻¹` obtained in the
scattering-dominated regime `μ_a ≪ (1 - g) * μ_s`. -/
noncomputable def approxDiffusionCoeff (g μ_s : ℝ) : ℝ := (3 * (1 - g) * μ_s)⁻¹

theorem approxDiffusionCoeff_def (g μ_s : ℝ) :
    approxDiffusionCoeff g μ_s = (3 * (1 - g) * μ_s)⁻¹ := rfl

@[simp, grind =] theorem diffusionCoeff_zero_absorption (g μ_s : ℝ) :
    diffusionCoeff g 0 μ_s = approxDiffusionCoeff g μ_s := by
  rw [diffusionCoeff, approxDiffusionCoeff]; ring_nf

/-- In forward/sub-ballistic scattering media (`g < 1`) with nonnegative absorption `0 ≤ μ_a` and
positive scattering `0 < μ_s`, the exact diffusion coefficient is strictly positive. -/
theorem diffusionCoeff_pos {g μ_a μ_s : ℝ} (hg : g < 1) (ha : 0 ≤ μ_a) (hs : 0 < μ_s) :
    0 < diffusionCoeff g μ_a μ_s := by
  rw [diffusionCoeff]
  have h1g : 0 < 1 - g := sub_pos.2 hg
  positivity

/-- For `g < 1` and `0 < μ_s`, the reduced constant-scattering diffusion coefficient is strictly
positive. -/
theorem approxDiffusionCoeff_pos {g μ_s : ℝ} (hg : g < 1) (hs : 0 < μ_s) :
    0 < approxDiffusionCoeff g μ_s := by
  simpa using diffusionCoeff_pos hg le_rfl hs

/-- Any optical parameter pair `(μ_a, μ_s)` in `admissibleOpticalBox muaMax musMax` with `g < 1`
has strictly positive exact diffusion coefficient. -/
theorem diffusionCoeff_pos_of_mem_admissibleOpticalBox {g muaMax musMax : ℝ} {p : ℝ × ℝ}
    (hg : g < 1) (hp : p ∈ admissibleOpticalBox muaMax musMax) :
    0 < diffusionCoeff g p.1 p.2 :=
  diffusionCoeff_pos hg hp.1.le hp.2.2.1

/-- Nonnegative absorption decreases the exact diffusion coefficient relative to the
zero-absorption scattering approximation. -/
theorem diffusionCoeff_le_approxDiffusionCoeff {g μ_a μ_s : ℝ} (hg : g < 1) (ha : 0 ≤ μ_a)
    (hs : 0 < μ_s) : diffusionCoeff g μ_a μ_s ≤ approxDiffusionCoeff g μ_s := by
  rw [diffusionCoeff, approxDiffusionCoeff]
  have h1g : 0 < 1 - g := sub_pos.2 hg
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- Strictly positive absorption `0 < μ_a` strictly lowers `diffusionCoeff g μ_a μ_s` below
`approxDiffusionCoeff g μ_s`. -/
theorem diffusionCoeff_lt_approxDiffusionCoeff {g μ_a μ_s : ℝ} (hg : g < 1) (ha : 0 < μ_a)
    (hs : 0 < μ_s) : diffusionCoeff g μ_a μ_s < approxDiffusionCoeff g μ_s := by
  rw [diffusionCoeff, approxDiffusionCoeff]
  have h1g : 0 < 1 - g := sub_pos.2 hg
  exact inv_strictAnti₀ (by positivity) (by nlinarith)

/-- Exact relative discrepancy identity between `approxDiffusionCoeff` and `diffusionCoeff`: the
relative error equals the absorption-to-transport ratio `μ_a / (μ_a + (1 - g) * μ_s)`. -/
theorem approxDiffusionCoeff_sub_diffusionCoeff_div {g μ_a μ_s : ℝ} (hg : g < 1) (ha : 0 ≤ μ_a)
    (hs : 0 < μ_s) :
    (approxDiffusionCoeff g μ_s - diffusionCoeff g μ_a μ_s) / approxDiffusionCoeff g μ_s =
      μ_a / (μ_a + (1 - g) * μ_s) := by
  have h1g : 0 < 1 - g := sub_pos.2 hg
  have hden1 : 3 * (1 - g) * μ_s ≠ 0 := by positivity
  have hden2 : μ_a + (1 - g) * μ_s ≠ 0 := by positivity
  have hden3 : 3 * (μ_a + (1 - g) * μ_s) ≠ 0 := by positivity
  rw [approxDiffusionCoeff, diffusionCoeff]
  field_simp [hden1, hden2, hden3]
  ring

/-- Quantitative absolute error bound for the constant-scattering diffusion approximation in terms
of the dimensionless ratio `μ_a / ((1 - g) * μ_s)`. -/
theorem abs_diffusionCoeff_sub_approxDiffusionCoeff_le {g μ_a μ_s : ℝ} (hg : g < 1)
    (ha : 0 ≤ μ_a) (hs : 0 < μ_s) :
    |diffusionCoeff g μ_a μ_s - approxDiffusionCoeff g μ_s| ≤
      approxDiffusionCoeff g μ_s * (μ_a / ((1 - g) * μ_s)) := by
  have h1g : 0 < 1 - g := sub_pos.2 hg
  have happrox_pos : 0 < approxDiffusionCoeff g μ_s := approxDiffusionCoeff_pos hg hs
  have hle : diffusionCoeff g μ_a μ_s ≤ approxDiffusionCoeff g μ_s :=
    diffusionCoeff_le_approxDiffusionCoeff hg ha hs
  have hrel := approxDiffusionCoeff_sub_diffusionCoeff_div hg ha hs
  have hdiff : approxDiffusionCoeff g μ_s - diffusionCoeff g μ_a μ_s =
      approxDiffusionCoeff g μ_s * (μ_a / (μ_a + (1 - g) * μ_s)) := by
    rwa [div_eq_iff happrox_pos.ne', mul_comm] at hrel
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle), hdiff]
  have hpos_s : 0 < (1 - g) * μ_s := mul_pos h1g hs
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left ha hpos_s (by linarith)) happrox_pos.le

/-- Evaluation of `approxDiffusionCoeff` on the benchmark reduced scattering parameter
`(1 - g) * μ_s = 1 / 10` (`0.1` cm⁻¹), yielding `D = 10 / 3` cm. -/
theorem benchmark_approxDiffusionCoeff {g μ_s : ℝ} (hred : (1 - g) * μ_s = 1 / 10) :
    approxDiffusionCoeff g μ_s = 10 / 3 := by
  rw [approxDiffusionCoeff, mul_assoc, hred]; norm_num

/-- Evaluation of the exact `diffusionCoeff` at the benchmark background absorption
`μ_{a,0} = 1 / 100` (`0.01` cm⁻¹) and reduced scattering `(1 - g) * μ_s = 1 / 10` (`0.1` cm⁻¹),
yielding `100 / 33` cm. -/
theorem benchmark_diffusionCoeff_background {g μ_s : ℝ} (hred : (1 - g) * μ_s = 1 / 10) :
    diffusionCoeff g (1 / 100) μ_s = 100 / 33 := by
  rw [diffusionCoeff, hred]; norm_num

/-- At the benchmark tissue values `μ_{a,0} = 1 / 100` and `(1 - g) * μ_s = 1 / 10`, the exact
relative discrepancy of the constant-scattering diffusion approximation equals `1 / 11`. -/
theorem benchmark_diffusionCoeff_relError {g μ_s : ℝ} (hred : (1 - g) * μ_s = 1 / 10) :
    (approxDiffusionCoeff g μ_s - diffusionCoeff g (1 / 100) μ_s) /
      approxDiffusionCoeff g μ_s = 1 / 11 := by
  rw [benchmark_approxDiffusionCoeff hred, benchmark_diffusionCoeff_background hred]; norm_num

end OpticalParameters

/-! ### 3. Steady-state diffusion PDE, Fresnel/Robin boundary law, and exact Rytov theory -/

section RytovAnsatz

variable {E : Type*}

/-- Exponential Rytov change of variables `u r = u₀ r * exp (ψ₁ r)` expressing a perturbed photon
fluence field in terms of a background fluence `u₀` and logarithmic amplitude fluctuation `ψ₁`. -/
noncomputable def rytovField (u₀ ψ₁ : E → ℝ) (r : E) : ℝ := u₀ r * Real.exp (ψ₁ r)

theorem rytovField_def (u₀ ψ₁ : E → ℝ) (r : E) :
    rytovField u₀ ψ₁ r = u₀ r * Real.exp (ψ₁ r) := rfl

@[simp, grind =] theorem rytovField_zero_perturbation (u₀ : E → ℝ) (r : E) :
    rytovField u₀ 0 r = u₀ r := by simp [rytovField]

@[simp, grind =] theorem rytovField_zero_background (ψ₁ : E → ℝ) (r : E) :
    rytovField 0 ψ₁ r = 0 := by simp [rytovField]

/-- Wherever the background fluence `u₀ r` is strictly positive, the Rytov field `rytovField u₀ ψ₁`
is strictly positive. -/
theorem rytovField_pos {u₀ ψ₁ : E → ℝ} {r : E} (hu₀ : 0 < u₀ r) :
    0 < rytovField u₀ ψ₁ r :=
  mul_pos hu₀ (Real.exp_pos (ψ₁ r))

/-- Wherever the background fluence `u₀ r` is strictly positive, the logarithmic amplitude ratio
`log (rytovField u₀ ψ₁ r / u₀ r)` recovers `ψ₁ r` identically. -/
theorem rytovField_div_log {u₀ ψ₁ : E → ℝ} {r : E} (hu₀ : 0 < u₀ r) :
    Real.log (rytovField u₀ ψ₁ r / u₀ r) = ψ₁ r := by
  rw [rytovField, mul_div_cancel_left₀ _ hu₀.ne', Real.log_exp]

end RytovAnsatz

section RobinBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma gradient_fun_mul {f g : E → ℝ} {r : E}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    gradient (fun x ↦ f x * g x) r = f r • gradient g r + g r • gradient f r := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left]
  change fderiv ℝ (f * g) r v = _
  simp only [fderiv_mul hf hg, add_apply, smul_apply, smul_eq_mul,
    inner_add_left, inner_smul_left, conj_trivial, inner_gradient_left]

private lemma gradient_exp_comp {ψ₁ : E → ℝ} {r : E} (hψ₁ : DifferentiableAt ℝ ψ₁ r) :
    gradient (fun x ↦ Real.exp (ψ₁ x)) r = Real.exp (ψ₁ r) • gradient ψ₁ r :=
  ((Real.hasDerivAt_exp (ψ₁ r)).comp_hasGradientAt hψ₁.hasGradientAt).gradient

/-- Pointwise gradient of `rytovField u₀ ψ₁` at a point `r` where `u₀` and `ψ₁` are differentiable:
`∇(u₀ e^{ψ₁})(r) = e^{ψ₁(r)} (∇u₀(r) + u₀(r) ∇ψ₁(r))`. -/
theorem gradient_rytovField {u₀ ψ₁ : E → ℝ} {r : E}
    (hu₀ : DifferentiableAt ℝ u₀ r) (hψ₁ : DifferentiableAt ℝ ψ₁ r) :
    gradient (rytovField u₀ ψ₁) r =
      Real.exp (ψ₁ r) • (gradient u₀ r + u₀ r • gradient ψ₁ r) := by
  change gradient (fun x ↦ u₀ x * Real.exp (ψ₁ x)) r = _
  rw [gradient_fun_mul hu₀ (hψ₁.exp), gradient_exp_comp hψ₁, smul_add, add_comm,
    smul_comm (u₀ r) (Real.exp (ψ₁ r))]

/-- Outward Fresnel/Robin boundary operator `D * ⟪gradient u r, n r⟫ + (2 * Ac)⁻¹ * u r` modeling
photon flux reflection/transmission at a tissue interface with outward normal field `n` and
accommodation coefficient `Ac`. -/
noncomputable def robinBoundaryOp (D Ac : ℝ) (n : E → E) (u : E → ℝ) (r : E) : ℝ :=
  D * ⟪gradient u r, n r⟫ + (2 * Ac)⁻¹ * u r

theorem robinBoundaryOp_def (D Ac : ℝ) (n : E → E) (u : E → ℝ) (r : E) :
    robinBoundaryOp D Ac n u r = D * ⟪gradient u r, n r⟫ + (2 * Ac)⁻¹ * u r := rfl

@[simp, grind =] theorem robinBoundaryOp_zero (D Ac : ℝ) (n : E → E) (r : E) :
    robinBoundaryOp D Ac n 0 r = 0 := by
  change D * ⟪gradient (fun _ : E ↦ (0 : ℝ)) r, n r⟫ + (2 * Ac)⁻¹ * 0 = 0; simp

/-- Exact Fresnel/Robin boundary identity for the exponential Rytov field `rytovField u₀ ψ₁`. -/
theorem robinBoundaryOp_rytovField {D Ac : ℝ} {n : E → E} {u₀ ψ₁ : E → ℝ} {r : E}
    (hu₀ : DifferentiableAt ℝ u₀ r) (hψ₁ : DifferentiableAt ℝ ψ₁ r) :
    robinBoundaryOp D Ac n (rytovField u₀ ψ₁) r =
      Real.exp (ψ₁ r) * (robinBoundaryOp D Ac n u₀ r + D * u₀ r * ⟪gradient ψ₁ r, n r⟫) := by
  simp only [robinBoundaryOp, gradient_rytovField hu₀ hψ₁, rytovField,
    inner_smul_left, inner_add_left, conj_trivial]
  ring

/-- Exact Fresnel/Robin boundary identity for the Rytov product variable `x ↦ u₀ x * ψ₁ x`. -/
theorem robinBoundaryOp_mul {D Ac : ℝ} {n : E → E} {u₀ ψ₁ : E → ℝ} {r : E}
    (hu₀ : DifferentiableAt ℝ u₀ r) (hψ₁ : DifferentiableAt ℝ ψ₁ r) :
    robinBoundaryOp D Ac n (fun x ↦ u₀ x * ψ₁ x) r =
      ψ₁ r * robinBoundaryOp D Ac n u₀ r + D * u₀ r * ⟪gradient ψ₁ r, n r⟫ := by
  simp only [robinBoundaryOp, gradient_fun_mul hu₀ hψ₁,
    inner_add_left, inner_smul_left, conj_trivial]
  ring

/-- Exact Fresnel/Robin boundary condition transfer: if both the background fluence `u₀` and the
perturbed Rytov fluence `rytovField u₀ ψ₁` satisfy the homogeneous Robin boundary condition at `r`,
then the linearized variable `x ↦ u₀ x * ψ₁ x` satisfies the exact same homogeneous Robin boundary
condition with zero linearization error. -/
theorem robinBoundaryOp_mul_eq_zero_of_rytovField {D Ac : ℝ} {n : E → E} {u₀ ψ₁ : E → ℝ} {r : E}
    (hu₀ : DifferentiableAt ℝ u₀ r) (hψ₁ : DifferentiableAt ℝ ψ₁ r)
    (hbc₀ : robinBoundaryOp D Ac n u₀ r = 0)
    (hbc : robinBoundaryOp D Ac n (rytovField u₀ ψ₁) r = 0) :
    robinBoundaryOp D Ac n (fun x ↦ u₀ x * ψ₁ x) r = 0 := by
  have hflux : D * u₀ r * ⟪gradient ψ₁ r, n r⟫ = 0 := by
    have hrytov := robinBoundaryOp_rytovField (D := D) (Ac := Ac) (n := n) hu₀ hψ₁
    rw [hbc, hbc₀, zero_add] at hrytov
    exact (mul_eq_zero.1 hrytov.symm).resolve_left (Real.exp_ne_zero (ψ₁ r))
  rw [robinBoundaryOp_mul hu₀ hψ₁, hbc₀, mul_zero, zero_add, hflux]

/-- When moreover `D ≠ 0` and `u₀ r ≠ 0`, homogeneous Robin boundary conditions for `u₀` and
`rytovField u₀ ψ₁` simultaneously force the homogeneous Neumann condition
`⟪gradient ψ₁ r, n r⟫ = 0` on the Rytov phase `ψ₁` and the homogeneous Robin condition on
`u₀ * ψ₁`. -/
theorem inner_gradient_eq_zero_and_robinBoundaryOp_mul_eq_zero
    {D Ac : ℝ} (hD : D ≠ 0) {n : E → E} {u₀ ψ₁ : E → ℝ} {r : E} (hu₀_ne : u₀ r ≠ 0)
    (hu₀ : DifferentiableAt ℝ u₀ r) (hψ₁ : DifferentiableAt ℝ ψ₁ r)
    (hbc₀ : robinBoundaryOp D Ac n u₀ r = 0)
    (hbc : robinBoundaryOp D Ac n (rytovField u₀ ψ₁) r = 0) :
    ⟪gradient ψ₁ r, n r⟫ = 0 ∧ robinBoundaryOp D Ac n (fun x ↦ u₀ x * ψ₁ x) r = 0 := by
  refine ⟨?_, robinBoundaryOp_mul_eq_zero_of_rytovField hu₀ hψ₁ hbc₀ hbc⟩
  have hrytov := robinBoundaryOp_rytovField (D := D) (Ac := Ac) (n := n) hu₀ hψ₁
  rw [hbc, hbc₀, zero_add] at hrytov
  have hprod : D * u₀ r * ⟪gradient ψ₁ r, n r⟫ = 0 :=
    (mul_eq_zero.1 hrytov.symm).resolve_left (Real.exp_ne_zero (ψ₁ r))
  exact (mul_eq_zero.1 hprod).resolve_left (mul_ne_zero hD hu₀_ne)

end RobinBoundary

section DiffusionAndRytovPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Steady-state constant-diffusion elliptic operator `-D * Δ u r + μ_a r * u r` governing CW
photon fluence in a scattering medium with constant diffusion coefficient `D` and spatially varying
absorption field `μ_a`. -/
noncomputable def diffusionOp (D : ℝ) (μ_a : E → ℝ) (u : E → ℝ) (r : E) : ℝ :=
  -D * Δ u r + μ_a r * u r

theorem diffusionOp_def (D : ℝ) (μ_a : E → ℝ) (u : E → ℝ) (r : E) :
    diffusionOp D μ_a u r = -D * Δ u r + μ_a r * u r := rfl

@[simp, grind =] theorem diffusionOp_zero (D : ℝ) (μ_a : E → ℝ) (r : E) :
    diffusionOp D μ_a 0 r = 0 := by
  change -D * Δ (fun _ : E ↦ (0 : ℝ)) r + μ_a r * 0 = 0; simp

@[simp] theorem diffusionOp_const (D : ℝ) (μ_a : E → ℝ) (c : ℝ) (r : E) :
    diffusionOp D μ_a (fun _ ↦ c) r = μ_a r * c := by simp [diffusionOp]

/-- Pointwise additivity of `diffusionOp` on `C²` fluence fields. -/
theorem diffusionOp_add (D : ℝ) (μ_a : E → ℝ) {u v : E → ℝ} {r : E}
    (hu : ContDiffAt ℝ 2 u r) (hv : ContDiffAt ℝ 2 v r) :
    diffusionOp D μ_a (u + v) r = diffusionOp D μ_a u r + diffusionOp D μ_a v r := by
  simp only [diffusionOp, Pi.add_apply, hu.laplacian_add hv]; ring

/-- Modified Helmholtz operator `Δ w r - (μ_a0 r / D) * w r` governing the Rytov product variable
`w = u₀ * ψ₁` relative to background absorption `μ_a0` and diffusion coefficient `D`. -/
noncomputable def modifiedHelmholtzOp (D : ℝ) (μ_a0 : E → ℝ) (w : E → ℝ) (r : E) : ℝ :=
  Δ w r - (μ_a0 r / D) * w r

theorem modifiedHelmholtzOp_def (D : ℝ) (μ_a0 : E → ℝ) (w : E → ℝ) (r : E) :
    modifiedHelmholtzOp D μ_a0 w r = Δ w r - (μ_a0 r / D) * w r := rfl

@[simp, grind =] theorem modifiedHelmholtzOp_zero (D : ℝ) (μ_a0 : E → ℝ) (r : E) :
    modifiedHelmholtzOp D μ_a0 0 r = 0 := by
  change Δ (fun _ : E ↦ (0 : ℝ)) r - (μ_a0 r / D) * 0 = 0; simp

/-- Rescaling identity relating `diffusionOp` and `modifiedHelmholtzOp` for any `D ≠ 0`. -/
theorem diffusionOp_eq_neg_mul_modifiedHelmholtzOp {D : ℝ} (hD : D ≠ 0) (μ_a0 w : E → ℝ) (r : E) :
    diffusionOp D μ_a0 w r = -D * modifiedHelmholtzOp D μ_a0 w r := by
  rw [diffusionOp, modifiedHelmholtzOp]; field_simp [hD]; ring

private lemma laplacian_exp_comp {ψ₁ : E → ℝ} {r : E} (hψ₁ : ContDiffAt ℝ 2 ψ₁ r) :
    Δ (fun x ↦ Real.exp (ψ₁ x)) r = Real.exp (ψ₁ r) * (Δ ψ₁ r + ‖gradient ψ₁ r‖ ^ 2) := by
  have hcomp := (Real.contDiff_exp.contDiffAt (x := ψ₁ r)).laplacian_comp hψ₁
  simp only [Function.comp_def, Real.deriv_exp] at hcomp
  rw [hcomp]; ring

/-- Exact Laplacian of the Rytov field `rytovField u₀ ψ₁` at a point `r` where `u₀` and `ψ₁` are
`C²`. -/
theorem laplacian_rytovField {u₀ ψ₁ : E → ℝ} {r : E}
    (hu₀ : ContDiffAt ℝ 2 u₀ r) (hψ₁ : ContDiffAt ℝ 2 ψ₁ r) :
    Δ (rytovField u₀ ψ₁) r =
      Real.exp (ψ₁ r) *
        (Δ u₀ r + 2 * ⟪gradient u₀ r, gradient ψ₁ r⟫ +
          u₀ r * (Δ ψ₁ r + ‖gradient ψ₁ r‖ ^ 2)) := by
  have hexp : ContDiffAt ℝ 2 (fun x ↦ Real.exp (ψ₁ x)) r :=
    (Real.contDiff_exp.contDiffAt (x := ψ₁ r)).comp r hψ₁
  have hψ₁_diff : DifferentiableAt ℝ ψ₁ r := hψ₁.differentiableAt (by norm_num)
  change Δ (fun x ↦ u₀ x * Real.exp (ψ₁ x)) r = _
  rw [hu₀.laplacian_fun_mul hexp, laplacian_exp_comp hψ₁, gradient_exp_comp hψ₁_diff,
    inner_smul_right]
  ring

/-- **Exact nonlinear Rytov PDE identity**: for `C²` fields `u₀, ψ₁` at `r` and `D ≠ 0`, the
perturbed diffusion operator applied to `rytovField u₀ ψ₁` decomposes into the background diffusion
residual `(1 - ψ₁ r) * diffusionOp D μ_a0 u₀ r`, the modified Helmholtz operator on `u₀ * ψ₁`, the
absorption perturbation source `δμ_a r * u₀ r`, and the exact quadratic phase-gradient term
`-D * u₀ r * ‖gradient ψ₁ r‖ ^ 2`. -/
theorem diffusionOp_rytovField {D : ℝ} (hD : D ≠ 0) (μ_a0 δμ_a : E → ℝ)
    {u₀ ψ₁ : E → ℝ} {r : E} (hu₀ : ContDiffAt ℝ 2 u₀ r) (hψ₁ : ContDiffAt ℝ 2 ψ₁ r) :
    diffusionOp D (fun x ↦ μ_a0 x + δμ_a x) (rytovField u₀ ψ₁) r =
      Real.exp (ψ₁ r) *
        ((1 - ψ₁ r) * diffusionOp D μ_a0 u₀ r -
          D * modifiedHelmholtzOp D μ_a0 (fun x ↦ u₀ x * ψ₁ x) r +
          δμ_a r * u₀ r - D * u₀ r * ‖gradient ψ₁ r‖ ^ 2) := by
  have hmh : -D * modifiedHelmholtzOp D μ_a0 (fun x ↦ u₀ x * ψ₁ x) r =
      diffusionOp D μ_a0 (fun x ↦ u₀ x * ψ₁ x) r :=
    (diffusionOp_eq_neg_mul_modifiedHelmholtzOp hD μ_a0 (fun x ↦ u₀ x * ψ₁ x) r).symm
  have hexpand : (1 - ψ₁ r) * diffusionOp D μ_a0 u₀ r -
        D * modifiedHelmholtzOp D μ_a0 (fun x ↦ u₀ x * ψ₁ x) r =
      (1 - ψ₁ r) * diffusionOp D μ_a0 u₀ r +
        diffusionOp D μ_a0 (fun x ↦ u₀ x * ψ₁ x) r := by linarith
  rw [hexpand]
  simp only [diffusionOp, rytovField, laplacian_rytovField hu₀ hψ₁, hu₀.laplacian_fun_mul hψ₁]
  ring

/-- **Exact Rytov modified Helmholtz equation with quadratic remainder**: if `u₀` solves the
homogeneous background diffusion equation `diffusionOp D μ_a0 u₀ r = 0` and `rytovField u₀ ψ₁`
solves the perturbed diffusion equation `diffusionOp D (μ_a0 + δμ_a) (rytovField u₀ ψ₁) r = 0` with
`D ≠ 0`, then `u₀ * ψ₁` satisfies the modified Helmholtz equation with source
`(δμ_a r / D) * u₀ r` up to the exact remainder `-u₀ r * ‖gradient ψ₁ r‖ ^ 2`. -/
theorem modifiedHelmholtzOp_mul_of_rytovField {D : ℝ} (hD : D ≠ 0)
    {μ_a0 δμ_a u₀ ψ₁ : E → ℝ} {r : E}
    (hu₀ : ContDiffAt ℝ 2 u₀ r) (hψ₁ : ContDiffAt ℝ 2 ψ₁ r)
    (hbg : diffusionOp D μ_a0 u₀ r = 0)
    (hpert : diffusionOp D (fun x ↦ μ_a0 x + δμ_a x) (rytovField u₀ ψ₁) r = 0) :
    modifiedHelmholtzOp D μ_a0 (fun x ↦ u₀ x * ψ₁ x) r =
      (δμ_a r / D) * u₀ r - u₀ r * ‖gradient ψ₁ r‖ ^ 2 := by
  have hid := diffusionOp_rytovField hD μ_a0 δμ_a hu₀ hψ₁
  rw [hpert, hbg] at hid
  have hcore := (mul_eq_zero.1 hid.symm).resolve_left (Real.exp_ne_zero (ψ₁ r))
  have hmul : D * modifiedHelmholtzOp D μ_a0 (fun x ↦ u₀ x * ψ₁ x) r =
      δμ_a r * u₀ r - D * u₀ r * ‖gradient ψ₁ r‖ ^ 2 := by linarith
  calc
    modifiedHelmholtzOp D μ_a0 (fun x ↦ u₀ x * ψ₁ x) r
      = (D * modifiedHelmholtzOp D μ_a0 (fun x ↦ u₀ x * ψ₁ x) r) / D := by
        rw [mul_div_cancel_left₀ _ hD]
    _ = (δμ_a r * u₀ r - D * u₀ r * ‖gradient ψ₁ r‖ ^ 2) / D := by rw [hmul]
    _ = (δμ_a r / D) * u₀ r - u₀ r * ‖gradient ψ₁ r‖ ^ 2 := by field_simp [hD]

/-- Quadratic phase-gradient error bound for the Rytov linearization: under the hypotheses of
`modifiedHelmholtzOp_mul_of_rytovField`, if `0 ≤ u₀ r` and `‖gradient ψ₁ r‖ ≤ ε`, the residual of
the linearized modified Helmholtz equation is bounded by `u₀ r * ε ^ 2`. -/
theorem norm_modifiedHelmholtzOp_rytov_remainder_le {D ε : ℝ} (hD : D ≠ 0)
    {μ_a0 δμ_a u₀ ψ₁ : E → ℝ} {r : E}
    (hu₀_nn : 0 ≤ u₀ r) (hε : ‖gradient ψ₁ r‖ ≤ ε)
    (hu₀ : ContDiffAt ℝ 2 u₀ r) (hψ₁ : ContDiffAt ℝ 2 ψ₁ r)
    (hbg : diffusionOp D μ_a0 u₀ r = 0)
    (hpert : diffusionOp D (fun x ↦ μ_a0 x + δμ_a x) (rytovField u₀ ψ₁) r = 0) :
    |modifiedHelmholtzOp D μ_a0 (fun x ↦ u₀ x * ψ₁ x) r - (δμ_a r / D) * u₀ r| ≤
      u₀ r * ε ^ 2 := by
  rw [modifiedHelmholtzOp_mul_of_rytovField hD hu₀ hψ₁ hbg hpert]
  have hsub : (δμ_a r / D) * u₀ r - u₀ r * ‖gradient ψ₁ r‖ ^ 2 - (δμ_a r / D) * u₀ r =
      -(u₀ r * ‖gradient ψ₁ r‖ ^ 2) := by ring
  rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg hu₀_nn (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hε 2) hu₀_nn

/-! ### 4. Concrete 2D intended-domain witnesses on `EuclideanSpace ℝ (Fin 2)` -/

private lemma contDiff_inner_const (k : E) : ContDiff ℝ ∞ (fun x : E ↦ ⟪k, x⟫) :=
  (toDual ℝ E k).contDiff

private lemma gradient_inner_const (k x : E) : gradient (fun y : E ↦ ⟪k, y⟫) x = k :=
  (hasGradientAt_iff_hasFDerivAt.2 (toDual ℝ E k).hasFDerivAt).gradient

private lemma laplacian_inner_const (k x : E) : Δ (fun y : E ↦ ⟪k, y⟫) x = 0 := by
  change Δ (⇑(toDual ℝ E k)) x = 0
  rw [TauCeti.laplacian_eq_traceL]
  have hf1 : fderiv ℝ (⇑(toDual ℝ E k)) = fun _ : E ↦ toDual ℝ E k :=
    funext fun _ ↦ (toDual ℝ E k).fderiv
  rw [hf1, fderiv_const_apply, map_zero]

private lemma contDiff_exp_inner (k : E) : ContDiff ℝ ∞ (fun x : E ↦ Real.exp ⟪k, x⟫) :=
  Real.contDiff_exp.comp (contDiff_inner_const k)

private lemma gradient_exp_inner (k x : E) :
    gradient (fun y : E ↦ Real.exp ⟪k, y⟫) x = Real.exp ⟪k, x⟫ • k := by
  rw [gradient_exp_comp ((contDiff_inner_const k).contDiffAt.differentiableAt (by simp)),
    gradient_inner_const]

private lemma laplacian_exp_inner (k x : E) :
    Δ (fun y : E ↦ Real.exp ⟪k, y⟫) x = ‖k‖ ^ 2 * Real.exp ⟪k, x⟫ := by
  have hc2 : ContDiffAt ℝ 2 (fun y : E ↦ ⟪k, y⟫) x :=
    ((contDiff_inner_const k).of_le (by simp)).contDiffAt
  rw [laplacian_exp_comp hc2, laplacian_inner_const, gradient_inner_const]; ring

end DiffusionAndRytovPDE

section PlanarWitness

/-- Attenuated planar CW background fluence `u₀(x) = exp(√(μ_{a,0} / D) * x₀)` on the 2D Euclidean
plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarBgFluence (D μ_a0 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (Real.sqrt (μ_a0 / D) * x 0)

theorem planarBgFluence_def (D μ_a0 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarBgFluence D μ_a0 x = Real.exp (Real.sqrt (μ_a0 / D) * x 0) := rfl

/-- Tangential planar Rytov logarithmic phase perturbation `ψ₁(x) = β * x₁` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPerturbationPhase (β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  β * x 1

theorem planarPerturbationPhase_def (β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPerturbationPhase β x = β * x 1 := rfl

private lemma planarBgFluence_eq_exp_inner (D μ_a0 : ℝ) :
    planarBgFluence D μ_a0 =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp ⟪EuclideanSpace.single (0 : Fin 2) (Real.sqrt (μ_a0 / D)), x⟫ := by
  funext x; simp [planarBgFluence, EuclideanSpace.inner_single_left]

private lemma planarPerturbationPhase_eq_inner (β : ℝ) :
    planarPerturbationPhase β =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪EuclideanSpace.single (1 : Fin 2) β, x⟫ := by
  funext x; simp [planarPerturbationPhase, EuclideanSpace.inner_single_left]

private lemma norm_sq_single_fin_two (i : Fin 2) (c : ℝ) :
    ‖EuclideanSpace.single i c‖ ^ 2 = c ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; fin_cases i <;> simp

/-- `planarBgFluence D μ_a0` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planarBgFluence (D μ_a0 : ℝ) : ContDiff ℝ ∞ (planarBgFluence D μ_a0) := by
  rw [planarBgFluence_eq_exp_inner]; exact contDiff_exp_inner _

/-- `planarBgFluence D μ_a0` is strictly positive at every point of `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarBgFluence_pos (D μ_a0 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < planarBgFluence D μ_a0 x := Real.exp_pos _

/-- `planarPerturbationPhase β` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planarPerturbationPhase (β : ℝ) : ContDiff ℝ ∞ (planarPerturbationPhase β) := by
  rw [planarPerturbationPhase_eq_inner]; exact contDiff_inner_const _

/-- For `0 < D` and `0 ≤ μ_a0`, the attenuated planar wave `planarBgFluence D μ_a0` solves the
homogeneous steady-state diffusion equation `diffusionOp D (fun _ ↦ μ_a0) u₀ x = 0` everywhere on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem planarBgFluence_diffusionOp_eq_zero {D μ_a0 : ℝ} (hD : 0 < D) (hμ : 0 ≤ μ_a0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    diffusionOp D (fun _ ↦ μ_a0) (planarBgFluence D μ_a0) x = 0 := by
  rw [diffusionOp, planarBgFluence_eq_exp_inner, laplacian_exp_inner, norm_sq_single_fin_two,
    Real.sq_sqrt (div_nonneg hμ hD.le)]
  field_simp [hD.ne']; ring

/-- Concrete 2D intended-domain witness on `EuclideanSpace ℝ (Fin 2)`: for any `D > 0`, `μ_a0 > 0`,
and nonzero tangential wavenumber `β ≠ 0`, the background fluence `u₀ = planarBgFluence D μ_a0`
and Rytov perturbation `ψ₁ = planarPerturbationPhase β` are `C²`, strictly positive (`u₀ > 0`),
and jointly satisfy:
1. the homogeneous background diffusion PDE `diffusionOp D (fun _ ↦ μ_a0) u₀ x = 0`,
2. the perturbed nonlinear diffusion PDE
   `diffusionOp D (fun _ ↦ μ_a0 + D * β ^ 2) (rytovField u₀ ψ₁) x = 0`,
3. the homogeneous Fresnel/Robin boundary conditions on `u₀`, `rytovField u₀ ψ₁`, and `u₀ * ψ₁`
   with accommodation `Ac = (2 * √(D * μ_a0))⁻¹` and outward normal `-e₀`, and
4. a strictly positive Rytov quadratic gradient remainder `u₀ x * ‖gradient ψ₁ x‖ ^ 2 > 0`. -/
theorem exists_planar_rytov_pde_and_robin_witness {D μ_a0 β : ℝ}
    (hD : 0 < D) (hμ : 0 < μ_a0) (hβ : β ≠ 0) :
    ∃ (Ac : ℝ) (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      0 < Ac ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        0 < planarBgFluence D μ_a0 x ∧
        diffusionOp D (fun _ ↦ μ_a0) (planarBgFluence D μ_a0) x = 0 ∧
        diffusionOp D (fun _ ↦ μ_a0 + D * β ^ 2)
          (rytovField (planarBgFluence D μ_a0) (planarPerturbationPhase β)) x = 0 ∧
        robinBoundaryOp D Ac n (planarBgFluence D μ_a0) x = 0 ∧
        robinBoundaryOp D Ac n
          (rytovField (planarBgFluence D μ_a0) (planarPerturbationPhase β)) x = 0 ∧
        robinBoundaryOp D Ac n
          (fun y ↦ planarBgFluence D μ_a0 y * planarPerturbationPhase β y) x = 0 ∧
        modifiedHelmholtzOp D (fun _ ↦ μ_a0)
          (fun y ↦ planarBgFluence D μ_a0 y * planarPerturbationPhase β y) x =
            β ^ 2 * planarBgFluence D μ_a0 x -
              planarBgFluence D μ_a0 x * ‖gradient (planarPerturbationPhase β) x‖ ^ 2 ∧
        0 < planarBgFluence D μ_a0 x * ‖gradient (planarPerturbationPhase β) x‖ ^ 2 := by
  let α : ℝ := Real.sqrt (μ_a0 / D)
  let Ac : ℝ := (2 * (D * α))⁻¹
  let n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ EuclideanSpace.single (0 : Fin 2) (-1 : ℝ)
  have hα_pos : 0 < α := Real.sqrt_pos.2 (div_pos hμ hD)
  refine ⟨Ac, n, by positivity, fun x ↦ ?_⟩
  have hu₀_c2 : ContDiffAt ℝ 2 (planarBgFluence D μ_a0) x :=
    ((contDiff_planarBgFluence D μ_a0).of_le (by simp)).contDiffAt
  have hψ₁_c2 : ContDiffAt ℝ 2 (planarPerturbationPhase β) x :=
    ((contDiff_planarPerturbationPhase β).of_le (by simp)).contDiffAt
  have hu₀_diff : DifferentiableAt ℝ (planarBgFluence D μ_a0) x :=
    hu₀_c2.differentiableAt (by norm_num)
  have hψ₁_diff : DifferentiableAt ℝ (planarPerturbationPhase β) x :=
    hψ₁_c2.differentiableAt (by norm_num)
  have hbg_pde := planarBgFluence_diffusionOp_eq_zero hD hμ.le x
  have hgrad_ψ₁ : gradient (planarPerturbationPhase β) x =
      EuclideanSpace.single (1 : Fin 2) β := by
    rw [planarPerturbationPhase_eq_inner, gradient_inner_const]
  have hnorm_grad_ψ₁ : ‖gradient (planarPerturbationPhase β) x‖ ^ 2 = β ^ 2 := by
    rw [hgrad_ψ₁, norm_sq_single_fin_two]
  have hpert_eq : rytovField (planarBgFluence D μ_a0) (planarPerturbationPhase β) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp ⟪EuclideanSpace.single (0 : Fin 2) α +
          EuclideanSpace.single (1 : Fin 2) β, y⟫ := by
    funext y
    rw [rytovField, planarBgFluence, planarPerturbationPhase, ← Real.exp_add]
    congr 1
    rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [α]
  have hnorm_k : ‖EuclideanSpace.single (0 : Fin 2) α +
      EuclideanSpace.single (1 : Fin 2) β‖ ^ 2 = μ_a0 / D + β ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.single_apply, Fin.isValue, one_ne_zero, zero_ne_one,
      ↓reduceIte, add_zero, zero_add]
    rw [Real.sq_sqrt (div_nonneg hμ.le hD.le)]
  have hpert_pde : diffusionOp D (fun _ ↦ μ_a0 + D * β ^ 2)
      (rytovField (planarBgFluence D μ_a0) (planarPerturbationPhase β)) x = 0 := by
    rw [diffusionOp, hpert_eq, laplacian_exp_inner, hnorm_k]; field_simp [hD.ne']; ring
  have hbc_u₀ : robinBoundaryOp D Ac n (planarBgFluence D μ_a0) x = 0 := by
    rw [robinBoundaryOp, planarBgFluence_eq_exp_inner, gradient_exp_inner]
    simp only [n, Ac, α, inner_smul_left, conj_trivial]
    have hin : ⟪EuclideanSpace.single (0 : Fin 2) (Real.sqrt (μ_a0 / D)),
        EuclideanSpace.single (0 : Fin 2) (-1 : ℝ)⟫ = -Real.sqrt (μ_a0 / D) := by
      rw [EuclideanSpace.inner_single_left]; simp
    have h2Ac : (2 * (2 * (D * Real.sqrt (μ_a0 / D)))⁻¹)⁻¹ = D * Real.sqrt (μ_a0 / D) := by
      have hne : D * Real.sqrt (μ_a0 / D) ≠ 0 := mul_ne_zero hD.ne' hα_pos.ne'
      field_simp [hne]
    rw [hin, h2Ac]; ring
  have hψ₁_normal : ⟪gradient (planarPerturbationPhase β) x, n x⟫ = 0 := by
    rw [hgrad_ψ₁]; simp [n, EuclideanSpace.inner_single_left]
  have hbc_pert : robinBoundaryOp D Ac n
      (rytovField (planarBgFluence D μ_a0) (planarPerturbationPhase β)) x = 0 := by
    rw [robinBoundaryOp_rytovField hu₀_diff hψ₁_diff, hbc_u₀, hψ₁_normal]; ring
  have hbc_mul := robinBoundaryOp_mul_eq_zero_of_rytovField hu₀_diff hψ₁_diff hbc_u₀ hbc_pert
  have hmh := modifiedHelmholtzOp_mul_of_rytovField hD.ne' hu₀_c2 hψ₁_c2 hbg_pde hpert_pde
  rw [mul_div_cancel_left₀ (β ^ 2) hD.ne'] at hmh
  have hrem_pos : 0 < planarBgFluence D μ_a0 x * ‖gradient (planarPerturbationPhase β) x‖ ^ 2 := by
    rw [hnorm_grad_ψ₁]; exact mul_pos (planarBgFluence_pos D μ_a0 x) (sq_pos_of_ne_zero hβ)
  exact ⟨planarBgFluence_pos D μ_a0 x, hbg_pde, hpert_pde, hbc_u₀, hbc_pert, hbc_mul, hmh,
    hrem_pos⟩

end PlanarWitness

end DiffuseOpticalTomography
